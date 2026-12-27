#!/usr/bin/env python3
"""Export exact-rational Tier-1 packing records (4, DOMINO, L) to Lean 4 certificates.

Reads a verified solution JSON (`--json`) or queries shape_packing.db in read-only mode (`--db`)
and emits:
- Spec/Targets/<id>.lean: frozen theorem statement binding exact (inner, container, N, metricS)
- Proofs/Feasibility/<id>.lean: exact Q poses + separating-line witnesses verified by `decide`
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sqlite3
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[1]

TOKEN_ALIASES = {
    "4": "4",
    "SQUARE": "4",
    "SQU": "4",
    "DOMINO": "DOMINO",
    "DOM": "DOMINO",
    "L": "L",
    "LTROMINO": "L",
    "L-TROMINO": "L",
    "L_TROMINO": "L",
}

SHAPE_LEAN = {
    "4": "Shape.square4",
    "DOMINO": "Shape.domino",
    "L": "Shape.lTromino",
}

SHAPE_PARTS_RAT: Dict[str, List[List[Tuple[Fraction, Fraction]]]] = {
    "4": [[
        (Fraction(-1, 2), Fraction(-1, 2)),
        (Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(-1, 2), Fraction(1, 2)),
    ]],
    "DOMINO": [[
        (Fraction(-1), Fraction(-1, 2)),
        (Fraction(1), Fraction(-1, 2)),
        (Fraction(1), Fraction(1, 2)),
        (Fraction(-1), Fraction(1, 2)),
    ]],
    "L": [
        [
            (Fraction(-5, 6), Fraction(-5, 6)),
            (Fraction(1, 6), Fraction(-5, 6)),
            (Fraction(1, 6), Fraction(7, 6)),
            (Fraction(-5, 6), Fraction(7, 6)),
        ],
        [
            (Fraction(1, 6), Fraction(-5, 6)),
            (Fraction(7, 6), Fraction(-5, 6)),
            (Fraction(7, 6), Fraction(1, 6)),
            (Fraction(1, 6), Fraction(1, 6)),
        ],
    ],
}

SAFE_ID_RE = re.compile(r"^[A-Za-z0-9_-]+$")


def normalize_tier1_token(tok: Any) -> str:
    raw = str(tok).strip().upper()
    norm = TOKEN_ALIASES.get(raw, raw)
    if norm not in SHAPE_LEAN:
        raise ValueError(f"Unsupported Tier-1 shape token {tok!r}; expected one of 4, DOMINO, L")
    return norm


def fmt_rat(f: Fraction) -> str:
    return f"⟨{f.numerator}, {f.denominator}⟩"


def _rat_half_angle(theta: float) -> Tuple[Fraction, Fraction]:
    # Wrap into (-pi, pi] so multiples like 3*pi/2 or 2*pi map cleanly to exact axes.
    wrapped = (theta + math.pi) % (2.0 * math.pi) - math.pi
    if abs(wrapped) < 1e-12:
        return (Fraction(1), Fraction(0))
    if abs(abs(wrapped) - math.pi / 2.0) < 1e-12:
        return (Fraction(0), Fraction(1) if wrapped > 0 else Fraction(-1))
    if abs(abs(wrapped) - math.pi) < 1e-12:
        return (Fraction(-1), Fraction(0))
    u = Fraction(math.tan(wrapped / 2.0)).limit_denominator(10**6)
    u2 = u * u
    denom = Fraction(1) + u2
    return ((Fraction(1) - u2) / denom, (Fraction(2) * u) / denom)


def _transform_part(
    part: Sequence[Tuple[Fraction, Fraction]],
    cx: Fraction,
    cy: Fraction,
    ca: Fraction,
    sa: Fraction,
) -> List[Tuple[Fraction, Fraction]]:
    return [(cx + (vx * ca - vy * sa), cy + (vx * sa + vy * ca)) for vx, vy in part]


def _find_sep_witness(
    p: Sequence[Tuple[Fraction, Fraction]],
    q: Sequence[Tuple[Fraction, Fraction]],
) -> Optional[Tuple[Fraction, Fraction, Fraction]]:
    for poly in (p, q):
        m = len(poly)
        for i in range(m):
            ax, ay = poly[i]
            bx, by = poly[(i + 1) % m]
            dx, dy = bx - ax, by - ay
            if dx == 0 and dy == 0:
                continue
            for nx, ny in ((dy, -dx), (-dy, dx)):
                p_max = max(nx * vx + ny * vy for vx, vy in p)
                q_min = min(nx * vx + ny * vy for vx, vy in q)
                if p_max <= q_min:
                    return (nx, ny, p_max)
    return None


def _find_l_cutout_witness(
    part: Sequence[Tuple[Fraction, Fraction]],
    s_rat: Fraction,
) -> Optional[Tuple[Fraction, Fraction, Fraction]]:
    cut = Fraction(1, 6) * s_rat
    hi = Fraction(7, 6) * s_rat
    cutout = [(cut, cut), (hi, cut), (hi, hi), (cut, hi)]
    return _find_sep_witness(part, cutout)


def _check_in_container(part: Sequence[Tuple[Fraction, Fraction]], container: str, s_rat: Fraction) -> bool:
    if container == "4":
        half = s_rat / 2
        return all(-half <= x <= half and -half <= y <= half for x, y in part)
    if container == "DOMINO":
        half = s_rat / 2
        return all(-s_rat <= x <= s_rat and -half <= y <= half for x, y in part)
    if container == "L":
        lo = Fraction(-5, 6) * s_rat
        hi = Fraction(7, 6) * s_rat
        return all(lo <= x <= hi and lo <= y <= hi for x, y in part)
    raise ValueError(f"Unsupported container: {container!r}")


def _to_rat(val: float, max_denom: int = 10**6) -> Fraction:
    return Fraction(str(round(val, 12))).limit_denominator(max_denom)


def transform_verify_exact_coords(
    inner: str,
    container: str,
    metric_s: float,
    raw_vals: Sequence[float],
) -> Tuple[Fraction, Fraction, List[Tuple[Fraction, Fraction, Fraction, Fraction]]]:
    """Convert verify_exact.py coordinates to Spec/Shapes.lean exact rational frame for all 9 Tier-1 pairs.

    In verify_exact.py, shape `4` is a circumradius-1 diamond (side sqrt(2), vertices at 0/90/180/270 deg).
    In Spec/Shapes.lean, `square4` is an axis-aligned unit square [-1/2, 1/2]^2 (side 1).
    Therefore:
    - inner == "4": divide positions by sqrt(2) and add +pi/4 to piece angle.
    - container == "4": rotate positions by -pi/4 and subtract pi/4 from piece angle.
    - (inner, container) == ("4", "L"): metric_s = 2 * S, so internal scale S = metric_s / 2.
    """
    in_n = normalize_tier1_token(inner)
    c_n = normalize_tier1_token(container)
    if not math.isfinite(metric_s) or metric_s <= 0:
        raise ValueError(f"Invalid metric_s: {metric_s!r}")
    if len(raw_vals) == 0 or len(raw_vals) % 3 != 0:
        raise ValueError(f"Expected 3*N coordinates, got {len(raw_vals)}")

    metric_rat = _to_rat(metric_s)
    s_rat = (metric_rat / 2) if (in_n == "4" and c_n == "L") else metric_rat

    scale = (1.0 / math.sqrt(2.0)) if in_n == "4" else 1.0
    rotate_pos = c_n == "4"
    angle_offset = (math.pi / 4.0 if in_n == "4" else 0.0) - (math.pi / 4.0 if c_n == "4" else 0.0)
    cos45 = math.cos(-math.pi / 4.0)
    sin45 = math.sin(-math.pi / 4.0)

    n = len(raw_vals) // 3
    poses: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = []
    for i in range(n):
        rx = float(raw_vals[3 * i])
        ry = float(raw_vals[3 * i + 1])
        ang = float(raw_vals[3 * i + 2])
        if rotate_pos:
            ux = (rx * cos45 - ry * sin45) * scale
            uy = (rx * sin45 + ry * cos45) * scale
        else:
            ux = rx * scale
            uy = ry * scale
        ca, sa = _rat_half_angle(ang + angle_offset)
        cx = _to_rat(ux, max_denom=10**5)
        cy = _to_rat(uy, max_denom=10**5)
        poses.append((cx, cy, ca, sa))
    return metric_rat, s_rat, poses


def _grid_4_in_4_cert(n: int, side: int) -> Tuple[Fraction, List[Tuple[Fraction, Fraction, Fraction, Fraction]]]:
    """Construct exact integer-centered unit-square grid packing in an integer side x side square."""
    s_rat = Fraction(side)
    half = s_rat / 2
    poses: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = []
    idx = 0
    for r in range(side):
        for c in range(side):
            if idx >= n:
                break
            cx = -half + Fraction(1, 2) + Fraction(c)
            cy = -half + Fraction(1, 2) + Fraction(r)
            poses.append((cx, cy, Fraction(1), Fraction(0)))
            idx += 1
    return s_rat, poses


def _verify_poses_rational(
    inner: str,
    container: str,
    s_rat: Fraction,
    poses: Sequence[Tuple[Fraction, Fraction, Fraction, Fraction]],
) -> Tuple[List[List[Tuple[Fraction, Fraction, Fraction]]], List[Tuple[Fraction, Fraction, Fraction]]]:
    base_parts = SHAPE_PARTS_RAT[inner]
    t_parts_all = [[_transform_part(bp, cx, cy, ca, sa) for bp in base_parts] for cx, cy, ca, sa in poses]
    n = len(poses)

    for i in range(n):
        for part in t_parts_all[i]:
            if not _check_in_container(part, container, s_rat):
                raise ValueError(f"Piece {i} exceeds {container} container bounds at S={s_rat}")

    sep_rows: List[List[Tuple[Fraction, Fraction, Fraction]]] = []
    for i in range(n):
        row_w: List[Tuple[Fraction, Fraction, Fraction]] = []
        for j in range(i + 1, n):
            for pi in t_parts_all[i]:
                for pj in t_parts_all[j]:
                    w = _find_sep_witness(pi, pj)
                    if w is None:
                        raise ValueError(f"No separating line found between pieces {i} and {j}")
                    row_w.append(w)
        sep_rows.append(row_w)

    cut_witnesses: List[Tuple[Fraction, Fraction, Fraction]] = []
    if container == "L":
        for i in range(n):
            for part in t_parts_all[i]:
                w = _find_l_cutout_witness(part, s_rat)
                if w is None:
                    raise ValueError(f"Piece {i} overlaps L cutout at S={s_rat}")
                cut_witnesses.append(w)

    return sep_rows, cut_witnesses


def emit_problem_lean(
    problem_id: str,
    inner: str,
    container: str,
    n: int,
    metric_s: Fraction,
    s_rat: Fraction,
    poses: List[Tuple[Fraction, Fraction, Fraction, Fraction]],
    out_root: Path,
) -> Tuple[Path, Path]:
    if not SAFE_ID_RE.match(problem_id):
        raise ValueError(f"Unsafe problem_id {problem_id!r}; expected [A-Za-z0-9_-]+")
    in_n = normalize_tier1_token(inner)
    c_n = normalize_tier1_token(container)
    if len(poses) != n or n <= 0:
        raise ValueError(f"{problem_id}: expected n={n} > 0 matching len(poses)={len(poses)}")

    sep_rows, cut_witnesses = _verify_poses_rational(in_n, c_n, s_rat, poses)

    safe_id = "P_" + problem_id.replace("-", "_")
    in_lean = SHAPE_LEAN[in_n]
    c_lean = SHAPE_LEAN[c_n]

    target_dir = out_root / "Spec" / "Targets"
    proof_dir = out_root / "Proofs" / "Feasibility"
    target_dir.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)

    target_file = target_dir / f"{safe_id}.lean"
    proof_file = proof_dir / f"{safe_id}.lean"

    target_src = (
        "import Spec.Metric\n\n"
        "namespace ShapePacking.Targets\n\n"
        f"abbrev {safe_id}_Spec : Prop :=\n"
        f"  AchievesMetric {in_lean} {c_lean} {n} {fmt_rat(metric_s)}\n\n"
        "end ShapePacking.Targets\n"
    )
    target_file.write_text(target_src, encoding="utf-8")

    pose_lines = ",\n  ".join(
        f"{{ cx := {fmt_rat(cx)}, cy := {fmt_rat(cy)}, ca := {fmt_rat(ca)}, sa := {fmt_rat(sa)} }}"
        for cx, cy, ca, sa in poses
    )
    sep_lines = ",\n  ".join(
        "[" + ", ".join(f"{{ nx := {fmt_rat(nx)}, ny := {fmt_rat(ny)}, b := {fmt_rat(b)} }}" for nx, ny, b in row) + "]"
        for row in sep_rows
    )
    cut_lines = ", ".join(
        f"{{ nx := {fmt_rat(nx)}, ny := {fmt_rat(ny)}, b := {fmt_rat(b)} }}"
        for nx, ny, b in cut_witnesses
    )

    proof_src = (
        "import Spec.Metric\n"
        f"import Spec.Targets.{safe_id}\n\n"
        "namespace ShapePacking.Proofs\n\n"
        f"private def {safe_id}_poses : List Pose := [\n  {pose_lines}\n]\n\n"
        f"private def {safe_id}_sep : List (List SepWitness) := [\n  {sep_lines}\n]\n\n"
        f"private def {safe_id}_cut : List SepWitness := [{cut_lines}]\n\n"
        f"theorem {safe_id}_proof : ShapePacking.Targets.{safe_id}_Spec :=\n"
        f"  ⟨{fmt_rat(s_rat)}, {safe_id}_poses, {safe_id}_sep, {safe_id}_cut, by decide⟩\n\n"
        "end ShapePacking.Proofs\n"
    )
    proof_file.write_text(proof_src, encoding="utf-8")
    return target_file, proof_file


def update_spec_manifest(out_root: Path) -> Path:
    lines: List[str] = []
    for fpath in sorted((out_root / "Spec").rglob("*.lean")):
        digest = hashlib.sha256(fpath.read_bytes()).hexdigest()
        rel = fpath.relative_to(out_root).as_posix()
        lines.append(f"{digest}  {rel}")
    manifest = out_root / "Spec" / "Spec.sha256"
    manifest.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return manifest


def _parse_solution_json(data: Dict[str, Any], override_id: Optional[str] = None) -> Tuple[str, str, str, int, float, List[float]]:
    inner = normalize_tier1_token(data.get("inner") or data.get("inner_token"))
    container = normalize_tier1_token(data.get("container") or data.get("container_token"))
    raw_coords = data.get("coordinates")
    if raw_coords is None and "coordinates_json" in data:
        raw_coords = json.loads(data["coordinates_json"])
    if not isinstance(raw_coords, list) or len(raw_coords) == 0 or len(raw_coords) % 3 != 0:
        raise ValueError("JSON must provide a non-empty coordinates list with length 3*N")
    coords = [float(v) for v in raw_coords]
    n = int(data.get("n") or (len(coords) // 3))
    if n * 3 != len(coords):
        raise ValueError(f"JSON n={n} does not match len(coordinates)={len(coords)}")
    metric_raw = data.get("metric_s")
    if metric_raw is None:
        metric_raw = data.get("best_s")
    if metric_raw is None:
        metric_raw = data.get("s")
    if metric_raw is None:
        raise ValueError("JSON must provide metric_s (or best_s / s)")
    metric_s = float(metric_raw)
    pid = override_id or data.get("problem_id") or data.get("id") or f"{n}_{inner}_in_{container}"
    return str(pid), inner, container, n, metric_s, coords


def export_tier1_batch(
    db_path: Path,
    out_root: Path,
    inner: str = "4",
    container: str = "4",
    count: int = 20,
    min_n: int = 1,
    max_n: int = 100,
    dry_run: bool = False,
    update_spec: bool = True,
) -> List[str]:
    in_n = normalize_tier1_token(inner)
    c_n = normalize_tier1_token(container)
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    rows = conn.execute(
        """
        SELECT p.id, p.inner_token, p.container_token, p.n, p.best_s, s.metric_s, s.coordinates_json
        FROM problems p
        JOIN solutions s ON s.problem_id = p.id AND s.is_current_record = 1
        WHERE UPPER(p.inner_token) = ? AND UPPER(p.container_token) = ?
          AND p.n >= ? AND p.n <= ?
        ORDER BY p.n ASC
        LIMIT ?
        """,
        (in_n, c_n, min_n, max_n, count),
    ).fetchall()
    conn.close()

    exported: List[str] = []
    for r in rows:
        n = int(r["n"])
        raw_vals = json.loads(r["coordinates_json"])
        metric_f = float(r["metric_s"])
        side_ceil = math.ceil(math.sqrt(n))

        if in_n == "4" and c_n == "4" and abs(metric_f - float(side_ceil)) <= 1e-9:
            s_rat, poses = _grid_4_in_4_cert(n, side_ceil)
            metric_rat = s_rat
        else:
            metric_rat, s_rat, poses = transform_verify_exact_coords(in_n, c_n, metric_f, raw_vals)

        if dry_run:
            _verify_poses_rational(in_n, c_n, s_rat, poses)
        else:
            emit_problem_lean(r["id"], in_n, c_n, n, metric_rat, s_rat, poses, out_root)
        exported.append(r["id"])

    if not dry_run and update_spec and exported:
        update_spec_manifest(out_root)
    return exported


def main() -> None:
    parser = argparse.ArgumentParser(description="Export exact-rational Tier-1 records to Lean 4.")
    parser.add_argument("--json", dest="json_path", help="Path to a single verified solution JSON")
    parser.add_argument("--problem-id", help="Override problem ID when using --json")
    parser.add_argument("--db", help="Path to shape_packing.db (read-only)")
    parser.add_argument("--inner", default="4", help="Inner shape token for --db (4, DOMINO, L)")
    parser.add_argument("--container", default="4", help="Container shape token for --db (4, DOMINO, L)")
    parser.add_argument("--count", type=int, default=20)
    parser.add_argument("--min-n", type=int, default=1)
    parser.add_argument("--max-n", type=int, default=100)
    parser.add_argument("--out-dir", default=str(ROOT), help="Output repository root directory")
    parser.add_argument("--dry-run", action="store_true", help="Verify exact rational witnesses without writing files")
    parser.add_argument("--update-spec", action="store_true", help="Rewrite Spec/Spec.sha256 after writing files")
    args = parser.parse_args()

    out_root = Path(args.out_dir)
    if args.json_path:
        data = json.loads(Path(args.json_path).read_text(encoding="utf-8"))
        pid, inner, container, n, metric_s, coords = _parse_solution_json(data, args.problem_id)
        metric_rat, s_rat, poses = transform_verify_exact_coords(inner, container, metric_s, coords)
        if args.dry_run:
            _verify_poses_rational(inner, container, s_rat, poses)
            print(f"DRY-RUN OK: {pid} ({inner}_in_{container}, N={n}, metric={metric_rat}, S={s_rat})")
        else:
            tf, pf = emit_problem_lean(pid, inner, container, n, metric_rat, s_rat, poses, out_root)
            if args.update_spec:
                update_spec_manifest(out_root)
            print(f"Exported {pid}: {tf}, {pf}")
        return

    if not args.db:
        parser.error("Provide --json path/to/solution.json or --db path/to/shape_packing.db")
    ids = export_tier1_batch(
        Path(args.db),
        out_root,
        inner=args.inner,
        container=args.container,
        count=args.count,
        min_n=args.min_n,
        max_n=args.max_n,
        dry_run=args.dry_run,
        update_spec=args.update_spec or (out_root == ROOT),
    )
    if not ids:
        print(f"No rows matched {args.inner}_in_{args.container} (N={args.min_n}..{args.max_n})")
        return
    print(f"Exported {len(ids)} Tier-1 Lean certificates: {ids[0]} .. {ids[-1]}")


if __name__ == "__main__":
    main()
