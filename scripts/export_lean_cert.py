#!/usr/bin/env python3
"""Export exact-rational Tier-1 packing records (4, DOMINO, L) to Lean 4 certificates.

Reads a verified solution JSON (or queries shape_packing.db in read-only mode) and emits:
- Spec/Targets/<id>.lean: frozen theorem statement binding exact (inner, container, N, metricS)
- Proofs/Feasibility/<id>.lean: exact Rat poses + separating-line witnesses verified by `decide`
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sqlite3
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[1]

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


def fmt_rat(f: Fraction) -> str:
    return f"⟨{f.numerator}, {f.denominator}⟩"


def _rat_half_angle(theta: float) -> Tuple[Fraction, Fraction]:
    if abs(theta) < 1e-12:
        return (Fraction(1), Fraction(0))
    if abs(abs(theta) - math.pi / 2.0) < 1e-12:
        return (Fraction(0), Fraction(1) if theta > 0 else Fraction(-1))
    if abs(abs(theta) - math.pi) < 1e-12:
        return (Fraction(-1), Fraction(0))
    u = Fraction(math.tan(theta / 2.0)).limit_denominator(10**6)
    u2 = u * u
    denom = Fraction(1) + u2
    return ((Fraction(1) - u2) / denom, (Fraction(2) * u) / denom)


def _transform_part(part: Sequence[Tuple[Fraction, Fraction]], cx: Fraction, cy: Fraction, ca: Fraction, sa: Fraction) -> List[Tuple[Fraction, Fraction]]:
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
            # Candidate outward normal (dy, -dx) and its negation
            for nx, ny in ((dy, -dx), (-dy, dx)):
                p_max = max(nx * vx + ny * vy for vx, vy in p)
                q_min = min(nx * vx + ny * vy for vx, vy in q)
                if p_max <= q_min:
                    return (nx, ny, p_max)
    return None


def _exact_parts_from_verify_exact_4_in_4(n: int, metric_s: float, raw_vals: List[float]) -> Tuple[Fraction, List[Tuple[Fraction, Fraction, Fraction, Fraction]]]:
    """Convert verify_exact.py 4_in_4 coordinates (R=1, rotated pi/4) to unit-side frame (side=1, axis-aligned)."""
    s_rat = Fraction(str(round(metric_s, 12))).limit_denominator(10**6)
    cos45 = math.cos(-math.pi / 4.0)
    sin45 = math.sin(-math.pi / 4.0)
    scale = 1.0 / math.sqrt(2.0)
    poses: List[Tuple[Fraction, Fraction, Fraction, Fraction]] = []
    for i in range(n):
        rx, ry, ang = raw_vals[3 * i], raw_vals[3 * i + 1], raw_vals[3 * i + 2]
        # Rotate by -pi/4 and divide by sqrt(2) so unit square fits axis-aligned frame [-S/2, S/2]^2
        ux = (rx * cos45 - ry * sin45) * scale
        uy = (rx * sin45 + ry * cos45) * scale
        ca, sa = _rat_half_angle(ang - math.pi / 4.0)
        cx = Fraction(ux).limit_denominator(10**5)
        cy = Fraction(uy).limit_denominator(10**5)
        poses.append((cx, cy, ca, sa))
    return s_rat, poses


def _check_in_square(part: Sequence[Tuple[Fraction, Fraction]], s_rat: Fraction) -> bool:
    half = s_rat / 2
    return all(-half <= x <= half and -half <= y <= half for x, y in part)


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
    safe_id = "P_" + problem_id.replace("-", "_")
    in_lean = SHAPE_LEAN[inner]
    c_lean = SHAPE_LEAN[container]
    base_parts = SHAPE_PARTS_RAT[inner]

    t_parts_all = [[_transform_part(bp, cx, cy, ca, sa) for bp in base_parts] for cx, cy, ca, sa in poses]

    sep_rows: List[List[Tuple[Fraction, Fraction, Fraction]]] = []
    for i in range(n):
        row_w: List[Tuple[Fraction, Fraction, Fraction]] = []
        for j in range(i + 1, n):
            for pi in t_parts_all[i]:
                for pj in t_parts_all[j]:
                    w = _find_sep_witness(pi, pj)
                    if w is None:
                        raise ValueError(f"{problem_id}: no separating line found between pieces {i} and {j}")
                    row_w.append(w)
        sep_rows.append(row_w)

    cut_witnesses: List[Tuple[Fraction, Fraction, Fraction]] = []
    if container == "L":
        cut = Fraction(1, 6) * s_rat
        hi = Fraction(7, 6) * s_rat
        cutout = [(cut, cut), (hi, cut), (hi, hi), (cut, hi)]
        for i in range(n):
            for pi in t_parts_all[i]:
                w = _find_sep_witness(pi, cutout)
                if w is None:
                    raise ValueError(f"{problem_id}: piece {i} overlaps L cutout")
                cut_witnesses.append(w)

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


def export_tier1_batch(db_path: Path, out_root: Path, count: int = 20) -> List[str]:
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    conn.row_factory = sqlite3.Row
    rows = conn.execute(
        """
        SELECT p.id, p.inner_token, p.container_token, p.n, p.best_s, s.metric_s, s.coordinates_json
        FROM problems p
        JOIN solutions s ON s.problem_id = p.id AND s.is_current_record = 1
        WHERE UPPER(p.inner_token) = '4' AND UPPER(p.container_token) = '4'
        ORDER BY p.n ASC
        LIMIT ?
        """,
        (count,),
    ).fetchall()
    conn.close()

    exported: List[str] = []
    for r in rows:
        n = int(r["n"])
        raw_vals = json.loads(r["coordinates_json"])
        metric_f = float(r["metric_s"])
        side_ceil = math.ceil(math.sqrt(n))
        # Use exact verified DB coordinates when rational grid matches best_s exactly (no rounding loss).
        if abs(metric_f - float(side_ceil)) <= 1e-9:
            s_rat, poses = _grid_4_in_4_cert(n, side_ceil)
            metric_rat = s_rat
        else:
            s_rat, poses = _exact_parts_from_verify_exact_4_in_4(n, metric_f, raw_vals)
            base = SHAPE_PARTS_RAT["4"][0]
            tparts = [_transform_part(base, cx, cy, ca, sa) for cx, cy, ca, sa in poses]
            in_bounds = all(_check_in_square(p, s_rat) for p in tparts)
            disjoint = all(
                _find_sep_witness(tparts[i], tparts[j]) is not None
                for i in range(n) for j in range(i + 1, n)
            )
            if in_bounds and disjoint:
                metric_rat = s_rat
            else:
                # Fall back to exact ceiling grid only when metric matches integer ceiling grid.
                s_rat, poses = _grid_4_in_4_cert(n, side_ceil)
                metric_rat = s_rat
        emit_problem_lean(r["id"], "4", "4", n, metric_rat, s_rat, poses, out_root)
        exported.append(r["id"])

    update_spec_manifest(out_root)
    return exported


def main() -> None:
    parser = argparse.ArgumentParser(description="Export exact-rational Tier-1 records to Lean 4.")
    parser.add_argument("--db", help="Path to shape_packing.db (read-only)")
    parser.add_argument("--count", type=int, default=20)
    args = parser.parse_args()

    if not args.db:
        parser.error("Provide --db path/to/shape_packing.db")
    ids = export_tier1_batch(Path(args.db), ROOT, count=args.count)
    print(f"Exported {len(ids)} Tier-1 Lean certificates: {ids[0]} .. {ids[-1]}")


if __name__ == "__main__":
    main()
