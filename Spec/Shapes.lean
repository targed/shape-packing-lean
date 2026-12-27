import Spec.Basic

namespace ShapePacking

/-- Rational-vertex shapes supported in Tier 1 (zero trig / irrational constants).
Matches `scripts/verify_exact.py` in `targed/shape-packing`:
- `square4`: unit square `[-1/2, 1/2]^2` (side 1, area 1; axis-aligned frame equivalent to `4`)
- `domino`: `2 x 1` rectangle `[-1, 1] x [-1/2, 1/2]` (area 2)
- `lTromino`: 2-rectangle convex decomposition of the unit-width L-tromino (area 3) -/
inductive Shape where
  | square4
  | domino
  | lTromino
  deriving Repr, DecidableEq

/-- Convex part decomposition for each Tier-1 shape (always non-empty). -/
def convexParts : Shape → List (List Vec2)
  | .square4 =>
    [[{ x := ⟨-1, 2⟩, y := ⟨-1, 2⟩ }, { x := ⟨1, 2⟩, y := ⟨-1, 2⟩ },
      { x := ⟨1, 2⟩,  y := ⟨1, 2⟩  }, { x := ⟨-1, 2⟩, y := ⟨1, 2⟩ }]]
  | .domino =>
    [[{ x := ⟨-1, 1⟩, y := ⟨-1, 2⟩ }, { x := ⟨1, 1⟩, y := ⟨-1, 2⟩ },
      { x := ⟨1, 1⟩,  y := ⟨1, 2⟩  }, { x := ⟨-1, 1⟩, y := ⟨1, 2⟩ }]]
  | .lTromino =>
    [[{ x := ⟨-5, 6⟩, y := ⟨-5, 6⟩ }, { x := ⟨1, 6⟩, y := ⟨-5, 6⟩ },
      { x := ⟨1, 6⟩,  y := ⟨7, 6⟩  }, { x := ⟨-5, 6⟩, y := ⟨7, 6⟩ }],
     [{ x := ⟨1, 6⟩,  y := ⟨-5, 6⟩ }, { x := ⟨7, 6⟩, y := ⟨-5, 6⟩ },
      { x := ⟨7, 6⟩,  y := ⟨1, 6⟩  }, { x := ⟨1, 6⟩, y := ⟨1, 6⟩ }]]

def containerVerts (c : Shape) (S : Q) : List Vec2 :=
  let sHalf := Q.mul S ⟨1, 2⟩
  match c with
  | .square4 =>
    [{ x := Q.neg sHalf, y := Q.neg sHalf }, { x := sHalf, y := Q.neg sHalf },
     { x := sHalf,       y := sHalf       }, { x := Q.neg sHalf, y := sHalf }]
  | .domino =>
    [{ x := Q.neg S, y := Q.neg sHalf }, { x := S, y := Q.neg sHalf },
     { x := S,       y := sHalf       }, { x := Q.neg S, y := sHalf }]
  | .lTromino =>
    let lo  := Q.mul S ⟨-5, 6⟩
    let cut := Q.mul S ⟨1, 6⟩
    let hi  := Q.mul S ⟨7, 6⟩
    [{ x := lo, y := lo }, { x := hi,  y := lo  },
     { x := hi, y := cut }, { x := cut, y := cut },
     { x := cut, y := hi }, { x := lo,  y := hi  }]

theorem convexParts_nonempty (sh : Shape) : (convexParts sh).isEmpty = false := by
  cases sh <;> rfl

theorem container_unit_positive_area (c : Shape) :
    Q.blt Q.zero (shoelace2 (containerVerts c Q.one)) = true := by
  cases c <;> decide

end ShapePacking
