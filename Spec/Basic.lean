namespace ShapePacking

/-- Kernel-friendly exact rational number `num / den` (`den > 0`).
Avoids `Rat`'s `Nat.gcd` normalization so `decide` checks exact arithmetic
in the pure Lean 4 kernel with zero `native_decide` and zero Mathlib. -/
structure Q where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1⟩
def zero : Q := ⟨0, 1⟩
def one : Q := ⟨1, 1⟩

def isValid (a : Q) : Bool := a.den > 0

def add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def sub (a b : Q) : Q := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def neg (a : Q) : Q := ⟨-a.num, a.den⟩

def beq (a b : Q) : Bool := a.isValid && b.isValid && (a.num * b.den == b.num * a.den)
def ble (a b : Q) : Bool := a.isValid && b.isValid && decide (a.num * b.den ≤ b.num * a.den)
def blt (a b : Q) : Bool := a.isValid && b.isValid && decide (a.num * b.den < b.num * a.den)
def bne (a b : Q) : Bool := a.isValid && b.isValid && (a.num * b.den != b.num * a.den)

end Q

/-- 2D point over exact rationals `Q`. -/
structure Vec2 where
  x : Q
  y : Q
  deriving Repr, DecidableEq

/-- Rigid pose with exact rational rotation `(ca, sa)` on the unit circle. -/
structure Pose where
  cx : Q
  cy : Q
  ca : Q
  sa : Q
  deriving Repr, DecidableEq

def Pose.valid (p : Pose) : Bool :=
  p.cx.isValid && p.cy.isValid && p.ca.isValid && p.sa.isValid &&
  Q.beq (Q.add (Q.mul p.ca p.ca) (Q.mul p.sa p.sa)) Q.one

def transformPoint (p : Pose) (v : Vec2) : Vec2 :=
  { x := Q.add p.cx (Q.sub (Q.mul v.x p.ca) (Q.mul v.y p.sa))
    y := Q.add p.cy (Q.add (Q.mul v.x p.sa) (Q.mul v.y p.ca)) }

def transformPart (p : Pose) (verts : List Vec2) : List Vec2 :=
  verts.map (transformPoint p)

def dotLine (nx ny : Q) (v : Vec2) : Q :=
  Q.add (Q.mul nx v.x) (Q.mul ny v.y)

/-- Non-vacuous separating-line certificate between two non-empty convex parts. -/
structure SepWitness where
  nx : Q
  ny : Q
  b  : Q
  deriving Repr, DecidableEq

def witnessValid (P Qs : List Vec2) (w : SepWitness) : Bool :=
  !P.isEmpty && !Qs.isEmpty &&
  w.nx.isValid && w.ny.isValid && w.b.isValid &&
  (Q.bne w.nx Q.zero || Q.bne w.ny Q.zero) &&
  P.all (fun v => Q.ble (dotLine w.nx w.ny v) w.b) &&
  Qs.all (fun v => Q.ble w.b (dotLine w.nx w.ny v))

def cross2 (a b c : Vec2) : Q :=
  Q.sub (Q.mul (Q.sub b.x a.x) (Q.sub c.y a.y))
        (Q.mul (Q.sub b.y a.y) (Q.sub c.x a.x))

def ccwEdges : List Vec2 → List (Vec2 × Vec2)
  | [] => []
  | a :: rest =>
    let rec go (prev : Vec2) : List Vec2 → List (Vec2 × Vec2)
      | [] => [(prev, a)]
      | cur :: more => (prev, cur) :: go cur more
    go a rest

def shoelace2 (poly : List Vec2) : Q :=
  (ccwEdges poly).foldl
    (fun acc e => Q.add acc (Q.sub (Q.mul e.1.x e.2.y) (Q.mul e.2.x e.1.y)))
    Q.zero

/-- Check that every vertex of convex part `P` lies on or inside every CCW edge of `C`. -/
def partInConvexContainer (P C : List Vec2) : Bool :=
  !P.isEmpty && (C.length ≥ 3) && Q.blt Q.zero (shoelace2 C) &&
  P.all (fun v => (ccwEdges C).all (fun e => Q.ble Q.zero (cross2 e.1 e.2 v)))

/-- Check that a convex part lies inside L outer box `[-5S/6, 7S/6]^2` and outside
the open cutout `(S/6, 7S/6)^2`, verified by an explicit separating-line witness. -/
def partInL (S : Q) (P : List Vec2) (wCut : SepWitness) : Bool :=
  let lo  := Q.mul ⟨-5, 6⟩ S
  let hi  := Q.mul ⟨7, 6⟩ S
  let cut := Q.mul ⟨1, 6⟩ S
  let cutout : List Vec2 :=
    [{ x := cut, y := cut }, { x := hi, y := cut }, { x := hi, y := hi }, { x := cut, y := hi }]
  S.isValid && Q.blt Q.zero S && !P.isEmpty &&
  P.all (fun v => Q.ble lo v.x && Q.ble v.x hi && Q.ble lo v.y && Q.ble v.y hi) &&
  witnessValid P cutout wCut

end ShapePacking
