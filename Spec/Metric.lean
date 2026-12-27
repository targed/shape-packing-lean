import Spec.Basic
import Spec.Shapes

namespace ShapePacking

/-- Exact Friedman published metric `s` as a function of internal container scale `S`.
Special case: `4_in_L` publishes outer side `2 * S`, matching `docs/scale_s_and_friedman_metrics.md`. -/
def friedmanMetric (inner container : Shape) (S : Q) : Q :=
  match inner, container with
  | .square4, .lTromino => Q.mul ⟨2, 1⟩ S
  | _, _ => S

/-- Pairwise check that two convex part lists have a valid separating-line witness for every pair. -/
def allPartPairsDisjoint : List (List Vec2) → List (List Vec2) → List SepWitness → Bool
  | [], _, _ => true
  | p :: ps, qs, ws =>
    let rec checkRow : List (List Vec2) → List SepWitness → Option (List SepWitness)
      | [], rem => some rem
      | q :: qrest, w :: wrest =>
        if witnessValid p q w then checkRow qrest wrest else none
      | _ :: _, [] => none
    match checkRow qs ws with
    | some rem => allPartPairsDisjoint ps qs rem
    | none => false

/-- Check all `i < j` piece pairs using an explicit list of per-part-pair witnesses. -/
def allPiecesDisjoint (inner : Shape) (poses : List Pose) (witnesses : List (List SepWitness)) : Bool :=
  let rec outer : List Pose → List (List SepWitness) → Bool
    | [], [] => true
    | pi :: prest, wi :: wrest =>
      let partsI := (convexParts inner).map (transformPart pi)
      let rec innerLoop : List Pose → List SepWitness → Bool
        | [], _ => true
        | pj :: pjrest, ws =>
          let partsJ := (convexParts inner).map (transformPart pj)
          let need := partsI.length * partsJ.length
          if ws.length < need then false
          else
            let cur := ws.take need
            let rem := ws.drop need
            allPartPairsDisjoint partsI partsJ cur && innerLoop pjrest rem
      innerLoop prest wi && outer prest wrest
    | _, _ => false
  outer poses witnesses

/-- Check containment of every transformed convex part of every piece in `container` at scale `S`. -/
def allPiecesContained (inner container : Shape) (S : Q) (poses : List Pose) (cutWitnesses : List SepWitness) : Bool :=
  match container with
  | .lTromino =>
    let rec go : List Pose → List SepWitness → Bool
      | [], [] => true
      | pi :: prest, ws =>
        let partsI := (convexParts inner).map (transformPart pi)
        let need := partsI.length
        if ws.length < need then false
        else
          let cur := ws.take need
          let rem := ws.drop need
          let ok := (partsI.zip cur).all (fun pw => partInL S pw.1 pw.2)
          ok && go prest rem
      | _, _ => false
    go poses cutWitnesses
  | _ =>
    let cVerts := containerVerts container S
    poses.all (fun pi =>
      let partsI := (convexParts inner).map (transformPart pi)
      partsI.all (fun part => partInConvexContainer part cVerts))

/-- Executable, non-vacuous certificate checker for `AchievesMetric`. -/
def verifyCertificate
    (inner container : Shape)
    (N : Nat)
    (metricS : Q)
    (S : Q)
    (poses : List Pose)
    (sepWitnesses : List (List SepWitness))
    (cutWitnesses : List SepWitness) : Bool :=
  (N > 0) &&
  S.isValid &&
  metricS.isValid &&
  Q.blt Q.zero S &&
  (poses.length == N) &&
  Q.beq (friedmanMetric inner container S) metricS &&
  poses.all Pose.valid &&
  allPiecesDisjoint inner poses sepWitnesses &&
  allPiecesContained inner container S poses cutWitnesses

/-- Target proposition bound in `Spec/Targets/*.lean`: there exists a valid exact rational
certificate achieving `metricS` for `(inner, container, N)`. -/
def AchievesMetric (inner container : Shape) (N : Nat) (metricS : Q) : Prop :=
  ∃ (S : Q) (poses : List Pose) (sepWitnesses : List (List SepWitness)) (cutWitnesses : List SepWitness),
    verifyCertificate inner container N metricS S poses sepWitnesses cutWitnesses = true

end ShapePacking
