import Mathlib

abbrev DDMOGMinimumInternalOrnamentArcs.Arc (k : Nat) := Fin k × Fin k

/-- Vertex `v` has label `n + 1 + v.val` after the base labels `1, ..., n`. -/
def DDMOGMinimumInternalOrnamentArcs.label {k : Nat} (n : Nat) (v : Fin k) : Int :=
  (n : Int) + (v.val : Int) + 1

def DDMOGMinimumInternalOrnamentArcs.weight {k : Nat} (n : Nat) (arcs : List (Arc k)) (v : Fin k) : Int :=
  arcs.foldl (fun total (u, w) =>
    total + (if w == v then label n u else 0) - (if u == v then label n w else 0)) 0

/-- The paper's unshifted attachment, with the internal orientation already fixed.
Each nonzero weight determines one cross arc to the base label of its magnitude.
Balance compares the incoming and outgoing ornament label sums at that base label. -/
def DDMOGMinimumInternalOrnamentArcs.isAttachment {k : Nat} (s n : Nat) (arcs : List (Arc k)) : Bool :=
  let vertices := (List.finRange k).map fun v => (label n v, weight n arcs v)
  let magnitudes := (vertices.map fun (_, w) => w.natAbs).eraseDups.filter (· != 0)
  let sumAt := fun w : Int =>
    vertices.foldl (fun total (ℓ, v) => total + if v == w then ℓ else 0) (0 : Int)
  magnitudes.length == s && magnitudes.all (fun i =>
    i <= n && sumAt (i : Int) == sumAt (-(i : Int)))

/-- The base order is unrestricted. Its internal arcs cancel from the balance
conditions, and an edgeless base realizes any admissible attachment. -/
def DDMOGMinimumInternalOrnamentArcs.FeasibleArcCount (s k m : Nat) : Prop :=
  ∃ (n : Nat) (arcs : List (Arc k)),
    arcs.Nodup ∧
    (∀ a ∈ arcs, a.1 ≠ a.2 ∧ (a.2, a.1) ∉ arcs) ∧
    isAttachment s n arcs = true ∧ arcs.length = m

/-- Twice the sum of the ornament label offsets, plus one. Beyond this bound
the affine weight comparisons and the balance equations stabilize. -/
def DDMOGMinimumInternalOrnamentArcs.baseOrderBound (k : Nat) : Nat := k * (k + 1) + 1

def DDMOGMinimumInternalOrnamentArcs.unorderedPairs (k : Nat) : List (Arc k) :=
  (List.finRange k).flatMap fun u =>
    ((List.finRange k).filter fun v => u < v).map fun v => (u, v)

def DDMOGMinimumInternalOrnamentArcs.searchOrientations {k : Nat} (s : Nat) (orders : List Nat) :
    List (Arc k) → List (Arc k) → Option Nat
  | [], arcs =>
    if orders.any (fun n => isAttachment s n arcs) then some arcs.length else none
  | (u, v) :: pairs, arcs =>
    let candidates := [searchOrientations s orders pairs arcs,
      searchOrientations s orders pairs ((u, v) :: arcs),
      searchOrientations s orders pairs ((v, u) :: arcs)]
    (candidates.filterMap id).min?

/-- An explicit finite computation of the answer, with `none` for infeasible pairs. -/
def DDMOGMinimumInternalOrnamentArcs.minimumInternalArcs (s k : Nat) : Option Nat :=
  searchOrientations s (List.range (baseOrderBound k + 1)) (unorderedPairs k) []

open DDMOGMinimumInternalOrnamentArcs in
def wishpool_target_prop : Prop :=
  ∀ s k : Nat, 0 < s → 0 < k →
    (minimumInternalArcs s k = none ↔ ¬ ∃ m, FeasibleArcCount s k m) ∧
    (∀ m, minimumInternalArcs s k = some m ↔
      FeasibleArcCount s k m ∧ ∀ a, FeasibleArcCount s k a → m ≤ a)
