-- Adapted from chronoai-kai, Lean4Human ornament minimum search PR 2, under CC BY 4.0.
import AffineCutoff

namespace DDMOGMinimumInternalOrnamentArcs

/-- For a fixed orientation, two orders beyond twice a common intercept
bound induce the same sign classes and the same partition by magnitude. -/
theorem weight_classes_stabilize {k n m : ℕ} (arcs : List (Arc k)) (bound : ℤ)
    (offsets : ∀ v, -bound ≤ weight 0 arcs v ∧ weight 0 arcs v ≤ bound)
    (hn : 2 * bound < (n : ℤ)) (hm : 2 * bound < (m : ℤ)) :
    (∀ v, (0 < weight n arcs v ↔ 0 < weight m arcs v) ∧
      (weight n arcs v = 0 ↔ weight m arcs v = 0)) ∧
    (∀ u v, (weight n arcs u).natAbs = (weight n arcs v).natAbs ↔
      (weight m arcs u).natAbs = (weight m arcs v).natAbs) := by
  classical
  constructor
  · intro v
    have bounds := offsets v
    have nonneg : 0 ≤ bound := by omega
    have nBig : bound < (n : ℤ) := by omega
    have mBig : bound < (m : ℤ) := by omega
    rw [weight_affine (n := n) arcs v, weight_affine (n := m) arcs v]
    exact ⟨(affine_pos_iff bounds.1 bounds.2 nBig).trans
        (affine_pos_iff bounds.1 bounds.2 mBig).symm,
      (affine_eq_zero_iff bounds.1 bounds.2 nBig).trans
        (affine_eq_zero_iff bounds.1 bounds.2 mBig).symm⟩
  · intro u v
    have bu := offsets u
    have bv := offsets v
    have same :=
      (affine_comparisons_stabilize (a := signedDegree arcs u) (c := signedDegree arcs v)
        bu.1 bu.2 bv.1 bv.2 hn hm).2
    have opposite :=
      (affine_comparisons_stabilize (a := signedDegree arcs u) (c := -(signedDegree arcs v))
        bu.1 bu.2 (show -bound ≤ -weight 0 arcs v by omega)
        (show -weight 0 arcs v ≤ bound by omega) hn hm).2
    simp only [neg_mul, ← neg_add] at opposite
    simp only [Int.natAbs_eq_natAbs_iff]
    rw [weight_affine (n := n) arcs u, weight_affine (n := n) arcs v,
      weight_affine (n := m) arcs u, weight_affine (n := m) arcs v]
    exact or_congr same opposite

end DDMOGMinimumInternalOrnamentArcs
