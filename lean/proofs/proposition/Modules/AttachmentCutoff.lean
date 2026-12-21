import WeightGrouping

namespace DDMOGMinimumInternalOrnamentArcs

theorem admissibleMagnitudeStable {k n m : ℕ}
    (arcs : List (Arc k)) (v : Fin k) (bound : ℤ)
    (hLower : -bound ≤ weight 0 arcs v) (hUpper : weight 0 arcs v ≤ bound)
    (hN : 2 * bound < (n : ℤ)) (hM : 2 * bound < (m : ℤ)) :
    (weight n arcs v).natAbs ≤ n ↔ (weight m arcs v).natAbs ≤ m := by
  have positive :=
    (affine_comparisons_stabilize (a := 1) (c := signedDegree arcs v)
      (b := 0) (d := weight 0 arcs v) (by omega) (by omega) hLower hUpper hN hM).1
  have negative :=
    (affine_comparisons_stabilize (a := 1) (c := -signedDegree arcs v)
      (b := 0) (d := -weight 0 arcs v) (by omega) (by omega)
      (by omega) (by omega) hN hM).1
  simp only [one_mul, add_zero, neg_mul, ← neg_add, ← weight_affine] at positive negative
  have atom (t : ℕ) (w : ℤ) : w.natAbs ≤ t ↔ ¬ ((t : ℤ) < w) ∧ ¬ ((t : ℤ) < -w) := by
    omega
  rw [atom, atom, positive, negative]

theorem signedWeightPairStable {k n m : ℕ} (arcs : List (Arc k)) (u v : Fin k)
    (bound : ℤ) (bounds : ∀ t, -bound ≤ weight 0 arcs t ∧ weight 0 arcs t ≤ bound)
    (hN : 2 * bound < (n : ℤ)) (hM : 2 * bound < (m : ℤ)) :
    (weight n arcs u = weight n arcs v ↔ weight m arcs u = weight m arcs v) ∧
    (weight n arcs u = -weight n arcs v ↔ weight m arcs u = -weight m arcs v) := by
  have same :=
    (affine_comparisons_stabilize (a := signedDegree arcs u) (c := signedDegree arcs v)
      (bounds u).1 (bounds u).2 (bounds v).1 (bounds v).2 hN hM).2
  have opp :=
    (affine_comparisons_stabilize (a := signedDegree arcs u) (c := -signedDegree arcs v) (d := -weight 0 arcs v)
      (bounds u).1 (bounds u).2 (by have := (bounds v).2; omega)
      (by have := (bounds v).1; omega) hN hM).2
  simp only [neg_mul, ← neg_add, ← weight_affine] at same opp
  exact ⟨same, opp⟩

def offsetSum {k : ℕ} (S : Finset (Fin k)) : ℤ := ∑ v ∈ S, label 0 v

theorem labelSumAffine {k : ℕ} (S : Finset (Fin k)) (n : ℕ) :
    (∑ v ∈ S, label n v) = (S.card : ℤ) * (n : ℤ) + offsetSum S := by
  have point (v : Fin k) : label n v = (n : ℤ) + label 0 v := by simp [label, add_assoc]
  simp only [point, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, offsetSum]

theorem offsetSumNonneg {k : ℕ} (S : Finset (Fin k)) : 0 ≤ offsetSum S := by
  apply Finset.sum_nonneg
  intro v _
  unfold label
  positivity

theorem offsetSumLe {k : ℕ} (S : Finset (Fin k)) :
    offsetSum S ≤ offsetSum (Finset.univ : Finset (Fin k)) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
  intro v _ _
  unfold label
  positivity

theorem fixedGroupBalanceStable {k n m : ℕ} (S T : Finset (Fin k)) (bound : ℤ)
    (hTotal : offsetSum (Finset.univ : Finset (Fin k)) ≤ bound)
    (hN : 2 * bound < (n : ℤ)) (hM : 2 * bound < (m : ℤ)) :
    ((∑ v ∈ S, label n v) = ∑ v ∈ T, label n v) ↔
      ((∑ v ∈ S, label m v) = ∑ v ∈ T, label m v) := by
  have hs₀ := offsetSumNonneg S
  have ht₀ := offsetSumNonneg T
  have hs₁ := (offsetSumLe S).trans hTotal
  have ht₁ := (offsetSumLe T).trans hTotal
  simp only [labelSumAffine]
  exact (affine_comparisons_stabilize (by omega) hs₁ (by omega) ht₁ hN hM).2

theorem attachmentBalanceStable {k n m : ℕ} (arcs : List (Arc k)) (v : Fin k)
    (bound : ℤ) (bounds : ∀ u, -bound ≤ weight 0 arcs u ∧ weight 0 arcs u ≤ bound)
    (hTotal : offsetSum (Finset.univ : Finset (Fin k)) ≤ bound)
    (hN : 2 * bound < (n : ℤ)) (hM : 2 * bound < (m : ℤ)) :
    ((∑ u ∈ Finset.univ.filter (fun u => weight n arcs u = weight n arcs v), label n u) =
      ∑ u ∈ Finset.univ.filter (fun u => weight n arcs u = -weight n arcs v), label n u) ↔
    ((∑ u ∈ Finset.univ.filter (fun u => weight m arcs u = weight m arcs v), label m u) =
      ∑ u ∈ Finset.univ.filter (fun u => weight m arcs u = -weight m arcs v), label m u) := by
  classical
  have hSame : Finset.univ.filter (fun u => weight n arcs u = weight n arcs v) =
      Finset.univ.filter (fun u => weight m arcs u = weight m arcs v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (signedWeightPairStable arcs u v bound bounds hN hM).1
  have hOpp : Finset.univ.filter (fun u => weight n arcs u = -weight n arcs v) =
      Finset.univ.filter (fun u => weight m arcs u = -weight m arcs v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (signedWeightPairStable arcs u v bound bounds hN hM).2
  rw [hSame, hOpp]
  exact fixedGroupBalanceStable _ _ bound hTotal hN hM

end DDMOGMinimumInternalOrnamentArcs
