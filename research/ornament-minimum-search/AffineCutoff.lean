import Target

namespace DDMOGMinimumInternalOrnamentArcs

/-- Beyond the intercept bound, an integer affine form with nonzero slope
has the same sign as its slope. -/
theorem affine_pos_iff {slope intercept n bound : ℤ}
    (lower : -bound ≤ intercept) (upper : intercept ≤ bound) (large : bound < n) :
    0 < slope * n + intercept ↔
      0 < slope ∨ slope = 0 ∧ 0 < intercept := by
  have boundNonneg : 0 ≤ bound := by omega
  have nNonneg : 0 ≤ n := by omega
  rcases lt_trichotomy slope 0 with negative | zero | positive
  · have slopes : slope ≤ -1 := by omega
    have product := mul_le_mul_of_nonneg_right slopes nNonneg
    constructor
    · intro impossible
      linarith
    · rintro (impossible | ⟨impossible, _⟩) <;> omega
  · simp [zero]
  · have slopes : 1 ≤ slope := by omega
    have product := mul_le_mul_of_nonneg_right slopes nNonneg
    have result : 0 < slope * n + intercept := by linarith
    simp [result, positive]

theorem affine_eq_zero_iff {slope intercept n bound : ℤ}
    (lower : -bound ≤ intercept) (upper : intercept ≤ bound) (large : bound < n) :
    slope * n + intercept = 0 ↔ slope = 0 ∧ intercept = 0 := by
  have boundNonneg : 0 ≤ bound := by omega
  have nNonneg : 0 ≤ n := by omega
  rcases lt_trichotomy slope 0 with negative | zero | positive
  · have slopes : slope ≤ -1 := by omega
    have product := mul_le_mul_of_nonneg_right slopes nNonneg
    constructor
    · intro impossible
      linarith
    · rintro ⟨impossible, _⟩
      omega
  · simp [zero]
  · have slopes : 1 ≤ slope := by omega
    have product := mul_le_mul_of_nonneg_right slopes nNonneg
    constructor
    · intro impossible
      linarith
    · rintro ⟨impossible, _⟩
      omega

/-- The comparisons used to group attachments are invariant once both
base orders exceed twice the intercept bound. -/
theorem affine_comparisons_stabilize {a b c d n m bound : ℤ}
    (bLower : -bound ≤ b) (bUpper : b ≤ bound)
    (dLower : -bound ≤ d) (dUpper : d ≤ bound)
    (nLarge : 2 * bound < n) (mLarge : 2 * bound < m) :
    (a * n + b < c * n + d ↔ a * m + b < c * m + d) ∧
    (a * n + b = c * n + d ↔ a * m + b = c * m + d) := by
  have lower : -(2 * bound) ≤ d - b := by omega
  have upper : d - b ≤ 2 * bound := by omega
  have nDifference : (c - a) * n + (d - b) = (c * n + d) - (a * n + b) := by ring
  have mDifference : (c - a) * m + (d - b) = (c * m + d) - (a * m + b) := by ring
  have less := (affine_pos_iff lower upper nLarge (slope := c - a)).trans
    (affine_pos_iff lower upper mLarge (slope := c - a)).symm
  have equal := (affine_eq_zero_iff lower upper nLarge (slope := c - a)).trans
    (affine_eq_zero_iff lower upper mLarge (slope := c - a)).symm
  rw [nDifference, mDifference, sub_pos, sub_pos] at less
  rw [nDifference, mDifference, sub_eq_zero, sub_eq_zero] at equal
  exact ⟨less, by simpa only [eq_comm] using equal⟩

end DDMOGMinimumInternalOrnamentArcs

#print axioms DDMOGMinimumInternalOrnamentArcs.affine_comparisons_stabilize

namespace DDMOGMinimumInternalOrnamentArcs

def signedDegree {k : ℕ} (arcs : List (Arc k)) (v : Fin k) : ℤ :=
  (arcs.map fun (u, w) => (if w == v then 1 else 0) - (if u == v then 1 else 0)).sum

/-- The parameter dependence of the exact list-fold weight from the
frozen target is affine, with slope the signed degree. -/
theorem weight_affine {k n : ℕ} (arcs : List (Arc k)) (v : Fin k) :
    weight n arcs v = signedDegree arcs v * (n : ℤ) + weight 0 arcs v := by
  let slope : Arc k → ℤ :=
    fun (u, w) => (if w == v then 1 else 0) - (if u == v then 1 else 0)
  let base : Arc k → ℤ :=
    fun (u, w) => (if w == v then label 0 u else 0) - (if u == v then label 0 w else 0)
  have step (arc : Arc k) (start : ℤ) :
      (let (u, w) := arc
       start + (if w == v then label n u else 0) - if u == v then label n w else 0) =
        start + (slope arc * (n : ℤ) + base arc) := by
    obtain ⟨u, w⟩ := arc
    simp only [slope, base, label, Nat.cast_zero]
    split <;> split <;> ring
  have fold (l : List (Arc k)) (start : ℤ) :
      l.foldl (fun total (u, w) =>
        total + (if w == v then label n u else 0) - (if u == v then label n w else 0)) start =
      start + (l.map slope).sum * (n : ℤ) + (l.map base).sum := by
    induction l generalizing start with
    | nil => simp
    | cons arc rest ih =>
      rw [List.foldl_cons, step, ih, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      ring
  have foldZero (l : List (Arc k)) (start : ℤ) :
      l.foldl (fun total (u, w) =>
        total + (if w == v then label 0 u else 0) - (if u == v then label 0 w else 0)) start =
      start + (l.map base).sum := by
    induction l generalizing start with
    | nil => simp
    | cons arc rest ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      obtain ⟨u,w⟩ := arc
      simp only [base]
      ring
  simp only [weight, signedDegree, fold, foldZero, zero_add, slope]

end DDMOGMinimumInternalOrnamentArcs

#print axioms DDMOGMinimumInternalOrnamentArcs.weight_affine
