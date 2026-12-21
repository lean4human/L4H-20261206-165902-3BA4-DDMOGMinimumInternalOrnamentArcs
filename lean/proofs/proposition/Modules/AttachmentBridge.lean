import InterceptBound

namespace DDMOGMinimumInternalOrnamentArcs

def magnitudeList {k : ℕ} (n : ℕ) (arcs : List (Arc k)) : List ℕ :=
  ((List.finRange k).map fun v => (weight n arcs v).natAbs).eraseDups.filter (· != 0)

def magnitudeSet {k : ℕ} (n : ℕ) (arcs : List (Arc k)) : Finset ℕ :=
  (Finset.univ.image fun v => (weight n arcs v).natAbs).erase 0

theorem memMagnitudeSet {k n a : ℕ} {arcs : List (Arc k)} :
    a ∈ magnitudeSet n arcs ↔ a ≠ 0 ∧ ∃ v, (weight n arcs v).natAbs = a := by
  simp [magnitudeSet]

theorem memMagnitudeList {k n a : ℕ} {arcs : List (Arc k)} :
    a ∈ magnitudeList n arcs ↔ a ∈ magnitudeSet n arcs := by
  simp [magnitudeList, memMagnitudeSet, and_comm]

theorem eraseDupsNoRepeats (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDupsNoRepeats _⟩
    simp
termination_by xs.length
decreasing_by
  have h := List.length_filter_le (p := (fun y : ℕ => !y == x)) xs
  simp
  omega

theorem magnitudeListLength {k : ℕ} (n : ℕ) (arcs : List (Arc k)) :
    (magnitudeList n arcs).length = (magnitudeSet n arcs).card := by
  have hn : (magnitudeList n arcs).Nodup := by
    unfold magnitudeList
    exact (eraseDupsNoRepeats _).filter _
  have hSame : (magnitudeList n arcs).toFinset = magnitudeSet n arcs := by
    ext
    rw [List.mem_toFinset, memMagnitudeList]
  rw [← hSame, List.toFinset_card_of_nodup hn]

theorem magnitudeCountStable {k n m : ℕ} (arcs : List (Arc k)) (bound : ℤ)
    (bounds : ∀ v, -bound ≤ weight 0 arcs v ∧ weight 0 arcs v ≤ bound)
    (hN : 2 * bound < (n : ℤ)) (hM : 2 * bound < (m : ℤ)) :
    (magnitudeSet n arcs).card = (magnitudeSet m arcs).card := by
  classical
  have hs := weight_classes_stabilize arcs bound bounds hN hM
  have representative (a : ℕ) (ha : a ∈ magnitudeSet n arcs) : ∃ v, (weight n arcs v).natAbs = a :=
    (memMagnitudeSet.mp ha).2
  let witness := fun a ha => Classical.choose (representative a ha)
  have hWitness (a : ℕ) (ha : a ∈ magnitudeSet n arcs) :
      (weight n arcs (witness a ha)).natAbs = a :=
    Classical.choose_spec (representative a ha)
  apply Finset.card_bij (fun a ha => (weight m arcs (witness a ha)).natAbs)
  · intro a ha
    refine memMagnitudeSet.mpr ⟨?_, ⟨witness a ha, rfl⟩⟩
    have sourceNonzero : (weight n arcs (witness a ha)).natAbs ≠ 0 :=
      (hWitness a ha).symm ▸ (memMagnitudeSet.mp ha).1
    simpa only [ne_eq, Int.natAbs_eq_zero, ← (hs.1 (witness a ha)).2] using sourceNonzero
  · intro a ha b hb he
    have h := (hs.2 (witness a ha) (witness b hb)).2 he
    rwa [hWitness a ha, hWitness b hb] at h
  · intro b hb
    obtain ⟨hb', v, hv⟩ := memMagnitudeSet.mp hb
    have ha : (weight n arcs v).natAbs ∈ magnitudeSet n arcs := by
      refine memMagnitudeSet.mpr ⟨?_, ⟨v, rfl⟩⟩
      have hNonzero : (weight m arcs v).natAbs ≠ 0 := hv.symm ▸ hb'
      simpa only [ne_eq, Int.natAbs_eq_zero, (hs.1 v).2] using hNonzero
    refine ⟨_, ha, ?_⟩
    exact ((hs.2 (witness _ ha) v).1 (hWitness _ ha)).trans hv

def weightGroupSum {k : ℕ} (n : ℕ) (arcs : List (Arc k)) (w : ℤ) : ℤ :=
  ∑ v ∈ Finset.univ.filter (fun v => weight n arcs v = w), label n v

theorem sumFoldEqWeightGroup {k : ℕ} (n : ℕ) (arcs : List (Arc k)) (w : ℤ) :
    (((List.finRange k).map fun v => (label n v, weight n arcs v)).foldl
      (fun total (l,a) => total + if a == w then l else 0) 0) =
      weightGroupSum n arcs w := by
  classical
  let f : Fin k → ℤ := fun v => if weight n arcs v == w then label n v else 0
  have hFold (xs : List (Fin k)) (acc : ℤ) :
      ((xs.map fun v => (label n v, weight n arcs v)).foldl
        (fun total (l,a) => total + if a == w then l else 0) acc) =
        acc + (xs.map f).sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons v xs ih =>
      simp only [List.map_cons, List.foldl_cons, ih, List.sum_cons, f, add_assoc]
  rw [hFold, zero_add, ← List.sum_toFinset f (List.nodup_finRange k)]
  have hUniv : (List.finRange k).toFinset = Finset.univ := by ext; simp
  rw [hUniv]
  simp only [f, beq_iff_eq, weightGroupSum, Finset.sum_filter]

theorem sumFoldEqWeightGroupEq {k : ℕ} (n : ℕ) (arcs : List (Arc k)) (w : ℤ) :
    (((List.finRange k).map fun v => (label n v, weight n arcs v)).foldl
      (fun total (l,a) => total + if a = w then l else 0) 0) =
      weightGroupSum n arcs w := by
  simpa only [beq_iff_eq] using sumFoldEqWeightGroup n arcs w

theorem attachmentCriterion {k : ℕ} (s n : ℕ) (arcs : List (Arc k)) :
    isAttachment s n arcs = true ↔
      (magnitudeSet n arcs).card = s ∧
        ∀ v, weight n arcs v ≠ 0 →
          (weight n arcs v).natAbs ≤ n ∧
          weightGroupSum n arcs (weight n arcs v) =
            weightGroupSum n arcs (-weight n arcs v) := by
  simp only [isAttachment, List.map_map, Function.comp_def]
  change (((magnitudeList n arcs).length == s) && (magnitudeList n arcs).all _) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, magnitudeListLength,
    List.all_eq_true, memMagnitudeList, decide_eq_true_eq, sumFoldEqWeightGroupEq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h v hv
    have hmem : (weight n arcs v).natAbs ∈ magnitudeSet n arcs :=
      memMagnitudeSet.mpr ⟨fun hz => hv (Int.natAbs_eq_zero.mp hz), v, rfl⟩
    obtain ⟨ha,hb⟩ := h (weight n arcs v).natAbs hmem
    refine ⟨ha, ?_⟩
    have hSign : ((weight n arcs v).natAbs : ℤ) = weight n arcs v ∨
        ((weight n arcs v).natAbs : ℤ) = -weight n arcs v := by omega
    rcases hSign with hp | hp
    · simpa only [hp] using hb
    · simpa only [hp, neg_neg] using hb.symm
  · intro h a ha
    obtain ⟨ha, v, hv⟩ := memMagnitudeSet.mp ha
    have hNonzero : weight n arcs v ≠ 0 := fun hv₀ => ha (hv ▸ Int.natAbs_eq_zero.mpr hv₀)
    obtain ⟨ha₁, ha₂⟩ := h v hNonzero
    have hSign : (a : ℤ) = weight n arcs v ∨ (a : ℤ) = -weight n arcs v := by omega
    refine ⟨hv ▸ ha₁, ?_⟩
    rcases hSign with hp | hp
    · simpa only [hp] using ha₂
    · simpa only [hp, neg_neg] using ha₂.symm

theorem isAttachmentAboveBound {k s n m : ℕ} (arcs : List (Arc k))
    (hNodup : arcs.Nodup) (hn : baseOrderBound k ≤ n) (hm : baseOrderBound k ≤ m) :
    isAttachment s n arcs = true ↔ isAttachment s m arcs = true := by
  classical
  let bound := offsetSum (Finset.univ : Finset (Fin k))
  have hTotal : 2 * bound = (k : ℤ) * ((k : ℤ) + 1) := doubledTotalOffset k
  have liftOrder (t : ℕ) (ht : baseOrderBound k ≤ t) : 2 * bound < (t : ℤ) := by
    unfold baseOrderBound at ht
    have ht' : ((k * (k + 1) + 1 : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    push_cast at ht'
    linarith
  have hN := liftOrder n hn
  have hM := liftOrder m hm
  have bounds v := weightInterceptBound arcs hNodup v
  have hCount := magnitudeCountStable arcs bound bounds hN hM
  have hClasses := weight_classes_stabilize arcs bound bounds hN hM
  rw [attachmentCriterion, attachmentCriterion, hCount]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro v
  have nonzero := not_congr (hClasses.1 v).2
  have size := admissibleMagnitudeStable arcs v bound (bounds v).1 (bounds v).2 hN hM
  have balance := attachmentBalanceStable arcs v bound bounds le_rfl hN hM
  exact imp_congr nonzero (and_congr size balance)

end DDMOGMinimumInternalOrnamentArcs
