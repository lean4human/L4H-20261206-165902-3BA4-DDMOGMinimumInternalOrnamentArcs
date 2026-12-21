import Target
import OrientationSearch

open DDMOGMinimumInternalOrnamentArcs

theorem DDMOGMinimumInternalOrnamentArcs.feasibleBranches_complete
    {k s m : ℕ} {orders : List ℕ} {desired : List (Arc k)}
    (hDesired : validArcs desired)
    (hAttaches : ∃ n ∈ orders, isAttachment s n desired = true) (hLength : desired.length = m)
    (pairs arcs : List (Arc k)) (hPairs : pairs.Nodup)
    (hOrdered : ∀ a ∈ pairs, a.1 < a.2)
    (hValid : validArcs arcs) (hFree : ∀ a ∈ arcs, arcKey a ∉ pairs)
    (hSub : ∀ a ∈ arcs, a ∈ desired)
    (hCoverage : ∀ a ∈ desired, a ∈ arcs ∨ arcKey a ∈ pairs) :
    feasibleByBranches s orders pairs arcs m := by
  induction pairs generalizing arcs with
  | nil =>
    have hSame (a : Arc k) : a ∈ desired ↔ a ∈ arcs := by
      refine ⟨fun ha => ?_, hSub a⟩
      simpa only [List.not_mem_nil, or_false] using hCoverage a ha
    obtain ⟨n, hn, hAttach⟩ := hAttaches
    exact ⟨⟨n, hn, (attachment_of_same_arcs hDesired.1 hValid.1 hSame).1 hAttach⟩,
      (length_of_same_arcs hDesired.1 hValid.1 hSame).symm.trans hLength⟩
  | cons p tail ih =>
    obtain ⟨u,v⟩ := p
    have hNotIn := (List.nodup_cons.mp hPairs).1
    have hLess := hOrdered (u,v) List.mem_cons_self
    have hTail := fun a ha => hOrdered a (List.mem_cons_of_mem _ ha)
    have hKeep := fun a ha ht => hFree a ha (List.mem_cons_of_mem _ ht)
    have keyForward : arcKey (u,v) = (u,v) := arcKey_of_lt hLess
    have keyReverse : arcKey (v,u) = (u,v) := (arcKey_swap (u,v)).trans keyForward
    have fromKey (a : Arc k) (ha : arcKey a = (u,v)) : a = (u,v) ∨ a = (v,u) := by
      rcases arcKey_eq_or_swap a with h | h
      · exact Or.inl (h.symm.trans ha)
      · exact Or.inr (by simpa using congrArg Prod.swap (h.symm.trans ha))
    have hExtend (chosen : Arc k) (hc : chosen ∈ desired) (hKey : arcKey chosen = (u,v))
        (hOthers : ∀ a ∈ desired, arcKey a = (u,v) → a = chosen) :
        feasibleByBranches s orders tail (chosen :: arcs) m := by
      apply ih _ (List.nodup_cons.mp hPairs).2 hTail
        (validArcs_cons hValid (hDesired.2 chosen hc).1
          (fun a ha he => hFree a ha (he.trans hKey ▸ List.mem_cons_self))) _ _ _
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simpa only [hKey] using hNotIn
        · exact hKeep a ha
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hc
        · exact hSub a ha
      · intro a ha
        rcases hCoverage a ha with hOld | hLeft
        · exact Or.inl (List.mem_cons_of_mem _ hOld)
        · rcases List.mem_cons.mp hLeft with he | hRest
          · exact Or.inl (List.mem_cons.mpr (Or.inl (hOthers a ha he)))
          · exact Or.inr hRest
    change feasibleByBranches s orders tail arcs m ∨
      feasibleByBranches s orders tail ((u,v) :: arcs) m ∨
      feasibleByBranches s orders tail ((v,u) :: arcs) m
    by_cases hForward : (u,v) ∈ desired
    · have hReverse : (v,u) ∉ desired := (hDesired.2 (u,v) hForward).2
      refine Or.inr (Or.inl (hExtend (u,v) hForward keyForward ?_))
      intro a ha hk
      rcases fromKey a hk with h | rfl
      · exact h
      · exact False.elim (hReverse ha)
    · by_cases hReverse : (v,u) ∈ desired
      · refine Or.inr (Or.inr (hExtend (v,u) hReverse keyReverse ?_))
        intro a ha hk
        rcases fromKey a hk with rfl | h
        · exact False.elim (hForward ha)
        · exact h
      · refine Or.inl (ih _ (List.nodup_cons.mp hPairs).2 hTail hValid hKeep hSub ?_)
        intro a ha
        rcases hCoverage a ha with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with hk | ht
          · rcases fromKey a hk with rfl | rfl
            · exact False.elim (hForward ha)
            · exact False.elim (hReverse ha)
          · exact Or.inr ht

theorem DDMOGMinimumInternalOrnamentArcs.fullSearchFeasibility (s k m : ℕ) :
    feasibleByBranches s (List.range (baseOrderBound k + 1)) (unorderedPairs k) [] m ↔
      FeasibleArcCount s k m := by
  constructor
  · intro h
    obtain ⟨arcs, hValid, ⟨n, _, hn⟩, hLength⟩ := feasibleBranches_sound s _
      (unorderedPairs k) [] m (unorderedPairs_nodup k) (fun a => (unorderedPairs_mem a).mp)
      (by simp [validArcs]) (by simp) h
    exact ⟨n, arcs, hValid.1, hValid.2, hn, hLength⟩
  · rintro ⟨n, arcs, hNodup, hOriented, hAttach, hLength⟩
    have hValid : validArcs arcs := ⟨hNodup, hOriented⟩
    let cutoff := baseOrderBound k
    have hWitness : ∃ t ∈ List.range (cutoff + 1), isAttachment s t arcs = true := by
      by_cases h : n ≤ cutoff
      · exact ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le h), hAttach⟩
      · exact ⟨cutoff, List.mem_range.mpr (Nat.lt_succ_self _),
          (isAttachmentAboveBound arcs hNodup (le_of_lt (Nat.lt_of_not_ge h)) le_rfl).mp
            hAttach⟩
    apply feasibleBranches_complete hValid hWitness hLength (unorderedPairs k) []
      (unorderedPairs_nodup k) (fun a => (unorderedPairs_mem a).mp) (by simp [validArcs])
      (by simp) (by simp)
    intro a ha
    exact Or.inr ((unorderedPairs_mem (arcKey a)).mpr (arcKey_lt a (hOriented a ha).1))

theorem wishpool_solution : wishpool_target_prop := by
  intro s k _hs _hk
  let feasible := FeasibleArcCount s k
  have spec : minimumSpec feasible (minimumInternalArcs s k) := by
    have branches := searchOrientations_minimum s (List.range (baseOrderBound k + 1))
      (unorderedPairs k) []
    unfold minimumInternalArcs
    cases h : searchOrientations s (List.range (baseOrderBound k + 1)) (unorderedPairs k) [] with
    | none =>
      rw [h] at branches
      intro m hm
      exact branches m ((fullSearchFeasibility s k m).2 hm)
    | some m =>
      rw [h] at branches
      exact ⟨(fullSearchFeasibility s k m).1 branches.1,
        fun a ha => branches.2 a ((fullSearchFeasibility s k a).2 ha)⟩
  revert spec
  cases h : minimumInternalArcs s k with
  | none =>
    intro hn
    constructor
    · simp only [true_iff]
      rintro ⟨m, hm⟩
      exact hn m hm
    · intro m
      constructor
      · intro he
        cases he
      · intro hm
        exact False.elim (hn m hm.1)
  | some m =>
    intro hSpec
    constructor
    · constructor
      · intro he
        cases he
      · intro hEmpty
        exact False.elim (hEmpty ⟨m, hSpec.1⟩)
    · intro a
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact hSpec
      · intro ha
        exact le_antisymm (hSpec.2 a ha.1) (ha.2 m hSpec.1)
