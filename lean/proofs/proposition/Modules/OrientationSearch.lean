import AttachmentBridge
import SearchMinimum

namespace DDMOGMinimumInternalOrnamentArcs

def arcKey {k : ℕ} (a : Arc k) : Arc k :=
  if a.1 < a.2 then a else a.swap

def validArcs {k : ℕ} (arcs : List (Arc k)) : Prop :=
  arcs.Nodup ∧ ∀ a ∈ arcs, a.1 ≠ a.2 ∧ a.swap ∉ arcs

theorem arcKey_eq_or_swap {k : ℕ} (a : Arc k) :
    arcKey a = a ∨ arcKey a = a.swap := by
  unfold arcKey
  split <;> simp

theorem arcKey_lt {k : ℕ} (a : Arc k) (h : a.1 ≠ a.2) : (arcKey a).1 < (arcKey a).2 := by
  unfold arcKey
  split
  · assumption
  · change a.2 < a.1
    exact lt_of_le_of_ne (le_of_not_gt ‹¬a.1 < a.2›) (Ne.symm h)

theorem arcKey_of_lt {k : ℕ} {a : Arc k} (h : a.1 < a.2) : arcKey a = a := by
  simp [arcKey, h]

theorem arcKey_swap {k : ℕ} (a : Arc k) : arcKey a.swap = arcKey a := by
  rcases lt_trichotomy a.1 a.2 with h | h | h
  · simp [arcKey, h, not_lt_of_ge (le_of_lt h)]
  · obtain ⟨u,v⟩ := a
    change u = v at h
    subst v
    rfl
  · simp [arcKey, h, not_lt_of_ge (le_of_lt h)]

theorem unorderedPairs_mem {k : ℕ} (a : Arc k) :
    a ∈ unorderedPairs k ↔ a.1 < a.2 := by
  obtain ⟨u,v⟩ := a
  simp [unorderedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]

theorem unorderedPairs_nodup (k : ℕ) : (unorderedPairs k).Nodup := by
  unfold unorderedPairs
  rw [List.nodup_flatMap]
  constructor
  · intro u _
    exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) ((List.nodup_finRange k).filter _)
  · apply (List.nodup_finRange k).imp
    intro u v hne
    change List.Disjoint _ _
    intro a ha hb
    obtain ⟨u', _, hu⟩ := List.mem_map.mp ha
    obtain ⟨v', _, hv⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst (hu.trans hv.symm))

theorem validArcs_cons {k : ℕ} {a : Arc k} {arcs : List (Arc k)}
    (hValid : validArcs arcs) (hLoop : a.1 ≠ a.2)
    (hFree : ∀ b ∈ arcs, arcKey b ≠ arcKey a) :
    validArcs (a :: arcs) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => hFree a h rfl, hValid.1⟩, ?_⟩
  intro b h
  rcases List.mem_cons.mp h with rfl | hb
  · exact ⟨hLoop, fun hSwap => by
      rcases List.mem_cons.mp hSwap with hSelf | hRest
      · exact hLoop (congrArg Prod.snd hSelf)
      · exact hFree b.swap hRest (arcKey_swap b)⟩
  · refine ⟨(hValid.2 b hb).1, ?_⟩
    intro hSwap
    rcases List.mem_cons.mp hSwap with hHead | hRest
    · exact hFree b hb ((arcKey_swap b).symm.trans (congrArg arcKey hHead))
    · exact (hValid.2 b hb).2 hRest

theorem feasibleBranches_sound {k : ℕ} (s : ℕ) (orders : List ℕ) (pairs arcs : List (Arc k)) (m : ℕ)
    (hPairs : pairs.Nodup) (hOrdered : ∀ a ∈ pairs, a.1 < a.2)
    (hValid : validArcs arcs) (hFree : ∀ a ∈ arcs, arcKey a ∉ pairs)
    (h : feasibleByBranches s orders pairs arcs m) :
    ∃ out : List (Arc k), validArcs out ∧ (∃ n ∈ orders, isAttachment s n out = true) ∧
      out.length = m := by
  induction pairs generalizing arcs with
  | nil => exact ⟨arcs, hValid, h⟩
  | cons p tail ih =>
    obtain ⟨u,v⟩ := p
    have hNotIn := (List.nodup_cons.mp hPairs).1
    have hLess := hOrdered (u,v) List.mem_cons_self
    have hTail := fun a ha => hOrdered a (List.mem_cons_of_mem _ ha)
    have hKeep := fun a ha ht => hFree a ha (List.mem_cons_of_mem _ ht)
    have keyForward : arcKey (u,v) = (u,v) := arcKey_of_lt hLess
    have keyReverse : arcKey (v,u) = (u,v) := (arcKey_swap (u,v)).trans keyForward
    have step (chosen : Arc k) (hLoop : chosen.1 ≠ chosen.2)
        (hKey : arcKey chosen = (u,v)) (hStep : feasibleByBranches s orders tail (chosen :: arcs) m) :
        ∃ out : List (Arc k), validArcs out ∧ (∃ n ∈ orders, isAttachment s n out = true) ∧
          out.length = m := by
      apply ih _ (List.nodup_cons.mp hPairs).2 hTail
        (validArcs_cons hValid hLoop (fun a ha he => hFree a ha (he.trans hKey ▸ List.mem_cons_self))) _ hStep
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa only [hKey] using hNotIn
      · exact hKeep a ha
    change feasibleByBranches s orders tail arcs m ∨
      feasibleByBranches s orders tail ((u,v) :: arcs) m ∨
      feasibleByBranches s orders tail ((v,u) :: arcs) m at h
    rcases h with h | h | h
    · exact ih _ (List.nodup_cons.mp hPairs).2 hTail hValid hKeep h
    · exact step (u,v) (ne_of_lt hLess) keyForward h
    · exact step (v,u) (ne_of_gt hLess) keyReverse h

theorem attachment_of_same_arcs {k s n : ℕ} {arcs out : List (Arc k)}
    (hArcs : arcs.Nodup) (hOut : out.Nodup) (hSame : ∀ a, a ∈ arcs ↔ a ∈ out) :
      isAttachment s n arcs = true ↔ isAttachment s n out = true := by
  classical
  have hW (v : Fin k) : weight n arcs v = weight n out v := by
    rw [weightFinsetBalance arcs hArcs v, weightFinsetBalance out hOut v]
    simp only [hSame]
  rw [attachmentCriterion, attachmentCriterion]
  simp only [magnitudeSet, weightGroupSum, hW]

theorem length_of_same_arcs {k : ℕ} {arcs out : List (Arc k)}
    (hArcs : arcs.Nodup) (hOut : out.Nodup) (hSame : ∀ a, a ∈ arcs ↔ a ∈ out) :
    arcs.length = out.length := by
  have hSet : arcs.toFinset = out.toFinset := by ext; simpa only [List.mem_toFinset] using hSame _
  rw [← List.toFinset_card_of_nodup hArcs, ← List.toFinset_card_of_nodup hOut, hSet]

end DDMOGMinimumInternalOrnamentArcs
