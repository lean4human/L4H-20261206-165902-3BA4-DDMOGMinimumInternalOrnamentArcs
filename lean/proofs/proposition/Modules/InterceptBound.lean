import AttachmentCutoff

namespace DDMOGMinimumInternalOrnamentArcs

theorem weightFinsetBalance {k n : ℕ} (arcs : List (Arc k)) (hNodup : arcs.Nodup) (v : Fin k) :
    weight n arcs v =
      (∑ u ∈ Finset.univ.filter (fun u => (u,v) ∈ arcs), label n u) -
      (∑ u ∈ Finset.univ.filter (fun u => (v,u) ∈ arcs), label n u) := by
  classical
  let incoming : Arc k → ℤ := fun a => if a.2 == v then label n a.1 else 0
  let outgoing : Arc k → ℤ := fun a => if a.1 == v then label n a.2 else 0
  have fold (l : List (Arc k)) (acc : ℤ) :
      (l.foldl (fun total (u, w) =>
        total + (if w == v then label n u else 0) - (if u == v then label n w else 0)) acc) =
        acc + (l.map incoming).sum - (l.map outgoing).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      obtain ⟨u,w⟩ := a
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, incoming, outgoing]
      ring
  rw [weight, fold, zero_add, ← List.sum_toFinset incoming hNodup, ← List.sum_toFinset outgoing hNodup]
  have hIn : ∑ a ∈ arcs.toFinset, incoming a =
      ∑ u ∈ Finset.univ.filter (fun u => (u,v) ∈ arcs), label n u := by
    simp only [incoming, beq_iff_eq, ← Finset.sum_filter]
    apply Finset.sum_nbij' Prod.fst (fun u => (u,v))
    · rintro ⟨u,w⟩ ha
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and] at ha ⊢
      simpa [ha.2] using ha.1
    · intro u hu
      simpa using hu
    · rintro ⟨u,w⟩ ha
      simp only [Finset.mem_filter] at ha
      simp [ha.2]
    · intros
      rfl
    · intros
      rfl
  have hOut : ∑ a ∈ arcs.toFinset, outgoing a =
      ∑ u ∈ Finset.univ.filter (fun u => (v,u) ∈ arcs), label n u := by
    simp only [outgoing, beq_iff_eq, ← Finset.sum_filter]
    apply Finset.sum_nbij' Prod.snd (fun u => (v,u))
    · rintro ⟨u,w⟩ ha
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and] at ha ⊢
      simpa [ha.2] using ha.1
    · intro u hu
      simpa using hu
    · rintro ⟨u,w⟩ ha
      simp only [Finset.mem_filter] at ha
      simp [ha.2]
    · intros
      rfl
    · intros
      rfl
  rw [hIn, hOut]

theorem weightInterceptBound {k : ℕ} (arcs : List (Arc k)) (hNodup : arcs.Nodup) (v : Fin k) :
    -(offsetSum (Finset.univ : Finset (Fin k))) ≤ weight 0 arcs v ∧
      weight 0 arcs v ≤ offsetSum (Finset.univ : Finset (Fin k)) := by
  rw [weightFinsetBalance arcs hNodup v]
  let incoming := Finset.univ.filter (fun u => (u,v) ∈ arcs)
  let outgoing := Finset.univ.filter (fun u => (v,u) ∈ arcs)
  change -_ ≤ offsetSum incoming - offsetSum outgoing ∧ offsetSum incoming - offsetSum outgoing ≤ _
  have h₁ := offsetSumNonneg incoming
  have h₂ := offsetSumNonneg outgoing
  have h₃ := offsetSumLe incoming
  have h₄ := offsetSumLe outgoing
  omega

theorem doubledTotalOffset (k : ℕ) :
    2 * offsetSum (Finset.univ : Finset (Fin k)) = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp [offsetSum]
  | succ k ih =>
    simp only [offsetSum, label, Nat.cast_zero, zero_add] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]

end DDMOGMinimumInternalOrnamentArcs
