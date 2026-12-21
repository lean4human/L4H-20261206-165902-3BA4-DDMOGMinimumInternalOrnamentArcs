-- Adapted from chronoai-kai, Lean4Human ornament minimum search PR 2, under CC BY 4.0.
import Target

namespace DDMOGMinimumInternalOrnamentArcs

/-- Feasible lengths for a fixed list of base orders, a remaining list of
unordered pairs, and arcs already chosen. -/
def feasibleByBranches {k : ℕ} (s : ℕ) (orders : List ℕ) :
    List (Arc k) → List (Arc k) → ℕ → Prop
  | [], arcs, m => (∃ n ∈ orders, isAttachment s n arcs = true) ∧ arcs.length = m
  | (u, v) :: pairs, arcs, m =>
      feasibleByBranches s orders pairs arcs m ∨
        feasibleByBranches s orders pairs ((u, v) :: arcs) m ∨
        feasibleByBranches s orders pairs ((v, u) :: arcs) m

/-- The option records absence or an attained least value. -/
def minimumSpec (feasible : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ m, ¬ feasible m
  | some m => feasible m ∧ ∀ a, feasible a → m ≤ a

theorem minimumSpec_sound {feasible : ℕ → Prop} {answer : Option ℕ} {m : ℕ}
    (spec : minimumSpec feasible answer) (isSome : answer = some m) :
    feasible m := by
  subst answer
  exact spec.1

theorem minimumSpec_le {feasible : ℕ → Prop} {answer : Option ℕ} {m : ℕ}
    (spec : minimumSpec feasible answer) (valid : feasible m) :
    ∃ t, answer = some t ∧ t ≤ m := by
  cases answer with
  | none => exact (spec m valid).elim
  | some t => exact ⟨t, rfl, spec.2 m valid⟩

theorem minimum_three_branches {F G H : ℕ → Prop} {f g h : Option ℕ}
    (hf : minimumSpec F f) (hg : minimumSpec G g) (hh : minimumSpec H h) :
    minimumSpec (fun m => F m ∨ G m ∨ H m) (([f, g, h].filterMap id).min?) := by
  let candidates := [f, g, h].filterMap id
  have member (m : ℕ) : m ∈ candidates ↔ f = some m ∨ g = some m ∨ h = some m := by
    simp [candidates, List.mem_filterMap, eq_comm]
  have sound {m : ℕ} (included : m ∈ candidates) : F m ∨ G m ∨ H m := by
    rcases (member m).mp included with first | second | third
    · exact Or.inl (minimumSpec_sound hf first)
    · exact Or.inr (Or.inl (minimumSpec_sound hg second))
    · exact Or.inr (Or.inr (minimumSpec_sound hh third))
  have lower {m : ℕ} (ok : F m ∨ G m ∨ H m) : ∃ t ∈ candidates, t ≤ m := by
    rcases ok with first | second | third
    · obtain ⟨t, ht, bound⟩ := minimumSpec_le hf first
      exact ⟨t, (member t).mpr (Or.inl ht), bound⟩
    · obtain ⟨t, ht, bound⟩ := minimumSpec_le hg second
      exact ⟨t, (member t).mpr (Or.inr (Or.inl ht)), bound⟩
    · obtain ⟨t, ht, bound⟩ := minimumSpec_le hh third
      exact ⟨t, (member t).mpr (Or.inr (Or.inr ht)), bound⟩
  change minimumSpec (fun m => F m ∨ G m ∨ H m) candidates.min?
  cases result : candidates.min? with
  | none =>
    intro m valid
    obtain ⟨t, ht, _⟩ := lower valid
    rw [List.min?_eq_none_iff.mp result] at ht
    exact List.not_mem_nil ht
  | some m =>
    obtain ⟨mem, least⟩ := List.min?_eq_some_iff.mp result
    refine ⟨sound mem, fun t valid => ?_⟩
    obtain ⟨u, hu, hle⟩ := lower valid
    exact (least u hu).trans hle

/-- The frozen recursive search attains the exact minimum among its feasible
branches for any supplied list of candidate base orders. -/
theorem searchOrientations_minimum {k : ℕ} (s : ℕ) (orders : List ℕ)
    (pairs arcs : List (Arc k)) :
    minimumSpec (feasibleByBranches s orders pairs arcs) (searchOrientations s orders pairs arcs) := by
  induction pairs generalizing arcs with
  | nil =>
    by_cases valid : orders.any (fun n => isAttachment s n arcs) = true
    · simp only [searchOrientations, valid, ite_true, minimumSpec, feasibleByBranches]
      exact ⟨⟨List.any_eq_true.mp valid, trivial⟩, fun _ h => h.2.le⟩
    · simp only [searchOrientations, valid, minimumSpec, feasibleByBranches]
      exact fun _ h => valid (List.any_eq_true.mpr h.1)
  | cons edge rest ih =>
    obtain ⟨u, v⟩ := edge
    exact minimum_three_branches (ih arcs) (ih ((u, v) :: arcs)) (ih ((v, u) :: arcs))

end DDMOGMinimumInternalOrnamentArcs
