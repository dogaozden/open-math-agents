import OMAStatements.S_mo_406751

open OMA.S_mo_406751

private theorem cand {w p a : ℕ} (c : Counts w p a) (S : Finset (Fin p)) :
    S ∈ candidates c ↔ Common c S := by
  have h (i : Fin (w+1)) (j : Fin a) :
      (∑ b ∈ S, ((c i b j : ℤ) - c 0 b j)) = 0 ↔
        ∑ b ∈ S, c i b j = ∑ b ∈ S, c 0 b j := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast Iff.rfl
  simp only [candidates, Common, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, h]

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro w p a c S
  exact ⟨cand c S, by simp only [minimal, Finset.mem_filter, cand]⟩
