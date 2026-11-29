import OMAStatements.S_mo_271939

namespace OMA.S_mo_271939

theorem main_proof : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ S₁ : Finset (Fin n),
      S₁.card ≤ (S₁.biUnion (fun s => Finset.univ.filter (fun t => adj s t))).card) →
    ∃ w : Fin n → Fin n → ℝ, (∀ s t, 0 ≤ w s t) ∧ (∀ s t, ¬ adj s t → w s t = 0) ∧
      (∀ s, ∑ t, w s t = 1) ∧ (∀ t, ∑ s, w s t = 1) := by
  intro n adj _ hall
  obtain ⟨f, hf, hfa⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun s => Finset.univ.filter (fun t => adj s t))).1 hall
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).1 hf
  refine ⟨fun s t => if f s = t then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro s t; dsimp only; split_ifs <;> norm_num
  · intro s t hst
    have : adj s (f s) := by simpa using hfa s
    dsimp only; rw [if_neg]; rintro rfl; exact hst this
  · intro s; simp
  · intro t
    obtain ⟨s0, hs0⟩ := hbij.2 t
    rw [Finset.sum_eq_single s0]
    · simp [hs0]
    · intro b _ hb; dsimp only; rw [if_neg]; intro h; exact hb (hf (h.trans hs0.symm))
    · simp

end OMA.S_mo_271939

theorem OMA.solution : type_of% @OMA.S_mo_271939.main := OMA.S_mo_271939.main_proof
