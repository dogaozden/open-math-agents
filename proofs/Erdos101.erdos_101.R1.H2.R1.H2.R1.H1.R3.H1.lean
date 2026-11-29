import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H1

open EuclideanGeometry
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): a fixed colour pattern on three distinct points is hit by ≥ 1/27 of all 3-colourings. -/

private lemma od_col3 {α : Type*} [Fintype α] [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (α → Fin 3)).card ≤
      27 * (Finset.univ.filter (fun χ : α → Fin 3 => χ a = 0 ∧ χ b = 1 ∧ χ c = 2)).card := by
  let D : Fin 3 × Fin 3 × Fin 3 → α → Fin 3 := fun t x =>
    if x = a then -t.1 else if x = b then 1 - t.2.1 else if x = c then 2 - t.2.2 else 0
  let f : (α → Fin 3) → (α → Fin 3) × (Fin 3 × Fin 3 × Fin 3) :=
    fun χ => (χ + D (χ a, χ b, χ c), (χ a, χ b, χ c))
  have hcard : ((Finset.univ.filter (fun χ : α → Fin 3 => χ a = 0 ∧ χ b = 1 ∧ χ c = 2)) ×ˢ
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3))).card =
      27 * (Finset.univ.filter (fun χ : α → Fin 3 => χ a = 0 ∧ χ b = 1 ∧ χ c = 2)).card := by
    rw [Finset.card_product, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro χ _
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_univ _⟩)
    have hba : b ≠ a := Ne.symm hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := Ne.symm hbc
    refine ⟨?_, ?_, ?_⟩
    · show χ a + D (χ a, χ b, χ c) a = 0
      simp only [D, if_pos rfl]
      exact add_neg_cancel _
    · show χ b + D (χ a, χ b, χ c) b = 1
      simp only [D, if_neg hba, if_pos rfl]
      exact add_sub_cancel _ _
    · show χ c + D (χ a, χ b, χ c) c = 2
      simp only [D, if_neg hca, if_neg hcb, if_pos rfl]
      exact add_sub_cancel _ _
  · intro χ _ ψ _ h
    have h1 : χ + D (χ a, χ b, χ c) = ψ + D (ψ a, ψ b, ψ c) := (Prod.mk.inj h).1
    have h2 : (χ a, χ b, χ c) = (ψ a, ψ b, ψ c) := (Prod.mk.inj h).2
    rw [h2] at h1
    exact add_right_cancel h1

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1
  intro S T hT
  classical
  have key : ∃ χ : S → Fin 3,
      T.card ≤ 27 * (T.filter (fun t => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ χ : S → Fin 3, 27 * (T.filter (fun t => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card <
        ∑ χ : S → Fin 3, T.card :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => 0, Finset.mem_univ _⟩ (fun χ _ => hcon χ)
    have hswap : ∑ χ : S → Fin 3, (T.filter (fun t => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card =
        ∑ t ∈ T, (Finset.univ.filter (fun χ : S → Fin 3 => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : ∀ t ∈ T, (Finset.univ : Finset (S → Fin 3)).card ≤
        27 * (Finset.univ.filter (fun χ : S → Fin 3 => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2)).card := by
      intro t ht
      obtain ⟨h1, h2, h3⟩ := hT t ht
      exact od_col3 t.1 t.2.1 t.2.2 h1 h2 h3
    have hsum := Finset.sum_le_sum hlow
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← hswap] at hsum
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hlt
    rw [Finset.card_univ] at hsum
    have : T.card * Fintype.card (S → Fin 3) = Fintype.card (S → Fin 3) * T.card := Nat.mul_comm _ _
    omega
  obtain ⟨χ, hχ⟩ := key
  let V : Fin 3 → Finset ℝ² := fun i =>
    (Finset.univ.filter (fun x : S => χ x = i)).map (Function.Embedding.subtype _)
  have hVS : ∀ i, V i ⊆ S := by
    intro i y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.2
  have hmem : ∀ (x : S) i, χ x = i → (x : ℝ²) ∈ V i := by
    intro x i hx
    exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro y hi hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨x', hx', hxx⟩ := Finset.mem_map.mp hj
    have hx'' : x' = x := Subtype.ext hxx
    subst hx''
    exact hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)
  refine ⟨V 0, V 1, V 2, hVS 0, hVS 1, hVS 2, hdisj 0 1 (by decide), hdisj 0 2 (by decide),
    hdisj 1 2 (by decide), T.filter (fun t => χ t.1 = 0 ∧ χ t.2.1 = 1 ∧ χ t.2.2 = 2),
    Finset.filter_subset _ _, hχ, ?_⟩
  intro t ht
  obtain ⟨_, h0, h1, h2⟩ := Finset.mem_filter.mp ht
  exact ⟨hmem _ _ h0, hmem _ _ h1, hmem _ _ h2⟩

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H1.leaf
