import OMAReductions.R_Erdos14_erdos_14_parts_i_R1
import Mathlib

open Asymptotics Filter

namespace OMAD14

lemma card_eq (A : Set ℕ) (N : ℕ)
    [DecidablePred (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
      ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))] :
    ((Finset.Icc 1 N).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
      ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card =
    (Set.Icc 1 N \ allUniqueSums A).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_diff, Finset.mem_coe, Finset.mem_Icc, Set.mem_Icc,
    allUniqueSums]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨⟨a, b⟩, ha, hb, hab, hu⟩
    exact h2 ⟨a, ha, b, hb, hab, hu⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨a, ha, b, hb, hab, hu⟩
    exact h2 ⟨(a, b), ha, hb, hab, hu⟩

end OMAD14

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_i_R1.H1 := by
  intro h A ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (1 / ε))
  have hm3' : (3 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm3 : 3 ≤ m := by exact_mod_cast hm3'.le
  have hmpos : (0 : ℝ) < m := by linarith
  have hmε : 1 / (m : ℝ) < ε := by
    have h1 : 1 / ε < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hmpos]
    linarith
  obtain ⟨C, N₀, hC, hN⟩ := h A m hm3
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN' => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left hN'
  have hN1 : 1 ≤ N := le_of_max_le_right hN'
  have key := hN N hN0
  rw [OMAD14.card_eq] at key
  show ‖(N : ℝ) ^ ((1 : ℝ) / 2 - ε)‖ ≤
    (C : ℝ) * ‖(((Set.Icc 1 N \ allUniqueSums A).ncard : ℕ) : ℝ)‖
  set U := (Set.Icc 1 N \ allUniqueSums A).ncard
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) ≤ C * U := by positivity
  have k1 : (N : ℝ) ^ (m - 2) ≤ ((C : ℝ) * U) ^ (2 * m) := by exact_mod_cast key
  have k2 : ((N : ℝ) ^ (m - 2)) ^ (((2 * m : ℕ) : ℝ)⁻¹) ≤
      (((C : ℝ) * U) ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) k1 (by positivity)
  rw [Real.pow_rpow_inv_natCast hx0 (by omega)] at k2
  have k3 : ((N : ℝ) ^ (m - 2)) ^ (((2 * m : ℕ) : ℝ)⁻¹) =
      (N : ℝ) ^ (((m : ℝ) - 2) / (2 * m)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast [Nat.cast_sub (by omega : 2 ≤ m)]
    ring
  rw [k3] at k2
  have k4 : (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (N : ℝ) ^ (((m : ℝ) - 2) / (2 * m)) := by
    apply Real.rpow_le_rpow_of_exponent_le hNR
    have e : ((m : ℝ) - 2) / (2 * m) = 1 / 2 - 1 / m := by
      field_simp
    rw [e]
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact k4.trans k2
