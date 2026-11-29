import OMAReductions.R_Erdos14_erdos_14_parts_ii_R1
import Mathlib

open Asymptotics Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_ii_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  obtain ⟨N₀, hN⟩ := hA m hm1
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN0 => ?_⟩
  have hU := hN N hN0
  have heq : Erdos14.nonUniqueSumCount A N =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card : ℝ) := by
    unfold Erdos14.nonUniqueSumCount
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [allUniqueSums, Prod.exists]
  rw [heq]
  generalize ((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card = X at hU ⊢
  unfold Erdos14.squareRoot
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hU' : ((m:ℝ) * X) ^ 2 ≤ N := by
    rw [mul_pow]; exact_mod_cast hU
  have h1 : (m:ℝ) * X ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hU'
  have hcm : 1 ≤ c * m := by
    rw [div_lt_iff₀ hc] at hm
    linarith
  have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith
