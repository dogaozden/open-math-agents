import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R1.H1 := by
  rintro ⟨q, hq, C, hC, hH⟩
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨1 / (q : ℝ), by positivity, ?_⟩
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop 7] with n hn
  obtain ⟨G, hG7, k, hk, hfree⟩ := hH n hn
  have hcl : G.cliqueNum ≤ k := by
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    by_contra hlt
    push_neg at hlt
    exact hfree.mono hlt s hs
  have hhk : Erdos813.h n ≤ k := by
    unfold Erdos813.h
    exact (Nat.sInf_le (show G.cliqueNum ∈ {k : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos813.EverySevenHasTriangle G ∧ G.cliqueNum = k} from ⟨G, hG7, rfl⟩)).trans hcl
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : (0 : ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
  have hpow : (Erdos813.h n : ℝ) ^ (2 * q) ≤ (C : ℝ) * (n : ℝ) ^ (q - 2) := by
    have h1 : (Erdos813.h n) ^ (2 * q) ≤ C * n ^ (q - 2) :=
      (Nat.pow_le_pow_left hhk _).trans hk
    exact_mod_cast h1
  have h2q : (2 * q) ≠ 0 := by omega
  have hroot : (Erdos813.h n : ℝ) ≤ ((C : ℝ) * (n : ℝ) ^ (q - 2)) ^ (((2 * q : ℕ) : ℝ)⁻¹) := by
    calc (Erdos813.h n : ℝ) = ((Erdos813.h n : ℝ) ^ (2 * q)) ^ (((2 * q : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast hx0 h2q).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hsplit : ((C : ℝ) * (n : ℝ) ^ (q - 2)) ^ (((2 * q : ℕ) : ℝ)⁻¹) =
      (C : ℝ) ^ (((2 * q : ℕ) : ℝ)⁻¹) * (n : ℝ) ^ (1 / 2 - 1 / (q : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) (q - 2),
      ← Real.rpow_mul hn0]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast
    field_simp <;> ring
  have hCle : (C : ℝ) ^ (((2 * q : ℕ) : ℝ)⁻¹) ≤ C := by
    have hle1 : (((2 * q : ℕ) : ℝ)⁻¹) ≤ 1 := by
      apply inv_le_one_of_one_le₀
      push_cast
      linarith
    calc (C : ℝ) ^ (((2 * q : ℕ) : ℝ)⁻¹) ≤ (C : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hCR hle1
      _ = C := Real.rpow_one _
  rw [Real.norm_of_nonneg hx0, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  calc (Erdos813.h n : ℝ) ≤ _ := hroot
    _ = _ := hsplit
    _ ≤ (C : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hn0 _)
