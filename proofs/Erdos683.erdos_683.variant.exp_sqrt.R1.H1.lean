import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R1
import Mathlib

namespace OMAE683

lemma le_P {n k p : ℕ} (hk : k ≤ n) (hp : p.Prime) (hd : p ∣ n.choose k) :
    p ≤ Erdos683.P n k := by
  unfold Erdos683.P
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hd, (Nat.choose_pos hk).ne'⟩)

lemma two_le_P {n k : ℕ} (hk0 : 0 < k) (hkn : 2 * k ≤ n) : 2 ≤ Erdos683.P n k := by
  have h1 : n.choose k ≠ 1 := by
    rw [Ne, Nat.choose_eq_one_iff]
    omega
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
  exact hq.two_le.trans (le_P (by omega) hq hd)

end OMAE683

theorem OMA.solution : OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1.H1 := by
  rintro ⟨C, K₀, hC, hH⟩
  have hd : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hden : (0 : ℝ) < 2 * C * (K₀ + 1) := by positivity
  have hc : 0 < Real.log 2 / (2 * C * (K₀ + 1)) := div_pos hd hden
  have hcd : Real.log 2 / (2 * C * (K₀ + 1)) * (2 * C * (K₀ + 1)) = Real.log 2 :=
    div_mul_cancel₀ _ hden.ne'
  generalize Real.log 2 / (2 * C * (K₀ + 1)) = c at hc hcd
  refine ⟨c, hc, ?_⟩
  rintro n k ⟨hk0, hkn⟩
  have hkn2 : 2 * k ≤ n := by omega
  have hP2 := OMAE683.two_le_P hk0 hkn2
  have hsq : Real.sqrt k < Nat.sqrt k + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsk : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
  suffices h : (∃ M : ℕ, c * Real.sqrt k < M * Real.log 2 ∧ 2 ^ M ≤ Erdos683.P n k) ∨
      n - k + 1 < Erdos683.P n k by
    rcases h with ⟨M, h1, h2⟩ | h2
    · have he : Real.exp (c * Real.sqrt k) < 2 ^ M := by
        calc Real.exp (c * Real.sqrt k) < Real.exp (M * Real.log 2) := Real.exp_lt_exp.mpr h1
          _ = 2 ^ M := by rw [← Real.log_pow, Real.exp_log (by positivity)]
      have h2' : (2 : ℝ) ^ M ≤ Erdos683.P n k := by exact_mod_cast h2
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le he h2')
    · have h2' : (↑(n - k + 1) : ℝ) < Erdos683.P n k := by exact_mod_cast h2
      exact lt_of_le_of_lt (min_le_left _ _) h2'
  by_cases hK : K₀ ≤ k
  · obtain ⟨p, hp, hpd, hor⟩ := hH n k hK hkn2
    have hpP := OMAE683.le_P (by omega) hp hpd
    rcases hor with h | h
    · exact Or.inr (by omega)
    · left
      refine ⟨max 1 (Nat.sqrt k / C), ?_, ?_⟩
      · have hdiv : Nat.sqrt k < C * (Nat.sqrt k / C + 1) := Nat.lt_mul_div_succ _ (by omega)
        have hM : Nat.sqrt k + 1 ≤ 2 * C * max 1 (Nat.sqrt k / C) := by
          have h3 : Nat.sqrt k / C + 1 ≤ 2 * max 1 (Nat.sqrt k / C) := by omega
          calc Nat.sqrt k + 1 ≤ C * (Nat.sqrt k / C + 1) := hdiv
            _ ≤ C * (2 * max 1 (Nat.sqrt k / C)) := Nat.mul_le_mul_left C h3
            _ = 2 * C * max 1 (Nat.sqrt k / C) := by ring
        have hMr : ((Nat.sqrt k : ℕ) : ℝ) + 1 ≤ 2 * (C : ℝ) * ((max 1 (Nat.sqrt k / C) : ℕ) : ℝ) := by
          exact_mod_cast hM
        have hM1 : (1 : ℝ) ≤ (K₀ : ℝ) + 1 := by
          have := (Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀); linarith
        have hMpos : (0 : ℝ) ≤ 2 * (C : ℝ) * ((max 1 (Nat.sqrt k / C) : ℕ) : ℝ) := by positivity
        calc c * Real.sqrt k < c * (2 * (C : ℝ) * ((max 1 (Nat.sqrt k / C) : ℕ) : ℝ)) :=
              mul_lt_mul_of_pos_left (hsq.trans_le hMr) hc
          _ ≤ c * (2 * (C : ℝ) * ((max 1 (Nat.sqrt k / C) : ℕ) : ℝ) * ((K₀ : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hMpos hM1) hc.le
          _ = (c * (2 * C * (K₀ + 1))) * ((max 1 (Nat.sqrt k / C) : ℕ) : ℝ) := by ring
          _ = _ := by rw [hcd]; ring
      · rcases le_total 1 (Nat.sqrt k / C) with h1 | h1
        · rw [max_eq_right h1]; exact h.trans hpP
        · rw [max_eq_left h1]; simpa using hP2
  · push_neg at hK
    left
    refine ⟨1, ?_, by simpa using hP2⟩
    have h1 : Real.sqrt k < (K₀ : ℝ) + 1 := by
      have : ((Nat.sqrt k : ℕ) : ℝ) + 1 ≤ K₀ + 1 := by
        exact_mod_cast (by omega : Nat.sqrt k + 1 ≤ K₀ + 1)
      linarith
    have hcK : 0 ≤ c * ((K₀ : ℝ) + 1) := by positivity
    have h2 : c * ((K₀ : ℝ) + 1) * 2 ≤ Real.log 2 := by
      rw [← hcd]; nlinarith
    calc c * Real.sqrt k < c * ((K₀ : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hc
      _ ≤ ((1 : ℕ) : ℝ) * Real.log 2 := by push_cast; nlinarith
