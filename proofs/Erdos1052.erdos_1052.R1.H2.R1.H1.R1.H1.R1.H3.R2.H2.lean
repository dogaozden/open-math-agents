import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2
-- Credit: @dogaozden

namespace OMA

private lemma W_one_eq_zero (W : ℕ → ℕ → ℕ)
    (hmul : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y)
    (b : ℕ) : W b 1 = 0 := by
  have h := hmul b 1 1 (by norm_num) (by norm_num)
  have h1 : (1:ℕ) * 1 = 1 := by norm_num
  rw [h1] at h
  omega

private lemma W_two_pow (W : ℕ → ℕ → ℕ)
    (hmul : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y)
    (h2 : ∀ b, W b 2 = if b = 2 then 1 else 0)
    (b : ℕ) : ∀ n : ℕ, W b (2^n) = (if b = 2 then 1 else 0) * n := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, W_one_eq_zero W hmul b]
    ring
  | succ n ih =>
    have hpos : (2:ℕ)^n ≠ 0 := by positivity
    have h := hmul b (2^n) 2 hpos (by norm_num)
    have hpow : (2:ℕ)^(n+1) = 2^n * 2 := by rw [pow_succ]
    rw [hpow, h, ih, h2 b]
    ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro W hmul h2 h3 hrec e
  refine ⟨W 2 (3^e+1) + W 3 (3^e+1) + 1, ?_⟩
  intro a he _ _ hW2 hW3 _
  omega

end OMA
