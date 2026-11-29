import OMAReductions.R_Erdos995_erdos_995_R1
import Mathlib

open Filter MeasureTheory

lemma OMAR995.natlog_le (N : ℕ) (hN : 2 ≤ N) (hLL : 1 ≤ Real.log (Real.log N)) :
    (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 3 * Real.log (Real.log N) := by
  set M := Nat.log 2 N with hMdef
  have hM1 : 1 ≤ M := Nat.log_pos (by norm_num) hN
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  -- (Nat.log 2 k : ℝ) * log 2 ≤ log k for k ≥ 1
  have key : ∀ k : ℕ, 1 ≤ k → (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    intro k hk
    have h := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have : ((2 : ℝ) ^ (Nat.log 2 k)) ≤ k := by exact_mod_cast h
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  have h1 := key M hM1
  have h2 := key N (by omega)
  -- log M ≤ log (log N / log 2) = log log N - log log 2
  have hMle : (M : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]; exact h2
  have hlogM : Real.log M ≤ Real.log (Real.log N) - Real.log (Real.log 2) := by
    have hlNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have := Real.log_le_log hMpos hMle
    rwa [Real.log_div hlNpos.ne' (Real.log_pos one_lt_two).ne'] at this
  have hll2 : -0.5 ≤ Real.log (Real.log 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log 2 by positivity)
    have hinv : (Real.log 2)⁻¹ ≤ 1 / 0.69 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hl2.le
    linarith [show (1:ℝ) / 0.69 ≤ 1.45 by norm_num]
  have : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (Real.log N) + 0.5 := by linarith
  have h3 : (Nat.log 2 M : ℝ) * 0.69 ≤ Real.log (Real.log N) + 0.5 := by
    have : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
    nlinarith
  nlinarith

theorem OMA.solution : OMA.R_Erdos995_erdos_995_R1.H1 := by
  intro h n hn f hf hf0
  have hfin : eLpNorm f 2 (volume.restrict (Set.Icc (0:ℝ) 1)) ≠ ⊤ := hf.eLpNorm_ne_top
  set E := eLpNorm f 2 (volume.restrict (Set.Icc (0:ℝ) 1)) with hE
  set c : ℝ := E.toReal + 1 with hc_def
  have hc : 0 < c := by positivity
  set g : ℝ → ℝ := fun x => c⁻¹ * f x with hg_def
  have hgs : g = c⁻¹ • f := by funext x; simp [g, smul_eq_mul]
  have hg : MemLp g 2 (volume.restrict (Set.Icc (0:ℝ) 1)) := by rw [hgs]; exact hf.const_smul _
  have hgn : eLpNorm g 2 (volume.restrict (Set.Icc (0:ℝ) 1)) ≤ 1 := by
    rw [hgs, eLpNorm_const_smul, ← hE]
    rw [← ENNReal.ofReal_toReal hfin, Real.enorm_eq_ofReal (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_le_one]
    rw [inv_mul_le_iff₀ hc]
    linarith
  have hg0 : ∫ x in (0:ℝ)..1, g x = 0 := by
    simp only [g, intervalIntegral.integral_const_mul, hf0, mul_zero]
  filter_upwards [h n hn g hg hgn hg0] with α hα
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * c / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hKpos
  obtain ⟨N₀, hN₀⟩ := hα K hK1
  have hLL : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (Real.log (N : ℝ)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hLL, eventually_ge_atTop N₀, eventually_ge_atTop 2] with N hLLN hN hN2
  have hs := hN₀ N hN
  have hL := OMAR995.natlog_le N hN2 hLLN
  have hfg : Erdos995.partialSum n f α N = c * Erdos995.partialSum n g α N := by
    simp only [Erdos995.partialSum, g, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp
  set S := Erdos995.partialSum n g α N
  set L := Real.log (Real.log (N : ℝ))
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hLpos : 0 ≤ L := by linarith
  have h3 : ((K : ℝ) * |S|) ^ 2 ≤ ((N : ℝ) * Real.sqrt (3 * L)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    calc (K : ℝ) ^ 2 * S ^ 2 ≤ (N : ℝ) ^ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ) := hs
      _ ≤ (N : ℝ) ^ 2 * (3 * L) := by gcongr
  have h4 : (K : ℝ) * |S| ≤ (N : ℝ) * Real.sqrt (3 * L) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  have hs3 : Real.sqrt (3 * L) ≤ 2 * Real.sqrt L := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg L]
  rw [hfg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hc,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (N : ℝ) * Real.sqrt L)]
  have hKc : 2 * c ≤ ε * K := by rw [div_lt_iff₀ hε] at hK; linarith
  have h5 : (K : ℝ) * |S| ≤ 2 * ((N : ℝ) * Real.sqrt L) := by
    calc (K : ℝ) * |S| ≤ (N : ℝ) * Real.sqrt (3 * L) := h4
      _ ≤ (N : ℝ) * (2 * Real.sqrt L) := by gcongr
      _ = 2 * ((N : ℝ) * Real.sqrt L) := by ring
  have hX : 0 ≤ (N : ℝ) * Real.sqrt L := by positivity
  -- c|S| ≤ ε N sqrt L  ⇐  K c|S| ≤ 2c N sqrtL ≤ εK N sqrt L
  have : (K : ℝ) * (c * |S|) ≤ (K : ℝ) * (ε * ((N : ℝ) * Real.sqrt L)) := by
    nlinarith [abs_nonneg S]
  exact le_of_mul_le_mul_left this hKpos
