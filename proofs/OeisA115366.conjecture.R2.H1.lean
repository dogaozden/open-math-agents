import OMAReductions.R_OeisA115366_conjecture_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2.H1 := by
  intro h2
  have hc : CauchySeq
      (fun n : ℕ => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h2 (k + 1) (Nat.succ_pos k)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hpn, -, -, hd⟩ := hN N le_rfl n hn
    obtain ⟨hpN, -, -, -⟩ := hN N le_rfl N le_rfl
    have hpnR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hpn
    have hpNR : (0 : ℝ) < (Nat.primeCounting' (10 ^ N) : ℝ) := by exact_mod_cast hpN
    have hdR : ((k : ℝ) + 1) * |(OeisA115366.a N : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ)| ≤
        (Nat.primeCounting' (10 ^ N) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hd
      push_cast at this
      exact this
    rw [Real.dist_eq, div_sub_div _ _ hpnR.ne' hpNR.ne', abs_div,
      abs_of_pos (mul_pos hpnR hpNR)]
    have hsw : |(OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ) -
        (Nat.primeCounting' (10 ^ n) : ℝ) * (OeisA115366.a N : ℝ)| =
        |(OeisA115366.a N : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ)| := by
      rw [abs_sub_comm]
      ring_nf
    rw [hsw]
    calc |(OeisA115366.a N : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
          (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ)| /
          ((Nat.primeCounting' (10 ^ n) : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ))
        ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_div_iff₀ (mul_pos hpnR hpNR) (by positivity)]
          linarith
      _ < ε := hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨N, hN⟩ := h2 1 one_pos
  refine ⟨L, hL, ge_of_tendsto hL ?_, le_of_tendsto hL ?_⟩
  · rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hp, h177, -, -⟩ := hN n hn n hn
    have hpR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hp
    have hR : (177 : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) ≤ 100 * (OeisA115366.a n : ℝ) := by
      exact_mod_cast h177
    rw [le_div_iff₀ hpR]
    norm_num
    linarith
  · rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hp, -, h178, -⟩ := hN n hn n hn
    have hpR : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hp
    have hR : 100 * (OeisA115366.a n : ℝ) ≤ (178 : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) := by
      exact_mod_cast h178
    rw [div_le_iff₀ hpR]
    norm_num
    linarith
