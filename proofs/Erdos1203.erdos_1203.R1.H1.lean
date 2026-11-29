import OMAReductions.R_Erdos1203_erdos_1203_R1
import Mathlib

open Filter Real
open scoped ArithmeticFunction.omega

namespace OMAE1203

lemma omega_split (m T : ℕ) (hm : m ≠ 0) (hT : 2 ≤ T) :
    (ω m : ℝ) ≤ T + Real.log m / Real.log T := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  set S := m.primeFactors with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p => p ≤ T)
  have hsmall : (S.filter (fun p => p ≤ T)).card ≤ T := by
    have hsub : S.filter (fun p => p ≤ T) ⊆ Finset.Icc 1 T := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hp.2⟩
    have := Finset.card_le_card hsub
    simpa using this
  set c := (S.filter (fun p => ¬ p ≤ T)).card with hc
  have hpow : T ^ c ≤ m := by
    have h1 : T ^ c ≤ ∏ p ∈ S.filter (fun p => ¬ p ≤ T), p := by
      have := Finset.pow_card_le_prod (S.filter (fun p => ¬ p ≤ T)) (fun p => p) T
        (fun p hp => by
          rw [Finset.mem_filter] at hp
          omega)
      simpa [hc] using this
    have h2 : (∏ p ∈ S.filter (fun p => ¬ p ≤ T), p) ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd m)
    exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h2)
  have hTpos : (0 : ℝ) < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hcle : (c : ℝ) ≤ Real.log m / Real.log T := by
    rw [le_div_iff₀ hTpos]
    have hTr : (0 : ℝ) < (T : ℝ) ^ c := by positivity
    have hle : ((T : ℝ) ^ c) ≤ (m : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log hTr hle
    rwa [Real.log_pow] at this
  have hcard : (S.card : ℝ) = (S.filter (fun p => p ≤ T)).card + c := by
    rw [hc]; exact_mod_cast hsplit.symm
  rw [hcard]
  have : ((S.filter (fun p => p ≤ T)).card : ℝ) ≤ T := by exact_mod_cast hsmall
  linarith

/-- The terms of the supremum defining `F`. -/
noncomputable def f (n k : ℕ) : ℝ :=
  (ω (n + k) : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))

lemma f_le (n k : ℕ) : f n k ≤ 6 + 2 * Real.log (n + 1) := by
  have hlogn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  by_cases hk : k ≤ 2
  · -- here log k ≤ log 2 < 1, so the factor is ≤ 0
    have hfac : Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤ 0 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp
      · have hk2 : k = 2 := by omega
        subst hk2
        have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have h2' : Real.log 2 < 1 := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
          have h3 := Real.log_two_lt_d9
          linarith
        have : Real.log (Real.log 2) < 0 := Real.log_neg h2 h2'
        push_cast
        exact div_nonpos_of_nonpos_of_nonneg this.le h2.le
    unfold f
    have : (0 : ℝ) ≤ ω (n + k) := Nat.cast_nonneg _
    nlinarith
  push_neg at hk
  set x := Real.log (k : ℝ) with hx
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 < x := by
    rw [hx]
    have he := Real.exp_one_lt_d9
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  set T := ⌈Real.sqrt x⌉₊ with hT
  have hsq1 : 1 < Real.sqrt x := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hx1
  have hTge : Real.sqrt x ≤ T := Nat.le_ceil _
  have hTle : (T : ℝ) < Real.sqrt x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hT2 : 2 ≤ T := by
    have : (1 : ℝ) < T := lt_of_lt_of_le hsq1 hTge
    exact_mod_cast this
  have hm : n + k ≠ 0 := by omega
  have hsplit := omega_split (n + k) T hm hT2
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  -- log T ≥ log x / 2
  have hlogT : Real.log x / 2 ≤ Real.log T := by
    rw [← Real.log_sqrt hx0.le]
    exact Real.log_le_log (by linarith) hTge
  have hlogTpos : 0 < Real.log T := by linarith
  -- log x ≤ 2 sqrt x
  have hlxle : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x by linarith)
    rw [Real.log_sqrt hx0.le] at h
    linarith
  -- log (n+k) ≤ log (n+1) + x
  have hlogm : Real.log ((n + k : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 1) + x := by
    rw [hx, ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by push_cast; linarith)
    push_cast
    nlinarith
  have hlogm0 : 0 ≤ Real.log ((n + k : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  -- assemble
  unfold f
  rw [← hx]
  have hω0 : (0 : ℝ) ≤ ω (n + k) := Nat.cast_nonneg _
  have hq : 0 ≤ Real.log x / x := div_nonneg hlx.le hx0.le
  calc (ω (n + k) : ℝ) * (Real.log x / x)
      ≤ (T + Real.log ((n + k : ℕ) : ℝ) / Real.log T) * (Real.log x / x) :=
        mul_le_mul_of_nonneg_right hsplit hq
    _ = T * Real.log x / x + (Real.log ((n + k : ℕ) : ℝ) / Real.log T) * (Real.log x / x) := by ring
    _ ≤ 4 + 2 * (Real.log ((n : ℝ) + 1) + x) / x := by
        gcongr ?_ + ?_
        · rw [div_le_iff₀ hx0]
          have : (T : ℝ) ≤ 2 * Real.sqrt x := by linarith
          calc (T : ℝ) * Real.log x ≤ (2 * Real.sqrt x) * (2 * Real.sqrt x) := by
                apply mul_le_mul this hlxle hlx.le (by positivity)
            _ = 4 * x := by rw [show (2 * Real.sqrt x) * (2 * Real.sqrt x) = 4 * (Real.sqrt x * Real.sqrt x) by ring, hsx]
        · have h1 : Real.log ((n + k : ℕ) : ℝ) / Real.log T ≤ Real.log ((n + k : ℕ) : ℝ) / (Real.log x / 2) :=
            div_le_div_of_nonneg_left hlogm0 (by linarith) hlogT
          calc (Real.log ((n + k : ℕ) : ℝ) / Real.log T) * (Real.log x / x)
              ≤ (Real.log ((n + k : ℕ) : ℝ) / (Real.log x / 2)) * (Real.log x / x) :=
                mul_le_mul_of_nonneg_right h1 hq
            _ = 2 * Real.log ((n + k : ℕ) : ℝ) / x := by field_simp
            _ ≤ 2 * (Real.log ((n : ℝ) + 1) + x) / x := by
                apply div_le_div_of_nonneg_right _ hx0.le
                linarith
    _ = 6 + 2 * Real.log ((n : ℝ) + 1) / x := by field_simp; ring
    _ ≤ 6 + 2 * Real.log ((n : ℝ) + 1) := by
        have : 2 * Real.log ((n : ℝ) + 1) / x ≤ 2 * Real.log ((n : ℝ) + 1) := by
          rw [div_le_iff₀ hx0]; nlinarith
        linarith

lemma bdd (n : ℕ) : BddAbove (Set.range (f n)) :=
  ⟨6 + 2 * Real.log (n + 1), by rintro _ ⟨k, rfl⟩; exact f_le n k⟩

lemma F_eq (n : ℕ) : Erdos1203.F n = ⨆ k : ℕ, f n k := rfl

/-- The key lower bound: `log (log k) ≥ (LL + 1) / 64` for `k ≥ 3`. -/
lemma loglog_ge (k : ℕ) (hk : 3 ≤ k) :
    ((Nat.log 2 (Nat.log 2 k) : ℝ) + 1) / 64 ≤ Real.log (Real.log k) := by
  set L := Nat.log 2 k with hL
  set LL := Nat.log 2 L with hLL
  have hk0 : k ≠ 0 := by omega
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  have h2L : 2 ^ L ≤ k := Nat.pow_log_le_self 2 hk0
  have h2LL : 2 ^ LL ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 < Real.log k := by
    have he := Real.exp_one_lt_d9
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith
  rcases Nat.eq_zero_or_pos LL with h0 | hpos
  · -- LL = 0: use log 3 ≥ log 2 + 1/3
    rw [h0]
    have hl3 : Real.log 2 + 1 / 3 ≤ Real.log k := by
      have h32 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 / 2 by norm_num)
      have : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h3k : Real.log 3 ≤ Real.log k := Real.log_le_log (by norm_num) hkr
      norm_num at h32
      linarith
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < Real.log k by linarith)
    have hinv : (Real.log k)⁻¹ ≤ 1 / (Real.log 2 + 1 / 3) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by linarith) hl3
    have : 1 / (Real.log 2 + 1 / 3) ≤ 0.975 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    push_cast
    linarith
  · -- LL ≥ 1: log k ≥ 2^LL * log 2, so log (log k) ≥ LL * log 2 + log (log 2)
    have hkpow : (2 : ℝ) ^ (2 ^ LL) ≤ k := by
      have : 2 ^ (2 ^ LL) ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) h2LL) h2L
      exact_mod_cast this
    have hlk : (2 : ℝ) ^ LL * Real.log 2 ≤ Real.log k := by
      have := Real.log_le_log (by positivity) hkpow
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hll : (LL : ℝ) * Real.log 2 + Real.log (Real.log 2) ≤ Real.log (Real.log k) := by
      have h1 : Real.log ((2 : ℝ) ^ LL * Real.log 2) ≤ Real.log (Real.log k) :=
        Real.log_le_log (by positivity) hlk
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at h1
      linarith
    have hlog2 : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have hinv : (Real.log 2)⁻¹ ≤ 1.45 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have hLLr : (1 : ℝ) ≤ LL := by exact_mod_cast hpos
    nlinarith

lemma term_ge (n k M : ℕ) (hk : 3 ≤ k)
    (h : M * Nat.log 2 k ≤ (n + k).primeFactors.card * (Nat.log 2 (Nat.log 2 k) + 1)) :
    (M : ℝ) / 128 ≤ f n k := by
  set L := Nat.log 2 k with hL
  set LL := Nat.log 2 L with hLL
  have hk0 : k ≠ 0 := by omega
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2' := Real.log_two_lt_d9
  have hl2 := Real.log_two_gt_d9
  set x := Real.log (k : ℝ) with hx
  have hx1 : 1 < x := by
    have he := Real.exp_one_lt_d9
    rw [hx, ← Real.exp_lt_exp, Real.exp_log (by linarith)]
    linarith
  have hxle : x ≤ 2 * L := by
    have h1 : x < Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_lt_log (by linarith) (by exact_mod_cast hlt)
    rw [Real.log_pow] at h1
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    push_cast at h1
    nlinarith
  have hlog := loglog_ge k hk
  rw [← hx] at hlog
  have hω : (ω (n + k) : ℝ) = (n + k).primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have hhr : (M : ℝ) * L ≤ ((n + k).primeFactors.card : ℝ) * (LL + 1) := by exact_mod_cast h
  unfold f
  rw [← hx, hω]
  set w : ℝ := ((n + k).primeFactors.card : ℝ)
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLL0 : (0 : ℝ) ≤ LL := Nat.cast_nonneg _
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  -- M/128 * x ≤ M/128 * 2L = M L / 64 ≤ w (LL+1)/64 ≤ w log x
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have step1 : (M : ℝ) / 128 * x ≤ (M : ℝ) * L / 64 := by nlinarith
  have step2 : (M : ℝ) * L / 64 ≤ w * ((LL + 1) / 64) := by nlinarith
  have step3 : w * ((LL + 1) / 64) ≤ w * Real.log x := mul_le_mul_of_nonneg_left hlog hw0
  linarith

end OMAE1203

theorem OMA.solution : OMA.R_Erdos1203_erdos_1203_R1.H1 := by
  intro h
  rw [tendsto_atTop]
  intro b
  obtain ⟨N₀, hN⟩ := h ⌈128 * b⌉₊
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨k, hk3, hk⟩ := hN n hn
  have h1 := OMAE1203.term_ge n k ⌈128 * b⌉₊ hk3 hk
  have h2 : OMAE1203.f n k ≤ Erdos1203.F n := by
    rw [OMAE1203.F_eq]; exact le_ciSup (OMAE1203.bdd n) k
  have h3 : b ≤ (⌈128 * b⌉₊ : ℝ) / 128 := by
    have := Nat.le_ceil (128 * b)
    rw [le_div_iff₀ (by norm_num)]; linarith
  linarith
