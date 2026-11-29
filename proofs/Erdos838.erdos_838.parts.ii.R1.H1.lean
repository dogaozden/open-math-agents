import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1
import Mathlib

open Filter EuclideanGeometry Topology

theorem OMA.solution : OMA.R_Erdos838_erdos_838_parts_ii_R1.H1 := by
  intro h
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ∀ k : ℕ, 1 ≤ k → ∃ a : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      a ≤ Real.log (Erdos838.f n) / ((Nat.log 2 n : ℝ) ^ 2 * Real.log 2) ∧
      Real.log (Erdos838.f n) / ((Nat.log 2 n : ℝ) ^ 2 * Real.log 2) ≤ a + 1 / k := by
    intro k hk
    obtain ⟨p, q, N, hq, hN4, hP⟩ := h k hk
    refine ⟨p / q, N, fun n hn => ?_⟩
    obtain ⟨hlow, P0, hP0c, hP0nt, hP0up⟩ := hP n hn
    have hne : {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
        Erdos838.numConvexSubsets P = m}.Nonempty := ⟨_, P0, hP0c, hP0nt, rfl⟩
    obtain ⟨P1, hP1c, hP1nt, hP1eq⟩ := Nat.sInf_mem hne
    have hfeq : Erdos838.f n = Erdos838.numConvexSubsets P1 := by
      unfold Erdos838.f; exact hP1eq.symm
    have hfle : Erdos838.f n ≤ Erdos838.numConvexSubsets P0 := by
      unfold Erdos838.f; exact Nat.sInf_le ⟨P0, hP0c, hP0nt, rfl⟩
    have hlo : 2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.f n) ^ q := by
      rw [hfeq]; exact hlow P1 hP1c hP1nt
    have hup : (Erdos838.f n) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2) :=
      le_trans (Nat.pow_le_pow_left hfle _) hP0up
    have hf1 : 1 ≤ Erdos838.f n := by
      by_contra h0
      push_neg at h0
      have hz : Erdos838.f n = 0 := by omega
      rw [hz, zero_pow (by omega)] at hlo
      have := Nat.one_le_two_pow (n := p * (Nat.log 2 n) ^ 2)
      omega
    have hL : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hLR : (2 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL
    have hy : 0 < (Nat.log 2 n : ℝ) ^ 2 * Real.log 2 := by positivity
    have hF : (1 : ℝ) ≤ (Erdos838.f n : ℝ) := by exact_mod_cast hf1
    have hFpos : (0 : ℝ) < (Erdos838.f n : ℝ) := by linarith
    have hlo' : (p : ℝ) * ((Nat.log 2 n : ℝ) ^ 2 * Real.log 2) ≤
        q * Real.log (Erdos838.f n) := by
      have h1 : ((2 : ℝ) ^ (p * (Nat.log 2 n) ^ 2)) ≤ (Erdos838.f n : ℝ) ^ q := by
        exact_mod_cast hlo
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    have hup' : (k : ℝ) * q * Real.log (Erdos838.f n) ≤
        ((k : ℝ) * p + q) * ((Nat.log 2 n : ℝ) ^ 2 * Real.log 2) := by
      have h1 : (Erdos838.f n : ℝ) ^ (k * q) ≤ (2 : ℝ) ^ ((k * p + q) * (Nat.log 2 n) ^ 2) := by
        exact_mod_cast hup
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    constructor
    · rw [div_le_div_iff₀ hqR hy]
      linarith
    · have e : (p : ℝ) / q + 1 / k = ((k : ℝ) * p + q) / ((k : ℝ) * q) := by
        rw [div_add_div _ _ hqR.ne' hkR.ne']
        congr 1 <;> ring
      rw [e, div_le_div_iff₀ hy (by positivity)]
      linarith
  set hs : ℕ → ℝ := fun n => Real.log (Erdos838.f n) / ((Nat.log 2 n : ℝ) ^ 2 * Real.log 2)
    with hsdef
  have hcauchy : CauchySeq hs := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := Nat.cast_pos.mp hkpos
    have hkε : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hε] at hk
      rw [div_lt_iff₀ hkpos]
      linarith
    obtain ⟨a, N, hN⟩ := hb k hk1
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    obtain ⟨h3, h4⟩ := hN N le_rfl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  set r : ℕ → ℝ := fun n => (Nat.log 2 n : ℝ) * Real.log 2 / Real.log n with hrdef
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - Real.log 2 / Real.log n) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := Real.log 2)).div_atTop hlogn
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hlt' : Real.log n < (Nat.log 2 n + 1 : ℝ) * Real.log 2 := by
        have := Real.log_lt_log hn0 (show (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) by exact_mod_cast hlt)
        rw [Real.log_pow] at this
        push_cast at this
        exact this
      have e1 : (Real.log n - Real.log 2) / Real.log n = 1 - Real.log 2 / Real.log n := by
        rw [sub_div, div_self hln.ne']
      rw [← e1]
      apply div_le_div_of_nonneg_right _ hln.le
      linarith
    · rw [Filter.eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hle : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hle' : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        have := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ (Nat.log 2 n)) ≤ n by exact_mod_cast hle)
        rw [Real.log_pow] at this
        exact this
      show (Nat.log 2 n : ℝ) * Real.log 2 / Real.log n ≤ 1
      rw [div_le_one hln]
      exact hle'
  refine ⟨c * (1 ^ 2 / Real.log 2), ?_⟩
  have hlim := hc.mul ((hr.pow 2).div_const (Real.log 2))
  apply hlim.congr'
  rw [EventuallyEq, Filter.eventually_atTop]
  refine ⟨4, fun n hn => ?_⟩
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hLR : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
  simp only [hsdef, hrdef]
  field_simp
