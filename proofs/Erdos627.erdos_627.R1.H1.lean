import OMAReductions.R_Erdos627_erdos_627_R1
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_Erdos627_erdos_627_R1.H1 := by
  intro h
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => Erdos627.maxChromaticCliqueRatio n *
      ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n := ⟨_, rfl⟩
  have hlog : ∀ n : ℕ, 4 ≤ n → (2:ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by
    intro n hn
    have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    exact_mod_cast this
  have hbound : ∀ k : ℕ, 1 ≤ k → ∃ (a : ℝ) (N : ℕ), ∀ n ≥ N, a ≤ g n ∧ g n ≤ a + 1 / k := by
    intro k hk
    obtain ⟨p, q, N, hq, hN4, hN⟩ := h k hk
    refine ⟨(p:ℝ) / q, N, fun n hn => ?_⟩
    obtain ⟨hup, G0, c0, w0, hc0, hw0, hcol0, hcl0, hineq0⟩ := hN n hn
    have hn4 : 4 ≤ n := le_trans hN4 hn
    have hL := hlog n hn4
    have hL0 : (0:ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 2 := by positivity
    have hLpos : (0:ℝ) < ((Nat.log 2 n : ℕ) : ℝ) ^ 2 := by positivity
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hqpos : (0:ℝ) < q := by exact_mod_cast hq
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hω : ∀ G : SimpleGraph (Fin n), (0:ℝ) < G.cliqueNum := fun G => by
      have v : Fin n := ⟨0, by omega⟩
      have hcl : G.IsClique ((({v} : Finset (Fin n))) : Set (Fin n)) := by
        simp
      have := @SimpleGraph.IsClique.card_le_cliqueNum _ G _ {v} hcl
      simp at this
      exact_mod_cast this
    set f := Erdos627.maxChromaticCliqueRatio n with hf
    constructor
    · have hχ : c0 ≤ G0.chromaticNumber.toNat := by
        by_contra hlt
        push_neg at hlt
        obtain ⟨C⟩ := (G0.colorable_chromaticNumber_of_fintype).mono
          (show G0.chromaticNumber.toNat ≤ c0 - 1 by omega)
        obtain ⟨u, v, huv, heq⟩ := hcol0 C
        exact C.valid huv heq
      have hωle : G0.cliqueNum ≤ w0 := by
        by_contra hlt
        push_neg at hlt
        obtain ⟨s, hs⟩ := G0.exists_isNClique_cliqueNum
        obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq
          (show w0 + 1 ≤ s.card by rw [hs.card_eq]; omega)
        obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hcl0 t htc
        exact hnadj (hs.isClique (hts hu) (hts hv) huv)
      have hfge : (G0.chromaticNumber.toNat : ℝ) / G0.cliqueNum ≤ f := by
        rw [hf]
        unfold Erdos627.maxChromaticCliqueRatio
        exact le_ciSup (Set.finite_range (fun G : SimpleGraph (Fin n) =>
          (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ))).bddAbove G0
      have hω0 := hω G0
      have hw0pos : (0:ℝ) < w0 := by exact_mod_cast hw0
      have hχr : (c0:ℝ) ≤ G0.chromaticNumber.toNat := by exact_mod_cast hχ
      have hωr : (G0.cliqueNum:ℝ) ≤ w0 := by exact_mod_cast hωle
      have hc00 : (0:ℝ) ≤ c0 := Nat.cast_nonneg _
      have hcw : (c0:ℝ) / w0 ≤ (G0.chromaticNumber.toNat : ℝ) / G0.cliqueNum := by
        rw [div_le_div_iff₀ hw0pos hω0]
        nlinarith
      have key : (p:ℝ) * w0 * n ≤ q * c0 * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hineq0
      have h2 : (c0:ℝ) ≤ f * w0 := by
        have := le_trans hcw hfge
        rwa [div_le_iff₀ hw0pos] at this
      have h3 : (q:ℝ) * c0 * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤
          q * (f * w0) * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hqpos.le) hL0
      rw [hg]
      show (p:ℝ) / q ≤ f * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n
      rw [div_le_div_iff₀ hqpos hnpos]
      have h4 : (p:ℝ) * n * w0 ≤ (f * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 * q) * w0 := by
        nlinarith
      exact le_of_mul_le_mul_right h4 hw0pos
    · have hB : f ≤ ((k * p + q : ℕ) : ℝ) * n / (k * q * ((Nat.log 2 n : ℕ) : ℝ) ^ 2) := by
        rw [hf]
        unfold Erdos627.maxChromaticCliqueRatio
        refine ciSup_le fun G => ?_
        obtain ⟨c, w, hw, ⟨col, hcol⟩, ⟨s, hs, hscl⟩, hin⟩ := hup G
        have hC : G.Colorable c := ⟨SimpleGraph.Coloring.mk col (fun {u v} huv => hcol u v huv)⟩
        have hχ : G.chromaticNumber.toNat ≤ c := by
          have := ENat.toNat_le_toNat hC.chromaticNumber_le (ENat.coe_ne_top c)
          simpa using this
        have hcl : G.IsClique (s : Set (Fin n)) := fun u hu v hv huv => hscl u hu v hv huv
        have hwω : w ≤ G.cliqueNum := hs ▸ @SimpleGraph.IsClique.card_le_cliqueNum _ G _ s hcl
        have hω0 := hω G
        have hwpos : (0:ℝ) < w := by exact_mod_cast hw
        have hχr : (G.chromaticNumber.toNat : ℝ) ≤ c := by exact_mod_cast hχ
        have hwr : (w:ℝ) ≤ G.cliqueNum := by exact_mod_cast hwω
        have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
        have hχ0 : (0:ℝ) ≤ G.chromaticNumber.toNat := Nat.cast_nonneg _
        have h1 : (G.chromaticNumber.toNat : ℝ) / G.cliqueNum ≤ (c:ℝ) / w := by
          rw [div_le_div_iff₀ hω0 hwpos]
          nlinarith
        have key : (k:ℝ) * q * c * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 ≤ ((k * p + q : ℕ) : ℝ) * w * n := by
          exact_mod_cast hin
        have h2 : (c:ℝ) / w ≤ ((k * p + q : ℕ) : ℝ) * n / (k * q * ((Nat.log 2 n : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hwpos (by positivity)]
          nlinarith
        exact le_trans h1 h2
      rw [hg]
      show f * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n ≤ (p:ℝ) / q + 1 / k
      have h5 : f * ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n ≤
          ((k * p + q : ℕ) : ℝ) * n / (k * q * ((Nat.log 2 n : ℕ) : ℝ) ^ 2) *
            ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n := by
        gcongr
      have h6 : ((k * p + q : ℕ) : ℝ) * n / (k * q * ((Nat.log 2 n : ℕ) : ℝ) ^ 2) *
            ((Nat.log 2 n : ℕ) : ℝ) ^ 2 / n = (p:ℝ) / q + 1 / k := by
        push_cast
        field_simp
      linarith
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast hk0
      omega
    obtain ⟨a, N, hN⟩ := hbound k hk1
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    have hkε : 1 / (k:ℝ) < ε := by
      rw [div_lt_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, ?_⟩
  have hLtop : Tendsto (fun n : ℕ => ((Nat.log 2 n : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    rw [eventually_atTop]
    refine ⟨2 ^ ⌈b⌉₊, fun n hn => ?_⟩
    have : ⌈b⌉₊ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
    calc b ≤ ⌈b⌉₊ := Nat.le_ceil b
      _ ≤ _ := by exact_mod_cast this
  have hinv : Tendsto (fun n : ℕ => 1 + 1 / ((Nat.log 2 n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hLtop
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add this
  have hratio : Tendsto (fun n : ℕ => Real.logb 2 n / ((Nat.log 2 n : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hL := hlog n hn
      rw [le_div_iff₀ (by linarith), one_mul]
      have := Real.natLog_le_logb n 2
      simpa using this
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hL := hlog n hn
      have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlt : Real.logb 2 n < ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) hnpos]
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        have h' : (n:ℝ) < (2:ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h
        rw [← Real.rpow_natCast] at h'
        simpa using h'
      rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
  have hmain := hL.mul (hratio.pow 2)
  rw [one_pow, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hL := hlog n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlb : (0:ℝ) < Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    have : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by simpa using this
    linarith
  rw [hg]
  field_simp
