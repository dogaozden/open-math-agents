import OMAReductions.R_Erdos408_erdos_408_parts_ii_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R2.H1 := by
  classical
  intro h
  obtain ⟨β, hβ0, hbr⟩ := h
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨β / Real.log 2, fun ε hε => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (4 / (ε * Real.log 2))
  have hqR : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq1 : 1 ≤ q := Nat.cast_pos.mp hqR
  have hqε : 1 < ε * Real.log 2 * q / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hq
    linarith
  set p₂ : ℕ := ⌊β * q⌋₊ + 1 with hp₂
  set p₁ : ℤ := ⌈β * q⌉ - 1 with hp₁
  have hp₂lt : β * q < (p₂ : ℝ) := by
    rw [hp₂]; push_cast; exact Nat.lt_floor_add_one _
  have hp₂le : (p₂ : ℝ) ≤ β * q + 1 := by
    rw [hp₂]; push_cast
    have := Nat.floor_le (show 0 ≤ β * q by positivity)
    linarith
  have hp₁lt : (p₁ : ℝ) < β * q := by
    rw [hp₁]; push_cast
    have := Int.ceil_lt_add_one (β * q)
    linarith
  have hp₁ge : β * q - 1 ≤ (p₁ : ℝ) := by
    rw [hp₁]; push_cast
    have := Int.le_ceil (β * q)
    linarith
  have hgood := hbr p₁ p₂ q hq1 hp₁lt hp₂lt
  -- threshold N1
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hlogn.eventually_gt_atTop (2 * β / ε + 1))
  set S := {n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε} with hS
  have hmem : ∀ n, max N1 2 ≤ n →
      (Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
        (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n)) → n ∈ S := by
    intro n hn ⟨hg1, hg2⟩
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hℓbig : 2 * β / ε + 1 < Real.log n := hN1 n (le_of_max_le_left hn)
    have hℓ : 0 < Real.log n := by
      have : (0 : ℝ) ≤ 2 * β / ε := by positivity
      linarith
    set L := Nat.log 2 n with hL
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLle : (L : ℝ) * Real.log 2 ≤ Real.log n := by
      have h2 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ L) ≤ n by exact_mod_cast h2)
      rw [Real.log_pow] at this
      exact this
    have hLgt : Real.log n < ((L : ℝ) + 1) * Real.log 2 := by
      have h2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have := Real.log_lt_log hn0 (show (n : ℝ) < (2 : ℝ) ^ (L + 1) by exact_mod_cast h2)
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    -- the set of hitting times is nonempty
    have ht2pos : 1 ≤ p₂ * L / q := by
      by_contra h0
      push_neg at h0
      have hz : p₂ * L / q = 0 := Nat.lt_one_iff.mp h0
      rw [hz, Function.iterate_zero, id] at hg1
      omega
    have hne : {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}.Nonempty := ⟨_, ht2pos, hg1⟩
    have hfle : Erdos408.f n ≤ p₂ * L / q := by
      unfold Erdos408.f
      exact Nat.sInf_le ⟨ht2pos, hg1⟩
    have hA0 : (0 : ℝ) ≤ Erdos408.f n := by positivity
    have hAup : (Erdos408.f n : ℝ) * q ≤ (p₂ : ℝ) * L := by
      have h1 : Erdos408.f n * q ≤ p₂ * L := by
        calc Erdos408.f n * q ≤ (p₂ * L / q) * q := Nat.mul_le_mul_right _ hfle
          _ ≤ p₂ * L := Nat.div_mul_le_self _ _
      exact_mod_cast h1
    rw [hS, Set.mem_setOf_eq, abs_sub_lt_iff]
    constructor
    · -- upper
      rw [div_sub_div _ _ hℓ.ne' hl2.ne', div_lt_iff₀ (by positivity)]
      have k1 : (Erdos408.f n : ℝ) * q * Real.log 2 ≤ (p₂ : ℝ) * Real.log n := by
        have := mul_le_mul_of_nonneg_right hAup hl2.le
        nlinarith [mul_le_mul_of_nonneg_left hLle (show (0 : ℝ) ≤ p₂ by positivity)]
      have k2 : (p₂ : ℝ) * Real.log n ≤ (β * q + 1) * Real.log n :=
        mul_le_mul_of_nonneg_right hp₂le hℓ.le
      have k3 : Real.log n * 4 < ε * Real.log 2 * q * Real.log n := by nlinarith
      nlinarith
    · -- lower
      rw [div_sub_div _ _ hl2.ne' hℓ.ne', div_lt_iff₀ (by positivity)]
      rcases le_or_gt p₁ 0 with hp | hp
      · have hβq : β * q ≤ 1 := by
          have : (p₁ : ℝ) ≤ 0 := by exact_mod_cast hp
          linarith
        have k3 : Real.log n * 4 < ε * Real.log 2 * q * Real.log n := by nlinarith
        have g1 : β * q * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right hβq hℓ.le
        have g2 : 0 ≤ (q : ℝ) * (Real.log 2 * (Erdos408.f n : ℝ)) :=
          mul_nonneg hqR.le (mul_nonneg hl2.le hA0)
        have G : (q : ℝ) * (β * Real.log n - Real.log 2 * (Erdos408.f n : ℝ)) <
            (q : ℝ) * (ε * (Real.log 2 * Real.log n)) := by
          linarith
        exact lt_of_mul_lt_mul_left G hqR.le
      · have ht1 : p₁.toNat * L / q < Erdos408.f n := by
          by_contra hle
          push_neg at hle
          have hfmem := Nat.sInf_mem hne
          obtain ⟨-, hfit⟩ := hfmem
          have hsplit : p₁.toNat * L / q = (p₁.toNat * L / q - Erdos408.f n) + Erdos408.f n := by
            unfold Erdos408.f at hle ⊢
            omega
          have h2 := hg2 hp
          rw [hsplit, Function.iterate_add_apply] at h2
          unfold Erdos408.f at h2
          rw [hfit, Function.iterate_fixed Nat.totient_one] at h2
          omega
        have hp1nat : ((p₁.toNat : ℕ) : ℝ) = (p₁ : ℝ) := by
          have : (p₁.toNat : ℤ) = p₁ := Int.toNat_of_nonneg hp.le
          exact_mod_cast this
        have hAlo : (p₁ : ℝ) * L < (Erdos408.f n : ℝ) * q := by
          have h1 : p₁.toNat * L < (p₁.toNat * L / q + 1) * q := by
            have := Nat.lt_div_mul_add (a := p₁.toNat * L) (show 0 < q by omega)
            linarith
          have h2 : (p₁.toNat * L / q + 1) * q ≤ Erdos408.f n * q := Nat.mul_le_mul_right _ ht1
          have h3 : ((p₁.toNat * L : ℕ) : ℝ) < (Erdos408.f n * q : ℕ) := by exact_mod_cast lt_of_lt_of_le h1 h2
          push_cast at h3
          rw [hp1nat] at h3
          exact h3
        have hp1pos : (0 : ℝ) < p₁ := by exact_mod_cast hp
        have k3 : Real.log n * 4 < ε * Real.log 2 * q * Real.log n := by nlinarith
        have k4 : 2 * β < ε * Real.log n := by
          have h5 : 2 * β / ε < Real.log n := by linarith
          rw [div_lt_iff₀ hε] at h5
          linarith
        have f1 : Real.log 2 * ((p₁ : ℝ) * L) < Real.log 2 * ((Erdos408.f n : ℝ) * q) :=
          mul_lt_mul_of_pos_left hAlo hl2
        have f2 : (p₁ : ℝ) * Real.log n < p₁ * (((L : ℝ) + 1) * Real.log 2) :=
          mul_lt_mul_of_pos_left hLgt hp1pos
        have f3 : (β * q - 1) * Real.log n ≤ (p₁ : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right hp₁ge hℓ.le
        have f4 : (p₁ : ℝ) * Real.log 2 < β * q * Real.log 2 :=
          mul_lt_mul_of_pos_right hp₁lt hl2
        have f5 : 2 * β * (q * Real.log 2) < ε * Real.log n * (q * Real.log 2) :=
          mul_lt_mul_of_pos_right k4 (by positivity)
        have G : (q : ℝ) * (β * Real.log n - Real.log 2 * (Erdos408.f n : ℝ)) <
            (q : ℝ) * (ε * (Real.log 2 * Real.log n)) := by
          linarith
        exact lt_of_mul_lt_mul_left G hqR.le
  -- density
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hmR
  obtain ⟨N₀, hN₀⟩ := hgood m hm1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * ((max N1 2 : ℕ) : ℝ) / δ)
  refine ⟨max (max N₀ N₂) 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hNN₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hN1' : 1 ≤ N := le_of_max_le_right hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hcount := hN₀ N hNN₀
  set G := (Finset.range N).filter (fun n =>
      Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
      (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n)) with hG
  have hden : (Set.univ ∩ Set.Iio N : Set ℕ).ncard = N := by
    rw [Set.univ_inter, show (Set.Iio N : Set ℕ) = ↑(Finset.range N) by ext; simp,
      Set.ncard_coe_finset, Finset.card_range]
  have hfin : ((S ∩ Set.univ) ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hsub : (↑G : Set ℕ) ⊆ ((S ∩ Set.univ) ∩ Set.Iio N) ∪ ↑(Finset.range (max N1 2)) := by
    intro n hn
    rw [Finset.mem_coe, hG, Finset.mem_filter, Finset.mem_range] at hn
    by_cases hbig : max N1 2 ≤ n
    · left
      exact ⟨⟨hmem n hbig hn.2, Set.mem_univ _⟩, Set.mem_Iio.mpr hn.1⟩
    · right
      rw [Finset.mem_coe, Finset.mem_range]
      omega
  have hGle : G.card ≤ ((S ∩ Set.univ) ∩ Set.Iio N).ncard + max N1 2 := by
    have h1 := Set.ncard_le_ncard hsub (hfin.union (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset] at h1
    have h2 := Set.ncard_union_le ((S ∩ Set.univ) ∩ Set.Iio N) ↑(Finset.range (max N1 2))
    rw [Set.ncard_coe_finset, Finset.card_range] at h2
    omega
  have hle1 := Set.partialDensity_le_one S Set.univ N
  unfold Set.partialDensity at hle1 ⊢
  rw [hden] at hle1 ⊢
  set X := ((S ∩ Set.univ) ∩ Set.Iio N).ncard
  have hXR : (X : ℝ) ≤ N := by
    rw [div_le_one hNR] at hle1; exact hle1
  have hcountR : ((m : ℝ) - 1) * N ≤ m * ((X : ℝ) + (max N1 2 : ℕ)) := by
    have h1 : (m - 1) * N ≤ m * (X + max N1 2) :=
      le_trans hcount (Nat.mul_le_mul_left _ hGle)
    have h2 : (((m - 1) * N : ℕ) : ℝ) ≤ ((m * (X + max N1 2) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub hm1] at h2 ⊢
    exact h2
  have hmδ : 2 < δ * m := by rw [div_lt_iff₀ hδ] at hm; linarith
  have hN2δ : 2 * ((max N1 2 : ℕ) : ℝ) < δ * N := by
    have h1 : (N₂ : ℝ) ≤ N := by exact_mod_cast hNN₂
    rw [div_lt_iff₀ hδ] at hN₂
    have := mul_le_mul_of_nonneg_right h1 hδ.le
    linarith
  have hlo : 1 - δ < (X : ℝ) / N := by
    rw [lt_div_iff₀ hNR]
    by_contra hc
    push_neg at hc
    have e1 := mul_le_mul_of_nonneg_left hc hmR.le
    have e2 := mul_lt_mul_of_pos_right hmδ hNR
    have e3 := mul_lt_mul_of_pos_left hN2δ hmR
    linarith
  have hhi : (X : ℝ) / N ≤ 1 := by
    rw [div_le_one hNR]; exact hXR
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
