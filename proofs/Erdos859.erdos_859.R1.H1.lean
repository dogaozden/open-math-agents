import OMAReductions.R_Erdos859_erdos_859_R1
import Mathlib

open Filter Asymptotics Topology

theorem OMA.solution : OMA.R_Erdos859_erdos_859_R1.H1 := by
  rintro ⟨c₁, hc₁, c₂, hc₂, hcau, happ⟩
  have hseq : ∀ t : ℕ, 1 ≤ t → CauchySeq (fun N : ℕ =>
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / N) := by
    intro t ht
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hm0
      omega
    have hmε : 1 / (m:ℝ) < ε := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm
      linarith
    obtain ⟨N₀, hN⟩ := hcau t ht m hm1
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hN1 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hN2 : N₀ ≤ max N₀ 1 := le_max_left _ _
    have hnpos : (0:ℝ) < n := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have hMpos : (0:ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by
      have : 1 ≤ max N₀ 1 := le_max_right _ _
      exact_mod_cast this
    obtain ⟨hA, hB⟩ := hN n (max N₀ 1) hN1 hN2
    have hA' : ((((Finset.range n).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) *
        ((max N₀ 1 : ℕ) : ℝ)) * m -
        ((((Finset.range (max N₀ 1)).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) *
        (n : ℝ)) * m ≤ (n : ℝ) * ((max N₀ 1 : ℕ) : ℝ) := by exact_mod_cast hA
    have hB' : ((((Finset.range (max N₀ 1)).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) *
        (n : ℝ)) * m -
        ((((Finset.range n).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) *
        ((max N₀ 1 : ℕ) : ℝ)) * m ≤ (n : ℝ) * ((max N₀ 1 : ℕ) : ℝ) := by exact_mod_cast hB
    generalize (((Finset.range n).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) = x
      at hA' hB' ⊢
    generalize (((Finset.range (max N₀ 1)).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) = y
      at hA' hB' ⊢
    generalize ((max N₀ 1 : ℕ) : ℝ) = M at hA' hB' hMpos ⊢
    have h1 : x / n - y / M ≤ 1 / m := by
      rw [div_sub_div _ _ hnpos.ne' hMpos.ne', div_le_div_iff₀ (by positivity) hm0]
      nlinarith
    have h2 : y / M - x / n ≤ 1 / m := by
      rw [div_sub_div _ _ hMpos.ne' hnpos.ne', div_le_div_iff₀ (by positivity) hm0]
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpd : ∀ t b : ℕ, (Erdos859.DivisorSumSet t).partialDensity Set.univ b =
      (((Finset.range b).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / b := by
    intro t b
    have e1 : (Erdos859.DivisorSumSet t ∩ Set.univ ∩ Set.Iio b) =
        ↑((Finset.range b).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)) := by
      ext n
      simp [Erdos859.DivisorSumSet, and_comm]
    have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
      ext n
      simp
    simp only [Set.partialDensity]
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  refine ⟨c₁, hc₁, c₂, hc₂, fun t => limUnder atTop (fun N : ℕ =>
      (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / N), ?_, ?_⟩
  · intro t ht
    unfold Set.HasDensity
    rw [show (fun b : ℕ => (Erdos859.DivisorSumSet t).partialDensity Set.univ b) =
      fun b : ℕ => (((Finset.range b).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / b
      from funext (hpd t)]
    exact (hseq t ht).tendsto_limUnder
  · unfold Asymptotics.IsEquivalent
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hm0
      omega
    have hmε : 1 / (m:ℝ) < ε := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm
      linarith
    obtain ⟨T₀, hT⟩ := happ m hm1
    rw [eventually_atTop]
    refine ⟨max T₀ 2, fun t htT => ?_⟩
    have ht0 : T₀ ≤ t := le_trans (le_max_left _ _) htT
    have ht2 : 2 ≤ t := le_trans (le_max_right _ _) htT
    have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
    have hg : 0 ≤ c₁ / Real.log t ^ c₂ := by
      have := Real.rpow_nonneg hlog.le c₂
      positivity
    obtain ⟨N₀, hN⟩ := hT t ht0
    have hconv := (hseq t (by omega)).tendsto_limUnder
    have hlim : |limUnder atTop (fun N : ℕ =>
        (((Finset.range N).filter (fun n => ∃ s ⊆ n.divisors, t = ∑ i ∈ s, i)).card : ℝ) / N) -
        c₁ / Real.log t ^ c₂| ≤ (1 / (m:ℝ)) * (c₁ / Real.log t ^ c₂) := by
      refine le_of_tendsto ((hconv.sub_const _).abs) ?_
      rw [eventually_atTop]
      exact ⟨N₀, hN⟩
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg hg]
    calc _ ≤ (1 / (m:ℝ)) * (c₁ / Real.log t ^ c₂) := hlim
      _ ≤ ε * (c₁ / Real.log t ^ c₂) := mul_le_mul_of_nonneg_right hmε.le hg
