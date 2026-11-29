import OMAReductions.R_Erdos943_erdos_943_R1
import Mathlib

open Filter

namespace OMAD943

lemma pw_iff (x : ℕ) : Nat.Powerful x ↔ ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x := by
  unfold Nat.Powerful Nat.Full
  constructor
  · intro h p hp hd
    by_cases hx : x = 0
    · subst hx; exact dvd_zero _
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hx⟩)
  · intro h p hpf
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hpf
    exact h p hp hd

lemma sumRep_le (n : ℕ) {inst : DecidablePred (fun x => (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)))} :
    AdditiveCombinatorics.sumRep Nat.Powerful n ≤ ((Finset.range (n + 1)).filter (fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)))).card := by
  classical
  refine (AdditiveCombinatorics.sumRep_def Nat.Powerful n).le.trans ?_
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro q hq
    try rw [Finset.mem_coe]
    obtain ⟨hq1, ha, hb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    have hsum : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq1
    rw [Finset.mem_filter, Finset.mem_range]
    have e : n - q.1 = q.2 := by omega
    refine ⟨by omega, (pw_iff _).mp ha, ?_⟩
    rw [e]
    exact (pw_iff _).mp hb
  · intro q hq r hr hqr
    have hq1 : q.1 + q.2 = n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hr1 : r.1 + r.2 = n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1
    have h1 : q.1 = r.1 := hqr
    exact Prod.ext h1 (by omega)

end OMAD943

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro h
  refine ⟨fun n => Real.logb n (max (AdditiveCombinatorics.sumRep Nat.Powerful n : ℝ) 1), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff,
      Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := Nat.cast_pos.mp hkpos
    obtain ⟨N, hN⟩ := h k hk1
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have hS' : (AdditiveCombinatorics.sumRep Nat.Powerful n) ^ k ≤ n :=
      le_trans (Nat.pow_le_pow_left (OMAD943.sumRep_le n) k) (hN n hnN)
    set S := AdditiveCombinatorics.sumRep Nat.Powerful n with hSdef
    have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hy : (0 : ℝ) < max (S : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hlo : 0 ≤ Real.logb n (max (S : ℝ) 1) := Real.logb_nonneg hnR (le_max_right _ _)
    have hyk : (max (S : ℝ) 1) ^ k ≤ n := by
      rcases le_total (S : ℝ) 1 with hs | hs
      · rw [max_eq_right hs, one_pow]; exact hnR.le
      · rw [max_eq_left hs]; exact_mod_cast hS'
    have hup : Real.logb n (max (S : ℝ) 1) ≤ 1 / k := by
      rw [Real.logb_le_iff_le_rpow hnR hy]
      have := Real.rpow_le_rpow (by positivity) hyk (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast hy.le (by omega)] at this
      rwa [one_div]
    have hδk : 1 / (k : ℝ) < δ := by
      rw [div_lt_iff₀ hδ] at hk
      rw [div_lt_iff₀ hkpos]
      linarith
    show dist (Real.logb n (max (S : ℝ) 1)) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hy : (0 : ℝ) < max (AdditiveCombinatorics.sumRep Nat.Powerful n : ℝ) 1 :=
      lt_of_lt_of_le one_pos (le_max_right _ _)
    show (AdditiveCombinatorics.sumRep Nat.Powerful n : ℝ) ≤
      (n : ℝ) ^ (Real.logb n (max (AdditiveCombinatorics.sumRep Nat.Powerful n : ℝ) 1))
    rw [Real.rpow_logb (by positivity) hnR.ne' hy]
    exact le_max_left _ _
