import OMAReductions.R_Erdos688_erdos_688_parts_ii_R1
import Mathlib

open Filter

namespace OMAE688

lemma prop_zero {n : ℕ} {ε : ℝ} (h : Erdos688.Erdos688Prop n ε) : Erdos688.Erdos688Prop n 0 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m h1 h2 => ?_⟩
  obtain ⟨p, hp, -, hpn, hap⟩ := ha m h1 h2
  refine ⟨p, hp, ?_, hpn, hap⟩
  rw [Real.rpow_zero]
  exact_mod_cast hp.one_lt

end OMAE688

theorem OMA.solution : OMA.R_Erdos688_erdos_688_parts_ii_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := Nat.cast_pos.mp hkpos
  have hkinv : (k : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hkpos hδ]
    rwa [one_div] at hk
  obtain ⟨N, hN⟩ := h2 k hk0
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have up : ∀ ε ∈ {ε : ℝ | Erdos688.Erdos688Prop n ε}, ε ≤ (k : ℝ)⁻¹ := by
    intro ε hε
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ := hε
    obtain ⟨m, hm1, hmn, hno⟩ := hN n hnN a
    obtain ⟨p, hp, hpl, hpn, hap⟩ := ha m hm1 hmn
    apply hno p hp _ hpn hap
    have h1 : (n : ℝ) ^ ((k : ℝ)⁻¹) < p :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 hlt.le) hpl
    have h2' : ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ k < (p : ℝ) ^ k :=
      pow_lt_pow_left₀ h1 (by positivity) (by omega)
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at h2'
    exact_mod_cast h2'
  have lo : 0 ≤ sSup {ε : ℝ | Erdos688.Erdos688Prop n ε} := by
    by_cases h0 : Erdos688.Erdos688Prop n 0
    · exact le_csSup ⟨_, up⟩ h0
    · have hE : {ε : ℝ | Erdos688.Erdos688Prop n ε} = ∅ := by
        ext ε
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => h0 (OMAE688.prop_zero h)
      rw [hE, Real.sSup_empty]
  have hi : sSup {ε : ℝ | Erdos688.Erdos688Prop n ε} ≤ (k : ℝ)⁻¹ :=
    Real.sSup_le up (by positivity)
  show dist (sSup {ε : ℝ | Erdos688.Erdos688Prop n ε}) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lo]
  linarith
