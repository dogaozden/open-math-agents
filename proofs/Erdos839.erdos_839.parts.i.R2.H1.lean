import OMAReductions.R_Erdos839_erdos_839_parts_i_R2
import Mathlib

open Filter Real Finset
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R2.H1 := by
  intro h2 a h1 hmono hfree
  have H := h2 a h1 hmono hfree
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hr : (r : ℝ≥0∞) ≤ ((⌈r⌉₊ : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_ceil r
  refine hr.trans (le_limsup_of_frequently_le (frequently_atTop.2 fun N => ?_) (by isBoundedDefault))
  obtain ⟨n, hn, hb⟩ := H ⌈r⌉₊ (max N 1)
  refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (show n ≠ 0 by omega)))
    (Or.inl (ENNReal.natCast_ne_top n))]
  exact_mod_cast hb
