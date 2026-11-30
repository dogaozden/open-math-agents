import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2
import Mathlib

open Filter
open scoped Asymptotics Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2.H1 := by
  intro h2
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hM : y < ((⌈y⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil y]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hM) ?_
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun N => ?_) (by isBoundedDefault)
  obtain ⟨n, hn, hq⟩ := h2 (⌈y⌉₊ + 1) N
  refine ⟨n, hn, ?_⟩
  have hR : ((⌈y⌉₊ + 1 : ℕ) : ℝ) ≤ Erdos950.f n := by
    have := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at this
    unfold Erdos950.f
    push_cast
    exact this
  exact EReal.coe_le_coe_iff.2 hR
