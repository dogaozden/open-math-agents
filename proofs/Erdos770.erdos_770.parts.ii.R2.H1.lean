import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2
import Mathlib

open Set ENat Filter

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_ii_R2.H1 := by
  intro h2
  refine ENat.eq_top_iff_forall_ge.2 fun M => ?_
  obtain ⟨N, hN⟩ := h2 M
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  unfold Erdos770.h
  refine le_sInf fun x hx => ?_
  obtain ⟨h2x, hg⟩ := hx
  induction x using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    simp only [ENat.toNat_coe] at hg
    have hk2 : 2 < k := by exact_mod_cast h2x
    by_contra hlt
    push_neg at hlt
    have hkM : k ≤ M := by exact_mod_cast hlt.le
    exact hN n hn k hk2 hkM hg
