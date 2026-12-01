import OMAReductions.R_oeis_a244272_R1
import Mathlib

open OMA.S_oeis_a244272 Asymptotics Filter

theorem OMA.solution : OMA.R_oeis_a244272_R1.H1 := by
  intro h
  have hc : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant / Real.log 2 :=
    div_pos (Real.exp_pos _) (Real.log_pos one_lt_two)
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n : ℕ => Real.exp Real.eulerMascheroniConstant / Real.log 2 *
      Real.log n) atTop atTop := hl.const_mul_atTop hc
  have hM : Tendsto (fun n : ℕ => (M n : ℝ)) atTop atTop := h.symm.tendsto_atTop hf
  exact tendsto_natCast_atTop_iff.mp hM
