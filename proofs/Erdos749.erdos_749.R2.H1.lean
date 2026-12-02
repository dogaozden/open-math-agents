import OMAReductions.R_Erdos749_erdos_749_R2
import Mathlib

open Filter Asymptotics Set Pointwise AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R2.H1 := by
  unfold OMA.R_Erdos749_erdos_749_R2.H1
  intro h ε hε
  obtain ⟨A, hA, C, hC⟩ := h ε hε
  refine ⟨A, hA, Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n => ?_)⟩
  simp only [Function.comp_apply, Real.norm_natCast, norm_one, mul_one]
  exact_mod_cast hC n
