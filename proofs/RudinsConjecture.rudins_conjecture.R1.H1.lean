import OMAReductions.R_RudinsConjecture_rudins_conjecture_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_R1.H1 := by
  unfold OMA.R_RudinsConjecture_rudins_conjecture_R1.H1
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound (Real.sqrt C) (Filter.Eventually.of_forall fun N => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.abs_le_sqrt (by exact_mod_cast hC N)
