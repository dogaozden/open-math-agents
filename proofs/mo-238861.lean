import OMAStatements.S_mo_238861

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    rw [show f y * g x - f x * g y = -(f x * g y - f y * g x) by ring,
      show y - x = -(x - y) by ring, neg_div_neg_eq]
  · let h := fun x => f x * g a - f a * g x
    have hd : HasDerivAt h (deriv f a * g a - f a * deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    have hz : h a = 0 := sub_self _
    have ht := hd.tendsto_slope
    rw [slope_fun_def_field] at ht
    simp only [hz, sub_zero] at ht
    exact ht
