import OMAStatements.S_mo_57501

open OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h, _, hq⟩
  simp only [one_mul] at hq
  rw [hq] at h
  let i : QuaternionAlgebra ℚ (-1) 0 (-1) := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra ℚ (-1) 0 (-1) := ⟨0, 0, 1, 0⟩
  change (j*j)*(i*i) = (j*i)*(j*i) at h
  have he := congrArg (fun p : QuaternionAlgebra ℚ (-1) 0 (-1) => p.re) h
  change ((j*j)*(i*i)).re = ((j*i)*(j*i)).re at he
  norm_num [i, j, QuaternionAlgebra.mk_mul_mk] at he
