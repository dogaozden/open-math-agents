import OMAStatements.S_mo_468519

/-! Query deletion if the subset omits the element, contraction otherwise. -/

open Set
open scoped Matroid

theorem OMA.solution : type_of% @OMA.S_mo_468519.main := by
  intro α M e he A
  by_cases hA : e ∈ A
  · have h : insert e (A \ {e}) = A := by ext x; by_cases hx : x = e <;> simp_all
    simp [hA, he.contractElem_indep_iff, h]
  · simp [hA, Matroid.delete_indep_iff, Set.disjoint_singleton_right]
