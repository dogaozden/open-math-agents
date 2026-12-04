import OMAStatements.S_mo_239063

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  simp [Derivation.leibniz_pow]
