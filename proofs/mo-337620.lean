import OMAStatements.S_mo_337620

open OMA.S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hn h
    have hd : transform b d d = 0 := by
      simp [transform, h]
    refine ⟨hd, ?_⟩
    intro hi
    exact hn (hi (hd.trans (show transform b d 0 = 0 by simp [transform]).symm))
  · intro h
    rw [transform, h, neg_smul, two_zsmul]
    abel
