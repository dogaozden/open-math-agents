import OMAStatements.S_mo_435656

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · intro G _ hc
    obtain ⟨c, hc⟩ := hc
    have hc1 : c = 1 := (hc 1 1).symm.trans (commutatorElement_one_left 1)
    apply le_antisymm _ bot_le
    change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ⊥
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact Subgroup.mem_bot.mpr ((hc a b).trans hc1)
  · simp
