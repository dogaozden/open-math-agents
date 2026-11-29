import OMAStatements.S_mo_476276

/-! The lower bound counts distinct covered `l`-sets. For the upper bound,
identify the ground set with `Fin r × Fin k` and take the coordinate fibers. -/

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  classical
  constructor
  · intro n B hB hu
    let F := fun i => (B i).powersetCard l
    have hd : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint F := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro T hi hj
      have hi' := Finset.mem_powersetCard.mp hi
      have hj' := Finset.mem_powersetCard.mp hj
      exact hij (hu T hi'.2 i j hi'.1 hj'.1)
    have hs : Finset.univ.biUnion F ⊆ (Finset.univ : Finset (Fin n)).powersetCard l := by
      intro T hT
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hT
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_powersetCard.mp hi).2⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_biUnion hd] at hc
    simpa [F, Finset.card_powersetCard, hB] using hc
  · let e : Fin r × Fin k ≃ Fin (r * k) := finProdFinEquiv
    let b (i : Fin r) : Fin k ↪ Fin (r * k) :=
      ⟨fun x => e (i, x), fun x y h => congrArg Prod.snd (e.injective h)⟩
    refine ⟨fun i => Finset.univ.map (b i), by simp, ?_⟩
    intro T hT i j hi hj
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hT ▸ hl)
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hi hx)
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (hj hx)
    exact congrArg Prod.fst (e.injective (ha.trans hc.symm))
