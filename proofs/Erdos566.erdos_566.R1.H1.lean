import OMAReductions.R_Erdos566_erdos_566_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos566_erdos_566_R1.H1 := by
  unfold OMA.R_Erdos566_erdos_566_R1.H1
  intro hH p G hS2
  have key : ∀ S : Finset (Fin p),
      ((S ×ˢ S).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤
        (G.induce (S : Set (Fin p))).edgeSet.ncard := by
    intro S
    have himg : (G.induce (S : Set (Fin p))).edgeSet.ncard =
        ((Sym2.map Subtype.val) '' (G.induce (S : Set (Fin p))).edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    rw [himg, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun q : Fin p × Fin p => s(q.1, q.2))
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨s(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), ?_, by simp⟩
      exact (SimpleGraph.mem_edgeSet _).mpr hq.2.2
    · intro q hq r hr hqr
      rw [Finset.mem_coe, Finset.mem_filter] at hq hr
      have hq' := hq.2.1
      have hr' := hr.2.1
      rcases Sym2.eq_iff.mp hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        rw [h1, h2] at hq'
        exact lt_asymm hq' hr'
  obtain ⟨C₀, hC₀, hC⟩ := hH p G (fun S hS => (key S).trans (hS2 S hS))
  refine ⟨(C₀ : ℝ), by exact_mod_cast (show 0 < C₀ by omega), ?_⟩
  have gen : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      SimpleGraph.graphRamsey G H ≤ C₀ * H.edgeSet.ncard := by
    intro n H hadj
    have hR : SimpleGraph.graphRamsey G H ≤
        C₀ * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card := by
      unfold SimpleGraph.graphRamsey
      apply Nat.sInf_le
      intro C
      rcases hC n H hadj C with ⟨f, hf, hfC⟩ | ⟨g, hg, hgC⟩
      · left
        refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
        intro u w h
        exact hfC u w h
      · right
        refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
        intro u w h
        exact (SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => H.ne_of_adj h (hg e), hgC u w h⟩
    have hm : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ H.Adj e.1 e.2)).card ≤
        H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      apply Finset.card_le_card_of_injOn (fun q : Fin n × Fin n => s(q.1, q.2))
      · intro q hq
        try rw [Finset.mem_coe] at hq
        try rw [Finset.mem_coe]
        exact Set.mem_toFinset.mpr (H.mem_edgeSet.mpr (Finset.mem_filter.mp hq).2.2)
      · intro q hq r hr hqr
        try rw [Finset.mem_coe] at hq hr
        have hq' := (Finset.mem_filter.mp hq).2.1
        have hr' := (Finset.mem_filter.mp hr).2.1
        rcases Sym2.eq_iff.mp hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          rw [h1, h2] at hq'
          exact lt_asymm hq' hr'
    exact le_trans hR (Nat.mul_le_mul_left _ hm)
  intro n H _ hdeg
  have hadj : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := fun v =>
    (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  exact_mod_cast gen n H hadj
