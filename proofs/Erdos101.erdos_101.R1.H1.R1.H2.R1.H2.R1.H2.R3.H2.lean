import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3_H2

open EuclideanGeometry
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

private lemma od_t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have h := od_t4_pair S
  have h2 : S.card * S.card - S.card ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  omega

private lemma od_apex (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (hU : 0 < U.card)
    (hΔ : Δ ⊆ U.powersetCard 3) :
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    have h1 : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
        ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card = ∑ _s ∈ Δ, 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsU h, h⟩⟩
      rw [this, hs3]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push_neg at hno
  have hne : U.Nonempty := Finset.card_pos.mp hU
  have hlt : ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card < ∑ _v ∈ U, 3 * Δ.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2
  intro m W hm hne
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exact ⟨∅, Finset.empty_subset _, by simp [hm0], by simp⟩
  obtain ⟨v0, hv0⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  set V := W.image Prod.fst ∪ W.image Prod.snd with hVdef
  have hV2 : 2 ≤ V.card := by
    have hsub : ({v0.1, v0.2} : Finset ℝ²) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv0)
      · rw [Finset.mem_singleton.mp h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv0)
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (hne v0 hv0)] at this
  have key : ∃ X ∈ V.powerset, m ≤ (W.filter (fun v => v.1 ∈ X ∧ v.2 ∉ X)).card := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ X ∈ V.powerset, (W.filter (fun v => v.1 ∈ X ∧ v.2 ∉ X)).card <
        ∑ X ∈ V.powerset, m :=
      Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset _⟩ hcon
    have hswap : ∑ X ∈ V.powerset, (W.filter (fun v => v.1 ∈ X ∧ v.2 ∉ X)).card =
        ∑ v ∈ W, (V.powerset.filter (fun X => v.1 ∈ X ∧ v.2 ∉ X)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : ∀ v ∈ W, 2 ^ (V.card - 2) ≤
        (V.powerset.filter (fun X => v.1 ∈ X ∧ v.2 ∉ X)).card := by
      intro v hv
      have h1 : v.1 ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
      have h2 : v.2 ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
      have h2' : v.2 ∈ V.erase v.1 := Finset.mem_erase.mpr ⟨(hne v hv).symm, h2⟩
      have hc : ((V.erase v.1).erase v.2).card = V.card - 2 := by
        rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1]
        omega
      rw [← hc, ← Finset.card_powerset]
      apply Finset.card_le_card_of_injOn (fun Y => insert v.1 Y)
      · intro Y hY
        have hY' := Finset.mem_powerset.mp (Finset.mem_coe.mp hY)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_insert_self _ _, ?_⟩)
        · exact Finset.insert_subset h1
            (hY'.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
        · intro hm2
          rcases Finset.mem_insert.mp hm2 with h | h
          · exact hne v hv h.symm
          · have := hY' h
            simp at this
      · intro Y hY Z hZ h
        have hY' := Finset.mem_powerset.mp (Finset.mem_coe.mp hY)
        have hZ' := Finset.mem_powerset.mp (Finset.mem_coe.mp hZ)
        have nY : v.1 ∉ Y := fun h' => by
          have := hY' h'
          simp at this
        have nZ : v.1 ∉ Z := fun h' => by
          have := hZ' h'
          simp at this
        have h' : insert v.1 Y = insert v.1 Z := h
        rw [← Finset.erase_insert nY, ← Finset.erase_insert nZ, h']
    have hsum : W.card * 2 ^ (V.card - 2) ≤
        ∑ v ∈ W, (V.powerset.filter (fun X => v.1 ∈ X ∧ v.2 ∉ X)).card := by
      have := Finset.sum_le_sum hlow
      rwa [Finset.sum_const, smul_eq_mul] at this
    have hpow : V.powerset.card = 4 * 2 ^ (V.card - 2) := by
      rw [Finset.card_powerset]
      have : V.card = (V.card - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      ring
    rw [Finset.sum_const, smul_eq_mul, hswap, hpow] at hlt
    have h4 : 4 * m * 2 ^ (V.card - 2) ≤ W.card * 2 ^ (V.card - 2) := Nat.mul_le_mul_right _ hm
    have h5 : 4 * 2 ^ (V.card - 2) * m = 4 * m * 2 ^ (V.card - 2) := by ring
    omega
  obtain ⟨X, _, hX⟩ := key
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hX
  refine ⟨W', hW'sub.trans (Finset.filter_subset _ _), hW'card, ?_⟩
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hb
  have h1 := (Finset.mem_filter.mp (hW'sub hv)).2.1
  have h2 := (Finset.mem_filter.mp (hW'sub hw)).2.2
  exact h2 (hwv ▸ h1)

end ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2 := ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3_H2.leaf
