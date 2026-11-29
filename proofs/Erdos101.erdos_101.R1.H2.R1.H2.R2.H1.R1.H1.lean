import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R1.H1`

`Bv` consists of vertical lines (lines through two points of `S` with equal first
coordinate). Distinct vertical lines are disjoint, and each carries at least three points
of `S` (the `x`, `y`, `z` from the hypothesis, which are distinct and collinear on it).
Hence `3 * |Bv| ≤ |S|`, and every point of `S` lies on at most one of them.
-/

namespace Erdos101R1H2R1H2R2H1R1H1

open EuclideanGeometry
open scoped Classical

private lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

private lemma line_eq_of_three {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ B) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨x, _, y, _, z, _, hxy, hzx, hzy, rfl, hz⟩ := hB L hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma three_points {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ B) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, heq, hzL⟩ := hB L hL
  refine ⟨x, hx, y, hy, z, hz, ?_, ?_, ?_, hxy, hzx, hzy⟩
  · rw [heq]; exact left_mem_affineSpan_pair ℝ x y
  · rw [heq]; exact right_mem_affineSpan_pair ℝ x y
  · exact hzL

end Erdos101R1H2R1H2R2H1R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro S B hB
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hBvB : ∀ L ∈ Bv, L ∈ B := fun L hL => (Finset.mem_filter.mp hL).1
  have hvert : ∀ L ∈ Bv, ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0 :=
    fun L hL => (Finset.mem_filter.mp hL).2
  have hline : ∀ L ∈ Bv, (L : Set ℝ²) = {u : ℝ² | u 0 = (Classical.choose (hvert L ‹L ∈ Bv›)) 0} := by
    intro L hL
    obtain ⟨p, _, q, _, hp, hq, hpq, h0⟩ := hvert L hL
    rw [← Erdos101R1H2R1H2R2H1R1H1.line_eq_of_three hB (hBvB L hL) hp hq hpq]
    exact Erdos101R1H2R1H2R2H1R1H1.vertical_line_eq hpq h0
  have hdisj : (Bv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hr₁).2
    have hr₂' : r ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hr₂).2
    rw [hline L₁ hL₁] at hr₁'
    rw [hline L₂ hL₂] at hr₂'
    apply hne
    apply SetLike.coe_injective
    rw [hline L₁ hL₁, hline L₂ hL₂, hr₁', hr₂']
  have hcard3 : ∀ L ∈ Bv, 3 ≤ (S.filter (fun r => r ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxL, hyL, hzL, hxy, hzx, hzy⟩ :=
      Erdos101R1H2R1H2R2H1R1H1.three_points hB (hBvB L hL)
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun r => r ∈ L) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have hcard : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy]
      · simp [hxy, hzx]
    calc 3 = ({x, y, z} : Finset ℝ²).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsub : Bv.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  refine ⟨?_, ?_⟩
  · calc 3 * Bv.card = ∑ _L ∈ Bv, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ Bv, (S.filter (fun r => r ∈ L)).card := Finset.sum_le_sum hcard3
      _ = (Bv.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  · intro p hp
    have hdisj' : (Bv.filter (fun L => p ∈ L) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => S.filter (fun r => r ∈ L)) := hdisj.subset (by intro L hL; exact (Finset.mem_filter.mp hL).1)
    have hsingle : ∀ L ∈ Bv.filter (fun L => p ∈ L), (S.filter (fun r => r ∈ L)).card = 1 := by
      intro L hL
      have hmem : p ∈ S.filter (fun r => r ∈ L) := Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL).2⟩
      have hle : (S.filter (fun r => r ∈ L)).card ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ (S.filter (fun r => r ∈ L)).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.exists_pair_of_two_le_card h2
        have haL : a ∈ L := (Finset.mem_filter.mp ha).2
        have hbL : b ∈ L := (Finset.mem_filter.mp hb).2
        have hpa : p ∈ L := (Finset.mem_filter.mp hL).2
        have hlineL := Erdos101R1H2R1H2R2H1R1H1.line_eq_of_three hB (hBvB L (Finset.mem_filter.mp hL).1) haL hbL hab
        have h0 : a 0 = b 0 := by
          rw [hlineL] at hpa
          rw [Erdos101R1H2R1H2R2H1R1H1.vertical_line_eq hab hpa] at haL
          exact haL
        exact hab (by
          ext i
          fin_cases i
          · exact h0
          · rw [hlineL] at haL hbL
            exact haL.trans hbL.symm)
      have hge : 1 ≤ (S.filter (fun r => r ∈ L)).card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hsub' : Bv.filter (fun L => p ∈ L) ⊆ Bv.filter (fun L => p ∈ L) := subset_rfl
    by_contra hcon
    push_neg at hcon
    have h2 : 2 ≤ (Bv.filter (fun L => p ∈ L)).card := by omega
    obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.exists_pair_of_two_le_card h2
    have hd := hdisj' (Finset.mem_coe.mpr hL₁) (Finset.mem_coe.mpr hL₂) hne
    have hp₁ : p ∈ S.filter (fun r => r ∈ L₁) :=
      Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL₁).2⟩
    have hp₂ : p ∈ S.filter (fun r => r ∈ L₂) :=
      Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hL₂).2⟩
    exact (Finset.disjoint_left.mp hd) hp₁ hp₂
