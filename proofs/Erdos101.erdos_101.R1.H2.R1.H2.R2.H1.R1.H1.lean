import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R1.H1`

`Bv` consists of vertical lines carrying at least two points of `S`. Distinct such lines
are disjoint on `S` and each carries at least three points of `S` (the hypothesis gives
`x, y, z ∈ S` on the line with `x ≠ y`, and since the line is vertical, `x 0 = y 0`, so
`z` lies on the line and `z ≠ x`, `z ≠ y`). Hence `3 * |Bv| ≤ |S|`, and a point of `S`
lies on at most one vertical line.
-/

namespace OMA.Erdos101R1H2R1H2R2H1R1H1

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

end OMA.Erdos101R1H2R1H2R2H1R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro S B hB
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hBv_sub : Bv ⊆ B := Finset.filter_subset _ _
  -- each line in Bv is vertical, and carries at least three points of S
  have hvert : ∀ L ∈ Bv, ∃ a : ℝ, (L : Set ℝ²) = {u : ℝ² | u 0 = a} := by
    intro L hL
    obtain ⟨p, hpS, q, hqS, hpL, hqL, hpq, h0⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨p 0, (OMA.Erdos101R1H2R1H2R2H1R1H1.vertical_line_eq hpq h0).trans
      (by rw [← h0]) ▸ (OMA.Erdos101R1H2R1H2R2H1R1H1.vertical_line_eq hpq h0)⟩
  have hthree : ∀ L ∈ Bv, 3 ≤ (S.filter (fun r => r ∈ L)).card := by
    intro L hL
    obtain ⟨x, hxS, y, hyS, z, hzS, hxy, hzx, hzy, hline, hzL⟩ := hB L (hBv_sub hL)
    obtain ⟨p, hpS, q, hqS, hpL, hqL, hpq, h0⟩ := (Finset.mem_filter.mp hL).2
    have heq : (L : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
      rw [← hline]
      exact OMA.Erdos101R1H2R1H2R2H1R1H1.vertical_line_eq hpq h0
    have hx0 : x 0 = p 0 := by
      have : x ∈ (L : Set ℝ²) := by rw [hline]; exact mem_affineSpan_left _ (right_mem_affineSpan_pair _ _ _)
      rw [heq] at this; exact this
    have hy0 : y 0 = p 0 := by
      have : y ∈ (L : Set ℝ²) := by rw [hline]; exact mem_affineSpan_right _ _ _
      rw [heq] at this; exact this
    have hz0 : z 0 = p 0 := by rw [heq] at hzL; exact hzL
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun r => r ∈ L) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rcases hw with rfl | rfl | rfl
        · exact hxS
        · exact hyS
        · exact hzS
      · rw [heq]
        rcases hw with rfl | rfl | rfl
        · exact hx0
        · exact hy0
        · exact hz0
    have hcard3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy]
      · simp [hxy, hzx]
    calc 3 = ({x, y, z} : Finset ℝ²).card := hcard3.symm
      _ ≤ _ := Finset.card_le_card hsub
  -- distinct lines in Bv are disjoint on S
  have hdisj : (Bv : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => S.filter (fun r => r ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨a, ha⟩ := hvert L₁ hL₁
    obtain ⟨b, hb⟩ := hvert L₂ hL₂
    apply Finset.disjoint_left.mpr
    intro r hr₁ hr₂
    have hr₁' : r 0 = a := by rw [ha] at hr₁; exact (Finset.mem_filter.mp hr₁).2
    have hr₂' : r 0 = b := by rw [hb] at hr₂; exact (Finset.mem_filter.mp hr₂).2
    apply hne
    apply SetLike.coe_injective
    rw [ha, hb, ← hr₁', ← hr₂']
  have hsub : Bv.biUnion (fun L => S.filter (fun r => r ∈ L)) ⊆ S := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hrL).1
  constructor
  · calc 3 * Bv.card = ∑ _L ∈ Bv, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ Bv, (S.filter (fun r => r ∈ L)).card := Finset.sum_le_sum hthree
      _ = (Bv.biUnion (fun L => S.filter (fun r => r ∈ L))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  · intro p _
    rw [Finset.card_le_one]
    intro L₁ hL₁ L₂ hL₂
    obtain ⟨a, ha⟩ := hvert L₁ (Finset.mem_filter.mp hL₁).1
    obtain ⟨b, hb⟩ := hvert L₂ (Finset.mem_filter.mp hL₂).1
    have hp₁ : p ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp hL₁).2
    have hp₂ : p ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp hL₂).2
    rw [ha] at hp₁
    rw [hb] at hp₂
    apply SetLike.coe_injective
    rw [ha, hb, ← hp₁, ← hp₂]
