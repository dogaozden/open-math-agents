import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H2
  intro d F hF hdeg
  have hmp : ∀ s : Multiset (MvPolynomial (Fin 2) ℝ), (∀ g ∈ s, g ≠ 0) →
      s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      have ha : a ≠ 0 := h a (Multiset.mem_cons_self _ _)
      have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => h 0 (Multiset.mem_cons_of_mem h0) rfl)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        MvPolynomial.totalDegree_mul_of_isDomain ha hs, ih (fun g hg => h g (Multiset.mem_cons_of_mem hg))]
  have hirr : ∀ g ∈ UniqueFactorizationMonoid.factors F, Irreducible g :=
    fun g hg => UniqueFactorizationMonoid.irreducible_of_factor g hg
  have hne : ∀ g ∈ UniqueFactorizationMonoid.factors F, g ≠ 0 := fun g hg => (hirr g hg).ne_zero
  have hdeg1 : ∀ g ∈ UniqueFactorizationMonoid.factors F, 1 ≤ g.totalDegree := by
    intro g hg
    by_contra h
    push_neg at h
    have h0 : g.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    apply (hirr g hg).not_isUnit
    have hc : g.coeff 0 ≠ 0 := by
      intro h'
      apply hne g hg
      rw [hC, h', map_zero]
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF
  have hprod_ne : (UniqueFactorizationMonoid.factors F).prod ≠ 0 :=
    Multiset.prod_ne_zero (fun h0 => hne 0 h0 rfl)
  have hdegF : (UniqueFactorizationMonoid.factors F).prod.totalDegree ≤ F.totalDegree := by
    conv_rhs => rw [← hu]
    rw [MvPolynomial.totalDegree_mul_of_isDomain hprod_ne u.ne_zero]
    omega
  refine ⟨(UniqueFactorizationMonoid.factors F).toFinset, ?_, ?_, ?_⟩
  · calc _ ≤ Multiset.card (UniqueFactorizationMonoid.factors F) := Multiset.toFinset_card_le _
      _ = ((UniqueFactorizationMonoid.factors F).map (fun _ => 1)).sum := by simp
      _ ≤ ((UniqueFactorizationMonoid.factors F).map MvPolynomial.totalDegree).sum :=
          Multiset.sum_map_le_sum_map _ _ hdeg1
      _ = (UniqueFactorizationMonoid.factors F).prod.totalDegree := (hmp _ hne).symm
      _ ≤ d := hdegF.trans hdeg
  · intro g hg
    have hg' := Multiset.mem_toFinset.mp hg
    have hdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hg'
    refine ⟨hirr g hg', ?_, hdvd⟩
    obtain ⟨h, hh⟩ := hdvd
    have hh0 : h ≠ 0 := by
      intro h0
      apply hF
      rw [hh, h0, mul_zero]
    have : g.totalDegree ≤ F.totalDegree := by
      rw [hh, MvPolynomial.totalDegree_mul_of_isDomain (hne g hg') hh0]
      omega
    exact this.trans hdeg
  · intro p hp
    rw [← hu, map_mul] at hp
    have hu0 : MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (fun i => p i))).ne_zero
    have hp' : MvPolynomial.eval (fun i => p i) (UniqueFactorizationMonoid.factors F).prod = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact h
      · exact absurd h hu0
    rw [map_multiset_prod] at hp'
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp')
    exact ⟨x, Multiset.mem_toFinset.mpr hx, hx0⟩

end ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2.H2 := ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2.leaf
