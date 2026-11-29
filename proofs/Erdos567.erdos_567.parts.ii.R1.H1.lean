import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1
import Mathlib

open SimpleGraph

namespace OMAD567

lemma card_eq {n : ℕ} (H : SimpleGraph (Fin n))
    {inst : DecidablePred (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)} :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card =
      H.edgeSet.ncard := by
  classical
  have himg : H.edgeSet = (fun p : Fin n × Fin n => s(p.1, p.2)) ''
      ↑(Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq, Prod.exists]
      constructor
      · intro hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact ⟨x, y, ⟨hlt, hxy⟩, rfl⟩
        · subst heq
          exact absurd hxy H.irrefl
        · exact ⟨y, x, ⟨hgt, hxy.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, ⟨-, hab⟩, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
  rw [himg, Set.ncard_image_of_injOn, Set.ncard_coe_finset]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hab hcd
  simp only at he
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · subst h1; subst h2
    exact absurd (hab.1.trans hcd.1) (lt_irrefl _)

end OMAD567

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1.H1 := by
  intro h
  obtain ⟨C₀, hC₀, hH⟩ := h
  refine ⟨(C₀ : ℝ), by positivity, ?_⟩
  intro n H _ hdeg
  have hnoiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w :=
    fun v => (H.degree_pos_iff_exists_adj v).mp (hdeg v)
  have hmain := hH n H hnoiso
  rw [OMAD567.card_eq H] at hmain
  have hle : SimpleGraph.graphRamsey Erdos567.K33 H ≤ C₀ * H.edgeSet.ncard := by
    apply Nat.sInf_le
    intro C
    rcases hmain C with ⟨a, b, ha, hb, hab, hadj⟩ | ⟨g, hg, hgadj⟩
    · left
      refine ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
      · intro x y hxy
        rcases x with i | j <;> rcases y with i' | j'
        · simp [Erdos567.K33] at hxy
        · exact hadj i j'
        · exact (hadj i' j).symm
        · simp [Erdos567.K33] at hxy
      · exact Function.Injective.sumElim ha hb hab
    · right
      refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
      intro u v huv
      rw [SimpleGraph.compl_adj]
      exact ⟨fun e => H.ne_of_adj huv (hg e), hgadj u v huv⟩
  exact_mod_cast hle
