import OMAReductions.R_arxiv_1809_08324_R2
import Mathlib

/-! Double counting: if no pair has `r a b` and `s b a`, then for each `a` the sets `{b | r a b}`
and `{b | s b a}` are disjoint, so summing over `a` gives
`β |A||B| + α |A||B| ≤ |A||B|`, contradicting `α + β > 1`. -/

theorem OMA.solution : OMA.R_arxiv_1809_08324_R2.H1 := by
  intro α β hα hβ hab A B _ _ _ _ r s _ _ hr hs
  by_contra hno
  push Not at hno
  have key : ∀ a : A, (Finset.univ.filter (r a)).card +
      (Finset.univ.filter (fun b => s b a)).card ≤ Fintype.card B := by
    intro a
    have h1 : (Finset.univ.filter (r a)).card ≤
        (Finset.univ.filter (fun b => ¬ s b a)).card := by
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hno a b hb
    have h2 : (Finset.univ.filter (fun b => ¬ s b a)).card +
        (Finset.univ.filter (fun b => s b a)).card = Fintype.card B := by
      simp only [Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      have h3 : ∀ b : B, ((if ¬ s b a then 1 else 0) + (if s b a then 1 else 0) : ℕ) = 1 := by
        intro b
        by_cases h : s b a <;> simp [h]
      rw [Finset.sum_congr rfl (fun b _ => h3 b)]
      simp
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun a _ => key a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have swap : (∑ a : A, (Finset.univ.filter (fun b => s b a)).card) =
      ∑ b : B, (Finset.univ.filter (s b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap] at hsum
  have hR : (∑ a : A, (β * Fintype.card B)) ≤ ∑ a : A, ((Finset.univ.filter (r a)).card : ℝ) :=
    Finset.sum_le_sum (fun a _ => hr a)
  have hS : (∑ b : B, (α * Fintype.card A)) ≤ ∑ b : B, ((Finset.univ.filter (s b)).card : ℝ) :=
    Finset.sum_le_sum (fun b _ => hs b)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hR hS
  have hsumR : ((∑ a : A, (Finset.univ.filter (r a)).card : ℕ) : ℝ) +
      ((∑ b : B, (Finset.univ.filter (s b)).card : ℕ) : ℝ) ≤
      (Fintype.card A : ℝ) * Fintype.card B := by
    exact_mod_cast hsum
  push_cast at hsumR
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hAB := mul_pos hA hB
  nlinarith
