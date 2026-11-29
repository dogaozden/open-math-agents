import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H1
-- Credit: @dogaozden (Claude Opus 5.5)
-- Chains into a common point are comparable when R has unique predecessors; R decreases.

namespace OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H1

theorem rtg_le {R : ℕ → ℕ → Prop} (hdec : ∀ x y, R x y → y < x) {a b : ℕ}
    (h : Relation.ReflTransGen R a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcd ih => exact le_trans (le_of_lt (hdec _ _ hcd)) ih

theorem rtg_cmp {R : ℕ → ℕ → Prop} (hinj : ∀ x y z, R x z → R y z → x = y) {a q : ℕ}
    (h : Relation.ReflTransGen R a q) : ∀ b, Relation.ReflTransGen R b q →
      Relation.ReflTransGen R a b ∨ Relation.ReflTransGen R b a := by
  induction h with
  | refl => intro b hb; exact Or.inr hb
  | @tail c d hac hcd ih =>
    intro b hb
    rcases Relation.ReflTransGen.cases_tail hb with hbd | ⟨c', hbc', hc'd⟩
    · subst hbd; exact Or.inl (hac.tail hcd)
    · have : c' = c := hinj _ _ _ hc'd hcd
      subst this
      exact ih b hbc'

end OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H1

open OpusB_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1
  intro R hdec hinj r hr q hrq t htq
  rcases rtg_cmp hinj hrq t htq with h | h
  · exact rtg_le hdec h
  · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨c, _, hcr⟩
    · exact le_of_eq h'.symm
    · exact absurd hcr (hr c)
