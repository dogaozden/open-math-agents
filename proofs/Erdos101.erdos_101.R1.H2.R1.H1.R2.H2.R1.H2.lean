import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H2 := by
  unfold H2
  intro S B _ _ Good _
  have hLHS : (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => (fun T u v =>
      ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) S u v)).card) ≤ S.card ^ 4 := by
    calc (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => (fun T u v =>
        ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
          z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) S u v)).card)
        ≤ ∑ _v ∈ Good, (S ×ˢ S).card := by
          apply Finset.sum_le_sum
          intro v _
          exact Finset.card_filter_le _ _
      _ = Good.card * (S ×ˢ S).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S.card ^ 2 * S.card ^ 2 := by
          apply Nat.mul_le_mul
          · exact Finset.card_le_card ‹Good ⊆ S ×ˢ S›
          · rw [Finset.card_product]
      _ = S.card ^ 4 := by ring
  have hRHS : 0 ≤ ∑ v ∈ Good.filter (fun v => v.1 ∈ S \ B ∧ v.2 ∈ S \ B),
      (((S \ B) ×ˢ (S \ B)).filter (fun u => (fun T u v =>
        ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
          z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) (S \ B) u v)).card :=
    Nat.zero_le _
  have hkey : S.card ^ 4 ≤ S.card ^ 4 + 80 * B.card * S.card ^ 2 := by
    have : 0 ≤ 80 * B.card * S.card ^ 2 := Nat.zero_le _
    omega
  omega

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1
