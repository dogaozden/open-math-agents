import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro S B _hS hB Good hGood
  have hLHS : (∑ v ∈ Good, ((S ×ˢ S).filter (fun u =>
      ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
        line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
        z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2])).card) ≤ S.card ^ 4 := by
    calc (∑ v ∈ Good, ((S ×ˢ S).filter (fun u =>
        ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
          z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2])).card)
        ≤ ∑ _v ∈ Good, (S ×ˢ S).card := by
          apply sum_le_sum
          intro v _
          exact card_filter_le _ _
      _ = Good.card * (S ×ˢ S).card := by rw [sum_const, smul_eq_mul]
      _ ≤ S.card ^ 4 := by
          have h1 : Good.card ≤ S.card ^ 2 := by
            calc Good.card ≤ (S ×ˢ S).card := card_le_card hGood
              _ = S.card * S.card := card_product S S
              _ = S.card ^ 2 := by ring
          have h2 : (S ×ˢ S).card = S.card ^ 2 := by
            rw [card_product]; ring
          calc Good.card * (S ×ˢ S).card ≤ S.card^2 * S.card^2 := by
                apply Nat.mul_le_mul h1 (le_of_eq h2)
            _ = S.card ^ 4 := by ring
  omega
