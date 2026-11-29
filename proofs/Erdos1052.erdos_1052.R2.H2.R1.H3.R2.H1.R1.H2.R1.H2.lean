import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H2
-- Credit: @dogaozden
-- Split each parent's children at the cutoff c; a small child r <= c divides 1+p for at most one
-- parent p, so all small children together contribute at most #{r <= c} <= c + 1.

theorem ocC1052_h2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro V c hV L
  have hsplit : ∀ p, (V.filter (fun r => r ∣ 1 + p)).card =
      ((V.filter (fun r => r ≤ c)).filter (fun r => r ∣ 1 + p)).card +
        (L.filter (fun r => r ∣ 1 + p)).card := by
    intro p
    rw [← Finset.card_filter_add_card_filter_not (s := V.filter (fun r => r ∣ 1 + p))
      (fun r => r ≤ c)]
    congr 1
    · rw [Finset.filter_comm]
    · congr 1
      ext r
      simp only [L, Finset.mem_filter, not_le]
      tauto
  have hsmall : ∑ p ∈ V, ((V.filter (fun r => r ≤ c)).filter (fun r => r ∣ 1 + p)).card
      ≤ c + 1 := by
    have e : ∀ p ∈ V, ((V.filter (fun r => r ≤ c)).filter (fun r => r ∣ 1 + p)).card =
        ∑ r ∈ V.filter (fun r => r ≤ c), (if r ∣ 1 + p then 1 else 0) := by
      intro p _
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    calc ∑ r ∈ V.filter (fun r => r ≤ c), ∑ p ∈ V, (if r ∣ 1 + p then 1 else 0)
        ≤ ∑ r ∈ V.filter (fun r => r ≤ c), 1 := by
          apply Finset.sum_le_sum
          intro r hr
          rw [← Finset.card_filter]
          exact hV r (Finset.mem_filter.mp hr).1
      _ = (V.filter (fun r => r ≤ c)).card := by simp
      _ ≤ (Finset.range (c + 1)).card := by
          apply Finset.card_le_card
          intro r hr
          simp only [Finset.mem_filter] at hr
          exact Finset.mem_range.mpr (by omega)
      _ = c + 1 := Finset.card_range _
  calc ∑ p ∈ V, ((V.filter (fun r => r ∣ 1 + p)).card - 1)
      ≤ ∑ p ∈ V, (((V.filter (fun r => r ≤ c)).filter (fun r => r ∣ 1 + p)).card +
          ((L.filter (fun r => r ∣ 1 + p)).card - 1)) := by
        apply Finset.sum_le_sum
        intro p _
        rw [hsplit p]
        omega
    _ = ∑ p ∈ V, ((V.filter (fun r => r ≤ c)).filter (fun r => r ∣ 1 + p)).card +
          ∑ p ∈ V, ((L.filter (fun r => r ∣ 1 + p)).card - 1) := Finset.sum_add_distrib
    _ ≤ c + 1 + ∑ p ∈ V, ((L.filter (fun r => r ∣ 1 + p)).card - 1) := by omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H2 := ocC1052_h2
