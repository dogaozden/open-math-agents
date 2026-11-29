import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  intro h
  obtain ⟨K, hK, hA⟩ := h
  have sep : ∀ n, 2 ≤ n → Erdos789.IsSubsetSumSeparatingCard n (Nat.sqrt (n / K)) := by
    intro n hn A hAn
    obtain ⟨B, hBA, hcard, hsep⟩ := hA A (by omega)
    refine ⟨B, hBA, ?_, ?_⟩
    · have hle : n / K ≤ B.card ^ 2 := Nat.div_le_of_le_mul (by rw [← hAn]; exact hcard)
      calc Nat.sqrt (n / K) ≤ Nat.sqrt (B.card ^ 2) := Nat.sqrt_le_sqrt hle
        _ = B.card := Nat.sqrt_eq' _
    · intro T hT S hS _ _ hsum
      have h1 := hsep (T \ S) (Finset.sdiff_subset.trans hT) (S \ T)
        (Finset.sdiff_subset.trans hS) disjoint_sdiff_sdiff ?_
      · have c1 := Finset.card_sdiff_add_card_inter T S
        have c2 := Finset.card_sdiff_add_card_inter S T
        rw [Finset.inter_comm] at c2
        omega
      · have e1 := Finset.sum_sdiff (f := fun a : ℤ => a) (Finset.inter_subset_left : T ∩ S ⊆ T)
        have e2 := Finset.sum_sdiff (f := fun a : ℤ => a) (Finset.inter_subset_right : T ∩ S ⊆ S)
        rw [show T \ (T ∩ S) = T \ S by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at e1
        rw [show S \ (T ∩ S) = S \ T by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto] at e2
        linarith
  have bdd : ∀ n, BddAbove {m | Erdos789.IsSubsetSumSeparatingCard n m} := by
    intro n
    refine ⟨n, fun m hm => ?_⟩
    have hcardA : ((Finset.range n).image (fun i : ℕ => (i : ℤ))).card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨B, hBA, hmB, -⟩ := hm _ hcardA
    have := Finset.card_le_card hBA
    omega
  have hge : ∀ n, 2 ≤ n → Nat.sqrt (n / K) ≤ Erdos789.subsetSumThreshold n :=
    fun n hn => le_csSup (bdd n) (sep n hn)
  apply Asymptotics.IsBigO.of_bound (5 * (K : ℝ))
  rw [Filter.eventually_atTop]
  refine ⟨2 * K + 2, fun n hn => ?_⟩
  have hge' := hge n (by omega)
  set s := Nat.sqrt (n / K) with hsdef
  have hKn : 1 ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hKn)
  have hlt : n / K < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (n / K)
  have hnK : n < K * (n / K + 1) := Nat.lt_mul_div_succ n hK
  have hn5 : n ≤ 5 * K * (s * s) := by
    have h2 : (s + 1) * (s + 1) ≤ 4 * (s * s) := by nlinarith
    have h3 : K * (n / K + 1) ≤ K * (4 * (s * s)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hh : (s : ℝ) ≤ Erdos789.subsetSumThreshold n := by exact_mod_cast hge'
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn5R : (n : ℝ) ≤ 5 * K * (s * s) := by exact_mod_cast hn5
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hsq : Real.sqrt n ≤ 5 * K * s := by
    calc Real.sqrt n ≤ Real.sqrt ((5 * K * s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 5 * K * s := Real.sqrt_sq (by positivity)
  calc Real.sqrt n ≤ 5 * K * s := hsq
    _ ≤ 5 * K * Erdos789.subsetSumThreshold n := by
        apply mul_le_mul_of_nonneg_left hh; positivity
