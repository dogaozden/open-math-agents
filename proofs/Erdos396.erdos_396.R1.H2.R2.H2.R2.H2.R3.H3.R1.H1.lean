import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R1.H1
-- Credit: @dogaozden
-- Kummer: v_p(C(2c,c)) counts carries j of c + c. With n = c p^v + i (i < p, v ≥ 1),
-- n mod p^(j+v) = (c mod p^j) p^v + i, so each carry j of c gives a carry j+v of n + n,
-- and p ≤ 2i adds the carry at position 1, which is below every shifted one.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := by
  intro p n i v c hp hn hi hv
  have hp1 : 1 < p := hp.one_lt
  have hpv : p ≤ p ^ v := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have hC : c.centralBinom.factorization p = ((Finset.Ico 1 (Nat.log p (c + c) + 1)).filter
      (fun j => p ^ j ≤ c % p ^ j + c % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  rw [hC]
  have memT : ∀ j, 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) →
      j ∈ (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj h
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hj, Nat.le_log_of_pow_le hp1 (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))⟩, h⟩
  have hmod : ∀ j, n % p ^ (j + v) = (c % p ^ j) * p ^ v + i := by
    intro j
    have hlt : (c % p ^ j) * p ^ v + i < p ^ (j + v) := by
      have h1 : c % p ^ j + 1 ≤ p ^ j := Nat.mod_lt _ (pow_pos hp.pos _)
      have h2 : (c % p ^ j + 1) * p ^ v ≤ p ^ j * p ^ v := Nat.mul_le_mul_right _ h1
      rw [pow_add]
      nlinarith
    have hdec : n = (c % p ^ j) * p ^ v + i + p ^ (j + v) * (c / p ^ j) := by
      rw [hn, pow_add]
      conv_lhs => rw [← Nat.mod_add_div c (p ^ j)]
      ring
    rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have himg : (((Finset.Ico 1 (Nat.log p (c + c) + 1)).filter
      (fun j => p ^ j ≤ c % p ^ j + c % p ^ j)).image (fun j => j + v)) ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
    have hj1' := (mem_Ico.mp hj1).1
    apply memT (j + v) (by omega)
    rw [hmod, pow_add]
    have h3 : p ^ j * p ^ v ≤ (c % p ^ j + c % p ^ j) * p ^ v := Nat.mul_le_mul_right _ hj2
    nlinarith
  have hcard : (((Finset.Ico 1 (Nat.log p (c + c) + 1)).filter
      (fun j => p ^ j ≤ c % p ^ j + c % p ^ j)).image (fun j => j + v)).card =
      ((Finset.Ico 1 (Nat.log p (c + c) + 1)).filter
      (fun j => p ^ j ≤ c % p ^ j + c % p ^ j)).card :=
    card_image_of_injective _ (add_left_injective v)
  by_cases h2i : p ≤ 2 * i
  · rw [if_pos h2i]
    have hmod1 : n % p = i := by
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      have hn' : n = i + p * (c * p ^ w) := by rw [hn, pow_succ]; ring
      rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have h1T := memT 1 le_rfl (by rw [pow_one, hmod1]; exact h2i)
    have h1notin : 1 ∉ (((Finset.Ico 1 (Nat.log p (c + c) + 1)).filter
        (fun j => p ^ j ≤ c % p ^ j + c % p ^ j)).image (fun j => j + v)) := by
      intro h
      obtain ⟨j, hj, hj'⟩ := mem_image.mp h
      have := (mem_Ico.mp (mem_filter.mp hj).1).1
      omega
    rw [← hcard, ← card_insert_of_notMem h1notin]
    exact card_le_card (insert_subset h1T himg)
  · rw [if_neg h2i, add_zero, ← hcard]
    exact card_le_card himg
