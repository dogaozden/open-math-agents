import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3
import Mathlib

open Nat

lemma odd_prime_mod4 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have h4 : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  omega

lemma pow_odd_mod4 (p e : ℕ) (hp : p % 4 = 1) : p ^ e % 4 = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc p ^ k * p % 4 = (p ^ k % 4) * (p % 4) % 4 := Nat.mul_mod _ _ _
      _ = 1 * 1 % 4 := by rw [ih, hp]
      _ = 1 := by norm_num

lemma pow_odd_mod4_three (p e : ℕ) (hp : p % 4 = 3) (he : Even e) : p ^ e % 4 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have h : p ^ 2 % 4 = 1 := by
    calc p ^ 2 % 4 = (p % 4) * (p % 4) % 4 := by rw [pow_two, Nat.mul_mod]
      _ = 3 * 3 % 4 := by rw [hp]
      _ = 1 := by norm_num
  have : p ^ (k + k) = (p ^ 2) ^ k := by
    rw [← pow_mul]; ring_nf
  rw [this]
  clear hp
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc (p ^ 2) ^ m * p ^ 2 % 4 = ((p ^ 2) ^ m % 4) * (p ^ 2 % 4) % 4 := Nat.mul_mod _ _ _
      _ = 1 * 1 % 4 := by rw [ih, h]
      _ = 1 := by norm_num

lemma odd_pow_odd (p e : ℕ) (hp : p % 2 = 1) : p ^ e % 2 = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc p ^ k * p % 2 = (p ^ k % 2) * (p % 2) % 2 := Nat.mul_mod _ _ _
      _ = 1 * 1 % 2 := by rw [ih, hp]
      _ = 1 := by norm_num

lemma val_two_eq_one_of_mod4 (n : ℕ) (hn : n % 4 = 2) : n.factorization 2 = 1 := by
  have hne : n ≠ 0 := by omega
  have hdvd : 2 ∣ n := by omega
  have hnot4 : ¬ (4 ∣ n) := by omega
  have hpos : 0 < n.factorization 2 := by
    rw [Nat.Prime.factorization_pos_iff]
    exact ⟨Nat.prime_two, hdvd⟩
  have hle : n.factorization 2 ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have : 4 ∣ n := by
      have h2 : 2 ^ 2 ∣ n := by
        rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne]
        exact hlt
      simpa using h2
    exact hnot4 this
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H2 := by
  intro p e hp h2 he
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := odd_prime_mod4 p hp h2
  have hpowmod4 : p ^ e % 4 = 1 := by
    rcases hmod4 with h | h
    · exact pow_odd_mod4 p e h
    · rcases he with he' | he'
      · exact pow_odd_mod4_three p e h he'
      · omega
  have hsum : (1 + p ^ e) % 4 = 2 := by omega
  exact val_two_eq_one_of_mod4 (1 + p ^ e) hsum
