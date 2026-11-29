import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R1
import Mathlib

namespace OMAD694

lemma odd_le_totient_sq : ∀ x : ℕ, Odd x → x ≤ Nat.totient x ^ 2 := by
  intro x
  induction x using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hodd
      obtain ⟨u, hu⟩ : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      omega
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    rw [Nat.totient_prime_pow hp hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hq : 1 ≤ (r + 2) ^ m := Nat.one_le_pow _ _ (by omega)
    have hr : r + 2 ≤ (r + 1) * (r + 1) := by nlinarith
    calc (r + 2) ^ (m + 1) = (r + 2) ^ m * (r + 2) := pow_succ _ _
      _ ≤ (r + 2) ^ m * ((r + 1) * (r + 1)) := Nat.mul_le_mul_left _ hr
      _ ≤ ((r + 2) ^ m * (r + 2) ^ m) * ((r + 1) * (r + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = ((r + 2) ^ m * (r + 2 - 1)) ^ 2 := by
          rw [show r + 2 - 1 = r + 1 by omega]; ring
  | zero => intro h; exact absurd h (by decide)
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.mp hodd
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hao) (ihb hbo)

lemma le_two_totient_sq (x : ℕ) (hx : 0 < x) : x ≤ 2 * Nat.totient x ^ 2 := by
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
  have hcop : Nat.Coprime (2 ^ k) y :=
    Nat.Coprime.pow_left k ((Nat.coprime_two_left).mpr hy)
  rw [Nat.totient_mul hcop]
  have hyle := odd_le_totient_sq y hy
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, one_mul, Nat.totient_one]
    nlinarith
  · rw [Nat.totient_prime_pow Nat.prime_two hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, show (2:ℕ) - 1 = 1 by rfl, mul_one]
    have h2 : 2 ^ (j + 1) ≤ 2 * (2 ^ j) ^ 2 := by
      rw [pow_succ, sq]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      nlinarith
    calc 2 ^ (j + 1) * y ≤ (2 * (2 ^ j) ^ 2) * (Nat.totient y ^ 2) := Nat.mul_le_mul h2 hyle
      _ = 2 * (2 ^ j * Nat.totient y) ^ 2 := by ring

end OMAD694

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_carmichael_R1.H1 := by
  intro h
  obtain ⟨m, hm4, hdvd, hk⟩ := h
  have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  refine ⟨Nat.totient m, hpos, m, rfl, ?_⟩
  intro m' hm'
  by_contra hne
  have hm'0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | h0
    · subst h0; simp at hm'; omega
    · exact h0
  have hb := OMAD694.le_two_totient_sq m' hm'0
  rw [hm'] at hb
  rcases Nat.even_or_odd m' with ⟨k', hk'⟩ | hodd
  · have h2k : 2 * k' = m' := by omega
    exact hk k' (by omega) (by omega) (by omega) (by rw [h2k]; exact hm')
  · have hcop : Nat.Coprime 2 m' := (Nat.coprime_two_left).mpr hodd
    have htot : Nat.totient (2 * m') = Nat.totient m' := Nat.totient_two_mul_of_odd hodd
    obtain ⟨j, hj⟩ := hodd
    obtain ⟨t, ht⟩ := hdvd
    exact hk m' (by omega) (by omega) (by omega) (by rw [htot]; exact hm')
