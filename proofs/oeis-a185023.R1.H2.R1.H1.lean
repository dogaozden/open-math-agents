import OMAReductions.R_oeis_a185023_R1_H2_R1
import Mathlib

/-! Per class `n = 3^j q + r`: the first `j` iterates are linear in `q` with fixed residues mod `3`,
so `s` is explicit, and `(4n + 1) 256 ≤ 1025 n` turns `1025^s < 3^j 256^s` into the claim. -/

lemma OMA.A185023.s0 {v w : ℕ} (h : v = 3 * w) : OMA.S_oeis_a185023.f v = w := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_pos (by omega)]; omega

lemma OMA.A185023.s1 {v w : ℕ} (h : v = 3 * w + 1) : OMA.S_oeis_a185023.f v = 4 * w + 1 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_pos (by omega)]; omega

lemma OMA.A185023.s2 {v w : ℕ} (h : v = 3 * w + 2) : OMA.S_oeis_a185023.f v = 4 * w + 3 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_neg (by omega)]; omega

lemma OMA.A185023.ineq (n s k : ℕ) (hn : 256 ≤ n) (h : 1025 ^ s < 3 ^ k * 256 ^ s) :
    (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  have h1 : (4 * n + 1) * 256 ≤ 1025 * n := by omega
  have h2 : ((4 * n + 1) * 256) ^ s ≤ (1025 * n) ^ s := Nat.pow_le_pow_left h1 s
  rw [mul_pow, mul_pow] at h2
  have h3 : 1025 ^ s * n ^ s < 3 ^ k * 256 ^ s * n ^ s :=
    Nat.mul_lt_mul_of_pos_right h (by positivity)
  have h4 : (4 * n + 1) ^ s * 256 ^ s < (3 ^ k * n ^ s) * 256 ^ s := by
    calc (4 * n + 1) ^ s * 256 ^ s ≤ 1025 ^ s * n ^ s := h2
      _ < 3 ^ k * 256 ^ s * n ^ s := h3
      _ = (3 ^ k * n ^ s) * 256 ^ s := by ring
  exact Nat.lt_of_mul_lt_mul_right h4


lemma OMA.A185023.c2_2 (n : ℕ) (hn : 256 ≤ n) (h : n % 9 = 2) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 2 := ⟨n / 9, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 9 * q + 2 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 12 * q + 3 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 9 * q + 2) (w := 3 * q + 0) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 4 * q + 1 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s0 (v := 12 * q + 3) (w := 4 * q + 1) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 0 := by rw [e1]; omega
  refine ⟨2, by norm_num, ?_⟩
  intro s
  have hs : s = 1 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 1 2 hn (by norm_num)

lemma OMA.A185023.c2_7 (n : ℕ) (hn : 256 ≤ n) (h : n % 9 = 7) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 9 * q + 7 := ⟨n / 9, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 9 * q + 7 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 12 * q + 9 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 9 * q + 7) (w := 3 * q + 2) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 4 * q + 3 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s0 (v := 12 * q + 9) (w := 4 * q + 3) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 0 := by rw [e1]; omega
  refine ⟨2, by norm_num, ?_⟩
  intro s
  have hs : s = 1 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 1 2 hn (by norm_num)

theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H1 := by
  intro n hn _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h
  · exact OMA.A185023.c2_2 n hn h
  · exact OMA.A185023.c2_7 n hn h
