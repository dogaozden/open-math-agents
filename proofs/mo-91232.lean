import OMAStatements.S_mo_91232
import Mathlib

open OMA.S_mo_91232

namespace MO91232

lemma D_succ (n : ℕ) (x y : ℝ) :
    hermiteH (n + 2) x * hermiteH (n + 1) y - hermiteH (n + 1) x * hermiteH (n + 2) y =
      2 * (x - y) * hermiteH (n + 1) x * hermiteH (n + 1) y +
        2 * ((n : ℝ) + 1) * (hermiteH (n + 1) x * hermiteH n y - hermiteH n x * hermiteH (n + 1) y) := by
  simp only [hermiteH]
  ring

theorem solve : ∀ (n : ℕ) (x y : ℝ), x ≠ y →
    ∑ k ∈ Finset.range (n + 1),
        hermiteH k x * hermiteH k y / (2 ^ k * (Nat.factorial k : ℝ)) =
      (hermiteH (n + 1) x * hermiteH n y - hermiteH n x * hermiteH (n + 1) y) /
        (2 ^ (n + 1) * (Nat.factorial n : ℝ) * (x - y)) := by
  intro n x y hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, hermiteH, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, zero_add, pow_one, div_one, one_mul]
    field_simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, D_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end MO91232

theorem OMA.solution : type_of% @OMA.S_mo_91232.main := MO91232.solve
