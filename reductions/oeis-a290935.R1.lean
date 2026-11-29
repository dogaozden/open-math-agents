import OMAStatements.S_oeis_a290935

/-!
# oeis-a290935: split off the finite range

H1 is the statement for `n ≤ 150`, a finite computation checked case by case.
H2 is the open part `n > 150`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a290935_R1

open OMA.S_oeis_a290935

/-- The finite range `n ≤ 150`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 →
    (∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime)

/-- The open part `n > 150`. -/
def H2 : Prop :=
  ∀ n : ℕ, 150 < n →
    (∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290935.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 150 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a290935_R1
