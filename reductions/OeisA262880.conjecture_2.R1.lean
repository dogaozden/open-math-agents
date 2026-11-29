import FormalConjectures.OEIS.«262880»

/-!
# OeisA262880.conjecture_2: split off the finite range

H1 is part (ii) of the conjecture for n ≤ 200 (a finite computation, checked with explicit
witnesses for each of the three coefficient pairs). H2 is the open part, n > 200.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA262880_conjecture_2_R1

/-- The finite range n ≤ 200. -/
def H1 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs2 → ∀ n : ℕ, n ≤ 200 →
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

/-- The open part: n > 200. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ OeisA262880.pairs2 → ∀ n : ℕ, 200 < n →
    ∃ w x y z : ℕ, n = Nat.triangular w + 2 * x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

theorem main : H1 → H2 → type_of% @OeisA262880.conjecture_2 := by
  intro h1 h2 p hp n
  rcases Nat.lt_or_ge 200 n with hN | hN
  · exact h2 p hp n hN
  · exact h1 p hp n hN

end OMA.R_OeisA262880_conjecture_2_R1
