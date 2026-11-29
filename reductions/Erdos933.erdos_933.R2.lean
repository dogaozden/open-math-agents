import FormalConjectures.ErdosProblems.«933»

/-!
# Erdős Problem 933: an integer core for `limsup 2^k 3^l / (n log n) = ∞`

The target is an `EReal` `limsup` of a real quotient involving `Real.log`. `H2` is the integer
core: for every `M` and every threshold `N₀`, some `n ≥ max N₀ 2` has
`M · n · (⌊log₂ n⌋ + 1) ≤ 2^{k(n)} 3^{l(n)}`. `H1` is the bridge: `log n < ⌊log₂ n⌋ + 1`
(as `n < 2^{⌊log₂ n⌋+1}` and `log 2 < 1`), so the quotient exceeds `M` frequently, every tail
supremum is `⊤`, and so is the `limsup`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos933_erdos_933_R2

open Filter

/-- Bridge: frequent integer lower bounds `M n (⌊log₂ n⌋+1) ≤ 2^k 3^l` give `limsup = ⊤`. -/
def H1 : Prop :=
  (∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 2 ≤ n ∧
      M * n * (Nat.log 2 n + 1) ≤ 2 ^ Erdos933.k n * 3 ^ Erdos933.l n) →
    atTop.limsup (fun n : ℕ ↦
      ((((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) : EReal)) = ⊤

/-- Integer core: `2^k 3^l ≥ M · n · (⌊log₂ n⌋ + 1)` for arbitrarily large `n`, for every `M`. -/
def H2 : Prop :=
  ∀ M N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 2 ≤ n ∧
    M * n * (Nat.log 2 n + 1) ≤ 2 ^ Erdos933.k n * 3 ^ Erdos933.l n

theorem main : H1 → H2 → type_of% @Erdos933.erdos_933 := fun h1 h2 => h1 h2

end OMA.R_Erdos933_erdos_933_R2
