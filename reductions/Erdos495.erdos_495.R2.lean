import FormalConjectures.ErdosProblems.«495»

/-!
# Erdős Problem 495: a frequent-bound core for `liminf n ‖nα‖ ‖nβ‖ = 0`

The target is a `liminf` of a nonnegative real sequence. `H2` is the core without limits: for
all `α, β`, every `m` and every threshold `N₀`, some `n ≥ N₀` has
`(m + 1) · n ‖nα‖ ‖nβ‖ ≤ 1`. `H1` is the bridge: the sequence is nonnegative (so bounded below
and cobounded), and it is frequently at most `1/(m+1)` for every `m`, which squeezes the
`liminf` to `0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos495_erdos_495_R2

open Filter

/-- Bridge: frequent bounds `(m+1) n ‖nα‖ ‖nβ‖ ≤ 1` force the liminf to be `0`. -/
def H1 : Prop :=
  (∀ α β : ℝ, ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1) →
    ∀ α β : ℝ, liminf (fun n : ℕ ↦ (n : ℝ) * distToNearestInt (n * α)
      * distToNearestInt (n * β)) atTop = 0

/-- Core: for every `m`, arbitrarily large `n` have `n ‖nα‖ ‖nβ‖ ≤ 1/(m+1)`. -/
def H2 : Prop :=
  ∀ α β : ℝ, ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
    ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1

theorem main : H1 → H2 → type_of% @Erdos495.erdos_495 := fun h1 h2 => h1 h2

end OMA.R_Erdos495_erdos_495_R2
