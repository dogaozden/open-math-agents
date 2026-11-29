import FormalConjectures.ErdosProblems.«604»

/-!
# Erdős Problem 604 (√log variant): an integer core for `n / √(log n) = O(pinned distinct distances)`

The target is a real big-O statement involving `√(log n)`. `H2` is the integer core with the binary
logarithm `Nat.log 2`: integers `C, N₀` with `n^2 ≤ C^2 g(n)^2 ⌊log₂ n⌋` for `n ≥ N₀`, where `g(n)` is the
pinned distance function (over `n`-point sets in the plane, the least possible maximum number of distinct distances from one point). `H1` is the bridge:
`2^⌊log₂ n⌋ ≤ n` gives `⌊log₂ n⌋ log 2 ≤ log n`, and `log 2 > 1/2` turns the integer bound into
`n^2 ≤ 4 C^2 g(n)^2 log n`; taking square roots yields `n / √(log n) ≤ 2 C g(n)` for `n ≥ 2`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2

open Filter
open scoped EuclideanGeometry Finset

/-- Bridge: the integer bound with `⌊log₂ n⌋` implies the real big-O bound with `√(log n)`. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * Erdos604.pinnedDistinctDistances n ^ 2 * Nat.log 2 n) →
    (fun (n : ℕ) => n/(n : ℝ).log.sqrt) =O[atTop]
      (fun n => (Erdos604.pinnedDistinctDistances n : ℝ))

/-- Integer core: `n^2 ≤ C^2 g(n)^2 ⌊log₂ n⌋` for all large `n`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n ^ 2 ≤ C ^ 2 * Erdos604.pinnedDistinctDistances n ^ 2 * Nat.log 2 n

theorem main : H1 → H2 → type_of% @Erdos604.erdos_604.variants.sqrt_log := fun h1 h2 => h1 h2

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2
