import FormalConjectures.ErdosProblems.«500»

/-!
# Erdős Problem 500 (Turán's conjecture): an integer core for `ex₃(n, K₄³) ~ (5/9) C(n, 3)`

The target is a real asymptotic equivalence. `H2` is the integer core: for every `k`, eventually
`5 k C(n,3) ≤ 9 (k+1) ex₃(n, K₄³) ≤ 5 (k+2) C(n,3)`, i.e. the extremal number lies between
`(k/(k+1)) (5/9) C(n,3)` and `((k+2)/(k+1)) (5/9) C(n,3)`, with denominators cleared. `H1` is the
bridge: these give `|ex - (5/9) C(n,3)| ≤ (5/9) C(n,3) / (k+1)`, and choosing `k + 1 > 1/c` yields
the little-o bound defining `~`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3

open Filter Asymptotics
open scoped Topology

/-- Bridge: the integer two-sided bounds for every `k` give the asymptotic equivalence. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      5 * k * n.choose 3 ≤ 9 * (k + 1) * Hypergraph.cliqueExtremalNumber n 3 4 ∧
        9 * (k + 1) * Hypergraph.cliqueExtremalNumber n 3 4 ≤ 5 * (k + 2) * n.choose 3) →
    (fun n ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)) ~[atTop]
      fun n ↦ 5 / 9 * (n.choose 3 : ℝ)

/-- Integer core: eventually `5k C(n,3) ≤ 9(k+1) ex₃(n,K₄³) ≤ 5(k+2) C(n,3)`, for every `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    5 * k * n.choose 3 ≤ 9 * (k + 1) * Hypergraph.cliqueExtremalNumber n 3 4 ∧
      9 * (k + 1) * Hypergraph.cliqueExtremalNumber n 3 4 ≤ 5 * (k + 2) * n.choose 3

theorem main : H1 → H2 → type_of% @Erdos500.erdos_500.variants.turan_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3
