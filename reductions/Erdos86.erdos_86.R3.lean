import FormalConjectures.ErdosProblems.«86»

/-!
# Erdős Problem 86: an integer core for the `(1/2 + o(1)) n 2^(n-1)` threshold

The target quantifies over every real `ε > 0` and compares the real number `(1/2 + ε) n 2^(n-1)`
with the edge count. `H2` is the integer core: for every positive integer `k`, eventually every
subgraph of `Q_n` with `(k + 2) n 2^(n-1) ≤ 2 k e(H)` (that is, at least `(1/2 + 1/k) n 2^(n-1)`
edges, cleared of denominators) contains a `C_4`. `H1` is the bridge: given `ε > 0` choose `k`
with `1/k < ε` (Archimedes) and convert the real edge inequality into the integer one.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos86_erdos_86_R3

open Filter SimpleGraph

/-- Bridge: the integer thresholds `(1/2 + 1/k)` for all `k` imply the real `(1/2 + ε)` statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n → (k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * H.edgeSet.ncard → cycleGraph 4 ⊑ H) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
        (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
          cycleGraph 4 ⊑ H

/-- Integer core: for every `k ≥ 1`, eventually `2 k e(H) ≥ (k + 2) n 2^(n-1)` forces a `C_4` in `H ≤ Q_n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : SimpleGraph (Fin n → Bool),
    H ≤ hypercube n → (k + 2) * n * 2 ^ (n - 1) ≤ 2 * k * H.edgeSet.ncard → cycleGraph 4 ⊑ H

theorem main : H1 → H2 → type_of% @Erdos86.erdos_86 := fun h1 h2 => h1 h2

end OMA.R_Erdos86_erdos_86_R3
