import FormalConjectures.ErdosProblems.«138»

/-!
# Erdős Problem 138 (quotient): an integer core for `W(k+1)/W(k) → ∞`

The target is `Tendsto` of a rational quotient. `H2` is the integer core: for every `M` there is
`K` such that every `k ≥ K` has `0 < W k` and `M · W k ≤ W (k + 1)`. `H1` is the bridge:
dividing by the positive `W k` gives `M ≤ W(k+1)/W(k)` eventually, and taking `M = ⌈b⌉`
for an arbitrary rational bound `b` gives divergence to `+∞`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2

open Filter

/-- Bridge: eventual integer ratio bounds `M · W k ≤ W (k+1)` for every `M` give `W(k+1)/W(k) → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < Erdos138.W k ∧ M * Erdos138.W k ≤ Erdos138.W (k + 1)) →
    atTop.Tendsto (fun k => ((Erdos138.W (k + 1) : ℚ) / (Erdos138.W k))) atTop

/-- Integer core: for every `M`, eventually `W k > 0` and `W (k + 1) ≥ M · W k`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < Erdos138.W k ∧ M * Erdos138.W k ≤ Erdos138.W (k + 1)

theorem main : H1 → H2 → type_of% @Erdos138.erdos_138.variants.quotient := fun h1 h2 => h1 h2

end OMA.R_Erdos138_erdos_138_variants_quotient_R2
