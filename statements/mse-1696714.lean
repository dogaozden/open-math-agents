import Mathlib

/-!
# Equal order and a smaller commutator subgroup: is the center at least as large?

Source: https://math.stackexchange.com/questions/1696714

The asker conjectures (after checking all groups of order at most 30): if `G₁` and `G₂` are
finite groups with `|G₁| = |G₂|` and `|G₁'| < |G₂'|`, where `G'` is the commutator subgroup,
then `|Z(G₁)| ≥ |Z(G₂)|`. The question asks for a proof or a counterexample.

Formalization notes:
* `main` is the conjectured implication, for all pairs of finite groups.
* `G'` is Mathlib's `commutator G = ⁅⊤, ⊤⁆` and `Z(G)` is `Subgroup.center G`.
-/

namespace OMA.S_mse_1696714

theorem main : ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂],
    Nat.card G₁ = Nat.card G₂ →
    Nat.card (commutator G₁) < Nat.card (commutator G₂) →
    Nat.card (Subgroup.center G₂) ≤ Nat.card (Subgroup.center G₁) := by
  sorry

end OMA.S_mse_1696714
