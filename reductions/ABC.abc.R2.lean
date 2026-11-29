import FormalConjectures.Wikipedia.ABC

/-!
# The abc conjecture: an integer core over exponents `1 + 1/j`

The target quantifies over real `ε > 0` with the real power `rad(abc)^(1+ε)`. `H2` is the integer
core: for every `j ≥ 1` only finitely many coprime triples `a + b = c` have `rad(abc)^(j+1) < c^j`
(natural powers only). `H1` is the bridge: given `ε > 0` pick `j` with `1/j ≤ ε`; since
`rad(abc) ≥ 1`, `rad^(1+1/j) ≤ rad^(1+ε) < c`, and raising to the `j`-th power gives
`rad^(j+1) < c^j`, so the `ε`-set is contained in the finite `j`-set.
-/

-- Credit: @dogaozden

namespace OMA.R_ABC_abc_R2

/-- Bridge: finiteness of the integer exceptional sets for every `j` gives the real statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ ABC.radical (a * b * c) ^ (j + 1) < c ^ j}.Finite) →
    ∀ (ε : ℝ), 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (ABC.radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/-- Integer core: for every `j ≥ 1`, finitely many coprime `a + b = c` have `rad(abc)^(j+1) < c^j`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ ABC.radical (a * b * c) ^ (j + 1) < c ^ j}.Finite

theorem main : H1 → H2 → type_of% @ABC.abc := fun h1 h2 => h1 h2

end OMA.R_ABC_abc_R2
