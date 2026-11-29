import OMAStatements.S_opg_the_large_sets_conjecture
import Mathlib
/-!
# Reduction opg-the-large-sets-conjecture.R2: split off sets containing all multiples of some `d`
If `L` contains every positive multiple of some `d`, then `L` is `r`-large for every `r` by
van der Waerden's theorem (here via the Gallai–Witt / Hales–Jewett homothetic-copy theorem).
* `H1`: `L` contains `dℕ⁺` for some `d > 0`;
* `H2`: `L` contains no such set (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_opg_the_large_sets_conjecture_R2
open OMA.S_opg_the_large_sets_conjecture

/-- Sets containing all positive multiples of some `d > 0`. -/
def H1 : Prop := ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (∃ d > 0, ∀ m > 0, d * m ∈ L) →
    IsLarge L 2 → ∀ r : ℕ, 0 < r → IsLarge L r

/-- Sets containing no such multiple set (the open core). -/
def H2 : Prop := ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d > 0, ∀ m > 0, d * m ∈ L) →
    IsLarge L 2 → ∀ r : ℕ, 0 < r → IsLarge L r

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_large_sets_conjecture.main := by
  intro h1 h2 L hpos h2L r hr
  by_cases hd : ∃ d > 0, ∀ m > 0, d * m ∈ L
  · exact h1 L hpos hd h2L r hr
  · exact h2 L hpos hd h2L r hr

end OMA.R_opg_the_large_sets_conjecture_R2
