import OMAReductions.R_oeis_a243956_R1
import Mathlib
/-!
# A243956, step `oeis-a243956.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a243956_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 701 < n → 1701 < n → n ≤ 3000 →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 701 < n → 1701 < n → 3000 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a243956_R1_H2_R1
