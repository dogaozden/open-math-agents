import Mathlib

/-!
# Cut discrepancy of every graph

Source: https://mathoverflow.net/questions/115457

There is no family with maximum cut discrepancy `o(n^(3/2))` relative
 to edge density one half. The sum in `cut` counts each crossing edge once.
-/
namespace OMA.S_mo_115457
open Finset

noncomputable def cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ i ∈ S, ∑ j ∈ (univ \ S), if G.Adj i j then (1 : ℝ) else 0

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
    ∃ S : Finset (Fin n), (n : ℝ) * Real.sqrt n / 120 ≤
        |cut G S - (S.card : ℝ) * (n - S.card : ℕ) / 2| := by
  sorry

end OMA.S_mo_115457
