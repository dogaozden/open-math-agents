import OMAReductions.R_arxiv_1906_05798_R1
import Mathlib

open OMA.S_arxiv_1906_05798 ArithmeticFunction

/-! With `ω(n) ≤ 1` the bound `max α₁ α₂ ≤ ω(n)` forces `α₁ = α₂ = 1` (and rules out `n = 1`,
where `ω = 0`), so `σ(n) = n`; but `1` and `n` are distinct divisors of `n > 1`. -/

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1.H1 := by
  intro n _ hω ⟨hn, a₁, a₂, ha₁, ha₂, hmax, heq⟩
  have hm1 : a₁ ≤ 1 := le_trans (le_trans (le_max_left _ _) hmax) hω
  have hm2 : a₂ ≤ 1 := le_trans (le_trans (le_max_right _ _) hmax) hω
  have e1 : a₁ = 1 := by omega
  have e2 : a₂ = 1 := by omega
  subst e1 e2
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [cardDistinctFactors_apply] at hmax
  have hlt : 1 < n := by omega
  have hs : sigma 1 n = n := by simpa using heq
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have h1mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hlt
  have : 1 ≤ ∑ i ∈ n.properDivisors, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) h1mem
  omega
