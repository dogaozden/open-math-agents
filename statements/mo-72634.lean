import Mathlib

/-!
# Short intervals always containing a prime times a power of two?

Source: https://mathoverflow.net/questions/72634

Question (MathOverflow 72634, "How small can intervals be and still contain a prime times a power of 2?").
Call `M` *B-factorable* if `M = P·N` where `N` is `B`-smooth (every prime factor of `N` is at most `B`)
and `P` is either `1` or a prime larger than `B`. Take `B = 2` and `d = ⌈log₂ N⌉`. Question 2) asks:
*True or false: for `N > 1`, there is at least one `B`-factorable number in the interval `[N - d, N]`.*

`main` states "true".

Translation choices:
* With `B = 2`, the `2`-smooth numbers are the powers of two, so `M` is `2`-factorable iff `M = 2^a`
  or `M = 2^a·p` for a prime `p > 2`.
* `d = ⌈log₂ N⌉` is `Nat.clog 2 N`, the least `k` with `N ≤ 2^k`; the interval `[N - d, N]` is
  `Finset.Icc (N - d) N` (natural-number subtraction; `d < N` for `N > 1`, so nothing is truncated).
-/

namespace OMA.S_mo_72634

/-- `M` is `2`-factorable: a power of two, or a power of two times an odd prime. -/
def TwoFactorable (M : ℕ) : Prop :=
  ∃ a : ℕ, M = 2 ^ a ∨ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ M = 2 ^ a * p

/-- For every `N > 1`, the interval `[N - ⌈log₂ N⌉, N]` contains a `2`-factorable number. -/
theorem main : ∀ N : ℕ, 1 < N → ∃ M ∈ Finset.Icc (N - Nat.clog 2 N) N, TwoFactorable M := by
  sorry

end OMA.S_mo_72634
