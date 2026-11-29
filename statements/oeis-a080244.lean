import Mathlib

/-!
# OEIS A080244

A080244: Signed generalized Fibonacci numbers (diagonal sums of triangle A080245).

Source: https://oeis.org/A080244 (offset 1; data 1, -2, 7, -26, 107, -468, 2141, -10124, ...)

Generating function (C. Ronaldo, Dec 19 2004):
x*(-1-x+2*x^2+sqrt(1+6*x+x^2))/(2*x*(1+x+x^2-x^3)).

Conjecture (R. J. Mathar, Nov 24 2012):
(n+1)*a(n) +(7*n-2)*a(n-1) +4*(2*n-1)*a(n-2) +6*(n-1)*a(n-3) +(-5*n+1)*a(n-4) +(-n+2)*a(n-5)=0.

Formalization: a(n) is the coefficient of x^n of that generating function over Q, after
cancelling the common factor x of numerator and denominator. The square root is the power
series with constant term 1, i.e. the binomial series (1 + X)^(1/2) composed with R - 1,
where R = 1 + 6x + x^2. The constant coefficient of the series is 0 and the coefficient of
x^1 is 1 = a(1), matching the offset 1 and the data. The recurrence is stated for every
n >= 6, the range in which a(n-5) lies within the offset.
* As printed, with the entry's offset 1, the recurrence fails (already at n = 6); it does hold
  for the sequence re-indexed from 0 (b(n) = a(n+1)), which is presumably what was intended.
  This statement is the conjecture exactly as printed.
-/

namespace OMA.S_oeis_a080244
open PowerSeries
noncomputable def R : PowerSeries ℚ := 1 + 6 * X + X ^ 2
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((-1 - X + 2 * X ^ 2 + S) * (2 * (1 + X + X ^ 2 - X ^ 3) : PowerSeries ℚ)⁻¹)
theorem main : ∀ n : ℕ, 6 ≤ n →
    ((n : ℚ) + 1) * a n + (7 * (n : ℚ) - 2) * a (n - 1) + 4 * (2 * (n : ℚ) - 1) * a (n - 2)
      + 6 * ((n : ℚ) - 1) * a (n - 3) + (-5 * (n : ℚ) + 1) * a (n - 4)
      + (-(n : ℚ) + 2) * a (n - 5) = 0 := by
  sorry
end OMA.S_oeis_a080244
