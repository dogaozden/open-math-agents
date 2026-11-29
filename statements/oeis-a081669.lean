import Mathlib

/-!
# A081669: expansion of exp(2x) + exp(x) BesselI_0(2x)

Source: https://oeis.org/A081669 (OEIS Foundation, CC BY-SA 4.0)
Formalization: Claude (model claude-opus-5-5), submitted by @dogaozden.

Entry (Paul Barry, Mar 28 2003), offset 0: Expansion of exp(2x)+exp(x)BesselI_0(2x), an
exponential generating function: a(n) = n! [x^n] (exp(2x) + exp(x) I_0(2x)).
Data: 1, 3, 7, 15, 35, 83, 205, 521, 1363, 3651, ...

Conjecture (verbatim): n*a(n) +(-6*n+5)*a(n-1) +(9*n-17)*a(n-2) +4*(n-1)*a(n-3) +12*(-n+3)*a(n-4)=0.
- R. J. Mathar, Nov 24 2012

Formalization notes:
* The modified Bessel function is I_0(z) = Sum_{k>=0} (z/2)^(2k)/(k!)^2, so
  I_0(2x) = Sum_{k>=0} x^(2k)/(k!)^2; `besselI0Two` is this power series over the rationals, and
  `egf` is exp(2x) + exp(x) I_0(2x) with Mathlib's `PowerSeries.exp`. `a n` is n! times its n-th
  coefficient, as in the entry's Mathematica program.
* The name gives a(0) = 2; the entry's data start with a(0) = 1 because its formula line uses
  exp(2x) - exp(0) + exp(x) I_0(2x). All terms with n >= 1 agree (a(1..9) = 3, 7, 15, 35, 83, 205,
  521, 1363, 3651, proved as controls in the proof file). The conjecture involves a(0) only at
  n = 4, where it holds for the name's a(0) = 2 (and would fail for the data's a(0) = 1).
* The recurrence involves a(n-4), so it is stated for every n >= 4, over the rationals.
-/

namespace OMA.S_oeis_a081669

open PowerSeries

/-- `I_0(2x) = Sum_{k>=0} x^(2k)/(k!)^2` as a formal power series over `ℚ`. -/
noncomputable def besselI0Two : PowerSeries ℚ :=
  PowerSeries.mk fun m => if Even m then 1 / ((m / 2).factorial : ℚ) ^ 2 else 0

/-- The exponential generating function exp(2x) + exp(x) I_0(2x). -/
noncomputable def egf : PowerSeries ℚ :=
  rescale (2 : ℚ) (exp ℚ) + exp ℚ * besselI0Two

/-- A081669(n) = n! [x^n] (exp(2x) + exp(x) I_0(2x)). -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n egf

/-- Mathar's conjectured recurrence for A081669. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * a n + (-6 * n + 5) * a (n - 1) + (9 * n - 17) * a (n - 2) +
      4 * (n - 1) * a (n - 3) + 12 * (-n + 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a081669
