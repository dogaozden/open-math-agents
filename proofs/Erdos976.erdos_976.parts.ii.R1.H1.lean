import OMAReductions.R_Erdos976_erdos_976_parts_ii_R1
import Mathlib

open Polynomial

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_ii_R1.H1 := by
  intro h f hf hd
  obtain ⟨C, N₀, hC, hN⟩ := h f hf hd
  have hroot : ∀ m : ℤ, f.eval m ≠ 0 := by
    intro m hm
    have hdvd : Polynomial.X - Polynomial.C m ∣ f := Polynomial.dvd_iff_isRoot.mpr hm
    obtain ⟨g, hg⟩ := hdvd
    rcases hf.isUnit_or_isUnit hg with hu | hu
    · exact Polynomial.not_isUnit_X_sub_C m hu
    · have hg0 : g ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hg
        exact hf.ne_zero hg
      have hdeg := congrArg Polynomial.natDegree hg
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero m) hg0,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg
      omega
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨m, hm1, hmn, p, hp, hpd, hineq⟩ := hN n hn
  have hprod0 : (∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hroot i)
  have hpdvd : (p : ℤ) ∣ ∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ) :=
    hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
  have hpN : p ∣ (∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hpdvd
    simpa using this
  have hle : p ≤ Erdos976.F f n := by
    unfold Erdos976.F
    exact Nat.le_maxPrimeFac (Int.natAbs_ne_zero.mpr hprod0) hp hpN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : (n : ℝ) ^ f.natDegree ≤ (C : ℝ) * p := by exact_mod_cast hineq
  have h2 : (p : ℝ) ≤ Erdos976.F f n := by exact_mod_cast hle
  have h3 : (0 : ℝ) ≤ C := by positivity
  nlinarith
