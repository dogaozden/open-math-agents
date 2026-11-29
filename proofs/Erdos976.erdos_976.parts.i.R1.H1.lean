import OMAReductions.R_Erdos976_erdos_976_parts_i_R1
import Mathlib

open Filter Asymptotics Polynomial

namespace OMAE976

lemma no_root (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (m : ℤ) :
    f.eval m ≠ 0 := by
  intro h0
  have hdvd : X - C m ∣ f := Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨g, hg⟩ := hdvd
  have hX : (X - C m : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C m
  rcases hf.isUnit_or_isUnit hg with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hgne : g ≠ 0 := hu.ne_zero
    have hXne : (X - C m : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero m
    have := Polynomial.natDegree_mul hXne hgne
    rw [← hg, hX, hg0] at this
    omega

lemma prod_ne (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (n : ℕ) :
    (∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ => no_root f hf hd m

lemma p_le_F (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (n m p : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hp : p.Prime) (hdiv : (p : ℤ) ∣ f.eval (m : ℤ)) :
    p ≤ Erdos976.F f n := by
  unfold Erdos976.F
  apply Nat.le_maxPrimeFac
  · exact Int.natAbs_ne_zero.mpr (prod_ne f hf hd n)
  · exact hp
  · have h1 : (p : ℤ) ∣ ∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ) :=
      dvd_trans hdiv (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
    exact Int.natCast_dvd.mp h1

end OMAE976

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_i_R1.H1 := by
  intro h f hf hd
  obtain ⟨k, C, N₀, hk, hC, hN⟩ := h f hf hd
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨m, hm1, hmn, p, hp, hdiv, hpow⟩ := hN n hn
  have hpF : p ≤ Erdos976.F f n := OMAE976.p_le_F f hf hd n m p hm1 hmn hp hdiv
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hF0 : (0 : ℝ) ≤ (Erdos976.F f n : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hk0 : k ≠ 0 := by omega
  -- n^(k+1) ≤ (C F)^k as reals
  have hpR : (C : ℝ) * (p : ℝ) ≤ (C : ℝ) * (Erdos976.F f n : ℝ) := by
    have : (p : ℝ) ≤ (Erdos976.F f n : ℝ) := by exact_mod_cast hpF
    exact mul_le_mul_of_nonneg_left this hC0
  have hpowR : (n : ℝ) ^ (k + 1) ≤ ((C : ℝ) * (p : ℝ)) ^ k := by exact_mod_cast hpow
  have h1 : (n : ℝ) ^ (k + 1) ≤ ((C : ℝ) * (Erdos976.F f n : ℝ)) ^ k :=
    hpowR.trans (pow_le_pow_left₀ (by positivity) hpR k)
  have h2 : ((n : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) ≤ (((C : ℝ) * (Erdos976.F f n : ℝ)) ^ k) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hk0] at h2
  have h3 : ((n : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) = (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    congr 1
    push_cast
    rw [add_mul, mul_inv_cancel₀ hkpos.ne', one_mul, one_div]
  rw [h3] at h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 _), Real.norm_of_nonneg hF0]
  exact h2
