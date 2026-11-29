import OMAStatements.S_mo_38790
import Mathlib

open OMA.S_mo_38790
open FormalMultilinearSeries hiding coeff

private lemma bounds (k : ℕ) (n : ℤ) : 0 ≤ coeff k n ∧ coeff k n ≤ 1 := by
  induction k generalizing n with
  | zero => simp [coeff]; split <;> norm_num
  | succ k ih =>
    have hp := ih (n+1); have hm := ih (n-1)
    rw [coeff]; constructor
    · exact div_nonneg (mul_nonneg (by positivity) (add_nonneg hp.1 hm.1)) (by positivity)
    · apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)+1 by positivity) (show 0 ≤ 2-coeff k (n+1)-coeff k (n-1) by linarith), sq_nonneg (n:ℝ)]

private lemma symmC (k : ℕ) (n : ℤ) : coeff k (-n) = coeff k n := by
  induction k generalizing n with
  | zero => simp [coeff]
  | succ k ih =>
    simp only [coeff, Int.cast_neg, neg_sq, show -n+1 = -(n-1) by omega, show -n-1 = -(n+1) by omega, ih]
    rw [add_comm (coeff k (n-1))]

private lemma dom (a x r : ℝ) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : |x| ≤ r) :
    ‖a / k.factorial * x^k‖ ≤ r^k / k.factorial := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < (k.factorial:ℝ)), abs_pow]
  calc a / (k.factorial:ℝ) * |x|^k ≤ 1 / (k.factorial:ℝ) * r^k := by gcongr
       _ = _ := by ring

private lemma summ (n : ℤ) (t : ℝ) : Summable (fun k => term (coeff · n) k t) :=
  (Real.summable_pow_div_factorial |t|).of_norm_bounded fun k => dom _ _ _ _ (bounds k n).1 (bounds k n).2 le_rfl

private lemma anal (n : ℤ) (t : ℝ) : AnalyticAt ℝ (solution n) t := by
  let c := fun k : ℕ => coeff k n / (k.factorial:ℝ)
  let p := ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    apply radius_eq_top_of_summable_norm; intro r
    apply (Real.summable_pow_div_factorial (r:ℝ)).of_norm_bounded
    intro k
    simpa [p,c,ofScalars_norm,Real.norm_eq_abs,abs_div,abs_of_nonneg (bounds k n).1,abs_of_pos (by positivity : (0:ℝ)<k.factorial)] using dom (coeff k n) (r:ℝ) (r:ℝ) k (bounds k n).1 (bounds k n).2 (by simp)
  have h : HasFPowerSeriesOnBall (solution n) p 0 ⊤ := by
    refine ⟨hrad.ge, by simp, ?_⟩
    intro y hy; simpa [p, ofScalars_apply_eq, c,term,smul_eq_mul,solution,mul_comm] using (summ n y).hasSum
  exact h.analyticAt_of_mem (by simp [Metric.mem_eball])

private noncomputable def D (n : ℤ) (k : ℕ) (t : ℝ) : ℝ := coeff (k+1) n / k.factorial * t^k

private lemma derivTerm (n : ℤ) (k : ℕ) (t : ℝ) : HasDerivAt (term (coeff · n) (k+1)) (D n k t) t := by
  unfold term D
  have h := (hasDerivAt_pow (k+1) t).const_mul (coeff (k+1) n / ((k+1).factorial:ℝ))
  rw [show coeff (k+1) n / (k.factorial:ℝ) * t^k = coeff (k+1) n / ((k+1).factorial:ℝ) * ((k+1:ℕ) * t^(k+1-1)) by
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [show (k:ℝ)+1 ≠ 0 by positivity]]
  exact h

private lemma splitG (n : ℤ) (t : ℝ) : solution n t = coeff 0 n + ∑' k, term (coeff · n) (k+1) t := by
  simpa [solution,term] using ((summ n t).sum_add_tsum_nat_add 1).symm

set_option maxHeartbeats 900000 in
private lemma dsum (n : ℤ) (t : ℝ) : HasSum (fun k => D n k t) (deriv (solution n) t) := by
  let R := |t|+1
  have ht : t ∈ Set.Ioo (-R) R := by constructor <;> dsimp [R] <;> linarith [le_abs_self t,neg_abs_le t]
  have hs (y : ℝ) : Summable (fun k => D n k y) := (Real.summable_pow_div_factorial |y|).of_norm_bounded fun k => dom _ _ _ _ (bounds (k+1) n).1 (bounds (k+1) n).2 le_rfl
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun k => term (coeff · n) (k+1)) (g' := D n) (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun k y (_ : y ∈ Set.Ioo (-R) R) => derivTerm n k y)
    (fun k y (hy : y ∈ Set.Ioo (-R) R) => dom _ _ _ _ (bounds (k+1) n).1 (bounds (k+1) n).2 (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)) ht ((summable_nat_add_iff 1).2 (summ n t)) ht
  have hh := (hd.const_add (coeff 0 n)).deriv
  rw [show solution n = _ from funext (splitG n), hh]; exact (hs t).hasSum

private lemma diffEq (n : ℤ) (t : ℝ) : (n:ℝ)^2 * solution n t + t * deriv (solution n) t = t / 2 * (solution (n+1) t + solution (n-1) t) := by
  have h0 : (n:ℝ)^2 * coeff 0 n = 0 := by by_cases hn : n=0 <;> simp [coeff,hn]
  have htail : HasSum (fun k => (n:ℝ)^2 * term (coeff · n) (k+1) t) ((n:ℝ)^2 * solution n t) := by
    have h := (((summable_nat_add_iff 1).2 (summ n t)).hasSum.mul_left ((n:ℝ)^2)); rwa [splitG n t,mul_add,h0,zero_add]
  have hl := htail.add ((dsum n t).mul_left t)
  have hr := (((summ (n+1) t).hasSum.add (summ (n-1) t).hasSum).mul_left (t/2))
  have he : (fun k : ℕ => (n:ℝ)^2 * term (coeff · n) (k+1) t + t * D n k t) =
      (fun k : ℕ => t/2 * (term (coeff · (n+1)) k t + term (coeff · (n-1)) k t)) := by
    funext k
    unfold term D; simp only [coeff, Nat.factorial_succ, pow_succ t k,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [show (k:ℝ)+1 ≠ 0 by positivity,show (k:ℝ)+1+(n:ℝ)^2 ≠ 0 by positivity] <;> ring
  rw [he] at hl
  exact hl.unique hr

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  refine ⟨OMA.S_mo_38790.solution,fun n => ⟨?_,fun t _ => ⟨(summ n t).hasSum,anal n t,?_,diffEq n t⟩⟩⟩
  · rw [splitG]; simp [coeff,term]
  · simp only [OMA.S_mo_38790.solution,term,symmC]
