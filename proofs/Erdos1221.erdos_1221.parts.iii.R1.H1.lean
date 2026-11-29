import OMAReductions.R_Erdos1221_erdos_1221_parts_iii_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1221_erdos_1221_parts_iii_R1.H1 := by
  intro h K
  obtain ⟨R, hR1, hR⟩ := h (⌈K⌉₊)
  rw [Filter.eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast le_trans hR1 hr
  have hrpos : (0:ℝ) < r := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((r + ⌈K⌉₊ + 1 : ℕ) : ℝ) / r := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hlt : ENNReal.ofReal (1 + K / r) < ENNReal.ofReal c := by
    rw [ENNReal.ofReal_lt_ofReal_iff hcpos, hc, lt_div_iff₀ hrpos, add_mul,
      div_mul_cancel₀ _ hrpos.ne']
    push_cast
    linarith [Nat.le_ceil K]
  refine lt_of_lt_of_le hlt ?_
  unfold Erdos1221.mu
  refine le_iInf₂ fun a ha => ?_
  have hb : ∀ k, 0 ≤ (fun k => Int.fract (a k)) k ∧ (fun k => Int.fract (a k)) k < 1 :=
    fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hpts : ∀ n, Erdos1221.pts (fun k => Int.fract (a k)) n = Erdos1221.pts a n := by
    intro n; funext j; simp [Erdos1221.pts, Int.fract_fract]
  have hspan : ∀ n r i, Erdos1221.rSpan (fun k => Int.fract (a k)) n r i
      = Erdos1221.rSpan a n r i := by
    intro n r i
    simp only [Erdos1221.rSpan, Erdos1221.unrolled, Erdos1221.sortedPoint, hpts]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hn1, i, j, hi, hij⟩ := hR r hr (fun k => Int.fract (a k)) hb ha N
  refine ⟨n, hnN, ?_⟩
  rw [hspan] at hi hij
  rw [hspan] at hij
  have hmax : Erdos1221.rSpan a n r i ≤ Erdos1221.maxSpan a n r := by
    unfold Erdos1221.maxSpan
    exact le_ciSup (Set.finite_range (fun i : Fin n => Erdos1221.rSpan a n r i)).bddAbove i
  have hmin : Erdos1221.minSpan a n r ≤ Erdos1221.rSpan a n r j := by
    unfold Erdos1221.minSpan
    exact ciInf_le (Set.finite_range (fun i : Fin n => Erdos1221.rSpan a n r i)).bddBelow j
  by_cases hm : Erdos1221.minSpan a n r ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hm,
      ENNReal.div_zero (ENNReal.ofReal_pos.2 (lt_of_lt_of_le hi hmax)).ne']
    exact le_top
  · push_neg at hm
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hm).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hcpos.le]
    apply ENNReal.ofReal_le_ofReal
    calc c * Erdos1221.minSpan a n r ≤ c * Erdos1221.rSpan a n r j :=
          mul_le_mul_of_nonneg_left hmin hcpos.le
      _ ≤ Erdos1221.rSpan a n r i := by
          rw [hc, div_mul_eq_mul_div, div_le_iff₀ hrpos]
          linarith
      _ ≤ Erdos1221.maxSpan a n r := hmax
