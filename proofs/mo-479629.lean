import OMAStatements.S_mo_479629
import Mathlib
open MeasureTheory Filter Metric
open scoped ENNReal NNReal

namespace PointwiseTaylor
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
noncomputable abbrev L (μ : Measure Ω) := Lp ℂ 1 μ

private theorem localSeries {F : ℂ → L μ} {p : FormalMultilinearSeries ℂ ℂ (L μ)}
    (hp : HasFPowerSeriesAt F p 0) (hF : AnalyticOnNhd ℂ F (ball 0 1))
    {r : ℝ≥0} (hr : 0 < r) (hr' : (r:ℝ) < 1) : HasFPowerSeriesOnBall F p 0 r := by
  have hd := (hF.differentiableOn.mono (closedBall_subset_ball hr')).hasFPowerSeriesOnBall hr
  rwa [hp.eq_formalMultilinearSeries hd.hasFPowerSeriesAt]

private theorem bounds {F : ℂ → L μ} {p : FormalMultilinearSeries ℂ ℂ (L μ)}
    (hp : HasFPowerSeriesAt F p 0) (hF : AnalyticOnNhd ℂ F (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball 0 1) :
    HasSum (fun n => z^n • p.coeff n) (F z) ∧ Summable (fun n => ‖z^n • p.coeff n‖) := by
  have hz' : ‖z‖ < 1 := by simpa [mem_ball,dist_zero_right] using hz
  obtain ⟨s,hs,hs'⟩ := exists_between hz'
  let r : ℝ≥0 := ⟨s,(norm_nonneg z).trans hs.le⟩
  have hr := localSeries hp hF (r:=r) (show 0 < s from (norm_nonneg z).trans_lt hs) hs'
  have he : z ∈ eball (0:ℂ) (r:ℝ≥0∞) := by rw [eball_coe, mem_ball,dist_zero_right]; exact hs
  refine ⟨?_,?_⟩
  · simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using hr.hasSum he
  · have H := p.summable_norm_mul_pow (r:=‖z‖₊) ((ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r from hs)).trans_le hr.r_le)
    simpa [norm_smul,norm_pow,mul_comm] using H

private theorem ae_smul (a : ℕ → L μ) (z : ℂ) : ∀ᵐ x ∂μ, ∀ n : ℕ,
    (z^n • a n : L μ) x = z^n * a n x := by
  apply ae_all_iff.2; intro n; exact Lp.coeFn_smul _ _
end PointwiseTaylor
open PointwiseTaylor

theorem OMA.solution : type_of% @OMA.S_mo_479629.main := by
  intro Ω m μ F hF
  obtain ⟨p,hp⟩ := hF (0:ℂ) (by simp)
  let P (x : Ω) := FormalMultilinearSeries.ofScalars ℂ (fun n => p.coeff n x)
  have ev (x : Ω) (z : ℂ) : (P x).sum z = ∑' n, z^n * p.coeff n x := by
    simp [P,FormalMultilinearSeries.sum,FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  refine ⟨fun z x => (P x).sum z, ?_, ?_⟩
  · intro z hz
    obtain ⟨hs,ha⟩ := bounds hp hF hz
    have H := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr ha)
    rw [hs.tsum_eq] at H
    filter_upwards [H, ae_smul p.coeff z] with x hx hsm
    rw [ev]; simpa only [hsm] using hx.tsum_eq
  · have hq (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) : ∀ᵐ x ∂μ,
        Summable (fun n : ℕ => ‖(P x) n‖ * (q:ℝ)^n) := by
      have h0 : 0 ≤ (q:ℝ) := by exact_mod_cast hq0.le
      have hnorm : ‖(q:ℂ)‖ = (q:ℝ) := by rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
      have hz : (q:ℂ) ∈ ball 0 1 := by rw [mem_ball,dist_zero_right,hnorm]; exact_mod_cast hq1
      have hf := (bounds hp hF hz).2
      have hsum : ∀ᵐ x ∂μ, Summable (fun n : ℕ => ‖((q:ℂ)^n • p.coeff n : L μ) x‖) := by
        apply summable_norm_of_tsum_eLpNorm_ne_top (p:=1) le_rfl
        · intro n; exact Lp.aestronglyMeasurable _
        · simpa [Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hf
      filter_upwards [hsum, ae_smul p.coeff (q:ℂ)] with x hx hsm
      simpa only [hsm,norm_mul,norm_pow,hnorm,P,FormalMultilinearSeries.ofScalars_norm,mul_comm] using hx
    have Hall : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < q → q < 1 → Summable (fun n : ℕ => ‖(P x) n‖ * (q:ℝ)^n) := by
      apply ae_all_iff.2; intro q; by_cases h : 0 < q ∧ q < 1
      · filter_upwards [hq q h.1 h.2] with x hx using fun _ _ => hx
      · exact .of_forall (fun _ a b => False.elim (h ⟨a,b⟩))
    filter_upwards [Hall] with x hx
    intro z hz
    obtain ⟨q,hzq,hq1⟩ := exists_rat_btwn (show ‖z‖ < 1 by simpa [mem_ball,dist_zero_right] using hz)
    have h0 : 0 < (q:ℝ) := (norm_nonneg z).trans_lt hzq
    let r : ℝ≥0 := ⟨q,h0.le⟩
    have hr := (P x).le_radius_of_summable (r:=r) (hx q (by exact_mod_cast h0) (by exact_mod_cast hq1))
    apply (P x).analyticOnNhd z
    apply Metric.eball_subset_eball hr
    rw [eball_coe,mem_ball,dist_zero_right]; exact hzq
