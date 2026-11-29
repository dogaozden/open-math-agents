import OMAReductions.R_Erdos906_erdos_906_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos906_erdos_906_R1.H1 := by
  intro h
  obtain ⟨f, hT, hD, hz⟩ := h
  refine ⟨f, hT, hD, ?_⟩
  intro n hn
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.re - r / 4 < x.re + r / 4 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.im - r / 4 < x.im + r / 4 by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / r)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  obtain ⟨N₀, hN₀⟩ := hz a b m hm1
  have hk : N₀ ≤ n N₀ := hn.id_le N₀
  obtain ⟨z, hzd, hz0⟩ := hN₀ (n N₀) hk
  refine ⟨z, ?_, ⟨N₀, hz0⟩⟩
  rw [Metric.mem_ball]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : 1 / (m : ℝ) < r / 4 := by
    rw [div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hr] at hm
    linarith
  have hq : ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x‖ ≤ r / 2 := by
    have hre : |(a : ℝ) - x.re| ≤ r / 4 := by rw [abs_le]; constructor <;> linarith
    have him : |(b : ℝ) - x.im| ≤ r / 4 := by rw [abs_le]; constructor <;> linarith
    calc ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x‖
        ≤ |(((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x).re| + |(((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(a : ℝ) - x.re| + |(b : ℝ) - x.im| := by simp
      _ ≤ r / 2 := by linarith
  rw [dist_eq_norm]
  calc ‖z - x‖ = ‖(z - ((a : ℝ) + (b : ℝ) * Complex.I)) + (((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x)‖ := by
        congr 1; ring
    _ ≤ ‖z - ((a : ℝ) + (b : ℝ) * Complex.I)‖ + ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - x‖ := norm_add_le _ _
    _ < r := by linarith
