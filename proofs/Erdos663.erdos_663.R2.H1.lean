import OMAReductions.R_Erdos663_erdos_663_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R2.H1 := by
  intro h0 k hk
  have h := h0 k hk
  classical
  choose T hT using h
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup T + k
  have hUT : ∀ k, T k ≤ U k := fun k =>
    le_trans (Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), ?_, ?_⟩
  · show (fun n => 1 / ((K n : ℝ) + 1)) =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff]
    have hK : Tendsto K atTop atTop := by
      rw [tendsto_atTop]
      intro k
      rw [eventually_atTop]
      refine ⟨U k, fun n hn => ?_⟩
      exact Nat.le_findGreatest (P := fun k => U k ≤ n) ((hUk k).trans hn) hn
    have h1 : Tendsto (fun n => (K n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hK)
    refine h1.inv_tendsto_atTop.congr (fun n => ?_)
    simp [one_div]
  · rw [eventually_atTop]
    refine ⟨U 0, fun n hn => ?_⟩
    have hspec : U (K n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le _) hn
    exact hT (K n) n ((hUT (K n)).trans hspec)
