import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2
import Mathlib

open HyperperfectNumber

/-! Explicit witnesses: `6, 21, 325, 301, 10693, 697, 1333, 3901`, checked by kernel computation. -/

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R2.H1 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨325, by decide +kernel⟩
  · exact ⟨301, by decide +kernel⟩
  · exact ⟨10693, by decide +kernel⟩
  · exact ⟨697, by decide +kernel⟩
  · exact ⟨1333, by decide +kernel⟩
  · exact ⟨3901, by decide +kernel⟩
