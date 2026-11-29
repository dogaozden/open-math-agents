import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2
import Mathlib

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-! Take `F = ∅`: a directed cycle of `G` minus no arcs is a directed cycle of `G`. -/

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2.H1 := by
  intro V _ _ G _ _ hac
  refine ⟨∅, by simp, fun m c hc => hac m c ?_, by simp⟩
  obtain ⟨h1, hinj, hadj⟩ := hc
  exact ⟨h1, hinj, fun i => (hadj i).1⟩
