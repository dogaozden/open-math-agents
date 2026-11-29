import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
import Mathlib

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-! A vertex `v` of maximum outdegree reaches every `w`: if `v → w` fails, then `w → v`, and if
no out-neighbour `u` of `v` had `u → w`, then `w` would beat `v` and all of its out-neighbours,
exceeding the maximum outdegree. All arcs carry the single colour. -/

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H1 := by
  intro V _ _ G col hT hc
  classical
  obtain ⟨k₀, hcol⟩ := hc
  right
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ
    (fun x => (Finset.univ.filter (fun y => G.Adj x y)).card) Finset.univ_nonempty
  refine ⟨v, fun w hw => ⟨k₀, ?_⟩⟩
  by_cases h1 : G.Adj v w
  · exact Relation.TransGen.single ⟨h1, hcol v w⟩
  · by_contra hno
    have hwv : G.Adj w v := by
      by_contra h
      exact h1 ((hT.2 v w (Ne.symm hw)).mpr h)
    have sub : insert v (Finset.univ.filter (fun y => G.Adj v y)) ⊆
        Finset.univ.filter (fun y => G.Adj w y) := by
      intro u hu
      rw [Finset.mem_insert] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with rfl | hu
      · exact hwv
      · have huw : u ≠ w := fun h => h1 (h ▸ hu)
        have hnot : ¬ G.Adj u w := fun h =>
          hno (Relation.TransGen.tail (Relation.TransGen.single ⟨hu, hcol v u⟩) ⟨h, hcol u w⟩)
        exact (hT.2 w u (Ne.symm huw)).mpr hnot
    have hvnot : v ∉ Finset.univ.filter (fun y => G.Adj v y) := by simp [hT.1 v]
    have hle := Finset.card_le_card sub
    have hcard : (insert v (Finset.univ.filter (fun y => G.Adj v y))).card =
        (Finset.univ.filter (fun y => G.Adj v y)).card + 1 := by
      first
        | exact Finset.card_insert_of_notMem hvnot
        | exact Finset.card_insert_of_not_mem hvnot
    have hmax := hv w (Finset.mem_univ w)
    omega
