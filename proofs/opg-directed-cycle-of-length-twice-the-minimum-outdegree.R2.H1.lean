import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
import Mathlib

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-! Greedy walk: a path with `m + 1 ≤ 2k` vertices ends at a vertex with at least `2k > m`
out-neighbours, none equal to itself, so one lies off the path and extends it. -/

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H1 := by
  intro V _ _ G _ k hO _ hd
  classical
  have key : ∀ m, m ≤ 2 * k → ∃ p : ℕ → V,
      (∀ i j, i ≤ m → j ≤ m → p i = p j → i = j) ∧ ∀ i, i < m → G.Adj (p i) (p (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨v⟩ := (inferInstance : Nonempty V)
      exact ⟨fun _ => v, fun i j hi hj _ => by omega, fun i hi => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hinj, hadj⟩ := ih (by omega)
      set u := p m with hu
      set S := Finset.univ.filter (fun w => G.Adj u w) with hS
      set T := (Finset.range (m + 1)).image p with hT
      have hSc : 2 * k ≤ S.card := hd u
      have huT : u ∈ T := Finset.mem_image.2 ⟨m, by simp, rfl⟩
      have hTc : T.card ≤ m + 1 := Finset.card_image_le.trans (by simp)
      have hlt : (T.erase u).card < S.card := by
        rw [Finset.card_erase_of_mem huT]
        omega
      obtain ⟨w, hwS, hwT⟩ : ∃ w ∈ S, w ∉ T.erase u := by
        by_contra hc
        push_neg at hc
        exact absurd (Finset.card_le_card (fun w hw => hc w hw)) (not_le.2 hlt)
      have huw : G.Adj u w := by
        rw [hS, Finset.mem_filter] at hwS
        exact hwS.2
      have hwu : w ≠ u := by
        intro h
        rw [h] at huw
        exact hO u u huw huw
      have hwT' : w ∉ T := fun h => hwT (Finset.mem_erase.2 ⟨hwu, h⟩)
      have hpw : ∀ j, j ≤ m → p j ≠ w := by
        intro j hj h
        exact hwT' (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), h⟩)
      refine ⟨fun i => if i = m + 1 then w else p i, ?_, ?_⟩
      · intro i j hi hj hij
        dsimp only at hij
        by_cases hi' : i = m + 1 <;> by_cases hj' : j = m + 1
        · omega
        · rw [if_pos hi', if_neg hj'] at hij
          exact absurd hij.symm (hpw j (by omega))
        · rw [if_neg hi', if_pos hj'] at hij
          exact absurd hij (hpw i (by omega))
        · rw [if_neg hi', if_neg hj'] at hij
          exact hinj i j (by omega) (by omega) hij
      · intro i hi
        dsimp only
        by_cases him : i = m
        · rw [if_neg (by omega), if_pos (by omega), him]
          exact huw
        · rw [if_neg (by omega), if_neg (by omega)]
          exact hadj i (by omega)
  obtain ⟨p, hinj, hadj⟩ := key (2 * k) le_rfl
  refine ⟨fun i => p i, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hinj i j (by omega) (by omega) hij)
  · intro i
    have := hadj i i.isLt
    simpa [Fin.val_succ] using this
