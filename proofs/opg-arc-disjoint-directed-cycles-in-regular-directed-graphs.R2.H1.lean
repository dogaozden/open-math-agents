import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

-- Credit: @dogaozden

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

namespace OMA.AMMR2Aux

theorem rot_val (p : ℕ) (hp : 0 < p) (t : Fin p) : (finRotate p t).val = (t.val + 1) % p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [finRotate_succ_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

end OMA.AMMR2Aux

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 := by
  intro V _ _ _ G _ k hk hloop hout _
  interval_cases k
  · exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  · have hf : ∀ v, ∃ w, G.Adj v w := fun v => by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hout v)
      have hmem : a ∈ Finset.univ.filter (fun w => G.Adj v w) := by
        rw [ha]; exact Finset.mem_singleton_self a
      exact ⟨a, (Finset.mem_filter.mp hmem).2⟩
    choose f hfa using hf
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] v0)
    have hper : ∃ w, ∃ n, 0 < n ∧ f^[n] w = w := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · refine ⟨f^[i] v0, j - i, by omega, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he.symm
      · refine ⟨f^[j] v0, i - j, by omega, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he
    obtain ⟨w, n, hn, hw⟩ := hper
    have hwp : w ∈ Function.periodicPts f := ⟨n, hn, hw⟩
    have hp0 : 0 < Function.minimalPeriod f w := Function.minimalPeriod_pos_of_mem_periodicPts hwp
    have hp2 : 2 ≤ Function.minimalPeriod f w := by
      by_contra h
      have h1 : Function.minimalPeriod f w = 1 := by omega
      have hfix : f w = w := by
        have := Function.iterate_minimalPeriod (f := f) (x := w)
        rw [h1] at this; simpa using this
      have hadj := hfa w
      rw [hfix] at hadj
      exact hloop w hadj
    refine ⟨fun _ => Function.minimalPeriod f w, fun _ t => f^[t.val] w, fun _ => ?_,
      fun a b hab => ?_⟩
    · refine ⟨hp2, ?_, ?_⟩
      · intro a b hab
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab)
      · intro t
        show G.Adj (f^[t.val] w) (f^[(finRotate _ t).val] w)
        rw [OMA.AMMR2Aux.rot_val _ hp0 t, Function.iterate_mod_minimalPeriod_eq,
          Function.iterate_succ_apply']
        exact hfa _
    · exfalso; apply hab
      have ha := a.isLt; have hb := b.isLt
      norm_num at ha hb
      exact Fin.ext (by omega)
