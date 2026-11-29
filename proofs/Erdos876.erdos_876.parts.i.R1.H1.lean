import OMAReductions.R_Erdos876_erdos_876_parts_i_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos876_erdos_876_parts_i_R1.H1 := by
  classical
  intro h
  obtain ⟨a, N, ha0, hmono, hsum, hgap⟩ := h
  have hinf : (Set.range a).Infinite := Set.infinite_range_of_injective hmono.injective
  have hnth : ∀ n, Nat.nth (· ∈ Set.range a) n = a n := by
    intro n
    have key := Nat.nth_comp_of_strictMono (p := (· ∈ Set.range a)) (n := n) hmono
      (fun k hk => hk) (fun hfi => absurd hfi hinf)
    have htrue : (fun i => a i ∈ Set.range a) = fun _ => True :=
      funext fun i => eq_true ⟨i, rfl⟩
    rw [htrue, Nat.nth_true] at key
    exact key.symm
  refine ⟨Set.range a, hinf, ?_, ?_⟩
  · rintro x ⟨k, rfl⟩
    refine ⟨lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le k)), ?_⟩
    rintro ⟨B, hB, hBsum⟩
    set s := (Finset.range k).filter (fun i => a i ∈ B) with hs
    have himg : s.image a = B := by
      ext b
      constructor
      · intro hb
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp hi).2
      · intro hb
        obtain ⟨⟨j, rfl⟩, hlt⟩ := hB hb
        have hjk : j < k := hmono.lt_iff_lt.mp hlt
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hb⟩, rfl⟩
    have hsum_eq : ∑ i ∈ s, a i = ∑ b ∈ B, b := by
      rw [← himg, Finset.sum_image (fun x _ y _ hxy => hmono.injective hxy)]
    exact hsum k s (Finset.filter_subset _ _) (hsum_eq.trans hBsum.symm)
  · rw [eventually_atTop]
    refine ⟨N + 1, fun n hn => ?_⟩
    unfold Erdos876.gap
    rw [hnth, hnth]
    have h1 := hgap (n - 1) (by omega)
    have h2 : n - 1 + 1 = n := by omega
    rw [h2] at h1
    omega
