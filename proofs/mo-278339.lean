import OMAStatements.S_mo_278339

open Finset OMA.S_mo_278339

theorem OMA.solution : type_of% @OMA.S_mo_278339.main := by
  intro r l k t hr hrk hkl ht htr
  constructor
  · intro D U V hD hM hc
    obtain ⟨hU, _, hV, he, _⟩ := hM
    have hsub : U.biUnion D ⊆ range l := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (hD i (hU hi)).1 hxi
    have hcard : (U.biUnion D).card ≤ U.card * (l-k) :=
      card_biUnion_le_card_mul _ _ _ fun i hi => (hD i (hU hi)).2.le
    unfold bound
    rw [← hc]
    apply Nat.mul_le_mul_left
    apply max_le
    · exact card_pos.mpr hV
    · rw [he, card_sdiff_of_subset hsub, card_range]
      exact Nat.sub_le_sub_left hcard l
  · let d := l-k
    let s := max 1 (l - t*d)
    let m := l-s
    have hd : 0 < d := by dsimp [d]; omega
    have hlk : d + k = l := by dsimp [d]; omega
    have htd : d ≤ t*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ t by omega)
    have hs : 0 < s := by dsimp [s]; omega
    have hsk : s ≤ k := by dsimp only [s]; omega
    have hdm : d ≤ m := by dsimp only [m]; omega
    have hmt : m ≤ t*d := by dsimp only [m,s]; omega
    let b : ℕ → ℕ := fun i => min (i*d) (m-d)
    let D : ℕ → Finset ℕ := fun i => if i < t then Ico (s+b i) (s+b i+d) else range d
    let U := range t
    let V := range s
    have hb (i : ℕ) : b i ≤ m-d := min_le_right _ _
    have hDl : Regular r l k D := by
      intro i hi
      dsimp only [D]
      split_ifs with hh
      · constructor
        · intro x hx
          rw [mem_Ico] at hx
          rw [mem_range]
          have := hb i
          dsimp only [m] at this
          omega
        · rw [Nat.card_Ico]
          omega
      · exact ⟨range_subset_range.mpr (by omega), card_range _⟩
    have hue : U.biUnion D = Ico s l := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        have hi' : i < t := mem_range.mp hi
        simp only [D, if_pos hi', mem_Ico] at hxi
        rw [mem_Ico]
        have := hb i
        dsimp only [m] at this
        omega
      · intro hx
        rw [mem_Ico] at hx
        let x' := x-s
        have hxm : x' < m := by dsimp only [m,x']; omega
        let i := x'/d
        have hit : i < t := (Nat.div_lt_iff_lt_mul hd).2 (lt_of_lt_of_le hxm hmt)
        have hi1 : i*d ≤ x' := Nat.div_mul_le_self _ _
        have hi2 : x' < i*d+d := by
          have h := Nat.mod_add_div x' d
          have h' := Nat.mod_lt x' hd
          rw [Nat.mul_comm d] at h
          change x' % d + i*d = x' at h
          omega
        refine mem_biUnion.mpr ⟨i, mem_range.mpr hit, ?_⟩
        simp only [D, if_pos hit, mem_Ico, b]
        dsimp only [m,x'] at *
        omega
    have hv : V = range l \ U.biUnion D := by
      rw [hue]
      ext x
      simp only [V, mem_range, mem_sdiff, mem_Ico]
      omega
    have hMax : Maximal r l D U V := by
      refine ⟨range_subset_range.mpr htr, ⟨0, mem_range.mpr ht⟩,
        ⟨0, mem_range.mpr hs⟩, hv, ?_⟩
      intro i hi hDis
      by_contra hnot
      have hn : ¬ i < t := by simpa [U] using hnot
      have h0D : 0 ∈ D i := by simp [D, hn, hd]
      exact (Finset.disjoint_left.mp hDis h0D (mem_range.mpr hs))
    exact ⟨D,U,V,hDl,hMax,card_range _, by simp [U,V,s,bound,d]⟩
