import OMAReductions.R_oeis_a273616_R1_H2_R1
import Mathlib

/-! Each `m ≤ 1000` with `m % 8 = 7`, each of the five pairs, for `m` and `4m`: explicit `x, y, z, w`. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a273616_R1_H2_R1.H1 := by
  intro p hp m hm hN
  interval_cases m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨1, 1, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨1, 1, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨2, 2, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨3, 1, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨5, 1, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨5, 5, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨5, 5, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨5, 1, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨1, 7, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨1, 5, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨9, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨6, 6, 4, 2, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨6, 6, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 3, 5, 7, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨6, 6, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨1, 1, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨1, 1, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨9, 3, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨9, 3, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨10, 4, 2, 2, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨3, 11, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨5, 5, 9, 5, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨2, 2, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨5, 5, 5, 9, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 5, 3, 2, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨2, 2, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨3, 3, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨3, 3, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨3, 1, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 1, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨7, 3, 3, 11, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨5, 5, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨5, 5, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨6, 6, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨1, 7, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨6, 6, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨3, 11, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩)⟩,
        ⟨11, 11, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨1, 11, 3, 11, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 7, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨2, 14, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨5, 1, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨9, 9, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨9, 9, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨15, 5, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨15, 5, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨15, 3, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 3, 3, 6, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨15, 9, 3, 1, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨10, 10, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨11, 1, 13, 5, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨13, 11, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨5, 1, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨13, 13, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨13, 13, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨10, 10, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨13, 1, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨10, 10, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨3, 3, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨3, 3, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 9, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨3, 1, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 1, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 9, 3, 2, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩,
        ⟨1, 9, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨5, 5, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨5, 5, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨2, 2, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 7, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨1, 7, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨5, 19, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 9, 5, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨1, 1, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨1, 1, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨10, 2, 12, 14, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 5, 6, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨17, 11, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨2, 20, 2, 6, by norm_num, (show ∃ r, _ = r * r from ⟨348, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨15, 15, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨15, 15, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 1, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨6, 6, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 1, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩,
        ⟨3, 21, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 7, 3, 6, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨6, 6, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨13, 13, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨5, 19, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨21, 7, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨21, 7, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨210, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨5, 19, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 11, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨7, 7, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨7, 7, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨14, 14, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨23, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨14, 14, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨336, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 3, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨3, 11, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 9, 3, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩)⟩,
        ⟨15, 15, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨1, 11, 3, 21, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨3, 21, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨5, 3, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 5, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨9, 9, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨9, 9, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨10, 10, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨5, 5, 5, 23, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨2, 20, 2, 14, by norm_num, (show ∃ r, _ = r * r from ⟨348, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨6, 22, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨160, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 5, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨25, 1, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨2, 22, 12, 2, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨23, 1, 9, 5, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 1, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨10, 22, 6, 4, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 11, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨5, 3, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨18, 18, 4, 2, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨18, 18, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨21, 7, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨210, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨18, 18, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨13, 13, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨13, 13, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨22, 14, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨23, 1, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 5, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨1, 1, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 9, 10, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨1, 1, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨2, 22, 12, 10, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨13, 11, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨25, 5, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 1, 10, 9, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨27, 3, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 9, 9, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨6, 6, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨5, 1, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 5, 2, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨15, 15, 5, 17, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨15, 3, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨22, 14, 10, 4, by norm_num, (show ∃ r, _ = r * r from ⟨200, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨25, 1, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨2, 2, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 3, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨11, 11, 5, 23, by norm_num, (show ∃ r, _ = r * r from ⟨330, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨2, 2, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨7, 7, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨5, 19, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 6, 3, 9, by norm_num, (show ∃ r, _ = r * r from ⟨99, by norm_num⟩)⟩,
        ⟨22, 14, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨9, 3, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨5, 19, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨3, 3, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨3, 3, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨6, 6, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 1, 3, 29, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨15, 3, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨5, 5, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩)⟩,
        ⟨5, 5, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨14, 26, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨1, 7, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨5, 29, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨9, 1, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨19, 11, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨10, 2, 12, 26, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨23, 19, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 17, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨10, 6, 12, 26, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 3, 14, 3, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩,
        ⟨9, 15, 5, 25, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨9, 29, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨384, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨21, 21, 5, 7, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨30, 6, 4, 2, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 5, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨17, 23, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨88, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨25, 1, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨10, 10, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨3, 31, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨5, 1, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨17, 17, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨7, 31, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨104, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨14, 26, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨13, 11, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩,
        ⟨10, 4, 2, 30, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨21, 21, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨21, 21, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨189, by norm_num⟩)⟩,
        ⟨18, 18, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨315, by norm_num⟩)⟩,
        ⟨23, 1, 9, 21, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 3, 3, 14, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨18, 18, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨11, 11, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨11, 11, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨22, 14, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨7, 7, 5, 31, by norm_num, (show ∃ r, _ = r * r from ⟨210, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨25, 17, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨10, 10, 4, 30, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩)⟩,
        ⟨5, 19, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨22, 22, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨2, 14, 4, 30, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨5, 1, 1, 33, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, 15, 3, 2, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨25, 15, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨18, 18, 4, 22, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨17, 29, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨396, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨3, 31, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨30, 12, 2, 10, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨9, 33, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨7, 31, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨104, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨14, 14, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨3, 21, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 5, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 9, 7, by norm_num, (show ∃ r, _ = r * r from ⟨141, by norm_num⟩)⟩,
        ⟨6, 22, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨160, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 9, 13, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩)⟩,
        ⟨19, 11, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 13, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨5, 17, 13, 27, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨26, 22, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨600, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩,
        ⟨5, 17, 13, 27, by norm_num, (show ∃ r, _ = r * r from ⟨780, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 9, 15, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨3, 3, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨3, 3, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨3, 1, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 9, 15, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 1, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨30, 12, 2, 14, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, 15, 3, 6, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨5, 5, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨5, 5, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 13, 5, by norm_num, (show ∃ r, _ = r * r from ⟨195, by norm_num⟩)⟩,
        ⟨14, 26, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 2, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨1, 7, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨25, 5, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨9, 1, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨17, 17, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨2, 2, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨23, 23, 5, 15, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨5, 29, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨9, 33, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨18, 18, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨21, 7, 3, 29, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 31, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨35, 5, 3, 9, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨1, 1, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨1, 1, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨6, 6, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 1, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩,
        ⟨5, 35, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨6, 6, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨10, 5, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩)⟩,
        ⟨29, 11, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨26, 26, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨208, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨5, 1, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨13, 1, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨22, 4, 2, 30, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨9, 9, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨5, 21, 3, 31, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨25, 1, 9, 27, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨18, 18, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨15, 15, 5, 31, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 5, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨18, 18, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨7, 7, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨7, 7, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨22, 14, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨9, 3, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨3, 15, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨324, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 5, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨3, 11, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨23, 23, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨92, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨10, 10, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨26, 22, 4, 18, by norm_num, (show ∃ r, _ = r * r from ⟨600, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩,
        ⟨35, 7, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨420, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨9, 9, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨9, 9, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨2, 22, 12, 30, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 2, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨21, 21, 5, 25, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨30, 12, 2, 22, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨11, 7, 10, 11, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩,
        ⟨13, 13, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨13, 13, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨30, 6, 12, 22, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨39, 3, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨35, 7, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨420, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨2, 14, 10, 36, by norm_num, (show ∃ r, _ = r * r from ⟨160, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 9, 17, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨10, 38, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨256, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨25, 19, 13, 21, by norm_num, (show ∃ r, _ = r * r from ⟨624, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 2, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨5, 5, 5, 39, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 18, 5, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨5, 29, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨27, 27, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨27, 27, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 11, 3, 14, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨15, 5, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨15, 5, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 7, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨35, 15, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨780, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨10, 5, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩)⟩,
        ⟨17, 23, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨88, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨10, 10, 4, 38, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨14, 26, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨13, 11, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨22, 4, 2, 34, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, 7, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩,
        ⟨25, 25, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩,
        ⟨1, 41, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨14, 14, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨5, 35, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨14, 14, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨336, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨18, 9, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨21, 21, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩)⟩,
        ⟨21, 21, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 18, 3, by norm_num, (show ∃ r, _ = r * r from ⟨252, by norm_num⟩)⟩,
        ⟨21, 7, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨18, 9, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨21, 7, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨210, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨30, 12, 2, 26, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨11, 11, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩,
        ⟨23, 1, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩,
        ⟨5, 19, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨243, by norm_num⟩)⟩,
        ⟨22, 22, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨405, by norm_num⟩)⟩,
        ⟨23, 1, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 15, 3, 14, by norm_num, (show ∃ r, _ = r * r from ⟨324, by norm_num⟩)⟩,
        ⟨5, 19, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨23, 23, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨92, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨23, 23, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨92, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨2, 22, 12, 34, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨17, 11, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨35, 5, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 11, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨15, 15, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩)⟩,
        ⟨15, 15, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨30, 30, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨3, 21, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨30, 30, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨1, 1, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 9, 11, by norm_num, (show ∃ r, _ = r * r from ⟨117, by norm_num⟩)⟩,
        ⟨1, 1, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨27, 33, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 3, 7, by norm_num, (show ∃ r, _ = r * r from ⟨405, by norm_num⟩)⟩,
        ⟨31, 7, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨2, 20, 2, 38, by norm_num, (show ∃ r, _ = r * r from ⟨348, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨14, 7, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨22, 22, 4, 30, by norm_num, (show ∃ r, _ = r * r from ⟨176, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨10, 38, 4, 18, by norm_num, (show ∃ r, _ = r * r from ⟨256, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩,
        ⟨5, 1, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨13, 13, 5, 39, by norm_num, (show ∃ r, _ = r * r from ⟨390, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩,
        ⟨10, 4, 2, 42, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨30, 30, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 6, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩)⟩,
        ⟨30, 30, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨23, 3, 33, 17, by norm_num, (show ∃ r, _ = r * r from ⟨528, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨315, by norm_num⟩)⟩,
        ⟨6, 42, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨1080, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨15, 3, 1, 41, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨7, 7, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨7, 7, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 6, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨99, by norm_num⟩)⟩,
        ⟨2, 2, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨9, 3, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨25, 31, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨10, 5, 9, 17, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨3, 11, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨25, 25, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨22, 14, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 17, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨5, 35, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨17, 41, 3, 1, by norm_num, (show ∃ r, _ = r * r from ⟨936, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨9, 9, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨9, 9, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨6, 6, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 1, 3, 22, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩,
        ⟨6, 42, 4, 14, by norm_num, (show ∃ r, _ = r * r from ⟨1080, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨6, 6, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 21, 3, 6, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩,
        ⟨3, 3, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨1, 41, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 13, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨3, 1, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 17, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨3, 1, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨25, 37, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨5, 5, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 11, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩,
        ⟨5, 5, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 3, 22, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨2, 22, 12, 38, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 11, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨1, 7, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩,
        ⟨25, 37, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨18, 9, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨9, 1, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩)⟩,
        ⟨21, 21, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨15, 5, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨18, 9, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨15, 5, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨45, 9, 1, 1, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨43, 13, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨88, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨2, 2, 4, 46, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨10, 10, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨13, 11, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 17, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨45, 5, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 5, 5, 22, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨37, 19, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨104, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨14, 26, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨46, 2, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨25, 5, 1, 39, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨15, 15, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨33, 33, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨33, 33, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨30, 30, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨3, 31, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨30, 12, 2, 34, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨46, 2, 4, 10, by norm_num, (show ∃ r, _ = r * r from ⟨160, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨5, 19, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 10, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨165, by norm_num⟩)⟩,
        ⟨9, 11, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 5, 22, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨31, 7, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨5, 1, 1, 47, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨11, 11, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨11, 11, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨22, 22, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨17, 11, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩,
        ⟨22, 4, 2, 42, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨15, 15, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨15, 15, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨9, 29, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨384, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨3, 21, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 11, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨1, 9, 3, 47, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 7, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨29, 11, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩,
        ⟨19, 11, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨14, 14, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨41, 17, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨25, 5, 1, 41, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 7, 10, 21, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩,
        ⟨13, 13, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 2, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨43, by norm_num⟩)⟩,
        ⟨13, 13, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 17, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨204, by norm_num⟩)⟩,
        ⟨17, 29, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨396, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 5, 18, by norm_num, (show ∃ r, _ = r * r from ⟨330, by norm_num⟩)⟩,
        ⟨25, 25, 5, 33, by norm_num, (show ∃ r, _ = r * r from ⟨750, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 17, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨408, by norm_num⟩)⟩,
        ⟨35, 7, 1, 33, by norm_num, (show ∃ r, _ = r * r from ⟨420, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨9, 33, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 6, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨51, by norm_num⟩)⟩,
        ⟨15, 25, 5, 39, by norm_num, (show ∃ r, _ = r * r from ⟨200, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 7, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨2, 22, 12, 42, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 2, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨9, 9, 5, 47, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 7, 6, 17, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩,
        ⟨45, 9, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨14, 7, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨17, 17, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨17, 17, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨27, 31, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨444, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨27, 41, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨930, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨5, 1, 1, 49, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨35, 35, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨140, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 22, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨77, by norm_num⟩)⟩,
        ⟨35, 35, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨140, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨34, 34, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨408, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 11, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨7, 49, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 1, 13, 18, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩,
        ⟨26, 22, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨18, 3, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩)⟩,
        ⟨45, 5, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨30, 30, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨33, 3, 13, 35, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 2, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨6, 42, 4, 26, by norm_num, (show ∃ r, _ = r * r from ⟨1080, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 13, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨30, 12, 2, 38, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨17, 47, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨172, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨1, 41, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨21, 7, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨21, 7, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨210, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 37, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨15, 9, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨23, 1, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 15, 5, 10, by norm_num, (show ∃ r, _ = r * r from ⟨140, by norm_num⟩)⟩,
        ⟨50, 2, 4, 6, by norm_num, (show ∃ r, _ = r * r from ⟨224, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨27, 33, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨23, 1, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨9, 45, 3, 21, by norm_num, (show ∃ r, _ = r * r from ⟨972, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨9, 9, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨27, 3, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨6, 6, 4, 50, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨18, 18, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨27, 41, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨930, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨18, 18, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨3, 3, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨3, 3, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 6, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨99, by norm_num⟩)⟩,
        ⟨22, 14, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨5, 35, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 5, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩,
        ⟨25, 37, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨5, 5, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩,
        ⟨5, 5, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 13, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨26, 26, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨1, 7, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 17, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨408, by norm_num⟩)⟩,
        ⟨26, 26, 2, 36, by norm_num, (show ∃ r, _ = r * r from ⟨624, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨9, 1, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨27, 27, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 14, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨231, by norm_num⟩)⟩,
        ⟨25, 5, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨15, 15, 5, 47, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 7, 6, 19, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩,
        ⟨5, 7, 3, 51, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨15, 9, 3, 49, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨43, 29, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨2, 2, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨2, 14, 4, 50, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨5, 29, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨19, 19, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨76, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨49, by norm_num⟩)⟩,
        ⟨19, 19, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨76, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 21, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩,
        ⟨2, 22, 12, 46, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨23, 19, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 5, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩,
        ⟨49, 7, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨1008, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨45, 5, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨80, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨18, 18, 4, 46, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨6, 6, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨18, 9, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨39, 33, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨6, 6, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨1, 1, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨1, 1, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨14, 26, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨405, by norm_num⟩)⟩,
        ⟨7, 49, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨25, 31, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 9, 25, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨11, 11, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨11, 11, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨50, 14, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 17, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨27, 9, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨1, 5, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 3, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨5, 21, 3, 49, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 9, 14, 21, by norm_num, (show ∃ r, _ = r * r from ⟨112, by norm_num⟩)⟩,
        ⟨35, 29, 9, 27, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 15, 15, 10, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩,
        ⟨1, 11, 27, 45, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 2, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨15, 15, 5, 49, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨7, 3, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 5, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨7, 7, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨1, 41, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨10, 10, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨9, 3, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨2, 20, 2, 50, by norm_num, (show ∃ r, _ = r * r from ⟨348, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨3, 11, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨13, 13, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨1, 11, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨26, 22, 4, 42, by norm_num, (show ∃ r, _ = r * r from ⟨600, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨25, 17, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨27, 3, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩,
        ⟨9, 9, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 9, 18, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨9, 9, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨6, 30, 10, 44, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨39, 33, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 17, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨49, 21, 3, 11, by norm_num, (show ∃ r, _ = r * r from ⟨1092, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨10, 5, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩)⟩,
        ⟨21, 45, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨6, 6, 4, 54, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨18, 6, 12, 50, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨3, 31, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 5, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩,
        ⟨22, 4, 2, 50, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨6, 22, 4, 50, by norm_num, (show ∃ r, _ = r * r from ⟨160, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨7, 31, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨104, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 7, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩,
        ⟨38, 38, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨456, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨31, 7, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 7, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨10, 4, 2, 54, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨39, 39, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩)⟩,
        ⟨39, 39, 1, 5, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 14, 3, 11, by norm_num, (show ∃ r, _ = r * r from ⟨231, by norm_num⟩)⟩,
        ⟨5, 55, 3, 3, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
    · exact ⟨⟨18, 9, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨15, 5, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 9, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩,
        ⟨45, 9, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨25, 25, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨25, 25, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩,
        ⟨14, 14, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨5, 35, 1, 43, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 23, by norm_num, (show ∃ r, _ = r * r from ⟨264, by norm_num⟩)⟩,
        ⟨14, 14, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨336, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 11, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨41, by norm_num⟩)⟩,
        ⟨23, 1, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩)⟩,
        ⟨43, 29, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨3, 33, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨23, 1, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨7, 35, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨756, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨15, 5, 10, 21, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩,
        ⟨39, 39, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 6, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨39, by norm_num⟩)⟩,
        ⟨39, 39, 1, 11, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨108, by norm_num⟩)⟩,
        ⟨17, 29, 3, 45, by norm_num, (show ∃ r, _ = r * r from ⟨396, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 17, 9, 15, by norm_num, (show ∃ r, _ = r * r from ⟨675, by norm_num⟩)⟩,
        ⟨27, 27, 5, 41, by norm_num, (show ∃ r, _ = r * r from ⟨810, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩,
        ⟨30, 12, 2, 46, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 13, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨47, by norm_num⟩)⟩,
        ⟨9, 33, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 25, 13, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨5, 19, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 7, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨96, by norm_num⟩)⟩,
        ⟨27, 33, 3, 37, by norm_num, (show ∃ r, _ = r * r from ⟨468, by norm_num⟩)⟩⟩
    · exact ⟨⟨27, 6, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨41, 17, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 9, 3, 22, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨5, 19, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 11, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨17, 47, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨172, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 2, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨43, by norm_num⟩)⟩,
        ⟨25, 1, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 17, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨204, by norm_num⟩)⟩,
        ⟨5, 55, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
    · exact ⟨⟨26, 7, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨17, 11, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 17, 2, 15, by norm_num, (show ∃ r, _ = r * r from ⟨408, by norm_num⟩)⟩,
        ⟨55, 11, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨660, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, 9, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨15, 15, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 15, 5, 22, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨15, 15, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨25, 5, 3, 51, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
    · exact ⟨⟨19, 2, 3, 21, by norm_num, (show ∃ r, _ = r * r from ⟨135, by norm_num⟩)⟩,
        ⟨3, 21, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 2, 19, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨15, 3, 1, 55, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨31, 31, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨124, by norm_num⟩)⟩⟩
    · exact ⟨⟨13, 13, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨52, by norm_num⟩)⟩,
        ⟨19, 11, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨56, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 7, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨26, 26, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 2, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨7, 49, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨22, 52, 2, 10, by norm_num, (show ∃ r, _ = r * r from ⟨972, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨22, 11, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨55, by norm_num⟩)⟩,
        ⟨19, 19, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨76, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 22, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨77, by norm_num⟩)⟩,
        ⟨19, 19, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨76, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨55, 11, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨396, by norm_num⟩)⟩⟩
    · exact ⟨⟨22, 11, 1, 15, by norm_num, (show ∃ r, _ = r * r from ⟨165, by norm_num⟩)⟩,
        ⟨1, 47, 5, 33, by norm_num, (show ∃ r, _ = r * r from ⟨1350, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨2, 20, 2, 54, by norm_num, (show ∃ r, _ = r * r from ⟨348, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨9, 9, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨35, 21, 3, 41, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 9, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨9, 15, 5, 55, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 22, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨297, by norm_num⟩)⟩,
        ⟨18, 18, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨216, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 22, 3, 15, by norm_num, (show ∃ r, _ = r * r from ⟨495, by norm_num⟩)⟩,
        ⟨39, 39, 5, 17, by norm_num, (show ∃ r, _ = r * r from ⟨1170, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 21, 3, 10, by norm_num, (show ∃ r, _ = r * r from ⟨564, by norm_num⟩)⟩,
        ⟨18, 18, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨17, 17, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨17, 17, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨68, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨22, 14, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨39, 3, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 5, 1, 14, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩,
        ⟨22, 52, 2, 14, by norm_num, (show ∃ r, _ = r * r from ⟨972, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨10, 5, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨25, by norm_num⟩)⟩,
        ⟨15, 55, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨200, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨43, 29, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 3, 29, by norm_num, (show ∃ r, _ = r * r from ⟨27, by norm_num⟩)⟩,
        ⟨5, 55, 3, 19, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
    · exact ⟨⟨10, 5, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨75, by norm_num⟩)⟩,
        ⟨27, 9, 3, 51, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 25, 3, 14, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩,
        ⟨22, 4, 2, 54, by norm_num, (show ∃ r, _ = r * r from ⟨372, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨18, 3, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩)⟩,
        ⟨6, 6, 4, 58, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 15, 5, 18, by norm_num, (show ∃ r, _ = r * r from ⟨140, by norm_num⟩)⟩,
        ⟨6, 6, 4, 58, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨18, 22, 12, 50, by norm_num, (show ∃ r, _ = r * r from ⟨624, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 10, 3, 27, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨39, 33, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨30, 6, 4, 50, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨14, 7, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨35, by norm_num⟩)⟩,
        ⟨1, 1, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨1, 1, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 11, 2, 25, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩,
        ⟨50, 14, 2, 28, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨45, 15, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 19, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩,
        ⟨15, 3, 1, 57, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨18, 34, 10, 44, by norm_num, (show ∃ r, _ = r * r from ⟨400, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 25, 5, 2, by norm_num, (show ∃ r, _ = r * r from ⟨200, by norm_num⟩)⟩,
        ⟨5, 59, 1, 3, by norm_num, (show ∃ r, _ = r * r from ⟨196, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨189, by norm_num⟩)⟩,
        ⟨5, 1, 3, 59, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨315, by norm_num⟩)⟩,
        ⟨11, 11, 5, 57, by norm_num, (show ∃ r, _ = r * r from ⟨330, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 13, 18, 19, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩,
        ⟨25, 17, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 3, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨27, 3, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨48, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 6, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨21, by norm_num⟩)⟩,
        ⟨33, 33, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨132, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨252, by norm_num⟩)⟩,
        ⟨42, 42, 2, 4, by norm_num, (show ∃ r, _ = r * r from ⟨504, by norm_num⟩)⟩⟩
    · exact ⟨⟨6, 3, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨45, by norm_num⟩)⟩,
        ⟨39, 13, 3, 43, by norm_num, (show ∃ r, _ = r * r from ⟨390, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 2, 1, by norm_num, (show ∃ r, _ = r * r from ⟨504, by norm_num⟩)⟩,
        ⟨30, 12, 2, 50, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨7, 7, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 2, 1, 29, by norm_num, (show ∃ r, _ = r * r from ⟨17, by norm_num⟩)⟩,
        ⟨7, 7, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨14, 26, 2, 52, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨22, 11, 1, 17, by norm_num, (show ∃ r, _ = r * r from ⟨165, by norm_num⟩)⟩,
        ⟨3, 31, 3, 51, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩,
        ⟨50, 20, 2, 26, by norm_num, (show ∃ r, _ = r * r from ⟨900, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, 1, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨3, 11, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨4, by norm_num⟩)⟩,
        ⟨7, 31, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨104, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 29, 2, 3, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩,
        ⟨2, 2, 2, 60, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩⟩
    · exact ⟨⟨11, 22, 3, 17, by norm_num, (show ∃ r, _ = r * r from ⟨495, by norm_num⟩)⟩,
        ⟨31, 7, 1, 51, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 29, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨25, 31, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨480, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨22, 11, 9, 15, by norm_num, (show ∃ r, _ = r * r from ⟨165, by norm_num⟩)⟩,
        ⟨9, 9, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 25, 5, 6, by norm_num, (show ∃ r, _ = r * r from ⟨200, by norm_num⟩)⟩,
        ⟨9, 9, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨252, by norm_num⟩)⟩,
        ⟨57, 19, 3, 5, by norm_num, (show ∃ r, _ = r * r from ⟨456, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 5, 2, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩,
        ⟨27, 41, 3, 35, by norm_num, (show ∃ r, _ = r * r from ⟨930, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 3, 1, 26, by norm_num, (show ∃ r, _ = r * r from ⟨180, by norm_num⟩)⟩,
        ⟨15, 57, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, 3, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨35, 35, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨140, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨5, 59, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨196, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 29, 2, 5, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩,
        ⟨6, 6, 2, 60, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 1, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩,
        ⟨7, 49, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨630, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 17, 1, 2, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨5, 29, 1, 53, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨26, 13, 1, 9, by norm_num, (show ∃ r, _ = r * r from ⟨65, by norm_num⟩)⟩,
        ⟨29, 29, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨116, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 22, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨73, by norm_num⟩)⟩,
        ⟨1, 41, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨136, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 2, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨117, by norm_num⟩)⟩,
        ⟨14, 58, 2, 12, by norm_num, (show ∃ r, _ = r * r from ⟨624, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 17, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨225, by norm_num⟩)⟩,
        ⟨23, 19, 3, 53, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 1, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨21, 3, 3, 57, by norm_num, (show ∃ r, _ = r * r from ⟨432, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨15, 15, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩,
        ⟨3, 3, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 1, 23, by norm_num, (show ∃ r, _ = r * r from ⟨63, by norm_num⟩)⟩,
        ⟨3, 3, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨252, by norm_num⟩)⟩,
        ⟨30, 30, 2, 44, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 21, 1, 22, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩,
        ⟨3, 1, 3, 61, by norm_num, (show ∃ r, _ = r * r from ⟨30, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 2, 7, by norm_num, (show ∃ r, _ = r * r from ⟨504, by norm_num⟩)⟩,
        ⟨6, 60, 2, 10, by norm_num, (show ∃ r, _ = r * r from ⟨1044, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 3, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨24, by norm_num⟩)⟩,
        ⟨5, 5, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 27, 14, 3, by norm_num, (show ∃ r, _ = r * r from ⟨336, by norm_num⟩)⟩,
        ⟨5, 5, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨11, 1, 13, 59, by norm_num, (show ∃ r, _ = r * r from ⟨156, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 18, 3, 23, by norm_num, (show ∃ r, _ = r * r from ⟨405, by norm_num⟩)⟩,
        ⟨1, 7, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 2, 29, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩,
        ⟨55, 11, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨660, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, 5, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨9, 1, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 5, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨20, by norm_num⟩)⟩,
        ⟨41, 41, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨164, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 13, 2, 27, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨10, 10, 2, 60, by norm_num, (show ∃ r, _ = r * r from ⟨120, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 7, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨43, 43, 5, 9, by norm_num, (show ∃ r, _ = r * r from ⟨1290, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 17, 1, 6, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨10, 10, 2, 60, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨18, 3, 1, 25, by norm_num, (show ∃ r, _ = r * r from ⟨33, by norm_num⟩)⟩,
        ⟨3, 61, 9, 5, by norm_num, (show ∃ r, _ = r * r from ⟨660, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 5, 5, 30, by norm_num, (show ∃ r, _ = r * r from ⟨40, by norm_num⟩)⟩,
        ⟨15, 57, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 10, 3, 25, by norm_num, (show ∃ r, _ = r * r from ⟨165, by norm_num⟩)⟩,
        ⟨18, 58, 12, 2, by norm_num, (show ∃ r, _ = r * r from ⟨1536, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 15, 5, 22, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩,
        ⟨39, 33, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨450, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 1, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨144, by norm_num⟩)⟩,
        ⟨15, 57, 1, 19, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 1, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨5, by norm_num⟩)⟩,
        ⟨17, 47, 1, 37, by norm_num, (show ∃ r, _ = r * r from ⟨172, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 2, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨7, by norm_num⟩)⟩,
        ⟨5, 19, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨64, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 1, 2, 31, by norm_num, (show ∃ r, _ = r * r from ⟨12, by norm_num⟩)⟩,
        ⟨18, 6, 12, 58, by norm_num, (show ∃ r, _ = r * r from ⟨288, by norm_num⟩)⟩⟩
    · exact ⟨⟨2, 1, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨15, by norm_num⟩)⟩,
        ⟨51, 33, 3, 13, by norm_num, (show ∃ r, _ = r * r from ⟨810, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 29, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨360, by norm_num⟩)⟩,
        ⟨5, 19, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨240, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, 23, 1, 21, by norm_num, (show ∃ r, _ = r * r from ⟨83, by norm_num⟩)⟩,
        ⟨3, 61, 1, 13, by norm_num, (show ∃ r, _ = r * r from ⟨220, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 14, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨49, by norm_num⟩)⟩,
        ⟨22, 22, 4, 54, by norm_num, (show ∃ r, _ = r * r from ⟨176, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 29, 2, 9, by norm_num, (show ∃ r, _ = r * r from ⟨312, by norm_num⟩)⟩,
        ⟨5, 55, 3, 29, by norm_num, (show ∃ r, _ = r * r from ⟨720, by norm_num⟩)⟩⟩
    · exact ⟨⟨14, 7, 1, 27, by norm_num, (show ∃ r, _ = r * r from ⟨105, by norm_num⟩)⟩,
        ⟨13, 1, 3, 61, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩⟩
    · exact ⟨⟨25, 5, 1, 18, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩,
        ⟨25, 5, 1, 57, by norm_num, (show ∃ r, _ = r * r from ⟨300, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨9, 1, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨16, by norm_num⟩)⟩,
        ⟨15, 15, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 21, 1, 10, by norm_num, (show ∃ r, _ = r * r from ⟨84, by norm_num⟩)⟩,
        ⟨15, 15, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 31, by norm_num, (show ∃ r, _ = r * r from ⟨36, by norm_num⟩)⟩,
        ⟨42, 42, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨504, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 31, 3, 2, by norm_num, (show ∃ r, _ = r * r from ⟨690, by norm_num⟩)⟩,
        ⟨3, 21, 1, 59, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨3, 3, 2, 31, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨42, 42, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨1008, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨15, 9, 3, 26, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨11, 11, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨5, 2, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨13, by norm_num⟩)⟩,
        ⟨11, 11, 1, 61, by norm_num, (show ∃ r, _ = r * r from ⟨44, by norm_num⟩)⟩⟩
    · exact ⟨⟨21, 15, 15, 10, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩,
        ⟨14, 58, 2, 20, by norm_num, (show ∃ r, _ = r * r from ⟨624, by norm_num⟩)⟩⟩
    · exact ⟨⟨17, 1, 5, 26, by norm_num, (show ∃ r, _ = r * r from ⟨150, by norm_num⟩)⟩,
        ⟨7, 21, 15, 57, by norm_num, (show ∃ r, _ = r * r from ⟨1050, by norm_num⟩)⟩⟩
    · exact ⟨⟨1, 9, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨192, by norm_num⟩)⟩,
        ⟨6, 60, 2, 18, by norm_num, (show ∃ r, _ = r * r from ⟨1044, by norm_num⟩)⟩⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, 1, 1, 31, by norm_num, (show ∃ r, _ = r * r from ⟨11, by norm_num⟩)⟩,
        ⟨51, 13, 1, 35, by norm_num, (show ∃ r, _ = r * r from ⟨100, by norm_num⟩)⟩⟩
    · exact ⟨⟨7, 7, 1, 30, by norm_num, (show ∃ r, _ = r * r from ⟨28, by norm_num⟩)⟩,
        ⟨15, 57, 9, 21, by norm_num, (show ∃ r, _ = r * r from ⟨576, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 3, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨72, by norm_num⟩)⟩,
        ⟨14, 14, 2, 60, by norm_num, (show ∃ r, _ = r * r from ⟨168, by norm_num⟩)⟩⟩
    · exact ⟨⟨9, 3, 3, 30, by norm_num, (show ∃ r, _ = r * r from ⟨90, by norm_num⟩)⟩,
        ⟨41, 17, 1, 45, by norm_num, (show ∃ r, _ = r * r from ⟨270, by norm_num⟩)⟩⟩
    · exact ⟨⟨15, 21, 3, 18, by norm_num, (show ∃ r, _ = r * r from ⟨540, by norm_num⟩)⟩,
        ⟨5, 1, 1, 63, by norm_num, (show ∃ r, _ = r * r from ⟨60, by norm_num⟩)⟩⟩
  · omega
