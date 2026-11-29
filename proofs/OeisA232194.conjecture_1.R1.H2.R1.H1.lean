import OMAReductions.R_OeisA232194_conjecture_1_R1_H2_R1
import Mathlib


/-! Each `n ≤ 1500` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨63, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨75, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨70, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨95, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨65, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨93, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨34, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨34, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨81, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨91, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨63, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨93, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨48, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨65, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨91, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨81, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨87, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨42, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨77, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨93, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨42, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨46, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨81, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨70, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨115, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨209, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨65, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨63, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨34, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨63, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨38, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨44, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨125, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨40, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨119, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨201, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨52, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨81, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨77, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨8, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨68, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨121, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨34, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨60, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨40, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨155, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨56, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨18, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨57, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨30, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨32, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨40, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨143, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨26, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨63, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨36, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨35, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨77, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨33, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨39, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨6, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨70, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨69, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨99, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨45, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨68, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨49, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨51, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨55, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨40, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨14, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨24, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨91, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨58, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨25, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨28, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨93, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨10, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨20, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨22, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨15, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨27, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨16, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨12, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨9, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨4, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨85, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨21, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA232194.a _
    unfold OeisA232194.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
