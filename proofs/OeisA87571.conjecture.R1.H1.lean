import OMAReductions.R_OeisA87571_conjecture_R1
import Mathlib

namespace OMA.P89A87571

theorem a_ne_zero {n k : ℕ} (hk : k < n) (hp : (OeisA87571.concatNum n k).Prime) :
    OeisA87571.a n ≠ 0 := by
  unfold OeisA87571.a
  have hex : ∃ x ∈ (List.range n).map (OeisA87571.concatNum n), Nat.Prime x :=
    ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, hp⟩
  cases h : ((List.range n).map (OeisA87571.concatNum n)).find? (fun x => decide (Nat.Prime x)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    obtain ⟨x, hx, hpx⟩ := hex
    exact absurd (decide_eq_true hpx) (by simpa using h x hx)
  | some p =>
    have hp' := List.find?_some h
    have : Nat.Prime p := by simpa using hp'
    exact this.ne_zero

theorem c394 : OeisA87571.concatNum 394 1 = 394393 := by
  simp [OeisA87571.concatNum, OeisA87571.getAllDigitsMsf, OeisA87571.ofDigitsMsf, List.range_succ]

end OMA.P89A87571

theorem OMA.solution : OMA.R_OeisA87571_conjecture_R1.H1 := by
  intro M hM
  refine ⟨394, by omega, by norm_num, by norm_num, by norm_num, ?_⟩
  exact OMA.P89A87571.a_ne_zero (k := 1) (by norm_num) (by rw [OMA.P89A87571.c394]; norm_num)
