import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1
import Mathlib

/-! Small increments would give a geometric-sum upper bound incompatible with the lower bound. -/

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H1 := by
  intro F C J hlower
  have hc : 0 < C := by
    by_contra! hz
    have hh := hlower J le_rfl
    have hp : 0 < (2 : ℕ)^J := by positivity
    have hz' : C = 0 := by omega
    simpa [hz', hp.not_ge] using hh
  let D := 2 * C
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro t
  by_contra! hsmall
  have hbase (n : ℕ) : D * F (t+n) ≤ D * F t + 2 ^ (t+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : D * F (t+n+1) ≤ D * F (t+n) + 2 ^ (t+n) := by
        have hb := (hsmall (t+n) (by omega)).le
        rw [Nat.mul_sub_left_distrib] at hb
        omega
      rw [Nat.add_succ, ← Nat.add_one, pow_succ]
      omega
  let n := max J (D * F t)
  have hj : J ≤ t+n := (le_max_left _ _).trans (by omega : n ≤ t+n)
  have hp : D * F t < 2 ^ (t+n) :=
    ((le_max_right J (D * F t)).trans (by omega : n ≤ t+n)).trans_lt Nat.lt_two_pow_self
  have hu := hbase n
  have hl := hlower (t+n) hj
  change (2*C) * F (t+n) ≤ (2*C) * F t + 2 ^ (t+n) at hu
  rw [Nat.mul_assoc, Nat.mul_assoc] at hu
  change (2 * C) * F t < 2 ^ (t+n) at hp
  rw [Nat.mul_assoc] at hp
  omega
