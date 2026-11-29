import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @dogaozden
-- Multiply p^j ≤ 2r by p; conversely 2r + 1 ≤ p^j gives p^(j+1) ≥ 2pr + p > 2pr + 2i.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p i r j hi
  rw [pow_succ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h1 : (2 * r + 1) * p ≤ p ^ j * p := Nat.mul_le_mul_right p hc
    nlinarith
  · intro h
    have h1 : p ^ j * p ≤ 2 * r * p := Nat.mul_le_mul_right p h
    nlinarith
