import OMAReductions.R_oeis_a025064_R1_H2_R2
import Mathlib

open OMA.S_oeis_a025064

/-! `m + 1 = d e` with `d < e`; `d` is odd since `m + 1` is, so `d ≥ 3`. Then
`(a, b, c) = (1, d - 1, e - 1)` gives `ab + bc + ac = (d - 1) + (d - 1)(e - 1) + (e - 1) = de - 1`. -/

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R2.H1 := by
  intro m _ he ⟨d, hd1, hdd, e, hde⟩
  have hd3 : 3 ≤ d := by
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · exfalso
      have h2 : 2 ∣ m + 1 := hde ▸ Dvd.dvd.mul_right (⟨t, by omega⟩ : 2 ∣ d) e
      omega
    · omega
  have hed : d < e := by
    by_contra h
    push_neg at h
    have : d * e ≤ d * d := Nat.mul_le_mul_left d h
    omega
  refine ⟨1, d - 1, e - 1, by norm_num, by omega, by omega, ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : m = (d' + 1) * (e' + 1) - 1 := by omega
  rw [this]
  ring_nf
  omega
