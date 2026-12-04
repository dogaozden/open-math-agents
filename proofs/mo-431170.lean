import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have ha : (Nat.gcd a b : ℤ) ∣ (a : ℤ) := by exact_mod_cast Nat.gcd_dvd_left a b
    have hb : (Nat.gcd a b : ℤ) ∣ (b : ℤ) := by exact_mod_cast Nat.gcd_dvd_right a b
    have hc : (Nat.gcd a b : ℤ) ∣ (c : ℤ) := h ▸ dvd_add (ha.mul_right x) (hb.mul_right y)
    exact_mod_cast hc
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.gcdA a b * k, Nat.gcdB a b * k, ?_⟩
    push_cast
    rw [Nat.gcd_eq_gcd_ab]
    ring
