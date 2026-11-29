import OMAReductions.R_mse_1838931_R2

-- Credit: @dogaozden

theorem OMA.R_mse_1838931_R2.H1_holds : OMA.R_mse_1838931_R2.H1 := by
  intro p hp h7 hex
  obtain ⟨q, hq, hqp, hdvd⟩ := hex
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 8 := ⟨p - 8, by omega⟩
  have hiff : ∀ a : ℕ, ((a : ZMod (k + 8)) = 0 ↔ (k + 8) ∣ a) :=
    fun a => CharP.cast_eq_zero_iff (ZMod (k + 8)) (k + 8) a
  have h24 : (24 : ZMod (k + 8)) ≠ 0 := by
    intro h
    have h' : ((24 : ℕ) : ZMod (k + 8)) = 0 := by exact_mod_cast h
    have hd24 := (hiff 24).1 h'
    have hle := Nat.le_of_dvd (by norm_num) hd24
    have hk : k ≤ 16 := by omega
    clear hiff h h' hdvd hqp hq hle
    interval_cases k <;> revert hp hd24 <;> decide
  haveI := Fact.mk hp
  refine ⟨q, k + 3, hq, hqp, by omega, by omega, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hw := ZMod.wilsons_lemma (p := k + 8)
  have e1 : k + 8 - 1 = k + 3 + 1 + 1 + 1 + 1 := by omega
  rw [e1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  have hp0 : ((k + 8 : ℕ) : ZMod (k + 8)) = 0 := (hiff _).2 dvd_rfl
  have hd : ((24 * q + 1 : ℕ) : ZMod (k + 8)) = 0 := (hiff _).2 hdvd
  push_cast at hw hp0 hd ⊢
  generalize ((k + 3).factorial : ZMod (k + 8)) = X at hw ⊢
  apply mul_left_cancel₀ h24
  linear_combination hd - hw + ((k : ZMod (k + 8)) ^ 3 + 14 * (k : ZMod (k + 8)) ^ 2
    + 67 * (k : ZMod (k + 8)) + 102) * X * hp0
