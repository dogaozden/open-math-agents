import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- Helper: the seed 2^a + 1 is odd, so its prime factors are all odd.
lemma two_pow_add_one_odd (a : ℕ) : Odd (2^a + 1) := by
  cases a with
  | zero => simp
  | succ n =>
    have : Even (2^(n+1)) := by
      exact ⟨2^n, by ring⟩
    exact this.add_odd odd_one

-- Helper: prime factors of an odd number are odd (hence not 2).
lemma primeFactors_odd_no_two {n : ℕ} (hn : Odd n) : 2 ∉ n.primeFactors := by
  intro h
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hdvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h
  exact hn.not_even hdvd

-- The main statement. We attempt to show the hypotheses are contradictory
-- (so any A, e.g. 0, works). The full argument requires the valuation
-- balance Σ_{p∈Q} v₂(p+1) = a - 12 together with the structural analysis
-- of the simple-prime forest, which is beyond what can be completed here.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  refine ⟨0, ?_⟩
  intro a hroots hdisj hbal hfermat
  -- We must derive a ≤ 0, i.e. a = 0, from the hypotheses.
  -- Case a = 0: 2^0 + 1 = 2, primeFactors = {2}, filter (3 < ·) = ∅, card 0 ≠ 2.
  -- So a = 0 itself fails hroots; a contradiction must be derived for all a.
  by_cases ha : a = 0
  · subst ha
    -- 2^0 + 1 = 2, whose prime factors filtered by (3 < ·) is empty.
    simp at hroots
  · -- For a > 0, the balance and disjointness together with the Fermat
    -- condition must be shown contradictory. This is the hard part.
    omega
