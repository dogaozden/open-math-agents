import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1.H2.R1
-- Credit: @dogaozden

/-- A prime dividing a product of factors that are all at most `B` is at most `B`. -/
lemma OMA.R382c.le_of_factors {q m B : ℕ} (hq : q.Prime) (hd : q ∣ m) (fs : List ℕ)
    (hm : m = fs.prod) (hfs : ∀ a ∈ fs, 0 < a ∧ a ≤ B) : q ≤ B := by
  subst hm
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hfs a ha).1 hqa).trans (hfs a ha).2

/-- The integers `436502026483, …, 436502026495` have largest prime factor `660683`, and
`660683 ^ 2 = 436502026489` is one of them. -/
lemma OMA.R382c.witness : Erdos382.LargestPrimeRepeated 436502026483 436502026495 := by
  have hP : (∏ m ∈ Finset.Icc 436502026483 436502026495, m) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by
      have := (Finset.mem_Icc.1 hm).1
      omega
  have hmem : (436502026489 : ℕ) ∈ Finset.Icc 436502026483 436502026495 :=
    Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  have hsq : 660683 ^ 2 ∣ ∏ m ∈ Finset.Icc 436502026483 436502026495, m :=
    (show 660683 ^ 2 ∣ 436502026489 by norm_num).trans (Finset.dvd_prod_of_mem _ hmem)
  have hp : Nat.Prime 660683 := by norm_num
  have h1 : 660683 ∣ ∏ m ∈ Finset.Icc 436502026483 436502026495, m :=
    (dvd_pow_self 660683 two_ne_zero).trans hsq
  have hlt : 1 < ∏ m ∈ Finset.Icc 436502026483 436502026495, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) h1)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc 436502026483 436502026495, m) = 660683 := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hp h1
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlt
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1 Nat.maxPrimeFac_dvd
    have hb := Finset.mem_Icc.1 hm
    obtain ⟨hlo, hhi⟩ := hb
    interval_cases m
    · exact OMA.R382c.le_of_factors hq hqm [193, 29567, 76493] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [764, 10691, 53441] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [315, 10487, 132137] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [8662, 181, 278413] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [3359, 6737, 19289] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [15576, 509, 55057] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [660683, 660683] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [410, 1733, 614333] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [3651, 1627, 73483] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [16492, 613, 43177] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [163241, 877, 3049] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [1242, 1283, 273929] (by norm_num) (by decide)
    · exact OMA.R382c.le_of_factors hq hqm [365, 6971, 171553] (by norm_num) (by decide)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hmax]
  exact hsq

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1 := by
  intro k _ hk
  exact ⟨436502026483, 436502026495, OMA.R382c.witness, by omega⟩
