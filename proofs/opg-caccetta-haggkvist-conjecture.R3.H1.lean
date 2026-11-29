import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3

-- Credit: @dogaozden

open OMA.S_opg_caccetta_haggkvist_conjecture

theorem OMA.P_ch3.cyc_of_seq {V : Type} (G : Digraph V) (m : ℕ) (hm : 2 ≤ m) (d : ℕ → V)
    (hinj : ∀ i j, i < m → j < m → d i = d j → i = j)
    (hstep : ∀ i, i + 1 < m → G.Adj (d i) (d (i + 1)))
    (hlast : G.Adj (d (m - 1)) (d 0)) : HasDirectedCycleOfLength G m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨hm, fun i => d i.val, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (hinj _ _ i.isLt j.isLt h)
  · intro j
    rw [finRotate_apply]
    simp only
    rw [Fin.val_add_one]
    split_ifs with hl
    · have hj : j.val = k + 1 := by rw [hl]; simp
      simp only [hj]
      simpa using hlast
    · have hj1 : j.val + 1 < k + 2 := by
        have := j.isLt
        have : j.val ≠ k + 1 := fun e => hl (Fin.ext (by simp [e]))
        omega
      exact hstep j.val hj1

theorem OMA.P_ch3.short {V : Type} (G : Digraph V)
    (htot : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u) :
    ∀ m, 2 ≤ m → ∀ d : ℕ → V, (∀ i j, i < m → j < m → d i = d j → i = j) →
      (∀ i, i + 1 < m → G.Adj (d i) (d (i + 1))) → G.Adj (d (m - 1)) (d 0) →
      ∃ m', 2 ≤ m' ∧ m' ≤ 3 ∧ HasDirectedCycleOfLength G m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm d hinj hstep hlast
    by_cases h3 : m ≤ 3
    · exact ⟨m, hm, h3, OMA.P_ch3.cyc_of_seq G m hm d hinj hstep hlast⟩
    have h02 : d 0 ≠ d 2 := fun h => absurd (hinj 0 2 (by omega) (by omega) h) (by omega)
    rcases htot (d 0) (d 2) h02 with h | h
    · let d' : ℕ → V := fun t => if t = 0 then d 0 else d (t + 1)
      apply ih (m - 1) (by omega) (by omega) d'
      · intro i j hi hj hij
        simp only [d'] at hij
        split_ifs at hij with h1 h2 h2
        · omega
        · have := hinj 0 (j + 1) (by omega) (by omega) hij
          omega
        · have := hinj (i + 1) 0 (by omega) (by omega) hij
          omega
        · have := hinj (i + 1) (j + 1) (by omega) (by omega) hij
          omega
      · intro i hi
        simp only [d']
        by_cases hi0 : i = 0
        · subst hi0
          simpa using h
        · rw [if_neg hi0, if_neg (by omega)]
          exact hstep (i + 1) (by omega)
      · have e1 : d' (m - 1 - 1) = d (m - 1) := by
          simp only [d']
          rw [if_neg (by omega)]
          congr 1
          omega
        have e0 : d' 0 = d 0 := by simp [d']
        rw [e1, e0]
        exact hlast
    · refine ⟨3, by norm_num, le_refl 3, OMA.P_ch3.cyc_of_seq G 3 (by norm_num) d
        (fun i j hi hj e => hinj i j (by omega) (by omega) e) (fun i hi => hstep i (by omega)) ?_⟩
      simpa using h

theorem OMA.P_ch3.exists_cyc {V : Type} [Fintype V] (G : Digraph V) (hl : ∀ v, ¬ G.Adj v v)
    (f : V → V) (hf : ∀ v, G.Adj v (f v)) (v0 : V) :
    ∃ m, 2 ≤ m ∧ ∃ d : ℕ → V, (∀ i j, i < m → j < m → d i = d j → i = j) ∧
      (∀ i, i + 1 < m → G.Adj (d i) (d (i + 1))) ∧ G.Adj (d (m - 1)) (d 0) := by
  classical
  have hex : ∃ j, ∃ i < j, f^[i] v0 = f^[j] v0 := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) => f^[i.val] v0) (by simp)
    have hv : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨b.val, a.val, h, he⟩
    · exact ⟨a.val, b.val, h, he.symm⟩
  obtain ⟨i, hij, hijeq⟩ := Nat.find_spec hex
  have hmin : ∀ a b, a < b → b < Nat.find hex → f^[a] v0 ≠ f^[b] v0 :=
    fun a b hab hb e => Nat.find_min hex hb ⟨a, hab, e⟩
  refine ⟨Nat.find hex - i, ?_, fun t => f^[i + t] v0, ?_, ?_, ?_⟩
  · by_contra hc
    have hj : i.succ = Nat.find hex := by omega
    have h1 := hf (f^[i] v0)
    rw [← Function.iterate_succ_apply' f i v0, hj, ← hijeq] at h1
    exact hl _ h1
  · intro a b ha hb e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmin (i + a) (i + b) (by omega) (by omega) e
    · exact hmin (i + b) (i + a) (by omega) (by omega) e.symm
  · intro t ht
    show G.Adj (f^[i + t] v0) (f^[i + (t + 1)] v0)
    rw [show i + (t + 1) = (i + t).succ by omega, Function.iterate_succ_apply']
    exact hf _
  · show G.Adj (f^[i + (Nat.find hex - i - 1)] v0) (f^[i + 0] v0)
    have hj' : (i + (Nat.find hex - i - 1)).succ = Nat.find hex := by omega
    have e : f^[Nat.find hex] v0 = f (f^[i + (Nat.find hex - i - 1)] v0) := by
      rw [← Function.iterate_succ_apply' f (i + (Nat.find hex - i - 1)) v0, hj']
    rw [Nat.add_zero, hijeq, e]
    exact hf _

theorem OMA.R_opg_caccetta_haggkvist_conjecture_R3.H1_holds :
    OMA.R_opg_caccetta_haggkvist_conjecture_R3.H1 := by
  intro V _ _ G _ r hr hl hd htot
  classical
  obtain ⟨n, hndef⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hndef ▸ Fintype.card_pos
  rw [hndef]
  -- every outdegree is at most `n - 1`
  have hout : ∀ v, outdegree G v ≤ n - 1 := by
    intro v
    have hsub : (Finset.univ.filter (fun w => G.Adj v w)) ⊆ Finset.univ.erase v := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.2 ⟨fun h => hl v (h ▸ hw), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hndef] at this
    exact this
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hrn : r < n := by have := hd v0; have := hout v0; omega
  by_cases hp : ∃ u v, G.Adj u v ∧ G.Adj v u
  · obtain ⟨u, v, huv, hvu⟩ := hp
    clear htot
    have hne : u ≠ v := fun h => hl u (h ▸ huv)
    refine ⟨2, ?_, le_refl 2, ![u, v], ?_, ?_⟩
    · have hrq : (0 : ℚ) < r := by exact_mod_cast hr
      have h1 : (1 : ℚ) < (n : ℚ) / r := by
        rw [one_lt_div hrq]; exact_mod_cast hrn
      have := (Nat.lt_ceil (a := (n : ℚ) / r) (n := 1)).2 (by exact_mod_cast h1)
      omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i
      have r0 : finRotate 2 0 = 1 := by decide
      have r1 : finRotate 2 1 = 0 := by decide
      fin_cases i
      · simp only [Fin.zero_eta, r0]; simpa using huv
      · simp only [Fin.mk_one, r1]; simpa using hvu
  · push_neg at hp
    have hno := hp
    have h2r : 2 * r < n := by
      by_contra hn
      push_neg at hn
      let A := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => G.Adj p.1 p.2)
      have hA : A.card = ∑ u, outdegree G u := by
        simp only [A, outdegree, Finset.card_filter, Finset.sum_product]
      have hAr : n * r ≤ A.card := by
        rw [hA]
        have := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset V)) => hd u)
        simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, hndef] using this
      let B := A.image Prod.swap
      have hB : B.card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro p hpA hpB
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hpB
        simp only [A, Finset.mem_filter] at hpA hq
        have : p.2 = q.1 ∧ p.1 = q.2 := by rw [← hqp]; exact ⟨rfl, rfl⟩
        exact hno p.1 p.2 hpA.2 (by rw [this.1, this.2]; exact hq.2)
      have hsub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
        intro p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · simp only [A, Finset.mem_filter] at hp
          exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h => hl p.1 (h ▸ hp.2)⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
          simp only [A, Finset.mem_filter] at hq
          exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
            fun h => by
              have h' : q.2 = q.1 := by simpa using h
              have h2 := hq.2
              rw [h'] at h2
              exact hl _ h2⟩
      have hc0 := Finset.card_le_card hsub
      have hc : A.card + A.card ≤ n * n - n := by
        rw [Finset.card_union_of_disjoint hdisj, hB, Finset.offDiag_card, Finset.card_univ,
          hndef] at hc0
        exact hc0
      have hsq : n * n ≤ 2 * (n * r) := by
        have := Nat.mul_le_mul_left n hn
        calc n * n ≤ n * (2 * r) := this
          _ = 2 * (n * r) := by ring
      have hle : n ≤ n * n := Nat.le_mul_self n
      have hAr' : ((n : ℤ) * r) ≤ (A.card : ℤ) := by exact_mod_cast hAr
      have hsq' : ((n : ℤ) * n) ≤ 2 * ((n : ℤ) * r) := by exact_mod_cast hsq
      have hc' : (A.card : ℤ) + A.card ≤ (n : ℤ) * n - n := by
        have := hc
        zify [hle] at this
        exact this
      have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
      linarith
    have hex : ∀ v, ∃ w, G.Adj v w := by
      intro v
      have hpos : 0 < outdegree G v := by have := hd v; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
      exact ⟨w, (Finset.mem_filter.1 hw).2⟩
    choose f hf using hex
    obtain ⟨m, hm, d, hinj, hstep, hlast⟩ := OMA.P_ch3.exists_cyc G hl f hf v0
    obtain ⟨m', hm2, hm3, hc⟩ := OMA.P_ch3.short G htot m hm d hinj hstep hlast
    refine ⟨m', ?_, hc⟩
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    have h2 : (2 : ℚ) < (n : ℚ) / r := by
      rw [lt_div_iff₀ hrq]
      exact_mod_cast h2r
    have := (Nat.lt_ceil (a := (n : ℚ) / r) (n := 2)).2 (by exact_mod_cast h2)
    omega
