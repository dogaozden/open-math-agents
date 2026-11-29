import OMAReductions.R_Erdos770_erdos_770_parts_i_R1
import Mathlib

open Filter

namespace OMAR770

def G (n m : ℕ) : ℕ := ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id

lemma mod_iff (q i n : ℕ) (hq : 2 ≤ q) (hi : 1 ≤ i) : q ∣ i ^ n - 1 ↔ i ^ n % q = 1 := by
  have h1 : 1 ≤ i ^ n := Nat.one_le_pow _ _ hi
  rw [← Nat.modEq_iff_dvd' h1]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (by omega : 1 < q)]
  exact eq_comm

lemma dvd_G_iff (n m q : ℕ) : q ∣ G n m ↔ ∀ i, 2 ≤ i → i ≤ m → q ∣ i ^ n - 1 := by
  rw [G, Finset.dvd_gcd_iff, Finset.forall_mem_image]
  simp only [Finset.mem_Icc, id]
  exact ⟨fun h i h1 h2 => h ⟨h1, h2⟩, fun h i hi => h i hi.1 hi.2⟩

lemma no_small (n m q : ℕ) (hn : 1 ≤ n) (hq : q.Prime) (hqm : q ≤ m) : ¬ q ∣ G n m := by
  intro hd
  have h1 := (dvd_G_iff n m q).1 hd q hq.two_le hqm
  have h2 : q ∣ q ^ n := dvd_pow_self q (by omega)
  have h3 : q ∣ q ^ n - (q ^ n - 1) := Nat.dvd_sub h2 h1
  have h4 : q ^ n - (q ^ n - 1) = 1 := by have := Nat.one_le_pow n q hq.pos; omega
  rw [h4] at h3
  exact hq.one_lt.ne' (Nat.dvd_one.1 h3)

lemma G_eq_one_iff (n m : ℕ) (hn : 1 ≤ n) :
    G n m = 1 ↔ ∀ q : ℕ, q.Prime → m < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ m ∧ i ^ n % q ≠ 1 := by
  constructor
  · intro hG q hq hmq
    by_contra hall
    push_neg at hall
    have : q ∣ G n m := (dvd_G_iff n m q).2
      (fun i h1 h2 => (mod_iff q i n hq.two_le (by omega)).2 (hall i h1 h2))
    rw [hG] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  · intro h
    by_contra hG
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hG
    by_cases hqm : q ≤ m
    · exact no_small n m q hn hq hqm hqd
    · push_neg at hqm
      obtain ⟨i, h1, h2, h3⟩ := h q hq hqm
      exact h3 ((mod_iff q i n hq.two_le (by omega)).1 ((dvd_G_iff n m q).1 hqd i h1 h2))

lemma C2_iff (n p : ℕ) (hn : 1 ≤ n) :
    (∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1) ↔ G n (p - 1) ≠ 1 := by
  constructor
  · rintro ⟨q, hq, -, hall⟩ hG
    have : q ∣ G n (p - 1) := (dvd_G_iff n (p - 1) q).2
      (fun i h1 h2 => (mod_iff q i n hq.two_le (by omega)).2 (hall i h1 h2))
    rw [hG] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  · intro hG
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hG
    refine ⟨q, hq, ?_, fun i h1 h2 => (mod_iff q i n hq.two_le (by omega)).1 ((dvd_G_iff n _ q).1 hqd i h1 h2)⟩
    by_contra hlt
    push_neg at hlt
    exact no_small n (p - 1) q hn hq (by omega) hqd

lemma G_mono (n m m' : ℕ) (h : m ≤ m') : G n m' ∣ G n m :=
  Finset.gcd_mono (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl h))

lemma G_zero (m : ℕ) : G 0 m ≠ 1 := by
  have : G 0 m = 0 := by
    rw [G, Finset.gcd_eq_zero_iff]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp
  omega

lemma h_eq_iff (n p : ℕ) (hp3 : 3 ≤ p) :
    Erdos770.h n = (p : ℕ∞) ↔ G n p = 1 ∧ (p = 3 ∨ G n (p - 1) ≠ 1) := by
  set T := {m : ℕ∞ | 2 < m ∧ ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}
    with hTdef
  have hT : ∀ m : ℕ, (m : ℕ∞) ∈ T ↔ 2 < m ∧ G n m = 1 := by
    intro m
    simp only [hTdef, Set.mem_setOf_eq, ENat.toNat_coe, G]
    norm_cast
  have hh : Erdos770.h n = sInf T := rfl
  constructor
  · intro hnp
    have hne : T.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hh, hem, sInf_empty] at hnp
      exact ENat.top_ne_coe p hnp
    have hmem := csInf_mem hne
    rw [← hh, hnp, hT] at hmem
    refine ⟨hmem.2, ?_⟩
    by_cases hp' : p = 3
    · exact Or.inl hp'
    right
    intro hG
    have hin : ((p - 1 : ℕ) : ℕ∞) ∈ T := (hT _).2 ⟨by omega, hG⟩
    have hle := csInf_le (OrderBot.bddBelow T) hin
    rw [← hh, hnp] at hle
    have := ENat.coe_le_coe.1 hle
    omega
  · rintro ⟨h1, h2⟩
    rw [hh]
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow T) ((hT p).2 ⟨by omega, h1⟩)
    · refine le_csInf ⟨(p : ℕ∞), (hT p).2 ⟨by omega, h1⟩⟩ ?_
      intro m hm
      induction m using ENat.recTopCoe with
      | top => exact le_top
      | coe m =>
        rw [hT] at hm
        rw [ENat.coe_le_coe]
        by_contra hlt
        push_neg at hlt
        rcases h2 with h3 | h2
        · omega
        · apply h2
          have := G_mono n m (p - 1) (by omega)
          rw [hm.2] at this
          exact Nat.dvd_one.1 this

end OMAR770

open OMAR770 in
theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R1.H1 := by
  intro hcore p hp
  classical
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨0, ?_⟩
    have hemp : {n | Erdos770.h n = ((2 : ℕ) : ℕ∞)} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hn
      set T := {m : ℕ∞ | 2 < m ∧ ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}
      have hh : Erdos770.h n = sInf T := rfl
      by_cases hne : T.Nonempty
      · have hmem := csInf_mem hne
        rw [← hh, hn] at hmem
        exact lt_irrefl _ hmem.1
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hh, hne, sInf_empty] at hn
        exact ENat.top_ne_coe 2 hn
    rw [hemp]
    unfold Set.HasDensity
    have h0 : ∀ b : ℕ, Set.partialDensity (∅ : Set ℕ) Set.univ b = 0 := by
      intro b; simp [Set.partialDensity]
    simp_rw [h0]
    exact tendsto_const_nhds
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- membership characterization
  have key : ∀ n : ℕ, Erdos770.h n = (p : ℕ∞) ↔ (1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)) := by
    intro n
    rw [h_eq_iff n p hp3]
    by_cases hn : 1 ≤ n
    · rw [G_eq_one_iff n p hn, C2_iff n p hn]
      simp [hn]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp only [show ¬ (1 ≤ 0) by omega, false_and, iff_false, not_and]
      intro h1
      exact absurd h1 (G_zero p)
  set c : ℕ → ℕ := fun N => ((Finset.range N).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)).card
    with hcdef
  have hpd : ∀ N : ℕ, Set.partialDensity {n | Erdos770.h n = (p : ℕ∞)} Set.univ N = (c N : ℝ) / N := by
    intro N
    unfold Set.partialDensity
    have h1 : ({n | Erdos770.h n = (p : ℕ∞)} ∩ Set.univ) ∩ Set.Iio N =
        ↑((Finset.range N).filter fun n => 1 ≤ n ∧
          (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
          (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, and_true, Set.mem_Iio,
        Finset.coe_filter, Finset.mem_range, key]
      tauto
    have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by
      rw [Set.univ_inter, Finset.coe_range]
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  have hcs : CauchySeq (fun N : ℕ => (c N : ℝ) / N) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by exact_mod_cast hkpos
    obtain ⟨N₀, hN₀⟩ := hcore p hp hp3 k hk1
    refine ⟨max N₀ 1, fun M hM => ?_⟩
    have hb := hN₀ M (max N₀ 1) (le_trans (le_max_left _ _) hM) (le_max_left _ _)
    dsimp only at hb
    obtain ⟨hb1, hb2⟩ := hb
    set N := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hM1 : 1 ≤ M := le_trans hN1 hM
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have e1 : (k : ℝ) * c M * N ≤ k * c N * M + M * N := by exact_mod_cast hb1
    have e2 : (k : ℝ) * c N * M ≤ k * c M * N + M * N := by exact_mod_cast hb2
    rw [Real.dist_eq, abs_lt]
    have hke : 2 < (k : ℝ) * ε := by rw [div_lt_iff₀ hε] at hk; linarith
    have hMN : (0 : ℝ) < (M : ℝ) * N := mul_pos hMR hNR
    have hdiff : (c M : ℝ) / M - c N / N = ((c M : ℝ) * N - c N * M) / (M * N) := by
      field_simp
    rw [hdiff]
    have hx1 : (k : ℝ) * ((c M : ℝ) * N - c N * M) ≤ M * N := by linarith
    have hx2 : (k : ℝ) * ((c N : ℝ) * M - c M * N) ≤ M * N := by linarith
    have hkMN := mul_lt_mul_of_pos_right hke hMN
    constructor
    · rw [lt_div_iff₀ hMN]
      nlinarith
    · rw [div_lt_iff₀ hMN]
      nlinarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨a, ?_⟩
  unfold Set.HasDensity
  simp_rw [hpd]
  exact ha
