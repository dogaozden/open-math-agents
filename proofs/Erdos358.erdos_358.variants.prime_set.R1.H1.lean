import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_R1
import Mathlib

open Filter

namespace OMAD358

noncomputable abbrev P (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 m, Nat.nth Nat.Prime i

lemma P_split (a b : ℕ) (h : a ≤ b) :
    P b = P a + ∑ i ∈ Finset.Icc (a + 1) b, Nat.nth Nat.Prime i := by
  unfold P
  rw [show Finset.Icc (a + 1) b = Finset.Ioc a b by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega,
    show Finset.Icc 1 b = Finset.Ioc 0 b by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega,
    show Finset.Icc 1 a = Finset.Ioc 0 a by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) h]

lemma mem_rep (n a b : ℕ) (hn : 1 ≤ n) (h : P a + n = P b) :
    (a + 1, b) ∈ Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n := by
  have hab : a < b := by
    by_contra hba
    push_neg at hba
    have := P_split b a hba
    omega
  have hsplit := P_split a b hab.le
  show 0 < a + 1 ∧ 0 < b ∧ n = ∑ i ∈ Finset.Icc (a + 1) b, Nat.nth Nat.Prime i
  exact ⟨by omega, by omega, by omega⟩

lemma rep_finite (n : ℕ) (hn : 1 ≤ n) :
    (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n).Finite := by
  apply ((Set.finite_Icc 0 n).prod (Set.finite_Icc 0 n)).subset
  rintro ⟨u, v⟩ hx
  change 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Finset.Icc u v, Nat.nth Nat.Prime i at hx
  obtain ⟨hu, hv, hsum⟩ := hx
  by_cases huv : u ≤ v
  · have hvmem : v ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨huv, le_rfl⟩
    have h1 : Nat.nth Nat.Prime v ≤ ∑ i ∈ Finset.Icc u v, Nat.nth Nat.Prime i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hvmem
    have h2 : v ≤ Nat.nth Nat.Prime v := (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le v
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hsum
    omega

lemma f_ge (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ) (hs : ∀ a ∈ s, ∃ b, P a + n = P b) :
    s.card ≤ Erdos358.f (Nat.nth Nat.Prime) n := by
  unfold Erdos358.f
  change _ ≤ (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n).ncard
  have hsub : (↑(s.image (· + 1)) : Set ℕ) ⊆
      Prod.fst '' Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n := by
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hs a ha
    exact ⟨(a + 1, b), mem_rep n a b hn hb, rfl⟩
  have h1 := Set.ncard_le_ncard hsub ((rep_finite n hn).image _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_left_injective 1)] at h1
  exact h1.trans (Set.ncard_image_le (rep_finite n hn))

end OMAD358

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_R1.H1 := by
  intro h
  rw [ENat.eq_top_iff_forall_ge]
  intro k
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn1, s, hscard, hs⟩ :=
    h (k + (∑ m ∈ Finset.range N, Erdos358.f (Nat.nth Nat.Prime) m) + 1)
  have hf := OMAD358.f_ge n hn1 s hs
  rw [hscard] at hf
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have := Finset.single_le_sum (f := fun m => Erdos358.f (Nat.nth Nat.Prime) m)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    try simp only at this
    omega
  · show ((k : ℕ) : ℕ∞) ≤ (Erdos358.f (Nat.nth Nat.Prime) n : ℕ∞)
    exact_mod_cast (show k ≤ Erdos358.f (Nat.nth Nat.Prime) n by omega)
