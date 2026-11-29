import OMAReductions.R_Erdos418_erdos_418_variants_density_R1
import Mathlib

open Filter

namespace OMAD418

lemma totient_add_div_le (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
    Nat.totient n + n / p ≤ n := by
  classical
  have hp0 : 0 < p := hp.pos
  set A := (Finset.range n).filter (fun a => n.Coprime a) with hA
  set B := (Finset.range (n / p)).image (fun i => i * p) with hB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [hA, Finset.mem_filter] at hxA
    rw [hB, Finset.mem_image] at hxB
    obtain ⟨i, -, rfl⟩ := hxB
    have h1 : p ∣ Nat.gcd n (i * p) := Nat.dvd_gcd hpn (dvd_mul_left p i)
    rw [hxA.2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hsub : A ∪ B ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hi ⊢
      have : (i + 1) * p ≤ n / p * p := Nat.mul_le_mul_right _ hi
      have h2 : n / p * p ≤ n := Nat.div_mul_le_self n p
      nlinarith
  have hBcard : B.card = n / p := by
    rw [hB, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hp0 h)]
    simp
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hBcard, Finset.card_range] at this
  rw [Nat.totient_eq_card_coprime]
  exact this

lemma cototient_bound (n k : ℕ) (hk : 2 ≤ k) (h : n - Nat.totient n = k) : n ≤ k * k := by
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h' | h'
    · interval_cases n <;> simp at h <;> omega
    · exact h'
  have hnp : ¬ n.Prime := by
    intro hpr
    rw [Nat.totient_prime hpr] at h
    omega
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hcount := totient_add_div_le n p hp hpn
  have hle : p ≤ n / p := by
    rw [Nat.le_div_iff_mul_le hp.pos]; nlinarith
  have hkd : n / p ≤ k := by omega
  have hn : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  calc n = p * (n / p) := hn
    _ ≤ (n / p) * (n / p) := Nat.mul_le_mul_right _ hle
    _ ≤ k * k := Nat.mul_le_mul hkd hkd

end OMAD418

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_density_R1.H1 := by
  classical
  intro h
  obtain ⟨c, N₀, hc, hN⟩ := h
  set S : Set ℕ := { (n - n.totient : ℕ) | n }ᶜ with hS
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have key : ∀ N : ℕ, max N₀ 1 ≤ N → (1 / (c : ℝ)) ≤ S.partialDensity Set.univ N := by
    intro N hNle
    have hN0 : N₀ ≤ N := le_of_max_le_left hNle
    have hN1 : 1 ≤ N := le_of_max_le_right hNle
    set F := (Finset.Ico 2 N).filter (fun k => ∀ n ≤ k * k, n - n.totient ≠ k) with hF
    have hbound := hN N hN0
    have hden : (Set.univ ∩ Set.Iio N : Set ℕ).ncard = N := by
      rw [Set.univ_inter, show (Set.Iio N : Set ℕ) = ↑(Finset.range N) by ext; simp,
        Set.ncard_coe_finset, Finset.card_range]
    have hsub : (↑F : Set ℕ) ⊆ (S ∩ Set.univ) ∩ Set.Iio N := by
      intro k hk
      rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨⟨?_, Set.mem_univ _⟩, Set.mem_Iio.mpr hk.1.2⟩
      rw [hS, Set.mem_compl_iff]
      rintro ⟨n, hn⟩
      have hle := OMAD418.cototient_bound n k hk.1.1 hn
      exact hk.2 n hle hn
    have hfin : ((S ∩ Set.univ) ∩ Set.Iio N).Finite :=
      (Set.finite_Iio N).subset Set.inter_subset_right
    have hnum : F.card ≤ ((S ∩ Set.univ) ∩ Set.Iio N).ncard := by
      have := Set.ncard_le_ncard hsub hfin
      rwa [Set.ncard_coe_finset] at this
    unfold Set.partialDensity
    rw [hden]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [div_le_div_iff₀ hc' hNpos, one_mul]
    have h1 : (N : ℝ) ≤ c * F.card := by exact_mod_cast hbound
    have h2 : (F.card : ℝ) ≤ ((S ∩ Set.univ) ∩ Set.Iio N).ncard := by exact_mod_cast hnum
    nlinarith
  have hpos : (0 : ℝ) < 1 / c := by positivity
  refine lt_of_lt_of_le hpos ?_
  unfold Set.lowerDensity
  apply Filter.le_liminf_of_le
  · exact Filter.isCoboundedUnder_ge_of_le atTop (fun b => Set.partialDensity_le_one S Set.univ b)
  · exact Filter.eventually_atTop.2 ⟨max N₀ 1, key⟩
