import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := by
  intro h k hk
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h k hk N
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnk : k + 2 ≤ n := le_of_max_le_right hn
  refine ⟨n, hnN, by omega, Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hC0 : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have himg : (Finset.Ico (Nat.count Nat.Prime a) (Nat.count Nat.Prime (b + 1))).image
      (Nat.nth Nat.Prime) = (n.choose k).primeFactors := by
    ext r
    simp only [Finset.mem_image, Finset.mem_Ico, Nat.mem_primeFactors]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hp := Nat.nth_mem_of_infinite hinf i
      have h3 := (Nat.lt_nth_iff_count_lt hinf).1 hi2
      refine ⟨hp, (hab _ hp).2 ⟨(Nat.count_le_iff_le_nth hinf).1 hi1, by omega⟩, hC0⟩
    · rintro ⟨hp, hd, -⟩
      obtain ⟨h1, h2⟩ := (hab r hp).1 hd
      exact ⟨Nat.count Nat.Prime r,
        ⟨Nat.count_monotone _ h1, Nat.count_strict_mono hp (by omega)⟩, Nat.nth_count hp⟩
  have key := Finset.prod_image (s := Finset.Ico (Nat.count Nat.Prime a)
      (Nat.count Nat.Prime (b + 1))) (g := Nat.nth Nat.Prime) (f := fun x => x)
      (by intro x _ y _ hxy; exact Nat.nth_injective hinf hxy)
  rw [himg, Nat.prod_primeFactors_of_squarefree hsq] at key
  exact key
