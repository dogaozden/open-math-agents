import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R2
import Mathlib

open Filter

theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R2.H1 := by
  rintro ⟨m, hm, hfreq⟩
  set S := {n : ℕ | Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n |>.Nonempty} with hS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hIio : ∀ N : ℕ, (Set.Iio N).ncard = N := by
    intro N
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hpd : ∀ N : ℕ, S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]
  have hfr : ∃ᶠ N in atTop, 1 / (m : ℝ) ≤ S.partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hN1, hle⟩ := hfreq N₀
    refine ⟨N, hN, ?_⟩
    rw [hpd]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
    have hleR : (N : ℝ) ≤ m * ((S ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hle
    rw [div_le_div_iff₀ hmR hNR]
    linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => S.partialDensity Set.univ N) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun N => Set.partialDensity_le_one S Set.univ N)⟩
  have h := Filter.le_limsup_of_frequently_le hfr hbdd
  have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  unfold Set.upperDensity
  linarith
