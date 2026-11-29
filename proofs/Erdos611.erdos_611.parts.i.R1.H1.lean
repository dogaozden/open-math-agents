import OMAReductions.R_Erdos611_erdos_611_parts_i_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos611_erdos_611_parts_i_R1.H1 := by
  intro h c hc ε hε
  set k : ℕ := ⌈1 / c⌉₊ with hkdef
  set m : ℕ := ⌈1 / ε⌉₊ with hmdef
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    rw [hkdef]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    rw [hmdef]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hkc : 1 ≤ (k : ℝ) * c := by
    have : 1 / c ≤ (k : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc] at this; linarith
  have hme : 1 ≤ (m : ℝ) * ε := by
    have : 1 / ε ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at this; linarith
  obtain ⟨N, hN⟩ := h k m hk1 hm1
  rw [eventually_atTop]
  refine ⟨N, fun n hn G hG => ?_⟩
  classical
  -- explicit maximal cliques are `Maximal` cliques
  have hmax : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) →
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S := by
    intro S hS hw
    refine ⟨fun u hu v hv huv => hS u hu v hv huv, fun T hT hST => ?_⟩
    intro w hwT
    by_contra hwS
    obtain ⟨u, huS, hnadj⟩ := hw w hwS
    have hne : w ≠ u := fun e => hwS (e ▸ huS)
    exact hnadj (hT hwT (hST huS) hne)
  have hcond : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ k * S.card := by
    intro S hS hw
    have hsz : c * (n : ℝ) ≤ (S.card : ℝ) := hG _ ⟨S, hmax S hS hw, rfl⟩
    have : (n : ℝ) ≤ (k : ℝ) * S.card := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  obtain ⟨T, hTm, hTS⟩ := hN n hn G hcond
  have htr : G.IsCliqueTransversal T := by
    intro s hs
    obtain ⟨hsmax, hs2⟩ := hs
    have hpair : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v :=
      fun u hu v hv huv => hsmax.1 hu hv huv
    have hw : ∀ w : Fin n, w ∉ s → ∃ u ∈ s, ¬ G.Adj w u := by
      intro w hws
      by_contra hall
      push_neg at hall
      have hcl : G.IsClique ((insert w s : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hall y hy
        · exact (hall x hx).symm
        · exact hsmax.1 hx hy hxy
      have := hsmax.2 hcl (Finset.subset_insert w s)
      exact hws (this (Finset.mem_insert_self w s))
    obtain ⟨v, hv⟩ := hTS s hs2 hpair hw
    rw [Finset.mem_inter] at hv
    exact ⟨v, hv.2, hv.1⟩
  have hle : G.cliqueTransversalNumber ≤ T.card := Nat.sInf_le ⟨T, htr, rfl⟩
  have hTm' : (m : ℝ) * T.card ≤ n := by exact_mod_cast hTm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  calc (G.cliqueTransversalNumber : ℝ) ≤ T.card := by exact_mod_cast hle
    _ ≤ ε * n := by
      have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      nlinarith
