import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1
import Mathlib

open Filter

namespace OMAD812

lemma stepA (m n : ℕ) (hG : ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) :
    ∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = color := by
  intro c
  obtain ⟨S, hS, hcl | hin⟩ := hG (SimpleGraph.fromRel (fun u v => c {u, v} = true))
  · refine ⟨S, hS, true, fun e he he2 => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hadj := hcl u (he (by simp)) v (he (by simp)) huv
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h
    · rw [Finset.pair_comm]; exact h
  · refine ⟨S, hS, false, fun e he he2 => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hadj := hin u (he (by simp)) v (he (by simp)) huv
    rw [SimpleGraph.fromRel_adj] at hadj
    cases hc : c {u, v}
    · rfl
    · exact absurd ⟨huv, Or.inl hc⟩ hadj

lemma stepB (M n : ℕ) (H : SimpleGraph (Fin M))
    (hH : ∀ T : Finset (Fin M), T.card = n + 1 →
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ H.Adj u v) ∧ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ H.Adj u v)) :
    ¬ ∀ c : Finset (Fin M) → Bool, ∃ S : Finset (Fin M), S.card = n + 1 ∧
      ∃ color : Bool, ∀ e : Finset (Fin M), e ⊆ S → e.card = 2 → c e = color := by
  classical
  intro hP
  obtain ⟨S, hS, color, hc⟩ := hP (fun e => decide (∀ x ∈ e, ∀ y ∈ e, x ≠ y → H.Adj x y))
  obtain ⟨⟨u, hu, v, hv, huv, hna⟩, ⟨u', hu', v', hv', huv', ha⟩⟩ := hH S hS
  have hsub : ∀ a b, a ∈ S → b ∈ S → ({a, b} : Finset (Fin M)) ⊆ S := by
    intro a b ha hb x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have h1 : decide (∀ x ∈ ({u, v} : Finset (Fin M)), ∀ y ∈ ({u, v} : Finset (Fin M)),
      x ≠ y → H.Adj x y) = color := hc {u, v} (hsub u v hu hv) (Finset.card_pair huv)
  have h2 : decide (∀ x ∈ ({u', v'} : Finset (Fin M)), ∀ y ∈ ({u', v'} : Finset (Fin M)),
      x ≠ y → H.Adj x y) = color := hc {u', v'} (hsub u' v' hu' hv') (Finset.card_pair huv')
  have t1 : decide (∀ x ∈ ({u, v} : Finset (Fin M)), ∀ y ∈ ({u, v} : Finset (Fin M)),
      x ≠ y → H.Adj x y) = false := by
    rw [decide_eq_false_iff_not]
    intro hall
    exact hna (hall u (by simp) v (by simp) huv)
  have t2 : decide (∀ x ∈ ({u', v'} : Finset (Fin M)), ∀ y ∈ ({u', v'} : Finset (Fin M)),
      x ≠ y → H.Adj x y) = true := by
    rw [decide_eq_true_iff]
    intro x hx y hy hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ha
    · exact ha.symm
    · exact absurd rfl hxy
  rw [t1] at h1
  rw [t2, ← h1] at h2
  exact absurd h2 (by decide)

end OMAD812

theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_ii_R1.H1 := by
  intro h
  obtain ⟨k, N, hk, hN⟩ := h
  have key : ∀ n, N ≤ n →
      k * Combinatorics.hypergraphRamsey 2 n + n ^ 2 ≤ k * Combinatorics.hypergraphRamsey 2 (n + 1) := by
    intro n hn
    obtain ⟨m, hG, hM⟩ := hN n hn
    have hle : Combinatorics.hypergraphRamsey 2 n ≤ m := by
      unfold Combinatorics.hypergraphRamsey
      exact Nat.sInf_le (OMAD812.stepA m n hG)
    obtain ⟨m', hG', -⟩ := hN (n + 1) (by omega)
    have hne : { m | ∀ (c : Finset (Fin m) → Bool), ∃ (S : Finset (Fin m)), S.card = n + 1 ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color }.Nonempty :=
      ⟨m', OMAD812.stepA m' (n + 1) hG'⟩
    have hmem := Nat.sInf_mem hne
    have hge : k * m + n ^ 2 ≤ k * Combinatorics.hypergraphRamsey 2 (n + 1) := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨H, hH⟩ := hM _ hlt
      exact OMAD812.stepB _ n H hH hmem
    have := Nat.mul_le_mul_left k hle
    omega
  apply Asymptotics.IsBigO.of_bound (k : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hkey := key n hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkey' : (k : ℝ) * Combinatorics.hypergraphRamsey 2 n + (n : ℝ) ^ 2 ≤
      (k : ℝ) * Combinatorics.hypergraphRamsey 2 (n + 1) := by exact_mod_cast hkey
  have hdiff : (n : ℝ) ^ 2 ≤ (k : ℝ) * ((Combinatorics.hypergraphRamsey 2 (n + 1) : ℝ) -
      (Combinatorics.hypergraphRamsey 2 n : ℝ)) := by nlinarith
  have hnn : (0 : ℝ) ≤ (Combinatorics.hypergraphRamsey 2 (n + 1) : ℝ) -
      (Combinatorics.hypergraphRamsey 2 n : ℝ) := by
    by_contra hneg
    push_neg at hneg
    have : (k : ℝ) * ((Combinatorics.hypergraphRamsey 2 (n + 1) : ℝ) -
      (Combinatorics.hypergraphRamsey 2 n : ℝ)) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    nlinarith [sq_nonneg (n : ℝ)]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  exact hdiff
