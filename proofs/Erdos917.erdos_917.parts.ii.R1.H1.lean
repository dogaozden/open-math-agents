import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1
import Mathlib

open Filter Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R1.H1 := by
  rintro ⟨hup, hlow⟩
  have hcol : ∀ (n c : ℕ) (G : SimpleGraph (Fin n)),
      (∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ↔ G.Colorable c := by
    intro n c G
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u v huv)⟩
    · rintro ⟨C⟩
      exact ⟨C, fun u v huv => C.valid huv⟩
  have hE : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card = 2 * G.edgeSet.ncard := by
    intro n G
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  have hfin : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.chromaticNumber ≠ ⊤ := by
    intro n G
    exact SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  -- 6-critical graphs satisfy the coloring conditions
  have hcrit_to : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Erdos917.IsKCritical G 6 →
      (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
      (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
      (∀ u v : Fin n, G.Adj u v →
        ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) := by
    rintro n G ⟨⟨hχ, -⟩, hedge⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol]
      intro h5
      have := SimpleGraph.chromaticNumber_le_iff_colorable.2 h5
      rw [hχ] at this
      norm_num at this
    · rw [hcol]
      exact SimpleGraph.chromaticNumber_le_iff_colorable.1 (le_of_eq hχ)
    · intro u v huv
      have hlt := hedge s(u, v) ((SimpleGraph.mem_edgeSet G).2 huv)
      unfold SimpleGraph.IsCriticalEdge SimpleGraph.IsCriticalEdges at hlt
      rw [hχ] at hlt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hfin (G.deleteEdges {s(u, v)}))
      rw [← hm] at hlt
      have hm5 : m ≤ 5 := by
        have : (m : ℕ∞) < ((6 : ℕ) : ℕ∞) := by exact_mod_cast hlt
        have := ENat.coe_lt_coe.1 this
        omega
      have h5 : (G.deleteEdges {s(u, v)}).Colorable 5 :=
        SimpleGraph.chromaticNumber_le_iff_colorable.1 (by rw [← hm]; exact_mod_cast hm5)
      obtain ⟨C⟩ := h5
      refine ⟨C, fun x y hxy hne => C.valid ?_⟩
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxy, by simpa using hne⟩
  -- graphs with the coloring conditions and no isolated vertices are 6-critical
  have hcrit_of : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) →
      (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
      (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
      (∀ u v : Fin n, G.Adj u v →
        ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) →
      Erdos917.IsKCritical G 6 := by
    intro n G hiso hn5 h6 hed
    rw [hcol] at hn5 h6
    have hχ : G.chromaticNumber = 6 := by
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hfin G)
      have h1 : m ≤ 6 := by
        have := SimpleGraph.chromaticNumber_le_iff_colorable.2 h6
        rw [← hm] at this
        exact_mod_cast this
      have h2 : ¬ m ≤ 5 := by
        intro h
        apply hn5
        apply SimpleGraph.chromaticNumber_le_iff_colorable.1
        rw [← hm]
        exact_mod_cast h
      rw [← hm]
      have : m = 6 := by omega
      rw [this]
      rfl
    have h5lt : ∀ H : SimpleGraph (Fin n), H.Colorable 5 → H.chromaticNumber < 6 := by
      intro H hH
      have := SimpleGraph.chromaticNumber_le_iff_colorable.2 hH
      exact lt_of_le_of_lt this (by norm_num)
    refine ⟨⟨hχ, fun v => ?_⟩, fun e he => ?_⟩
    · unfold SimpleGraph.Subgraph.IsCriticalVertex SimpleGraph.Subgraph.IsCriticalVerts
      obtain ⟨w, hvw⟩ := hiso v
      obtain ⟨f, hf⟩ := hed v w hvw
      have hdel : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable 5 := by
        refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) ?_⟩
        intro x y hxy
        rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj] at hxy
        obtain ⟨-, hxv, -, hyv, hadj⟩ := hxy
        rw [SimpleGraph.Subgraph.top_adj] at hadj
        refine hf x.1 y.1 hadj ?_
        rw [Ne, Sym2.eq_iff]
        simp only [Set.mem_singleton_iff] at hxv hyv
        rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact hxv h
        · exact hyv h
      have htop : ¬ (⊤ : G.Subgraph).coe.Colorable 5 := by
        rintro ⟨C⟩
        apply hn5
        refine ⟨SimpleGraph.Coloring.mk (fun x => C ⟨x, trivial⟩) ?_⟩
        intro x y hxy
        apply C.valid
        rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.top_adj]
        exact hxy
      have h1 := SimpleGraph.chromaticNumber_le_iff_colorable.2 hdel
      have h2 : ¬ (⊤ : G.Subgraph).coe.chromaticNumber ≤ 5 := fun h =>
        htop (SimpleGraph.chromaticNumber_le_iff_colorable.1 h)
      push_neg at h2
      exact lt_of_le_of_lt h1 h2
    · unfold SimpleGraph.IsCriticalEdge SimpleGraph.IsCriticalEdges
      rw [hχ]
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨f, hf⟩ := hed u v he
        apply h5lt
        refine ⟨SimpleGraph.Coloring.mk f ?_⟩
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj] at hxy
        exact hf x y hxy.1 (by simpa using hxy.2)
  -- bounds on f 6 n
  have hbd : ∀ n : ℕ, BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = m} := by
    intro n
    refine ⟨n ^ 2, ?_⟩
    rintro m ⟨G, -, rfl⟩
    have h := hE n G
    have hc : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card ≤ n ^ 2 := by
      calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    omega
  have hbounds : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N,
      4 * m * Erdos917.f 6 n ≤ (m + 4) * n ^ 2 ∧ m * n ^ 2 ≤ 4 * m * Erdos917.f 6 n + 4 * n ^ 2 := by
    intro m hm
    obtain ⟨N₁, h1⟩ := hup m hm
    obtain ⟨N₂, h2⟩ := hlow m hm
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      unfold Erdos917.f
      by_cases hne : ({m : ℕ | ∃ G : SimpleGraph (Fin n),
          Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = m}).Nonempty
      · have : sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
            Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = m} ∈ {m : ℕ | ∃ G : SimpleGraph (Fin n),
            Erdos917.IsKCritical G 6 ∧ G.edgeSet.ncard = m} := Nat.sSup_mem hne (hbd n)
        obtain ⟨G, hG, hGe⟩ := this
        rw [← hGe]
        obtain ⟨a, b, c⟩ := hcrit_to n G hG
        have := h1 n hn1 G a b c
        rw [hE] at this
        nlinarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, csSup_empty]
        simp
    · have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨G, hiso, a, b, c, hineq⟩ := h2 n hn2
      have hG := hcrit_of n G hiso a b c
      have hle : G.edgeSet.ncard ≤ Erdos917.f 6 n := le_csSup (hbd n) ⟨G, hG, rfl⟩
      rw [hE] at hineq
      nlinarith
  unfold Asymptotics.IsEquivalent
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have hεm : 4 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨N, hN⟩ := hbounds m hm1
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hA, hB⟩ := hN n hn
  have hA' : (4:ℝ) * m * (Erdos917.f 6 n : ℝ) ≤ (m + 4) * (n:ℝ) ^ 2 := by exact_mod_cast hA
  have hB' : (m:ℝ) * (n:ℝ) ^ 2 ≤ 4 * m * (Erdos917.f 6 n : ℝ) + 4 * (n:ℝ) ^ 2 := by exact_mod_cast hB
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 2 / 4), abs_le]
  generalize (Erdos917.f 6 n : ℝ) = F at hA' hB' ⊢
  have hn0 : (0:ℝ) ≤ (n:ℝ) ^ 2 := by positivity
  have hk := mul_le_mul_of_nonneg_right hεm.le hn0
  constructor
  · have h1 : (m:ℝ) * (-(ε * ((n:ℝ) ^ 2 / 4))) ≤ m * (F - (n:ℝ) ^ 2 / 4) := by nlinarith
    exact le_of_mul_le_mul_left h1 hm0
  · have h1 : (m:ℝ) * (F - (n:ℝ) ^ 2 / 4) ≤ m * (ε * ((n:ℝ) ^ 2 / 4)) := by nlinarith
    exact le_of_mul_le_mul_left h1 hm0
