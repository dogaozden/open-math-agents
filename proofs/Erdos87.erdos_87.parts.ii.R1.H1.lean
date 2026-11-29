import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1
import Mathlib

open Filter

namespace OMAD87

lemma general_copy {V : Type} [Fintype V] (G : SimpleGraph V) {m k' : ℕ}
    (C : SimpleGraph (Fin m)) (S : Finset (Fin m)) (hS : S.card = k')
    (hk : Fintype.card V ≤ k') (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C.Adj u v) :
    G.IsContained C := by
  let e := S.orderEmbOfFin hS
  let ι : V → Fin k' := fun v => Fin.castLE hk (Fintype.equivFin V v)
  have hι : Function.Injective ι := (Fin.castLE_injective hk).comp (Fintype.equivFin V).injective
  let f : V → Fin m := fun v => e (ι v)
  have hf : Function.Injective f := e.injective.comp hι
  refine ⟨⟨⟨f, fun {a b} hab => ?_⟩, hf⟩⟩
  exact h _ (S.orderEmbOfFin_mem hS _) _ (S.orderEmbOfFin_mem hS _) (fun he => hab.ne (hf he))

end OMAD87

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R1.H1 := by
  intro h
  obtain ⟨M, K, hM, hk⟩ := h
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨1 / (M : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨K + 1, fun k hkK V _ G hG => ?_⟩
  obtain ⟨m, hRam, hAvoid⟩ := hk k (by omega)
  have hRk : SimpleGraph.diagonalRamsey k ≤ m := by
    unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
    apply Nat.sInf_le
    intro C
    rcases hRam C with ⟨S, hS, hcl⟩ | ⟨T, hT, hin⟩
    · left
      exact OMAD87.general_copy _ C S hS (by simp) hcl
    · right
      exact OMAD87.general_copy _ Cᶜ T hT (by simp)
        (fun u hu v hv huv => (SimpleGraph.compl_adj _ _ _).mpr ⟨huv, hin u hu v hv huv⟩)
  set n := Fintype.card V with hn
  let eV := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm G
  have hcolk : G.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.mp hG.le
  have hncol : ¬ G.Colorable (k - 1) := by
    intro hc
    have := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc
    rw [hG] at this
    norm_cast at this
    omega
  have hcol' : ∃ col : Fin n → Fin k, ∀ u v : Fin n, G'.Adj u v → col u ≠ col v := by
    obtain ⟨c⟩ := hcolk
    exact ⟨fun i => c (eV.symm i), fun u v huv => c.valid huv⟩
  have hncol' : ∀ col : Fin n → Fin (k - 1), ∃ u v : Fin n, G'.Adj u v ∧ col u = col v := by
    intro col
    by_contra hno
    push_neg at hno
    apply hncol
    refine ⟨SimpleGraph.Coloring.mk (fun v => col (eV v)) (fun {a b} hab => ?_)⟩
    have hab' : G'.Adj (eV a) (eV b) := by
      show G.Adj (eV.symm (eV a)) (eV.symm (eV b))
      simpa using hab
    exact hno _ _ hab'
  have hnot : ∀ r' ≤ m / M,
      r' ∉ {N : ℕ | ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ} := by
    intro r' hr' hmem
    have hMr : M * r' ≤ m := by
      have := (Nat.le_div_iff_mul_le hM).mp hr'
      linarith
    obtain ⟨C, h1, h2⟩ := hAvoid n G' hcol' hncol' r' hMr
    rcases hmem C with hc | hc
    · have cp : G.Copy C := Nonempty.some hc
      obtain ⟨u, v, huv, hn'⟩ := h1 (fun i => cp (eV.symm i)) (cp.injective.comp eV.symm.injective)
      exact hn' (cp.toHom.map_adj huv)
    · have cp : G.Copy Cᶜ := Nonempty.some hc
      obtain ⟨u, v, huv, hc⟩ := h2 (fun i => cp (eV.symm i)) (cp.injective.comp eV.symm.injective)
      have := cp.toHom.map_adj huv
      exact ((SimpleGraph.compl_adj _ _ _).mp this).2 hc
  obtain ⟨m', hRam', -⟩ := hk (max n K) (le_max_right _ _)
  have hne : {N : ℕ | ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ}.Nonempty := by
    refine ⟨m', fun C => ?_⟩
    rcases hRam' C with ⟨S, hS, hcl⟩ | ⟨T, hT, hin⟩
    · left
      exact OMAD87.general_copy G C S hS (le_max_left _ _) hcl
    · right
      exact OMAD87.general_copy G Cᶜ T hT (le_max_left _ _)
        (fun u hu v hv huv => (SimpleGraph.compl_adj _ _ _).mpr ⟨huv, hin u hu v hv huv⟩)
  have hR : m / M < SimpleGraph.diagonalGraphRamsey G := by
    unfold SimpleGraph.diagonalGraphRamsey SimpleGraph.graphRamsey
    by_contra hle
    push_neg at hle
    exact hnot _ hle (Nat.sInf_mem hne)
  have h1 : (m : ℝ) < M * ((m / M : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ m hM
  have h2 : ((m / M : ℕ) : ℝ) + 1 ≤ SimpleGraph.diagonalGraphRamsey G := by exact_mod_cast hR
  have h3 : (SimpleGraph.diagonalRamsey k : ℝ) ≤ m := by exact_mod_cast hRk
  rw [gt_iff_lt, one_div, inv_mul_lt_iff₀ hMR]
  nlinarith
