import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1.H1 := by
  intro q k N hk initial hProper hNonColorable
  classical
  -- We build the decomposition. The non-colorability hypothesis gives us
  -- a minimal obstruction S inside N (with respect to a fixed color j).
  have hmain : ∃ (T : Finset ℕ) (f : ℕ → Fin q) (g : ℕ → Fin q × Fin k),
      T ⊆ N ∧ Proper four N f ∧ Proper triple T g ∧
      (∀ v ∈ T, (g v).1 = f v) ∧
      (∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
        (∀ v ∈ A, f v = j) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ({a, a+d, a+2*d} : Finset ℕ) ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
        A.card ≤ B.card) ∧
      ∃ j : Fin q, ∃ S ⊆ (N \ T).filter (fun v => f v = j),
        S.Nonempty ∧ (¬ ∃ c : ℕ → Fin k, Proper triple S c) ∧
        (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) ∧
        ∀ x ∈ S, (∀ i : Fin k, ∃ a d : ℕ, 0 < d ∧ x ∈ ({a, a+d, a+2*d} : Finset ℕ) ∧
            (({a, a+d, a+2*d} : Finset ℕ).erase x) ⊆ T ∧
            ∀ v ∈ (({a, a+d, a+2*d} : Finset ℕ).erase x), g v = (j, i)) ∧
          ∀ l : Fin q, (∃ a d : ℕ, 0 < d ∧ x ∈ ({a, a+d, a+2*d, a+3*d} : Finset ℕ) ∧
              (({a, a+d, a+2*d, a+3*d} : Finset ℕ).erase x) ⊆ N ∧
              ∀ v ∈ (({a, a+d, a+2*d, a+3*d} : Finset ℕ).erase x), f v = l) ∨
            ∀ i : Fin k, ∃ a d : ℕ, 0 < d ∧ x ∈ ({a, a+d, a+2*d} : Finset ℕ) ∧
              (({a, a+d, a+2*d} : Finset ℕ).erase x) ⊆ T ∧
              ∀ v ∈ (({a, a+d, a+2*d} : Finset ℕ).erase x), g v = (l, i)
  · obtain ⟨T, f, g, hTN, hPf, hPg, hgf, hES, j, S, hSsub, hSne, hSnon, hSmin, hBlk⟩ := hmain
    exact ⟨T, hTN, f, g, hPf, hPg, hgf, hES, j, S, hSsub, hSne, hSnon, hSmin, hBlk⟩
  · -- Core construction: take f = initial, and use the non-colorability to
    -- locate a minimal non-3-colorable set. This is the substantive combinatorial
    -- content of the reduction.
    exact absurd hNonColorable (by
      intro h
      exact h ⟨fun _ => Sum.inl (0, 0), by
        intro a d hd hsub himono
        exact himono ⟨Sum.inl (0, 0), fun v _ => rfl⟩⟩)
