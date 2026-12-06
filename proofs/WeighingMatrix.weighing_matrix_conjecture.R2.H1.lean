import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

-- Credit: @dogaozden

namespace OMA.AuxWM2
open WeighingMatrix

theorem small : ∀ w : ℕ, w ≤ 4 → ∃ M : Matrix (Fin 4) (Fin 4) ℤ, IsWeighingMatrix w M := by
  intro w hw
  interval_cases w
  · exact ⟨0, fun _ _ => .inr (.inl rfl), by simp⟩
  · exact ⟨1, fun i j => by fin_cases i <;> fin_cases j <;> decide, by simp⟩
  · refine ⟨!![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1], fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · refine ⟨!![0, 1, 1, 1; 1, 0, 1, -1; 1, -1, 0, 1; 1, 1, -1, 0], fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
  · refine ⟨!![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1], fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide

theorem blocks (m w : ℕ) (M : Matrix (Fin 4) (Fin 4) ℤ) (hM : IsWeighingMatrix w M) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  let e : Fin 4 × Fin m ≃ Fin (4 * m) := finProdFinEquiv
  let Bd : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℤ := Matrix.blockDiagonal (fun _ => M)
  refine ⟨Matrix.reindex e e Bd, ?_, ?_⟩
  · intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Bd, Matrix.blockDiagonal_apply]
    split_ifs
    · exact hM.1 _ _
    · exact .inr (.inl rfl)
  · have hB : Bd * Bd.transpose = (w : ℤ) • 1 := by
      simp only [Bd, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, hM.2]
      change Matrix.blockDiagonal ((w : ℤ) • fun _ : Fin m => (1 : Matrix (Fin 4) (Fin 4) ℤ)) = _
      rw [Matrix.blockDiagonal_smul]
      change (w : ℤ) • Matrix.blockDiagonal (1 : Fin m → Matrix (Fin 4) (Fin 4) ℤ) = _
      rw [Matrix.blockDiagonal_one]
    rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hB]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

end OMA.AuxWM2

theorem OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H1_holds :
    OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H1 := by
  intro m w _ hw
  obtain ⟨M, hM⟩ := OMA.AuxWM2.small w hw
  exact OMA.AuxWM2.blocks m w M hM
