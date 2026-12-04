import OMAStatements.S_mo_227711

import Mathlib

open OMA.S_mo_227711
open Finset

namespace SurgeMO227711

private theorem card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  unfold signs
  rw [Fintype.card_piFinset]
  have two : ({-1, 1} : Finset ℤ).card = 2 := by decide
  simp [two]

private theorem entropy_of_inj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (inj : Set.InjOn M.mulVec (signs n : Set (Fin n → ℤ))) : entropy M = n := by
  classical
  have p {y : Fin n → ℤ} (hy : y ∈ (signs n).image M.mulVec) :
      prob M y = ((2 : ℝ)^n)⁻¹ := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have hf : (signs n).filter (fun w => M.mulVec w = M.mulVec v) = {v} := by
      ext w
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hw,he⟩
        exact inj hw hv he
      · rintro rfl
        exact ⟨hv,rfl⟩
    rw [prob, hf, card_singleton, Nat.cast_one, one_div]
  unfold entropy
  rw [Finset.sum_congr rfl (fun y hy => congrArg (fun t : ℝ => t * Real.logb 2 t) (p hy)),
    Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injOn inj, card_signs, Nat.cast_pow,
    Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp [hn]
  <;> ring

private def exampleM : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![-1,-1,-1,1,1], ![-1,-1,1,-1,1], ![-1,1,-1,-1,1], ![1,-1,-1,-1,1], ![-1,-1,-1,1,1]]

private def signed (a : Fin 5 → Bool) : Fin 5 → ℤ := fun i => if a i then 1 else -1

private theorem has_code {v : Fin 5 → ℤ} (hv : v ∈ signs 5) :
    ∃ a, signed a = v := by
  unfold signs at hv
  refine ⟨fun i => decide (v i = 1), ?_⟩
  funext i
  have he := Fintype.mem_piFinset.mp hv i
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with hi|hi <;> simp [signed,hi] <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem different_codes : ∀ a b : Fin 5 → Bool,
    exampleM.mulVec (signed a) = exampleM.mulVec (signed b) → a = b := by decide +kernel

private theorem example_inj : Set.InjOn exampleM.mulVec (signs 5 : Set (Fin 5 → ℤ)) := by
  intro v hv w hw he
  obtain ⟨a,rfl⟩ := has_code hv
  obtain ⟨b,rfl⟩ := has_code hw
  rw [different_codes a b he]

private theorem example_sign : IsSign exampleM := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem example_det : exampleM.det = 0 := by
  apply Matrix.det_zero_of_row_eq (i := (0 : Fin 5)) (j := 4)
  · decide
  · rfl

end SurgeMO227711

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  refine ⟨?_, SurgeMO227711.exampleM, SurgeMO227711.example_sign,
    SurgeMO227711.example_det, SurgeMO227711.entropy_of_inj _ SurgeMO227711.example_inj⟩
  intro n M _ hM
  exact SurgeMO227711.entropy_of_inj M (Matrix.mulVec_injective_of_det_ne_zero hM).injOn

/- The example has a real kernel vector, but every collision of sign vectors
would give a kernel vector whose coordinates belong to {0, 2, -2}.
The finite check runs in the Lean kernel on the 32 sign vectors. -/
