import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1
import Mathlib

open Nat Finset

namespace OMAE1056

lemma step (p b c : ℕ) (hb : 1 ≤ b) (hbc : b ≤ c)
    (h : (∏ n ∈ Finset.Ico b c, n) ≡ 1 [MOD p]) : (c - 1)! ≡ (b - 1)! [MOD p] := by
  have hc : (c - 1)! = (b - 1)! * ∏ n ∈ Finset.Ico b c, n := by
    rw [← Finset.prod_Ico_id_eq_factorial, ← Finset.prod_Ico_id_eq_factorial,
      show c - 1 + 1 = c by omega, show b - 1 + 1 = b by omega,
      Finset.prod_Ico_consecutive _ hb hbc]
  rw [hc]
  calc (b - 1)! * ∏ n ∈ Finset.Ico b c, n ≡ (b - 1)! * 1 [MOD p] := Nat.ModEq.mul_left _ h
    _ = (b - 1)! := by ring

lemma chain (p k : ℕ) (b : Fin (k + 1) → ℕ) (hb : StrictMono b) (h1 : 1 ≤ b 0)
    (hA : Erdos1056.AllModProdEqualsOne p b) :
    ∀ t : ℕ, (ht : t ≤ k) → (b ⟨t, by omega⟩ - 1)! ≡ (b 0 - 1)! [MOD p] := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hA' := hA ⟨t, by omega⟩
    have hcs : (Fin.castSucc (⟨t, by omega⟩ : Fin k) : Fin (k + 1)) = ⟨t, by omega⟩ := rfl
    have hsucc : ((⟨t, by omega⟩ : Fin (k + 1)) + 1 : Fin (k + 1)) = ⟨t + 1, by omega⟩ := by
      ext; simp [Fin.val_add]; omega
    rw [hcs] at hA'
    rw [hsucc] at hA'
    have hle : b ⟨t, by omega⟩ ≤ b ⟨t + 1, by omega⟩ :=
      (hb (show (⟨t, by omega⟩ : Fin (k + 1)) < ⟨t + 1, by omega⟩ from by
        rw [Fin.mk_lt_mk]; omega)).le
    have hpos : 1 ≤ b ⟨t, by omega⟩ := by
      have : b 0 ≤ b ⟨t, by omega⟩ := hb.monotone (Fin.zero_le _)
      omega
    exact (step p _ _ hpos hle hA').trans hprev

end OMAE1056

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1 := by
  intro h
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨p, hp, b, hb, h0, hlast, hA⟩ := h k hk
  have hb0 : 1 ≤ b 0 := h0
  refine ⟨p, hp, fun i => b i.castSucc - 1, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : b i.castSucc < b j.castSucc := hb (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have h2 : b 0 ≤ b i.castSucc := hb.monotone (Fin.zero_le _)
    show b i.castSucc - 1 < b j.castSucc - 1
    omega
  · intro i
    have h1 : b i.castSucc < b ⟨k, Nat.lt_succ_self k⟩ := hb (by
      rw [Fin.lt_iff_val_lt_val]; simp)
    show b i.castSucc - 1 < p
    omega
  · intro i j
    have hi := OMAE1056.chain p k b hb hb0 hA i.val (by omega)
    have hj := OMAE1056.chain p k b hb hb0 hA j.val (by omega)
    have ei : (⟨i.val, by omega⟩ : Fin (k + 1)) = i.castSucc := rfl
    have ej : (⟨j.val, by omega⟩ : Fin (k + 1)) = j.castSucc := rfl
    rw [ei] at hi; rw [ej] at hj
    exact hi.trans hj.symm
