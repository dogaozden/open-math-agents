import OMAStatements.S_mo_392146
import Mathlib

open scoped BigOperators Matrix Classical
open Finset

namespace SurgeMO392146
open OMA.S_mo_392146

private theorem card_zero_fiber {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) :
    ∑ x : G, (if f x = 0 then (1 : ℝ) else 0) = (Fintype.card G : ℝ) / Fintype.card H := by
  classical
  let r : H → G := fun h => Classical.choose (hf h)
  have hr (h : H) : f (r h) = h := Classical.choose_spec (hf h)
  let equiv : G ≃ {x : G // f x = 0} × H :=
    { toFun := fun x => (⟨x - r (f x), by simp [hr]⟩, f x)
      invFun := fun z => z.1.val + r z.2
      left_inv := fun x => sub_add_cancel _ _
      right_inv := by
        rintro ⟨⟨z, hz⟩, y⟩
        have ht : f (z + r y) = y := by simp [hz, hr]
        exact Prod.ext (Subtype.ext (by dsimp; rw [ht, add_sub_cancel_right])) ht }
  have hcard := Fintype.card_congr equiv
  rw [Fintype.card_prod, Fintype.card_subtype] at hcard
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity : (Fintype.card H : ℝ) ≠ 0)]

variable {p n : ℕ} [Fact p.Prime]

private abbrev W (p n : ℕ) := Fin n → ZMod p
private abbrev Y (p n : ℕ) := Fin (n+1) → ZMod p
private abbrev M (p n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)
private abbrev vec {p n : ℕ} (a : W p n) : Y p n := Fin.cons 1 a

private theorem row_one (a : W p n) (s : ZMod p) :
    Pi.single (0 : Fin (n+1)) s ⬝ᵥ vec a = s := by
  simp [single_dotProduct]

private theorem row_two (a b : W p n) (hab : a ≠ b) (s t : ZMod p) :
    ∃ r : Y p n, r ⬝ᵥ vec a = s ∧ r ⬝ᵥ vec b = t := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra! h
    exact hab (funext h)
  let u := (t - s) / (b j - a j)
  let r : Y p n := Pi.single 0 (s - u * a j) + Pi.single j.succ u
  refine ⟨r, ?_, ?_⟩
  · simp [r, add_dotProduct, single_dotProduct]
  · simp [r, add_dotProduct, single_dotProduct]
    have he : u * (b j - a j) = t - s := div_mul_cancel₀ _ (sub_ne_zero.mpr hj.symm)
    linear_combination he

private def obs (x : Assignment n) (a : W p n) : Input p n →+ Y p n where
  toFun D := (selected D x) *ᵥ vec a
  map_zero' := by
    funext i
    simp [selected, Matrix.mulVec, dotProduct]
  map_add' D E := by
    have h : selected (D + E) x = selected D x + selected E x := by
      ext i j
      cases hxi : x i <;> simp [selected, hxi, add_add_add_comm]
    rw [h, Matrix.add_mulVec]

private theorem obs_apply (x : Assignment n) (a : W p n) (D : Input p n) (i : Fin (n+1)) :
    obs x a D i = (D.1 i + if x i then D.2 i else 0) ⬝ᵥ vec a := by
  change (fun j => D.1 i j + if x i then D.2 i j else 0) ⬝ᵥ vec a = _
  congr 1
  funext j
  cases h : x i <;> simp [h]

private theorem obs_surj (x : Assignment n) (a : W p n) : Function.Surjective (obs x a) := by
  intro s
  refine ⟨(fun i => Pi.single 0 (s i), 0), ?_⟩
  funext i
  rw [obs_apply]
  have hz : (0 : M p n) i = 0 := rfl
  cases h : x i <;> simp [h, hz]

private theorem obs_pair_surj (x y : Assignment n) (a b : W p n) (hab : a ≠ b) :
    Function.Surjective ((obs x a).prod (obs y b)) := by
  classical
  rintro ⟨s,t⟩
  choose r ha hb using fun i => row_two a b hab (s i) (t i)
  refine ⟨(r, 0), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · change obs x a (r,0) i = s i
    rw [obs_apply]
    have hz : (0 : M p n) i = 0 := rfl
    cases h : x i <;> simpa [h, hz] using ha i
  · change obs y b (r,0) i = t i
    rw [obs_apply]
    have hz : (0 : M p n) i = 0 := rfl
    cases h : y i <;> simpa [h, hz] using hb i

private theorem obs_extra_surj (x y : Assignment n) (a : W p n) {j : Fin (n+1)}
    (hx : x j ≠ y j) :
    Function.Surjective ((obs x a).prod ((Pi.evalAddMonoidHom (fun _ : Fin (n+1) => ZMod p) j).comp (obs y a))) := by
  classical
  rintro ⟨s,t⟩
  let v : Y p n := Function.update s j t
  let A : M p n := fun i => Pi.single 0 (if x i then v i else s i)
  let B : M p n := fun i => Pi.single 0 (if x i then s i - v i else v i - s i)
  refine ⟨(A,B), Prod.ext (funext fun i => ?_) ?_⟩
  · change obs x a (A,B) i = s i
    rw [obs_apply]
    cases hi : x i <;> simp [A,B,hi,add_dotProduct,row_one]
  · change obs y a (A,B) j = t
    rw [obs_apply]
    cases hx' : x j <;> cases hy' : y j <;> simp_all [A,B,v,add_dotProduct,row_one]


private noncomputable def hit (e : Assignment n × W p n) (D : Input p n) : ℝ :=
  @ite ℝ (obs e.1 e.2 D = 0) (Classical.propDecidable _) 1 0

private theorem hit_nonneg (e : Assignment n × W p n) (D : Input p n) : 0 ≤ hit e D := by
  unfold hit; split <;> norm_num

private theorem hits (e : Assignment n × W p n) :
    ∑ D : Input p n, hit e D = (Fintype.card (Input p n) : ℝ) / Fintype.card (Y p n) :=
by
  classical
  simpa only [hit] using card_zero_fiber _ (obs_surj e.1 e.2)

private theorem joint_of_distinct (e f : Assignment n × W p n) (h : e.2 ≠ f.2) :
    ∑ D : Input p n, hit e D * hit f D =
      ((Fintype.card (Input p n) : ℝ) / Fintype.card (Y p n)) / Fintype.card (Y p n) := by
  have he := card_zero_fiber _ (obs_pair_surj e.1 f.1 e.2 f.2 h)
  rw [show Fintype.card (Y p n × Y p n) = _ from Fintype.card_prod (Y p n) (Y p n), Nat.cast_mul, ← div_div] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro D _
  by_cases h₁ : obs e.1 e.2 D = 0 <;> by_cases h₂ : obs f.1 f.2 D = 0 <;>
    simp [hit, h₁, h₂, Prod.mk_eq_zero]

private theorem joint_of_same (x y : Assignment n) (a : W p n) (h : x ≠ y) :
    ∑ D : Input p n, hit (x,a) D * hit (y,a) D ≤
      ((Fintype.card (Input p n) : ℝ) / Fintype.card (Y p n)) / p := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h'; exact h (funext h')
  have he := card_zero_fiber _ (obs_extra_surj x y a hj)
  rw [show Fintype.card (Y p n × ZMod p) = _ from Fintype.card_prod (Y p n) (ZMod p), ZMod.card, Nat.cast_mul, ← div_div] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro D _
  change _ ≤ @ite ℝ ((obs x a D, obs y a D j) = 0) (Classical.propDecidable _) 1 0
  by_cases h₁ : obs x a D = 0 <;> by_cases h₂ : obs y a D = 0
  · have hj' : obs y a D j = 0 := congrFun h₂ j
    simp [hit, h₁, h₂, hj', Prod.mk_eq_zero]
  all_goals
    simp only [hit, Prod.mk_eq_zero, h₁, h₂, if_true, if_false, mul_zero, zero_mul]
    all_goals first | decide | split <;> norm_num

private theorem card_Y : (Fintype.card (Y p n) : ℝ) = p * (Fintype.card (W p n) : ℝ) := by
  simp [Fintype.card_fun, ZMod.card, pow_succ, mul_comm]

private theorem lower_bound (S : Finset (Assignment n)) (hS : S.card = p) :
    (1/3 : ℝ) ≤ success (p := p) S := by
  classical
  let E : Finset (Assignment n × W p n) := S ×ˢ Finset.univ
  let N : ℝ := Fintype.card (Input p n)
  let C : ℝ := Fintype.card (Y p n)
  let L : ℝ := N / C
  let X (D : Input p n) := ∑ e ∈ E, hit e D
  let good (D : Input p n) : ℝ := if ∃ x ∈ S, (selected D x).det = 0 then 1 else 0
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hE : (E.card : ℝ) = C := by
    simp [E, C, Finset.card_product, hS, Nat.cast_mul, card_Y]
  have first : ∑ D : Input p n, X D = N := by
    calc
      _ = ∑ e ∈ E, ∑ D : Input p n, hit e D := Finset.sum_comm
      _ = (E.card : ℝ) * L := by simp [hits, L, N, C, nsmul_eq_mul]
      _ = N := by rw [hE]; dsimp [L]; field_simp
  have one_bound (e f : Assignment n × W p n) :
      ∑ D : Input p n, hit e D * hit f D ≤
        (if e = f then L else 0) + (if e.2 = f.2 then L/p else 0) + L/C := by
    by_cases h : e = f
    · subst f
      have hd : (∑ D : Input p n, hit e D * hit e D) = L := by
        change _ = (Fintype.card (Input p n) : ℝ) / Fintype.card (Y p n)
        rw [← hits e]
        apply Finset.sum_congr rfl
        intro D _; unfold hit; split <;> norm_num
      simp only [hd, if_true]
      have hL : 0 ≤ L := by dsimp [L]; positivity
      linarith [div_nonneg hL hp.le, div_nonneg hL hC.le]
    · by_cases hv : e.2 = f.2
      · obtain ⟨x,a⟩ := e
        obtain ⟨y,b⟩ := f
        dsimp at hv
        subst b
        have hx : x ≠ y := by intro hh; subst y; exact h rfl
        have hb := joint_of_same x y a hx
        simp only [if_neg h, if_true, zero_add]
        exact hb.trans (le_add_of_nonneg_right (by dsimp [L]; positivity))
      · rw [joint_of_distinct e f hv]
        simp [h, hv, L, C, N]
  have inner (e : Assignment n × W p n) :
      ∑ f ∈ E, ∑ D : Input p n, hit e D * hit f D ≤ 3 * L := by
    calc
      _ ≤ ∑ f ∈ E, ((if e = f then L else 0) + (if e.2 = f.2 then L/p else 0) + L/C) :=
        Finset.sum_le_sum (fun f _ => one_bound e f)
      _ ≤ 3 * L := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hI : ∑ f ∈ E, (if e = f then L else 0) ≤ L := by
          rw [Finset.sum_ite_eq]
          split <;> first | exact le_rfl | dsimp [L]; positivity
        have hII : ∑ f ∈ E, (if e.2 = f.2 then L/p else 0) = L := by
          dsimp [E]
          rw [Finset.sum_product]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul, hS]
          field_simp
        have hIII : ∑ _ ∈ E, L/C = L := by
          rw [Finset.sum_const, nsmul_eq_mul, hE]
          field_simp
        linarith
  have second : ∑ D : Input p n, (X D)^2 ≤ 3 * N := by
    calc
      _ = ∑ e ∈ E, ∑ f ∈ E, ∑ D : Input p n, hit e D * hit f D := by
        simp only [X, pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_comm]
        simp only [mul_comm]
      _ ≤ ∑ _ ∈ E, 3 * L := Finset.sum_le_sum (fun e _ => inner e)
      _ = 3 * N := by
        rw [Finset.sum_const, nsmul_eq_mul, hE]
        dsimp [L]
        field_simp
  have hgood (D : Input p n) : X D * good D = X D := by
    dsimp [good]
    split
    · simp
    rename_i hbad
    suffices hX : X D = 0 by rw [hX, zero_mul]
    apply Finset.sum_eq_zero
    intro e he
    unfold hit
    split
    · rename_i hz
      exfalso
      apply hbad
      refine ⟨e.1, (Finset.mem_product.mp he).1, ?_⟩
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨vec e.2, ?_, hz⟩
      intro hv
      have h0 := congrFun hv (0 : Fin (n+1))
      simpa using h0
    · rfl
  have hg (D : Input p n) : (good D)^2 = good D := by
    dsimp [good]; split <;> norm_num
  have hn (D : Input p n) : 0 ≤ good D := by
    dsimp [good]; split <;> norm_num
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Input p n)) X good
  simp only [hgood, hg, first] at cs
  have hr : N^2 ≤ (3 * N) * ∑ D : Input p n, good D :=
    cs.trans (mul_le_mul_of_nonneg_right second (Finset.sum_nonneg fun D _ => hn D))
  change (1/3 : ℝ) ≤ (∑ D : Input p n, good D) / N
  rw [le_div_iff₀ hN]
  have hd : N * N ≤ N * (3 * ∑ D : Input p n, good D) := by
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hr
  linarith [(mul_le_mul_iff_right₀ hN).mp (by simpa only [mul_comm N] using hd)]

theorem control (p n : ℕ) [Fact p.Prime] (hp : p ≤ 2^(n+1)) :
      (∃ S : Finset (Assignment n), S.card = p) ∧
      ∀ S : Finset (Assignment n), S.card = p → (1/3 : ℝ) ≤ success (p := p) S := by
  constructor
  · have h : p ≤ (Finset.univ : Finset (Assignment n)).card := by
      simpa [Assignment, Fintype.card_fun] using hp
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq h
    exact ⟨S, hS⟩
  · exact lower_bound

end SurgeMO392146

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := SurgeMO392146.control
