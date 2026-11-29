import OMAStatements.S_mo_475817
import Mathlib
open OMA.S_mo_475817 Real Finset
namespace Globe
private lemma phase (a s : ℝ) : sin s ≤ |sin (a+s)| + |sin a| := by
  calc sin s = sin ((a+s)-a) := by ring_nf
       _ ≤ |sin (a+s) * cos a - cos (a+s) * sin a| := by rw [sin_sub]; apply le_abs_self
       _ ≤ |sin (a+s) * cos a| + |cos (a+s) * sin a| := abs_sub _ _
       _ ≤ _ := by rw [abs_mul,abs_mul]; nlinarith [mul_le_mul_of_nonneg_left (abs_cos_le_one a) (abs_nonneg (sin (a+s))),mul_le_mul_of_nonneg_right (abs_cos_le_one (a+s)) (abs_nonneg (sin a))]
private lemma simultaneous (n : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ S : Finset ℝ, S.card ≤ n → (∀ x ∈ S, 0 < x) → ∃ t : ℝ, 0 < t ∧ ∀ x ∈ S, c ≤ |sin (x*t)| := by
  classical
  induction n with
  | zero => exact ⟨1,by norm_num,le_rfl,by intro S h _; have := Finset.card_eq_zero.mp (by omega : S.card=0); subst S; exact ⟨1, by norm_num, by simp⟩⟩
  | succ n ih =>
    obtain ⟨c,hc,hc1,ih⟩ := ih
    let s := c/2
    have hs : 0 < s := half_pos hc
    have hst : s < π := by dsimp [s]; linarith [Real.pi_gt_three]
    let e := min s (sin s / 2)
    refine ⟨e,lt_min hs (half_pos (sin_pos_of_pos_of_lt_pi hs hst)),(min_le_left ..).trans (by dsimp [s]; linarith),?_⟩
    intro S hcard hpos
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hm : m ∈ S := S.max'_mem hne
      have hp := hpos m hm
      obtain ⟨t,ht,hprev⟩ := ih (S.erase m) (by rw [Finset.card_erase_of_mem hm]; omega) (fun x hx => hpos x (mem_of_mem_erase hx))
      have hstep : m*(t+s/m) = m*t+s := by field_simp <;> ring
      have hh := phase (m*t) s
      have choose : ∃ u : ℝ, t ≤ u ∧ u ≤ t+s/m ∧ e ≤ |sin (m*u)| := by
        by_cases good : e ≤ |sin (m*t)|
        · exact ⟨t, le_rfl, le_add_of_nonneg_right (by positivity),good⟩
        · refine ⟨t+s/m,le_add_of_nonneg_right (by positivity),le_rfl,?_⟩; rw [hstep]; have := min_le_right s (sin s / 2); dsimp [e] at *; linarith
      obtain ⟨u,hu1,hu2,hu⟩ := choose
      refine ⟨u,ht.trans_le hu1,?_⟩; intro x hx
      by_cases he : x = m
      · simpa [he] using hu
      have hprev' := hprev x (mem_erase.mpr ⟨he,hx⟩)
      have h₁ : 0 ≤ x*(u-t) := mul_nonneg (hpos x hx).le (sub_nonneg.mpr hu1)
      have h₂ : x*(u-t) ≤ s := calc
        _ ≤ m*(s/m) := mul_le_mul (S.le_max' x hx) (by linarith) (sub_nonneg.mpr hu1) hp.le
        _ = s := by field_simp
      have hl := Real.abs_sin_sub_sin_le (x*t) (x*u)
      have hrew : |x*t-x*u| = x*(u-t) := by rw [abs_of_nonpos (by nlinarith)]; ring
      rw [hrew] at hl
      have := abs_sub_abs_le_abs_sub (sin (x*t)) (sin (x*u)); have := min_le_left s (sin s / 2); dsimp [e,s] at *; linarith
    · refine ⟨1,by norm_num,?_⟩; intro x hx; exact (hne ⟨x,hx⟩).elim

private lemma gap {x b : ℝ} (h : x^2+b^2 ≤ 1) : arccos (1-b^2/2) ≤ arccos x := by
  apply arccos_le_arccos; nlinarith [sq_nonneg (x-1)]
private lemma cross (a b θ : ℝ) : (cos a*cos b*cos θ+sin a*sin b)^2 + (cos a*sin θ)^2 ≤ 1 := by
  have h : (cos a*cos b*cos θ+sin a*sin b)^2 + (cos a*cos θ*sin b-sin a*cos b)^2 + (cos a*sin θ)^2 = 1 := by
    calc _ = ((cos a*cos θ)^2+(sin a)^2)*(cos b^2+sin b^2)+(cos a*sin θ)^2 := by ring
         _ = cos a^2*(cos θ^2+sin θ^2)+sin a^2 := by rw [cos_sq_add_sin_sq b]; ring
         _ = 1 := by rw [cos_sq_add_sin_sq, mul_one,cos_sq_add_sin_sq]
  nlinarith [sq_nonneg (cos a*cos θ*sin b-sin a*cos b)]
end Globe

theorem OMA.solution : type_of% @OMA.S_mo_475817.main := by
  classical
  intro n hn
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨c,hc,_,H⟩ := Globe.simultaneous (n+1)
  let θ := fun k : Fin n => Real.pi * (k.val:ℝ) / n
  let B := fun k : Fin n => if k=z then c else c/2 * sin (θ k)
  have hb (k) : 0 < B k := by
    dsimp [B]; split_ifs with e
    · exact hc
    · have hk : 0 < k.val := Nat.pos_of_ne_zero (fun h => e (Fin.ext h))
      have hθ : 0 < θ k := by dsimp [θ]; positivity
      have hθ' : θ k < π := by apply (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr; gcongr; exact_mod_cast k.isLt
      exact mul_pos (half_pos hc) (sin_pos_of_pos_of_lt_pi hθ hθ')
  let R := fun k : Fin n => arccos (1-(B k)^2/2)
  have hU : (univ : Finset (Fin n)).Nonempty := ⟨z,mem_univ _⟩
  refine ⟨univ.inf' hU R, (Finset.lt_inf'_iff hU).mpr (fun k _ => arccos_pos.mpr (by nlinarith [sq_pos_of_pos (hb k)])),?_⟩
  intro v hv hinj
  let S := insert (2*v z z) ((univ.erase z).image (fun j : Fin n => |v z z-v z j|))
  have hd j (hj : j ≠ z) : v z z ≠ v z j := by intro h; have e := hinj (a₁ := (z,z)) (a₂ := (z,j)) h; exact hj (congrArg Prod.snd e).symm
  obtain ⟨t,ht,h⟩ := H S (by calc S.card ≤ ((univ.erase z).image (fun j : Fin n => |v z z-v z j|)).card+1 := Finset.card_insert_le ..
                               _ ≤ n+1 := by have := Finset.card_image_le (s := univ.erase z) (f := fun j : Fin n => |v z z-v z j|); have := Finset.card_le_card (Finset.erase_subset z (univ : Finset (Fin n))); simp at *; omega)
    (by intro x hx; rcases mem_insert.mp hx with rfl|hh
        · positivity [hv z z]
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp hh; exact abs_pos.mpr (sub_ne_zero.mpr (hd j (mem_erase.mp hj).1)))
  refine ⟨z,z,t,ht,?_⟩; intro k l hkl
  apply (Finset.inf'_le R (mem_univ k)).trans
  let a := v z z*t; let b := v k l*t
  change arccos (1-(B k)^2/2) ≤ arccos (cos a*cos b*cos (π*((z.val:ℝ)-k.val)/n)+sin a*sin b)
  have hang : π*((z.val:ℝ)-k.val)/n = -(θ k) := by simp [θ,z,neg_div]
  rw [hang,cos_neg]; apply Globe.gap
  by_cases he : k=z
  · subst k; have hne : l ≠ z := by rintro rfl; exact hkl rfl
    have hf := h |v z z-v z l| (mem_insert_of_mem (mem_image.mpr ⟨l,mem_erase.mpr ⟨hne,mem_univ _⟩,rfl⟩))
    have hh : c ≤ |sin (a-b)| := by
      have e : a-b=(v z z-v z l)*t := by dsimp [a,b]; ring
      rw [e]; rcases le_total (v z l) (v z z) with hl|hl
      · rwa [abs_of_nonneg (sub_nonneg.mpr hl)] at hf
      · rwa [abs_of_nonpos (sub_nonpos.mpr hl),neg_mul,sin_neg,abs_neg] at hf
    have hh' : c^2 ≤ sin (a-b)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hc.le hh 2
    have heθ : θ z=0 := by simp [θ,z]
    simp only [B,if_pos rfl,heθ,cos_zero,mul_one,← Real.cos_sub]; linarith [cos_sq_add_sin_sq (a-b)]
  · have hf := h (2*v z z) (mem_insert_self ..)
    have ha : c/2 ≤ |cos a| := by
      have ha : 2*v z z*t=2*a := by dsimp [a]; ring
      rw [ha,Real.sin_two_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hf
      nlinarith [mul_le_mul_of_nonneg_right (abs_sin_le_one a) (abs_nonneg (cos a))]
    have hs : 0 ≤ sin (θ k) := by have := hb k; simpa only [B,if_neg he] using (nonneg_of_mul_nonneg_right (by simpa [B,he] using this.le : 0 ≤ c/2 * sin (θ k)) (half_pos hc))
    have bb : B k ≤ |cos a * sin (θ k)| := by rw [abs_mul,abs_of_nonneg hs]; simpa [B,he] using mul_le_mul_of_nonneg_right ha hs
    have hsq : (B k)^2 ≤ (cos a * sin (θ k))^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (hb k).le bb 2
    linarith [Globe.cross a b (θ k)]
