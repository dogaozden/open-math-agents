import OMAStatements.S_mo_201951

open OMA.S_mo_201951

private theorem card_sums (x y : ℝ) (h : unit (x,y)) :
    costSq ({(3,0),(4,0),(5,0),(0,8)} : Finset Plane) (x,y) = 50*y^2+64*x^2 ∧
    cost ({(3,0),(4,0),(5,0),(0,8)} : Finset Plane) (x,y) = 12*|y|+8*|x| := by
  classical
  have hxy : x^2+y^2=1 := by unfold unit dot at h; dsimp at h; nlinarith only [h]
  have e (a : ℝ) : OMA.S_mo_201951.sq (a,0) (x,y) = a^2*y^2 := by
    simp [OMA.S_mo_201951.sq,dot]; nlinarith only [congrArg (fun t : ℝ => a^2*t) hxy]
  have f (a : ℝ) : OMA.S_mo_201951.sq (0,a) (x,y) = a^2*x^2 := by
    simp [OMA.S_mo_201951.sq,dot]; nlinarith only [congrArg (fun t : ℝ => a^2*t) hxy]
  have dn1 : ((3,0):Plane) ∉ ({(4,0),(5,0),(0,8)} : Finset Plane) := by norm_num [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have dn2 : ((4,0):Plane) ∉ ({(5,0),(0,8)} : Finset Plane) := by norm_num [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have dn3 : ((5,0):Plane) ∉ ({(0,8)} : Finset Plane) := by norm_num [Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · simp only [costSq,Finset.sum_insert dn1,Finset.sum_insert dn2,Finset.sum_insert dn3,Finset.sum_singleton,e,f]
    ring
  · simp only [cost,Finset.sum_insert dn1,Finset.sum_insert dn2,Finset.sum_insert dn3,Finset.sum_singleton,e,f]
    simp [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    ring

private theorem abs_sum (x y : ℝ) (h : x^2+y^2=1) : 1 ≤ |x|+|y| := by
  have h₁ := sq_abs x
  have h₂ := sq_abs y
  have hp := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have hq : (1:ℝ)^2 ≤ (|x|+|y|)^2 := by nlinarith only [h,h₁,h₂,hp]
  exact le_of_sq_le_sq hq (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_201951.main := by
  classical
  constructor
  · intro E _ _ u v hu hv
    have h₁ := norm_sub_sq_real u v
    have h₂ := norm_add_sq_real u v
    rw [hu,hv] at h₁ h₂
    by_contra! h
    have ha : Real.sqrt 2 < ‖u-v‖ := h.trans_le (min_le_left _ _)
    have hb : Real.sqrt 2 < ‖u+v‖ := h.trans_le (min_le_right _ _)
    have ha' := sq_lt_sq' (show -‖u-v‖ < Real.sqrt 2 by linarith [norm_nonneg (u-v), Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)]) ha
    have hb' := sq_lt_sq' (show -‖u+v‖ < Real.sqrt 2 by linarith [norm_nonneg (u+v), Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)]) hb
    rw [Real.sq_sqrt (by norm_num)] at ha' hb'
    linarith only [ha',hb',h₁,h₂]
  · let P : Finset Plane := {(3,0),(4,0),(5,0),(0,8)}
    let u : Plane := (0,1)
    let v : Plane := (1,0)
    have hu : unit u := by norm_num [u,unit,dot]
    have hv : unit v := by norm_num [v,unit,dot]
    have hU : costSq P u = 50 := by have t := (card_sums 0 1 hu).1; norm_num [P,u] at t ⊢; exact t
    have hV : cost P v = 8 := by have t := (card_sums 1 0 hv).2; norm_num [P,v] at t ⊢; exact t
    refine ⟨P,u,v,hu,hv,by norm_num [lineDist,dot,u,v],?_,?_⟩
    · rintro ⟨x,y⟩ hw
      have hx : x^2+y^2=1 := by unfold unit dot at hw; dsimp at hw; nlinarith only [hw]
      have he : costSq P (x,y) = _ := (card_sums x y hw).1
      rw [hU,he]
      constructor
      · nlinarith only [hx,sq_nonneg x]
      · constructor
        · intro hh
          have hxx : x^2 = 0 := by linarith only [hx,hh]
          have h0 : x = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hxx)
          have hy : y^2 = 1 := by simpa only [h0, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, add_zero] using hx
          have hyy : (y-1)*(y+1)=0 := by nlinarith only [hy]
          rcases mul_eq_zero.mp hyy with h|h
          · left; exact Prod.ext h0 (by linarith only [h])
          · right; simpa [u,h0] using (show y = -1 by linarith only [h])
        · rintro (hh|hh) <;> simp [u,Prod.mk.injEq] at hh <;> obtain ⟨rfl,rfl⟩ := hh <;> norm_num
    · rintro ⟨x,y⟩ hw
      have hx : x^2+y^2=1 := by unfold unit dot at hw; dsimp at hw; nlinarith only [hw]
      have he : cost P (x,y) = _ := (card_sums x y hw).2
      have hab := abs_sum x y hx
      rw [hV,he]
      constructor
      · linarith only [hab,abs_nonneg y]
      · constructor
        · intro hh
          have h0 : y = 0 := by
            apply abs_eq_zero.mp
            have hY := abs_nonneg y
            linarith only [hh,hab,hY]
          have hy : x^2 = 1 := by simpa only [h0, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, add_zero] using hx
          have hyy : (x-1)*(x+1)=0 := by nlinarith only [hy]
          rcases mul_eq_zero.mp hyy with h|h
          · left; exact Prod.ext (by linarith only [h]) h0
          · right; simpa [v,h0] using (show x = -1 by linarith only [h])
        · rintro (hh|hh) <;> simp [v,Prod.mk.injEq] at hh <;> obtain ⟨rfl,rfl⟩ := hh <;> norm_num
