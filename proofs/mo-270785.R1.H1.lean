import OMAReductions.R_mo_270785_R1

namespace OMA.Mo270785Congruence

open Finset Nat Multiset

private noncomputable def sign (r : ℕ) (m : Multiset ℕ) : ℤ :=
  if ∀ a ∈ m, a ≤ r then (-1) ^ m.card else 0

private theorem sign_cons (r a : ℕ) (m : Multiset ℕ) :
    sign r (a ::ₘ m) = if a ≤ r then -sign r m else 0 := by
  classical
  have h : (∀ b ∈ a ::ₘ m, b ≤ r) ↔ a ≤ r ∧ ∀ b ∈ m, b ≤ r := by
    constructor
    · intro h
      exact ⟨h a (by simp), fun b hb => h b (Multiset.mem_cons_of_mem hb)⟩
    · rintro ⟨ha, hm⟩ b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hm b hb
  unfold sign
  by_cases ha : a ≤ r
  · by_cases hm : ∀ b ∈ m, b ≤ r
    · rw [if_pos (h.mpr ⟨ha, hm⟩), if_pos ha, if_pos hm, Multiset.card_cons, pow_succ, mul_neg_one]
    · rw [if_neg (fun hc => hm (h.mp hc).2), if_pos ha, if_neg hm, neg_zero]
  · rw [if_neg (fun hc => ha (h.mp hc).1), if_neg ha]

private noncomputable def total (r n : ℕ) : ℤ :=
  ∑ p : n.Partition, sign r p.parts * (p.parts.bell : ℤ)

private noncomputable def term (r n a : ℕ) (m : Multiset ℕ) : ℤ :=
  if a ≤ r then -((n.choose (a - 1) : ℤ) * (sign r m * (m.bell : ℤ))) else 0

private def partEquiv (n : ℕ) :
    (Σ i : Fin (n + 1), {p : (n + 1).Partition // (i.val + 1) ∈ p.parts}) ≃
      (Σ p : (n + 1).Partition, p.parts.toFinset) where
  toFun x := ⟨x.2.val, ⟨x.1.val + 1, by simpa using x.2.property⟩⟩
  invFun x := ⟨⟨x.2.val - 1, by grind⟩, ⟨x.1, by grind⟩⟩
  left_inv x := by simp
  right_inv x := by grind

private theorem total_zero (r : ℕ) : total r 0 = 1 := by
  classical
  simp [total, sign]

private theorem total_succ (r n : ℕ) (hr : 0 < r) :
    total r (n + 1) = -∑ i ∈ Finset.range (min n (r - 1) + 1), (n.choose i : ℤ) * total r (n - i) := by
  classical
  have hset : Finset.range (min n (r - 1) + 1) = (Finset.range (n + 1)).filter (fun i => i + 1 ≤ r) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    total r (n + 1) = ∑ p : (n + 1).Partition, ∑ a ∈ p.parts.toFinset,
        term r n a (p.parts.erase a) := by
      unfold total
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.bell_eq_sum_erase p, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      have hw : sign r p.parts = if a ≤ r then -sign r (p.parts.erase a) else 0 := by
        simpa only [Multiset.cons_erase ha'] using sign_cons r a (p.parts.erase a)
      rw [hw]
      by_cases h : a ≤ r <;> simp [term, h, Nat.cast_mul] <;> ring
    _ = ∑ x : Σ p : (n + 1).Partition, p.parts.toFinset,
        term r n x.2.val (x.1.parts.erase x.2.val) := by
      rw [Fintype.sum_sigma' (fun (p : (n + 1).Partition) (a : p.parts.toFinset) =>
        term r n a.val (p.parts.erase a.val))]
      apply Finset.sum_congr rfl
      intro p _
      exact (p.parts.toFinset.sum_coe_sort (fun a => term r n a (p.parts.erase a))).symm
    _ = ∑ i : Fin (n + 1), ∑ p : {p : (n + 1).Partition // (i.val + 1) ∈ p.parts},
        term r n (i.val + 1) (p.val.parts.erase (i.val + 1)) := by
      rw [← Fintype.sum_sigma']
      exact (Fintype.sum_equiv (partEquiv n) _ _ (fun _ => rfl)).symm
    _ = ∑ i : Fin (n + 1), if i.val + 1 ≤ r then -((n.choose i.val : ℤ) * total r (n - i.val)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      let e := Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := i.val + 1)
        (by omega) (by omega)
      have hi : n + 1 - (i.val + 1) = n - i.val := by omega
      have hh : (∑ p : {p : (n + 1).Partition // (i.val + 1) ∈ p.parts},
          term r n (i.val + 1) (p.val.parts.erase (i.val + 1))) =
          ∑ q : (n + 1 - (i.val + 1)).Partition, term r n (i.val + 1) q.parts := by
        apply Fintype.sum_equiv e
        intro p
        simp [e]
      rw [hh, hi]
      by_cases hr' : i.val + 1 ≤ r
      · simp only [term, hr', if_true, Nat.add_sub_cancel, total]
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      · simp [term, hr']
    _ = _ := by
      rw [← Finset.sum_range (fun j : ℕ => if j + 1 ≤ r then
        -((n.choose j : ℤ) * total r (n - j)) else 0), hset, Finset.sum_filter,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp

private theorem card_le_sum (m : Multiset ℕ) (h : ∀ a ∈ m, 0 < a) : m.card ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := h a (by simp)
    have hm := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem card_lt_sum {m : Multiset ℕ} (h : ∀ a ∈ m, 0 < a) {b : ℕ}
    (hb : b ∈ m) (hb' : 1 < b) : m.card < m.sum := by
  have he := Multiset.cons_erase hb
  have hc := card_le_sum (m.erase b) fun a ha => h a (m.erase_subset b ha)
  calc
    m.card = (m.erase b).card + 1 := by simpa only [Multiset.card_cons] using (congrArg Multiset.card he).symm
    _ < b + (m.erase b).sum := by omega
    _ = m.sum := by rw [← Multiset.sum_cons, he]

private theorem bell_vanish {p r : ℕ} (hp : p.Prime) (hrp : r < p) (q : p.Partition)
    (hq : ∀ a ∈ q.parts, a ≤ r) (hc : q.parts.card < p) : (q.parts.bell : ZMod p) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have fac (n : ℕ) (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have h1 : ((q.parts.map Nat.factorial).map (Nat.cast : ℕ → ZMod p)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply] at h
    obtain ⟨a, ha, haa⟩ := h
    have ha' : a < p := (hq a ha).trans_lt hrp
    exact fac a ha' haa
  have h2 : (∏ j ∈ q.parts.toFinset.erase 0, ((q.parts.count j).factorial : ZMod p)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j _ => fac _ ((Multiset.count_le_card j _).trans_lt hc)
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (Multiset.bell_mul_eq q.parts)
  push_cast at h
  rw [q.parts_sum, (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_factorial.mpr le_rfl)] at h
  exact ((_root_.mul_eq_zero.mp ((_root_.mul_eq_zero.mp h).resolve_right h2))).resolve_right h1

end OMA.Mo270785Congruence

open OMA.Mo270785Congruence

theorem OMA.solution : OMA.R_mo_270785_R1.H1 := by
  classical
  intro r hr a ha hrec p hp hrp
  have ha' (n : ℕ) : a n = total r n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [ha, total_zero]
      | succ n =>
        rw [hrec, total_succ _ _ (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih (n - i) (by omega)]
  rw [ha']
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have hs : Odd p := hp.odd_of_ne_two (by omega)
  let u : p.Partition := ⟨Multiset.replicate p 1,
    fun hb => by rw [(Multiset.mem_replicate.mp hb).2]; decide, by simp⟩
  have hu : u.parts = Multiset.replicate p 1 := rfl
  have hgood : ∀ b ∈ u.parts, b ≤ r := by
    intro b hb
    rw [hu] at hb
    rw [(Multiset.mem_replicate.mp hb).2]
    omega
  have hbell : u.parts.bell = 1 := by
    rw [hu]
    exact Nat.uniformBell_one_right p
  have huval : ((sign r u.parts * (u.parts.bell : ℤ) : ℤ) : ZMod p) = -1 := by
    rw [hbell]
    rw [sign, if_pos hgood, hu, Multiset.card_replicate, hs.neg_one_pow]
    norm_num
  have hbad (q : p.Partition) (hqu : q ≠ u) :
      ((sign r q.parts * (q.parts.bell : ℤ) : ℤ) : ZMod p) = 0 := by
    by_cases hq : ∀ b ∈ q.parts, b ≤ r
    · have hnb : ¬ ∀ b ∈ q.parts, b = 1 := by
        intro hb
        have hre := Multiset.eq_replicate_card.mpr hb
        have hcard : q.parts.card = p := by
          simpa using (congrArg Multiset.sum hre.symm).trans q.parts_sum
        exact hqu (Nat.Partition.ext (hre.trans ((congrArg (fun k => Multiset.replicate k 1) hcard).trans hu.symm)))
      push Not at hnb
      obtain ⟨b, hb, hb'⟩ := hnb
      have hb₁ := q.parts_pos hb
      have hc := card_lt_sum (fun _ hd => q.parts_pos hd) hb (by omega : 1 < b)
      rw [q.parts_sum] at hc
      push_cast
      rw [bell_vanish hp hrp q hq hc, mul_zero]
    · simp [sign, hq]
  unfold total
  rw [Int.cast_sum, Finset.sum_eq_single u (fun q _ hn => hbad q hn) (by simp), huval, neg_add_cancel]
