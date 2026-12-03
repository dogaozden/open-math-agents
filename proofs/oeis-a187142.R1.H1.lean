import OMAReductions.R_oeis_a187142_R1
import Mathlib.Tactic.IntervalCases

/-! Replay square-root continued fractions up to the last listed minimizer. -/

namespace A187142Certificate
open OMA.S_oeis_a187142

open GenContFract

private abbrev St := Option (ℕ × ℕ)
private def start : St := some (0, 1)
private def dig (k : ℕ) (p : ℕ × ℕ) : ℕ := (k.sqrt + p.1) / p.2
private def newM (k : ℕ) (p : ℕ × ℕ) : ℕ := p.2 * dig k p - p.1
private def newD (k : ℕ) (p : ℕ × ℕ) : ℕ := (k - newM k p ^ 2) / p.2
private def step (k : ℕ) : St → St
  | none => none
  | some p => if newM k p ^ 2 = k then none else some (newM k p, newD k p)

private def valid (k : ℕ) : St → Bool
  | none => true
  | some p => decide (0 < p.2 ∧ p.1 ≤ p.2 * dig k p ∧
      k = newM k p ^ 2 + p.2 * newD k p ∧
      (newM k p ^ 2 = k ∨ 0 < newD k p))

private theorem facts_of_valid {k : ℕ} {p : ℕ × ℕ} (h : valid k (some p) = true) :
    0 < p.2 ∧ p.1 ≤ p.2 * dig k p ∧ k = newM k p ^ 2 + p.2 * newD k p ∧
      (newM k p ^ 2 = k ∨ 0 < newD k p) := of_decide_eq_true h

private noncomputable def val (k : ℕ) (p : ℕ × ℕ) : ℝ :=
  (Real.sqrt k + p.1) / p.2

private theorem root_bounds (k : ℕ) : (k.sqrt : ℝ) ≤ Real.sqrt k ∧
    Real.sqrt k < (k.sqrt : ℝ) + 1 := by
  have h0 := Real.sqrt_nonneg (k : ℝ)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  have hL : (k.sqrt : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have hU : (k : ℝ) < ((k.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' k
  constructor
  · by_contra! h
    have hh := pow_lt_pow_left₀ h h0 (by decide : 2 ≠ 0)
    linarith
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (k.sqrt : ℝ) + 1) h 2
    linarith

private theorem floor_val (k : ℕ) (p : ℕ × ℕ) (hp : 0 < p.2) :
    ⌊val k p⌋ = (dig k p : ℤ) := by
  have H := Nat.div_add_mod (k.sqrt + p.1) p.2
  have hlo : dig k p * p.2 ≤ k.sqrt + p.1 := by
    dsimp [dig]
    rw [mul_comm]
    omega
  have hhi : k.sqrt + p.1 + 1 ≤ (dig k p + 1) * p.2 := by
    have hm := Nat.mod_lt (k.sqrt + p.1) hp
    dsimp [dig]
    rw [Nat.add_mul, one_mul, mul_comm ((k.sqrt + p.1) / p.2)]
    omega
  have hL : (dig k p : ℝ) * p.2 ≤ (k.sqrt : ℝ) + p.1 := by exact_mod_cast hlo
  have hU : (k.sqrt : ℝ) + p.1 + 1 ≤ ((dig k p : ℝ) + 1) * p.2 := by exact_mod_cast hhi
  have hd : (0 : ℝ) < p.2 := by exact_mod_cast hp
  obtain ⟨hl, hu⟩ := root_bounds k
  apply Int.floor_eq_iff.mpr
  push_cast
  unfold val
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

private theorem frac_val (k : ℕ) (p : ℕ × ℕ) (hp : 0 < p.2)
    (hm : p.1 ≤ p.2 * dig k p) :
    Int.fract (val k p) = (Real.sqrt k - newM k p) / p.2 := by
  have hd : (p.2 : ℝ) ≠ 0 := by positivity
  rw [Int.fract, floor_val k p hp]
  push_cast
  have hc : (newM k p : ℝ) = (p.2 : ℝ) * dig k p - p.1 := by
    unfold newM
    push_cast [Nat.cast_sub hm]
    rfl
  rw [hc]
  unfold val
  field_simp [hd]
  ring

private theorem new_root (k : ℕ) (p : ℕ × ℕ) (h : newM k p ^ 2 = k) :
    Real.sqrt k = newM k p := by
  have hc : ((newM k p : ℝ)^2) = k := by exact_mod_cast h
  rw [← hc, Real.sqrt_sq (by positivity)]

private theorem next_real (k : ℕ) (p : ℕ × ℕ) (h : valid k (some p) = true)
    (hne : newM k p ^ 2 ≠ k) :
    Int.fract (val k p) ≠ 0 ∧ (Int.fract (val k p))⁻¹ = val k (newM k p, newD k p) := by
  obtain ⟨hd, hm, he, he'⟩ : 0 < p.2 ∧ p.1 ≤ p.2 * dig k p ∧
      k = newM k p ^ 2 + p.2 * newD k p ∧
      (newM k p ^ 2 = k ∨ 0 < newD k p) := of_decide_eq_true h
  have hd' := he'.resolve_left hne
  have hpr : (p.2 : ℝ) ≠ 0 := by positivity
  have hd'r : (newD k p : ℝ) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  have hc : (k : ℝ) = (newM k p : ℝ)^2 + (p.2 : ℝ) * newD k p := by exact_mod_cast he
  have hr : Real.sqrt k - (newM k p : ℝ) ≠ 0 := by
    intro hz
    have hl : Real.sqrt k = (newM k p : ℝ) := by linarith
    rw [hl] at hs
    exact hne (by exact_mod_cast hs)
  rw [frac_val k p hd hm]
  refine ⟨div_ne_zero hr hpr, ?_⟩
  unfold val
  dsimp only
  rw [inv_div]
  apply (div_eq_div_iff hr hd'r).2
  nlinarith only [hs,hc]

private noncomputable def liftPair (k : ℕ) (p : ℕ × ℕ) : IntFractPair ℝ :=
  IntFractPair.of (val k p)

private theorem stream_step (k z : ℕ) (q : St) (hq : valid k q = true)
    (hs : IntFractPair.stream (Real.sqrt k) z = q.map (liftPair k)) :
    IntFractPair.stream (Real.sqrt k) (z + 1) = (step k q).map (liftPair k) := by
  cases q with
  | none => exact IntFractPair.succ_nth_stream_eq_none_iff.mpr (Or.inl hs)
  | some p =>
    by_cases hz : newM k p ^ 2 = k
    · have hp := facts_of_valid hq
      have hf : (liftPair k p).fr = 0 := by
        change Int.fract (val k p) = 0
        rw [frac_val k p hp.1 hp.2.1, new_root k p hz, sub_self, zero_div]
      simpa [step,hz] using IntFractPair.stream_eq_none_of_fr_eq_zero hs hf
    · obtain ⟨hn, he⟩ := next_real k p hq hz
      have hs' := IntFractPair.stream_succ_of_some hs hn
      change IntFractPair.stream (Real.sqrt k) (z + 1) =
        some (IntFractPair.of ((Int.fract (val k p))⁻¹)) at hs'
      simpa [step, hz, liftPair, he] using hs'

private def atStep (f : St → St) (s : St) : ℕ → St
  | 0 => s
  | n+1 => f (atStep f s n)

private theorem atStep_shift (f : St → St) (s : St) (n : ℕ) :
    atStep f (f s) n = atStep f s (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private def trace (f : St → St) (s : St) : ℕ → List St
  | 0 => []
  | n+1 => s :: trace f (f s) n

private theorem mem_trace {f : St → St} {s q : St} {n : ℕ} :
    q ∈ trace f s n ↔ ∃ z < n, atStep f s z = q := by
  induction n generalizing s with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace, List.mem_cons, ih]
    constructor
    · rintro (hh | ⟨z,hz,he⟩)
      · exact ⟨0, by omega, hh.symm⟩
      · exact ⟨z+1, by omega, (atStep_shift f s z).symm.trans he⟩
    · rintro ⟨z,hz,he⟩
      cases z with
      | zero => exact Or.inl he.symm
      | succ z => exact Or.inr ⟨z, by omega, (atStep_shift f s z).trans he⟩

private def checked (k n : ℕ) : Bool :=
  let tr := trace (step k) start n
  decide (atStep (step k) start n ∈ tr) && tr.all (valid k)

private theorem valid_trace {k n : ℕ} (h : checked k n = true) :
    ∀ z, atStep (step k) start z ∈ trace (step k) start n := by
  obtain ⟨hclose, _⟩ := Bool.and_eq_true_iff.mp h
  have hlast : atStep (step k) start n ∈ trace (step k) start n := of_decide_eq_true hclose
  have hn : 0 < n := by obtain ⟨m,hm,_⟩ := mem_trace.mp hlast; omega
  intro z
  induction z with
  | zero => exact mem_trace.mpr ⟨0, hn, rfl⟩
  | succ z ih =>
    obtain ⟨j,hj,hq⟩ := mem_trace.mp ih
    change step k (atStep (step k) start z) ∈ _
    rw [← hq]
    change atStep (step k) start (j + 1) ∈ _
    by_cases hjn : j + 1 = n
    · simpa only [hjn] using hlast
    · exact mem_trace.mpr ⟨j+1, by omega, rfl⟩

private theorem stream_correct {k n : ℕ} (h : checked k n = true) (z : ℕ) :
    IntFractPair.stream (Real.sqrt k) z = (atStep (step k) start z).map (liftPair k) := by
  induction z with
  | zero => simp [atStep, start, liftPair, val, IntFractPair.stream]
  | succ z ih =>
    apply stream_step k z _ _ ih
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (valid_trace h z)

private def digits (k n : ℕ) : Finset ℕ :=
  ((trace (step k) start n).filterMap (fun q => q.map (dig k))).toFinset

private theorem some_valid {k n z : ℕ} {p : ℕ × ℕ} (h : checked k n = true)
    (hp : atStep (step k) start z = some p) : 0 < p.2 := by
  have ht := valid_trace h z
  rw [hp] at ht
  exact (facts_of_valid (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ ht)).1

private def cfHead (q : GenContFract ℝ) : ℝ := let ⟨b, _⟩ := q; b

private theorem cf_head (k : ℕ) : cfHead (GenContFract.of (Real.sqrt k)) = (k.sqrt : ℝ) := by
  change (⌊Real.sqrt (k : ℝ)⌋ : ℝ) = _
  have he := floor_val k (0,1) (by decide)
  have hf : ⌊Real.sqrt (k : ℝ)⌋ = (k.sqrt : ℤ) := by
    simpa only [val, dig, Nat.add_zero, Nat.div_one, Nat.cast_zero, Nat.cast_one, add_zero, div_one] using he
  exact_mod_cast hf

private theorem terms_eq {k n : ℕ} (h : checked k n = true) :
    cfTerms k = (fun x : ℕ => (x : ℝ)) '' (digits k n : Set ℕ) := by
  ext b
  unfold cfTerms
  change b ∈ insert (cfHead (GenContFract.of (Real.sqrt k))) _ ↔ _
  simp only [Set.mem_insert_iff, Set.mem_ofPred, Set.mem_image, Finset.mem_coe,
    digits, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro (he | ⟨z,q,hq,hb⟩)
    · refine ⟨k.sqrt, ⟨start, valid_trace h 0, by simp [start,dig]⟩, ?_⟩
      rw [he, cf_head]
    · obtain ⟨p,hp,he⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hq
      have hh := stream_correct h (z+1)
      cases hs : atStep (step k) start (z + 1) with
      | none => simp [hs,hp] at hh
      | some t =>
        have ht := valid_trace h (z+1)
        rw [hs] at ht
        have hv : p = liftPair k t := by simpa [hp,hs] using hh
        have he' : (p.b : ℝ) = ((dig k t : ℕ) : ℝ) := by
          rw [hv]
          change (⌊val k t⌋ : ℝ) = _
          exact_mod_cast floor_val k t (some_valid h hs)
        refine ⟨dig k t, ⟨some t, ht, rfl⟩, ?_⟩
        rw [← he', he, hb]
  · rintro ⟨a,⟨q,hq,ha⟩,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_trace.mp hq
    cases q with
    | none => simp at ha
    | some t =>
      have ha' : dig k t = a := Option.some.inj ha
      have hb : ((liftPair k t).b : ℝ) = (a : ℝ) := by
        rw [← ha']
        change (⌊val k t⌋ : ℝ) = _
        exact_mod_cast floor_val k t (some_valid h hj)
      cases j with
      | zero =>
        have ht : (0, 1) = t := Option.some.inj hj
        subst t
        left
        rw [cf_head, ← ha']
        simp [dig]
      | succ j =>
        right
        have hs : IntFractPair.stream (Real.sqrt k) (j + 1) = some (liftPair k t) := by
          simpa only [hj,Option.map_some] using stream_correct h (j+1)
        exact ⟨j, ⟨1, (liftPair k t).b⟩, get?_of_eq_some_of_succ_get?_intFractPair_stream hs, hb⟩

private theorem count_correct {k n r : ℕ} (h : checked k n = true) (hc : (digits k n).card = r) :
    (cfTerms k).ncard = r := by
  rw [terms_eq h, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset, hc]

private def minimumFor : ℕ → Option ℕ
  | 2 => some 2
  | 3 => some 7
  | 4 => some 14
  | 5 => some 19
  | 6 => some 61
  | 7 => some 94
  | 8 => some 151
  | 9 => some 211
  | 10 => some 436
  | 11 => some 604
  | 12 => some 844
  | 13 => some 919
  | _ => none

private def lowerOK (r k : ℕ) : Bool :=
  match minimumFor r with
  | none => true
  | some m => decide (m ≤ k)

private def validRow (k x : ℕ) : Bool :=
  (checked k (x % 64) && decide ((digits k (x % 64)).card = x / 64)) && lowerOK (x / 64) k

private theorem row_sound {k x : ℕ} (h : validRow k x = true) :
    let r := x / 64
    (cfTerms k).ncard = r ∧ ∀ m, minimumFor r = some m → m ≤ k := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h0
  refine ⟨count_correct hc (of_decide_eq_true hd), fun m hm => ?_⟩
  unfold lowerOK at h1
  rw [hm] at h1
  exact of_decide_eq_true h1

private def getRow (w j : ℕ) : ℕ := (w >>> (10*j)) % 1024
private def verifyBlock (b w : ℕ) : Bool :=
  (List.range 32).all fun j => if 32*b+j+1 ≤ 919 then validRow (32*b+j+1) (getRow w j) else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert0 : verifyBlock 0 411467396389330893266889472413058291207420516003857170727366735491645848198146162467790721779778 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert1 : verifyBlock 1 138068781415226466106265662892149606237463010137504428738595875955598984739386653077028782478597 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert2 : verifyBlock 2 544958975233751165337693538474147097094127345991190361465541855459507430213180917015522183351426 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert3 : verifyBlock 3 545235606176985353832012387364003393359164693463841325304002896115899723993551049700689627583756 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert4 : verifyBlock 4 553314499087761367180580803374217937497726168650231623381154136719259975993197845400659978031499 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert5 : verifyBlock 5 545243901526368234385514541825343273133038443656261461212356092540543533124441528497956462013771 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert6 : verifyBlock 6 407287529985500659083171459577716706991990432946762243402157470775372288705929286994568093635982 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert7 : verifyBlock 7 138068781560926766647510262077024459223891514646628140930244811441332507188028758568645566793794 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert8 : verifyBlock 8 407287796551264189374889416152366875104883815138722363433388267167694007936436021099798700625026 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert9 : verifyBlock 9 545370050811604708656161221678358822318523114559918187365039764972443511233189411832850833082434 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert10 : verifyBlock 10 820447318830102869318379085766889365488161797941578301867715142913846729065618067397865993671941 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert11 : verifyBlock 11 686810155578516457323647261047006431402173262160949781301881467087419021219142559809610227985744 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert12 : verifyBlock 12 687217149254038338397585297590640347986632749429783142331992648966202737614244008644133864682833 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert13 : verifyBlock 13 407153491300424563224802195813807933467401926842590085761193011904127263062313138268078825807315 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert14 : verifyBlock 14 545236434249177905196491341570096474656083888295425695912250210541612022244950230860297900729746 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert15 : verifyBlock 15 829068055354576422708913563821870313046280038960403625198275275033221571888479411611882237465934 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert16 : verifyBlock 16 545101313800588981180747392862167622080879127456545635985293627567022478761350611957870528568721 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert17 : verifyBlock 17 138068781152966943889358565883441731109466337159479898197473169934956536205991787842140430933319 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert18 : verifyBlock 18 553864777293721867232763607256146958210094622397329664630670028648781922961191169398245623467138 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert19 : verifyBlock 19 962428985515412797357584682766692976539273145457580293457912307585195182528732229349763706136973 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert20 : verifyBlock 20 545101437134930844253642656482209187904156778763340728544060543741849314121779560721965586390486 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert21 : verifyBlock 21 686943919613214880682692093399174833417493770506837618179042893088178020678929550180915164223008 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert22 : verifyBlock 22 686667284557217102576246573130617671297803218572496642878093144283824666576773476199523788531083 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert23 : verifyBlock 23 686948968573271102648072953048172617222809089843184394215142619697336863145281246785056667799055 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert24 : verifyBlock 24 686801327355849046431043526057307794274947729300255750727239772565267783404042295459589532161638 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert25 : verifyBlock 25 828933873438056276479058002292966941283029400900373299431351252025712081035290614630385775425109 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert26 : verifyBlock 26 829069014062958105341273337804690355953649981898445222328427023946569519930099730010500989607375 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert27 : verifyBlock 27 544958569690085316789427227312755538898152603978382814408964647718201314395735083803019987723668 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert28 : verifyBlock 28 1505352745412684040226234301498694852502339450077420769868628207342853 = true := by decide +kernel

private theorem allBlocks (b : ℕ) (hb : b < 29) :
    ∃ w, verifyBlock b w = true := by
  interval_cases b
  · exact ⟨_,cert0⟩
  · exact ⟨_,cert1⟩
  · exact ⟨_,cert2⟩
  · exact ⟨_,cert3⟩
  · exact ⟨_,cert4⟩
  · exact ⟨_,cert5⟩
  · exact ⟨_,cert6⟩
  · exact ⟨_,cert7⟩
  · exact ⟨_,cert8⟩
  · exact ⟨_,cert9⟩
  · exact ⟨_,cert10⟩
  · exact ⟨_,cert11⟩
  · exact ⟨_,cert12⟩
  · exact ⟨_,cert13⟩
  · exact ⟨_,cert14⟩
  · exact ⟨_,cert15⟩
  · exact ⟨_,cert16⟩
  · exact ⟨_,cert17⟩
  · exact ⟨_,cert18⟩
  · exact ⟨_,cert19⟩
  · exact ⟨_,cert20⟩
  · exact ⟨_,cert21⟩
  · exact ⟨_,cert22⟩
  · exact ⟨_,cert23⟩
  · exact ⟨_,cert24⟩
  · exact ⟨_,cert25⟩
  · exact ⟨_,cert26⟩
  · exact ⟨_,cert27⟩
  · exact ⟨_,cert28⟩

private theorem covered (k : ℕ) (hk : 0 < k) (hub : k ≤ 919) :
    ∃ r, (cfTerms k).ncard = r ∧ ∀ m, minimumFor r = some m → m ≤ k := by
  have hb : (k-1)/32 < 29 := by omega
  obtain ⟨w, hw⟩ := allBlocks ((k-1)/32) hb
  have hj : (k-1)%32 < 32 := Nat.mod_lt _ (by decide)
  have he : 32*((k-1)/32)+(k-1)%32+1 = k := by omega
  have h := List.all_eq_true.mp hw ((k-1)%32) (List.mem_range.mpr hj)
  rw [he, if_pos hub] at h
  exact ⟨_, row_sound h⟩

private theorem at_minimum {n m : ℕ} (hm : 0 < m) (hm' : m ≤ 919)
    (hr : minimumFor n = some m) (ha : (cfTerms m).ncard = n) : a n = m := by
  let S := {k : ℕ | 0 < k ∧ (cfTerms k).ncard = n}
  have hw : m ∈ S := ⟨hm,ha⟩
  change sInf S = m
  have hle : sInf S ≤ m := Nat.sInf_le hw
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨m, hw⟩
  obtain ⟨r,hcount,hlow⟩ := covered (sInf S) hs.1 (hle.trans hm')
  have he : r = n := hcount.symm.trans hs.2
  exact le_antisymm hle (hlow m (he.symm ▸ hr))

end A187142Certificate

open A187142Certificate in
theorem OMA.solution : OMA.R_oeis_a187142_R1.H1 := by
  intro n hn hu
  interval_cases n
  · have hc : checked 2 2 = true := by decide +kernel
    have hd : (digits 2 2).card = 2 := by decide +kernel
    have he := at_minimum (n := 2) (m := 2) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨2, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 7 5 = true := by decide +kernel
    have hd : (digits 7 5).card = 3 := by decide +kernel
    have he := at_minimum (n := 3) (m := 7) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨7, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 14 5 = true := by decide +kernel
    have hd : (digits 14 5).card = 4 := by decide +kernel
    have he := at_minimum (n := 4) (m := 14) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨7, by norm_num, Or.inr (Or.inl (by decide))⟩
  · have hc : checked 19 7 = true := by decide +kernel
    have hd : (digits 19 7).card = 5 := by decide +kernel
    have he := at_minimum (n := 5) (m := 19) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨19, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 61 12 = true := by decide +kernel
    have hd : (digits 61 12).card = 6 := by decide +kernel
    have he := at_minimum (n := 6) (m := 61) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨61, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 94 17 = true := by decide +kernel
    have hd : (digits 94 17).card = 7 := by decide +kernel
    have he := at_minimum (n := 7) (m := 94) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨47, by norm_num, Or.inr (Or.inl (by decide))⟩
  · have hc : checked 151 21 = true := by decide +kernel
    have hd : (digits 151 21).card = 8 := by decide +kernel
    have he := at_minimum (n := 8) (m := 151) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨151, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 211 27 = true := by decide +kernel
    have hd : (digits 211 27).card = 9 := by decide +kernel
    have he := at_minimum (n := 9) (m := 211) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨211, by norm_num, Or.inl (by decide)⟩
  · have hc : checked 436 31 = true := by decide +kernel
    have hd : (digits 436 31).card = 10 := by decide +kernel
    have he := at_minimum (n := 10) (m := 436) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨109, by norm_num, Or.inr (Or.inr (by decide))⟩
  · have hc : checked 604 45 = true := by decide +kernel
    have hd : (digits 604 45).card = 11 := by decide +kernel
    have he := at_minimum (n := 11) (m := 604) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨151, by norm_num, Or.inr (Or.inr (by decide))⟩
  · have hc : checked 844 49 = true := by decide +kernel
    have hd : (digits 844 49).card = 12 := by decide +kernel
    have he := at_minimum (n := 12) (m := 844) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨211, by norm_num, Or.inr (Or.inr (by decide))⟩
  · have hc : checked 919 61 = true := by decide +kernel
    have hd : (digits 919 61).card = 13 := by decide +kernel
    have he := at_minimum (n := 13) (m := 919) (by decide) (by decide) (by decide) (count_correct hc hd)
    rw [he]
    exact ⟨919, by norm_num, Or.inl (by decide)⟩

