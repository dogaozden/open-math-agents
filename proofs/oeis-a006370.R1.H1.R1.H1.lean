import OMAReductions.R_oeis_a006370_R1_H1_R1
import Mathlib

open OMA.S_oeis_a006370

/-! Stopping-time certificates: for `n = 2^s q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.Ccol.sE {v w : ℕ} (h : v = 2 * w) : collatzStep v = w := by
  subst h; unfold collatzStep; rw [if_pos (even_two_mul w)]; omega

lemma OMA.Ccol.sO {v w : ℕ} (h : v = 2 * w + 1) : collatzStep v = 3 * v + 1 := by
  subst h; unfold collatzStep; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w)]

lemma OMA.Ccol.d7_7 (n : ℕ) (h : n % 128 = 7) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 7 := ⟨n / 128, by omega⟩
  · have e0 : collatzStep^[0] n = 128 * q + 7 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 384 * q + 22 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 128 * q + 7) (w := 64 * q + 3) (by ring)]; ring
    have e2 : collatzStep^[2] n = 192 * q + 11 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 384 * q + 22) (w := 192 * q + 11) (by ring)]
    have e3 : collatzStep^[3] n = 576 * q + 34 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 192 * q + 11) (w := 96 * q + 5) (by ring)]; ring
    have e4 : collatzStep^[4] n = 288 * q + 17 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 576 * q + 34) (w := 288 * q + 17) (by ring)]
    have e5 : collatzStep^[5] n = 864 * q + 52 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 288 * q + 17) (w := 144 * q + 8) (by ring)]; ring
    have e6 : collatzStep^[6] n = 432 * q + 26 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 864 * q + 52) (w := 432 * q + 26) (by ring)]
    have e7 : collatzStep^[7] n = 216 * q + 13 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 432 * q + 26) (w := 216 * q + 13) (by ring)]
    have e8 : collatzStep^[8] n = 648 * q + 40 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 216 * q + 13) (w := 108 * q + 6) (by ring)]; ring
    have e9 : collatzStep^[9] n = 324 * q + 20 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 648 * q + 40) (w := 324 * q + 20) (by ring)]
    have e10 : collatzStep^[10] n = 162 * q + 10 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 324 * q + 20) (w := 162 * q + 10) (by ring)]
    have e11 : collatzStep^[11] n = 81 * q + 5 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 162 * q + 10) (w := 81 * q + 5) (by ring)]
    exact ⟨11, by rw [e11]; omega⟩
lemma OMA.Ccol.d8_39 (n : ℕ) (h : n % 256 = 39) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 39 := ⟨n / 256, by omega⟩
  · have e0 : collatzStep^[0] n = 256 * q + 39 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 768 * q + 118 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 256 * q + 39) (w := 128 * q + 19) (by ring)]; ring
    have e2 : collatzStep^[2] n = 384 * q + 59 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 768 * q + 118) (w := 384 * q + 59) (by ring)]
    have e3 : collatzStep^[3] n = 1152 * q + 178 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 384 * q + 59) (w := 192 * q + 29) (by ring)]; ring
    have e4 : collatzStep^[4] n = 576 * q + 89 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 1152 * q + 178) (w := 576 * q + 89) (by ring)]
    have e5 : collatzStep^[5] n = 1728 * q + 268 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 576 * q + 89) (w := 288 * q + 44) (by ring)]; ring
    have e6 : collatzStep^[6] n = 864 * q + 134 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 1728 * q + 268) (w := 864 * q + 134) (by ring)]
    have e7 : collatzStep^[7] n = 432 * q + 67 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 864 * q + 134) (w := 432 * q + 67) (by ring)]
    have e8 : collatzStep^[8] n = 1296 * q + 202 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 432 * q + 67) (w := 216 * q + 33) (by ring)]; ring
    have e9 : collatzStep^[9] n = 648 * q + 101 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 1296 * q + 202) (w := 648 * q + 101) (by ring)]
    have e10 : collatzStep^[10] n = 1944 * q + 304 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 648 * q + 101) (w := 324 * q + 50) (by ring)]; ring
    have e11 : collatzStep^[11] n = 972 * q + 152 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 1944 * q + 304) (w := 972 * q + 152) (by ring)]
    have e12 : collatzStep^[12] n = 486 * q + 76 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 972 * q + 152) (w := 486 * q + 76) (by ring)]
    have e13 : collatzStep^[13] n = 243 * q + 38 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 486 * q + 76) (w := 243 * q + 38) (by ring)]
    exact ⟨13, by rw [e13]; omega⟩
lemma OMA.Ccol.d8_199 (n : ℕ) (h : n % 256 = 199) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 199 := ⟨n / 256, by omega⟩
  · have e0 : collatzStep^[0] n = 256 * q + 199 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 768 * q + 598 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 256 * q + 199) (w := 128 * q + 99) (by ring)]; ring
    have e2 : collatzStep^[2] n = 384 * q + 299 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 768 * q + 598) (w := 384 * q + 299) (by ring)]
    have e3 : collatzStep^[3] n = 1152 * q + 898 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 384 * q + 299) (w := 192 * q + 149) (by ring)]; ring
    have e4 : collatzStep^[4] n = 576 * q + 449 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 1152 * q + 898) (w := 576 * q + 449) (by ring)]
    have e5 : collatzStep^[5] n = 1728 * q + 1348 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 576 * q + 449) (w := 288 * q + 224) (by ring)]; ring
    have e6 : collatzStep^[6] n = 864 * q + 674 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 1728 * q + 1348) (w := 864 * q + 674) (by ring)]
    have e7 : collatzStep^[7] n = 432 * q + 337 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 864 * q + 674) (w := 432 * q + 337) (by ring)]
    have e8 : collatzStep^[8] n = 1296 * q + 1012 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 432 * q + 337) (w := 216 * q + 168) (by ring)]; ring
    have e9 : collatzStep^[9] n = 648 * q + 506 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 1296 * q + 1012) (w := 648 * q + 506) (by ring)]
    have e10 : collatzStep^[10] n = 324 * q + 253 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 648 * q + 506) (w := 324 * q + 253) (by ring)]
    have e11 : collatzStep^[11] n = 972 * q + 760 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 324 * q + 253) (w := 162 * q + 126) (by ring)]; ring
    have e12 : collatzStep^[12] n = 486 * q + 380 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 972 * q + 760) (w := 486 * q + 380) (by ring)]
    have e13 : collatzStep^[13] n = 243 * q + 190 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 486 * q + 380) (w := 243 * q + 190) (by ring)]
    exact ⟨13, by rw [e13]; omega⟩
lemma OMA.Ccol.d12_231 (n : ℕ) (h : n % 4096 = 231) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 231 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 231 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 694 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 231) (w := 2048 * q + 115) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 347 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 694) (w := 6144 * q + 347) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 1042 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 347) (w := 3072 * q + 173) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 521 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 1042) (w := 9216 * q + 521) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 1564 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 521) (w := 4608 * q + 260) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 782 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 1564) (w := 13824 * q + 782) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 391 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 782) (w := 6912 * q + 391) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 1174 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 391) (w := 3456 * q + 195) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 587 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 1174) (w := 10368 * q + 587) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 1762 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 587) (w := 5184 * q + 293) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 881 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 1762) (w := 15552 * q + 881) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 2644 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 881) (w := 7776 * q + 440) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 1322 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 2644) (w := 23328 * q + 1322) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 661 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 1322) (w := 11664 * q + 661) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 1984 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 661) (w := 5832 * q + 330) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 992 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 1984) (w := 17496 * q + 992) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 496 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 992) (w := 8748 * q + 496) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 248 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 496) (w := 4374 * q + 248) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 124 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 248) (w := 2187 * q + 124) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d10_423 (n : ℕ) (h : n % 1024 = 423) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 423 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 423 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 1270 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 423) (w := 512 * q + 211) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 635 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1270) (w := 1536 * q + 635) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 1906 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 635) (w := 768 * q + 317) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 953 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 1906) (w := 2304 * q + 953) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 2860 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 953) (w := 1152 * q + 476) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 1430 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 2860) (w := 3456 * q + 1430) (by ring)]
    have e7 : collatzStep^[7] n = 1728 * q + 715 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 1430) (w := 1728 * q + 715) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 2146 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 715) (w := 864 * q + 357) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 1073 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 2146) (w := 2592 * q + 1073) (by ring)]
    have e10 : collatzStep^[10] n = 7776 * q + 3220 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 1073) (w := 1296 * q + 536) (by ring)]; ring
    have e11 : collatzStep^[11] n = 3888 * q + 1610 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 3220) (w := 3888 * q + 1610) (by ring)]
    have e12 : collatzStep^[12] n = 1944 * q + 805 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 1610) (w := 1944 * q + 805) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 2416 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 805) (w := 972 * q + 402) (by ring)]; ring
    have e14 : collatzStep^[14] n = 2916 * q + 1208 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 2416) (w := 2916 * q + 1208) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 604 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 1208) (w := 1458 * q + 604) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 302 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 604) (w := 729 * q + 302) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_583 (n : ℕ) (h : n % 1024 = 583) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 583 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 583 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 1750 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 583) (w := 512 * q + 291) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 875 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1750) (w := 1536 * q + 875) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 2626 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 875) (w := 768 * q + 437) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 1313 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 2626) (w := 2304 * q + 1313) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 3940 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 1313) (w := 1152 * q + 656) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 1970 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 3940) (w := 3456 * q + 1970) (by ring)]
    have e7 : collatzStep^[7] n = 1728 * q + 985 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 1970) (w := 1728 * q + 985) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 2956 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 985) (w := 864 * q + 492) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 1478 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 2956) (w := 2592 * q + 1478) (by ring)]
    have e10 : collatzStep^[10] n = 1296 * q + 739 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 2592 * q + 1478) (w := 1296 * q + 739) (by ring)]
    have e11 : collatzStep^[11] n = 3888 * q + 2218 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 1296 * q + 739) (w := 648 * q + 369) (by ring)]; ring
    have e12 : collatzStep^[12] n = 1944 * q + 1109 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 2218) (w := 1944 * q + 1109) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 3328 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 1109) (w := 972 * q + 554) (by ring)]; ring
    have e14 : collatzStep^[14] n = 2916 * q + 1664 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 3328) (w := 2916 * q + 1664) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 832 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 1664) (w := 1458 * q + 832) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 416 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 832) (w := 729 * q + 416) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d12_615 (n : ℕ) (h : n % 4096 = 615) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 615 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 615 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 1846 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 615) (w := 2048 * q + 307) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 923 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 1846) (w := 6144 * q + 923) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 2770 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 923) (w := 3072 * q + 461) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 1385 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 2770) (w := 9216 * q + 1385) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 4156 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 1385) (w := 4608 * q + 692) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 2078 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 4156) (w := 13824 * q + 2078) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 1039 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 2078) (w := 6912 * q + 1039) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 3118 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 1039) (w := 3456 * q + 519) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 1559 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 3118) (w := 10368 * q + 1559) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 4678 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 1559) (w := 5184 * q + 779) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 2339 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 4678) (w := 15552 * q + 2339) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 7018 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 2339) (w := 7776 * q + 1169) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 3509 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 7018) (w := 23328 * q + 3509) (by ring)]
    have e14 : collatzStep^[14] n = 69984 * q + 10528 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 23328 * q + 3509) (w := 11664 * q + 1754) (by ring)]; ring
    have e15 : collatzStep^[15] n = 34992 * q + 5264 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 10528) (w := 34992 * q + 5264) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 2632 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 5264) (w := 17496 * q + 2632) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 1316 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 2632) (w := 8748 * q + 1316) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 658 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 1316) (w := 4374 * q + 658) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 329 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 658) (w := 2187 * q + 329) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_679 (n : ℕ) (h : n % 8192 = 679) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 679 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 679 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 2038 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 679) (w := 4096 * q + 339) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 1019 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 2038) (w := 12288 * q + 1019) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 3058 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1019) (w := 6144 * q + 509) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 1529 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 3058) (w := 18432 * q + 1529) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 4588 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 1529) (w := 9216 * q + 764) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 2294 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 4588) (w := 27648 * q + 2294) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 1147 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 2294) (w := 13824 * q + 1147) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 3442 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 1147) (w := 6912 * q + 573) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 1721 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 3442) (w := 20736 * q + 1721) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 5164 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 1721) (w := 10368 * q + 860) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 2582 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 5164) (w := 31104 * q + 2582) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 1291 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 2582) (w := 15552 * q + 1291) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 3874 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 1291) (w := 7776 * q + 645) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 1937 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 3874) (w := 23328 * q + 1937) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 5812 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 1937) (w := 11664 * q + 968) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 2906 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 5812) (w := 34992 * q + 2906) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 1453 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 2906) (w := 17496 * q + 1453) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 4360 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 1453) (w := 8748 * q + 726) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 2180 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 4360) (w := 26244 * q + 2180) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 1090 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 2180) (w := 13122 * q + 1090) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 545 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1090) (w := 6561 * q + 545) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_935 (n : ℕ) (h : n % 4096 = 935) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 935 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 935 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 2806 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 935) (w := 2048 * q + 467) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 1403 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 2806) (w := 6144 * q + 1403) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 4210 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 1403) (w := 3072 * q + 701) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 2105 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 4210) (w := 9216 * q + 2105) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 6316 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 2105) (w := 4608 * q + 1052) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 3158 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 6316) (w := 13824 * q + 3158) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 1579 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 3158) (w := 6912 * q + 1579) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 4738 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 1579) (w := 3456 * q + 789) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 2369 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 4738) (w := 10368 * q + 2369) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 7108 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 2369) (w := 5184 * q + 1184) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 3554 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 7108) (w := 15552 * q + 3554) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 1777 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 3554) (w := 7776 * q + 1777) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 5332 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 1777) (w := 3888 * q + 888) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 2666 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 5332) (w := 11664 * q + 2666) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 1333 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 2666) (w := 5832 * q + 1333) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 4000 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 1333) (w := 2916 * q + 666) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 2000 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 4000) (w := 8748 * q + 2000) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1000 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 2000) (w := 4374 * q + 1000) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 500 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1000) (w := 2187 * q + 500) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d10_999 (n : ℕ) (h : n % 1024 = 999) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 999 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 999 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 2998 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 999) (w := 512 * q + 499) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 1499 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 2998) (w := 1536 * q + 1499) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 4498 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 1499) (w := 768 * q + 749) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 2249 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 4498) (w := 2304 * q + 2249) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 6748 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 2249) (w := 1152 * q + 1124) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 3374 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 6748) (w := 3456 * q + 3374) (by ring)]
    have e7 : collatzStep^[7] n = 1728 * q + 1687 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 3374) (w := 1728 * q + 1687) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 5062 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 1687) (w := 864 * q + 843) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 2531 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 5062) (w := 2592 * q + 2531) (by ring)]
    have e10 : collatzStep^[10] n = 7776 * q + 7594 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 2531) (w := 1296 * q + 1265) (by ring)]; ring
    have e11 : collatzStep^[11] n = 3888 * q + 3797 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 7594) (w := 3888 * q + 3797) (by ring)]
    have e12 : collatzStep^[12] n = 11664 * q + 11392 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 3888 * q + 3797) (w := 1944 * q + 1898) (by ring)]; ring
    have e13 : collatzStep^[13] n = 5832 * q + 5696 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 11664 * q + 11392) (w := 5832 * q + 5696) (by ring)]
    have e14 : collatzStep^[14] n = 2916 * q + 2848 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 5696) (w := 2916 * q + 2848) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 1424 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 2848) (w := 1458 * q + 1424) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 712 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 1424) (w := 729 * q + 712) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1191 (n : ℕ) (h : n % 8192 = 1191) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1191 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 3574 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1191) (w := 4096 * q + 595) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 1787 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3574) (w := 12288 * q + 1787) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 5362 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1787) (w := 6144 * q + 893) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 2681 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 5362) (w := 18432 * q + 2681) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 8044 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2681) (w := 9216 * q + 1340) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 4022 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 8044) (w := 27648 * q + 4022) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 2011 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 4022) (w := 13824 * q + 2011) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 6034 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 2011) (w := 6912 * q + 1005) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 3017 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 6034) (w := 20736 * q + 3017) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 9052 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 3017) (w := 10368 * q + 1508) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 4526 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 9052) (w := 31104 * q + 4526) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 2263 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 4526) (w := 15552 * q + 2263) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 6790 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 2263) (w := 7776 * q + 1131) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 3395 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 6790) (w := 23328 * q + 3395) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 10186 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 3395) (w := 11664 * q + 1697) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 5093 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 10186) (w := 34992 * q + 5093) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 15280 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 5093) (w := 17496 * q + 2546) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 7640 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 15280) (w := 52488 * q + 7640) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 3820 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 7640) (w := 26244 * q + 3820) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 1910 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 3820) (w := 13122 * q + 1910) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 955 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1910) (w := 6561 * q + 955) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1703 (n : ℕ) (h : n % 4096 = 1703) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1703 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1703 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 5110 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1703) (w := 2048 * q + 851) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 2555 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 5110) (w := 6144 * q + 2555) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 7666 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2555) (w := 3072 * q + 1277) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 3833 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 7666) (w := 9216 * q + 3833) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 11500 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 3833) (w := 4608 * q + 1916) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 5750 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 11500) (w := 13824 * q + 5750) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 2875 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 5750) (w := 6912 * q + 2875) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 8626 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 2875) (w := 3456 * q + 1437) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 4313 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 8626) (w := 10368 * q + 4313) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 12940 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 4313) (w := 5184 * q + 2156) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 6470 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 12940) (w := 15552 * q + 6470) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 3235 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 6470) (w := 7776 * q + 3235) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 9706 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 3235) (w := 3888 * q + 1617) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 4853 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 9706) (w := 11664 * q + 4853) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 14560 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 4853) (w := 5832 * q + 2426) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 7280 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 14560) (w := 17496 * q + 7280) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 3640 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 7280) (w := 8748 * q + 3640) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1820 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3640) (w := 4374 * q + 1820) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 910 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1820) (w := 2187 * q + 910) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2663 (n : ℕ) (h : n % 8192 = 2663) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2663 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2663 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 7990 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2663) (w := 4096 * q + 1331) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3995 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 7990) (w := 12288 * q + 3995) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 11986 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3995) (w := 6144 * q + 1997) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 5993 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 11986) (w := 18432 * q + 5993) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 17980 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 5993) (w := 9216 * q + 2996) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 8990 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 17980) (w := 27648 * q + 8990) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 4495 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 8990) (w := 13824 * q + 4495) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 13486 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 4495) (w := 6912 * q + 2247) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 6743 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 13486) (w := 20736 * q + 6743) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 20230 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 6743) (w := 10368 * q + 3371) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 10115 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 20230) (w := 31104 * q + 10115) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 30346 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 10115) (w := 15552 * q + 5057) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 15173 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 30346) (w := 46656 * q + 15173) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 45520 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 15173) (w := 23328 * q + 7586) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 22760 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 45520) (w := 69984 * q + 22760) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 11380 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 22760) (w := 34992 * q + 11380) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 5690 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 11380) (w := 17496 * q + 5690) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 2845 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 5690) (w := 8748 * q + 2845) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 8536 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 2845) (w := 4374 * q + 1422) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 4268 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 8536) (w := 13122 * q + 4268) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2134 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 4268) (w := 6561 * q + 2134) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_3143 (n : ℕ) (h : n % 4096 = 3143) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3143 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 3143 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 9430 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3143) (w := 2048 * q + 1571) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 4715 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 9430) (w := 6144 * q + 4715) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 14146 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 4715) (w := 3072 * q + 2357) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 7073 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 14146) (w := 9216 * q + 7073) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 21220 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 7073) (w := 4608 * q + 3536) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 10610 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 21220) (w := 13824 * q + 10610) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 5305 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 10610) (w := 6912 * q + 5305) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 15916 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 5305) (w := 3456 * q + 2652) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 7958 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 15916) (w := 10368 * q + 7958) (by ring)]
    have e10 : collatzStep^[10] n = 5184 * q + 3979 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 7958) (w := 5184 * q + 3979) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 11938 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 3979) (w := 2592 * q + 1989) (by ring)]; ring
    have e12 : collatzStep^[12] n = 7776 * q + 5969 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 11938) (w := 7776 * q + 5969) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 17908 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 5969) (w := 3888 * q + 2984) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 8954 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 17908) (w := 11664 * q + 8954) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 4477 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 8954) (w := 5832 * q + 4477) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 13432 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 4477) (w := 2916 * q + 2238) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 6716 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 13432) (w := 8748 * q + 6716) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3358 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 6716) (w := 4374 * q + 3358) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1679 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3358) (w := 2187 * q + 1679) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_3559 (n : ℕ) (h : n % 4096 = 3559) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3559 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 3559 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 10678 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3559) (w := 2048 * q + 1779) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 5339 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 10678) (w := 6144 * q + 5339) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 16018 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 5339) (w := 3072 * q + 2669) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 8009 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 16018) (w := 9216 * q + 8009) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 24028 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 8009) (w := 4608 * q + 4004) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 12014 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 24028) (w := 13824 * q + 12014) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 6007 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 12014) (w := 6912 * q + 6007) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 18022 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 6007) (w := 3456 * q + 3003) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 9011 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 18022) (w := 10368 * q + 9011) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 27034 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 9011) (w := 5184 * q + 4505) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 13517 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 27034) (w := 15552 * q + 13517) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 40552 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 13517) (w := 7776 * q + 6758) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 20276 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 40552) (w := 23328 * q + 20276) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 10138 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 20276) (w := 11664 * q + 10138) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 5069 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 10138) (w := 5832 * q + 5069) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 15208 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 5069) (w := 2916 * q + 2534) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 7604 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 15208) (w := 8748 * q + 7604) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3802 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 7604) (w := 4374 * q + 3802) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1901 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3802) (w := 2187 * q + 1901) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_3687 (n : ℕ) (h : n % 8192 = 3687) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3687 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3687 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 11062 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3687) (w := 4096 * q + 1843) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5531 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 11062) (w := 12288 * q + 5531) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 16594 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5531) (w := 6144 * q + 2765) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 8297 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 16594) (w := 18432 * q + 8297) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 24892 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 8297) (w := 9216 * q + 4148) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 12446 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 24892) (w := 27648 * q + 12446) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 6223 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 12446) (w := 13824 * q + 6223) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 18670 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 6223) (w := 6912 * q + 3111) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 9335 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 18670) (w := 20736 * q + 9335) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 28006 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 9335) (w := 10368 * q + 4667) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 14003 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 28006) (w := 31104 * q + 14003) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 42010 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 14003) (w := 15552 * q + 7001) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 21005 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 42010) (w := 46656 * q + 21005) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 63016 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 21005) (w := 23328 * q + 10502) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 31508 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 63016) (w := 69984 * q + 31508) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 15754 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 31508) (w := 34992 * q + 15754) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 7877 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 15754) (w := 17496 * q + 7877) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 23632 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 7877) (w := 8748 * q + 3938) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 11816 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 23632) (w := 26244 * q + 11816) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 5908 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 11816) (w := 13122 * q + 5908) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2954 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 5908) (w := 6561 * q + 2954) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_3911 (n : ℕ) (h : n % 4096 = 3911) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3911 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 3911 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 11734 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3911) (w := 2048 * q + 1955) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 5867 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 11734) (w := 6144 * q + 5867) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 17602 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 5867) (w := 3072 * q + 2933) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 8801 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 17602) (w := 9216 * q + 8801) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 26404 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 8801) (w := 4608 * q + 4400) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 13202 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 26404) (w := 13824 * q + 13202) (by ring)]
    have e7 : collatzStep^[7] n = 6912 * q + 6601 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 13202) (w := 6912 * q + 6601) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 19804 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 6601) (w := 3456 * q + 3300) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 9902 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 19804) (w := 10368 * q + 9902) (by ring)]
    have e10 : collatzStep^[10] n = 5184 * q + 4951 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 9902) (w := 5184 * q + 4951) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 14854 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 4951) (w := 2592 * q + 2475) (by ring)]; ring
    have e12 : collatzStep^[12] n = 7776 * q + 7427 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 14854) (w := 7776 * q + 7427) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 22282 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 7427) (w := 3888 * q + 3713) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 11141 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 22282) (w := 11664 * q + 11141) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 33424 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 11141) (w := 5832 * q + 5570) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 16712 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 33424) (w := 17496 * q + 16712) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 8356 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 16712) (w := 8748 * q + 8356) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 4178 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 8356) (w := 4374 * q + 4178) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 2089 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 4178) (w := 2187 * q + 2089) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_4199 (n : ℕ) (h : n % 8192 = 4199) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4199 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4199 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 12598 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4199) (w := 4096 * q + 2099) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6299 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12598) (w := 12288 * q + 6299) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 18898 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6299) (w := 6144 * q + 3149) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 9449 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 18898) (w := 18432 * q + 9449) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 28348 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 9449) (w := 9216 * q + 4724) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 14174 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 28348) (w := 27648 * q + 14174) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 7087 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 14174) (w := 13824 * q + 7087) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 21262 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 7087) (w := 6912 * q + 3543) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 10631 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 21262) (w := 20736 * q + 10631) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 31894 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 10631) (w := 10368 * q + 5315) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 15947 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 31894) (w := 31104 * q + 15947) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 47842 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 15947) (w := 15552 * q + 7973) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 23921 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 47842) (w := 46656 * q + 23921) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 71764 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 23921) (w := 23328 * q + 11960) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 35882 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 71764) (w := 69984 * q + 35882) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 17941 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 35882) (w := 34992 * q + 17941) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 53824 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 17941) (w := 17496 * q + 8970) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 26912 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 53824) (w := 52488 * q + 26912) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 13456 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 26912) (w := 26244 * q + 13456) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 6728 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13456) (w := 13122 * q + 6728) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3364 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6728) (w := 6561 * q + 3364) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4455 (n : ℕ) (h : n % 8192 = 4455) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4455 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4455 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 13366 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4455) (w := 4096 * q + 2227) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6683 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 13366) (w := 12288 * q + 6683) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 20050 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6683) (w := 6144 * q + 3341) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 10025 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 20050) (w := 18432 * q + 10025) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 30076 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 10025) (w := 9216 * q + 5012) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 15038 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 30076) (w := 27648 * q + 15038) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 7519 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 15038) (w := 13824 * q + 7519) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 22558 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 7519) (w := 6912 * q + 3759) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 11279 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 22558) (w := 20736 * q + 11279) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 33838 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 11279) (w := 10368 * q + 5639) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 16919 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 33838) (w := 31104 * q + 16919) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 50758 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 16919) (w := 15552 * q + 8459) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 25379 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 50758) (w := 46656 * q + 25379) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 76138 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 25379) (w := 23328 * q + 12689) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 38069 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 76138) (w := 69984 * q + 38069) (by ring)]
    have e16 : collatzStep^[16] n = 209952 * q + 114208 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 38069) (w := 34992 * q + 19034) (by ring)]; ring
    have e17 : collatzStep^[17] n = 104976 * q + 57104 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 114208) (w := 104976 * q + 57104) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 28552 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 57104) (w := 52488 * q + 28552) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 14276 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 28552) (w := 26244 * q + 14276) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 7138 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 14276) (w := 13122 * q + 7138) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3569 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 7138) (w := 6561 * q + 3569) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5191 (n : ℕ) (h : n % 8192 = 5191) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5191 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 15574 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5191) (w := 4096 * q + 2595) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7787 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 15574) (w := 12288 * q + 7787) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 23362 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7787) (w := 6144 * q + 3893) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 11681 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 23362) (w := 18432 * q + 11681) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 35044 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 11681) (w := 9216 * q + 5840) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 17522 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 35044) (w := 27648 * q + 17522) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 8761 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 17522) (w := 13824 * q + 8761) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 26284 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 8761) (w := 6912 * q + 4380) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 13142 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 26284) (w := 20736 * q + 13142) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 6571 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 13142) (w := 10368 * q + 6571) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 19714 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 6571) (w := 5184 * q + 3285) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 9857 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 19714) (w := 15552 * q + 9857) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 29572 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 9857) (w := 7776 * q + 4928) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 14786 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 29572) (w := 23328 * q + 14786) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 7393 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 14786) (w := 11664 * q + 7393) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 22180 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 7393) (w := 5832 * q + 3696) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 11090 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 22180) (w := 17496 * q + 11090) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 5545 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 11090) (w := 8748 * q + 5545) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 16636 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 5545) (w := 4374 * q + 2772) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 8318 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 16636) (w := 13122 * q + 8318) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4159 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8318) (w := 6561 * q + 4159) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5607 (n : ℕ) (h : n % 8192 = 5607) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5607 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 16822 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5607) (w := 4096 * q + 2803) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8411 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 16822) (w := 12288 * q + 8411) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 25234 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8411) (w := 6144 * q + 4205) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 12617 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 25234) (w := 18432 * q + 12617) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 37852 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 12617) (w := 9216 * q + 6308) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 18926 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 37852) (w := 27648 * q + 18926) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 9463 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 18926) (w := 13824 * q + 9463) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 28390 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 9463) (w := 6912 * q + 4731) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 14195 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 28390) (w := 20736 * q + 14195) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 42586 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 14195) (w := 10368 * q + 7097) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 21293 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 42586) (w := 31104 * q + 21293) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 63880 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 21293) (w := 15552 * q + 10646) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 31940 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 63880) (w := 46656 * q + 31940) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 15970 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 31940) (w := 23328 * q + 15970) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 7985 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 15970) (w := 11664 * q + 7985) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 23956 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 7985) (w := 5832 * q + 3992) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 11978 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 23956) (w := 17496 * q + 11978) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 5989 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 11978) (w := 8748 * q + 5989) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 17968 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 5989) (w := 4374 * q + 2994) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 8984 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 17968) (w := 13122 * q + 8984) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4492 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8984) (w := 6561 * q + 4492) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5959 (n : ℕ) (h : n % 8192 = 5959) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5959 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5959 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 17878 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5959) (w := 4096 * q + 2979) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8939 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 17878) (w := 12288 * q + 8939) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 26818 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8939) (w := 6144 * q + 4469) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 13409 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 26818) (w := 18432 * q + 13409) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 40228 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 13409) (w := 9216 * q + 6704) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 20114 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 40228) (w := 27648 * q + 20114) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 10057 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 20114) (w := 13824 * q + 10057) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 30172 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 10057) (w := 6912 * q + 5028) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 15086 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 30172) (w := 20736 * q + 15086) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 7543 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 15086) (w := 10368 * q + 7543) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 22630 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 7543) (w := 5184 * q + 3771) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 11315 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 22630) (w := 15552 * q + 11315) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 33946 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 11315) (w := 7776 * q + 5657) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 16973 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 33946) (w := 23328 * q + 16973) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 50920 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 16973) (w := 11664 * q + 8486) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 25460 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 50920) (w := 34992 * q + 25460) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 12730 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 25460) (w := 17496 * q + 12730) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 6365 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 12730) (w := 8748 * q + 6365) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 19096 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 6365) (w := 4374 * q + 3182) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 9548 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 19096) (w := 13122 * q + 9548) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4774 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9548) (w := 6561 * q + 4774) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6215 (n : ℕ) (h : n % 8192 = 6215) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6215 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6215 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 18646 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6215) (w := 4096 * q + 3107) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 9323 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 18646) (w := 12288 * q + 9323) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 27970 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9323) (w := 6144 * q + 4661) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 13985 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 27970) (w := 18432 * q + 13985) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 41956 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 13985) (w := 9216 * q + 6992) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 20978 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 41956) (w := 27648 * q + 20978) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 10489 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 20978) (w := 13824 * q + 10489) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 31468 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 10489) (w := 6912 * q + 5244) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 15734 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 31468) (w := 20736 * q + 15734) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 7867 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 15734) (w := 10368 * q + 7867) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 23602 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 7867) (w := 5184 * q + 3933) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 11801 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 23602) (w := 15552 * q + 11801) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 35404 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 11801) (w := 7776 * q + 5900) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 17702 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 35404) (w := 23328 * q + 17702) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 8851 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 17702) (w := 11664 * q + 8851) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 26554 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 8851) (w := 5832 * q + 4425) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 13277 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 26554) (w := 17496 * q + 13277) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 39832 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 13277) (w := 8748 * q + 6638) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 19916 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 39832) (w := 26244 * q + 19916) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 9958 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 19916) (w := 13122 * q + 9958) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4979 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9958) (w := 6561 * q + 4979) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6375 (n : ℕ) (h : n % 8192 = 6375) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6375 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6375 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 19126 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6375) (w := 4096 * q + 3187) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 9563 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 19126) (w := 12288 * q + 9563) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 28690 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9563) (w := 6144 * q + 4781) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 14345 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 28690) (w := 18432 * q + 14345) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 43036 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 14345) (w := 9216 * q + 7172) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 21518 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 43036) (w := 27648 * q + 21518) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 10759 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 21518) (w := 13824 * q + 10759) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 32278 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 10759) (w := 6912 * q + 5379) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 16139 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 32278) (w := 20736 * q + 16139) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 48418 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 16139) (w := 10368 * q + 8069) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 24209 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 48418) (w := 31104 * q + 24209) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 72628 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 24209) (w := 15552 * q + 12104) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 36314 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 72628) (w := 46656 * q + 36314) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 18157 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 36314) (w := 23328 * q + 18157) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 54472 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 18157) (w := 11664 * q + 9078) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 27236 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 54472) (w := 34992 * q + 27236) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 13618 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 27236) (w := 17496 * q + 13618) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 6809 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 13618) (w := 8748 * q + 6809) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 20428 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 6809) (w := 4374 * q + 3404) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 10214 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 20428) (w := 13122 * q + 10214) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5107 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10214) (w := 6561 * q + 5107) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6631 (n : ℕ) (h : n % 8192 = 6631) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6631 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6631 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 19894 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6631) (w := 4096 * q + 3315) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 9947 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 19894) (w := 12288 * q + 9947) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 29842 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9947) (w := 6144 * q + 4973) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 14921 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 29842) (w := 18432 * q + 14921) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 44764 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 14921) (w := 9216 * q + 7460) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 22382 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 44764) (w := 27648 * q + 22382) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 11191 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 22382) (w := 13824 * q + 11191) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 33574 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 11191) (w := 6912 * q + 5595) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 16787 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 33574) (w := 20736 * q + 16787) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 50362 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 16787) (w := 10368 * q + 8393) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 25181 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 50362) (w := 31104 * q + 25181) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 75544 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 25181) (w := 15552 * q + 12590) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 37772 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 75544) (w := 46656 * q + 37772) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 18886 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 37772) (w := 23328 * q + 18886) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 9443 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 18886) (w := 11664 * q + 9443) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 28330 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 9443) (w := 5832 * q + 4721) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 14165 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 28330) (w := 17496 * q + 14165) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 42496 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 14165) (w := 8748 * q + 7082) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 21248 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 42496) (w := 26244 * q + 21248) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 10624 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 21248) (w := 13122 * q + 10624) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5312 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10624) (w := 6561 * q + 5312) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6983 (n : ℕ) (h : n % 8192 = 6983) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6983 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6983 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 20950 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6983) (w := 4096 * q + 3491) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 10475 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 20950) (w := 12288 * q + 10475) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 31426 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10475) (w := 6144 * q + 5237) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 15713 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 31426) (w := 18432 * q + 15713) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 47140 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 15713) (w := 9216 * q + 7856) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 23570 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 47140) (w := 27648 * q + 23570) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 11785 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 23570) (w := 13824 * q + 11785) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 35356 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 11785) (w := 6912 * q + 5892) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 17678 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 35356) (w := 20736 * q + 17678) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 8839 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 17678) (w := 10368 * q + 8839) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 26518 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 8839) (w := 5184 * q + 4419) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 13259 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 26518) (w := 15552 * q + 13259) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 39778 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 13259) (w := 7776 * q + 6629) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 19889 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 39778) (w := 23328 * q + 19889) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 59668 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 19889) (w := 11664 * q + 9944) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 29834 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 59668) (w := 34992 * q + 29834) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 14917 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 29834) (w := 17496 * q + 14917) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 44752 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 14917) (w := 8748 * q + 7458) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 22376 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 44752) (w := 26244 * q + 22376) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 11188 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 22376) (w := 13122 * q + 11188) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5594 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11188) (w := 6561 * q + 5594) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7079 (n : ℕ) (h : n % 8192 = 7079) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7079 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 21238 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7079) (w := 4096 * q + 3539) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 10619 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 21238) (w := 12288 * q + 10619) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 31858 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10619) (w := 6144 * q + 5309) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 15929 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 31858) (w := 18432 * q + 15929) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 47788 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 15929) (w := 9216 * q + 7964) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 23894 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 47788) (w := 27648 * q + 23894) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 11947 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 23894) (w := 13824 * q + 11947) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 35842 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 11947) (w := 6912 * q + 5973) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 17921 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 35842) (w := 20736 * q + 17921) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 53764 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 17921) (w := 10368 * q + 8960) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 26882 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 53764) (w := 31104 * q + 26882) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 13441 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 26882) (w := 15552 * q + 13441) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 40324 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 13441) (w := 7776 * q + 6720) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 20162 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 40324) (w := 23328 * q + 20162) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 10081 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 20162) (w := 11664 * q + 10081) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 30244 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 10081) (w := 5832 * q + 5040) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 15122 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 30244) (w := 17496 * q + 15122) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 7561 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 15122) (w := 8748 * q + 7561) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 22684 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 7561) (w := 4374 * q + 3780) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 11342 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 22684) (w := 13122 * q + 11342) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5671 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11342) (w := 6561 * q + 5671) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7399 (n : ℕ) (h : n % 8192 = 7399) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7399 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7399 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 22198 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7399) (w := 4096 * q + 3699) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 11099 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 22198) (w := 12288 * q + 11099) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 33298 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11099) (w := 6144 * q + 5549) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 16649 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 33298) (w := 18432 * q + 16649) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 49948 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 16649) (w := 9216 * q + 8324) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 24974 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 49948) (w := 27648 * q + 24974) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 12487 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 24974) (w := 13824 * q + 12487) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 37462 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 12487) (w := 6912 * q + 6243) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 18731 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 37462) (w := 20736 * q + 18731) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 56194 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 18731) (w := 10368 * q + 9365) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 28097 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 56194) (w := 31104 * q + 28097) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 84292 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 28097) (w := 15552 * q + 14048) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 42146 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 84292) (w := 46656 * q + 42146) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 21073 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 42146) (w := 23328 * q + 21073) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 63220 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 21073) (w := 11664 * q + 10536) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 31610 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 63220) (w := 34992 * q + 31610) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 15805 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 31610) (w := 17496 * q + 15805) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 47416 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 15805) (w := 8748 * q + 7902) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 23708 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 47416) (w := 26244 * q + 23708) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 11854 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 23708) (w := 13122 * q + 11854) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5927 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11854) (w := 6561 * q + 5927) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7495 (n : ℕ) (h : n % 8192 = 7495) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7495 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7495 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 22486 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7495) (w := 4096 * q + 3747) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 11243 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 22486) (w := 12288 * q + 11243) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 33730 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11243) (w := 6144 * q + 5621) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 16865 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 33730) (w := 18432 * q + 16865) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 50596 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 16865) (w := 9216 * q + 8432) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 25298 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 50596) (w := 27648 * q + 25298) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 12649 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 25298) (w := 13824 * q + 12649) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 37948 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 12649) (w := 6912 * q + 6324) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 18974 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 37948) (w := 20736 * q + 18974) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 9487 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 18974) (w := 10368 * q + 9487) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 28462 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 9487) (w := 5184 * q + 4743) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 14231 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 28462) (w := 15552 * q + 14231) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 42694 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 14231) (w := 7776 * q + 7115) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 21347 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 42694) (w := 23328 * q + 21347) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 64042 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 21347) (w := 11664 * q + 10673) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 32021 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 64042) (w := 34992 * q + 32021) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 96064 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 32021) (w := 17496 * q + 16010) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 48032 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 96064) (w := 52488 * q + 48032) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 24016 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 48032) (w := 26244 * q + 24016) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 12008 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 24016) (w := 13122 * q + 12008) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 6004 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12008) (w := 6561 * q + 6004) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7847 (n : ℕ) (h : n % 8192 = 7847) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7847 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7847 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 23542 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7847) (w := 4096 * q + 3923) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 11771 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 23542) (w := 12288 * q + 11771) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 35314 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11771) (w := 6144 * q + 5885) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 17657 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 35314) (w := 18432 * q + 17657) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 52972 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 17657) (w := 9216 * q + 8828) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 26486 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 52972) (w := 27648 * q + 26486) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 13243 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 26486) (w := 13824 * q + 13243) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 39730 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 13243) (w := 6912 * q + 6621) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 19865 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 39730) (w := 20736 * q + 19865) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 59596 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 19865) (w := 10368 * q + 9932) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 29798 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 59596) (w := 31104 * q + 29798) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 14899 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 29798) (w := 15552 * q + 14899) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 44698 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 14899) (w := 7776 * q + 7449) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 22349 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 44698) (w := 23328 * q + 22349) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 67048 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 22349) (w := 11664 * q + 11174) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 33524 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 67048) (w := 34992 * q + 33524) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 16762 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 33524) (w := 17496 * q + 16762) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 8381 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 16762) (w := 8748 * q + 8381) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 25144 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 8381) (w := 4374 * q + 4190) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 12572 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 25144) (w := 13122 * q + 12572) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 6286 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12572) (w := 6561 * q + 6286) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7911 (n : ℕ) (h : n % 8192 = 7911) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7911 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7911 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 23734 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7911) (w := 4096 * q + 3955) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 11867 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 23734) (w := 12288 * q + 11867) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 35602 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11867) (w := 6144 * q + 5933) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 17801 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 35602) (w := 18432 * q + 17801) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 53404 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 17801) (w := 9216 * q + 8900) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 26702 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 53404) (w := 27648 * q + 26702) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 13351 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 26702) (w := 13824 * q + 13351) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 40054 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 13351) (w := 6912 * q + 6675) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 20027 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 40054) (w := 20736 * q + 20027) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 60082 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 20027) (w := 10368 * q + 10013) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 30041 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 60082) (w := 31104 * q + 30041) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 90124 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 30041) (w := 15552 * q + 15020) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 45062 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 90124) (w := 46656 * q + 45062) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 22531 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 45062) (w := 23328 * q + 22531) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 67594 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 22531) (w := 11664 * q + 11265) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 33797 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 67594) (w := 34992 * q + 33797) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 101392 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 33797) (w := 17496 * q + 16898) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 50696 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 101392) (w := 52488 * q + 50696) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 25348 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 50696) (w := 26244 * q + 25348) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 12674 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 25348) (w := 13122 * q + 12674) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 6337 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12674) (w := 6561 * q + 6337) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_8103 (n : ℕ) (h : n % 8192 = 8103) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8103 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 8103 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 24310 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 8103) (w := 4096 * q + 4051) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 12155 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 24310) (w := 12288 * q + 12155) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 36466 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 12155) (w := 6144 * q + 6077) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 18233 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 36466) (w := 18432 * q + 18233) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 54700 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 18233) (w := 9216 * q + 9116) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 27350 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 54700) (w := 27648 * q + 27350) (by ring)]
    have e7 : collatzStep^[7] n = 13824 * q + 13675 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 27350) (w := 13824 * q + 13675) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 41026 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 13675) (w := 6912 * q + 6837) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 20513 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 41026) (w := 20736 * q + 20513) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 61540 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 20513) (w := 10368 * q + 10256) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 30770 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 61540) (w := 31104 * q + 30770) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 15385 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 30770) (w := 15552 * q + 15385) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 46156 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 15385) (w := 7776 * q + 7692) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 23078 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 46156) (w := 23328 * q + 23078) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 11539 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 23078) (w := 11664 * q + 11539) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 34618 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 11539) (w := 5832 * q + 5769) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 17309 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 34618) (w := 17496 * q + 17309) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 51928 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 17309) (w := 8748 * q + 8654) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 25964 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 51928) (w := 26244 * q + 25964) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 12982 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 25964) (w := 13122 * q + 12982) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 6491 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12982) (w := 6561 * q + 6491) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H1_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d12_231 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d12_615 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d13_679 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d12_935 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d13_1191 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d12_1703 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d13_2663 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d12_3143 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d12_3559 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d13_3687 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d12_3911 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_4199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d12_231 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_4455 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d12_615 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d12_935 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_5191 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d13_5607 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d12_1703 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_5959 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_6215 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d13_6375 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d13_6631 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_6983 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d13_7079 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d12_3143 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d13_7399 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d13_7495 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d10_423 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d12_3559 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d10_583 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d13_7847 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d13_7911 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d8_39 n (by omega)
  · exact OMA.Ccol.d12_3911 n (by omega)
  · exact OMA.Ccol.d7_7 n (by omega)
  · exact OMA.Ccol.d13_8103 n (by omega)
  · exact OMA.Ccol.d8_199 n (by omega)
  · exact OMA.Ccol.d10_999 n (by omega)
