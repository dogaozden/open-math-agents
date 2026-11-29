import OMAReductions.R_oeis_a000079_R1_H3_R1
import Mathlib

open OMA.S_oeis_a000079

/-! Stopping-time certificates: for `n = 2^s q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.Ccol.sE {v w : ℕ} (h : v = 2 * w) : hailstoneStep v = w := by
  subst h; unfold hailstoneStep; rw [if_pos (by omega)]; omega

lemma OMA.Ccol.sO {v w : ℕ} (h : v = 2 * w + 1) : hailstoneStep v = 3 * v + 1 := by
  subst h; unfold hailstoneStep; rw [if_neg (by omega)]

lemma OMA.Ccol.d13_207 (n : ℕ) (h : n % 8192 = 207) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 207 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 207 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 622 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 207) (w := 4096 * q + 103) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 311 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 622) (w := 12288 * q + 311) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 934 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 311) (w := 6144 * q + 155) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 467 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 934) (w := 18432 * q + 467) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 1402 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 467) (w := 9216 * q + 233) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 701 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 1402) (w := 27648 * q + 701) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 2104 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 701) (w := 13824 * q + 350) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 1052 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 2104) (w := 41472 * q + 1052) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 526 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 1052) (w := 20736 * q + 526) (by ring)]
    have e10 : hailstoneStep^[10] n = 10368 * q + 263 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 526) (w := 10368 * q + 263) (by ring)]
    have e11 : hailstoneStep^[11] n = 31104 * q + 790 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 263) (w := 5184 * q + 131) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 15552 * q + 395 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 790) (w := 15552 * q + 395) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 1186 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 395) (w := 7776 * q + 197) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 593 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 1186) (w := 23328 * q + 593) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 1780 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 593) (w := 11664 * q + 296) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 890 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 1780) (w := 34992 * q + 890) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 445 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 890) (w := 17496 * q + 445) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 1336 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 445) (w := 8748 * q + 222) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 668 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 1336) (w := 26244 * q + 668) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 334 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 668) (w := 13122 * q + 334) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 167 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 334) (w := 6561 * q + 167) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_303 (n : ℕ) (h : n % 8192 = 303) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 303 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 303 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 910 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 303) (w := 4096 * q + 151) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 455 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 910) (w := 12288 * q + 455) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 1366 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 455) (w := 6144 * q + 227) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 683 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 1366) (w := 18432 * q + 683) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 2050 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 683) (w := 9216 * q + 341) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 1025 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 2050) (w := 27648 * q + 1025) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 3076 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 1025) (w := 13824 * q + 512) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 1538 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 3076) (w := 41472 * q + 1538) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 769 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 1538) (w := 20736 * q + 769) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 2308 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 769) (w := 10368 * q + 384) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 1154 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 2308) (w := 31104 * q + 1154) (by ring)]
    have e12 : hailstoneStep^[12] n = 15552 * q + 577 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 1154) (w := 15552 * q + 577) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 1732 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 577) (w := 7776 * q + 288) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 866 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 1732) (w := 23328 * q + 866) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 433 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 866) (w := 11664 * q + 433) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 1300 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 433) (w := 5832 * q + 216) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 650 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 1300) (w := 17496 * q + 650) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 325 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 650) (w := 8748 * q + 325) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 976 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 325) (w := 4374 * q + 162) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 488 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 976) (w := 13122 * q + 488) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 244 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 488) (w := 6561 * q + 244) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d10_367 (n : ℕ) (h : n % 1024 = 367) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 367 := ⟨n / 1024, by omega⟩
  · have e0 : hailstoneStep^[0] n = 1024 * q + 367 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 3072 * q + 1102 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 367) (w := 512 * q + 183) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 1536 * q + 551 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1102) (w := 1536 * q + 551) (by ring)]
    have e3 : hailstoneStep^[3] n = 4608 * q + 1654 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 551) (w := 768 * q + 275) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 2304 * q + 827 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 1654) (w := 2304 * q + 827) (by ring)]
    have e5 : hailstoneStep^[5] n = 6912 * q + 2482 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 827) (w := 1152 * q + 413) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 3456 * q + 1241 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 2482) (w := 3456 * q + 1241) (by ring)]
    have e7 : hailstoneStep^[7] n = 10368 * q + 3724 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 1241) (w := 1728 * q + 620) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 5184 * q + 1862 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 3724) (w := 5184 * q + 1862) (by ring)]
    have e9 : hailstoneStep^[9] n = 2592 * q + 931 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 1862) (w := 2592 * q + 931) (by ring)]
    have e10 : hailstoneStep^[10] n = 7776 * q + 2794 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 931) (w := 1296 * q + 465) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 3888 * q + 1397 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 2794) (w := 3888 * q + 1397) (by ring)]
    have e12 : hailstoneStep^[12] n = 11664 * q + 4192 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 3888 * q + 1397) (w := 1944 * q + 698) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 5832 * q + 2096 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 11664 * q + 4192) (w := 5832 * q + 2096) (by ring)]
    have e14 : hailstoneStep^[14] n = 2916 * q + 1048 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 2096) (w := 2916 * q + 1048) (by ring)]
    have e15 : hailstoneStep^[15] n = 1458 * q + 524 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 1048) (w := 1458 * q + 524) (by ring)]
    have e16 : hailstoneStep^[16] n = 729 * q + 262 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 524) (w := 729 * q + 262) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d12_463 (n : ℕ) (h : n % 4096 = 463) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 463 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 463 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 1390 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 463) (w := 2048 * q + 231) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 695 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 1390) (w := 6144 * q + 695) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 2086 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 695) (w := 3072 * q + 347) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 1043 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 2086) (w := 9216 * q + 1043) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 3130 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 1043) (w := 4608 * q + 521) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 1565 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 3130) (w := 13824 * q + 1565) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 4696 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 1565) (w := 6912 * q + 782) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 2348 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 4696) (w := 20736 * q + 2348) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 1174 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 2348) (w := 10368 * q + 1174) (by ring)]
    have e10 : hailstoneStep^[10] n = 5184 * q + 587 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 1174) (w := 5184 * q + 587) (by ring)]
    have e11 : hailstoneStep^[11] n = 15552 * q + 1762 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 587) (w := 2592 * q + 293) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 7776 * q + 881 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 1762) (w := 7776 * q + 881) (by ring)]
    have e13 : hailstoneStep^[13] n = 23328 * q + 2644 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 881) (w := 3888 * q + 440) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 11664 * q + 1322 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 2644) (w := 11664 * q + 1322) (by ring)]
    have e15 : hailstoneStep^[15] n = 5832 * q + 661 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 1322) (w := 5832 * q + 661) (by ring)]
    have e16 : hailstoneStep^[16] n = 17496 * q + 1984 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 661) (w := 2916 * q + 330) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 8748 * q + 992 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 1984) (w := 8748 * q + 992) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 496 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 992) (w := 4374 * q + 496) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 248 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 496) (w := 2187 * q + 248) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_623 (n : ℕ) (h : n % 8192 = 623) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 623 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 623 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 1870 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 623) (w := 4096 * q + 311) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 935 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 1870) (w := 12288 * q + 935) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 2806 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 935) (w := 6144 * q + 467) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 1403 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 2806) (w := 18432 * q + 1403) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 4210 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 1403) (w := 9216 * q + 701) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 2105 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 4210) (w := 27648 * q + 2105) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 6316 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 2105) (w := 13824 * q + 1052) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 3158 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 6316) (w := 41472 * q + 3158) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 1579 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 3158) (w := 20736 * q + 1579) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 4738 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 1579) (w := 10368 * q + 789) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 2369 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 4738) (w := 31104 * q + 2369) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 7108 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 2369) (w := 15552 * q + 1184) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 3554 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 7108) (w := 46656 * q + 3554) (by ring)]
    have e14 : hailstoneStep^[14] n = 23328 * q + 1777 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 3554) (w := 23328 * q + 1777) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 5332 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 1777) (w := 11664 * q + 888) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 2666 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 5332) (w := 34992 * q + 2666) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 1333 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 2666) (w := 17496 * q + 1333) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 4000 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 1333) (w := 8748 * q + 666) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 2000 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 4000) (w := 26244 * q + 2000) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 1000 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 2000) (w := 13122 * q + 1000) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 500 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1000) (w := 6561 * q + 500) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_719 (n : ℕ) (h : n % 8192 = 719) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 719 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 719 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 2158 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 719) (w := 4096 * q + 359) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 1079 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 2158) (w := 12288 * q + 1079) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 3238 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1079) (w := 6144 * q + 539) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 1619 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 3238) (w := 18432 * q + 1619) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 4858 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 1619) (w := 9216 * q + 809) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 2429 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 4858) (w := 27648 * q + 2429) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 7288 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 2429) (w := 13824 * q + 1214) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 3644 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 7288) (w := 41472 * q + 3644) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 1822 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 3644) (w := 20736 * q + 1822) (by ring)]
    have e10 : hailstoneStep^[10] n = 10368 * q + 911 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 1822) (w := 10368 * q + 911) (by ring)]
    have e11 : hailstoneStep^[11] n = 31104 * q + 2734 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 911) (w := 5184 * q + 455) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 15552 * q + 1367 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 2734) (w := 15552 * q + 1367) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 4102 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 1367) (w := 7776 * q + 683) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 2051 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 4102) (w := 23328 * q + 2051) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 6154 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 2051) (w := 11664 * q + 1025) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 3077 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 6154) (w := 34992 * q + 3077) (by ring)]
    have e17 : hailstoneStep^[17] n = 104976 * q + 9232 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 3077) (w := 17496 * q + 1538) (by ring)]; ring
    have e18 : hailstoneStep^[18] n = 52488 * q + 4616 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 9232) (w := 52488 * q + 4616) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 2308 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 4616) (w := 26244 * q + 2308) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 1154 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 2308) (w := 13122 * q + 1154) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 577 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1154) (w := 6561 * q + 577) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d10_815 (n : ℕ) (h : n % 1024 = 815) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 815 := ⟨n / 1024, by omega⟩
  · have e0 : hailstoneStep^[0] n = 1024 * q + 815 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 3072 * q + 2446 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 815) (w := 512 * q + 407) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 1536 * q + 1223 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 2446) (w := 1536 * q + 1223) (by ring)]
    have e3 : hailstoneStep^[3] n = 4608 * q + 3670 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 1223) (w := 768 * q + 611) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 2304 * q + 1835 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 3670) (w := 2304 * q + 1835) (by ring)]
    have e5 : hailstoneStep^[5] n = 6912 * q + 5506 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 1835) (w := 1152 * q + 917) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 3456 * q + 2753 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 5506) (w := 3456 * q + 2753) (by ring)]
    have e7 : hailstoneStep^[7] n = 10368 * q + 8260 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 2753) (w := 1728 * q + 1376) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 5184 * q + 4130 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 8260) (w := 5184 * q + 4130) (by ring)]
    have e9 : hailstoneStep^[9] n = 2592 * q + 2065 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 4130) (w := 2592 * q + 2065) (by ring)]
    have e10 : hailstoneStep^[10] n = 7776 * q + 6196 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 2065) (w := 1296 * q + 1032) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 3888 * q + 3098 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 6196) (w := 3888 * q + 3098) (by ring)]
    have e12 : hailstoneStep^[12] n = 1944 * q + 1549 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 3098) (w := 1944 * q + 1549) (by ring)]
    have e13 : hailstoneStep^[13] n = 5832 * q + 4648 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 1549) (w := 972 * q + 774) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 2916 * q + 2324 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 4648) (w := 2916 * q + 2324) (by ring)]
    have e15 : hailstoneStep^[15] n = 1458 * q + 1162 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 2324) (w := 1458 * q + 1162) (by ring)]
    have e16 : hailstoneStep^[16] n = 729 * q + 581 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 1162) (w := 729 * q + 581) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d12_879 (n : ℕ) (h : n % 4096 = 879) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 879 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 879 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 2638 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 879) (w := 2048 * q + 439) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 1319 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 2638) (w := 6144 * q + 1319) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 3958 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 1319) (w := 3072 * q + 659) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 1979 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 3958) (w := 9216 * q + 1979) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 5938 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 1979) (w := 4608 * q + 989) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 2969 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 5938) (w := 13824 * q + 2969) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 8908 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 2969) (w := 6912 * q + 1484) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 4454 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 8908) (w := 20736 * q + 4454) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 2227 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 4454) (w := 10368 * q + 2227) (by ring)]
    have e10 : hailstoneStep^[10] n = 31104 * q + 6682 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 2227) (w := 5184 * q + 1113) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 15552 * q + 3341 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 6682) (w := 15552 * q + 3341) (by ring)]
    have e12 : hailstoneStep^[12] n = 46656 * q + 10024 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 3341) (w := 7776 * q + 1670) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 23328 * q + 5012 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 10024) (w := 23328 * q + 5012) (by ring)]
    have e14 : hailstoneStep^[14] n = 11664 * q + 2506 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 5012) (w := 11664 * q + 2506) (by ring)]
    have e15 : hailstoneStep^[15] n = 5832 * q + 1253 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 2506) (w := 5832 * q + 1253) (by ring)]
    have e16 : hailstoneStep^[16] n = 17496 * q + 3760 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 1253) (w := 2916 * q + 626) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 8748 * q + 1880 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 3760) (w := 8748 * q + 1880) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 940 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 1880) (w := 4374 * q + 940) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 470 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 940) (w := 2187 * q + 470) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d10_975 (n : ℕ) (h : n % 1024 = 975) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 975 := ⟨n / 1024, by omega⟩
  · have e0 : hailstoneStep^[0] n = 1024 * q + 975 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 3072 * q + 2926 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 975) (w := 512 * q + 487) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 1536 * q + 1463 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 2926) (w := 1536 * q + 1463) (by ring)]
    have e3 : hailstoneStep^[3] n = 4608 * q + 4390 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 1463) (w := 768 * q + 731) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 2304 * q + 2195 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 4390) (w := 2304 * q + 2195) (by ring)]
    have e5 : hailstoneStep^[5] n = 6912 * q + 6586 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 2195) (w := 1152 * q + 1097) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 3456 * q + 3293 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 6586) (w := 3456 * q + 3293) (by ring)]
    have e7 : hailstoneStep^[7] n = 10368 * q + 9880 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 3293) (w := 1728 * q + 1646) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 5184 * q + 4940 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 9880) (w := 5184 * q + 4940) (by ring)]
    have e9 : hailstoneStep^[9] n = 2592 * q + 2470 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 4940) (w := 2592 * q + 2470) (by ring)]
    have e10 : hailstoneStep^[10] n = 1296 * q + 1235 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 2592 * q + 2470) (w := 1296 * q + 1235) (by ring)]
    have e11 : hailstoneStep^[11] n = 3888 * q + 3706 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 1296 * q + 1235) (w := 648 * q + 617) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 1944 * q + 1853 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 3706) (w := 1944 * q + 1853) (by ring)]
    have e13 : hailstoneStep^[13] n = 5832 * q + 5560 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 1853) (w := 972 * q + 926) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 2916 * q + 2780 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 5560) (w := 2916 * q + 2780) (by ring)]
    have e15 : hailstoneStep^[15] n = 1458 * q + 1390 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 2780) (w := 1458 * q + 1390) (by ring)]
    have e16 : hailstoneStep^[16] n = 729 * q + 695 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 1390) (w := 729 * q + 695) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1071 (n : ℕ) (h : n % 8192 = 1071) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1071 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 1071 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 3214 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1071) (w := 4096 * q + 535) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 1607 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3214) (w := 12288 * q + 1607) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 4822 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1607) (w := 6144 * q + 803) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 2411 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 4822) (w := 18432 * q + 2411) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 7234 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2411) (w := 9216 * q + 1205) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 3617 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 7234) (w := 27648 * q + 3617) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 10852 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 3617) (w := 13824 * q + 1808) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 5426 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 10852) (w := 41472 * q + 5426) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 2713 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 5426) (w := 20736 * q + 2713) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 8140 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 2713) (w := 10368 * q + 1356) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 4070 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 8140) (w := 31104 * q + 4070) (by ring)]
    have e12 : hailstoneStep^[12] n = 15552 * q + 2035 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 4070) (w := 15552 * q + 2035) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 6106 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 2035) (w := 7776 * q + 1017) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 3053 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 6106) (w := 23328 * q + 3053) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 9160 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 3053) (w := 11664 * q + 1526) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 4580 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 9160) (w := 34992 * q + 4580) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 2290 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 4580) (w := 17496 * q + 2290) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 1145 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 2290) (w := 8748 * q + 1145) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 3436 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 1145) (w := 4374 * q + 572) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 1718 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 3436) (w := 13122 * q + 1718) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 859 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1718) (w := 6561 * q + 859) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_1135 (n : ℕ) (h : n % 8192 = 1135) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1135 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 1135 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 3406 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1135) (w := 4096 * q + 567) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 1703 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3406) (w := 12288 * q + 1703) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 5110 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1703) (w := 6144 * q + 851) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 2555 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 5110) (w := 18432 * q + 2555) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 7666 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2555) (w := 9216 * q + 1277) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 3833 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 7666) (w := 27648 * q + 3833) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 11500 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 3833) (w := 13824 * q + 1916) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 5750 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 11500) (w := 41472 * q + 5750) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 2875 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 5750) (w := 20736 * q + 2875) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 8626 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 2875) (w := 10368 * q + 1437) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 4313 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 8626) (w := 31104 * q + 4313) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 12940 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 4313) (w := 15552 * q + 2156) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 6470 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 12940) (w := 46656 * q + 6470) (by ring)]
    have e14 : hailstoneStep^[14] n = 23328 * q + 3235 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 6470) (w := 23328 * q + 3235) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 9706 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 3235) (w := 11664 * q + 1617) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 4853 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 9706) (w := 34992 * q + 4853) (by ring)]
    have e17 : hailstoneStep^[17] n = 104976 * q + 14560 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 4853) (w := 17496 * q + 2426) (by ring)]; ring
    have e18 : hailstoneStep^[18] n = 52488 * q + 7280 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 14560) (w := 52488 * q + 7280) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 3640 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 7280) (w := 26244 * q + 3640) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 1820 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 3640) (w := 13122 * q + 1820) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 910 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1820) (w := 6561 * q + 910) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1231 (n : ℕ) (h : n % 4096 = 1231) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1231 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 1231 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 3694 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1231) (w := 2048 * q + 615) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 1847 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 3694) (w := 6144 * q + 1847) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 5542 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 1847) (w := 3072 * q + 923) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 2771 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 5542) (w := 9216 * q + 2771) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 8314 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 2771) (w := 4608 * q + 1385) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 4157 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 8314) (w := 13824 * q + 4157) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 12472 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 4157) (w := 6912 * q + 2078) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 6236 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 12472) (w := 20736 * q + 6236) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 3118 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 6236) (w := 10368 * q + 3118) (by ring)]
    have e10 : hailstoneStep^[10] n = 5184 * q + 1559 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 3118) (w := 5184 * q + 1559) (by ring)]
    have e11 : hailstoneStep^[11] n = 15552 * q + 4678 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 1559) (w := 2592 * q + 779) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 7776 * q + 2339 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 4678) (w := 7776 * q + 2339) (by ring)]
    have e13 : hailstoneStep^[13] n = 23328 * q + 7018 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 2339) (w := 3888 * q + 1169) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 11664 * q + 3509 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 7018) (w := 11664 * q + 3509) (by ring)]
    have e15 : hailstoneStep^[15] n = 34992 * q + 10528 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 3509) (w := 5832 * q + 1754) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 17496 * q + 5264 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 10528) (w := 17496 * q + 5264) (by ring)]
    have e17 : hailstoneStep^[17] n = 8748 * q + 2632 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 5264) (w := 8748 * q + 2632) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 1316 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 2632) (w := 4374 * q + 1316) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 658 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1316) (w := 2187 * q + 658) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_1327 (n : ℕ) (h : n % 8192 = 1327) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1327 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 1327 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 3982 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1327) (w := 4096 * q + 663) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 1991 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3982) (w := 12288 * q + 1991) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 5974 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1991) (w := 6144 * q + 995) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 2987 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 5974) (w := 18432 * q + 2987) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 8962 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2987) (w := 9216 * q + 1493) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 4481 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 8962) (w := 27648 * q + 4481) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 13444 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 4481) (w := 13824 * q + 2240) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 6722 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 13444) (w := 41472 * q + 6722) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 3361 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 6722) (w := 20736 * q + 3361) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 10084 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 3361) (w := 10368 * q + 1680) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 5042 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 10084) (w := 31104 * q + 5042) (by ring)]
    have e12 : hailstoneStep^[12] n = 15552 * q + 2521 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 5042) (w := 15552 * q + 2521) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 7564 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 2521) (w := 7776 * q + 1260) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 3782 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 7564) (w := 23328 * q + 3782) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 1891 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 3782) (w := 11664 * q + 1891) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 5674 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 1891) (w := 5832 * q + 945) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 2837 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 5674) (w := 17496 * q + 2837) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 8512 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 2837) (w := 8748 * q + 1418) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 4256 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 8512) (w := 26244 * q + 4256) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 2128 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 4256) (w := 13122 * q + 2128) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 1064 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 2128) (w := 6561 * q + 1064) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1647 (n : ℕ) (h : n % 4096 = 1647) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1647 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 1647 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 4942 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1647) (w := 2048 * q + 823) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 2471 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 4942) (w := 6144 * q + 2471) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 7414 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2471) (w := 3072 * q + 1235) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 3707 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 7414) (w := 9216 * q + 3707) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 11122 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 3707) (w := 4608 * q + 1853) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 5561 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 11122) (w := 13824 * q + 5561) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 16684 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 5561) (w := 6912 * q + 2780) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 8342 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 16684) (w := 20736 * q + 8342) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 4171 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 8342) (w := 10368 * q + 4171) (by ring)]
    have e10 : hailstoneStep^[10] n = 31104 * q + 12514 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 4171) (w := 5184 * q + 2085) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 15552 * q + 6257 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 12514) (w := 15552 * q + 6257) (by ring)]
    have e12 : hailstoneStep^[12] n = 46656 * q + 18772 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 6257) (w := 7776 * q + 3128) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 23328 * q + 9386 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 18772) (w := 23328 * q + 9386) (by ring)]
    have e14 : hailstoneStep^[14] n = 11664 * q + 4693 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 9386) (w := 11664 * q + 4693) (by ring)]
    have e15 : hailstoneStep^[15] n = 34992 * q + 14080 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 4693) (w := 5832 * q + 2346) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 17496 * q + 7040 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 14080) (w := 17496 * q + 7040) (by ring)]
    have e17 : hailstoneStep^[17] n = 8748 * q + 3520 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 7040) (w := 8748 * q + 3520) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 1760 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3520) (w := 4374 * q + 1760) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 880 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1760) (w := 2187 * q + 880) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_2031 (n : ℕ) (h : n % 4096 = 2031) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2031 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 2031 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 6094 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2031) (w := 2048 * q + 1015) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 3047 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 6094) (w := 6144 * q + 3047) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 9142 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3047) (w := 3072 * q + 1523) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 4571 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 9142) (w := 9216 * q + 4571) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 13714 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 4571) (w := 4608 * q + 2285) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 6857 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 13714) (w := 13824 * q + 6857) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 20572 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 6857) (w := 6912 * q + 3428) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 10286 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 20572) (w := 20736 * q + 10286) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 5143 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 10286) (w := 10368 * q + 5143) (by ring)]
    have e10 : hailstoneStep^[10] n = 31104 * q + 15430 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 5143) (w := 5184 * q + 2571) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 15552 * q + 7715 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 15430) (w := 15552 * q + 7715) (by ring)]
    have e12 : hailstoneStep^[12] n = 46656 * q + 23146 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 7715) (w := 7776 * q + 3857) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 23328 * q + 11573 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 23146) (w := 23328 * q + 11573) (by ring)]
    have e14 : hailstoneStep^[14] n = 69984 * q + 34720 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 23328 * q + 11573) (w := 11664 * q + 5786) (by ring)]; ring
    have e15 : hailstoneStep^[15] n = 34992 * q + 17360 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 34720) (w := 34992 * q + 17360) (by ring)]
    have e16 : hailstoneStep^[16] n = 17496 * q + 8680 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 17360) (w := 17496 * q + 8680) (by ring)]
    have e17 : hailstoneStep^[17] n = 8748 * q + 4340 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 8680) (w := 8748 * q + 4340) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 2170 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 4340) (w := 4374 * q + 2170) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 1085 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2170) (w := 2187 * q + 1085) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2095 (n : ℕ) (h : n % 8192 = 2095) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2095 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 2095 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 6286 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2095) (w := 4096 * q + 1047) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 3143 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6286) (w := 12288 * q + 3143) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 9430 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3143) (w := 6144 * q + 1571) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 4715 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 9430) (w := 18432 * q + 4715) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 14146 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 4715) (w := 9216 * q + 2357) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 7073 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 14146) (w := 27648 * q + 7073) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 21220 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 7073) (w := 13824 * q + 3536) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 10610 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 21220) (w := 41472 * q + 10610) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 5305 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 10610) (w := 20736 * q + 5305) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 15916 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 5305) (w := 10368 * q + 2652) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 7958 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 15916) (w := 31104 * q + 7958) (by ring)]
    have e12 : hailstoneStep^[12] n = 15552 * q + 3979 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 7958) (w := 15552 * q + 3979) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 11938 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 3979) (w := 7776 * q + 1989) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 5969 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 11938) (w := 23328 * q + 5969) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 17908 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 5969) (w := 11664 * q + 2984) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 8954 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 17908) (w := 34992 * q + 8954) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 4477 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 8954) (w := 17496 * q + 4477) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 13432 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 4477) (w := 8748 * q + 2238) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 6716 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 13432) (w := 26244 * q + 6716) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 3358 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 6716) (w := 13122 * q + 3358) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 1679 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3358) (w := 6561 * q + 1679) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_2351 (n : ℕ) (h : n % 4096 = 2351) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2351 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 2351 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 7054 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2351) (w := 2048 * q + 1175) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 3527 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 7054) (w := 6144 * q + 3527) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 10582 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3527) (w := 3072 * q + 1763) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 5291 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 10582) (w := 9216 * q + 5291) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 15874 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 5291) (w := 4608 * q + 2645) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 7937 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 15874) (w := 13824 * q + 7937) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 23812 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 7937) (w := 6912 * q + 3968) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 11906 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 23812) (w := 20736 * q + 11906) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 5953 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 11906) (w := 10368 * q + 5953) (by ring)]
    have e10 : hailstoneStep^[10] n = 31104 * q + 17860 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 5953) (w := 5184 * q + 2976) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 15552 * q + 8930 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 17860) (w := 15552 * q + 8930) (by ring)]
    have e12 : hailstoneStep^[12] n = 7776 * q + 4465 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 8930) (w := 7776 * q + 4465) (by ring)]
    have e13 : hailstoneStep^[13] n = 23328 * q + 13396 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 4465) (w := 3888 * q + 2232) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 11664 * q + 6698 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 13396) (w := 11664 * q + 6698) (by ring)]
    have e15 : hailstoneStep^[15] n = 5832 * q + 3349 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 6698) (w := 5832 * q + 3349) (by ring)]
    have e16 : hailstoneStep^[16] n = 17496 * q + 10048 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 3349) (w := 2916 * q + 1674) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 8748 * q + 5024 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 10048) (w := 8748 * q + 5024) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 2512 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 5024) (w := 4374 * q + 2512) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 1256 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2512) (w := 2187 * q + 1256) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2607 (n : ℕ) (h : n % 8192 = 2607) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2607 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 2607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 7822 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2607) (w := 4096 * q + 1303) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 3911 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 7822) (w := 12288 * q + 3911) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 11734 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3911) (w := 6144 * q + 1955) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 5867 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 11734) (w := 18432 * q + 5867) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 17602 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 5867) (w := 9216 * q + 2933) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 8801 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 17602) (w := 27648 * q + 8801) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 26404 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 8801) (w := 13824 * q + 4400) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 13202 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 26404) (w := 41472 * q + 13202) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 6601 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 13202) (w := 20736 * q + 6601) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 19804 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 6601) (w := 10368 * q + 3300) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 9902 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 19804) (w := 31104 * q + 9902) (by ring)]
    have e12 : hailstoneStep^[12] n = 15552 * q + 4951 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 9902) (w := 15552 * q + 4951) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 14854 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 4951) (w := 7776 * q + 2475) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 7427 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 14854) (w := 23328 * q + 7427) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 22282 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 7427) (w := 11664 * q + 3713) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 11141 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 22282) (w := 34992 * q + 11141) (by ring)]
    have e17 : hailstoneStep^[17] n = 104976 * q + 33424 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 11141) (w := 17496 * q + 5570) (by ring)]; ring
    have e18 : hailstoneStep^[18] n = 52488 * q + 16712 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 33424) (w := 52488 * q + 16712) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 8356 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 16712) (w := 26244 * q + 8356) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 4178 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 8356) (w := 13122 * q + 4178) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 2089 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 4178) (w := 6561 * q + 2089) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_3119 (n : ℕ) (h : n % 4096 = 3119) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3119 := ⟨n / 4096, by omega⟩
  · have e0 : hailstoneStep^[0] n = 4096 * q + 3119 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 12288 * q + 9358 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3119) (w := 2048 * q + 1559) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 6144 * q + 4679 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 9358) (w := 6144 * q + 4679) (by ring)]
    have e3 : hailstoneStep^[3] n = 18432 * q + 14038 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 4679) (w := 3072 * q + 2339) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 9216 * q + 7019 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 14038) (w := 9216 * q + 7019) (by ring)]
    have e5 : hailstoneStep^[5] n = 27648 * q + 21058 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 7019) (w := 4608 * q + 3509) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 13824 * q + 10529 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 21058) (w := 13824 * q + 10529) (by ring)]
    have e7 : hailstoneStep^[7] n = 41472 * q + 31588 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 10529) (w := 6912 * q + 5264) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 20736 * q + 15794 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 31588) (w := 20736 * q + 15794) (by ring)]
    have e9 : hailstoneStep^[9] n = 10368 * q + 7897 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 15794) (w := 10368 * q + 7897) (by ring)]
    have e10 : hailstoneStep^[10] n = 31104 * q + 23692 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 7897) (w := 5184 * q + 3948) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 15552 * q + 11846 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 23692) (w := 15552 * q + 11846) (by ring)]
    have e12 : hailstoneStep^[12] n = 7776 * q + 5923 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 11846) (w := 7776 * q + 5923) (by ring)]
    have e13 : hailstoneStep^[13] n = 23328 * q + 17770 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 5923) (w := 3888 * q + 2961) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 11664 * q + 8885 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 17770) (w := 11664 * q + 8885) (by ring)]
    have e15 : hailstoneStep^[15] n = 34992 * q + 26656 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 8885) (w := 5832 * q + 4442) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 17496 * q + 13328 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 26656) (w := 17496 * q + 13328) (by ring)]
    have e17 : hailstoneStep^[17] n = 8748 * q + 6664 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 13328) (w := 8748 * q + 6664) (by ring)]
    have e18 : hailstoneStep^[18] n = 4374 * q + 3332 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 6664) (w := 4374 * q + 3332) (by ring)]
    have e19 : hailstoneStep^[19] n = 2187 * q + 1666 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3332) (w := 2187 * q + 1666) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_4079 (n : ℕ) (h : n % 8192 = 4079) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4079 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 4079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 12238 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4079) (w := 4096 * q + 2039) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 6119 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12238) (w := 12288 * q + 6119) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 18358 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6119) (w := 6144 * q + 3059) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 9179 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 18358) (w := 18432 * q + 9179) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 27538 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 9179) (w := 9216 * q + 4589) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 13769 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 27538) (w := 27648 * q + 13769) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 41308 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 13769) (w := 13824 * q + 6884) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 20654 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 41308) (w := 41472 * q + 20654) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 10327 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 20654) (w := 20736 * q + 10327) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 30982 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 10327) (w := 10368 * q + 5163) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 15491 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 30982) (w := 31104 * q + 15491) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 46474 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 15491) (w := 15552 * q + 7745) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 23237 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 46474) (w := 46656 * q + 23237) (by ring)]
    have e14 : hailstoneStep^[14] n = 139968 * q + 69712 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 23237) (w := 23328 * q + 11618) (by ring)]; ring
    have e15 : hailstoneStep^[15] n = 69984 * q + 34856 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 69712) (w := 69984 * q + 34856) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 17428 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 34856) (w := 34992 * q + 17428) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 8714 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 17428) (w := 17496 * q + 8714) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 4357 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 8714) (w := 8748 * q + 4357) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 13072 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 4357) (w := 4374 * q + 2178) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 6536 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13072) (w := 13122 * q + 6536) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 3268 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6536) (w := 6561 * q + 3268) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5103 (n : ℕ) (h : n % 8192 = 5103) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5103 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 5103 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 15310 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5103) (w := 4096 * q + 2551) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 7655 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 15310) (w := 12288 * q + 7655) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 22966 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7655) (w := 6144 * q + 3827) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 11483 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 22966) (w := 18432 * q + 11483) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 34450 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 11483) (w := 9216 * q + 5741) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 17225 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 34450) (w := 27648 * q + 17225) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 51676 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 17225) (w := 13824 * q + 8612) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 25838 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 51676) (w := 41472 * q + 25838) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 12919 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 25838) (w := 20736 * q + 12919) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 38758 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 12919) (w := 10368 * q + 6459) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 19379 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 38758) (w := 31104 * q + 19379) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 58138 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 19379) (w := 15552 * q + 9689) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 29069 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 58138) (w := 46656 * q + 29069) (by ring)]
    have e14 : hailstoneStep^[14] n = 139968 * q + 87208 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 29069) (w := 23328 * q + 14534) (by ring)]; ring
    have e15 : hailstoneStep^[15] n = 69984 * q + 43604 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 87208) (w := 69984 * q + 43604) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 21802 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 43604) (w := 34992 * q + 21802) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 10901 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 21802) (w := 17496 * q + 10901) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 32704 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 10901) (w := 8748 * q + 5450) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 16352 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 32704) (w := 26244 * q + 16352) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 8176 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 16352) (w := 13122 * q + 8176) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 4088 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8176) (w := 6561 * q + 4088) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5615 (n : ℕ) (h : n % 8192 = 5615) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5615 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 5615 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 16846 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5615) (w := 4096 * q + 2807) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 8423 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 16846) (w := 12288 * q + 8423) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 25270 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8423) (w := 6144 * q + 4211) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 12635 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 25270) (w := 18432 * q + 12635) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 37906 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 12635) (w := 9216 * q + 6317) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 18953 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 37906) (w := 27648 * q + 18953) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 56860 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 18953) (w := 13824 * q + 9476) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 28430 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 56860) (w := 41472 * q + 28430) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 14215 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 28430) (w := 20736 * q + 14215) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 42646 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 14215) (w := 10368 * q + 7107) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 21323 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 42646) (w := 31104 * q + 21323) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 63970 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 21323) (w := 15552 * q + 10661) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 31985 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 63970) (w := 46656 * q + 31985) (by ring)]
    have e14 : hailstoneStep^[14] n = 139968 * q + 95956 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 31985) (w := 23328 * q + 15992) (by ring)]; ring
    have e15 : hailstoneStep^[15] n = 69984 * q + 47978 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 95956) (w := 69984 * q + 47978) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 23989 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 47978) (w := 34992 * q + 23989) (by ring)]
    have e17 : hailstoneStep^[17] n = 104976 * q + 71968 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 23989) (w := 17496 * q + 11994) (by ring)]; ring
    have e18 : hailstoneStep^[18] n = 52488 * q + 35984 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 71968) (w := 52488 * q + 35984) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 17992 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 35984) (w := 26244 * q + 17992) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 8996 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 17992) (w := 13122 * q + 8996) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 4498 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8996) (w := 6561 * q + 4498) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5871 (n : ℕ) (h : n % 8192 = 5871) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5871 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 5871 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 17614 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5871) (w := 4096 * q + 2935) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 8807 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 17614) (w := 12288 * q + 8807) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 26422 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8807) (w := 6144 * q + 4403) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 13211 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 26422) (w := 18432 * q + 13211) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 39634 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 13211) (w := 9216 * q + 6605) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 19817 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 39634) (w := 27648 * q + 19817) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 59452 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 19817) (w := 13824 * q + 9908) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 29726 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 59452) (w := 41472 * q + 29726) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 14863 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 29726) (w := 20736 * q + 14863) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 44590 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 14863) (w := 10368 * q + 7431) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 22295 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 44590) (w := 31104 * q + 22295) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 66886 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 22295) (w := 15552 * q + 11147) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 33443 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 66886) (w := 46656 * q + 33443) (by ring)]
    have e14 : hailstoneStep^[14] n = 139968 * q + 100330 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 33443) (w := 23328 * q + 16721) (by ring)]; ring
    have e15 : hailstoneStep^[15] n = 69984 * q + 50165 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 100330) (w := 69984 * q + 50165) (by ring)]
    have e16 : hailstoneStep^[16] n = 209952 * q + 150496 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 50165) (w := 34992 * q + 25082) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 104976 * q + 75248 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 150496) (w := 104976 * q + 75248) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 37624 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 75248) (w := 52488 * q + 37624) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 18812 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 37624) (w := 26244 * q + 18812) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 9406 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 18812) (w := 13122 * q + 9406) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 4703 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9406) (w := 6561 * q + 4703) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6607 (n : ℕ) (h : n % 8192 = 6607) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6607 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 6607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 19822 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6607) (w := 4096 * q + 3303) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 9911 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 19822) (w := 12288 * q + 9911) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 29734 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9911) (w := 6144 * q + 4955) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 14867 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 29734) (w := 18432 * q + 14867) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 44602 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 14867) (w := 9216 * q + 7433) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 22301 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 44602) (w := 27648 * q + 22301) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 66904 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 22301) (w := 13824 * q + 11150) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 33452 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 66904) (w := 41472 * q + 33452) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 16726 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 33452) (w := 20736 * q + 16726) (by ring)]
    have e10 : hailstoneStep^[10] n = 10368 * q + 8363 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 16726) (w := 10368 * q + 8363) (by ring)]
    have e11 : hailstoneStep^[11] n = 31104 * q + 25090 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 8363) (w := 5184 * q + 4181) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 15552 * q + 12545 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 25090) (w := 15552 * q + 12545) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 37636 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 12545) (w := 7776 * q + 6272) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 18818 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 37636) (w := 23328 * q + 18818) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 9409 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 18818) (w := 11664 * q + 9409) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 28228 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 9409) (w := 5832 * q + 4704) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 14114 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 28228) (w := 17496 * q + 14114) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 7057 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 14114) (w := 8748 * q + 7057) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 21172 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 7057) (w := 4374 * q + 3528) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 10586 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 21172) (w := 13122 * q + 10586) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 5293 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10586) (w := 6561 * q + 5293) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7023 (n : ℕ) (h : n % 8192 = 7023) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7023 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 7023 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 21070 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7023) (w := 4096 * q + 3511) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 10535 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 21070) (w := 12288 * q + 10535) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 31606 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10535) (w := 6144 * q + 5267) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 15803 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 31606) (w := 18432 * q + 15803) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 47410 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 15803) (w := 9216 * q + 7901) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 23705 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 47410) (w := 27648 * q + 23705) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 71116 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 23705) (w := 13824 * q + 11852) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 35558 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 71116) (w := 41472 * q + 35558) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 17779 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 35558) (w := 20736 * q + 17779) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 53338 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 17779) (w := 10368 * q + 8889) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 26669 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 53338) (w := 31104 * q + 26669) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 80008 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 26669) (w := 15552 * q + 13334) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 40004 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 80008) (w := 46656 * q + 40004) (by ring)]
    have e14 : hailstoneStep^[14] n = 23328 * q + 20002 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 40004) (w := 23328 * q + 20002) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 10001 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 20002) (w := 11664 * q + 10001) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 30004 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 10001) (w := 5832 * q + 5000) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 15002 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 30004) (w := 17496 * q + 15002) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 7501 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 15002) (w := 8748 * q + 7501) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 22504 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 7501) (w := 4374 * q + 3750) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 11252 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 22504) (w := 13122 * q + 11252) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 5626 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11252) (w := 6561 * q + 5626) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7375 (n : ℕ) (h : n % 8192 = 7375) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7375 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 7375 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 22126 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7375) (w := 4096 * q + 3687) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 11063 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 22126) (w := 12288 * q + 11063) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 33190 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11063) (w := 6144 * q + 5531) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 16595 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 33190) (w := 18432 * q + 16595) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 49786 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 16595) (w := 9216 * q + 8297) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 24893 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 49786) (w := 27648 * q + 24893) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 74680 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 24893) (w := 13824 * q + 12446) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 37340 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 74680) (w := 41472 * q + 37340) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 18670 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 37340) (w := 20736 * q + 18670) (by ring)]
    have e10 : hailstoneStep^[10] n = 10368 * q + 9335 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 18670) (w := 10368 * q + 9335) (by ring)]
    have e11 : hailstoneStep^[11] n = 31104 * q + 28006 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 9335) (w := 5184 * q + 4667) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 15552 * q + 14003 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 28006) (w := 15552 * q + 14003) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 42010 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 14003) (w := 7776 * q + 7001) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 21005 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 42010) (w := 23328 * q + 21005) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 63016 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 21005) (w := 11664 * q + 10502) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 31508 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 63016) (w := 34992 * q + 31508) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 15754 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 31508) (w := 17496 * q + 15754) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 7877 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 15754) (w := 8748 * q + 7877) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 23632 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 7877) (w := 4374 * q + 3938) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 11816 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 23632) (w := 13122 * q + 11816) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 5908 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11816) (w := 6561 * q + 5908) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7631 (n : ℕ) (h : n % 8192 = 7631) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7631 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 7631 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 22894 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7631) (w := 4096 * q + 3815) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 11447 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 22894) (w := 12288 * q + 11447) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 34342 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11447) (w := 6144 * q + 5723) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 17171 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 34342) (w := 18432 * q + 17171) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 51514 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 17171) (w := 9216 * q + 8585) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 25757 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 51514) (w := 27648 * q + 25757) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 77272 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 25757) (w := 13824 * q + 12878) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 38636 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 77272) (w := 41472 * q + 38636) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 19318 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 38636) (w := 20736 * q + 19318) (by ring)]
    have e10 : hailstoneStep^[10] n = 10368 * q + 9659 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 19318) (w := 10368 * q + 9659) (by ring)]
    have e11 : hailstoneStep^[11] n = 31104 * q + 28978 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 9659) (w := 5184 * q + 4829) (by ring)]; ring
    have e12 : hailstoneStep^[12] n = 15552 * q + 14489 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 28978) (w := 15552 * q + 14489) (by ring)]
    have e13 : hailstoneStep^[13] n = 46656 * q + 43468 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 14489) (w := 7776 * q + 7244) (by ring)]; ring
    have e14 : hailstoneStep^[14] n = 23328 * q + 21734 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 43468) (w := 23328 * q + 21734) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 10867 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 21734) (w := 11664 * q + 10867) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 32602 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 10867) (w := 5832 * q + 5433) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 16301 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 32602) (w := 17496 * q + 16301) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 48904 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 16301) (w := 8748 * q + 8150) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 24452 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 48904) (w := 26244 * q + 24452) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 12226 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 24452) (w := 13122 * q + 12226) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 6113 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12226) (w := 6561 * q + 6113) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7791 (n : ℕ) (h : n % 8192 = 7791) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7791 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 7791 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 23374 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7791) (w := 4096 * q + 3895) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 11687 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 23374) (w := 12288 * q + 11687) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 35062 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11687) (w := 6144 * q + 5843) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 17531 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 35062) (w := 18432 * q + 17531) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 52594 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 17531) (w := 9216 * q + 8765) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 26297 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 52594) (w := 27648 * q + 26297) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 78892 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 26297) (w := 13824 * q + 13148) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 39446 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 78892) (w := 41472 * q + 39446) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 19723 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 39446) (w := 20736 * q + 19723) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 59170 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 19723) (w := 10368 * q + 9861) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 29585 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 59170) (w := 31104 * q + 29585) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 88756 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 29585) (w := 15552 * q + 14792) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 44378 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 88756) (w := 46656 * q + 44378) (by ring)]
    have e14 : hailstoneStep^[14] n = 23328 * q + 22189 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 44378) (w := 23328 * q + 22189) (by ring)]
    have e15 : hailstoneStep^[15] n = 69984 * q + 66568 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 22189) (w := 11664 * q + 11094) (by ring)]; ring
    have e16 : hailstoneStep^[16] n = 34992 * q + 33284 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 66568) (w := 34992 * q + 33284) (by ring)]
    have e17 : hailstoneStep^[17] n = 17496 * q + 16642 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 33284) (w := 17496 * q + 16642) (by ring)]
    have e18 : hailstoneStep^[18] n = 8748 * q + 8321 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 16642) (w := 8748 * q + 8321) (by ring)]
    have e19 : hailstoneStep^[19] n = 26244 * q + 24964 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 8321) (w := 4374 * q + 4160) (by ring)]; ring
    have e20 : hailstoneStep^[20] n = 13122 * q + 12482 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 24964) (w := 13122 * q + 12482) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 6241 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12482) (w := 6561 * q + 6241) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_8047 (n : ℕ) (h : n % 8192 = 8047) :
    ∃ k : ℕ, hailstoneStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8047 := ⟨n / 8192, by omega⟩
  · have e0 : hailstoneStep^[0] n = 8192 * q + 8047 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : hailstoneStep^[1] n = 24576 * q + 24142 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 8047) (w := 4096 * q + 4023) (by ring)]; ring
    have e2 : hailstoneStep^[2] n = 12288 * q + 12071 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 24142) (w := 12288 * q + 12071) (by ring)]
    have e3 : hailstoneStep^[3] n = 36864 * q + 36214 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 12071) (w := 6144 * q + 6035) (by ring)]; ring
    have e4 : hailstoneStep^[4] n = 18432 * q + 18107 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 36214) (w := 18432 * q + 18107) (by ring)]
    have e5 : hailstoneStep^[5] n = 55296 * q + 54322 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 18107) (w := 9216 * q + 9053) (by ring)]; ring
    have e6 : hailstoneStep^[6] n = 27648 * q + 27161 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 54322) (w := 27648 * q + 27161) (by ring)]
    have e7 : hailstoneStep^[7] n = 82944 * q + 81484 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 27161) (w := 13824 * q + 13580) (by ring)]; ring
    have e8 : hailstoneStep^[8] n = 41472 * q + 40742 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 81484) (w := 41472 * q + 40742) (by ring)]
    have e9 : hailstoneStep^[9] n = 20736 * q + 20371 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 40742) (w := 20736 * q + 20371) (by ring)]
    have e10 : hailstoneStep^[10] n = 62208 * q + 61114 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 20371) (w := 10368 * q + 10185) (by ring)]; ring
    have e11 : hailstoneStep^[11] n = 31104 * q + 30557 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 61114) (w := 31104 * q + 30557) (by ring)]
    have e12 : hailstoneStep^[12] n = 93312 * q + 91672 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 30557) (w := 15552 * q + 15278) (by ring)]; ring
    have e13 : hailstoneStep^[13] n = 46656 * q + 45836 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 91672) (w := 46656 * q + 45836) (by ring)]
    have e14 : hailstoneStep^[14] n = 23328 * q + 22918 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 45836) (w := 23328 * q + 22918) (by ring)]
    have e15 : hailstoneStep^[15] n = 11664 * q + 11459 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 22918) (w := 11664 * q + 11459) (by ring)]
    have e16 : hailstoneStep^[16] n = 34992 * q + 34378 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 11459) (w := 5832 * q + 5729) (by ring)]; ring
    have e17 : hailstoneStep^[17] n = 17496 * q + 17189 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 34378) (w := 17496 * q + 17189) (by ring)]
    have e18 : hailstoneStep^[18] n = 52488 * q + 51568 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 17189) (w := 8748 * q + 8594) (by ring)]; ring
    have e19 : hailstoneStep^[19] n = 26244 * q + 25784 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 51568) (w := 26244 * q + 25784) (by ring)]
    have e20 : hailstoneStep^[20] n = 13122 * q + 12892 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 25784) (w := 13122 * q + 12892) (by ring)]
    have e21 : hailstoneStep^[21] n = 6561 * q + 6446 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12892) (w := 6561 * q + 6446) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a000079_R1_H3_R1.H1 := by
  intro n _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Ccol.d13_207 n (by omega)
  · exact OMA.Ccol.d13_303 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d12_463 n (by omega)
  · exact OMA.Ccol.d13_623 n (by omega)
  · exact OMA.Ccol.d13_719 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d12_879 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d13_1071 n (by omega)
  · exact OMA.Ccol.d13_1135 n (by omega)
  · exact OMA.Ccol.d12_1231 n (by omega)
  · exact OMA.Ccol.d13_1327 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d12_1647 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d12_2031 n (by omega)
  · exact OMA.Ccol.d13_2095 n (by omega)
  · exact OMA.Ccol.d12_2351 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d13_2607 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d12_3119 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d13_4079 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d12_463 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d12_879 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d13_5103 n (by omega)
  · exact OMA.Ccol.d12_1231 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d13_5615 n (by omega)
  · exact OMA.Ccol.d12_1647 n (by omega)
  · exact OMA.Ccol.d13_5871 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d12_2031 n (by omega)
  · exact OMA.Ccol.d12_2351 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d13_6607 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d13_7023 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
  · exact OMA.Ccol.d12_3119 n (by omega)
  · exact OMA.Ccol.d13_7375 n (by omega)
  · exact OMA.Ccol.d10_367 n (by omega)
  · exact OMA.Ccol.d13_7631 n (by omega)
  · exact OMA.Ccol.d13_7791 n (by omega)
  · exact OMA.Ccol.d10_815 n (by omega)
  · exact OMA.Ccol.d13_8047 n (by omega)
  · exact OMA.Ccol.d10_975 n (by omega)
