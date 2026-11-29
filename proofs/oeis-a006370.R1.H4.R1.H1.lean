import OMAReductions.R_oeis_a006370_R1_H4_R1
import Mathlib

open OMA.S_oeis_a006370

/-! Stopping-time certificates: for `n = 2^s q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.Ccol.sE {v w : ℕ} (h : v = 2 * w) : collatzStep v = w := by
  subst h; unfold collatzStep; rw [if_pos (even_two_mul w)]; omega

lemma OMA.Ccol.sO {v w : ℕ} (h : v = 2 * w + 1) : collatzStep v = 3 * v + 1 := by
  subst h; unfold collatzStep; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w)]

lemma OMA.Ccol.d8_95 (n : ℕ) (h : n % 256 = 95) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 95 := ⟨n / 256, by omega⟩
  · have e0 : collatzStep^[0] n = 256 * q + 95 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 768 * q + 286 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 256 * q + 95) (w := 128 * q + 47) (by ring)]; ring
    have e2 : collatzStep^[2] n = 384 * q + 143 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 768 * q + 286) (w := 384 * q + 143) (by ring)]
    have e3 : collatzStep^[3] n = 1152 * q + 430 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 384 * q + 143) (w := 192 * q + 71) (by ring)]; ring
    have e4 : collatzStep^[4] n = 576 * q + 215 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 1152 * q + 430) (w := 576 * q + 215) (by ring)]
    have e5 : collatzStep^[5] n = 1728 * q + 646 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 576 * q + 215) (w := 288 * q + 107) (by ring)]; ring
    have e6 : collatzStep^[6] n = 864 * q + 323 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 1728 * q + 646) (w := 864 * q + 323) (by ring)]
    have e7 : collatzStep^[7] n = 2592 * q + 970 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 864 * q + 323) (w := 432 * q + 161) (by ring)]; ring
    have e8 : collatzStep^[8] n = 1296 * q + 485 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 2592 * q + 970) (w := 1296 * q + 485) (by ring)]
    have e9 : collatzStep^[9] n = 3888 * q + 1456 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 1296 * q + 485) (w := 648 * q + 242) (by ring)]; ring
    have e10 : collatzStep^[10] n = 1944 * q + 728 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 3888 * q + 1456) (w := 1944 * q + 728) (by ring)]
    have e11 : collatzStep^[11] n = 972 * q + 364 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 1944 * q + 728) (w := 972 * q + 364) (by ring)]
    have e12 : collatzStep^[12] n = 486 * q + 182 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 972 * q + 364) (w := 486 * q + 182) (by ring)]
    have e13 : collatzStep^[13] n = 243 * q + 91 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 486 * q + 182) (w := 243 * q + 91) (by ring)]
    exact ⟨13, by rw [e13]; omega⟩
lemma OMA.Ccol.d13_191 (n : ℕ) (h : n % 8192 = 191) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 191 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 574 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 191) (w := 4096 * q + 95) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 287 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 574) (w := 12288 * q + 287) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 862 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 287) (w := 6144 * q + 143) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 431 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 862) (w := 18432 * q + 431) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 1294 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 431) (w := 9216 * q + 215) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 647 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 1294) (w := 27648 * q + 647) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 1942 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 647) (w := 13824 * q + 323) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 971 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 1942) (w := 41472 * q + 971) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 2914 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 971) (w := 20736 * q + 485) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 1457 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 2914) (w := 62208 * q + 1457) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 4372 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 1457) (w := 31104 * q + 728) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 2186 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 4372) (w := 93312 * q + 2186) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 1093 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 2186) (w := 46656 * q + 1093) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 3280 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 1093) (w := 23328 * q + 546) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 1640 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 3280) (w := 69984 * q + 1640) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 820 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 1640) (w := 34992 * q + 820) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 410 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 820) (w := 17496 * q + 410) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 205 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 410) (w := 8748 * q + 205) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 616 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 205) (w := 4374 * q + 102) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 308 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 616) (w := 13122 * q + 308) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 154 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 308) (w := 6561 * q + 154) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_255 (n : ℕ) (h : n % 8192 = 255) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 255 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 255 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 766 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 255) (w := 4096 * q + 127) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 383 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 766) (w := 12288 * q + 383) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 1150 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 383) (w := 6144 * q + 191) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 575 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 1150) (w := 18432 * q + 575) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 1726 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 575) (w := 9216 * q + 287) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 863 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 1726) (w := 27648 * q + 863) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 2590 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 863) (w := 13824 * q + 431) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 1295 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 2590) (w := 41472 * q + 1295) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 3886 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 1295) (w := 20736 * q + 647) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 1943 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 3886) (w := 62208 * q + 1943) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 5830 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 1943) (w := 31104 * q + 971) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 2915 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 5830) (w := 93312 * q + 2915) (by ring)]
    have e13 : collatzStep^[13] n = 279936 * q + 8746 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 93312 * q + 2915) (w := 46656 * q + 1457) (by ring)]; ring
    have e14 : collatzStep^[14] n = 139968 * q + 4373 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 279936 * q + 8746) (w := 139968 * q + 4373) (by ring)]
    have e15 : collatzStep^[15] n = 419904 * q + 13120 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 139968 * q + 4373) (w := 69984 * q + 2186) (by ring)]; ring
    have e16 : collatzStep^[16] n = 209952 * q + 6560 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 419904 * q + 13120) (w := 209952 * q + 6560) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 3280 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 6560) (w := 104976 * q + 3280) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 1640 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 3280) (w := 52488 * q + 1640) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 820 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 1640) (w := 26244 * q + 820) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 410 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 820) (w := 13122 * q + 410) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 205 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 410) (w := 6561 * q + 205) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d10_287 (n : ℕ) (h : n % 1024 = 287) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 287 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 287 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 862 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 287) (w := 512 * q + 143) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 431 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 862) (w := 1536 * q + 431) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 1294 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 431) (w := 768 * q + 215) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 647 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 1294) (w := 2304 * q + 647) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 1942 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 647) (w := 1152 * q + 323) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 971 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 1942) (w := 3456 * q + 971) (by ring)]
    have e7 : collatzStep^[7] n = 10368 * q + 2914 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 971) (w := 1728 * q + 485) (by ring)]; ring
    have e8 : collatzStep^[8] n = 5184 * q + 1457 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 2914) (w := 5184 * q + 1457) (by ring)]
    have e9 : collatzStep^[9] n = 15552 * q + 4372 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 5184 * q + 1457) (w := 2592 * q + 728) (by ring)]; ring
    have e10 : collatzStep^[10] n = 7776 * q + 2186 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 15552 * q + 4372) (w := 7776 * q + 2186) (by ring)]
    have e11 : collatzStep^[11] n = 3888 * q + 1093 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 2186) (w := 3888 * q + 1093) (by ring)]
    have e12 : collatzStep^[12] n = 11664 * q + 3280 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 3888 * q + 1093) (w := 1944 * q + 546) (by ring)]; ring
    have e13 : collatzStep^[13] n = 5832 * q + 1640 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 11664 * q + 3280) (w := 5832 * q + 1640) (by ring)]
    have e14 : collatzStep^[14] n = 2916 * q + 820 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 1640) (w := 2916 * q + 820) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 410 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 820) (w := 1458 * q + 410) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 205 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 410) (w := 729 * q + 205) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d12_383 (n : ℕ) (h : n % 4096 = 383) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 383 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 383 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 1150 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 383) (w := 2048 * q + 191) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 575 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 1150) (w := 6144 * q + 575) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 1726 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 575) (w := 3072 * q + 287) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 863 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 1726) (w := 9216 * q + 863) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 2590 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 863) (w := 4608 * q + 431) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 1295 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 2590) (w := 13824 * q + 1295) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 3886 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 1295) (w := 6912 * q + 647) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 1943 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 3886) (w := 20736 * q + 1943) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 5830 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 1943) (w := 10368 * q + 971) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 2915 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 5830) (w := 31104 * q + 2915) (by ring)]
    have e11 : collatzStep^[11] n = 93312 * q + 8746 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 31104 * q + 2915) (w := 15552 * q + 1457) (by ring)]; ring
    have e12 : collatzStep^[12] n = 46656 * q + 4373 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 93312 * q + 8746) (w := 46656 * q + 4373) (by ring)]
    have e13 : collatzStep^[13] n = 139968 * q + 13120 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 46656 * q + 4373) (w := 23328 * q + 2186) (by ring)]; ring
    have e14 : collatzStep^[14] n = 69984 * q + 6560 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 139968 * q + 13120) (w := 69984 * q + 6560) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 3280 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 6560) (w := 34992 * q + 3280) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 1640 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 3280) (w := 17496 * q + 1640) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 820 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 1640) (w := 8748 * q + 820) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 410 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 820) (w := 4374 * q + 410) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 205 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 410) (w := 2187 * q + 205) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_543 (n : ℕ) (h : n % 8192 = 543) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 543 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 543 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 1630 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 543) (w := 4096 * q + 271) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 815 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 1630) (w := 12288 * q + 815) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 2446 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 815) (w := 6144 * q + 407) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 1223 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 2446) (w := 18432 * q + 1223) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 3670 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 1223) (w := 9216 * q + 611) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 1835 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 3670) (w := 27648 * q + 1835) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 5506 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 1835) (w := 13824 * q + 917) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 2753 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 5506) (w := 41472 * q + 2753) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 8260 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 2753) (w := 20736 * q + 1376) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 4130 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 8260) (w := 62208 * q + 4130) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 2065 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 4130) (w := 31104 * q + 2065) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 6196 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 2065) (w := 15552 * q + 1032) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 3098 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 6196) (w := 46656 * q + 3098) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 1549 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 3098) (w := 23328 * q + 1549) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 4648 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 1549) (w := 11664 * q + 774) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 2324 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 4648) (w := 34992 * q + 2324) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 1162 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 2324) (w := 17496 * q + 1162) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 581 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 1162) (w := 8748 * q + 581) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 1744 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 581) (w := 4374 * q + 290) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 872 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 1744) (w := 13122 * q + 872) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 436 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 872) (w := 6561 * q + 436) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d10_575 (n : ℕ) (h : n % 1024 = 575) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 575 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 575 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 1726 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 575) (w := 512 * q + 287) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 863 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1726) (w := 1536 * q + 863) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 2590 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 863) (w := 768 * q + 431) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 1295 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 2590) (w := 2304 * q + 1295) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 3886 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 1295) (w := 1152 * q + 647) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 1943 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 3886) (w := 3456 * q + 1943) (by ring)]
    have e7 : collatzStep^[7] n = 10368 * q + 5830 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 1943) (w := 1728 * q + 971) (by ring)]; ring
    have e8 : collatzStep^[8] n = 5184 * q + 2915 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 5830) (w := 5184 * q + 2915) (by ring)]
    have e9 : collatzStep^[9] n = 15552 * q + 8746 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 5184 * q + 2915) (w := 2592 * q + 1457) (by ring)]; ring
    have e10 : collatzStep^[10] n = 7776 * q + 4373 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 15552 * q + 8746) (w := 7776 * q + 4373) (by ring)]
    have e11 : collatzStep^[11] n = 23328 * q + 13120 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 7776 * q + 4373) (w := 3888 * q + 2186) (by ring)]; ring
    have e12 : collatzStep^[12] n = 11664 * q + 6560 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 23328 * q + 13120) (w := 11664 * q + 6560) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 3280 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 11664 * q + 6560) (w := 5832 * q + 3280) (by ring)]
    have e14 : collatzStep^[14] n = 2916 * q + 1640 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 3280) (w := 2916 * q + 1640) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 820 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 1640) (w := 1458 * q + 820) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 410 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 820) (w := 729 * q + 410) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_735 (n : ℕ) (h : n % 1024 = 735) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 735 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 735 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 2206 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 735) (w := 512 * q + 367) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 1103 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 2206) (w := 1536 * q + 1103) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 3310 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 1103) (w := 768 * q + 551) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 1655 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 3310) (w := 2304 * q + 1655) (by ring)]
    have e5 : collatzStep^[5] n = 6912 * q + 4966 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 2304 * q + 1655) (w := 1152 * q + 827) (by ring)]; ring
    have e6 : collatzStep^[6] n = 3456 * q + 2483 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6912 * q + 4966) (w := 3456 * q + 2483) (by ring)]
    have e7 : collatzStep^[7] n = 10368 * q + 7450 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 3456 * q + 2483) (w := 1728 * q + 1241) (by ring)]; ring
    have e8 : collatzStep^[8] n = 5184 * q + 3725 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 10368 * q + 7450) (w := 5184 * q + 3725) (by ring)]
    have e9 : collatzStep^[9] n = 15552 * q + 11176 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 5184 * q + 3725) (w := 2592 * q + 1862) (by ring)]; ring
    have e10 : collatzStep^[10] n = 7776 * q + 5588 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 15552 * q + 11176) (w := 7776 * q + 5588) (by ring)]
    have e11 : collatzStep^[11] n = 3888 * q + 2794 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 5588) (w := 3888 * q + 2794) (by ring)]
    have e12 : collatzStep^[12] n = 1944 * q + 1397 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 2794) (w := 1944 * q + 1397) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 4192 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 1397) (w := 972 * q + 698) (by ring)]; ring
    have e14 : collatzStep^[14] n = 2916 * q + 2096 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 4192) (w := 2916 * q + 2096) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 1048 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 2096) (w := 1458 * q + 1048) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 524 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 1048) (w := 729 * q + 524) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_799 (n : ℕ) (h : n % 8192 = 799) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 799 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 799 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 2398 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 799) (w := 4096 * q + 399) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 1199 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 2398) (w := 12288 * q + 1199) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 3598 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1199) (w := 6144 * q + 599) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 1799 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 3598) (w := 18432 * q + 1799) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 5398 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 1799) (w := 9216 * q + 899) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 2699 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 5398) (w := 27648 * q + 2699) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 8098 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 2699) (w := 13824 * q + 1349) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 4049 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 8098) (w := 41472 * q + 4049) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 12148 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 4049) (w := 20736 * q + 2024) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 6074 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 12148) (w := 62208 * q + 6074) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 3037 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 6074) (w := 31104 * q + 3037) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 9112 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 3037) (w := 15552 * q + 1518) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 4556 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 9112) (w := 46656 * q + 4556) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 2278 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 4556) (w := 23328 * q + 2278) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 1139 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 2278) (w := 11664 * q + 1139) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 3418 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 1139) (w := 5832 * q + 569) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 1709 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 3418) (w := 17496 * q + 1709) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 5128 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 1709) (w := 8748 * q + 854) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 2564 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 5128) (w := 26244 * q + 2564) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 1282 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 2564) (w := 13122 * q + 1282) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 641 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1282) (w := 6561 * q + 641) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1087 (n : ℕ) (h : n % 4096 = 1087) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1087 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1087 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 3262 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1087) (w := 2048 * q + 543) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 1631 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 3262) (w := 6144 * q + 1631) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 4894 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 1631) (w := 3072 * q + 815) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 2447 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 4894) (w := 9216 * q + 2447) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 7342 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 2447) (w := 4608 * q + 1223) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 3671 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 7342) (w := 13824 * q + 3671) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 11014 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 3671) (w := 6912 * q + 1835) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 5507 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 11014) (w := 20736 * q + 5507) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 16522 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 5507) (w := 10368 * q + 2753) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 8261 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 16522) (w := 31104 * q + 8261) (by ring)]
    have e11 : collatzStep^[11] n = 93312 * q + 24784 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 31104 * q + 8261) (w := 15552 * q + 4130) (by ring)]; ring
    have e12 : collatzStep^[12] n = 46656 * q + 12392 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 93312 * q + 24784) (w := 46656 * q + 12392) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 6196 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 12392) (w := 23328 * q + 6196) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 3098 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 6196) (w := 11664 * q + 3098) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 1549 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 3098) (w := 5832 * q + 1549) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 4648 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 1549) (w := 2916 * q + 774) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 2324 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 4648) (w := 8748 * q + 2324) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1162 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 2324) (w := 4374 * q + 1162) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 581 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1162) (w := 2187 * q + 581) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_1215 (n : ℕ) (h : n % 8192 = 1215) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1215 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1215 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 3646 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1215) (w := 4096 * q + 607) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 1823 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3646) (w := 12288 * q + 1823) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 5470 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1823) (w := 6144 * q + 911) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 2735 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 5470) (w := 18432 * q + 2735) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 8206 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2735) (w := 9216 * q + 1367) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 4103 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 8206) (w := 27648 * q + 4103) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 12310 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 4103) (w := 13824 * q + 2051) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 6155 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 12310) (w := 41472 * q + 6155) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 18466 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 6155) (w := 20736 * q + 3077) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 9233 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 18466) (w := 62208 * q + 9233) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 27700 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 9233) (w := 31104 * q + 4616) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 13850 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 27700) (w := 93312 * q + 13850) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 6925 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 13850) (w := 46656 * q + 6925) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 20776 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 6925) (w := 23328 * q + 3462) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 10388 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 20776) (w := 69984 * q + 10388) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 5194 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 10388) (w := 34992 * q + 5194) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 2597 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 5194) (w := 17496 * q + 2597) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 7792 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 2597) (w := 8748 * q + 1298) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 3896 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 7792) (w := 26244 * q + 3896) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 1948 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 3896) (w := 13122 * q + 1948) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 974 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 1948) (w := 6561 * q + 974) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_1247 (n : ℕ) (h : n % 8192 = 1247) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1247 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1247 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 3742 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1247) (w := 4096 * q + 623) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 1871 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 3742) (w := 12288 * q + 1871) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 5614 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 1871) (w := 6144 * q + 935) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 2807 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 5614) (w := 18432 * q + 2807) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 8422 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 2807) (w := 9216 * q + 1403) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 4211 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 8422) (w := 27648 * q + 4211) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 12634 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 4211) (w := 13824 * q + 2105) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 6317 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 12634) (w := 41472 * q + 6317) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 18952 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 6317) (w := 20736 * q + 3158) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 9476 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 18952) (w := 62208 * q + 9476) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 4738 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 9476) (w := 31104 * q + 4738) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 2369 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 4738) (w := 15552 * q + 2369) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 7108 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 2369) (w := 7776 * q + 1184) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 3554 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 7108) (w := 23328 * q + 3554) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 1777 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 3554) (w := 11664 * q + 1777) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 5332 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 1777) (w := 5832 * q + 888) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 2666 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 5332) (w := 17496 * q + 2666) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 1333 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 2666) (w := 8748 * q + 1333) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 4000 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 1333) (w := 4374 * q + 666) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 2000 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 4000) (w := 13122 * q + 2000) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1000 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 2000) (w := 6561 * q + 1000) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_1567 (n : ℕ) (h : n % 8192 = 1567) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1567 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1567 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 4702 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1567) (w := 4096 * q + 783) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 2351 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 4702) (w := 12288 * q + 2351) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 7054 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 2351) (w := 6144 * q + 1175) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 3527 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 7054) (w := 18432 * q + 3527) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 10582 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 3527) (w := 9216 * q + 1763) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 5291 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 10582) (w := 27648 * q + 5291) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 15874 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 5291) (w := 13824 * q + 2645) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 7937 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 15874) (w := 41472 * q + 7937) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 23812 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 7937) (w := 20736 * q + 3968) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 11906 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 23812) (w := 62208 * q + 11906) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 5953 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 11906) (w := 31104 * q + 5953) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 17860 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 5953) (w := 15552 * q + 2976) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 8930 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 17860) (w := 46656 * q + 8930) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 4465 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 8930) (w := 23328 * q + 4465) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 13396 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 4465) (w := 11664 * q + 2232) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 6698 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 13396) (w := 34992 * q + 6698) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 3349 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 6698) (w := 17496 * q + 3349) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 10048 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 3349) (w := 8748 * q + 1674) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 5024 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 10048) (w := 26244 * q + 5024) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 2512 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 5024) (w := 13122 * q + 2512) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1256 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 2512) (w := 6561 * q + 1256) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_1727 (n : ℕ) (h : n % 8192 = 1727) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1727 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1727 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 5182 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1727) (w := 4096 * q + 863) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 2591 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 5182) (w := 12288 * q + 2591) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 7774 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 2591) (w := 6144 * q + 1295) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 3887 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 7774) (w := 18432 * q + 3887) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 11662 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 3887) (w := 9216 * q + 1943) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 5831 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 11662) (w := 27648 * q + 5831) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 17494 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 5831) (w := 13824 * q + 2915) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 8747 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 17494) (w := 41472 * q + 8747) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 26242 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 8747) (w := 20736 * q + 4373) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 13121 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 26242) (w := 62208 * q + 13121) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 39364 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 13121) (w := 31104 * q + 6560) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 19682 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 39364) (w := 93312 * q + 19682) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 9841 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 19682) (w := 46656 * q + 9841) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 29524 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 9841) (w := 23328 * q + 4920) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 14762 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 29524) (w := 69984 * q + 14762) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 7381 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 14762) (w := 34992 * q + 7381) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 22144 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 7381) (w := 17496 * q + 3690) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 11072 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 22144) (w := 52488 * q + 11072) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 5536 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 11072) (w := 26244 * q + 5536) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 2768 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 5536) (w := 13122 * q + 2768) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1384 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 2768) (w := 6561 * q + 1384) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1823 (n : ℕ) (h : n % 4096 = 1823) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1823 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1823 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 5470 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1823) (w := 2048 * q + 911) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 2735 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 5470) (w := 6144 * q + 2735) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 8206 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2735) (w := 3072 * q + 1367) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 4103 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 8206) (w := 9216 * q + 4103) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 12310 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 4103) (w := 4608 * q + 2051) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 6155 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 12310) (w := 13824 * q + 6155) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 18466 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 6155) (w := 6912 * q + 3077) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 9233 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 18466) (w := 20736 * q + 9233) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 27700 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 9233) (w := 10368 * q + 4616) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 13850 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 27700) (w := 31104 * q + 13850) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 6925 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 13850) (w := 15552 * q + 6925) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 20776 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 6925) (w := 7776 * q + 3462) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 10388 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 20776) (w := 23328 * q + 10388) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 5194 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 10388) (w := 11664 * q + 5194) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 2597 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 5194) (w := 5832 * q + 2597) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 7792 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 2597) (w := 2916 * q + 1298) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 3896 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 7792) (w := 8748 * q + 3896) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1948 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3896) (w := 4374 * q + 1948) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 974 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1948) (w := 2187 * q + 974) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_1855 (n : ℕ) (h : n % 4096 = 1855) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1855 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1855 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 5566 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1855) (w := 2048 * q + 927) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 2783 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 5566) (w := 6144 * q + 2783) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 8350 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2783) (w := 3072 * q + 1391) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 4175 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 8350) (w := 9216 * q + 4175) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 12526 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 4175) (w := 4608 * q + 2087) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 6263 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 12526) (w := 13824 * q + 6263) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 18790 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 6263) (w := 6912 * q + 3131) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 9395 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 18790) (w := 20736 * q + 9395) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 28186 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 9395) (w := 10368 * q + 4697) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 14093 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 28186) (w := 31104 * q + 14093) (by ring)]
    have e11 : collatzStep^[11] n = 93312 * q + 42280 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 31104 * q + 14093) (w := 15552 * q + 7046) (by ring)]; ring
    have e12 : collatzStep^[12] n = 46656 * q + 21140 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 93312 * q + 42280) (w := 46656 * q + 21140) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 10570 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 21140) (w := 23328 * q + 10570) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 5285 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 10570) (w := 11664 * q + 5285) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 15856 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 5285) (w := 5832 * q + 2642) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 7928 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 15856) (w := 17496 * q + 7928) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 3964 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 7928) (w := 8748 * q + 3964) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1982 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3964) (w := 4374 * q + 1982) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 991 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1982) (w := 2187 * q + 991) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_1983 (n : ℕ) (h : n % 8192 = 1983) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1983 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1983 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 5950 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1983) (w := 4096 * q + 991) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 2975 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 5950) (w := 12288 * q + 2975) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 8926 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 2975) (w := 6144 * q + 1487) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 4463 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 8926) (w := 18432 * q + 4463) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 13390 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 4463) (w := 9216 * q + 2231) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 6695 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 13390) (w := 27648 * q + 6695) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 20086 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 6695) (w := 13824 * q + 3347) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 10043 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 20086) (w := 41472 * q + 10043) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 30130 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 10043) (w := 20736 * q + 5021) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 15065 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 30130) (w := 62208 * q + 15065) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 45196 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 15065) (w := 31104 * q + 7532) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 22598 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 45196) (w := 93312 * q + 22598) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 11299 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 22598) (w := 46656 * q + 11299) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 33898 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 11299) (w := 23328 * q + 5649) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 16949 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 33898) (w := 69984 * q + 16949) (by ring)]
    have e16 : collatzStep^[16] n = 209952 * q + 50848 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 16949) (w := 34992 * q + 8474) (by ring)]; ring
    have e17 : collatzStep^[17] n = 104976 * q + 25424 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 50848) (w := 104976 * q + 25424) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 12712 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 25424) (w := 52488 * q + 12712) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 6356 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 12712) (w := 26244 * q + 6356) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 3178 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 6356) (w := 13122 * q + 3178) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1589 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3178) (w := 6561 * q + 1589) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_2015 (n : ℕ) (h : n % 8192 = 2015) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2015 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2015 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 6046 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2015) (w := 4096 * q + 1007) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3023 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6046) (w := 12288 * q + 3023) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 9070 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3023) (w := 6144 * q + 1511) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 4535 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 9070) (w := 18432 * q + 4535) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 13606 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 4535) (w := 9216 * q + 2267) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 6803 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 13606) (w := 27648 * q + 6803) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 20410 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 6803) (w := 13824 * q + 3401) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 10205 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 20410) (w := 41472 * q + 10205) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 30616 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 10205) (w := 20736 * q + 5102) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 15308 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 30616) (w := 62208 * q + 15308) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 7654 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 15308) (w := 31104 * q + 7654) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 3827 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 7654) (w := 15552 * q + 3827) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 11482 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 3827) (w := 7776 * q + 1913) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 5741 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 11482) (w := 23328 * q + 5741) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 17224 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 5741) (w := 11664 * q + 2870) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 8612 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 17224) (w := 34992 * q + 8612) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 4306 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 8612) (w := 17496 * q + 4306) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 2153 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 4306) (w := 8748 * q + 2153) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 6460 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 2153) (w := 4374 * q + 1076) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 3230 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 6460) (w := 13122 * q + 3230) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1615 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3230) (w := 6561 * q + 1615) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_2079 (n : ℕ) (h : n % 8192 = 2079) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2079 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 6238 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2079) (w := 4096 * q + 1039) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3119 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6238) (w := 12288 * q + 3119) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 9358 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3119) (w := 6144 * q + 1559) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 4679 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 9358) (w := 18432 * q + 4679) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 14038 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 4679) (w := 9216 * q + 2339) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 7019 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 14038) (w := 27648 * q + 7019) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 21058 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 7019) (w := 13824 * q + 3509) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 10529 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 21058) (w := 41472 * q + 10529) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 31588 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 10529) (w := 20736 * q + 5264) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 15794 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 31588) (w := 62208 * q + 15794) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 7897 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 15794) (w := 31104 * q + 7897) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 23692 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 7897) (w := 15552 * q + 3948) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 11846 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 23692) (w := 46656 * q + 11846) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 5923 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 11846) (w := 23328 * q + 5923) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 17770 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 5923) (w := 11664 * q + 2961) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 8885 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 17770) (w := 34992 * q + 8885) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 26656 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 8885) (w := 17496 * q + 4442) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 13328 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 26656) (w := 52488 * q + 13328) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 6664 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 13328) (w := 26244 * q + 6664) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 3332 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 6664) (w := 13122 * q + 3332) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1666 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3332) (w := 6561 * q + 1666) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_2239 (n : ℕ) (h : n % 4096 = 2239) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2239 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2239 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 6718 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2239) (w := 2048 * q + 1119) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 3359 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 6718) (w := 6144 * q + 3359) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 10078 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3359) (w := 3072 * q + 1679) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 5039 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 10078) (w := 9216 * q + 5039) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 15118 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 5039) (w := 4608 * q + 2519) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 7559 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 15118) (w := 13824 * q + 7559) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 22678 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 7559) (w := 6912 * q + 3779) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 11339 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 22678) (w := 20736 * q + 11339) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 34018 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 11339) (w := 10368 * q + 5669) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 17009 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 34018) (w := 31104 * q + 17009) (by ring)]
    have e11 : collatzStep^[11] n = 93312 * q + 51028 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 31104 * q + 17009) (w := 15552 * q + 8504) (by ring)]; ring
    have e12 : collatzStep^[12] n = 46656 * q + 25514 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 93312 * q + 51028) (w := 46656 * q + 25514) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 12757 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 25514) (w := 23328 * q + 12757) (by ring)]
    have e14 : collatzStep^[14] n = 69984 * q + 38272 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 23328 * q + 12757) (w := 11664 * q + 6378) (by ring)]; ring
    have e15 : collatzStep^[15] n = 34992 * q + 19136 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 38272) (w := 34992 * q + 19136) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 9568 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 19136) (w := 17496 * q + 9568) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 4784 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 9568) (w := 8748 * q + 4784) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 2392 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 4784) (w := 4374 * q + 2392) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1196 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2392) (w := 2187 * q + 1196) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2271 (n : ℕ) (h : n % 8192 = 2271) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2271 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2271 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 6814 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2271) (w := 4096 * q + 1135) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3407 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6814) (w := 12288 * q + 3407) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 10222 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3407) (w := 6144 * q + 1703) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 5111 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 10222) (w := 18432 * q + 5111) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 15334 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 5111) (w := 9216 * q + 2555) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 7667 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 15334) (w := 27648 * q + 7667) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 23002 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 7667) (w := 13824 * q + 3833) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 11501 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 23002) (w := 41472 * q + 11501) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 34504 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 11501) (w := 20736 * q + 5750) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 17252 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 34504) (w := 62208 * q + 17252) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 8626 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 17252) (w := 31104 * q + 8626) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 4313 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 8626) (w := 15552 * q + 4313) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 12940 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 4313) (w := 7776 * q + 2156) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 6470 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 12940) (w := 23328 * q + 6470) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 3235 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 6470) (w := 11664 * q + 3235) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 9706 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 3235) (w := 5832 * q + 1617) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 4853 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 9706) (w := 17496 * q + 4853) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 14560 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 4853) (w := 8748 * q + 2426) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 7280 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 14560) (w := 26244 * q + 7280) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 3640 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 7280) (w := 13122 * q + 3640) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1820 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3640) (w := 6561 * q + 1820) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_2431 (n : ℕ) (h : n % 8192 = 2431) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2431 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2431 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 7294 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2431) (w := 4096 * q + 1215) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3647 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 7294) (w := 12288 * q + 3647) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 10942 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3647) (w := 6144 * q + 1823) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 5471 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 10942) (w := 18432 * q + 5471) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 16414 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 5471) (w := 9216 * q + 2735) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 8207 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 16414) (w := 27648 * q + 8207) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 24622 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 8207) (w := 13824 * q + 4103) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 12311 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 24622) (w := 41472 * q + 12311) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 36934 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 12311) (w := 20736 * q + 6155) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 18467 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 36934) (w := 62208 * q + 18467) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 55402 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 18467) (w := 31104 * q + 9233) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 27701 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 55402) (w := 93312 * q + 27701) (by ring)]
    have e13 : collatzStep^[13] n = 279936 * q + 83104 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 93312 * q + 27701) (w := 46656 * q + 13850) (by ring)]; ring
    have e14 : collatzStep^[14] n = 139968 * q + 41552 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 279936 * q + 83104) (w := 139968 * q + 41552) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 20776 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 41552) (w := 69984 * q + 20776) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 10388 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 20776) (w := 34992 * q + 10388) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 5194 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 10388) (w := 17496 * q + 5194) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 2597 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 5194) (w := 8748 * q + 2597) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 7792 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 2597) (w := 4374 * q + 1298) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 3896 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 7792) (w := 13122 * q + 3896) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1948 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3896) (w := 6561 * q + 1948) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_2591 (n : ℕ) (h : n % 4096 = 2591) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2591 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2591 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 7774 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2591) (w := 2048 * q + 1295) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 3887 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 7774) (w := 6144 * q + 3887) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 11662 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3887) (w := 3072 * q + 1943) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 5831 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 11662) (w := 9216 * q + 5831) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 17494 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 5831) (w := 4608 * q + 2915) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 8747 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 17494) (w := 13824 * q + 8747) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 26242 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 8747) (w := 6912 * q + 4373) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 13121 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 26242) (w := 20736 * q + 13121) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 39364 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 13121) (w := 10368 * q + 6560) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 19682 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 39364) (w := 31104 * q + 19682) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 9841 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 19682) (w := 15552 * q + 9841) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 29524 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 9841) (w := 7776 * q + 4920) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 14762 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 29524) (w := 23328 * q + 14762) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 7381 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 14762) (w := 11664 * q + 7381) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 22144 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 7381) (w := 5832 * q + 3690) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 11072 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 22144) (w := 17496 * q + 11072) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 5536 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 11072) (w := 8748 * q + 5536) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 2768 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 5536) (w := 4374 * q + 2768) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1384 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2768) (w := 2187 * q + 1384) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_2975 (n : ℕ) (h : n % 4096 = 2975) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2975 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2975 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 8926 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2975) (w := 2048 * q + 1487) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 4463 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 8926) (w := 6144 * q + 4463) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 13390 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 4463) (w := 3072 * q + 2231) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 6695 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 13390) (w := 9216 * q + 6695) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 20086 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 6695) (w := 4608 * q + 3347) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 10043 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 20086) (w := 13824 * q + 10043) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 30130 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 10043) (w := 6912 * q + 5021) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 15065 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 30130) (w := 20736 * q + 15065) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 45196 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 15065) (w := 10368 * q + 7532) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 22598 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 45196) (w := 31104 * q + 22598) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 11299 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 22598) (w := 15552 * q + 11299) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 33898 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 11299) (w := 7776 * q + 5649) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 16949 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 33898) (w := 23328 * q + 16949) (by ring)]
    have e14 : collatzStep^[14] n = 69984 * q + 50848 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 23328 * q + 16949) (w := 11664 * q + 8474) (by ring)]; ring
    have e15 : collatzStep^[15] n = 34992 * q + 25424 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 50848) (w := 34992 * q + 25424) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 12712 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 25424) (w := 17496 * q + 12712) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 6356 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 12712) (w := 8748 * q + 6356) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3178 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 6356) (w := 4374 * q + 3178) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1589 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3178) (w := 2187 * q + 1589) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_3039 (n : ℕ) (h : n % 8192 = 3039) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3039 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3039 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 9118 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3039) (w := 4096 * q + 1519) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 4559 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 9118) (w := 12288 * q + 4559) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 13678 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 4559) (w := 6144 * q + 2279) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 6839 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 13678) (w := 18432 * q + 6839) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 20518 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 6839) (w := 9216 * q + 3419) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 10259 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 20518) (w := 27648 * q + 10259) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 30778 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 10259) (w := 13824 * q + 5129) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 15389 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 30778) (w := 41472 * q + 15389) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 46168 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 15389) (w := 20736 * q + 7694) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 23084 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 46168) (w := 62208 * q + 23084) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 11542 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 23084) (w := 31104 * q + 11542) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 5771 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 11542) (w := 15552 * q + 5771) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 17314 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 5771) (w := 7776 * q + 2885) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 8657 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 17314) (w := 23328 * q + 8657) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 25972 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 8657) (w := 11664 * q + 4328) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 12986 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 25972) (w := 34992 * q + 12986) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 6493 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 12986) (w := 17496 * q + 6493) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 19480 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 6493) (w := 8748 * q + 3246) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 9740 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 19480) (w := 26244 * q + 9740) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 4870 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 9740) (w := 13122 * q + 4870) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2435 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 4870) (w := 6561 * q + 2435) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_3135 (n : ℕ) (h : n % 8192 = 3135) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3135 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3135 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 9406 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3135) (w := 4096 * q + 1567) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 4703 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 9406) (w := 12288 * q + 4703) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 14110 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 4703) (w := 6144 * q + 2351) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 7055 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 14110) (w := 18432 * q + 7055) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 21166 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 7055) (w := 9216 * q + 3527) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 10583 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 21166) (w := 27648 * q + 10583) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 31750 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 10583) (w := 13824 * q + 5291) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 15875 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 31750) (w := 41472 * q + 15875) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 47626 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 15875) (w := 20736 * q + 7937) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 23813 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 47626) (w := 62208 * q + 23813) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 71440 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 23813) (w := 31104 * q + 11906) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 35720 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 71440) (w := 93312 * q + 35720) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 17860 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 35720) (w := 46656 * q + 17860) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 8930 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 17860) (w := 23328 * q + 8930) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 4465 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 8930) (w := 11664 * q + 4465) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 13396 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 4465) (w := 5832 * q + 2232) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 6698 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 13396) (w := 17496 * q + 6698) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 3349 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 6698) (w := 8748 * q + 3349) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 10048 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 3349) (w := 4374 * q + 1674) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 5024 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 10048) (w := 13122 * q + 5024) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2512 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 5024) (w := 6561 * q + 2512) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_3295 (n : ℕ) (h : n % 4096 = 3295) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3295 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 3295 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 9886 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3295) (w := 2048 * q + 1647) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 4943 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 9886) (w := 6144 * q + 4943) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 14830 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 4943) (w := 3072 * q + 2471) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 7415 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 14830) (w := 9216 * q + 7415) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 22246 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 7415) (w := 4608 * q + 3707) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 11123 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 22246) (w := 13824 * q + 11123) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 33370 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 11123) (w := 6912 * q + 5561) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 16685 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 33370) (w := 20736 * q + 16685) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 50056 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 16685) (w := 10368 * q + 8342) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 25028 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 50056) (w := 31104 * q + 25028) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 12514 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 25028) (w := 15552 * q + 12514) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 6257 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 12514) (w := 7776 * q + 6257) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 18772 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 6257) (w := 3888 * q + 3128) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 9386 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 18772) (w := 11664 * q + 9386) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 4693 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 9386) (w := 5832 * q + 4693) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 14080 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 4693) (w := 2916 * q + 2346) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 7040 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 14080) (w := 8748 * q + 7040) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3520 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 7040) (w := 4374 * q + 3520) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1760 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3520) (w := 2187 * q + 1760) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_3455 (n : ℕ) (h : n % 8192 = 3455) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3455 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3455 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 10366 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3455) (w := 4096 * q + 1727) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5183 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 10366) (w := 12288 * q + 5183) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 15550 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5183) (w := 6144 * q + 2591) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 7775 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 15550) (w := 18432 * q + 7775) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 23326 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 7775) (w := 9216 * q + 3887) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 11663 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 23326) (w := 27648 * q + 11663) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 34990 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 11663) (w := 13824 * q + 5831) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 17495 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 34990) (w := 41472 * q + 17495) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 52486 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 17495) (w := 20736 * q + 8747) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 26243 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 52486) (w := 62208 * q + 26243) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 78730 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 26243) (w := 31104 * q + 13121) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 39365 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 78730) (w := 93312 * q + 39365) (by ring)]
    have e13 : collatzStep^[13] n = 279936 * q + 118096 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 93312 * q + 39365) (w := 46656 * q + 19682) (by ring)]; ring
    have e14 : collatzStep^[14] n = 139968 * q + 59048 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 279936 * q + 118096) (w := 139968 * q + 59048) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 29524 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 59048) (w := 69984 * q + 29524) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 14762 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 29524) (w := 34992 * q + 14762) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 7381 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 14762) (w := 17496 * q + 7381) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 22144 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 7381) (w := 8748 * q + 3690) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 11072 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 22144) (w := 26244 * q + 11072) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 5536 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 11072) (w := 13122 * q + 5536) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2768 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 5536) (w := 6561 * q + 2768) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_3551 (n : ℕ) (h : n % 8192 = 3551) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3551 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3551 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 10654 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3551) (w := 4096 * q + 1775) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5327 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 10654) (w := 12288 * q + 5327) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 15982 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5327) (w := 6144 * q + 2663) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 7991 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 15982) (w := 18432 * q + 7991) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 23974 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 7991) (w := 9216 * q + 3995) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 11987 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 23974) (w := 27648 * q + 11987) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 35962 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 11987) (w := 13824 * q + 5993) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 17981 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 35962) (w := 41472 * q + 17981) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 53944 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 17981) (w := 20736 * q + 8990) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 26972 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 53944) (w := 62208 * q + 26972) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 13486 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 26972) (w := 31104 * q + 13486) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 6743 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 13486) (w := 15552 * q + 6743) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 20230 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 6743) (w := 7776 * q + 3371) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 10115 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 20230) (w := 23328 * q + 10115) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 30346 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 10115) (w := 11664 * q + 5057) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 15173 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 30346) (w := 34992 * q + 15173) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 45520 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 15173) (w := 17496 * q + 7586) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 22760 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 45520) (w := 52488 * q + 22760) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 11380 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 22760) (w := 26244 * q + 11380) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 5690 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 11380) (w := 13122 * q + 5690) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2845 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 5690) (w := 6561 * q + 2845) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_3903 (n : ℕ) (h : n % 8192 = 3903) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3903 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3903 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 11710 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3903) (w := 4096 * q + 1951) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5855 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 11710) (w := 12288 * q + 5855) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 17566 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5855) (w := 6144 * q + 2927) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 8783 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 17566) (w := 18432 * q + 8783) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 26350 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 8783) (w := 9216 * q + 4391) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 13175 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 26350) (w := 27648 * q + 13175) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 39526 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 13175) (w := 13824 * q + 6587) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 19763 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 39526) (w := 41472 * q + 19763) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 59290 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 19763) (w := 20736 * q + 9881) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 29645 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 59290) (w := 62208 * q + 29645) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 88936 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 29645) (w := 31104 * q + 14822) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 44468 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 88936) (w := 93312 * q + 44468) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 22234 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 44468) (w := 46656 * q + 22234) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 11117 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 22234) (w := 23328 * q + 11117) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 33352 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 11117) (w := 11664 * q + 5558) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 16676 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 33352) (w := 34992 * q + 16676) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 8338 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 16676) (w := 17496 * q + 8338) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 4169 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 8338) (w := 8748 * q + 4169) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 12508 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 4169) (w := 4374 * q + 2084) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 6254 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 12508) (w := 13122 * q + 6254) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3127 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6254) (w := 6561 * q + 3127) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_3967 (n : ℕ) (h : n % 8192 = 3967) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3967 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3967 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 11902 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3967) (w := 4096 * q + 1983) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5951 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 11902) (w := 12288 * q + 5951) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 17854 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5951) (w := 6144 * q + 2975) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 8927 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 17854) (w := 18432 * q + 8927) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 26782 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 8927) (w := 9216 * q + 4463) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 13391 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 26782) (w := 27648 * q + 13391) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 40174 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 13391) (w := 13824 * q + 6695) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 20087 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 40174) (w := 41472 * q + 20087) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 60262 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 20087) (w := 20736 * q + 10043) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 30131 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 60262) (w := 62208 * q + 30131) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 90394 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 30131) (w := 31104 * q + 15065) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 45197 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 90394) (w := 93312 * q + 45197) (by ring)]
    have e13 : collatzStep^[13] n = 279936 * q + 135592 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 93312 * q + 45197) (w := 46656 * q + 22598) (by ring)]; ring
    have e14 : collatzStep^[14] n = 139968 * q + 67796 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 279936 * q + 135592) (w := 139968 * q + 67796) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 33898 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 67796) (w := 69984 * q + 33898) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 16949 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 33898) (w := 34992 * q + 16949) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 50848 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 16949) (w := 17496 * q + 8474) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 25424 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 50848) (w := 52488 * q + 25424) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 12712 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 25424) (w := 26244 * q + 12712) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 6356 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 12712) (w := 13122 * q + 6356) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3178 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6356) (w := 6561 * q + 3178) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_4063 (n : ℕ) (h : n % 4096 = 4063) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 4063 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 4063 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 12190 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 4063) (w := 2048 * q + 2031) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 6095 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 12190) (w := 6144 * q + 6095) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 18286 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 6095) (w := 3072 * q + 3047) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 9143 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 18286) (w := 9216 * q + 9143) (by ring)]
    have e5 : collatzStep^[5] n = 27648 * q + 27430 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 9216 * q + 9143) (w := 4608 * q + 4571) (by ring)]; ring
    have e6 : collatzStep^[6] n = 13824 * q + 13715 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 27648 * q + 27430) (w := 13824 * q + 13715) (by ring)]
    have e7 : collatzStep^[7] n = 41472 * q + 41146 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 13824 * q + 13715) (w := 6912 * q + 6857) (by ring)]; ring
    have e8 : collatzStep^[8] n = 20736 * q + 20573 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 41472 * q + 41146) (w := 20736 * q + 20573) (by ring)]
    have e9 : collatzStep^[9] n = 62208 * q + 61720 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 20736 * q + 20573) (w := 10368 * q + 10286) (by ring)]; ring
    have e10 : collatzStep^[10] n = 31104 * q + 30860 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 62208 * q + 61720) (w := 31104 * q + 30860) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 15430 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 30860) (w := 15552 * q + 15430) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 7715 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 15430) (w := 7776 * q + 7715) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 23146 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 7715) (w := 3888 * q + 3857) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 11573 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 23146) (w := 11664 * q + 11573) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 34720 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 11573) (w := 5832 * q + 5786) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 17360 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 34720) (w := 17496 * q + 17360) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 8680 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 17360) (w := 8748 * q + 8680) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 4340 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 8680) (w := 4374 * q + 4340) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 2170 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 4340) (w := 2187 * q + 2170) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_4159 (n : ℕ) (h : n % 8192 = 4159) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4159 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4159 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 12478 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4159) (w := 4096 * q + 2079) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6239 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12478) (w := 12288 * q + 6239) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 18718 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6239) (w := 6144 * q + 3119) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 9359 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 18718) (w := 18432 * q + 9359) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 28078 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 9359) (w := 9216 * q + 4679) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 14039 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 28078) (w := 27648 * q + 14039) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 42118 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 14039) (w := 13824 * q + 7019) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 21059 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 42118) (w := 41472 * q + 21059) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 63178 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 21059) (w := 20736 * q + 10529) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 31589 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 63178) (w := 62208 * q + 31589) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 94768 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 31589) (w := 31104 * q + 15794) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 47384 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 94768) (w := 93312 * q + 47384) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 23692 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 47384) (w := 46656 * q + 23692) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 11846 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 23692) (w := 23328 * q + 11846) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 5923 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 11846) (w := 11664 * q + 5923) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 17770 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 5923) (w := 5832 * q + 2961) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 8885 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 17770) (w := 17496 * q + 8885) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 26656 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 8885) (w := 8748 * q + 4442) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 13328 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 26656) (w := 26244 * q + 13328) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 6664 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13328) (w := 13122 * q + 6664) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3332 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6664) (w := 6561 * q + 3332) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4223 (n : ℕ) (h : n % 8192 = 4223) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4223 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4223 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 12670 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4223) (w := 4096 * q + 2111) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6335 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12670) (w := 12288 * q + 6335) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 19006 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6335) (w := 6144 * q + 3167) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 9503 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 19006) (w := 18432 * q + 9503) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 28510 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 9503) (w := 9216 * q + 4751) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 14255 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 28510) (w := 27648 * q + 14255) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 42766 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 14255) (w := 13824 * q + 7127) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 21383 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 42766) (w := 41472 * q + 21383) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 64150 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 21383) (w := 20736 * q + 10691) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 32075 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 64150) (w := 62208 * q + 32075) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 96226 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 32075) (w := 31104 * q + 16037) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 48113 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 96226) (w := 93312 * q + 48113) (by ring)]
    have e13 : collatzStep^[13] n = 279936 * q + 144340 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 93312 * q + 48113) (w := 46656 * q + 24056) (by ring)]; ring
    have e14 : collatzStep^[14] n = 139968 * q + 72170 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 279936 * q + 144340) (w := 139968 * q + 72170) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 36085 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 72170) (w := 69984 * q + 36085) (by ring)]
    have e16 : collatzStep^[16] n = 209952 * q + 108256 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 36085) (w := 34992 * q + 18042) (by ring)]; ring
    have e17 : collatzStep^[17] n = 104976 * q + 54128 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 108256) (w := 104976 * q + 54128) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 27064 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 54128) (w := 52488 * q + 27064) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 13532 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 27064) (w := 26244 * q + 13532) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 6766 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13532) (w := 13122 * q + 6766) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3383 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6766) (w := 6561 * q + 3383) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4927 (n : ℕ) (h : n % 8192 = 4927) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4927 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4927 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 14782 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4927) (w := 4096 * q + 2463) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7391 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 14782) (w := 12288 * q + 7391) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 22174 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7391) (w := 6144 * q + 3695) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 11087 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 22174) (w := 18432 * q + 11087) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 33262 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 11087) (w := 9216 * q + 5543) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 16631 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 33262) (w := 27648 * q + 16631) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 49894 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 16631) (w := 13824 * q + 8315) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 24947 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 49894) (w := 41472 * q + 24947) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 74842 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 24947) (w := 20736 * q + 12473) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 37421 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 74842) (w := 62208 * q + 37421) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 112264 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 37421) (w := 31104 * q + 18710) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 56132 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 112264) (w := 93312 * q + 56132) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 28066 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 56132) (w := 46656 * q + 28066) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 14033 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 28066) (w := 23328 * q + 14033) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 42100 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 14033) (w := 11664 * q + 7016) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 21050 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 42100) (w := 34992 * q + 21050) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 10525 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 21050) (w := 17496 * q + 10525) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 31576 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 10525) (w := 8748 * q + 5262) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 15788 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 31576) (w := 26244 * q + 15788) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 7894 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 15788) (w := 13122 * q + 7894) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3947 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 7894) (w := 6561 * q + 3947) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5023 (n : ℕ) (h : n % 8192 = 5023) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5023 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5023 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 15070 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5023) (w := 4096 * q + 2511) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7535 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 15070) (w := 12288 * q + 7535) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 22606 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7535) (w := 6144 * q + 3767) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 11303 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 22606) (w := 18432 * q + 11303) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 33910 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 11303) (w := 9216 * q + 5651) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 16955 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 33910) (w := 27648 * q + 16955) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 50866 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 16955) (w := 13824 * q + 8477) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 25433 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 50866) (w := 41472 * q + 25433) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 76300 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 25433) (w := 20736 * q + 12716) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 38150 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 76300) (w := 62208 * q + 38150) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 19075 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 38150) (w := 31104 * q + 19075) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 57226 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 19075) (w := 15552 * q + 9537) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 28613 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 57226) (w := 46656 * q + 28613) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 85840 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 28613) (w := 23328 * q + 14306) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 42920 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 85840) (w := 69984 * q + 42920) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 21460 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 42920) (w := 34992 * q + 21460) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 10730 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 21460) (w := 17496 * q + 10730) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 5365 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 10730) (w := 8748 * q + 5365) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 16096 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 5365) (w := 4374 * q + 2682) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 8048 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 16096) (w := 13122 * q + 8048) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4024 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8048) (w := 6561 * q + 4024) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5439 (n : ℕ) (h : n % 8192 = 5439) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5439 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5439 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 16318 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5439) (w := 4096 * q + 2719) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8159 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 16318) (w := 12288 * q + 8159) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 24478 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8159) (w := 6144 * q + 4079) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 12239 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 24478) (w := 18432 * q + 12239) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 36718 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 12239) (w := 9216 * q + 6119) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 18359 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 36718) (w := 27648 * q + 18359) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 55078 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 18359) (w := 13824 * q + 9179) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 27539 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 55078) (w := 41472 * q + 27539) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 82618 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 27539) (w := 20736 * q + 13769) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 41309 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 82618) (w := 62208 * q + 41309) (by ring)]
    have e11 : collatzStep^[11] n = 186624 * q + 123928 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 62208 * q + 41309) (w := 31104 * q + 20654) (by ring)]; ring
    have e12 : collatzStep^[12] n = 93312 * q + 61964 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 186624 * q + 123928) (w := 93312 * q + 61964) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 30982 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 61964) (w := 46656 * q + 30982) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 15491 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 30982) (w := 23328 * q + 15491) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 46474 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 15491) (w := 11664 * q + 7745) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 23237 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 46474) (w := 34992 * q + 23237) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 69712 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 23237) (w := 17496 * q + 11618) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 34856 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 69712) (w := 52488 * q + 34856) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 17428 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 34856) (w := 26244 * q + 17428) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 8714 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 17428) (w := 13122 * q + 8714) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4357 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8714) (w := 6561 * q + 4357) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6047 (n : ℕ) (h : n % 8192 = 6047) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6047 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6047 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 18142 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6047) (w := 4096 * q + 3023) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 9071 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 18142) (w := 12288 * q + 9071) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 27214 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9071) (w := 6144 * q + 4535) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 13607 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 27214) (w := 18432 * q + 13607) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 40822 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 13607) (w := 9216 * q + 6803) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 20411 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 40822) (w := 27648 * q + 20411) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 61234 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 20411) (w := 13824 * q + 10205) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 30617 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 61234) (w := 41472 * q + 30617) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 91852 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 30617) (w := 20736 * q + 15308) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 45926 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 91852) (w := 62208 * q + 45926) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 22963 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 45926) (w := 31104 * q + 22963) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 68890 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 22963) (w := 15552 * q + 11481) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 34445 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 68890) (w := 46656 * q + 34445) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 103336 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 34445) (w := 23328 * q + 17222) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 51668 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 103336) (w := 69984 * q + 51668) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 25834 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 51668) (w := 34992 * q + 25834) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 12917 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 25834) (w := 17496 * q + 12917) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 38752 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 12917) (w := 8748 * q + 6458) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 19376 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 38752) (w := 26244 * q + 19376) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 9688 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 19376) (w := 13122 * q + 9688) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4844 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9688) (w := 6561 * q + 4844) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6559 (n : ℕ) (h : n % 8192 = 6559) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6559 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6559 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 19678 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6559) (w := 4096 * q + 3279) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 9839 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 19678) (w := 12288 * q + 9839) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 29518 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 9839) (w := 6144 * q + 4919) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 14759 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 29518) (w := 18432 * q + 14759) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 44278 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 14759) (w := 9216 * q + 7379) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 22139 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 44278) (w := 27648 * q + 22139) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 66418 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 22139) (w := 13824 * q + 11069) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 33209 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 66418) (w := 41472 * q + 33209) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 99628 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 33209) (w := 20736 * q + 16604) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 49814 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 99628) (w := 62208 * q + 49814) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 24907 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 49814) (w := 31104 * q + 24907) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 74722 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 24907) (w := 15552 * q + 12453) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 37361 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 74722) (w := 46656 * q + 37361) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 112084 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 37361) (w := 23328 * q + 18680) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 56042 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 112084) (w := 69984 * q + 56042) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 28021 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 56042) (w := 34992 * q + 28021) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 84064 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 28021) (w := 17496 * q + 14010) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 42032 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 84064) (w := 52488 * q + 42032) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 21016 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 42032) (w := 26244 * q + 21016) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 10508 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 21016) (w := 13122 * q + 10508) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5254 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10508) (w := 6561 * q + 5254) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6815 (n : ℕ) (h : n % 8192 = 6815) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6815 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6815 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 20446 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6815) (w := 4096 * q + 3407) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 10223 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 20446) (w := 12288 * q + 10223) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 30670 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10223) (w := 6144 * q + 5111) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 15335 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 30670) (w := 18432 * q + 15335) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 46006 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 15335) (w := 9216 * q + 7667) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 23003 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 46006) (w := 27648 * q + 23003) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 69010 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 23003) (w := 13824 * q + 11501) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 34505 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 69010) (w := 41472 * q + 34505) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 103516 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 34505) (w := 20736 * q + 17252) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 51758 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 103516) (w := 62208 * q + 51758) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 25879 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 51758) (w := 31104 * q + 25879) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 77638 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 25879) (w := 15552 * q + 12939) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 38819 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 77638) (w := 46656 * q + 38819) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 116458 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 38819) (w := 23328 * q + 19409) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 58229 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 116458) (w := 69984 * q + 58229) (by ring)]
    have e16 : collatzStep^[16] n = 209952 * q + 174688 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 58229) (w := 34992 * q + 29114) (by ring)]; ring
    have e17 : collatzStep^[17] n = 104976 * q + 87344 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 174688) (w := 104976 * q + 87344) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 43672 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 87344) (w := 52488 * q + 43672) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 21836 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 43672) (w := 26244 * q + 21836) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 10918 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 21836) (w := 13122 * q + 10918) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5459 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10918) (w := 6561 * q + 5459) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7967 (n : ℕ) (h : n % 8192 = 7967) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7967 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7967 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 23902 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7967) (w := 4096 * q + 3983) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 11951 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 23902) (w := 12288 * q + 11951) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 35854 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 11951) (w := 6144 * q + 5975) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 17927 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 35854) (w := 18432 * q + 17927) (by ring)]
    have e5 : collatzStep^[5] n = 55296 * q + 53782 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sO (v := 18432 * q + 17927) (w := 9216 * q + 8963) (by ring)]; ring
    have e6 : collatzStep^[6] n = 27648 * q + 26891 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 55296 * q + 53782) (w := 27648 * q + 26891) (by ring)]
    have e7 : collatzStep^[7] n = 82944 * q + 80674 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sO (v := 27648 * q + 26891) (w := 13824 * q + 13445) (by ring)]; ring
    have e8 : collatzStep^[8] n = 41472 * q + 40337 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 82944 * q + 80674) (w := 41472 * q + 40337) (by ring)]
    have e9 : collatzStep^[9] n = 124416 * q + 121012 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sO (v := 41472 * q + 40337) (w := 20736 * q + 20168) (by ring)]; ring
    have e10 : collatzStep^[10] n = 62208 * q + 60506 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 124416 * q + 121012) (w := 62208 * q + 60506) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 30253 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 60506) (w := 31104 * q + 30253) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 90760 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 30253) (w := 15552 * q + 15126) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 45380 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 90760) (w := 46656 * q + 45380) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 22690 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 45380) (w := 23328 * q + 22690) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 11345 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 22690) (w := 11664 * q + 11345) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 34036 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 11345) (w := 5832 * q + 5672) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 17018 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 34036) (w := 17496 * q + 17018) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 8509 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 17018) (w := 8748 * q + 8509) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 25528 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 8509) (w := 4374 * q + 4254) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 12764 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 25528) (w := 13122 * q + 12764) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 6382 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 12764) (w := 6561 * q + 6382) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H4_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_191 n (by omega)
  · exact OMA.Ccol.d13_255 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_383 n (by omega)
  · exact OMA.Ccol.d13_543 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d13_799 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_1087 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_1215 n (by omega)
  · exact OMA.Ccol.d13_1247 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_1567 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_1727 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d12_1823 n (by omega)
  · exact OMA.Ccol.d12_1855 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_1983 n (by omega)
  · exact OMA.Ccol.d13_2015 n (by omega)
  · exact OMA.Ccol.d13_2079 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_2239 n (by omega)
  · exact OMA.Ccol.d13_2271 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_2431 n (by omega)
  · exact OMA.Ccol.d12_2591 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_2975 n (by omega)
  · exact OMA.Ccol.d13_3039 n (by omega)
  · exact OMA.Ccol.d13_3135 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_3295 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_3455 n (by omega)
  · exact OMA.Ccol.d13_3551 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d13_3903 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_3967 n (by omega)
  · exact OMA.Ccol.d12_4063 n (by omega)
  · exact OMA.Ccol.d13_4159 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_4223 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_383 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d13_4927 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_5023 n (by omega)
  · exact OMA.Ccol.d12_1087 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d13_5439 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d12_1823 n (by omega)
  · exact OMA.Ccol.d12_1855 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_6047 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_2239 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_6559 n (by omega)
  · exact OMA.Ccol.d12_2591 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d13_6815 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_2975 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_3295 n (by omega)
  · exact OMA.Ccol.d10_287 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_575 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d10_735 n (by omega)
  · exact OMA.Ccol.d13_7967 n (by omega)
  · exact OMA.Ccol.d8_95 n (by omega)
  · exact OMA.Ccol.d12_4063 n (by omega)
