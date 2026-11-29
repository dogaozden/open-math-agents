import OMAReductions.R_arxiv_1807_00908_R1_H1_R1
import Mathlib

open OMA.S_arxiv_1807_00908

/-! Stopping-time certificates: for `n = 2^s q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.Ccol.sE {v w : ℕ} (h : v = 2 * w) : f v = w := by
  subst h; unfold f; rw [if_neg (by omega), if_neg (by omega)]; omega

lemma OMA.Ccol.sP {v w : ℕ} (h : v = 4 * w + 1) : f v = 7 * v + 1 := by
  subst h; unfold f; rw [if_pos (by omega)]

lemma OMA.Ccol.sM {v w : ℕ} (h : v = 4 * w + 3) : f v = 7 * v - 1 := by
  subst h; unfold f; rw [if_neg (by omega), if_pos (by omega)]

lemma OMA.Ccol.d10_3 (n : ℕ) (h : n % 1024 = 3) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 3 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 3 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 20 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 3) (w := 256 * q + 0) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 10 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 20) (w := 3584 * q + 10) (by ring)]
    have e3 : f^[3] n = 1792 * q + 5 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 10) (w := 1792 * q + 5) (by ring)]
    have e4 : f^[4] n = 12544 * q + 36 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 5) (w := 448 * q + 1) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 18 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 36) (w := 6272 * q + 18) (by ring)]
    have e6 : f^[6] n = 3136 * q + 9 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 18) (w := 3136 * q + 9) (by ring)]
    have e7 : f^[7] n = 21952 * q + 64 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 3136 * q + 9) (w := 784 * q + 2) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 32 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 64) (w := 10976 * q + 32) (by ring)]
    have e9 : f^[9] n = 5488 * q + 16 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 32) (w := 5488 * q + 16) (by ring)]
    have e10 : f^[10] n = 2744 * q + 8 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 16) (w := 2744 * q + 8) (by ring)]
    have e11 : f^[11] n = 1372 * q + 4 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 8) (w := 1372 * q + 4) (by ring)]
    have e12 : f^[12] n = 686 * q + 2 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 4) (w := 686 * q + 2) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_27 (n : ℕ) (h : n % 1024 = 27) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 27 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 27 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 188 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 27) (w := 256 * q + 6) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 94 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 188) (w := 3584 * q + 94) (by ring)]
    have e3 : f^[3] n = 1792 * q + 47 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 94) (w := 1792 * q + 47) (by ring)]
    have e4 : f^[4] n = 12544 * q + 328 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 47) (w := 448 * q + 11) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 164 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 328) (w := 6272 * q + 164) (by ring)]
    have e6 : f^[6] n = 3136 * q + 82 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 164) (w := 3136 * q + 82) (by ring)]
    have e7 : f^[7] n = 1568 * q + 41 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 82) (w := 1568 * q + 41) (by ring)]
    have e8 : f^[8] n = 10976 * q + 288 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 1568 * q + 41) (w := 392 * q + 10) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 144 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 288) (w := 5488 * q + 144) (by ring)]
    have e10 : f^[10] n = 2744 * q + 72 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 144) (w := 2744 * q + 72) (by ring)]
    have e11 : f^[11] n = 1372 * q + 36 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 72) (w := 1372 * q + 36) (by ring)]
    have e12 : f^[12] n = 686 * q + 18 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 36) (w := 686 * q + 18) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_99 (n : ℕ) (h : n % 8192 = 99) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 99 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 99 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 692 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 99) (w := 2048 * q + 24) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 346 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 692) (w := 28672 * q + 346) (by ring)]
    have e3 : f^[3] n = 14336 * q + 173 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 346) (w := 14336 * q + 173) (by ring)]
    have e4 : f^[4] n = 100352 * q + 1212 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 173) (w := 3584 * q + 43) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 606 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 1212) (w := 50176 * q + 606) (by ring)]
    have e6 : f^[6] n = 25088 * q + 303 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 606) (w := 25088 * q + 303) (by ring)]
    have e7 : f^[7] n = 175616 * q + 2120 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 303) (w := 6272 * q + 75) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 1060 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 2120) (w := 87808 * q + 1060) (by ring)]
    have e9 : f^[9] n = 43904 * q + 530 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 1060) (w := 43904 * q + 530) (by ring)]
    have e10 : f^[10] n = 21952 * q + 265 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 530) (w := 21952 * q + 265) (by ring)]
    have e11 : f^[11] n = 153664 * q + 1856 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 265) (w := 5488 * q + 66) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 928 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 1856) (w := 76832 * q + 928) (by ring)]
    have e13 : f^[13] n = 38416 * q + 464 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 928) (w := 38416 * q + 464) (by ring)]
    have e14 : f^[14] n = 19208 * q + 232 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 464) (w := 19208 * q + 232) (by ring)]
    have e15 : f^[15] n = 9604 * q + 116 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 232) (w := 9604 * q + 116) (by ring)]
    have e16 : f^[16] n = 4802 * q + 58 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 116) (w := 4802 * q + 58) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_139 (n : ℕ) (h : n % 1024 = 139) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 139 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 139 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 972 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 139) (w := 256 * q + 34) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 486 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 972) (w := 3584 * q + 486) (by ring)]
    have e3 : f^[3] n = 1792 * q + 243 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 486) (w := 1792 * q + 243) (by ring)]
    have e4 : f^[4] n = 12544 * q + 1700 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 243) (w := 448 * q + 60) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 850 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 1700) (w := 6272 * q + 850) (by ring)]
    have e6 : f^[6] n = 3136 * q + 425 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 850) (w := 3136 * q + 425) (by ring)]
    have e7 : f^[7] n = 21952 * q + 2976 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 3136 * q + 425) (w := 784 * q + 106) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 1488 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 2976) (w := 10976 * q + 1488) (by ring)]
    have e9 : f^[9] n = 5488 * q + 744 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 1488) (w := 5488 * q + 744) (by ring)]
    have e10 : f^[10] n = 2744 * q + 372 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 744) (w := 2744 * q + 372) (by ring)]
    have e11 : f^[11] n = 1372 * q + 186 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 372) (w := 1372 * q + 186) (by ring)]
    have e12 : f^[12] n = 686 * q + 93 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 186) (w := 686 * q + 93) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_227 (n : ℕ) (h : n % 1024 = 227) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 227 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 227 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 1588 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 227) (w := 256 * q + 56) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 794 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 1588) (w := 3584 * q + 794) (by ring)]
    have e3 : f^[3] n = 1792 * q + 397 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 794) (w := 1792 * q + 397) (by ring)]
    have e4 : f^[4] n = 12544 * q + 2780 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 397) (w := 448 * q + 99) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 1390 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 2780) (w := 6272 * q + 1390) (by ring)]
    have e6 : f^[6] n = 3136 * q + 695 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 1390) (w := 3136 * q + 695) (by ring)]
    have e7 : f^[7] n = 21952 * q + 4864 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 3136 * q + 695) (w := 784 * q + 173) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 2432 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 4864) (w := 10976 * q + 2432) (by ring)]
    have e9 : f^[9] n = 5488 * q + 1216 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 2432) (w := 5488 * q + 1216) (by ring)]
    have e10 : f^[10] n = 2744 * q + 608 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 1216) (w := 2744 * q + 608) (by ring)]
    have e11 : f^[11] n = 1372 * q + 304 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 608) (w := 1372 * q + 304) (by ring)]
    have e12 : f^[12] n = 686 * q + 152 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 304) (w := 686 * q + 152) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_339 (n : ℕ) (h : n % 1024 = 339) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 339 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 339 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 2372 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 339) (w := 256 * q + 84) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1186 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 2372) (w := 3584 * q + 1186) (by ring)]
    have e3 : f^[3] n = 1792 * q + 593 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1186) (w := 1792 * q + 593) (by ring)]
    have e4 : f^[4] n = 12544 * q + 4152 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 593) (w := 448 * q + 148) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 2076 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 4152) (w := 6272 * q + 2076) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1038 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 2076) (w := 3136 * q + 1038) (by ring)]
    have e7 : f^[7] n = 1568 * q + 519 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 1038) (w := 1568 * q + 519) (by ring)]
    have e8 : f^[8] n = 10976 * q + 3632 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 1568 * q + 519) (w := 392 * q + 129) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 1816 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 3632) (w := 5488 * q + 1816) (by ring)]
    have e10 : f^[10] n = 2744 * q + 908 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 1816) (w := 2744 * q + 908) (by ring)]
    have e11 : f^[11] n = 1372 * q + 454 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 908) (w := 1372 * q + 454) (by ring)]
    have e12 : f^[12] n = 686 * q + 227 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 454) (w := 686 * q + 227) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_355 (n : ℕ) (h : n % 8192 = 355) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 355 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 355 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 2484 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 355) (w := 2048 * q + 88) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 1242 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 2484) (w := 28672 * q + 1242) (by ring)]
    have e3 : f^[3] n = 14336 * q + 621 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 1242) (w := 14336 * q + 621) (by ring)]
    have e4 : f^[4] n = 100352 * q + 4348 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 621) (w := 3584 * q + 155) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 2174 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 4348) (w := 50176 * q + 2174) (by ring)]
    have e6 : f^[6] n = 25088 * q + 1087 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 2174) (w := 25088 * q + 1087) (by ring)]
    have e7 : f^[7] n = 175616 * q + 7608 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 1087) (w := 6272 * q + 271) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 3804 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 7608) (w := 87808 * q + 3804) (by ring)]
    have e9 : f^[9] n = 43904 * q + 1902 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 3804) (w := 43904 * q + 1902) (by ring)]
    have e10 : f^[10] n = 21952 * q + 951 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 1902) (w := 21952 * q + 951) (by ring)]
    have e11 : f^[11] n = 153664 * q + 6656 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 951) (w := 5488 * q + 237) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 3328 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 6656) (w := 76832 * q + 3328) (by ring)]
    have e13 : f^[13] n = 38416 * q + 1664 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 3328) (w := 38416 * q + 1664) (by ring)]
    have e14 : f^[14] n = 19208 * q + 832 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 1664) (w := 19208 * q + 832) (by ring)]
    have e15 : f^[15] n = 9604 * q + 416 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 832) (w := 9604 * q + 416) (by ring)]
    have e16 : f^[16] n = 4802 * q + 208 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 416) (w := 4802 * q + 208) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_363 (n : ℕ) (h : n % 1024 = 363) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 363 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 363 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 2540 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 363) (w := 256 * q + 90) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1270 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 2540) (w := 3584 * q + 1270) (by ring)]
    have e3 : f^[3] n = 1792 * q + 635 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1270) (w := 1792 * q + 635) (by ring)]
    have e4 : f^[4] n = 12544 * q + 4444 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 635) (w := 448 * q + 158) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 2222 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 4444) (w := 6272 * q + 2222) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1111 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 2222) (w := 3136 * q + 1111) (by ring)]
    have e7 : f^[7] n = 21952 * q + 7776 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 3136 * q + 1111) (w := 784 * q + 277) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 3888 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 7776) (w := 10976 * q + 3888) (by ring)]
    have e9 : f^[9] n = 5488 * q + 1944 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 3888) (w := 5488 * q + 1944) (by ring)]
    have e10 : f^[10] n = 2744 * q + 972 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 1944) (w := 2744 * q + 972) (by ring)]
    have e11 : f^[11] n = 1372 * q + 486 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 972) (w := 1372 * q + 486) (by ring)]
    have e12 : f^[12] n = 686 * q + 243 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 486) (w := 686 * q + 243) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_403 (n : ℕ) (h : n % 1024 = 403) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 403 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 403 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 2820 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 403) (w := 256 * q + 100) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1410 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 2820) (w := 3584 * q + 1410) (by ring)]
    have e3 : f^[3] n = 1792 * q + 705 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1410) (w := 1792 * q + 705) (by ring)]
    have e4 : f^[4] n = 12544 * q + 4936 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 705) (w := 448 * q + 176) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 2468 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 4936) (w := 6272 * q + 2468) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1234 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 2468) (w := 3136 * q + 1234) (by ring)]
    have e7 : f^[7] n = 1568 * q + 617 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 1234) (w := 1568 * q + 617) (by ring)]
    have e8 : f^[8] n = 10976 * q + 4320 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 1568 * q + 617) (w := 392 * q + 154) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 2160 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 4320) (w := 5488 * q + 2160) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1080 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 2160) (w := 2744 * q + 1080) (by ring)]
    have e11 : f^[11] n = 1372 * q + 540 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1080) (w := 1372 * q + 540) (by ring)]
    have e12 : f^[12] n = 686 * q + 270 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 540) (w := 686 * q + 270) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_475 (n : ℕ) (h : n % 1024 = 475) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 475 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 475 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 3324 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 475) (w := 256 * q + 118) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1662 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 3324) (w := 3584 * q + 1662) (by ring)]
    have e3 : f^[3] n = 1792 * q + 831 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1662) (w := 1792 * q + 831) (by ring)]
    have e4 : f^[4] n = 12544 * q + 5816 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 831) (w := 448 * q + 207) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 2908 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 5816) (w := 6272 * q + 2908) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1454 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 2908) (w := 3136 * q + 1454) (by ring)]
    have e7 : f^[7] n = 1568 * q + 727 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 1454) (w := 1568 * q + 727) (by ring)]
    have e8 : f^[8] n = 10976 * q + 5088 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 1568 * q + 727) (w := 392 * q + 181) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 2544 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 5088) (w := 5488 * q + 2544) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1272 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 2544) (w := 2744 * q + 1272) (by ring)]
    have e11 : f^[11] n = 1372 * q + 636 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1272) (w := 1372 * q + 636) (by ring)]
    have e12 : f^[12] n = 686 * q + 318 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 636) (w := 686 * q + 318) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_483 (n : ℕ) (h : n % 8192 = 483) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 483 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 483 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 3380 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 483) (w := 2048 * q + 120) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 1690 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 3380) (w := 28672 * q + 1690) (by ring)]
    have e3 : f^[3] n = 14336 * q + 845 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 1690) (w := 14336 * q + 845) (by ring)]
    have e4 : f^[4] n = 100352 * q + 5916 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 845) (w := 3584 * q + 211) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 2958 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 5916) (w := 50176 * q + 2958) (by ring)]
    have e6 : f^[6] n = 25088 * q + 1479 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 2958) (w := 25088 * q + 1479) (by ring)]
    have e7 : f^[7] n = 175616 * q + 10352 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 1479) (w := 6272 * q + 369) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 5176 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 10352) (w := 87808 * q + 5176) (by ring)]
    have e9 : f^[9] n = 43904 * q + 2588 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 5176) (w := 43904 * q + 2588) (by ring)]
    have e10 : f^[10] n = 21952 * q + 1294 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 2588) (w := 21952 * q + 1294) (by ring)]
    have e11 : f^[11] n = 10976 * q + 647 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 1294) (w := 10976 * q + 647) (by ring)]
    have e12 : f^[12] n = 76832 * q + 4528 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 647) (w := 2744 * q + 161) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 2264 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 4528) (w := 38416 * q + 2264) (by ring)]
    have e14 : f^[14] n = 19208 * q + 1132 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 2264) (w := 19208 * q + 1132) (by ring)]
    have e15 : f^[15] n = 9604 * q + 566 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 1132) (w := 9604 * q + 566) (by ring)]
    have e16 : f^[16] n = 4802 * q + 283 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 566) (w := 4802 * q + 283) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_515 (n : ℕ) (h : n % 1024 = 515) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 515 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 515 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 3604 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 515) (w := 256 * q + 128) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1802 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 3604) (w := 3584 * q + 1802) (by ring)]
    have e3 : f^[3] n = 1792 * q + 901 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1802) (w := 1792 * q + 901) (by ring)]
    have e4 : f^[4] n = 12544 * q + 6308 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 901) (w := 448 * q + 225) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 3154 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 6308) (w := 6272 * q + 3154) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1577 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 3154) (w := 3136 * q + 1577) (by ring)]
    have e7 : f^[7] n = 21952 * q + 11040 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 3136 * q + 1577) (w := 784 * q + 394) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 5520 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 11040) (w := 10976 * q + 5520) (by ring)]
    have e9 : f^[9] n = 5488 * q + 2760 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 5520) (w := 5488 * q + 2760) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1380 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 2760) (w := 2744 * q + 1380) (by ring)]
    have e11 : f^[11] n = 1372 * q + 690 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1380) (w := 1372 * q + 690) (by ring)]
    have e12 : f^[12] n = 686 * q + 345 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 690) (w := 686 * q + 345) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_539 (n : ℕ) (h : n % 1024 = 539) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 539 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 539 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 3772 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 539) (w := 256 * q + 134) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 1886 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 3772) (w := 3584 * q + 1886) (by ring)]
    have e3 : f^[3] n = 1792 * q + 943 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 1886) (w := 1792 * q + 943) (by ring)]
    have e4 : f^[4] n = 12544 * q + 6600 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 943) (w := 448 * q + 235) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 3300 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 6600) (w := 6272 * q + 3300) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1650 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 3300) (w := 3136 * q + 1650) (by ring)]
    have e7 : f^[7] n = 1568 * q + 825 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 1650) (w := 1568 * q + 825) (by ring)]
    have e8 : f^[8] n = 10976 * q + 5776 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 1568 * q + 825) (w := 392 * q + 206) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 2888 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 5776) (w := 5488 * q + 2888) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1444 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 2888) (w := 2744 * q + 1444) (by ring)]
    have e11 : f^[11] n = 1372 * q + 722 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1444) (w := 1372 * q + 722) (by ring)]
    have e12 : f^[12] n = 686 * q + 361 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 722) (w := 686 * q + 361) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_587 (n : ℕ) (h : n % 8192 = 587) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 587 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 587 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 4108 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 587) (w := 2048 * q + 146) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 2054 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 4108) (w := 28672 * q + 2054) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1027 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 2054) (w := 14336 * q + 1027) (by ring)]
    have e4 : f^[4] n = 100352 * q + 7188 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 1027) (w := 3584 * q + 256) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 3594 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 7188) (w := 50176 * q + 3594) (by ring)]
    have e6 : f^[6] n = 25088 * q + 1797 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 3594) (w := 25088 * q + 1797) (by ring)]
    have e7 : f^[7] n = 175616 * q + 12580 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 1797) (w := 6272 * q + 449) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 6290 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 12580) (w := 87808 * q + 6290) (by ring)]
    have e9 : f^[9] n = 43904 * q + 3145 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 6290) (w := 43904 * q + 3145) (by ring)]
    have e10 : f^[10] n = 307328 * q + 22016 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 3145) (w := 10976 * q + 786) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 11008 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 22016) (w := 153664 * q + 11008) (by ring)]
    have e12 : f^[12] n = 76832 * q + 5504 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 11008) (w := 76832 * q + 5504) (by ring)]
    have e13 : f^[13] n = 38416 * q + 2752 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 5504) (w := 38416 * q + 2752) (by ring)]
    have e14 : f^[14] n = 19208 * q + 1376 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 2752) (w := 19208 * q + 1376) (by ring)]
    have e15 : f^[15] n = 9604 * q + 688 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 1376) (w := 9604 * q + 688) (by ring)]
    have e16 : f^[16] n = 4802 * q + 344 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 688) (w := 4802 * q + 344) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_651 (n : ℕ) (h : n % 1024 = 651) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 651 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 651 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 4556 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 651) (w := 256 * q + 162) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 2278 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 4556) (w := 3584 * q + 2278) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1139 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 2278) (w := 1792 * q + 1139) (by ring)]
    have e4 : f^[4] n = 12544 * q + 7972 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 1139) (w := 448 * q + 284) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 3986 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 7972) (w := 6272 * q + 3986) (by ring)]
    have e6 : f^[6] n = 3136 * q + 1993 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 3986) (w := 3136 * q + 1993) (by ring)]
    have e7 : f^[7] n = 21952 * q + 13952 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 3136 * q + 1993) (w := 784 * q + 498) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 6976 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 13952) (w := 10976 * q + 6976) (by ring)]
    have e9 : f^[9] n = 5488 * q + 3488 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 6976) (w := 5488 * q + 3488) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1744 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 3488) (w := 2744 * q + 1744) (by ring)]
    have e11 : f^[11] n = 1372 * q + 872 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1744) (w := 1372 * q + 872) (by ring)]
    have e12 : f^[12] n = 686 * q + 436 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 872) (w := 686 * q + 436) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_715 (n : ℕ) (h : n % 8192 = 715) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 715 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 715 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 5004 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 715) (w := 2048 * q + 178) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 2502 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 5004) (w := 28672 * q + 2502) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1251 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 2502) (w := 14336 * q + 1251) (by ring)]
    have e4 : f^[4] n = 100352 * q + 8756 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 1251) (w := 3584 * q + 312) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 4378 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 8756) (w := 50176 * q + 4378) (by ring)]
    have e6 : f^[6] n = 25088 * q + 2189 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 4378) (w := 25088 * q + 2189) (by ring)]
    have e7 : f^[7] n = 175616 * q + 15324 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 2189) (w := 6272 * q + 547) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 7662 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 15324) (w := 87808 * q + 7662) (by ring)]
    have e9 : f^[9] n = 43904 * q + 3831 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 7662) (w := 43904 * q + 3831) (by ring)]
    have e10 : f^[10] n = 307328 * q + 26816 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 3831) (w := 10976 * q + 957) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 13408 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 26816) (w := 153664 * q + 13408) (by ring)]
    have e12 : f^[12] n = 76832 * q + 6704 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 13408) (w := 76832 * q + 6704) (by ring)]
    have e13 : f^[13] n = 38416 * q + 3352 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 6704) (w := 38416 * q + 3352) (by ring)]
    have e14 : f^[14] n = 19208 * q + 1676 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 3352) (w := 19208 * q + 1676) (by ring)]
    have e15 : f^[15] n = 9604 * q + 838 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 1676) (w := 9604 * q + 838) (by ring)]
    have e16 : f^[16] n = 4802 * q + 419 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 838) (w := 4802 * q + 419) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_739 (n : ℕ) (h : n % 1024 = 739) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 739 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 739 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 5172 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 739) (w := 256 * q + 184) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 2586 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 5172) (w := 3584 * q + 2586) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1293 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 2586) (w := 1792 * q + 1293) (by ring)]
    have e4 : f^[4] n = 12544 * q + 9052 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 1293) (w := 448 * q + 323) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 4526 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 9052) (w := 6272 * q + 4526) (by ring)]
    have e6 : f^[6] n = 3136 * q + 2263 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 4526) (w := 3136 * q + 2263) (by ring)]
    have e7 : f^[7] n = 21952 * q + 15840 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 3136 * q + 2263) (w := 784 * q + 565) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 7920 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 15840) (w := 10976 * q + 7920) (by ring)]
    have e9 : f^[9] n = 5488 * q + 3960 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 7920) (w := 5488 * q + 3960) (by ring)]
    have e10 : f^[10] n = 2744 * q + 1980 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 3960) (w := 2744 * q + 1980) (by ring)]
    have e11 : f^[11] n = 1372 * q + 990 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 1980) (w := 1372 * q + 990) (by ring)]
    have e12 : f^[12] n = 686 * q + 495 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 990) (w := 686 * q + 495) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_771 (n : ℕ) (h : n % 8192 = 771) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 771 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 771 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 5396 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 771) (w := 2048 * q + 192) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 2698 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 5396) (w := 28672 * q + 2698) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1349 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 2698) (w := 14336 * q + 1349) (by ring)]
    have e4 : f^[4] n = 100352 * q + 9444 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 1349) (w := 3584 * q + 337) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 4722 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 9444) (w := 50176 * q + 4722) (by ring)]
    have e6 : f^[6] n = 25088 * q + 2361 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 4722) (w := 25088 * q + 2361) (by ring)]
    have e7 : f^[7] n = 175616 * q + 16528 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 2361) (w := 6272 * q + 590) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 8264 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 16528) (w := 87808 * q + 8264) (by ring)]
    have e9 : f^[9] n = 43904 * q + 4132 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 8264) (w := 43904 * q + 4132) (by ring)]
    have e10 : f^[10] n = 21952 * q + 2066 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 4132) (w := 21952 * q + 2066) (by ring)]
    have e11 : f^[11] n = 10976 * q + 1033 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 2066) (w := 10976 * q + 1033) (by ring)]
    have e12 : f^[12] n = 76832 * q + 7232 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 1033) (w := 2744 * q + 258) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 3616 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 7232) (w := 38416 * q + 3616) (by ring)]
    have e14 : f^[14] n = 19208 * q + 1808 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 3616) (w := 19208 * q + 1808) (by ring)]
    have e15 : f^[15] n = 9604 * q + 904 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 1808) (w := 9604 * q + 904) (by ring)]
    have e16 : f^[16] n = 4802 * q + 452 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 904) (w := 4802 * q + 452) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_795 (n : ℕ) (h : n % 8192 = 795) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 795 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 795 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 5564 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 795) (w := 2048 * q + 198) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 2782 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 5564) (w := 28672 * q + 2782) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1391 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 2782) (w := 14336 * q + 1391) (by ring)]
    have e4 : f^[4] n = 100352 * q + 9736 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 1391) (w := 3584 * q + 347) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 4868 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 9736) (w := 50176 * q + 4868) (by ring)]
    have e6 : f^[6] n = 25088 * q + 2434 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 4868) (w := 25088 * q + 2434) (by ring)]
    have e7 : f^[7] n = 12544 * q + 1217 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 2434) (w := 12544 * q + 1217) (by ring)]
    have e8 : f^[8] n = 87808 * q + 8520 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 1217) (w := 3136 * q + 304) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 4260 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 8520) (w := 43904 * q + 4260) (by ring)]
    have e10 : f^[10] n = 21952 * q + 2130 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 4260) (w := 21952 * q + 2130) (by ring)]
    have e11 : f^[11] n = 10976 * q + 1065 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 2130) (w := 10976 * q + 1065) (by ring)]
    have e12 : f^[12] n = 76832 * q + 7456 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 1065) (w := 2744 * q + 266) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 3728 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 7456) (w := 38416 * q + 3728) (by ring)]
    have e14 : f^[14] n = 19208 * q + 1864 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 3728) (w := 19208 * q + 1864) (by ring)]
    have e15 : f^[15] n = 9604 * q + 932 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 1864) (w := 9604 * q + 932) (by ring)]
    have e16 : f^[16] n = 4802 * q + 466 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 932) (w := 4802 * q + 466) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_851 (n : ℕ) (h : n % 1024 = 851) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 851 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 851 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 5956 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 851) (w := 256 * q + 212) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 2978 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 5956) (w := 3584 * q + 2978) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1489 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 2978) (w := 1792 * q + 1489) (by ring)]
    have e4 : f^[4] n = 12544 * q + 10424 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 1489) (w := 448 * q + 372) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 5212 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 10424) (w := 6272 * q + 5212) (by ring)]
    have e6 : f^[6] n = 3136 * q + 2606 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 5212) (w := 3136 * q + 2606) (by ring)]
    have e7 : f^[7] n = 1568 * q + 1303 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 2606) (w := 1568 * q + 1303) (by ring)]
    have e8 : f^[8] n = 10976 * q + 9120 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 1568 * q + 1303) (w := 392 * q + 325) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 4560 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 9120) (w := 5488 * q + 4560) (by ring)]
    have e10 : f^[10] n = 2744 * q + 2280 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 4560) (w := 2744 * q + 2280) (by ring)]
    have e11 : f^[11] n = 1372 * q + 1140 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 2280) (w := 1372 * q + 1140) (by ring)]
    have e12 : f^[12] n = 686 * q + 570 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 1140) (w := 686 * q + 570) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d10_875 (n : ℕ) (h : n % 1024 = 875) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 875 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 875 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 6124 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 875) (w := 256 * q + 218) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 3062 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 6124) (w := 3584 * q + 3062) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1531 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 3062) (w := 1792 * q + 1531) (by ring)]
    have e4 : f^[4] n = 12544 * q + 10716 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 1531) (w := 448 * q + 382) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 5358 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 10716) (w := 6272 * q + 5358) (by ring)]
    have e6 : f^[6] n = 3136 * q + 2679 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 5358) (w := 3136 * q + 2679) (by ring)]
    have e7 : f^[7] n = 21952 * q + 18752 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 3136 * q + 2679) (w := 784 * q + 669) (by ring)]; omega
    have e8 : f^[8] n = 10976 * q + 9376 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 21952 * q + 18752) (w := 10976 * q + 9376) (by ring)]
    have e9 : f^[9] n = 5488 * q + 4688 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 9376) (w := 5488 * q + 4688) (by ring)]
    have e10 : f^[10] n = 2744 * q + 2344 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 4688) (w := 2744 * q + 2344) (by ring)]
    have e11 : f^[11] n = 1372 * q + 1172 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 2344) (w := 1372 * q + 1172) (by ring)]
    have e12 : f^[12] n = 686 * q + 586 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 1172) (w := 686 * q + 586) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_899 (n : ℕ) (h : n % 8192 = 899) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 899 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 899 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 6292 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 899) (w := 2048 * q + 224) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 3146 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 6292) (w := 28672 * q + 3146) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1573 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 3146) (w := 14336 * q + 1573) (by ring)]
    have e4 : f^[4] n = 100352 * q + 11012 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 1573) (w := 3584 * q + 393) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 5506 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 11012) (w := 50176 * q + 5506) (by ring)]
    have e6 : f^[6] n = 25088 * q + 2753 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 5506) (w := 25088 * q + 2753) (by ring)]
    have e7 : f^[7] n = 175616 * q + 19272 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 2753) (w := 6272 * q + 688) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 9636 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 19272) (w := 87808 * q + 9636) (by ring)]
    have e9 : f^[9] n = 43904 * q + 4818 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 9636) (w := 43904 * q + 4818) (by ring)]
    have e10 : f^[10] n = 21952 * q + 2409 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 4818) (w := 21952 * q + 2409) (by ring)]
    have e11 : f^[11] n = 153664 * q + 16864 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 2409) (w := 5488 * q + 602) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 8432 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 16864) (w := 76832 * q + 8432) (by ring)]
    have e13 : f^[13] n = 38416 * q + 4216 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 8432) (w := 38416 * q + 4216) (by ring)]
    have e14 : f^[14] n = 19208 * q + 2108 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 4216) (w := 19208 * q + 2108) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1054 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 2108) (w := 9604 * q + 1054) (by ring)]
    have e16 : f^[16] n = 4802 * q + 527 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1054) (w := 4802 * q + 527) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_915 (n : ℕ) (h : n % 1024 = 915) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 915 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 915 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 6404 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 915) (w := 256 * q + 228) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 3202 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 6404) (w := 3584 * q + 3202) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1601 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 3202) (w := 1792 * q + 1601) (by ring)]
    have e4 : f^[4] n = 12544 * q + 11208 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 1792 * q + 1601) (w := 448 * q + 400) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 5604 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 11208) (w := 6272 * q + 5604) (by ring)]
    have e6 : f^[6] n = 3136 * q + 2802 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 5604) (w := 3136 * q + 2802) (by ring)]
    have e7 : f^[7] n = 1568 * q + 1401 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 2802) (w := 1568 * q + 1401) (by ring)]
    have e8 : f^[8] n = 10976 * q + 9808 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 1568 * q + 1401) (w := 392 * q + 350) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 4904 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 9808) (w := 5488 * q + 4904) (by ring)]
    have e10 : f^[10] n = 2744 * q + 2452 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 4904) (w := 2744 * q + 2452) (by ring)]
    have e11 : f^[11] n = 1372 * q + 1226 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 2452) (w := 1372 * q + 1226) (by ring)]
    have e12 : f^[12] n = 686 * q + 613 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 1226) (w := 686 * q + 613) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_923 (n : ℕ) (h : n % 8192 = 923) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 923 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 923 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 6460 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 923) (w := 2048 * q + 230) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 3230 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 6460) (w := 28672 * q + 3230) (by ring)]
    have e3 : f^[3] n = 14336 * q + 1615 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 3230) (w := 14336 * q + 1615) (by ring)]
    have e4 : f^[4] n = 100352 * q + 11304 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 1615) (w := 3584 * q + 403) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 5652 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 11304) (w := 50176 * q + 5652) (by ring)]
    have e6 : f^[6] n = 25088 * q + 2826 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 5652) (w := 25088 * q + 2826) (by ring)]
    have e7 : f^[7] n = 12544 * q + 1413 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 2826) (w := 12544 * q + 1413) (by ring)]
    have e8 : f^[8] n = 87808 * q + 9892 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 1413) (w := 3136 * q + 353) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 4946 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 9892) (w := 43904 * q + 4946) (by ring)]
    have e10 : f^[10] n = 21952 * q + 2473 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 4946) (w := 21952 * q + 2473) (by ring)]
    have e11 : f^[11] n = 153664 * q + 17312 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 2473) (w := 5488 * q + 618) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 8656 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 17312) (w := 76832 * q + 8656) (by ring)]
    have e13 : f^[13] n = 38416 * q + 4328 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 8656) (w := 38416 * q + 4328) (by ring)]
    have e14 : f^[14] n = 19208 * q + 2164 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 4328) (w := 19208 * q + 2164) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1082 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 2164) (w := 9604 * q + 1082) (by ring)]
    have e16 : f^[16] n = 4802 * q + 541 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1082) (w := 4802 * q + 541) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_987 (n : ℕ) (h : n % 1024 = 987) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 987 := ⟨n / 1024, by omega⟩
  · have e0 : f^[0] n = 1024 * q + 987 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 7168 * q + 6908 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 1024 * q + 987) (w := 256 * q + 246) (by ring)]; omega
    have e2 : f^[2] n = 3584 * q + 3454 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 7168 * q + 6908) (w := 3584 * q + 3454) (by ring)]
    have e3 : f^[3] n = 1792 * q + 1727 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 3584 * q + 3454) (w := 1792 * q + 1727) (by ring)]
    have e4 : f^[4] n = 12544 * q + 12088 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 1792 * q + 1727) (w := 448 * q + 431) (by ring)]; omega
    have e5 : f^[5] n = 6272 * q + 6044 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 12544 * q + 12088) (w := 6272 * q + 6044) (by ring)]
    have e6 : f^[6] n = 3136 * q + 3022 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 6272 * q + 6044) (w := 3136 * q + 3022) (by ring)]
    have e7 : f^[7] n = 1568 * q + 1511 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3136 * q + 3022) (w := 1568 * q + 1511) (by ring)]
    have e8 : f^[8] n = 10976 * q + 10576 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 1568 * q + 1511) (w := 392 * q + 377) (by ring)]; omega
    have e9 : f^[9] n = 5488 * q + 5288 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 10976 * q + 10576) (w := 5488 * q + 5288) (by ring)]
    have e10 : f^[10] n = 2744 * q + 2644 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 5488 * q + 5288) (w := 2744 * q + 2644) (by ring)]
    have e11 : f^[11] n = 1372 * q + 1322 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 2744 * q + 2644) (w := 1372 * q + 1322) (by ring)]
    have e12 : f^[12] n = 686 * q + 661 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 1372 * q + 1322) (w := 686 * q + 661) (by ring)]
    exact ⟨12, by rw [e12]; omega⟩
lemma OMA.Ccol.d13_1155 (n : ℕ) (h : n % 8192 = 1155) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1155 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1155 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 8084 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1155) (w := 2048 * q + 288) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 4042 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 8084) (w := 28672 * q + 4042) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2021 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 4042) (w := 14336 * q + 2021) (by ring)]
    have e4 : f^[4] n = 100352 * q + 14148 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 2021) (w := 3584 * q + 505) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 7074 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 14148) (w := 50176 * q + 7074) (by ring)]
    have e6 : f^[6] n = 25088 * q + 3537 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 7074) (w := 25088 * q + 3537) (by ring)]
    have e7 : f^[7] n = 175616 * q + 24760 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 3537) (w := 6272 * q + 884) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 12380 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 24760) (w := 87808 * q + 12380) (by ring)]
    have e9 : f^[9] n = 43904 * q + 6190 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 12380) (w := 43904 * q + 6190) (by ring)]
    have e10 : f^[10] n = 21952 * q + 3095 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 6190) (w := 21952 * q + 3095) (by ring)]
    have e11 : f^[11] n = 153664 * q + 21664 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 3095) (w := 5488 * q + 773) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 10832 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 21664) (w := 76832 * q + 10832) (by ring)]
    have e13 : f^[13] n = 38416 * q + 5416 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 10832) (w := 38416 * q + 5416) (by ring)]
    have e14 : f^[14] n = 19208 * q + 2708 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 5416) (w := 19208 * q + 2708) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1354 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 2708) (w := 9604 * q + 1354) (by ring)]
    have e16 : f^[16] n = 4802 * q + 677 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1354) (w := 4802 * q + 677) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1179 (n : ℕ) (h : n % 8192 = 1179) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1179 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1179 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 8252 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1179) (w := 2048 * q + 294) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 4126 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 8252) (w := 28672 * q + 4126) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2063 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 4126) (w := 14336 * q + 2063) (by ring)]
    have e4 : f^[4] n = 100352 * q + 14440 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 2063) (w := 3584 * q + 515) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 7220 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 14440) (w := 50176 * q + 7220) (by ring)]
    have e6 : f^[6] n = 25088 * q + 3610 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 7220) (w := 25088 * q + 3610) (by ring)]
    have e7 : f^[7] n = 12544 * q + 1805 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 3610) (w := 12544 * q + 1805) (by ring)]
    have e8 : f^[8] n = 87808 * q + 12636 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 1805) (w := 3136 * q + 451) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 6318 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 12636) (w := 43904 * q + 6318) (by ring)]
    have e10 : f^[10] n = 21952 * q + 3159 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 6318) (w := 21952 * q + 3159) (by ring)]
    have e11 : f^[11] n = 153664 * q + 22112 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 3159) (w := 5488 * q + 789) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 11056 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 22112) (w := 76832 * q + 11056) (by ring)]
    have e13 : f^[13] n = 38416 * q + 5528 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 11056) (w := 38416 * q + 5528) (by ring)]
    have e14 : f^[14] n = 19208 * q + 2764 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 5528) (w := 19208 * q + 2764) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1382 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 2764) (w := 9604 * q + 1382) (by ring)]
    have e16 : f^[16] n = 4802 * q + 691 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1382) (w := 4802 * q + 691) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1283 (n : ℕ) (h : n % 8192 = 1283) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1283 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1283 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 8980 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1283) (w := 2048 * q + 320) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 4490 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 8980) (w := 28672 * q + 4490) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2245 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 4490) (w := 14336 * q + 2245) (by ring)]
    have e4 : f^[4] n = 100352 * q + 15716 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 2245) (w := 3584 * q + 561) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 7858 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 15716) (w := 50176 * q + 7858) (by ring)]
    have e6 : f^[6] n = 25088 * q + 3929 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 7858) (w := 25088 * q + 3929) (by ring)]
    have e7 : f^[7] n = 175616 * q + 27504 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 3929) (w := 6272 * q + 982) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 13752 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 27504) (w := 87808 * q + 13752) (by ring)]
    have e9 : f^[9] n = 43904 * q + 6876 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 13752) (w := 43904 * q + 6876) (by ring)]
    have e10 : f^[10] n = 21952 * q + 3438 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 6876) (w := 21952 * q + 3438) (by ring)]
    have e11 : f^[11] n = 10976 * q + 1719 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 3438) (w := 10976 * q + 1719) (by ring)]
    have e12 : f^[12] n = 76832 * q + 12032 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 1719) (w := 2744 * q + 429) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 6016 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 12032) (w := 38416 * q + 6016) (by ring)]
    have e14 : f^[14] n = 19208 * q + 3008 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 6016) (w := 19208 * q + 3008) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1504 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 3008) (w := 9604 * q + 1504) (by ring)]
    have e16 : f^[16] n = 4802 * q + 752 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1504) (w := 4802 * q + 752) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1307 (n : ℕ) (h : n % 8192 = 1307) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1307 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1307 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 9148 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1307) (w := 2048 * q + 326) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 4574 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 9148) (w := 28672 * q + 4574) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2287 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 4574) (w := 14336 * q + 2287) (by ring)]
    have e4 : f^[4] n = 100352 * q + 16008 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 2287) (w := 3584 * q + 571) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 8004 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 16008) (w := 50176 * q + 8004) (by ring)]
    have e6 : f^[6] n = 25088 * q + 4002 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 8004) (w := 25088 * q + 4002) (by ring)]
    have e7 : f^[7] n = 12544 * q + 2001 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 4002) (w := 12544 * q + 2001) (by ring)]
    have e8 : f^[8] n = 87808 * q + 14008 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 2001) (w := 3136 * q + 500) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 7004 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 14008) (w := 43904 * q + 7004) (by ring)]
    have e10 : f^[10] n = 21952 * q + 3502 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 7004) (w := 21952 * q + 3502) (by ring)]
    have e11 : f^[11] n = 10976 * q + 1751 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 3502) (w := 10976 * q + 1751) (by ring)]
    have e12 : f^[12] n = 76832 * q + 12256 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 1751) (w := 2744 * q + 437) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 6128 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 12256) (w := 38416 * q + 6128) (by ring)]
    have e14 : f^[14] n = 19208 * q + 3064 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 6128) (w := 19208 * q + 3064) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1532 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 3064) (w := 9604 * q + 1532) (by ring)]
    have e16 : f^[16] n = 4802 * q + 766 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1532) (w := 4802 * q + 766) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1619 (n : ℕ) (h : n % 8192 = 1619) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1619 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1619 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 11332 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1619) (w := 2048 * q + 404) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 5666 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 11332) (w := 28672 * q + 5666) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2833 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 5666) (w := 14336 * q + 2833) (by ring)]
    have e4 : f^[4] n = 100352 * q + 19832 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 2833) (w := 3584 * q + 708) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 9916 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 19832) (w := 50176 * q + 9916) (by ring)]
    have e6 : f^[6] n = 25088 * q + 4958 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 9916) (w := 25088 * q + 4958) (by ring)]
    have e7 : f^[7] n = 12544 * q + 2479 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 4958) (w := 12544 * q + 2479) (by ring)]
    have e8 : f^[8] n = 87808 * q + 17352 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 2479) (w := 3136 * q + 619) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 8676 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 17352) (w := 43904 * q + 8676) (by ring)]
    have e10 : f^[10] n = 21952 * q + 4338 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 8676) (w := 21952 * q + 4338) (by ring)]
    have e11 : f^[11] n = 10976 * q + 2169 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 4338) (w := 10976 * q + 2169) (by ring)]
    have e12 : f^[12] n = 76832 * q + 15184 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 2169) (w := 2744 * q + 542) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 7592 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 15184) (w := 38416 * q + 7592) (by ring)]
    have e14 : f^[14] n = 19208 * q + 3796 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 7592) (w := 19208 * q + 3796) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1898 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 3796) (w := 9604 * q + 1898) (by ring)]
    have e16 : f^[16] n = 4802 * q + 949 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1898) (w := 4802 * q + 949) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1643 (n : ℕ) (h : n % 8192 = 1643) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1643 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1643 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 11500 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1643) (w := 2048 * q + 410) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 5750 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 11500) (w := 28672 * q + 5750) (by ring)]
    have e3 : f^[3] n = 14336 * q + 2875 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 5750) (w := 14336 * q + 2875) (by ring)]
    have e4 : f^[4] n = 100352 * q + 20124 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 2875) (w := 3584 * q + 718) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 10062 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 20124) (w := 50176 * q + 10062) (by ring)]
    have e6 : f^[6] n = 25088 * q + 5031 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 10062) (w := 25088 * q + 5031) (by ring)]
    have e7 : f^[7] n = 175616 * q + 35216 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 5031) (w := 6272 * q + 1257) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 17608 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 35216) (w := 87808 * q + 17608) (by ring)]
    have e9 : f^[9] n = 43904 * q + 8804 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 17608) (w := 43904 * q + 8804) (by ring)]
    have e10 : f^[10] n = 21952 * q + 4402 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 8804) (w := 21952 * q + 4402) (by ring)]
    have e11 : f^[11] n = 10976 * q + 2201 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 4402) (w := 10976 * q + 2201) (by ring)]
    have e12 : f^[12] n = 76832 * q + 15408 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 2201) (w := 2744 * q + 550) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 7704 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 15408) (w := 38416 * q + 7704) (by ring)]
    have e14 : f^[14] n = 19208 * q + 3852 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 7704) (w := 19208 * q + 3852) (by ring)]
    have e15 : f^[15] n = 9604 * q + 1926 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 3852) (w := 9604 * q + 1926) (by ring)]
    have e16 : f^[16] n = 4802 * q + 963 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 1926) (w := 4802 * q + 963) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1747 (n : ℕ) (h : n % 8192 = 1747) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1747 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1747 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 12228 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1747) (w := 2048 * q + 436) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 6114 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 12228) (w := 28672 * q + 6114) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3057 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 6114) (w := 14336 * q + 3057) (by ring)]
    have e4 : f^[4] n = 100352 * q + 21400 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 3057) (w := 3584 * q + 764) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 10700 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 21400) (w := 50176 * q + 10700) (by ring)]
    have e6 : f^[6] n = 25088 * q + 5350 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 10700) (w := 25088 * q + 5350) (by ring)]
    have e7 : f^[7] n = 12544 * q + 2675 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 5350) (w := 12544 * q + 2675) (by ring)]
    have e8 : f^[8] n = 87808 * q + 18724 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 2675) (w := 3136 * q + 668) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 9362 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 18724) (w := 43904 * q + 9362) (by ring)]
    have e10 : f^[10] n = 21952 * q + 4681 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 9362) (w := 21952 * q + 4681) (by ring)]
    have e11 : f^[11] n = 153664 * q + 32768 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 4681) (w := 5488 * q + 1170) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 16384 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 32768) (w := 76832 * q + 16384) (by ring)]
    have e13 : f^[13] n = 38416 * q + 8192 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 16384) (w := 38416 * q + 8192) (by ring)]
    have e14 : f^[14] n = 19208 * q + 4096 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 8192) (w := 19208 * q + 4096) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2048 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 4096) (w := 9604 * q + 2048) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1024 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2048) (w := 4802 * q + 1024) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_1771 (n : ℕ) (h : n % 8192 = 1771) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1771 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 1771 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 12396 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 1771) (w := 2048 * q + 442) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 6198 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 12396) (w := 28672 * q + 6198) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3099 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 6198) (w := 14336 * q + 3099) (by ring)]
    have e4 : f^[4] n = 100352 * q + 21692 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 3099) (w := 3584 * q + 774) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 10846 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 21692) (w := 50176 * q + 10846) (by ring)]
    have e6 : f^[6] n = 25088 * q + 5423 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 10846) (w := 25088 * q + 5423) (by ring)]
    have e7 : f^[7] n = 175616 * q + 37960 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 5423) (w := 6272 * q + 1355) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 18980 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 37960) (w := 87808 * q + 18980) (by ring)]
    have e9 : f^[9] n = 43904 * q + 9490 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 18980) (w := 43904 * q + 9490) (by ring)]
    have e10 : f^[10] n = 21952 * q + 4745 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 9490) (w := 21952 * q + 4745) (by ring)]
    have e11 : f^[11] n = 153664 * q + 33216 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 4745) (w := 5488 * q + 1186) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 16608 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 33216) (w := 76832 * q + 16608) (by ring)]
    have e13 : f^[13] n = 38416 * q + 8304 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 16608) (w := 38416 * q + 8304) (by ring)]
    have e14 : f^[14] n = 19208 * q + 4152 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 8304) (w := 19208 * q + 4152) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2076 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 4152) (w := 9604 * q + 2076) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1038 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2076) (w := 4802 * q + 1038) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2003 (n : ℕ) (h : n % 8192 = 2003) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2003 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2003 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 14020 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2003) (w := 2048 * q + 500) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 7010 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 14020) (w := 28672 * q + 7010) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3505 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 7010) (w := 14336 * q + 3505) (by ring)]
    have e4 : f^[4] n = 100352 * q + 24536 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 3505) (w := 3584 * q + 876) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 12268 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 24536) (w := 50176 * q + 12268) (by ring)]
    have e6 : f^[6] n = 25088 * q + 6134 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 12268) (w := 25088 * q + 6134) (by ring)]
    have e7 : f^[7] n = 12544 * q + 3067 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 6134) (w := 12544 * q + 3067) (by ring)]
    have e8 : f^[8] n = 87808 * q + 21468 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 3067) (w := 3136 * q + 766) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 10734 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 21468) (w := 43904 * q + 10734) (by ring)]
    have e10 : f^[10] n = 21952 * q + 5367 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 10734) (w := 21952 * q + 5367) (by ring)]
    have e11 : f^[11] n = 153664 * q + 37568 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 5367) (w := 5488 * q + 1341) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 18784 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 37568) (w := 76832 * q + 18784) (by ring)]
    have e13 : f^[13] n = 38416 * q + 9392 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 18784) (w := 38416 * q + 9392) (by ring)]
    have e14 : f^[14] n = 19208 * q + 4696 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 9392) (w := 19208 * q + 4696) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2348 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 4696) (w := 9604 * q + 2348) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1174 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2348) (w := 4802 * q + 1174) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2027 (n : ℕ) (h : n % 8192 = 2027) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2027 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2027 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 14188 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2027) (w := 2048 * q + 506) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 7094 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 14188) (w := 28672 * q + 7094) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3547 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 7094) (w := 14336 * q + 3547) (by ring)]
    have e4 : f^[4] n = 100352 * q + 24828 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 3547) (w := 3584 * q + 886) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 12414 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 24828) (w := 50176 * q + 12414) (by ring)]
    have e6 : f^[6] n = 25088 * q + 6207 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 12414) (w := 25088 * q + 6207) (by ring)]
    have e7 : f^[7] n = 175616 * q + 43448 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 6207) (w := 6272 * q + 1551) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 21724 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 43448) (w := 87808 * q + 21724) (by ring)]
    have e9 : f^[9] n = 43904 * q + 10862 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 21724) (w := 43904 * q + 10862) (by ring)]
    have e10 : f^[10] n = 21952 * q + 5431 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 10862) (w := 21952 * q + 5431) (by ring)]
    have e11 : f^[11] n = 153664 * q + 38016 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 5431) (w := 5488 * q + 1357) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 19008 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 38016) (w := 76832 * q + 19008) (by ring)]
    have e13 : f^[13] n = 38416 * q + 9504 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 19008) (w := 38416 * q + 9504) (by ring)]
    have e14 : f^[14] n = 19208 * q + 4752 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 9504) (w := 19208 * q + 4752) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2376 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 4752) (w := 9604 * q + 2376) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1188 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2376) (w := 4802 * q + 1188) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2131 (n : ℕ) (h : n % 8192 = 2131) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2131 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2131 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 14916 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2131) (w := 2048 * q + 532) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 7458 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 14916) (w := 28672 * q + 7458) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3729 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 7458) (w := 14336 * q + 3729) (by ring)]
    have e4 : f^[4] n = 100352 * q + 26104 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 3729) (w := 3584 * q + 932) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 13052 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 26104) (w := 50176 * q + 13052) (by ring)]
    have e6 : f^[6] n = 25088 * q + 6526 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 13052) (w := 25088 * q + 6526) (by ring)]
    have e7 : f^[7] n = 12544 * q + 3263 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 6526) (w := 12544 * q + 3263) (by ring)]
    have e8 : f^[8] n = 87808 * q + 22840 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 3263) (w := 3136 * q + 815) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 11420 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 22840) (w := 43904 * q + 11420) (by ring)]
    have e10 : f^[10] n = 21952 * q + 5710 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 11420) (w := 21952 * q + 5710) (by ring)]
    have e11 : f^[11] n = 10976 * q + 2855 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 5710) (w := 10976 * q + 2855) (by ring)]
    have e12 : f^[12] n = 76832 * q + 19984 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 2855) (w := 2744 * q + 713) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 9992 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 19984) (w := 38416 * q + 9992) (by ring)]
    have e14 : f^[14] n = 19208 * q + 4996 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 9992) (w := 19208 * q + 4996) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2498 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 4996) (w := 9604 * q + 2498) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1249 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2498) (w := 4802 * q + 1249) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2155 (n : ℕ) (h : n % 8192 = 2155) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2155 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2155 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 15084 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2155) (w := 2048 * q + 538) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 7542 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 15084) (w := 28672 * q + 7542) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3771 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 7542) (w := 14336 * q + 3771) (by ring)]
    have e4 : f^[4] n = 100352 * q + 26396 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 3771) (w := 3584 * q + 942) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 13198 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 26396) (w := 50176 * q + 13198) (by ring)]
    have e6 : f^[6] n = 25088 * q + 6599 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 13198) (w := 25088 * q + 6599) (by ring)]
    have e7 : f^[7] n = 175616 * q + 46192 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 6599) (w := 6272 * q + 1649) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 23096 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 46192) (w := 87808 * q + 23096) (by ring)]
    have e9 : f^[9] n = 43904 * q + 11548 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 23096) (w := 43904 * q + 11548) (by ring)]
    have e10 : f^[10] n = 21952 * q + 5774 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 11548) (w := 21952 * q + 5774) (by ring)]
    have e11 : f^[11] n = 10976 * q + 2887 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 5774) (w := 10976 * q + 2887) (by ring)]
    have e12 : f^[12] n = 76832 * q + 20208 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 2887) (w := 2744 * q + 721) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 10104 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 20208) (w := 38416 * q + 10104) (by ring)]
    have e14 : f^[14] n = 19208 * q + 5052 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 10104) (w := 19208 * q + 5052) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2526 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 5052) (w := 9604 * q + 2526) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1263 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2526) (w := 4802 * q + 1263) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2211 (n : ℕ) (h : n % 8192 = 2211) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2211 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2211 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 15476 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2211) (w := 2048 * q + 552) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 7738 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 15476) (w := 28672 * q + 7738) (by ring)]
    have e3 : f^[3] n = 14336 * q + 3869 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 7738) (w := 14336 * q + 3869) (by ring)]
    have e4 : f^[4] n = 100352 * q + 27084 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 3869) (w := 3584 * q + 967) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 13542 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 27084) (w := 50176 * q + 13542) (by ring)]
    have e6 : f^[6] n = 25088 * q + 6771 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 13542) (w := 25088 * q + 6771) (by ring)]
    have e7 : f^[7] n = 175616 * q + 47396 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 6771) (w := 6272 * q + 1692) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 23698 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 47396) (w := 87808 * q + 23698) (by ring)]
    have e9 : f^[9] n = 43904 * q + 11849 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 23698) (w := 43904 * q + 11849) (by ring)]
    have e10 : f^[10] n = 307328 * q + 82944 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 11849) (w := 10976 * q + 2962) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 41472 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 82944) (w := 153664 * q + 41472) (by ring)]
    have e12 : f^[12] n = 76832 * q + 20736 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 41472) (w := 76832 * q + 20736) (by ring)]
    have e13 : f^[13] n = 38416 * q + 10368 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 20736) (w := 38416 * q + 10368) (by ring)]
    have e14 : f^[14] n = 19208 * q + 5184 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 10368) (w := 19208 * q + 5184) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2592 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 5184) (w := 9604 * q + 2592) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1296 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2592) (w := 4802 * q + 1296) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2339 (n : ℕ) (h : n % 8192 = 2339) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2339 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2339 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 16372 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2339) (w := 2048 * q + 584) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 8186 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 16372) (w := 28672 * q + 8186) (by ring)]
    have e3 : f^[3] n = 14336 * q + 4093 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 8186) (w := 14336 * q + 4093) (by ring)]
    have e4 : f^[4] n = 100352 * q + 28652 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 4093) (w := 3584 * q + 1023) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 14326 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 28652) (w := 50176 * q + 14326) (by ring)]
    have e6 : f^[6] n = 25088 * q + 7163 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 14326) (w := 25088 * q + 7163) (by ring)]
    have e7 : f^[7] n = 175616 * q + 50140 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 7163) (w := 6272 * q + 1790) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 25070 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 50140) (w := 87808 * q + 25070) (by ring)]
    have e9 : f^[9] n = 43904 * q + 12535 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 25070) (w := 43904 * q + 12535) (by ring)]
    have e10 : f^[10] n = 307328 * q + 87744 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 12535) (w := 10976 * q + 3133) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 43872 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 87744) (w := 153664 * q + 43872) (by ring)]
    have e12 : f^[12] n = 76832 * q + 21936 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 43872) (w := 76832 * q + 21936) (by ring)]
    have e13 : f^[13] n = 38416 * q + 10968 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 21936) (w := 38416 * q + 10968) (by ring)]
    have e14 : f^[14] n = 19208 * q + 5484 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 10968) (w := 19208 * q + 5484) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2742 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 5484) (w := 9604 * q + 2742) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1371 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2742) (w := 4802 * q + 1371) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2443 (n : ℕ) (h : n % 8192 = 2443) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2443 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2443 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 17100 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2443) (w := 2048 * q + 610) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 8550 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 17100) (w := 28672 * q + 8550) (by ring)]
    have e3 : f^[3] n = 14336 * q + 4275 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 8550) (w := 14336 * q + 4275) (by ring)]
    have e4 : f^[4] n = 100352 * q + 29924 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 4275) (w := 3584 * q + 1068) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 14962 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 29924) (w := 50176 * q + 14962) (by ring)]
    have e6 : f^[6] n = 25088 * q + 7481 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 14962) (w := 25088 * q + 7481) (by ring)]
    have e7 : f^[7] n = 175616 * q + 52368 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 7481) (w := 6272 * q + 1870) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 26184 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 52368) (w := 87808 * q + 26184) (by ring)]
    have e9 : f^[9] n = 43904 * q + 13092 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 26184) (w := 43904 * q + 13092) (by ring)]
    have e10 : f^[10] n = 21952 * q + 6546 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 13092) (w := 21952 * q + 6546) (by ring)]
    have e11 : f^[11] n = 10976 * q + 3273 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 6546) (w := 10976 * q + 3273) (by ring)]
    have e12 : f^[12] n = 76832 * q + 22912 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 3273) (w := 2744 * q + 818) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 11456 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 22912) (w := 38416 * q + 11456) (by ring)]
    have e14 : f^[14] n = 19208 * q + 5728 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 11456) (w := 19208 * q + 5728) (by ring)]
    have e15 : f^[15] n = 9604 * q + 2864 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 5728) (w := 9604 * q + 2864) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1432 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 2864) (w := 4802 * q + 1432) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2571 (n : ℕ) (h : n % 8192 = 2571) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2571 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2571 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 17996 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2571) (w := 2048 * q + 642) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 8998 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 17996) (w := 28672 * q + 8998) (by ring)]
    have e3 : f^[3] n = 14336 * q + 4499 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 8998) (w := 14336 * q + 4499) (by ring)]
    have e4 : f^[4] n = 100352 * q + 31492 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 4499) (w := 3584 * q + 1124) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 15746 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 31492) (w := 50176 * q + 15746) (by ring)]
    have e6 : f^[6] n = 25088 * q + 7873 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 15746) (w := 25088 * q + 7873) (by ring)]
    have e7 : f^[7] n = 175616 * q + 55112 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 7873) (w := 6272 * q + 1968) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 27556 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 55112) (w := 87808 * q + 27556) (by ring)]
    have e9 : f^[9] n = 43904 * q + 13778 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 27556) (w := 43904 * q + 13778) (by ring)]
    have e10 : f^[10] n = 21952 * q + 6889 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 13778) (w := 21952 * q + 6889) (by ring)]
    have e11 : f^[11] n = 153664 * q + 48224 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 6889) (w := 5488 * q + 1722) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 24112 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 48224) (w := 76832 * q + 24112) (by ring)]
    have e13 : f^[13] n = 38416 * q + 12056 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 24112) (w := 38416 * q + 12056) (by ring)]
    have e14 : f^[14] n = 19208 * q + 6028 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 12056) (w := 19208 * q + 6028) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3014 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 6028) (w := 9604 * q + 3014) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1507 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3014) (w := 4802 * q + 1507) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2827 (n : ℕ) (h : n % 8192 = 2827) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2827 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2827 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 19788 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2827) (w := 2048 * q + 706) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 9894 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 19788) (w := 28672 * q + 9894) (by ring)]
    have e3 : f^[3] n = 14336 * q + 4947 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 9894) (w := 14336 * q + 4947) (by ring)]
    have e4 : f^[4] n = 100352 * q + 34628 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 4947) (w := 3584 * q + 1236) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 17314 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 34628) (w := 50176 * q + 17314) (by ring)]
    have e6 : f^[6] n = 25088 * q + 8657 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 17314) (w := 25088 * q + 8657) (by ring)]
    have e7 : f^[7] n = 175616 * q + 60600 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 8657) (w := 6272 * q + 2164) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 30300 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 60600) (w := 87808 * q + 30300) (by ring)]
    have e9 : f^[9] n = 43904 * q + 15150 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 30300) (w := 43904 * q + 15150) (by ring)]
    have e10 : f^[10] n = 21952 * q + 7575 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 15150) (w := 21952 * q + 7575) (by ring)]
    have e11 : f^[11] n = 153664 * q + 53024 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 7575) (w := 5488 * q + 1893) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 26512 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 53024) (w := 76832 * q + 26512) (by ring)]
    have e13 : f^[13] n = 38416 * q + 13256 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 26512) (w := 38416 * q + 13256) (by ring)]
    have e14 : f^[14] n = 19208 * q + 6628 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 13256) (w := 19208 * q + 6628) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3314 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 6628) (w := 9604 * q + 3314) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1657 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3314) (w := 4802 * q + 1657) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_2955 (n : ℕ) (h : n % 8192 = 2955) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2955 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 2955 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 20684 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 2955) (w := 2048 * q + 738) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 10342 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 20684) (w := 28672 * q + 10342) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5171 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 10342) (w := 14336 * q + 5171) (by ring)]
    have e4 : f^[4] n = 100352 * q + 36196 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 5171) (w := 3584 * q + 1292) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 18098 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 36196) (w := 50176 * q + 18098) (by ring)]
    have e6 : f^[6] n = 25088 * q + 9049 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 18098) (w := 25088 * q + 9049) (by ring)]
    have e7 : f^[7] n = 175616 * q + 63344 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 9049) (w := 6272 * q + 2262) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 31672 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 63344) (w := 87808 * q + 31672) (by ring)]
    have e9 : f^[9] n = 43904 * q + 15836 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 31672) (w := 43904 * q + 15836) (by ring)]
    have e10 : f^[10] n = 21952 * q + 7918 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 15836) (w := 21952 * q + 7918) (by ring)]
    have e11 : f^[11] n = 10976 * q + 3959 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 7918) (w := 10976 * q + 3959) (by ring)]
    have e12 : f^[12] n = 76832 * q + 27712 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 3959) (w := 2744 * q + 989) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 13856 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 27712) (w := 38416 * q + 13856) (by ring)]
    have e14 : f^[14] n = 19208 * q + 6928 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 13856) (w := 19208 * q + 6928) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3464 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 6928) (w := 9604 * q + 3464) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1732 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3464) (w := 4802 * q + 1732) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3011 (n : ℕ) (h : n % 8192 = 3011) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3011 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3011 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 21076 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3011) (w := 2048 * q + 752) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 10538 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 21076) (w := 28672 * q + 10538) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5269 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 10538) (w := 14336 * q + 5269) (by ring)]
    have e4 : f^[4] n = 100352 * q + 36884 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 5269) (w := 3584 * q + 1317) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 18442 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 36884) (w := 50176 * q + 18442) (by ring)]
    have e6 : f^[6] n = 25088 * q + 9221 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 18442) (w := 25088 * q + 9221) (by ring)]
    have e7 : f^[7] n = 175616 * q + 64548 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 9221) (w := 6272 * q + 2305) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 32274 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 64548) (w := 87808 * q + 32274) (by ring)]
    have e9 : f^[9] n = 43904 * q + 16137 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 32274) (w := 43904 * q + 16137) (by ring)]
    have e10 : f^[10] n = 307328 * q + 112960 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 16137) (w := 10976 * q + 4034) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 56480 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 112960) (w := 153664 * q + 56480) (by ring)]
    have e12 : f^[12] n = 76832 * q + 28240 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 56480) (w := 76832 * q + 28240) (by ring)]
    have e13 : f^[13] n = 38416 * q + 14120 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 28240) (w := 38416 * q + 14120) (by ring)]
    have e14 : f^[14] n = 19208 * q + 7060 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 14120) (w := 19208 * q + 7060) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3530 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 7060) (w := 9604 * q + 3530) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1765 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3530) (w := 4802 * q + 1765) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3139 (n : ℕ) (h : n % 8192 = 3139) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3139 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3139 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 21972 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3139) (w := 2048 * q + 784) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 10986 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 21972) (w := 28672 * q + 10986) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5493 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 10986) (w := 14336 * q + 5493) (by ring)]
    have e4 : f^[4] n = 100352 * q + 38452 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 5493) (w := 3584 * q + 1373) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 19226 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 38452) (w := 50176 * q + 19226) (by ring)]
    have e6 : f^[6] n = 25088 * q + 9613 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 19226) (w := 25088 * q + 9613) (by ring)]
    have e7 : f^[7] n = 175616 * q + 67292 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 9613) (w := 6272 * q + 2403) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 33646 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 67292) (w := 87808 * q + 33646) (by ring)]
    have e9 : f^[9] n = 43904 * q + 16823 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 33646) (w := 43904 * q + 16823) (by ring)]
    have e10 : f^[10] n = 307328 * q + 117760 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 16823) (w := 10976 * q + 4205) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 58880 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 117760) (w := 153664 * q + 58880) (by ring)]
    have e12 : f^[12] n = 76832 * q + 29440 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 58880) (w := 76832 * q + 29440) (by ring)]
    have e13 : f^[13] n = 38416 * q + 14720 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 29440) (w := 38416 * q + 14720) (by ring)]
    have e14 : f^[14] n = 19208 * q + 7360 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 14720) (w := 19208 * q + 7360) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3680 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 7360) (w := 9604 * q + 3680) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1840 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3680) (w := 4802 * q + 1840) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3219 (n : ℕ) (h : n % 8192 = 3219) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3219 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3219 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 22532 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3219) (w := 2048 * q + 804) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 11266 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 22532) (w := 28672 * q + 11266) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5633 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 11266) (w := 14336 * q + 5633) (by ring)]
    have e4 : f^[4] n = 100352 * q + 39432 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 5633) (w := 3584 * q + 1408) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 19716 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 39432) (w := 50176 * q + 19716) (by ring)]
    have e6 : f^[6] n = 25088 * q + 9858 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 19716) (w := 25088 * q + 9858) (by ring)]
    have e7 : f^[7] n = 12544 * q + 4929 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 9858) (w := 12544 * q + 4929) (by ring)]
    have e8 : f^[8] n = 87808 * q + 34504 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 4929) (w := 3136 * q + 1232) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 17252 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 34504) (w := 43904 * q + 17252) (by ring)]
    have e10 : f^[10] n = 21952 * q + 8626 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 17252) (w := 21952 * q + 8626) (by ring)]
    have e11 : f^[11] n = 10976 * q + 4313 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 8626) (w := 10976 * q + 4313) (by ring)]
    have e12 : f^[12] n = 76832 * q + 30192 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 4313) (w := 2744 * q + 1078) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 15096 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 30192) (w := 38416 * q + 15096) (by ring)]
    have e14 : f^[14] n = 19208 * q + 7548 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 15096) (w := 19208 * q + 7548) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3774 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 7548) (w := 9604 * q + 3774) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1887 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3774) (w := 4802 * q + 1887) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3291 (n : ℕ) (h : n % 8192 = 3291) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3291 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3291 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 23036 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3291) (w := 2048 * q + 822) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 11518 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 23036) (w := 28672 * q + 11518) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5759 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 11518) (w := 14336 * q + 5759) (by ring)]
    have e4 : f^[4] n = 100352 * q + 40312 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 5759) (w := 3584 * q + 1439) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 20156 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 40312) (w := 50176 * q + 20156) (by ring)]
    have e6 : f^[6] n = 25088 * q + 10078 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 20156) (w := 25088 * q + 10078) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5039 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 10078) (w := 12544 * q + 5039) (by ring)]
    have e8 : f^[8] n = 87808 * q + 35272 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 5039) (w := 3136 * q + 1259) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 17636 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 35272) (w := 43904 * q + 17636) (by ring)]
    have e10 : f^[10] n = 21952 * q + 8818 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 17636) (w := 21952 * q + 8818) (by ring)]
    have e11 : f^[11] n = 10976 * q + 4409 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 8818) (w := 10976 * q + 4409) (by ring)]
    have e12 : f^[12] n = 76832 * q + 30864 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 4409) (w := 2744 * q + 1102) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 15432 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 30864) (w := 38416 * q + 15432) (by ring)]
    have e14 : f^[14] n = 19208 * q + 7716 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 15432) (w := 19208 * q + 7716) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3858 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 7716) (w := 9604 * q + 3858) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1929 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3858) (w := 4802 * q + 1929) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3347 (n : ℕ) (h : n % 8192 = 3347) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3347 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3347 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 23428 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3347) (w := 2048 * q + 836) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 11714 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 23428) (w := 28672 * q + 11714) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5857 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 11714) (w := 14336 * q + 5857) (by ring)]
    have e4 : f^[4] n = 100352 * q + 41000 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 5857) (w := 3584 * q + 1464) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 20500 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 41000) (w := 50176 * q + 20500) (by ring)]
    have e6 : f^[6] n = 25088 * q + 10250 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 20500) (w := 25088 * q + 10250) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5125 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 10250) (w := 12544 * q + 5125) (by ring)]
    have e8 : f^[8] n = 87808 * q + 35876 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 5125) (w := 3136 * q + 1281) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 17938 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 35876) (w := 43904 * q + 17938) (by ring)]
    have e10 : f^[10] n = 21952 * q + 8969 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 17938) (w := 21952 * q + 8969) (by ring)]
    have e11 : f^[11] n = 153664 * q + 62784 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 8969) (w := 5488 * q + 2242) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 31392 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 62784) (w := 76832 * q + 31392) (by ring)]
    have e13 : f^[13] n = 38416 * q + 15696 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 31392) (w := 38416 * q + 15696) (by ring)]
    have e14 : f^[14] n = 19208 * q + 7848 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 15696) (w := 19208 * q + 7848) (by ring)]
    have e15 : f^[15] n = 9604 * q + 3924 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 7848) (w := 9604 * q + 3924) (by ring)]
    have e16 : f^[16] n = 4802 * q + 1962 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 3924) (w := 4802 * q + 1962) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3419 (n : ℕ) (h : n % 8192 = 3419) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3419 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3419 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 23932 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3419) (w := 2048 * q + 854) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 11966 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 23932) (w := 28672 * q + 11966) (by ring)]
    have e3 : f^[3] n = 14336 * q + 5983 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 11966) (w := 14336 * q + 5983) (by ring)]
    have e4 : f^[4] n = 100352 * q + 41880 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 5983) (w := 3584 * q + 1495) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 20940 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 41880) (w := 50176 * q + 20940) (by ring)]
    have e6 : f^[6] n = 25088 * q + 10470 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 20940) (w := 25088 * q + 10470) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5235 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 10470) (w := 12544 * q + 5235) (by ring)]
    have e8 : f^[8] n = 87808 * q + 36644 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 5235) (w := 3136 * q + 1308) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 18322 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 36644) (w := 43904 * q + 18322) (by ring)]
    have e10 : f^[10] n = 21952 * q + 9161 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 18322) (w := 21952 * q + 9161) (by ring)]
    have e11 : f^[11] n = 153664 * q + 64128 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 9161) (w := 5488 * q + 2290) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 32064 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 64128) (w := 76832 * q + 32064) (by ring)]
    have e13 : f^[13] n = 38416 * q + 16032 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 32064) (w := 38416 * q + 16032) (by ring)]
    have e14 : f^[14] n = 19208 * q + 8016 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 16032) (w := 19208 * q + 8016) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4008 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 8016) (w := 9604 * q + 4008) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2004 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4008) (w := 4802 * q + 2004) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3603 (n : ℕ) (h : n % 8192 = 3603) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3603 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3603 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 25220 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3603) (w := 2048 * q + 900) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 12610 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 25220) (w := 28672 * q + 12610) (by ring)]
    have e3 : f^[3] n = 14336 * q + 6305 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 12610) (w := 14336 * q + 6305) (by ring)]
    have e4 : f^[4] n = 100352 * q + 44136 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 6305) (w := 3584 * q + 1576) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 22068 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 44136) (w := 50176 * q + 22068) (by ring)]
    have e6 : f^[6] n = 25088 * q + 11034 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 22068) (w := 25088 * q + 11034) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5517 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 11034) (w := 12544 * q + 5517) (by ring)]
    have e8 : f^[8] n = 87808 * q + 38620 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 5517) (w := 3136 * q + 1379) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 19310 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 38620) (w := 43904 * q + 19310) (by ring)]
    have e10 : f^[10] n = 21952 * q + 9655 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 19310) (w := 21952 * q + 9655) (by ring)]
    have e11 : f^[11] n = 153664 * q + 67584 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 9655) (w := 5488 * q + 2413) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 33792 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 67584) (w := 76832 * q + 33792) (by ring)]
    have e13 : f^[13] n = 38416 * q + 16896 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 33792) (w := 38416 * q + 16896) (by ring)]
    have e14 : f^[14] n = 19208 * q + 8448 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 16896) (w := 19208 * q + 8448) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4224 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 8448) (w := 9604 * q + 4224) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2112 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4224) (w := 4802 * q + 2112) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3675 (n : ℕ) (h : n % 8192 = 3675) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3675 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3675 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 25724 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3675) (w := 2048 * q + 918) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 12862 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 25724) (w := 28672 * q + 12862) (by ring)]
    have e3 : f^[3] n = 14336 * q + 6431 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 12862) (w := 14336 * q + 6431) (by ring)]
    have e4 : f^[4] n = 100352 * q + 45016 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 6431) (w := 3584 * q + 1607) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 22508 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 45016) (w := 50176 * q + 22508) (by ring)]
    have e6 : f^[6] n = 25088 * q + 11254 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 22508) (w := 25088 * q + 11254) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5627 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 11254) (w := 12544 * q + 5627) (by ring)]
    have e8 : f^[8] n = 87808 * q + 39388 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 5627) (w := 3136 * q + 1406) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 19694 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 39388) (w := 43904 * q + 19694) (by ring)]
    have e10 : f^[10] n = 21952 * q + 9847 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 19694) (w := 21952 * q + 9847) (by ring)]
    have e11 : f^[11] n = 153664 * q + 68928 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 9847) (w := 5488 * q + 2461) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 34464 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 68928) (w := 76832 * q + 34464) (by ring)]
    have e13 : f^[13] n = 38416 * q + 17232 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 34464) (w := 38416 * q + 17232) (by ring)]
    have e14 : f^[14] n = 19208 * q + 8616 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 17232) (w := 19208 * q + 8616) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4308 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 8616) (w := 9604 * q + 4308) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2154 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4308) (w := 4802 * q + 2154) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3731 (n : ℕ) (h : n % 8192 = 3731) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3731 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3731 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 26116 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3731) (w := 2048 * q + 932) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 13058 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 26116) (w := 28672 * q + 13058) (by ring)]
    have e3 : f^[3] n = 14336 * q + 6529 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 13058) (w := 14336 * q + 6529) (by ring)]
    have e4 : f^[4] n = 100352 * q + 45704 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 6529) (w := 3584 * q + 1632) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 22852 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 45704) (w := 50176 * q + 22852) (by ring)]
    have e6 : f^[6] n = 25088 * q + 11426 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 22852) (w := 25088 * q + 11426) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5713 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 11426) (w := 12544 * q + 5713) (by ring)]
    have e8 : f^[8] n = 87808 * q + 39992 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 5713) (w := 3136 * q + 1428) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 19996 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 39992) (w := 43904 * q + 19996) (by ring)]
    have e10 : f^[10] n = 21952 * q + 9998 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 19996) (w := 21952 * q + 9998) (by ring)]
    have e11 : f^[11] n = 10976 * q + 4999 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 9998) (w := 10976 * q + 4999) (by ring)]
    have e12 : f^[12] n = 76832 * q + 34992 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 4999) (w := 2744 * q + 1249) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 17496 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 34992) (w := 38416 * q + 17496) (by ring)]
    have e14 : f^[14] n = 19208 * q + 8748 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 17496) (w := 19208 * q + 8748) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4374 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 8748) (w := 9604 * q + 4374) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2187 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4374) (w := 4802 * q + 2187) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3803 (n : ℕ) (h : n % 8192 = 3803) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3803 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3803 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 26620 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3803) (w := 2048 * q + 950) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 13310 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 26620) (w := 28672 * q + 13310) (by ring)]
    have e3 : f^[3] n = 14336 * q + 6655 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 13310) (w := 14336 * q + 6655) (by ring)]
    have e4 : f^[4] n = 100352 * q + 46584 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 6655) (w := 3584 * q + 1663) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 23292 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 46584) (w := 50176 * q + 23292) (by ring)]
    have e6 : f^[6] n = 25088 * q + 11646 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 23292) (w := 25088 * q + 11646) (by ring)]
    have e7 : f^[7] n = 12544 * q + 5823 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 11646) (w := 12544 * q + 5823) (by ring)]
    have e8 : f^[8] n = 87808 * q + 40760 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 5823) (w := 3136 * q + 1455) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 20380 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 40760) (w := 43904 * q + 20380) (by ring)]
    have e10 : f^[10] n = 21952 * q + 10190 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 20380) (w := 21952 * q + 10190) (by ring)]
    have e11 : f^[11] n = 10976 * q + 5095 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 10190) (w := 10976 * q + 5095) (by ring)]
    have e12 : f^[12] n = 76832 * q + 35664 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 5095) (w := 2744 * q + 1273) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 17832 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 35664) (w := 38416 * q + 17832) (by ring)]
    have e14 : f^[14] n = 19208 * q + 8916 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 17832) (w := 19208 * q + 8916) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4458 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 8916) (w := 9604 * q + 4458) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2229 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4458) (w := 4802 * q + 2229) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_3883 (n : ℕ) (h : n % 8192 = 3883) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3883 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 3883 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 27180 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 3883) (w := 2048 * q + 970) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 13590 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 27180) (w := 28672 * q + 13590) (by ring)]
    have e3 : f^[3] n = 14336 * q + 6795 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 13590) (w := 14336 * q + 6795) (by ring)]
    have e4 : f^[4] n = 100352 * q + 47564 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 6795) (w := 3584 * q + 1698) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 23782 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 47564) (w := 50176 * q + 23782) (by ring)]
    have e6 : f^[6] n = 25088 * q + 11891 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 23782) (w := 25088 * q + 11891) (by ring)]
    have e7 : f^[7] n = 175616 * q + 83236 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 11891) (w := 6272 * q + 2972) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 41618 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 83236) (w := 87808 * q + 41618) (by ring)]
    have e9 : f^[9] n = 43904 * q + 20809 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 41618) (w := 43904 * q + 20809) (by ring)]
    have e10 : f^[10] n = 307328 * q + 145664 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 20809) (w := 10976 * q + 5202) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 72832 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 145664) (w := 153664 * q + 72832) (by ring)]
    have e12 : f^[12] n = 76832 * q + 36416 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 72832) (w := 76832 * q + 36416) (by ring)]
    have e13 : f^[13] n = 38416 * q + 18208 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 36416) (w := 38416 * q + 18208) (by ring)]
    have e14 : f^[14] n = 19208 * q + 9104 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 18208) (w := 19208 * q + 9104) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4552 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 9104) (w := 9604 * q + 4552) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2276 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4552) (w := 4802 * q + 2276) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4011 (n : ℕ) (h : n % 8192 = 4011) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4011 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4011 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 28076 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4011) (w := 2048 * q + 1002) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 14038 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 28076) (w := 28672 * q + 14038) (by ring)]
    have e3 : f^[3] n = 14336 * q + 7019 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 14038) (w := 14336 * q + 7019) (by ring)]
    have e4 : f^[4] n = 100352 * q + 49132 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 7019) (w := 3584 * q + 1754) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 24566 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 49132) (w := 50176 * q + 24566) (by ring)]
    have e6 : f^[6] n = 25088 * q + 12283 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 24566) (w := 25088 * q + 12283) (by ring)]
    have e7 : f^[7] n = 175616 * q + 85980 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 12283) (w := 6272 * q + 3070) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 42990 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 85980) (w := 87808 * q + 42990) (by ring)]
    have e9 : f^[9] n = 43904 * q + 21495 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 42990) (w := 43904 * q + 21495) (by ring)]
    have e10 : f^[10] n = 307328 * q + 150464 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 21495) (w := 10976 * q + 5373) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 75232 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 150464) (w := 153664 * q + 75232) (by ring)]
    have e12 : f^[12] n = 76832 * q + 37616 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 75232) (w := 76832 * q + 37616) (by ring)]
    have e13 : f^[13] n = 38416 * q + 18808 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 37616) (w := 38416 * q + 18808) (by ring)]
    have e14 : f^[14] n = 19208 * q + 9404 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 18808) (w := 19208 * q + 9404) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4702 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 9404) (w := 9604 * q + 4702) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2351 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4702) (w := 4802 * q + 2351) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4067 (n : ℕ) (h : n % 8192 = 4067) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4067 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4067 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 28468 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4067) (w := 2048 * q + 1016) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 14234 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 28468) (w := 28672 * q + 14234) (by ring)]
    have e3 : f^[3] n = 14336 * q + 7117 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 14234) (w := 14336 * q + 7117) (by ring)]
    have e4 : f^[4] n = 100352 * q + 49820 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 7117) (w := 3584 * q + 1779) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 24910 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 49820) (w := 50176 * q + 24910) (by ring)]
    have e6 : f^[6] n = 25088 * q + 12455 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 24910) (w := 25088 * q + 12455) (by ring)]
    have e7 : f^[7] n = 175616 * q + 87184 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 12455) (w := 6272 * q + 3113) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 43592 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 87184) (w := 87808 * q + 43592) (by ring)]
    have e9 : f^[9] n = 43904 * q + 21796 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 43592) (w := 43904 * q + 21796) (by ring)]
    have e10 : f^[10] n = 21952 * q + 10898 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 21796) (w := 21952 * q + 10898) (by ring)]
    have e11 : f^[11] n = 10976 * q + 5449 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 10898) (w := 10976 * q + 5449) (by ring)]
    have e12 : f^[12] n = 76832 * q + 38144 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 5449) (w := 2744 * q + 1362) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 19072 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 38144) (w := 38416 * q + 19072) (by ring)]
    have e14 : f^[14] n = 19208 * q + 9536 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 19072) (w := 19208 * q + 9536) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4768 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 9536) (w := 9604 * q + 4768) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2384 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4768) (w := 4802 * q + 2384) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4195 (n : ℕ) (h : n % 8192 = 4195) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4195 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4195 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 29364 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4195) (w := 2048 * q + 1048) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 14682 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 29364) (w := 28672 * q + 14682) (by ring)]
    have e3 : f^[3] n = 14336 * q + 7341 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 14682) (w := 14336 * q + 7341) (by ring)]
    have e4 : f^[4] n = 100352 * q + 51388 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 7341) (w := 3584 * q + 1835) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 25694 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 51388) (w := 50176 * q + 25694) (by ring)]
    have e6 : f^[6] n = 25088 * q + 12847 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 25694) (w := 25088 * q + 12847) (by ring)]
    have e7 : f^[7] n = 175616 * q + 89928 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 12847) (w := 6272 * q + 3211) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 44964 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 89928) (w := 87808 * q + 44964) (by ring)]
    have e9 : f^[9] n = 43904 * q + 22482 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 44964) (w := 43904 * q + 22482) (by ring)]
    have e10 : f^[10] n = 21952 * q + 11241 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 22482) (w := 21952 * q + 11241) (by ring)]
    have e11 : f^[11] n = 153664 * q + 78688 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 11241) (w := 5488 * q + 2810) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 39344 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 78688) (w := 76832 * q + 39344) (by ring)]
    have e13 : f^[13] n = 38416 * q + 19672 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 39344) (w := 38416 * q + 19672) (by ring)]
    have e14 : f^[14] n = 19208 * q + 9836 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 19672) (w := 19208 * q + 9836) (by ring)]
    have e15 : f^[15] n = 9604 * q + 4918 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 9836) (w := 9604 * q + 4918) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2459 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 4918) (w := 4802 * q + 2459) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4451 (n : ℕ) (h : n % 8192 = 4451) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4451 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4451 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 31156 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4451) (w := 2048 * q + 1112) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 15578 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 31156) (w := 28672 * q + 15578) (by ring)]
    have e3 : f^[3] n = 14336 * q + 7789 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 15578) (w := 14336 * q + 7789) (by ring)]
    have e4 : f^[4] n = 100352 * q + 54524 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 7789) (w := 3584 * q + 1947) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 27262 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 54524) (w := 50176 * q + 27262) (by ring)]
    have e6 : f^[6] n = 25088 * q + 13631 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 27262) (w := 25088 * q + 13631) (by ring)]
    have e7 : f^[7] n = 175616 * q + 95416 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 13631) (w := 6272 * q + 3407) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 47708 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 95416) (w := 87808 * q + 47708) (by ring)]
    have e9 : f^[9] n = 43904 * q + 23854 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 47708) (w := 43904 * q + 23854) (by ring)]
    have e10 : f^[10] n = 21952 * q + 11927 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 23854) (w := 21952 * q + 11927) (by ring)]
    have e11 : f^[11] n = 153664 * q + 83488 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 11927) (w := 5488 * q + 2981) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 41744 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 83488) (w := 76832 * q + 41744) (by ring)]
    have e13 : f^[13] n = 38416 * q + 20872 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 41744) (w := 38416 * q + 20872) (by ring)]
    have e14 : f^[14] n = 19208 * q + 10436 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 20872) (w := 19208 * q + 10436) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5218 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 10436) (w := 9604 * q + 5218) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2609 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5218) (w := 4802 * q + 2609) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4579 (n : ℕ) (h : n % 8192 = 4579) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4579 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4579 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 32052 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4579) (w := 2048 * q + 1144) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 16026 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 32052) (w := 28672 * q + 16026) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8013 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 16026) (w := 14336 * q + 8013) (by ring)]
    have e4 : f^[4] n = 100352 * q + 56092 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 8013) (w := 3584 * q + 2003) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 28046 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 56092) (w := 50176 * q + 28046) (by ring)]
    have e6 : f^[6] n = 25088 * q + 14023 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 28046) (w := 25088 * q + 14023) (by ring)]
    have e7 : f^[7] n = 175616 * q + 98160 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 14023) (w := 6272 * q + 3505) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 49080 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 98160) (w := 87808 * q + 49080) (by ring)]
    have e9 : f^[9] n = 43904 * q + 24540 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 49080) (w := 43904 * q + 24540) (by ring)]
    have e10 : f^[10] n = 21952 * q + 12270 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 24540) (w := 21952 * q + 12270) (by ring)]
    have e11 : f^[11] n = 10976 * q + 6135 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 12270) (w := 10976 * q + 6135) (by ring)]
    have e12 : f^[12] n = 76832 * q + 42944 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 6135) (w := 2744 * q + 1533) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 21472 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 42944) (w := 38416 * q + 21472) (by ring)]
    have e14 : f^[14] n = 19208 * q + 10736 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 21472) (w := 19208 * q + 10736) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5368 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 10736) (w := 9604 * q + 5368) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2684 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5368) (w := 4802 * q + 2684) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4683 (n : ℕ) (h : n % 8192 = 4683) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4683 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4683 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 32780 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4683) (w := 2048 * q + 1170) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 16390 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 32780) (w := 28672 * q + 16390) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8195 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 16390) (w := 14336 * q + 8195) (by ring)]
    have e4 : f^[4] n = 100352 * q + 57364 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 8195) (w := 3584 * q + 2048) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 28682 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 57364) (w := 50176 * q + 28682) (by ring)]
    have e6 : f^[6] n = 25088 * q + 14341 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 28682) (w := 25088 * q + 14341) (by ring)]
    have e7 : f^[7] n = 175616 * q + 100388 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 14341) (w := 6272 * q + 3585) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 50194 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 100388) (w := 87808 * q + 50194) (by ring)]
    have e9 : f^[9] n = 43904 * q + 25097 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 50194) (w := 43904 * q + 25097) (by ring)]
    have e10 : f^[10] n = 307328 * q + 175680 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 25097) (w := 10976 * q + 6274) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 87840 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 175680) (w := 153664 * q + 87840) (by ring)]
    have e12 : f^[12] n = 76832 * q + 43920 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 87840) (w := 76832 * q + 43920) (by ring)]
    have e13 : f^[13] n = 38416 * q + 21960 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 43920) (w := 38416 * q + 21960) (by ring)]
    have e14 : f^[14] n = 19208 * q + 10980 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 21960) (w := 19208 * q + 10980) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5490 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 10980) (w := 9604 * q + 5490) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2745 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5490) (w := 4802 * q + 2745) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4811 (n : ℕ) (h : n % 8192 = 4811) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4811 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4811 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 33676 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4811) (w := 2048 * q + 1202) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 16838 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 33676) (w := 28672 * q + 16838) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8419 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 16838) (w := 14336 * q + 8419) (by ring)]
    have e4 : f^[4] n = 100352 * q + 58932 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 8419) (w := 3584 * q + 2104) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 29466 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 58932) (w := 50176 * q + 29466) (by ring)]
    have e6 : f^[6] n = 25088 * q + 14733 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 29466) (w := 25088 * q + 14733) (by ring)]
    have e7 : f^[7] n = 175616 * q + 103132 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 14733) (w := 6272 * q + 3683) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 51566 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 103132) (w := 87808 * q + 51566) (by ring)]
    have e9 : f^[9] n = 43904 * q + 25783 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 51566) (w := 43904 * q + 25783) (by ring)]
    have e10 : f^[10] n = 307328 * q + 180480 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 25783) (w := 10976 * q + 6445) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 90240 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 180480) (w := 153664 * q + 90240) (by ring)]
    have e12 : f^[12] n = 76832 * q + 45120 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 90240) (w := 76832 * q + 45120) (by ring)]
    have e13 : f^[13] n = 38416 * q + 22560 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 45120) (w := 38416 * q + 22560) (by ring)]
    have e14 : f^[14] n = 19208 * q + 11280 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 22560) (w := 19208 * q + 11280) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5640 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 11280) (w := 9604 * q + 5640) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2820 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5640) (w := 4802 * q + 2820) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4867 (n : ℕ) (h : n % 8192 = 4867) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4867 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4867 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 34068 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4867) (w := 2048 * q + 1216) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 17034 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 34068) (w := 28672 * q + 17034) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8517 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 17034) (w := 14336 * q + 8517) (by ring)]
    have e4 : f^[4] n = 100352 * q + 59620 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 8517) (w := 3584 * q + 2129) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 29810 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 59620) (w := 50176 * q + 29810) (by ring)]
    have e6 : f^[6] n = 25088 * q + 14905 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 29810) (w := 25088 * q + 14905) (by ring)]
    have e7 : f^[7] n = 175616 * q + 104336 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 14905) (w := 6272 * q + 3726) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 52168 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 104336) (w := 87808 * q + 52168) (by ring)]
    have e9 : f^[9] n = 43904 * q + 26084 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 52168) (w := 43904 * q + 26084) (by ring)]
    have e10 : f^[10] n = 21952 * q + 13042 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 26084) (w := 21952 * q + 13042) (by ring)]
    have e11 : f^[11] n = 10976 * q + 6521 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 13042) (w := 10976 * q + 6521) (by ring)]
    have e12 : f^[12] n = 76832 * q + 45648 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 6521) (w := 2744 * q + 1630) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 22824 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 45648) (w := 38416 * q + 22824) (by ring)]
    have e14 : f^[14] n = 19208 * q + 11412 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 22824) (w := 19208 * q + 11412) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5706 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 11412) (w := 9604 * q + 5706) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2853 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5706) (w := 4802 * q + 2853) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4891 (n : ℕ) (h : n % 8192 = 4891) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4891 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4891 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 34236 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4891) (w := 2048 * q + 1222) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 17118 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 34236) (w := 28672 * q + 17118) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8559 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 17118) (w := 14336 * q + 8559) (by ring)]
    have e4 : f^[4] n = 100352 * q + 59912 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 8559) (w := 3584 * q + 2139) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 29956 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 59912) (w := 50176 * q + 29956) (by ring)]
    have e6 : f^[6] n = 25088 * q + 14978 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 29956) (w := 25088 * q + 14978) (by ring)]
    have e7 : f^[7] n = 12544 * q + 7489 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 14978) (w := 12544 * q + 7489) (by ring)]
    have e8 : f^[8] n = 87808 * q + 52424 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 7489) (w := 3136 * q + 1872) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 26212 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 52424) (w := 43904 * q + 26212) (by ring)]
    have e10 : f^[10] n = 21952 * q + 13106 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 26212) (w := 21952 * q + 13106) (by ring)]
    have e11 : f^[11] n = 10976 * q + 6553 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 13106) (w := 10976 * q + 6553) (by ring)]
    have e12 : f^[12] n = 76832 * q + 45872 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 6553) (w := 2744 * q + 1638) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 22936 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 45872) (w := 38416 * q + 22936) (by ring)]
    have e14 : f^[14] n = 19208 * q + 11468 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 22936) (w := 19208 * q + 11468) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5734 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 11468) (w := 9604 * q + 5734) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2867 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5734) (w := 4802 * q + 2867) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_4995 (n : ℕ) (h : n % 8192 = 4995) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4995 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 4995 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 34964 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 4995) (w := 2048 * q + 1248) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 17482 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 34964) (w := 28672 * q + 17482) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8741 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 17482) (w := 14336 * q + 8741) (by ring)]
    have e4 : f^[4] n = 100352 * q + 61188 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 8741) (w := 3584 * q + 2185) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 30594 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 61188) (w := 50176 * q + 30594) (by ring)]
    have e6 : f^[6] n = 25088 * q + 15297 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 30594) (w := 25088 * q + 15297) (by ring)]
    have e7 : f^[7] n = 175616 * q + 107080 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 15297) (w := 6272 * q + 3824) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 53540 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 107080) (w := 87808 * q + 53540) (by ring)]
    have e9 : f^[9] n = 43904 * q + 26770 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 53540) (w := 43904 * q + 26770) (by ring)]
    have e10 : f^[10] n = 21952 * q + 13385 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 26770) (w := 21952 * q + 13385) (by ring)]
    have e11 : f^[11] n = 153664 * q + 93696 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 13385) (w := 5488 * q + 3346) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 46848 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 93696) (w := 76832 * q + 46848) (by ring)]
    have e13 : f^[13] n = 38416 * q + 23424 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 46848) (w := 38416 * q + 23424) (by ring)]
    have e14 : f^[14] n = 19208 * q + 11712 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 23424) (w := 19208 * q + 11712) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5856 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 11712) (w := 9604 * q + 5856) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2928 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5856) (w := 4802 * q + 2928) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5019 (n : ℕ) (h : n % 8192 = 5019) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5019 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5019 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 35132 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5019) (w := 2048 * q + 1254) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 17566 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 35132) (w := 28672 * q + 17566) (by ring)]
    have e3 : f^[3] n = 14336 * q + 8783 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 17566) (w := 14336 * q + 8783) (by ring)]
    have e4 : f^[4] n = 100352 * q + 61480 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 8783) (w := 3584 * q + 2195) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 30740 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 61480) (w := 50176 * q + 30740) (by ring)]
    have e6 : f^[6] n = 25088 * q + 15370 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 30740) (w := 25088 * q + 15370) (by ring)]
    have e7 : f^[7] n = 12544 * q + 7685 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 15370) (w := 12544 * q + 7685) (by ring)]
    have e8 : f^[8] n = 87808 * q + 53796 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 7685) (w := 3136 * q + 1921) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 26898 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 53796) (w := 43904 * q + 26898) (by ring)]
    have e10 : f^[10] n = 21952 * q + 13449 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 26898) (w := 21952 * q + 13449) (by ring)]
    have e11 : f^[11] n = 153664 * q + 94144 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 13449) (w := 5488 * q + 3362) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 47072 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 94144) (w := 76832 * q + 47072) (by ring)]
    have e13 : f^[13] n = 38416 * q + 23536 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 47072) (w := 38416 * q + 23536) (by ring)]
    have e14 : f^[14] n = 19208 * q + 11768 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 23536) (w := 19208 * q + 11768) (by ring)]
    have e15 : f^[15] n = 9604 * q + 5884 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 11768) (w := 9604 * q + 5884) (by ring)]
    have e16 : f^[16] n = 4802 * q + 2942 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 5884) (w := 4802 * q + 2942) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5251 (n : ℕ) (h : n % 8192 = 5251) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5251 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5251 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 36756 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5251) (w := 2048 * q + 1312) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 18378 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 36756) (w := 28672 * q + 18378) (by ring)]
    have e3 : f^[3] n = 14336 * q + 9189 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 18378) (w := 14336 * q + 9189) (by ring)]
    have e4 : f^[4] n = 100352 * q + 64324 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 9189) (w := 3584 * q + 2297) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 32162 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 64324) (w := 50176 * q + 32162) (by ring)]
    have e6 : f^[6] n = 25088 * q + 16081 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 32162) (w := 25088 * q + 16081) (by ring)]
    have e7 : f^[7] n = 175616 * q + 112568 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 16081) (w := 6272 * q + 4020) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 56284 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 112568) (w := 87808 * q + 56284) (by ring)]
    have e9 : f^[9] n = 43904 * q + 28142 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 56284) (w := 43904 * q + 28142) (by ring)]
    have e10 : f^[10] n = 21952 * q + 14071 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 28142) (w := 21952 * q + 14071) (by ring)]
    have e11 : f^[11] n = 153664 * q + 98496 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 14071) (w := 5488 * q + 3517) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 49248 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 98496) (w := 76832 * q + 49248) (by ring)]
    have e13 : f^[13] n = 38416 * q + 24624 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 49248) (w := 38416 * q + 24624) (by ring)]
    have e14 : f^[14] n = 19208 * q + 12312 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 24624) (w := 19208 * q + 12312) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6156 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 12312) (w := 9604 * q + 6156) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3078 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6156) (w := 4802 * q + 3078) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5275 (n : ℕ) (h : n % 8192 = 5275) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5275 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5275 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 36924 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5275) (w := 2048 * q + 1318) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 18462 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 36924) (w := 28672 * q + 18462) (by ring)]
    have e3 : f^[3] n = 14336 * q + 9231 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 18462) (w := 14336 * q + 9231) (by ring)]
    have e4 : f^[4] n = 100352 * q + 64616 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 9231) (w := 3584 * q + 2307) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 32308 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 64616) (w := 50176 * q + 32308) (by ring)]
    have e6 : f^[6] n = 25088 * q + 16154 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 32308) (w := 25088 * q + 16154) (by ring)]
    have e7 : f^[7] n = 12544 * q + 8077 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 16154) (w := 12544 * q + 8077) (by ring)]
    have e8 : f^[8] n = 87808 * q + 56540 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 8077) (w := 3136 * q + 2019) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 28270 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 56540) (w := 43904 * q + 28270) (by ring)]
    have e10 : f^[10] n = 21952 * q + 14135 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 28270) (w := 21952 * q + 14135) (by ring)]
    have e11 : f^[11] n = 153664 * q + 98944 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 14135) (w := 5488 * q + 3533) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 49472 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 98944) (w := 76832 * q + 49472) (by ring)]
    have e13 : f^[13] n = 38416 * q + 24736 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 49472) (w := 38416 * q + 24736) (by ring)]
    have e14 : f^[14] n = 19208 * q + 12368 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 24736) (w := 19208 * q + 12368) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6184 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 12368) (w := 9604 * q + 6184) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3092 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6184) (w := 4802 * q + 3092) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5379 (n : ℕ) (h : n % 8192 = 5379) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5379 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5379 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 37652 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5379) (w := 2048 * q + 1344) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 18826 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 37652) (w := 28672 * q + 18826) (by ring)]
    have e3 : f^[3] n = 14336 * q + 9413 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 18826) (w := 14336 * q + 9413) (by ring)]
    have e4 : f^[4] n = 100352 * q + 65892 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 9413) (w := 3584 * q + 2353) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 32946 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 65892) (w := 50176 * q + 32946) (by ring)]
    have e6 : f^[6] n = 25088 * q + 16473 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 32946) (w := 25088 * q + 16473) (by ring)]
    have e7 : f^[7] n = 175616 * q + 115312 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 16473) (w := 6272 * q + 4118) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 57656 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 115312) (w := 87808 * q + 57656) (by ring)]
    have e9 : f^[9] n = 43904 * q + 28828 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 57656) (w := 43904 * q + 28828) (by ring)]
    have e10 : f^[10] n = 21952 * q + 14414 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 28828) (w := 21952 * q + 14414) (by ring)]
    have e11 : f^[11] n = 10976 * q + 7207 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 14414) (w := 10976 * q + 7207) (by ring)]
    have e12 : f^[12] n = 76832 * q + 50448 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 7207) (w := 2744 * q + 1801) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 25224 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 50448) (w := 38416 * q + 25224) (by ring)]
    have e14 : f^[14] n = 19208 * q + 12612 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 25224) (w := 19208 * q + 12612) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6306 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 12612) (w := 9604 * q + 6306) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3153 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6306) (w := 4802 * q + 3153) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5403 (n : ℕ) (h : n % 8192 = 5403) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5403 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5403 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 37820 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5403) (w := 2048 * q + 1350) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 18910 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 37820) (w := 28672 * q + 18910) (by ring)]
    have e3 : f^[3] n = 14336 * q + 9455 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 18910) (w := 14336 * q + 9455) (by ring)]
    have e4 : f^[4] n = 100352 * q + 66184 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 9455) (w := 3584 * q + 2363) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 33092 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 66184) (w := 50176 * q + 33092) (by ring)]
    have e6 : f^[6] n = 25088 * q + 16546 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 33092) (w := 25088 * q + 16546) (by ring)]
    have e7 : f^[7] n = 12544 * q + 8273 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 16546) (w := 12544 * q + 8273) (by ring)]
    have e8 : f^[8] n = 87808 * q + 57912 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 8273) (w := 3136 * q + 2068) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 28956 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 57912) (w := 43904 * q + 28956) (by ring)]
    have e10 : f^[10] n = 21952 * q + 14478 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 28956) (w := 21952 * q + 14478) (by ring)]
    have e11 : f^[11] n = 10976 * q + 7239 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 14478) (w := 10976 * q + 7239) (by ring)]
    have e12 : f^[12] n = 76832 * q + 50672 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 7239) (w := 2744 * q + 1809) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 25336 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 50672) (w := 38416 * q + 25336) (by ring)]
    have e14 : f^[14] n = 19208 * q + 12668 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 25336) (w := 19208 * q + 12668) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6334 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 12668) (w := 9604 * q + 6334) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3167 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6334) (w := 4802 * q + 3167) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5715 (n : ℕ) (h : n % 8192 = 5715) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5715 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5715 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 40004 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5715) (w := 2048 * q + 1428) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 20002 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 40004) (w := 28672 * q + 20002) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10001 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 20002) (w := 14336 * q + 10001) (by ring)]
    have e4 : f^[4] n = 100352 * q + 70008 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 10001) (w := 3584 * q + 2500) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 35004 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 70008) (w := 50176 * q + 35004) (by ring)]
    have e6 : f^[6] n = 25088 * q + 17502 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 35004) (w := 25088 * q + 17502) (by ring)]
    have e7 : f^[7] n = 12544 * q + 8751 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 17502) (w := 12544 * q + 8751) (by ring)]
    have e8 : f^[8] n = 87808 * q + 61256 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 8751) (w := 3136 * q + 2187) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 30628 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 61256) (w := 43904 * q + 30628) (by ring)]
    have e10 : f^[10] n = 21952 * q + 15314 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 30628) (w := 21952 * q + 15314) (by ring)]
    have e11 : f^[11] n = 10976 * q + 7657 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 15314) (w := 10976 * q + 7657) (by ring)]
    have e12 : f^[12] n = 76832 * q + 53600 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 7657) (w := 2744 * q + 1914) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 26800 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 53600) (w := 38416 * q + 26800) (by ring)]
    have e14 : f^[14] n = 19208 * q + 13400 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 26800) (w := 19208 * q + 13400) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6700 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 13400) (w := 9604 * q + 6700) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3350 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6700) (w := 4802 * q + 3350) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5739 (n : ℕ) (h : n % 8192 = 5739) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5739 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5739 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 40172 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5739) (w := 2048 * q + 1434) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 20086 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 40172) (w := 28672 * q + 20086) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10043 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 20086) (w := 14336 * q + 10043) (by ring)]
    have e4 : f^[4] n = 100352 * q + 70300 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 10043) (w := 3584 * q + 2510) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 35150 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 70300) (w := 50176 * q + 35150) (by ring)]
    have e6 : f^[6] n = 25088 * q + 17575 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 35150) (w := 25088 * q + 17575) (by ring)]
    have e7 : f^[7] n = 175616 * q + 123024 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 17575) (w := 6272 * q + 4393) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 61512 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 123024) (w := 87808 * q + 61512) (by ring)]
    have e9 : f^[9] n = 43904 * q + 30756 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 61512) (w := 43904 * q + 30756) (by ring)]
    have e10 : f^[10] n = 21952 * q + 15378 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 30756) (w := 21952 * q + 15378) (by ring)]
    have e11 : f^[11] n = 10976 * q + 7689 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 15378) (w := 10976 * q + 7689) (by ring)]
    have e12 : f^[12] n = 76832 * q + 53824 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 7689) (w := 2744 * q + 1922) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 26912 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 53824) (w := 38416 * q + 26912) (by ring)]
    have e14 : f^[14] n = 19208 * q + 13456 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 26912) (w := 19208 * q + 13456) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6728 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 13456) (w := 9604 * q + 6728) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3364 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6728) (w := 4802 * q + 3364) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5843 (n : ℕ) (h : n % 8192 = 5843) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5843 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5843 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 40900 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5843) (w := 2048 * q + 1460) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 20450 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 40900) (w := 28672 * q + 20450) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10225 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 20450) (w := 14336 * q + 10225) (by ring)]
    have e4 : f^[4] n = 100352 * q + 71576 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 10225) (w := 3584 * q + 2556) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 35788 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 71576) (w := 50176 * q + 35788) (by ring)]
    have e6 : f^[6] n = 25088 * q + 17894 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 35788) (w := 25088 * q + 17894) (by ring)]
    have e7 : f^[7] n = 12544 * q + 8947 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 17894) (w := 12544 * q + 8947) (by ring)]
    have e8 : f^[8] n = 87808 * q + 62628 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 8947) (w := 3136 * q + 2236) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 31314 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 62628) (w := 43904 * q + 31314) (by ring)]
    have e10 : f^[10] n = 21952 * q + 15657 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 31314) (w := 21952 * q + 15657) (by ring)]
    have e11 : f^[11] n = 153664 * q + 109600 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 15657) (w := 5488 * q + 3914) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 54800 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 109600) (w := 76832 * q + 54800) (by ring)]
    have e13 : f^[13] n = 38416 * q + 27400 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 54800) (w := 38416 * q + 27400) (by ring)]
    have e14 : f^[14] n = 19208 * q + 13700 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 27400) (w := 19208 * q + 13700) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6850 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 13700) (w := 9604 * q + 6850) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3425 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6850) (w := 4802 * q + 3425) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_5867 (n : ℕ) (h : n % 8192 = 5867) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5867 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 5867 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 41068 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 5867) (w := 2048 * q + 1466) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 20534 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 41068) (w := 28672 * q + 20534) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10267 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 20534) (w := 14336 * q + 10267) (by ring)]
    have e4 : f^[4] n = 100352 * q + 71868 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 10267) (w := 3584 * q + 2566) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 35934 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 71868) (w := 50176 * q + 35934) (by ring)]
    have e6 : f^[6] n = 25088 * q + 17967 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 35934) (w := 25088 * q + 17967) (by ring)]
    have e7 : f^[7] n = 175616 * q + 125768 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 17967) (w := 6272 * q + 4491) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 62884 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 125768) (w := 87808 * q + 62884) (by ring)]
    have e9 : f^[9] n = 43904 * q + 31442 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 62884) (w := 43904 * q + 31442) (by ring)]
    have e10 : f^[10] n = 21952 * q + 15721 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 31442) (w := 21952 * q + 15721) (by ring)]
    have e11 : f^[11] n = 153664 * q + 110048 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 15721) (w := 5488 * q + 3930) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 55024 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 110048) (w := 76832 * q + 55024) (by ring)]
    have e13 : f^[13] n = 38416 * q + 27512 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 55024) (w := 38416 * q + 27512) (by ring)]
    have e14 : f^[14] n = 19208 * q + 13756 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 27512) (w := 19208 * q + 13756) (by ring)]
    have e15 : f^[15] n = 9604 * q + 6878 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 13756) (w := 9604 * q + 6878) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3439 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 6878) (w := 4802 * q + 3439) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6099 (n : ℕ) (h : n % 8192 = 6099) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6099 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6099 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 42692 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6099) (w := 2048 * q + 1524) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 21346 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 42692) (w := 28672 * q + 21346) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10673 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 21346) (w := 14336 * q + 10673) (by ring)]
    have e4 : f^[4] n = 100352 * q + 74712 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 10673) (w := 3584 * q + 2668) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 37356 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 74712) (w := 50176 * q + 37356) (by ring)]
    have e6 : f^[6] n = 25088 * q + 18678 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 37356) (w := 25088 * q + 18678) (by ring)]
    have e7 : f^[7] n = 12544 * q + 9339 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 18678) (w := 12544 * q + 9339) (by ring)]
    have e8 : f^[8] n = 87808 * q + 65372 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 9339) (w := 3136 * q + 2334) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 32686 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 65372) (w := 43904 * q + 32686) (by ring)]
    have e10 : f^[10] n = 21952 * q + 16343 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 32686) (w := 21952 * q + 16343) (by ring)]
    have e11 : f^[11] n = 153664 * q + 114400 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 16343) (w := 5488 * q + 4085) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 57200 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 114400) (w := 76832 * q + 57200) (by ring)]
    have e13 : f^[13] n = 38416 * q + 28600 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 57200) (w := 38416 * q + 28600) (by ring)]
    have e14 : f^[14] n = 19208 * q + 14300 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 28600) (w := 19208 * q + 14300) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7150 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 14300) (w := 9604 * q + 7150) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3575 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7150) (w := 4802 * q + 3575) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6123 (n : ℕ) (h : n % 8192 = 6123) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6123 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6123 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 42860 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6123) (w := 2048 * q + 1530) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 21430 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 42860) (w := 28672 * q + 21430) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10715 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 21430) (w := 14336 * q + 10715) (by ring)]
    have e4 : f^[4] n = 100352 * q + 75004 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 10715) (w := 3584 * q + 2678) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 37502 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 75004) (w := 50176 * q + 37502) (by ring)]
    have e6 : f^[6] n = 25088 * q + 18751 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 37502) (w := 25088 * q + 18751) (by ring)]
    have e7 : f^[7] n = 175616 * q + 131256 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 18751) (w := 6272 * q + 4687) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 65628 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 131256) (w := 87808 * q + 65628) (by ring)]
    have e9 : f^[9] n = 43904 * q + 32814 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 65628) (w := 43904 * q + 32814) (by ring)]
    have e10 : f^[10] n = 21952 * q + 16407 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 32814) (w := 21952 * q + 16407) (by ring)]
    have e11 : f^[11] n = 153664 * q + 114848 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 16407) (w := 5488 * q + 4101) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 57424 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 114848) (w := 76832 * q + 57424) (by ring)]
    have e13 : f^[13] n = 38416 * q + 28712 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 57424) (w := 38416 * q + 28712) (by ring)]
    have e14 : f^[14] n = 19208 * q + 14356 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 28712) (w := 19208 * q + 14356) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7178 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 14356) (w := 9604 * q + 7178) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3589 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7178) (w := 4802 * q + 3589) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6227 (n : ℕ) (h : n % 8192 = 6227) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6227 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6227 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 43588 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6227) (w := 2048 * q + 1556) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 21794 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 43588) (w := 28672 * q + 21794) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10897 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 21794) (w := 14336 * q + 10897) (by ring)]
    have e4 : f^[4] n = 100352 * q + 76280 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 10897) (w := 3584 * q + 2724) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 38140 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 76280) (w := 50176 * q + 38140) (by ring)]
    have e6 : f^[6] n = 25088 * q + 19070 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 38140) (w := 25088 * q + 19070) (by ring)]
    have e7 : f^[7] n = 12544 * q + 9535 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 19070) (w := 12544 * q + 9535) (by ring)]
    have e8 : f^[8] n = 87808 * q + 66744 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 9535) (w := 3136 * q + 2383) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 33372 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 66744) (w := 43904 * q + 33372) (by ring)]
    have e10 : f^[10] n = 21952 * q + 16686 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 33372) (w := 21952 * q + 16686) (by ring)]
    have e11 : f^[11] n = 10976 * q + 8343 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 16686) (w := 10976 * q + 8343) (by ring)]
    have e12 : f^[12] n = 76832 * q + 58400 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 8343) (w := 2744 * q + 2085) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 29200 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 58400) (w := 38416 * q + 29200) (by ring)]
    have e14 : f^[14] n = 19208 * q + 14600 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 29200) (w := 19208 * q + 14600) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7300 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 14600) (w := 9604 * q + 7300) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3650 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7300) (w := 4802 * q + 3650) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6251 (n : ℕ) (h : n % 8192 = 6251) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6251 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6251 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 43756 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6251) (w := 2048 * q + 1562) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 21878 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 43756) (w := 28672 * q + 21878) (by ring)]
    have e3 : f^[3] n = 14336 * q + 10939 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 21878) (w := 14336 * q + 10939) (by ring)]
    have e4 : f^[4] n = 100352 * q + 76572 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 10939) (w := 3584 * q + 2734) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 38286 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 76572) (w := 50176 * q + 38286) (by ring)]
    have e6 : f^[6] n = 25088 * q + 19143 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 38286) (w := 25088 * q + 19143) (by ring)]
    have e7 : f^[7] n = 175616 * q + 134000 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 19143) (w := 6272 * q + 4785) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 67000 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 134000) (w := 87808 * q + 67000) (by ring)]
    have e9 : f^[9] n = 43904 * q + 33500 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 67000) (w := 43904 * q + 33500) (by ring)]
    have e10 : f^[10] n = 21952 * q + 16750 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 33500) (w := 21952 * q + 16750) (by ring)]
    have e11 : f^[11] n = 10976 * q + 8375 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 16750) (w := 10976 * q + 8375) (by ring)]
    have e12 : f^[12] n = 76832 * q + 58624 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 8375) (w := 2744 * q + 2093) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 29312 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 58624) (w := 38416 * q + 29312) (by ring)]
    have e14 : f^[14] n = 19208 * q + 14656 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 29312) (w := 19208 * q + 14656) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7328 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 14656) (w := 9604 * q + 7328) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3664 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7328) (w := 4802 * q + 3664) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6307 (n : ℕ) (h : n % 8192 = 6307) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6307 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6307 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 44148 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6307) (w := 2048 * q + 1576) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 22074 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 44148) (w := 28672 * q + 22074) (by ring)]
    have e3 : f^[3] n = 14336 * q + 11037 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 22074) (w := 14336 * q + 11037) (by ring)]
    have e4 : f^[4] n = 100352 * q + 77260 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 11037) (w := 3584 * q + 2759) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 38630 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 77260) (w := 50176 * q + 38630) (by ring)]
    have e6 : f^[6] n = 25088 * q + 19315 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 38630) (w := 25088 * q + 19315) (by ring)]
    have e7 : f^[7] n = 175616 * q + 135204 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 19315) (w := 6272 * q + 4828) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 67602 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 135204) (w := 87808 * q + 67602) (by ring)]
    have e9 : f^[9] n = 43904 * q + 33801 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 67602) (w := 43904 * q + 33801) (by ring)]
    have e10 : f^[10] n = 307328 * q + 236608 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 33801) (w := 10976 * q + 8450) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 118304 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 236608) (w := 153664 * q + 118304) (by ring)]
    have e12 : f^[12] n = 76832 * q + 59152 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 118304) (w := 76832 * q + 59152) (by ring)]
    have e13 : f^[13] n = 38416 * q + 29576 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 59152) (w := 38416 * q + 29576) (by ring)]
    have e14 : f^[14] n = 19208 * q + 14788 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 29576) (w := 19208 * q + 14788) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7394 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 14788) (w := 9604 * q + 7394) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3697 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7394) (w := 4802 * q + 3697) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6435 (n : ℕ) (h : n % 8192 = 6435) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6435 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6435 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 45044 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6435) (w := 2048 * q + 1608) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 22522 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 45044) (w := 28672 * q + 22522) (by ring)]
    have e3 : f^[3] n = 14336 * q + 11261 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 22522) (w := 14336 * q + 11261) (by ring)]
    have e4 : f^[4] n = 100352 * q + 78828 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 11261) (w := 3584 * q + 2815) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 39414 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 78828) (w := 50176 * q + 39414) (by ring)]
    have e6 : f^[6] n = 25088 * q + 19707 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 39414) (w := 25088 * q + 19707) (by ring)]
    have e7 : f^[7] n = 175616 * q + 137948 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 19707) (w := 6272 * q + 4926) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 68974 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 137948) (w := 87808 * q + 68974) (by ring)]
    have e9 : f^[9] n = 43904 * q + 34487 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 68974) (w := 43904 * q + 34487) (by ring)]
    have e10 : f^[10] n = 307328 * q + 241408 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 34487) (w := 10976 * q + 8621) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 120704 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 241408) (w := 153664 * q + 120704) (by ring)]
    have e12 : f^[12] n = 76832 * q + 60352 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 120704) (w := 76832 * q + 60352) (by ring)]
    have e13 : f^[13] n = 38416 * q + 30176 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 60352) (w := 38416 * q + 30176) (by ring)]
    have e14 : f^[14] n = 19208 * q + 15088 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 30176) (w := 19208 * q + 15088) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7544 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 15088) (w := 9604 * q + 7544) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3772 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7544) (w := 4802 * q + 3772) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6539 (n : ℕ) (h : n % 8192 = 6539) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6539 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6539 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 45772 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6539) (w := 2048 * q + 1634) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 22886 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 45772) (w := 28672 * q + 22886) (by ring)]
    have e3 : f^[3] n = 14336 * q + 11443 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 22886) (w := 14336 * q + 11443) (by ring)]
    have e4 : f^[4] n = 100352 * q + 80100 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 11443) (w := 3584 * q + 2860) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 40050 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 80100) (w := 50176 * q + 40050) (by ring)]
    have e6 : f^[6] n = 25088 * q + 20025 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 40050) (w := 25088 * q + 20025) (by ring)]
    have e7 : f^[7] n = 175616 * q + 140176 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 20025) (w := 6272 * q + 5006) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 70088 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 140176) (w := 87808 * q + 70088) (by ring)]
    have e9 : f^[9] n = 43904 * q + 35044 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 70088) (w := 43904 * q + 35044) (by ring)]
    have e10 : f^[10] n = 21952 * q + 17522 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 35044) (w := 21952 * q + 17522) (by ring)]
    have e11 : f^[11] n = 10976 * q + 8761 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 17522) (w := 10976 * q + 8761) (by ring)]
    have e12 : f^[12] n = 76832 * q + 61328 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 8761) (w := 2744 * q + 2190) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 30664 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 61328) (w := 38416 * q + 30664) (by ring)]
    have e14 : f^[14] n = 19208 * q + 15332 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 30664) (w := 19208 * q + 15332) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7666 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 15332) (w := 9604 * q + 7666) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3833 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7666) (w := 4802 * q + 3833) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6667 (n : ℕ) (h : n % 8192 = 6667) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6667 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6667 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 46668 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6667) (w := 2048 * q + 1666) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 23334 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 46668) (w := 28672 * q + 23334) (by ring)]
    have e3 : f^[3] n = 14336 * q + 11667 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 23334) (w := 14336 * q + 11667) (by ring)]
    have e4 : f^[4] n = 100352 * q + 81668 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 11667) (w := 3584 * q + 2916) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 40834 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 81668) (w := 50176 * q + 40834) (by ring)]
    have e6 : f^[6] n = 25088 * q + 20417 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 40834) (w := 25088 * q + 20417) (by ring)]
    have e7 : f^[7] n = 175616 * q + 142920 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 20417) (w := 6272 * q + 5104) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 71460 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 142920) (w := 87808 * q + 71460) (by ring)]
    have e9 : f^[9] n = 43904 * q + 35730 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 71460) (w := 43904 * q + 35730) (by ring)]
    have e10 : f^[10] n = 21952 * q + 17865 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 35730) (w := 21952 * q + 17865) (by ring)]
    have e11 : f^[11] n = 153664 * q + 125056 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 17865) (w := 5488 * q + 4466) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 62528 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 125056) (w := 76832 * q + 62528) (by ring)]
    have e13 : f^[13] n = 38416 * q + 31264 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 62528) (w := 38416 * q + 31264) (by ring)]
    have e14 : f^[14] n = 19208 * q + 15632 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 31264) (w := 19208 * q + 15632) (by ring)]
    have e15 : f^[15] n = 9604 * q + 7816 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 15632) (w := 9604 * q + 7816) (by ring)]
    have e16 : f^[16] n = 4802 * q + 3908 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 7816) (w := 4802 * q + 3908) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_6923 (n : ℕ) (h : n % 8192 = 6923) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6923 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 6923 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 48460 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 6923) (w := 2048 * q + 1730) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 24230 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 48460) (w := 28672 * q + 24230) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12115 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 24230) (w := 14336 * q + 12115) (by ring)]
    have e4 : f^[4] n = 100352 * q + 84804 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 12115) (w := 3584 * q + 3028) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 42402 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 84804) (w := 50176 * q + 42402) (by ring)]
    have e6 : f^[6] n = 25088 * q + 21201 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 42402) (w := 25088 * q + 21201) (by ring)]
    have e7 : f^[7] n = 175616 * q + 148408 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 21201) (w := 6272 * q + 5300) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 74204 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 148408) (w := 87808 * q + 74204) (by ring)]
    have e9 : f^[9] n = 43904 * q + 37102 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 74204) (w := 43904 * q + 37102) (by ring)]
    have e10 : f^[10] n = 21952 * q + 18551 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 37102) (w := 21952 * q + 18551) (by ring)]
    have e11 : f^[11] n = 153664 * q + 129856 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 18551) (w := 5488 * q + 4637) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 64928 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 129856) (w := 76832 * q + 64928) (by ring)]
    have e13 : f^[13] n = 38416 * q + 32464 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 64928) (w := 38416 * q + 32464) (by ring)]
    have e14 : f^[14] n = 19208 * q + 16232 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 32464) (w := 19208 * q + 16232) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8116 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 16232) (w := 9604 * q + 8116) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4058 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8116) (w := 4802 * q + 4058) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7051 (n : ℕ) (h : n % 8192 = 7051) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7051 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7051 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 49356 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7051) (w := 2048 * q + 1762) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 24678 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 49356) (w := 28672 * q + 24678) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12339 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 24678) (w := 14336 * q + 12339) (by ring)]
    have e4 : f^[4] n = 100352 * q + 86372 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 12339) (w := 3584 * q + 3084) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 43186 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 86372) (w := 50176 * q + 43186) (by ring)]
    have e6 : f^[6] n = 25088 * q + 21593 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 43186) (w := 25088 * q + 21593) (by ring)]
    have e7 : f^[7] n = 175616 * q + 151152 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 21593) (w := 6272 * q + 5398) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 75576 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 151152) (w := 87808 * q + 75576) (by ring)]
    have e9 : f^[9] n = 43904 * q + 37788 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 75576) (w := 43904 * q + 37788) (by ring)]
    have e10 : f^[10] n = 21952 * q + 18894 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 37788) (w := 21952 * q + 18894) (by ring)]
    have e11 : f^[11] n = 10976 * q + 9447 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 18894) (w := 10976 * q + 9447) (by ring)]
    have e12 : f^[12] n = 76832 * q + 66128 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 9447) (w := 2744 * q + 2361) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 33064 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 66128) (w := 38416 * q + 33064) (by ring)]
    have e14 : f^[14] n = 19208 * q + 16532 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 33064) (w := 19208 * q + 16532) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8266 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 16532) (w := 9604 * q + 8266) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4133 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8266) (w := 4802 * q + 4133) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7107 (n : ℕ) (h : n % 8192 = 7107) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7107 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7107 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 49748 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7107) (w := 2048 * q + 1776) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 24874 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 49748) (w := 28672 * q + 24874) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12437 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 24874) (w := 14336 * q + 12437) (by ring)]
    have e4 : f^[4] n = 100352 * q + 87060 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 12437) (w := 3584 * q + 3109) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 43530 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 87060) (w := 50176 * q + 43530) (by ring)]
    have e6 : f^[6] n = 25088 * q + 21765 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 43530) (w := 25088 * q + 21765) (by ring)]
    have e7 : f^[7] n = 175616 * q + 152356 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 21765) (w := 6272 * q + 5441) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 76178 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 152356) (w := 87808 * q + 76178) (by ring)]
    have e9 : f^[9] n = 43904 * q + 38089 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 76178) (w := 43904 * q + 38089) (by ring)]
    have e10 : f^[10] n = 307328 * q + 266624 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 38089) (w := 10976 * q + 9522) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 133312 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 266624) (w := 153664 * q + 133312) (by ring)]
    have e12 : f^[12] n = 76832 * q + 66656 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 133312) (w := 76832 * q + 66656) (by ring)]
    have e13 : f^[13] n = 38416 * q + 33328 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 66656) (w := 38416 * q + 33328) (by ring)]
    have e14 : f^[14] n = 19208 * q + 16664 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 33328) (w := 19208 * q + 16664) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8332 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 16664) (w := 9604 * q + 8332) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4166 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8332) (w := 4802 * q + 4166) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7235 (n : ℕ) (h : n % 8192 = 7235) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7235 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7235 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 50644 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7235) (w := 2048 * q + 1808) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 25322 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 50644) (w := 28672 * q + 25322) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12661 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 25322) (w := 14336 * q + 12661) (by ring)]
    have e4 : f^[4] n = 100352 * q + 88628 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 12661) (w := 3584 * q + 3165) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 44314 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 88628) (w := 50176 * q + 44314) (by ring)]
    have e6 : f^[6] n = 25088 * q + 22157 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 44314) (w := 25088 * q + 22157) (by ring)]
    have e7 : f^[7] n = 175616 * q + 155100 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sP (v := 25088 * q + 22157) (w := 6272 * q + 5539) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 77550 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 155100) (w := 87808 * q + 77550) (by ring)]
    have e9 : f^[9] n = 43904 * q + 38775 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 77550) (w := 43904 * q + 38775) (by ring)]
    have e10 : f^[10] n = 307328 * q + 271424 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 38775) (w := 10976 * q + 9693) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 135712 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 271424) (w := 153664 * q + 135712) (by ring)]
    have e12 : f^[12] n = 76832 * q + 67856 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 135712) (w := 76832 * q + 67856) (by ring)]
    have e13 : f^[13] n = 38416 * q + 33928 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 67856) (w := 38416 * q + 33928) (by ring)]
    have e14 : f^[14] n = 19208 * q + 16964 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 33928) (w := 19208 * q + 16964) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8482 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 16964) (w := 9604 * q + 8482) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4241 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8482) (w := 4802 * q + 4241) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7315 (n : ℕ) (h : n % 8192 = 7315) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7315 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7315 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 51204 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7315) (w := 2048 * q + 1828) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 25602 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 51204) (w := 28672 * q + 25602) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12801 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 25602) (w := 14336 * q + 12801) (by ring)]
    have e4 : f^[4] n = 100352 * q + 89608 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 12801) (w := 3584 * q + 3200) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 44804 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 89608) (w := 50176 * q + 44804) (by ring)]
    have e6 : f^[6] n = 25088 * q + 22402 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 44804) (w := 25088 * q + 22402) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11201 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 22402) (w := 12544 * q + 11201) (by ring)]
    have e8 : f^[8] n = 87808 * q + 78408 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 11201) (w := 3136 * q + 2800) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 39204 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 78408) (w := 43904 * q + 39204) (by ring)]
    have e10 : f^[10] n = 21952 * q + 19602 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 39204) (w := 21952 * q + 19602) (by ring)]
    have e11 : f^[11] n = 10976 * q + 9801 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 19602) (w := 10976 * q + 9801) (by ring)]
    have e12 : f^[12] n = 76832 * q + 68608 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 9801) (w := 2744 * q + 2450) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 34304 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 68608) (w := 38416 * q + 34304) (by ring)]
    have e14 : f^[14] n = 19208 * q + 17152 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 34304) (w := 19208 * q + 17152) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8576 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 17152) (w := 9604 * q + 8576) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4288 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8576) (w := 4802 * q + 4288) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7387 (n : ℕ) (h : n % 8192 = 7387) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7387 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7387 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 51708 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7387) (w := 2048 * q + 1846) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 25854 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 51708) (w := 28672 * q + 25854) (by ring)]
    have e3 : f^[3] n = 14336 * q + 12927 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 25854) (w := 14336 * q + 12927) (by ring)]
    have e4 : f^[4] n = 100352 * q + 90488 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 12927) (w := 3584 * q + 3231) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 45244 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 90488) (w := 50176 * q + 45244) (by ring)]
    have e6 : f^[6] n = 25088 * q + 22622 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 45244) (w := 25088 * q + 22622) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11311 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 22622) (w := 12544 * q + 11311) (by ring)]
    have e8 : f^[8] n = 87808 * q + 79176 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 11311) (w := 3136 * q + 2827) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 39588 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 79176) (w := 43904 * q + 39588) (by ring)]
    have e10 : f^[10] n = 21952 * q + 19794 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 39588) (w := 21952 * q + 19794) (by ring)]
    have e11 : f^[11] n = 10976 * q + 9897 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 19794) (w := 10976 * q + 9897) (by ring)]
    have e12 : f^[12] n = 76832 * q + 69280 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 9897) (w := 2744 * q + 2474) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 34640 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 69280) (w := 38416 * q + 34640) (by ring)]
    have e14 : f^[14] n = 19208 * q + 17320 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 34640) (w := 19208 * q + 17320) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8660 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 17320) (w := 9604 * q + 8660) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4330 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8660) (w := 4802 * q + 4330) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7443 (n : ℕ) (h : n % 8192 = 7443) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7443 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7443 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 52100 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7443) (w := 2048 * q + 1860) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 26050 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 52100) (w := 28672 * q + 26050) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13025 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 26050) (w := 14336 * q + 13025) (by ring)]
    have e4 : f^[4] n = 100352 * q + 91176 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 13025) (w := 3584 * q + 3256) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 45588 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 91176) (w := 50176 * q + 45588) (by ring)]
    have e6 : f^[6] n = 25088 * q + 22794 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 45588) (w := 25088 * q + 22794) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11397 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 22794) (w := 12544 * q + 11397) (by ring)]
    have e8 : f^[8] n = 87808 * q + 79780 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 11397) (w := 3136 * q + 2849) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 39890 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 79780) (w := 43904 * q + 39890) (by ring)]
    have e10 : f^[10] n = 21952 * q + 19945 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 39890) (w := 21952 * q + 19945) (by ring)]
    have e11 : f^[11] n = 153664 * q + 139616 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 19945) (w := 5488 * q + 4986) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 69808 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 139616) (w := 76832 * q + 69808) (by ring)]
    have e13 : f^[13] n = 38416 * q + 34904 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 69808) (w := 38416 * q + 34904) (by ring)]
    have e14 : f^[14] n = 19208 * q + 17452 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 34904) (w := 19208 * q + 17452) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8726 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 17452) (w := 9604 * q + 8726) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4363 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8726) (w := 4802 * q + 4363) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7515 (n : ℕ) (h : n % 8192 = 7515) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7515 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7515 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 52604 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7515) (w := 2048 * q + 1878) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 26302 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 52604) (w := 28672 * q + 26302) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13151 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 26302) (w := 14336 * q + 13151) (by ring)]
    have e4 : f^[4] n = 100352 * q + 92056 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 13151) (w := 3584 * q + 3287) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 46028 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 92056) (w := 50176 * q + 46028) (by ring)]
    have e6 : f^[6] n = 25088 * q + 23014 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 46028) (w := 25088 * q + 23014) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11507 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 23014) (w := 12544 * q + 11507) (by ring)]
    have e8 : f^[8] n = 87808 * q + 80548 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 11507) (w := 3136 * q + 2876) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 40274 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 80548) (w := 43904 * q + 40274) (by ring)]
    have e10 : f^[10] n = 21952 * q + 20137 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 40274) (w := 21952 * q + 20137) (by ring)]
    have e11 : f^[11] n = 153664 * q + 140960 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sP (v := 21952 * q + 20137) (w := 5488 * q + 5034) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 70480 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 140960) (w := 76832 * q + 70480) (by ring)]
    have e13 : f^[13] n = 38416 * q + 35240 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 70480) (w := 38416 * q + 35240) (by ring)]
    have e14 : f^[14] n = 19208 * q + 17620 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 35240) (w := 19208 * q + 17620) (by ring)]
    have e15 : f^[15] n = 9604 * q + 8810 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 17620) (w := 9604 * q + 8810) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4405 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 8810) (w := 4802 * q + 4405) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7699 (n : ℕ) (h : n % 8192 = 7699) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7699 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7699 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 53892 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7699) (w := 2048 * q + 1924) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 26946 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 53892) (w := 28672 * q + 26946) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13473 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 26946) (w := 14336 * q + 13473) (by ring)]
    have e4 : f^[4] n = 100352 * q + 94312 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 13473) (w := 3584 * q + 3368) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 47156 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 94312) (w := 50176 * q + 47156) (by ring)]
    have e6 : f^[6] n = 25088 * q + 23578 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 47156) (w := 25088 * q + 23578) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11789 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 23578) (w := 12544 * q + 11789) (by ring)]
    have e8 : f^[8] n = 87808 * q + 82524 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 11789) (w := 3136 * q + 2947) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 41262 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 82524) (w := 43904 * q + 41262) (by ring)]
    have e10 : f^[10] n = 21952 * q + 20631 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 41262) (w := 21952 * q + 20631) (by ring)]
    have e11 : f^[11] n = 153664 * q + 144416 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 20631) (w := 5488 * q + 5157) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 72208 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 144416) (w := 76832 * q + 72208) (by ring)]
    have e13 : f^[13] n = 38416 * q + 36104 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 72208) (w := 38416 * q + 36104) (by ring)]
    have e14 : f^[14] n = 19208 * q + 18052 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 36104) (w := 19208 * q + 18052) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9026 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 18052) (w := 9604 * q + 9026) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4513 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9026) (w := 4802 * q + 4513) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7771 (n : ℕ) (h : n % 8192 = 7771) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7771 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7771 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 54396 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7771) (w := 2048 * q + 1942) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 27198 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 54396) (w := 28672 * q + 27198) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13599 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 27198) (w := 14336 * q + 13599) (by ring)]
    have e4 : f^[4] n = 100352 * q + 95192 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 13599) (w := 3584 * q + 3399) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 47596 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 95192) (w := 50176 * q + 47596) (by ring)]
    have e6 : f^[6] n = 25088 * q + 23798 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 47596) (w := 25088 * q + 23798) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11899 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 23798) (w := 12544 * q + 11899) (by ring)]
    have e8 : f^[8] n = 87808 * q + 83292 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 11899) (w := 3136 * q + 2974) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 41646 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 83292) (w := 43904 * q + 41646) (by ring)]
    have e10 : f^[10] n = 21952 * q + 20823 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 41646) (w := 21952 * q + 20823) (by ring)]
    have e11 : f^[11] n = 153664 * q + 145760 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sM (v := 21952 * q + 20823) (w := 5488 * q + 5205) (by ring)]; omega
    have e12 : f^[12] n = 76832 * q + 72880 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 145760) (w := 76832 * q + 72880) (by ring)]
    have e13 : f^[13] n = 38416 * q + 36440 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 72880) (w := 38416 * q + 36440) (by ring)]
    have e14 : f^[14] n = 19208 * q + 18220 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 36440) (w := 19208 * q + 18220) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9110 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 18220) (w := 9604 * q + 9110) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4555 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9110) (w := 4802 * q + 4555) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7827 (n : ℕ) (h : n % 8192 = 7827) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7827 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7827 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 54788 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7827) (w := 2048 * q + 1956) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 27394 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 54788) (w := 28672 * q + 27394) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13697 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 27394) (w := 14336 * q + 13697) (by ring)]
    have e4 : f^[4] n = 100352 * q + 95880 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 13697) (w := 3584 * q + 3424) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 47940 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 95880) (w := 50176 * q + 47940) (by ring)]
    have e6 : f^[6] n = 25088 * q + 23970 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 47940) (w := 25088 * q + 23970) (by ring)]
    have e7 : f^[7] n = 12544 * q + 11985 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 23970) (w := 12544 * q + 11985) (by ring)]
    have e8 : f^[8] n = 87808 * q + 83896 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sP (v := 12544 * q + 11985) (w := 3136 * q + 2996) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 41948 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 83896) (w := 43904 * q + 41948) (by ring)]
    have e10 : f^[10] n = 21952 * q + 20974 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 41948) (w := 21952 * q + 20974) (by ring)]
    have e11 : f^[11] n = 10976 * q + 10487 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 20974) (w := 10976 * q + 10487) (by ring)]
    have e12 : f^[12] n = 76832 * q + 73408 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 10487) (w := 2744 * q + 2621) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 36704 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 73408) (w := 38416 * q + 36704) (by ring)]
    have e14 : f^[14] n = 19208 * q + 18352 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 36704) (w := 19208 * q + 18352) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9176 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 18352) (w := 9604 * q + 9176) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4588 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9176) (w := 4802 * q + 4588) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7899 (n : ℕ) (h : n % 8192 = 7899) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7899 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7899 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 55292 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7899) (w := 2048 * q + 1974) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 27646 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 55292) (w := 28672 * q + 27646) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13823 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 27646) (w := 14336 * q + 13823) (by ring)]
    have e4 : f^[4] n = 100352 * q + 96760 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 13823) (w := 3584 * q + 3455) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 48380 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 96760) (w := 50176 * q + 48380) (by ring)]
    have e6 : f^[6] n = 25088 * q + 24190 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 48380) (w := 25088 * q + 24190) (by ring)]
    have e7 : f^[7] n = 12544 * q + 12095 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 25088 * q + 24190) (w := 12544 * q + 12095) (by ring)]
    have e8 : f^[8] n = 87808 * q + 84664 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sM (v := 12544 * q + 12095) (w := 3136 * q + 3023) (by ring)]; omega
    have e9 : f^[9] n = 43904 * q + 42332 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 84664) (w := 43904 * q + 42332) (by ring)]
    have e10 : f^[10] n = 21952 * q + 21166 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 42332) (w := 21952 * q + 21166) (by ring)]
    have e11 : f^[11] n = 10976 * q + 10583 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 21166) (w := 10976 * q + 10583) (by ring)]
    have e12 : f^[12] n = 76832 * q + 74080 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sM (v := 10976 * q + 10583) (w := 2744 * q + 2645) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 37040 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 74080) (w := 38416 * q + 37040) (by ring)]
    have e14 : f^[14] n = 19208 * q + 18520 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 37040) (w := 19208 * q + 18520) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9260 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 18520) (w := 9604 * q + 9260) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4630 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9260) (w := 4802 * q + 4630) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_7979 (n : ℕ) (h : n % 8192 = 7979) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7979 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 7979 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 55852 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 7979) (w := 2048 * q + 1994) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 27926 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 55852) (w := 28672 * q + 27926) (by ring)]
    have e3 : f^[3] n = 14336 * q + 13963 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 27926) (w := 14336 * q + 13963) (by ring)]
    have e4 : f^[4] n = 100352 * q + 97740 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 13963) (w := 3584 * q + 3490) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 48870 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 97740) (w := 50176 * q + 48870) (by ring)]
    have e6 : f^[6] n = 25088 * q + 24435 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 48870) (w := 25088 * q + 24435) (by ring)]
    have e7 : f^[7] n = 175616 * q + 171044 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 24435) (w := 6272 * q + 6108) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 85522 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 171044) (w := 87808 * q + 85522) (by ring)]
    have e9 : f^[9] n = 43904 * q + 42761 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 85522) (w := 43904 * q + 42761) (by ring)]
    have e10 : f^[10] n = 307328 * q + 299328 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sP (v := 43904 * q + 42761) (w := 10976 * q + 10690) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 149664 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 299328) (w := 153664 * q + 149664) (by ring)]
    have e12 : f^[12] n = 76832 * q + 74832 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 149664) (w := 76832 * q + 74832) (by ring)]
    have e13 : f^[13] n = 38416 * q + 37416 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 74832) (w := 38416 * q + 37416) (by ring)]
    have e14 : f^[14] n = 19208 * q + 18708 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 37416) (w := 19208 * q + 18708) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9354 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 18708) (w := 9604 * q + 9354) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4677 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9354) (w := 4802 * q + 4677) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_8107 (n : ℕ) (h : n % 8192 = 8107) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8107 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 8107 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 56748 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 8107) (w := 2048 * q + 2026) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 28374 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 56748) (w := 28672 * q + 28374) (by ring)]
    have e3 : f^[3] n = 14336 * q + 14187 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 28374) (w := 14336 * q + 14187) (by ring)]
    have e4 : f^[4] n = 100352 * q + 99308 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sM (v := 14336 * q + 14187) (w := 3584 * q + 3546) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 49654 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 99308) (w := 50176 * q + 49654) (by ring)]
    have e6 : f^[6] n = 25088 * q + 24827 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 49654) (w := 25088 * q + 24827) (by ring)]
    have e7 : f^[7] n = 175616 * q + 173788 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 24827) (w := 6272 * q + 6206) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 86894 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 173788) (w := 87808 * q + 86894) (by ring)]
    have e9 : f^[9] n = 43904 * q + 43447 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 86894) (w := 43904 * q + 43447) (by ring)]
    have e10 : f^[10] n = 307328 * q + 304128 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sM (v := 43904 * q + 43447) (w := 10976 * q + 10861) (by ring)]; omega
    have e11 : f^[11] n = 153664 * q + 152064 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 307328 * q + 304128) (w := 153664 * q + 152064) (by ring)]
    have e12 : f^[12] n = 76832 * q + 76032 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 153664 * q + 152064) (w := 76832 * q + 76032) (by ring)]
    have e13 : f^[13] n = 38416 * q + 38016 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 76032) (w := 38416 * q + 38016) (by ring)]
    have e14 : f^[14] n = 19208 * q + 19008 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 38016) (w := 19208 * q + 19008) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9504 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 19008) (w := 9604 * q + 9504) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4752 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9504) (w := 4802 * q + 4752) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_8163 (n : ℕ) (h : n % 8192 = 8163) :
    ∃ k : ℕ, f^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8163 := ⟨n / 8192, by omega⟩
  · have e0 : f^[0] n = 8192 * q + 8163 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : f^[1] n = 57344 * q + 57140 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sM (v := 8192 * q + 8163) (w := 2048 * q + 2040) (by ring)]; omega
    have e2 : f^[2] n = 28672 * q + 28570 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 57344 * q + 57140) (w := 28672 * q + 28570) (by ring)]
    have e3 : f^[3] n = 14336 * q + 14285 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sE (v := 28672 * q + 28570) (w := 14336 * q + 14285) (by ring)]
    have e4 : f^[4] n = 100352 * q + 99996 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sP (v := 14336 * q + 14285) (w := 3584 * q + 3571) (by ring)]; omega
    have e5 : f^[5] n = 50176 * q + 49998 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 100352 * q + 99996) (w := 50176 * q + 49998) (by ring)]
    have e6 : f^[6] n = 25088 * q + 24999 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sE (v := 50176 * q + 49998) (w := 25088 * q + 24999) (by ring)]
    have e7 : f^[7] n = 175616 * q + 174992 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sM (v := 25088 * q + 24999) (w := 6272 * q + 6249) (by ring)]; omega
    have e8 : f^[8] n = 87808 * q + 87496 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sE (v := 175616 * q + 174992) (w := 87808 * q + 87496) (by ring)]
    have e9 : f^[9] n = 43904 * q + 43748 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 87808 * q + 87496) (w := 43904 * q + 43748) (by ring)]
    have e10 : f^[10] n = 21952 * q + 21874 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 43904 * q + 43748) (w := 21952 * q + 21874) (by ring)]
    have e11 : f^[11] n = 10976 * q + 10937 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 21952 * q + 21874) (w := 10976 * q + 10937) (by ring)]
    have e12 : f^[12] n = 76832 * q + 76560 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sP (v := 10976 * q + 10937) (w := 2744 * q + 2734) (by ring)]; omega
    have e13 : f^[13] n = 38416 * q + 38280 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 76832 * q + 76560) (w := 38416 * q + 38280) (by ring)]
    have e14 : f^[14] n = 19208 * q + 19140 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 38416 * q + 38280) (w := 19208 * q + 19140) (by ring)]
    have e15 : f^[15] n = 9604 * q + 9570 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 19208 * q + 19140) (w := 9604 * q + 9570) (by ring)]
    have e16 : f^[16] n = 4802 * q + 4785 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 9604 * q + 9570) (w := 4802 * q + 4785) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_99 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d13_355 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d13_483 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_587 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_715 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_771 n (by omega)
  · exact OMA.Ccol.d13_795 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d13_899 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_923 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_1155 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_1179 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_1283 n (by omega)
  · exact OMA.Ccol.d13_1307 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_1619 n (by omega)
  · exact OMA.Ccol.d13_1643 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_1747 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_1771 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_2003 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d13_2027 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_2131 n (by omega)
  · exact OMA.Ccol.d13_2155 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_2211 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_2339 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d13_2443 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d13_2571 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_2827 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d13_2955 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_3011 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_3139 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_3219 n (by omega)
  · exact OMA.Ccol.d13_3291 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_3347 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d13_3419 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d13_3603 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_3675 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_3731 n (by omega)
  · exact OMA.Ccol.d13_3803 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_3883 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_4011 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d13_4067 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_4195 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d13_4451 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d13_4579 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_4683 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_4811 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_4867 n (by omega)
  · exact OMA.Ccol.d13_4891 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d13_4995 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_5019 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_5251 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_5275 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_5379 n (by omega)
  · exact OMA.Ccol.d13_5403 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_5715 n (by omega)
  · exact OMA.Ccol.d13_5739 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_5843 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_5867 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_6099 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d13_6123 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_6227 n (by omega)
  · exact OMA.Ccol.d13_6251 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_6307 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_6435 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d13_6539 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d13_6667 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_6923 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d13_7051 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_7107 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d10_3 n (by omega)
  · exact OMA.Ccol.d10_27 n (by omega)
  · exact OMA.Ccol.d13_7235 n (by omega)
  · exact OMA.Ccol.d10_139 n (by omega)
  · exact OMA.Ccol.d13_7315 n (by omega)
  · exact OMA.Ccol.d13_7387 n (by omega)
  · exact OMA.Ccol.d10_227 n (by omega)
  · exact OMA.Ccol.d13_7443 n (by omega)
  · exact OMA.Ccol.d10_339 n (by omega)
  · exact OMA.Ccol.d13_7515 n (by omega)
  · exact OMA.Ccol.d10_363 n (by omega)
  · exact OMA.Ccol.d10_403 n (by omega)
  · exact OMA.Ccol.d10_475 n (by omega)
  · exact OMA.Ccol.d10_515 n (by omega)
  · exact OMA.Ccol.d13_7699 n (by omega)
  · exact OMA.Ccol.d10_539 n (by omega)
  · exact OMA.Ccol.d13_7771 n (by omega)
  · exact OMA.Ccol.d10_651 n (by omega)
  · exact OMA.Ccol.d13_7827 n (by omega)
  · exact OMA.Ccol.d13_7899 n (by omega)
  · exact OMA.Ccol.d10_739 n (by omega)
  · exact OMA.Ccol.d13_7979 n (by omega)
  · exact OMA.Ccol.d10_851 n (by omega)
  · exact OMA.Ccol.d10_875 n (by omega)
  · exact OMA.Ccol.d10_915 n (by omega)
  · exact OMA.Ccol.d13_8107 n (by omega)
  · exact OMA.Ccol.d10_987 n (by omega)
  · exact OMA.Ccol.d13_8163 n (by omega)
