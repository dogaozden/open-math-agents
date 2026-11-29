import OMAReductions.R_mse_2751881_R2_H1_R1
import Mathlib


/-! Each `n ≤ 10002700` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mse_2751881_R2_H1_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · omega
  · omega
  · exact ⟨11, -4, -367, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨284, 86, -46, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨158, -37, -92, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, 32, -196, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 5, -12, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -22, -42, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -19, -42, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨260, -106, -58, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨275, -10, -51, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨59, 29, -149, -75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨320, 77, -28, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨110, 38, -114, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 71, -32, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -16, -42, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨167, -64, -89, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, -70, -216, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨65, -64, -151, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨326, -52, -26, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -46, -7, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨293, -100, -45, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 35, -295, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, 23, -214, -25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, -46, -232, -72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨116, 35, -110, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 11, -295, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨344, -97, -6, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨323, 89, -21, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 17, -36, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 2, -36, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 68, -365, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, 29, -5, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, 32, -5, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, 38, -324, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 65, -32, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨110, -106, -116, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨29, -94, -229, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 2, -430, -34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 23, -430, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -13, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 17, -272, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨92, -16, -126, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, -43, -326, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -46, -90, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -13, -42, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨56, -94, -164, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 29, -430, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨35, 59, -205, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨86, -169, -140, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 83, -270, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, -82, -438, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -10, -367, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -7, -367, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 23, -272, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, -46, -198, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -43, -90, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -40, -90, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨299, -118, -43, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨266, 62, -54, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -4, -367, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 26, -52, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 149, -26, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, -67, -101, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 77, -10, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨29, 65, -219, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 5, -36, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 17, -93, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, -43, -198, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, -40, -198, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, 38, -5, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨158, -28, -92, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -130, -377, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, -79, -274, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨329, -61, -23, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨80, 11, -132, -79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 32, -430, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, -43, -216, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨86, 50, -130, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨293, 8, -43, -32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨161, -55, -91, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -10, -367, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 17, -189, -29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨158, -25, -92, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨158, -22, -92, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -13, -102, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨56, 50, -162, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 35, -272, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨74, 74, -140, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨311, 92, -33, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 29, -272, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -37, -7, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨47, 98, -175, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -7, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -4, -367, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨68, -76, -150, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨44, -67, -184, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, -34, -326, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, -61, -432, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 20, -36, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨305, 26, -37, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨50, -1, -172, -47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, -22, -274, -30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, -31, -326, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, -34, -198, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -4, -367, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -1, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨146, 50, -96, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -34, -167, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨101, 101, -117, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -10, -167, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, 35, -29, -31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 5, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 38, -295, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨146, 56, -96, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨80, 89, -134, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨149, 41, -95, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 11, -36, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 14, -36, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 8, -367, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -4, -42, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨47, 50, -175, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -37, -31, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨74, 29, -140, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨116, 80, -110, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 17, -36, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨278, 104, -48, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 5, -52, -13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -34, -102, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨149, 47, -95, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -7, -102, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, -28, -326, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨311, 56, -33, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨311, 59, -33, -19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨119, 20, -109, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨344, -58, 0, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 44, -93, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨323, -31, -27, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 8, -295, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨344, -28, 0, -30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨311, 62, -33, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 5, -367, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 8, -367, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -31, -7, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 35, -430, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 14, -12, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨26, -67, -240, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, -31, -49, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨107, -88, -117, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 11, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -46, -7, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -25, -7, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 20, -93, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, 74, -214, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 11, -32, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 20, -36, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -40, -33, -32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨335, -55, -17, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 32, -272, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨77, -22, -139, -32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 194, -14, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -31, -90, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨107, 83, -115, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 89, -4, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨305, 71, -37, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, -76, -191, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 2, -36, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨335, -22, -17, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨287, -79, -47, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨326, 65, -24, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -37, -167, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨275, -40, -51, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 62, -10, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨290, 77, -44, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨86, -130, -134, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 14, -295, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -73, -9, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨320, 23, -28, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨83, -7, -133, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 14, -367, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, -91, -371, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -22, -7, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, -34, -216, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨56, 53, -162, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨50, 242, -138, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨47, 50, -177, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨23, 59, -253, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 29, -52, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨320, 38, -28, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨158, -13, -92, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 11, -93, -17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -4, -31, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨323, -25, -27, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 11, -52, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -28, -42, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 17, -270, -37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -31, -167, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨29, -58, -231, -32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨332, -142, -28, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 5, -367, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, 41, -12, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 107, -187, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨14, -25, -326, -15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨35, 11, -205, -29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, 110, -27, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨128, 32, -104, -24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 26, -93, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 29, -93, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨104, 101, -116, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨329, -67, -23, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -34, -31, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -10, -102, -12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 8, -367, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 11, -367, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨110, 41, -114, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨146, 62, -96, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨161, -22, -91, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨50, 92, -170, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨278, -61, -50, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, -67, -9, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 14, -367, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨86, 50, -130, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 29, -268, -39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨116, 26, -108, -52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 38, -295, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 23, -125, -53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 23, -36, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -34, -102, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨92, -7, -126, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, -64, -438, -26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨323, -16, -27, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨47, -43, -181, -37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 50, -99, -28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -64, -90, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, -67, -432, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 14, -52, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨146, 17, -96, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨266, 26, -54, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -28, -167, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 2, -430, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 41, -430, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨275, -7, -51, -23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -7, -42, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 5, -295, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨83, -112, -135, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 35, -93, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨74, 65, -138, -27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -100, -104, -14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 17, -52, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 20, -52, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, -46, -133, -50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 17, -367, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 2, -367, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨50, -34, -172, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨338, -31, -16, -33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 2, -36, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 23, -52, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨116, 38, -110, -22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨164, -61, -90, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨53, -19, -167, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨332, 47, -14, -35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨275, -37, -51, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨83, -22, -133, -18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨32, 50, -210, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨83, -52, -135, -30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 17, -295, -11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨155, 44, -93, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -25, -31, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨341, 44, -5, -6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨308, 8, -36, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨38, -61, -198, -5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 86, -270, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -10, -31, -16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, -73, -113, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨317, -22, -31, -10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨8, 38, -430, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨77, -28, -139, -28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -28, -42, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨314, 29, -32, -21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨128, 74, -104, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨77, 74, -137, -8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 53, -341, -61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨134, -31, -102, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨56, 14, -162, -20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨296, -25, -42, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨68, 44, -144, -36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨98, 125, -118, -9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨272, 26, -52, -4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨197, -94, -79, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨11, 5, -367, -7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨20, 35, -272, -3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨170, -76, -88, -2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
