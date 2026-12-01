import OMAReductions.R_arxiv_1807_00908_R1_H1_R1

namespace OMAProof_arxiv_1807_00908_R1_H1_R1_H1

open OMA.S_arxiv_1807_00908
open OMA.R_arxiv_1807_00908_R1 (st)

private lemma cert_3 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3) < 8192 * t + 3 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3) (57344 * t + 20) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 20) (28672 * t + 10) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10) (14336 * t + 5) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5) (100352 * t + 36) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 36) (50176 * t + 18) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18) (25088 * t + 9) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9) (175616 * t + 64) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 64) (87808 * t + 32) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 32) (43904 * t + 16) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16) (21952 * t + 8) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8) (10976 * t + 4) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4) (5488 * t + 2) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_27 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 27) < 8192 * t + 27 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 27) (57344 * t + 188) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 188) (28672 * t + 94) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 94) (14336 * t + 47) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 47) (100352 * t + 328) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 328) (50176 * t + 164) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 164) (25088 * t + 82) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 82) (12544 * t + 41) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 41) (87808 * t + 288) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 288) (43904 * t + 144) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 144) (21952 * t + 72) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 72) (10976 * t + 36) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 36) (5488 * t + 18) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_99 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 99) < 8192 * t + 99 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 99) (57344 * t + 692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 692) (28672 * t + 346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 346) (14336 * t + 173) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 173) (100352 * t + 1212) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 1212) (50176 * t + 606) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 606) (25088 * t + 303) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 303) (175616 * t + 2120) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 2120) (87808 * t + 1060) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 1060) (43904 * t + 530) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 530) (21952 * t + 265) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 265) (153664 * t + 1856) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 1856) (76832 * t + 928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 928) (38416 * t + 464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 464) (19208 * t + 232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 232) (9604 * t + 116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 116) (4802 * t + 58) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_139 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 139) < 8192 * t + 139 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 139) (57344 * t + 972) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 972) (28672 * t + 486) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 486) (14336 * t + 243) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 243) (100352 * t + 1700) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 1700) (50176 * t + 850) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 850) (25088 * t + 425) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 425) (175616 * t + 2976) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 2976) (87808 * t + 1488) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 1488) (43904 * t + 744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 744) (21952 * t + 372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 372) (10976 * t + 186) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 186) (5488 * t + 93) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_227 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 227) < 8192 * t + 227 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 227) (57344 * t + 1588) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 1588) (28672 * t + 794) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 794) (14336 * t + 397) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 397) (100352 * t + 2780) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 2780) (50176 * t + 1390) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 1390) (25088 * t + 695) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 695) (175616 * t + 4864) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 4864) (87808 * t + 2432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 2432) (43904 * t + 1216) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 1216) (21952 * t + 608) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 608) (10976 * t + 304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 304) (5488 * t + 152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_339 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 339) < 8192 * t + 339 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 339) (57344 * t + 2372) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 2372) (28672 * t + 1186) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1186) (14336 * t + 593) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 593) (100352 * t + 4152) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 4152) (50176 * t + 2076) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2076) (25088 * t + 1038) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1038) (12544 * t + 519) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 519) (87808 * t + 3632) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 3632) (43904 * t + 1816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 1816) (21952 * t + 908) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 908) (10976 * t + 454) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 454) (5488 * t + 227) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_355 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 355) < 8192 * t + 355 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 355) (57344 * t + 2484) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 2484) (28672 * t + 1242) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1242) (14336 * t + 621) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 621) (100352 * t + 4348) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 4348) (50176 * t + 2174) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2174) (25088 * t + 1087) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1087) (175616 * t + 7608) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 7608) (87808 * t + 3804) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 3804) (43904 * t + 1902) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 1902) (21952 * t + 951) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 951) (153664 * t + 6656) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 6656) (76832 * t + 3328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 3328) (38416 * t + 1664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 1664) (19208 * t + 832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 832) (9604 * t + 416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 416) (4802 * t + 208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_363 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 363) < 8192 * t + 363 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 363) (57344 * t + 2540) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 2540) (28672 * t + 1270) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1270) (14336 * t + 635) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 635) (100352 * t + 4444) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 4444) (50176 * t + 2222) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2222) (25088 * t + 1111) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1111) (175616 * t + 7776) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 7776) (87808 * t + 3888) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 3888) (43904 * t + 1944) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 1944) (21952 * t + 972) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 972) (10976 * t + 486) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 486) (5488 * t + 243) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_403 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 403) < 8192 * t + 403 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 403) (57344 * t + 2820) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 2820) (28672 * t + 1410) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1410) (14336 * t + 705) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 705) (100352 * t + 4936) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 4936) (50176 * t + 2468) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2468) (25088 * t + 1234) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1234) (12544 * t + 617) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 617) (87808 * t + 4320) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 4320) (43904 * t + 2160) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 2160) (21952 * t + 1080) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1080) (10976 * t + 540) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 540) (5488 * t + 270) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_475 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 475) < 8192 * t + 475 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 475) (57344 * t + 3324) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 3324) (28672 * t + 1662) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1662) (14336 * t + 831) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 831) (100352 * t + 5816) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 5816) (50176 * t + 2908) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2908) (25088 * t + 1454) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1454) (12544 * t + 727) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 727) (87808 * t + 5088) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 5088) (43904 * t + 2544) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 2544) (21952 * t + 1272) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1272) (10976 * t + 636) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 636) (5488 * t + 318) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_483 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 483) < 8192 * t + 483 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 483) (57344 * t + 3380) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 3380) (28672 * t + 1690) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1690) (14336 * t + 845) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 845) (100352 * t + 5916) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 5916) (50176 * t + 2958) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 2958) (25088 * t + 1479) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1479) (175616 * t + 10352) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 10352) (87808 * t + 5176) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 5176) (43904 * t + 2588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 2588) (21952 * t + 1294) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1294) (10976 * t + 647) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 647) (76832 * t + 4528) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 4528) (38416 * t + 2264) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 2264) (19208 * t + 1132) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 1132) (9604 * t + 566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 566) (4802 * t + 283) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_515 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 515) < 8192 * t + 515 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 515) (57344 * t + 3604) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 3604) (28672 * t + 1802) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1802) (14336 * t + 901) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 901) (100352 * t + 6308) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 6308) (50176 * t + 3154) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 3154) (25088 * t + 1577) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1577) (175616 * t + 11040) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 11040) (87808 * t + 5520) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 5520) (43904 * t + 2760) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 2760) (21952 * t + 1380) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1380) (10976 * t + 690) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 690) (5488 * t + 345) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_539 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 539) < 8192 * t + 539 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 539) (57344 * t + 3772) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 3772) (28672 * t + 1886) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 1886) (14336 * t + 943) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 943) (100352 * t + 6600) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 6600) (50176 * t + 3300) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 3300) (25088 * t + 1650) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1650) (12544 * t + 825) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 825) (87808 * t + 5776) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 5776) (43904 * t + 2888) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 2888) (21952 * t + 1444) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1444) (10976 * t + 722) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 722) (5488 * t + 361) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_587 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 587) < 8192 * t + 587 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 587) (57344 * t + 4108) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 4108) (28672 * t + 2054) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2054) (14336 * t + 1027) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1027) (100352 * t + 7188) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 7188) (50176 * t + 3594) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 3594) (25088 * t + 1797) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1797) (175616 * t + 12580) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 12580) (87808 * t + 6290) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 6290) (43904 * t + 3145) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 3145) (307328 * t + 22016) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 22016) (153664 * t + 11008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 11008) (76832 * t + 5504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 5504) (38416 * t + 2752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 2752) (19208 * t + 1376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 1376) (9604 * t + 688) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 688) (4802 * t + 344) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_651 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 651) < 8192 * t + 651 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 651) (57344 * t + 4556) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 4556) (28672 * t + 2278) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2278) (14336 * t + 1139) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1139) (100352 * t + 7972) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 7972) (50176 * t + 3986) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 3986) (25088 * t + 1993) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 1993) (175616 * t + 13952) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 13952) (87808 * t + 6976) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 6976) (43904 * t + 3488) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 3488) (21952 * t + 1744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1744) (10976 * t + 872) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 872) (5488 * t + 436) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_715 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 715) < 8192 * t + 715 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 715) (57344 * t + 5004) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 5004) (28672 * t + 2502) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2502) (14336 * t + 1251) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1251) (100352 * t + 8756) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 8756) (50176 * t + 4378) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 4378) (25088 * t + 2189) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2189) (175616 * t + 15324) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 15324) (87808 * t + 7662) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 7662) (43904 * t + 3831) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 3831) (307328 * t + 26816) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 26816) (153664 * t + 13408) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 13408) (76832 * t + 6704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 6704) (38416 * t + 3352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 3352) (19208 * t + 1676) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 1676) (9604 * t + 838) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 838) (4802 * t + 419) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_739 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 739) < 8192 * t + 739 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 739) (57344 * t + 5172) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 5172) (28672 * t + 2586) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2586) (14336 * t + 1293) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1293) (100352 * t + 9052) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 9052) (50176 * t + 4526) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 4526) (25088 * t + 2263) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2263) (175616 * t + 15840) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 15840) (87808 * t + 7920) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 7920) (43904 * t + 3960) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 3960) (21952 * t + 1980) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 1980) (10976 * t + 990) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 990) (5488 * t + 495) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_771 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 771) < 8192 * t + 771 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 771) (57344 * t + 5396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 5396) (28672 * t + 2698) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2698) (14336 * t + 1349) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1349) (100352 * t + 9444) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 9444) (50176 * t + 4722) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 4722) (25088 * t + 2361) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2361) (175616 * t + 16528) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 16528) (87808 * t + 8264) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 8264) (43904 * t + 4132) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4132) (21952 * t + 2066) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2066) (10976 * t + 1033) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1033) (76832 * t + 7232) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 7232) (38416 * t + 3616) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 3616) (19208 * t + 1808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 1808) (9604 * t + 904) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 904) (4802 * t + 452) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_795 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 795) < 8192 * t + 795 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 795) (57344 * t + 5564) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 5564) (28672 * t + 2782) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2782) (14336 * t + 1391) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1391) (100352 * t + 9736) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 9736) (50176 * t + 4868) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 4868) (25088 * t + 2434) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2434) (12544 * t + 1217) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1217) (87808 * t + 8520) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 8520) (43904 * t + 4260) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4260) (21952 * t + 2130) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2130) (10976 * t + 1065) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1065) (76832 * t + 7456) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 7456) (38416 * t + 3728) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 3728) (19208 * t + 1864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 1864) (9604 * t + 932) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 932) (4802 * t + 466) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_851 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 851) < 8192 * t + 851 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 851) (57344 * t + 5956) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 5956) (28672 * t + 2978) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 2978) (14336 * t + 1489) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1489) (100352 * t + 10424) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 10424) (50176 * t + 5212) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 5212) (25088 * t + 2606) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2606) (12544 * t + 1303) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1303) (87808 * t + 9120) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 9120) (43904 * t + 4560) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4560) (21952 * t + 2280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2280) (10976 * t + 1140) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1140) (5488 * t + 570) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_875 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 875) < 8192 * t + 875 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 875) (57344 * t + 6124) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 6124) (28672 * t + 3062) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3062) (14336 * t + 1531) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1531) (100352 * t + 10716) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 10716) (50176 * t + 5358) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 5358) (25088 * t + 2679) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2679) (175616 * t + 18752) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 18752) (87808 * t + 9376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 9376) (43904 * t + 4688) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4688) (21952 * t + 2344) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2344) (10976 * t + 1172) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1172) (5488 * t + 586) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_899 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 899) < 8192 * t + 899 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 899) (57344 * t + 6292) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 6292) (28672 * t + 3146) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3146) (14336 * t + 1573) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1573) (100352 * t + 11012) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 11012) (50176 * t + 5506) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 5506) (25088 * t + 2753) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2753) (175616 * t + 19272) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 19272) (87808 * t + 9636) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 9636) (43904 * t + 4818) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4818) (21952 * t + 2409) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2409) (153664 * t + 16864) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 16864) (76832 * t + 8432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 8432) (38416 * t + 4216) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 4216) (19208 * t + 2108) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 2108) (9604 * t + 1054) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1054) (4802 * t + 527) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_915 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 915) < 8192 * t + 915 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 915) (57344 * t + 6404) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 6404) (28672 * t + 3202) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3202) (14336 * t + 1601) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1601) (100352 * t + 11208) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 11208) (50176 * t + 5604) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 5604) (25088 * t + 2802) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2802) (12544 * t + 1401) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1401) (87808 * t + 9808) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 9808) (43904 * t + 4904) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4904) (21952 * t + 2452) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2452) (10976 * t + 1226) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1226) (5488 * t + 613) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_923 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 923) < 8192 * t + 923 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 923) (57344 * t + 6460) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 6460) (28672 * t + 3230) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3230) (14336 * t + 1615) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1615) (100352 * t + 11304) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 11304) (50176 * t + 5652) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 5652) (25088 * t + 2826) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 2826) (12544 * t + 1413) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1413) (87808 * t + 9892) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 9892) (43904 * t + 4946) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 4946) (21952 * t + 2473) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2473) (153664 * t + 17312) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 17312) (76832 * t + 8656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 8656) (38416 * t + 4328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 4328) (19208 * t + 2164) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 2164) (9604 * t + 1082) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1082) (4802 * t + 541) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_987 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 987) < 8192 * t + 987 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 987) (57344 * t + 6908) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 6908) (28672 * t + 3454) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3454) (14336 * t + 1727) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1727) (100352 * t + 12088) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 12088) (50176 * t + 6044) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 6044) (25088 * t + 3022) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3022) (12544 * t + 1511) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1511) (87808 * t + 10576) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 10576) (43904 * t + 5288) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 5288) (21952 * t + 2644) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2644) (10976 * t + 1322) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1322) (5488 * t + 661) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1027 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1027) < 8192 * t + 1027 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1027) (57344 * t + 7188) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 7188) (28672 * t + 3594) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3594) (14336 * t + 1797) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1797) (100352 * t + 12580) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 12580) (50176 * t + 6290) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 6290) (25088 * t + 3145) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3145) (175616 * t + 22016) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 22016) (87808 * t + 11008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 11008) (43904 * t + 5504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 5504) (21952 * t + 2752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2752) (10976 * t + 1376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1376) (5488 * t + 688) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1051 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1051) < 8192 * t + 1051 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1051) (57344 * t + 7356) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 7356) (28672 * t + 3678) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 3678) (14336 * t + 1839) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 1839) (100352 * t + 12872) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 12872) (50176 * t + 6436) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 6436) (25088 * t + 3218) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3218) (12544 * t + 1609) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1609) (87808 * t + 11264) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 11264) (43904 * t + 5632) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 5632) (21952 * t + 2816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 2816) (10976 * t + 1408) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1408) (5488 * t + 704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1155 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1155) < 8192 * t + 1155 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1155) (57344 * t + 8084) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 8084) (28672 * t + 4042) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4042) (14336 * t + 2021) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2021) (100352 * t + 14148) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 14148) (50176 * t + 7074) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 7074) (25088 * t + 3537) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3537) (175616 * t + 24760) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 24760) (87808 * t + 12380) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 12380) (43904 * t + 6190) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 6190) (21952 * t + 3095) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3095) (153664 * t + 21664) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 21664) (76832 * t + 10832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 10832) (38416 * t + 5416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 5416) (19208 * t + 2708) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 2708) (9604 * t + 1354) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1354) (4802 * t + 677) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1163 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1163) < 8192 * t + 1163 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1163) (57344 * t + 8140) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 8140) (28672 * t + 4070) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4070) (14336 * t + 2035) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2035) (100352 * t + 14244) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 14244) (50176 * t + 7122) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 7122) (25088 * t + 3561) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3561) (175616 * t + 24928) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 24928) (87808 * t + 12464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 12464) (43904 * t + 6232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 6232) (21952 * t + 3116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3116) (10976 * t + 1558) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1558) (5488 * t + 779) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1179 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1179) < 8192 * t + 1179 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1179) (57344 * t + 8252) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 8252) (28672 * t + 4126) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4126) (14336 * t + 2063) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2063) (100352 * t + 14440) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 14440) (50176 * t + 7220) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 7220) (25088 * t + 3610) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3610) (12544 * t + 1805) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 1805) (87808 * t + 12636) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 12636) (43904 * t + 6318) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 6318) (21952 * t + 3159) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3159) (153664 * t + 22112) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 22112) (76832 * t + 11056) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 11056) (38416 * t + 5528) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 5528) (19208 * t + 2764) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 2764) (9604 * t + 1382) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1382) (4802 * t + 691) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1251 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1251) < 8192 * t + 1251 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1251) (57344 * t + 8756) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 8756) (28672 * t + 4378) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4378) (14336 * t + 2189) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2189) (100352 * t + 15324) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 15324) (50176 * t + 7662) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 7662) (25088 * t + 3831) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3831) (175616 * t + 26816) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 26816) (87808 * t + 13408) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 13408) (43904 * t + 6704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 6704) (21952 * t + 3352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3352) (10976 * t + 1676) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1676) (5488 * t + 838) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1283 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1283) < 8192 * t + 1283 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1283) (57344 * t + 8980) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 8980) (28672 * t + 4490) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4490) (14336 * t + 2245) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2245) (100352 * t + 15716) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 15716) (50176 * t + 7858) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 7858) (25088 * t + 3929) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 3929) (175616 * t + 27504) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 27504) (87808 * t + 13752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 13752) (43904 * t + 6876) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 6876) (21952 * t + 3438) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3438) (10976 * t + 1719) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1719) (76832 * t + 12032) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 12032) (38416 * t + 6016) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 6016) (19208 * t + 3008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 3008) (9604 * t + 1504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1504) (4802 * t + 752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1307 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1307) < 8192 * t + 1307 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1307) (57344 * t + 9148) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 9148) (28672 * t + 4574) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4574) (14336 * t + 2287) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2287) (100352 * t + 16008) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 16008) (50176 * t + 8004) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 8004) (25088 * t + 4002) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4002) (12544 * t + 2001) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2001) (87808 * t + 14008) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 14008) (43904 * t + 7004) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 7004) (21952 * t + 3502) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3502) (10976 * t + 1751) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1751) (76832 * t + 12256) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 12256) (38416 * t + 6128) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 6128) (19208 * t + 3064) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 3064) (9604 * t + 1532) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1532) (4802 * t + 766) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1363 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1363) < 8192 * t + 1363 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1363) (57344 * t + 9540) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 9540) (28672 * t + 4770) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4770) (14336 * t + 2385) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2385) (100352 * t + 16696) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 16696) (50176 * t + 8348) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 8348) (25088 * t + 4174) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4174) (12544 * t + 2087) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2087) (87808 * t + 14608) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 14608) (43904 * t + 7304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 7304) (21952 * t + 3652) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3652) (10976 * t + 1826) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1826) (5488 * t + 913) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1387 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1387) < 8192 * t + 1387 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1387) (57344 * t + 9708) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 9708) (28672 * t + 4854) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4854) (14336 * t + 2427) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2427) (100352 * t + 16988) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 16988) (50176 * t + 8494) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 8494) (25088 * t + 4247) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4247) (175616 * t + 29728) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 29728) (87808 * t + 14864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 14864) (43904 * t + 7432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 7432) (21952 * t + 3716) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3716) (10976 * t + 1858) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1858) (5488 * t + 929) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1427 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1427) < 8192 * t + 1427 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1427) (57344 * t + 9988) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 9988) (28672 * t + 4994) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 4994) (14336 * t + 2497) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2497) (100352 * t + 17480) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 17480) (50176 * t + 8740) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 8740) (25088 * t + 4370) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4370) (12544 * t + 2185) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2185) (87808 * t + 15296) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 15296) (43904 * t + 7648) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 7648) (21952 * t + 3824) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 3824) (10976 * t + 1912) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 1912) (5488 * t + 956) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1499 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1499) < 8192 * t + 1499 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1499) (57344 * t + 10492) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 10492) (28672 * t + 5246) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5246) (14336 * t + 2623) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2623) (100352 * t + 18360) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 18360) (50176 * t + 9180) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 9180) (25088 * t + 4590) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4590) (12544 * t + 2295) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2295) (87808 * t + 16064) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 16064) (43904 * t + 8032) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8032) (21952 * t + 4016) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4016) (10976 * t + 2008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2008) (5488 * t + 1004) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1539 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1539) < 8192 * t + 1539 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1539) (57344 * t + 10772) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 10772) (28672 * t + 5386) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5386) (14336 * t + 2693) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2693) (100352 * t + 18852) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 18852) (50176 * t + 9426) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 9426) (25088 * t + 4713) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4713) (175616 * t + 32992) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 32992) (87808 * t + 16496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 16496) (43904 * t + 8248) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8248) (21952 * t + 4124) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4124) (10976 * t + 2062) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2062) (5488 * t + 1031) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1563 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1563) < 8192 * t + 1563 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1563) (57344 * t + 10940) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 10940) (28672 * t + 5470) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5470) (14336 * t + 2735) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2735) (100352 * t + 19144) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 19144) (50176 * t + 9572) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 9572) (25088 * t + 4786) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4786) (12544 * t + 2393) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2393) (87808 * t + 16752) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 16752) (43904 * t + 8376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8376) (21952 * t + 4188) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4188) (10976 * t + 2094) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2094) (5488 * t + 1047) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1619 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1619) < 8192 * t + 1619 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1619) (57344 * t + 11332) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 11332) (28672 * t + 5666) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5666) (14336 * t + 2833) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2833) (100352 * t + 19832) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 19832) (50176 * t + 9916) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 9916) (25088 * t + 4958) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 4958) (12544 * t + 2479) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2479) (87808 * t + 17352) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 17352) (43904 * t + 8676) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8676) (21952 * t + 4338) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4338) (10976 * t + 2169) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2169) (76832 * t + 15184) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 15184) (38416 * t + 7592) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 7592) (19208 * t + 3796) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 3796) (9604 * t + 1898) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1898) (4802 * t + 949) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1643 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1643) < 8192 * t + 1643 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1643) (57344 * t + 11500) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 11500) (28672 * t + 5750) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5750) (14336 * t + 2875) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2875) (100352 * t + 20124) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 20124) (50176 * t + 10062) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 10062) (25088 * t + 5031) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5031) (175616 * t + 35216) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 35216) (87808 * t + 17608) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 17608) (43904 * t + 8804) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8804) (21952 * t + 4402) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4402) (10976 * t + 2201) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2201) (76832 * t + 15408) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 15408) (38416 * t + 7704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 7704) (19208 * t + 3852) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 3852) (9604 * t + 1926) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 1926) (4802 * t + 963) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1675 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1675) < 8192 * t + 1675 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1675) (57344 * t + 11724) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 11724) (28672 * t + 5862) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 5862) (14336 * t + 2931) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 2931) (100352 * t + 20516) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 20516) (50176 * t + 10258) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 10258) (25088 * t + 5129) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5129) (175616 * t + 35904) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 35904) (87808 * t + 17952) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 17952) (43904 * t + 8976) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 8976) (21952 * t + 4488) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4488) (10976 * t + 2244) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2244) (5488 * t + 1122) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1747 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1747) < 8192 * t + 1747 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1747) (57344 * t + 12228) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 12228) (28672 * t + 6114) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6114) (14336 * t + 3057) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3057) (100352 * t + 21400) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 21400) (50176 * t + 10700) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 10700) (25088 * t + 5350) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5350) (12544 * t + 2675) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2675) (87808 * t + 18724) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 18724) (43904 * t + 9362) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 9362) (21952 * t + 4681) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4681) (153664 * t + 32768) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 32768) (76832 * t + 16384) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 16384) (38416 * t + 8192) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 8192) (19208 * t + 4096) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 4096) (9604 * t + 2048) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2048) (4802 * t + 1024) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1763 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1763) < 8192 * t + 1763 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1763) (57344 * t + 12340) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 12340) (28672 * t + 6170) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6170) (14336 * t + 3085) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3085) (100352 * t + 21596) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 21596) (50176 * t + 10798) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 10798) (25088 * t + 5399) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5399) (175616 * t + 37792) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 37792) (87808 * t + 18896) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 18896) (43904 * t + 9448) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 9448) (21952 * t + 4724) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4724) (10976 * t + 2362) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2362) (5488 * t + 1181) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1771 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1771) < 8192 * t + 1771 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1771) (57344 * t + 12396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 12396) (28672 * t + 6198) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6198) (14336 * t + 3099) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3099) (100352 * t + 21692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 21692) (50176 * t + 10846) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 10846) (25088 * t + 5423) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5423) (175616 * t + 37960) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 37960) (87808 * t + 18980) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 18980) (43904 * t + 9490) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 9490) (21952 * t + 4745) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 4745) (153664 * t + 33216) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 33216) (76832 * t + 16608) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 16608) (38416 * t + 8304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 8304) (19208 * t + 4152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 4152) (9604 * t + 2076) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2076) (4802 * t + 1038) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1875 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1875) < 8192 * t + 1875 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1875) (57344 * t + 13124) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 13124) (28672 * t + 6562) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6562) (14336 * t + 3281) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3281) (100352 * t + 22968) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 22968) (50176 * t + 11484) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 11484) (25088 * t + 5742) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5742) (12544 * t + 2871) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2871) (87808 * t + 20096) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 20096) (43904 * t + 10048) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10048) (21952 * t + 5024) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5024) (10976 * t + 2512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2512) (5488 * t + 1256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1899 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1899) < 8192 * t + 1899 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1899) (57344 * t + 13292) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 13292) (28672 * t + 6646) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6646) (14336 * t + 3323) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3323) (100352 * t + 23260) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 23260) (50176 * t + 11630) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 11630) (25088 * t + 5815) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5815) (175616 * t + 40704) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 40704) (87808 * t + 20352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 20352) (43904 * t + 10176) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10176) (21952 * t + 5088) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5088) (10976 * t + 2544) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2544) (5488 * t + 1272) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_1939 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 1939) < 8192 * t + 1939 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 1939) (57344 * t + 13572) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 13572) (28672 * t + 6786) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 6786) (14336 * t + 3393) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3393) (100352 * t + 23752) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 23752) (50176 * t + 11876) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 11876) (25088 * t + 5938) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 5938) (12544 * t + 2969) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 2969) (87808 * t + 20784) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 20784) (43904 * t + 10392) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10392) (21952 * t + 5196) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5196) (10976 * t + 2598) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2598) (5488 * t + 1299) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2003 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2003) < 8192 * t + 2003 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2003) (57344 * t + 14020) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14020) (28672 * t + 7010) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7010) (14336 * t + 3505) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3505) (100352 * t + 24536) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 24536) (50176 * t + 12268) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 12268) (25088 * t + 6134) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6134) (12544 * t + 3067) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3067) (87808 * t + 21468) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 21468) (43904 * t + 10734) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10734) (21952 * t + 5367) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5367) (153664 * t + 37568) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 37568) (76832 * t + 18784) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 18784) (38416 * t + 9392) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 9392) (19208 * t + 4696) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 4696) (9604 * t + 2348) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2348) (4802 * t + 1174) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2011 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2011) < 8192 * t + 2011 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2011) (57344 * t + 14076) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14076) (28672 * t + 7038) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7038) (14336 * t + 3519) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3519) (100352 * t + 24632) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 24632) (50176 * t + 12316) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 12316) (25088 * t + 6158) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6158) (12544 * t + 3079) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3079) (87808 * t + 21552) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 21552) (43904 * t + 10776) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10776) (21952 * t + 5388) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5388) (10976 * t + 2694) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2694) (5488 * t + 1347) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2027 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2027) < 8192 * t + 2027 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2027) (57344 * t + 14188) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14188) (28672 * t + 7094) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7094) (14336 * t + 3547) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3547) (100352 * t + 24828) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 24828) (50176 * t + 12414) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 12414) (25088 * t + 6207) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6207) (175616 * t + 43448) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 43448) (87808 * t + 21724) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 21724) (43904 * t + 10862) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10862) (21952 * t + 5431) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5431) (153664 * t + 38016) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 38016) (76832 * t + 19008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 19008) (38416 * t + 9504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 9504) (19208 * t + 4752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 4752) (9604 * t + 2376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2376) (4802 * t + 1188) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2051 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2051) < 8192 * t + 2051 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2051) (57344 * t + 14356) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14356) (28672 * t + 7178) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7178) (14336 * t + 3589) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3589) (100352 * t + 25124) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 25124) (50176 * t + 12562) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 12562) (25088 * t + 6281) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6281) (175616 * t + 43968) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 43968) (87808 * t + 21984) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 21984) (43904 * t + 10992) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 10992) (21952 * t + 5496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5496) (10976 * t + 2748) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2748) (5488 * t + 1374) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2075 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2075) < 8192 * t + 2075 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2075) (57344 * t + 14524) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14524) (28672 * t + 7262) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7262) (14336 * t + 3631) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3631) (100352 * t + 25416) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 25416) (50176 * t + 12708) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 12708) (25088 * t + 6354) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6354) (12544 * t + 3177) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3177) (87808 * t + 22240) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 22240) (43904 * t + 11120) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 11120) (21952 * t + 5560) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5560) (10976 * t + 2780) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2780) (5488 * t + 1390) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2131 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2131) < 8192 * t + 2131 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2131) (57344 * t + 14916) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 14916) (28672 * t + 7458) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7458) (14336 * t + 3729) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3729) (100352 * t + 26104) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 26104) (50176 * t + 13052) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 13052) (25088 * t + 6526) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6526) (12544 * t + 3263) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3263) (87808 * t + 22840) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 22840) (43904 * t + 11420) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 11420) (21952 * t + 5710) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5710) (10976 * t + 2855) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2855) (76832 * t + 19984) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 19984) (38416 * t + 9992) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 9992) (19208 * t + 4996) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 4996) (9604 * t + 2498) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2498) (4802 * t + 1249) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2155 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2155) < 8192 * t + 2155 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2155) (57344 * t + 15084) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 15084) (28672 * t + 7542) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7542) (14336 * t + 3771) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3771) (100352 * t + 26396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 26396) (50176 * t + 13198) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 13198) (25088 * t + 6599) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6599) (175616 * t + 46192) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 46192) (87808 * t + 23096) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 23096) (43904 * t + 11548) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 11548) (21952 * t + 5774) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5774) (10976 * t + 2887) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2887) (76832 * t + 20208) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 20208) (38416 * t + 10104) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 10104) (19208 * t + 5052) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 5052) (9604 * t + 2526) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2526) (4802 * t + 1263) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2187 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2187) < 8192 * t + 2187 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2187) (57344 * t + 15308) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 15308) (28672 * t + 7654) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7654) (14336 * t + 3827) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3827) (100352 * t + 26788) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 26788) (50176 * t + 13394) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 13394) (25088 * t + 6697) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6697) (175616 * t + 46880) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 46880) (87808 * t + 23440) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 23440) (43904 * t + 11720) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 11720) (21952 * t + 5860) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 5860) (10976 * t + 2930) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 2930) (5488 * t + 1465) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2211 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2211) < 8192 * t + 2211 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2211) (57344 * t + 15476) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 15476) (28672 * t + 7738) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7738) (14336 * t + 3869) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3869) (100352 * t + 27084) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 27084) (50176 * t + 13542) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 13542) (25088 * t + 6771) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6771) (175616 * t + 47396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 47396) (87808 * t + 23698) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 23698) (43904 * t + 11849) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 11849) (307328 * t + 82944) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 82944) (153664 * t + 41472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 41472) (76832 * t + 20736) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 20736) (38416 * t + 10368) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 10368) (19208 * t + 5184) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 5184) (9604 * t + 2592) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2592) (4802 * t + 1296) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2275 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2275) < 8192 * t + 2275 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2275) (57344 * t + 15924) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 15924) (28672 * t + 7962) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 7962) (14336 * t + 3981) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 3981) (100352 * t + 27868) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 27868) (50176 * t + 13934) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 13934) (25088 * t + 6967) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 6967) (175616 * t + 48768) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 48768) (87808 * t + 24384) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 24384) (43904 * t + 12192) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 12192) (21952 * t + 6096) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6096) (10976 * t + 3048) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3048) (5488 * t + 1524) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2339 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2339) < 8192 * t + 2339 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2339) (57344 * t + 16372) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 16372) (28672 * t + 8186) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8186) (14336 * t + 4093) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4093) (100352 * t + 28652) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 28652) (50176 * t + 14326) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 14326) (25088 * t + 7163) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7163) (175616 * t + 50140) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 50140) (87808 * t + 25070) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 25070) (43904 * t + 12535) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 12535) (307328 * t + 87744) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 87744) (153664 * t + 43872) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 43872) (76832 * t + 21936) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 21936) (38416 * t + 10968) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 10968) (19208 * t + 5484) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 5484) (9604 * t + 2742) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2742) (4802 * t + 1371) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2387 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2387) < 8192 * t + 2387 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2387) (57344 * t + 16708) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 16708) (28672 * t + 8354) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8354) (14336 * t + 4177) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4177) (100352 * t + 29240) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 29240) (50176 * t + 14620) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 14620) (25088 * t + 7310) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7310) (12544 * t + 3655) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3655) (87808 * t + 25584) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 25584) (43904 * t + 12792) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 12792) (21952 * t + 6396) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6396) (10976 * t + 3198) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3198) (5488 * t + 1599) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2411 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2411) < 8192 * t + 2411 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2411) (57344 * t + 16876) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 16876) (28672 * t + 8438) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8438) (14336 * t + 4219) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4219) (100352 * t + 29532) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 29532) (50176 * t + 14766) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 14766) (25088 * t + 7383) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7383) (175616 * t + 51680) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 51680) (87808 * t + 25840) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 25840) (43904 * t + 12920) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 12920) (21952 * t + 6460) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6460) (10976 * t + 3230) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3230) (5488 * t + 1615) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2443 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2443) < 8192 * t + 2443 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2443) (57344 * t + 17100) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 17100) (28672 * t + 8550) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8550) (14336 * t + 4275) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4275) (100352 * t + 29924) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 29924) (50176 * t + 14962) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 14962) (25088 * t + 7481) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7481) (175616 * t + 52368) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 52368) (87808 * t + 26184) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 26184) (43904 * t + 13092) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13092) (21952 * t + 6546) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6546) (10976 * t + 3273) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3273) (76832 * t + 22912) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 22912) (38416 * t + 11456) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 11456) (19208 * t + 5728) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 5728) (9604 * t + 2864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 2864) (4802 * t + 1432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2451 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2451) < 8192 * t + 2451 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2451) (57344 * t + 17156) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 17156) (28672 * t + 8578) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8578) (14336 * t + 4289) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4289) (100352 * t + 30024) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 30024) (50176 * t + 15012) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 15012) (25088 * t + 7506) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7506) (12544 * t + 3753) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3753) (87808 * t + 26272) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 26272) (43904 * t + 13136) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13136) (21952 * t + 6568) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6568) (10976 * t + 3284) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3284) (5488 * t + 1642) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2523 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2523) < 8192 * t + 2523 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2523) (57344 * t + 17660) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 17660) (28672 * t + 8830) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8830) (14336 * t + 4415) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4415) (100352 * t + 30904) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 30904) (50176 * t + 15452) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 15452) (25088 * t + 7726) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7726) (12544 * t + 3863) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3863) (87808 * t + 27040) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 27040) (43904 * t + 13520) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13520) (21952 * t + 6760) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6760) (10976 * t + 3380) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3380) (5488 * t + 1690) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2563 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2563) < 8192 * t + 2563 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2563) (57344 * t + 17940) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 17940) (28672 * t + 8970) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8970) (14336 * t + 4485) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4485) (100352 * t + 31396) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 31396) (50176 * t + 15698) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 15698) (25088 * t + 7849) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7849) (175616 * t + 54944) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 54944) (87808 * t + 27472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 27472) (43904 * t + 13736) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13736) (21952 * t + 6868) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6868) (10976 * t + 3434) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3434) (5488 * t + 1717) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2571 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2571) < 8192 * t + 2571 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2571) (57344 * t + 17996) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 17996) (28672 * t + 8998) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 8998) (14336 * t + 4499) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4499) (100352 * t + 31492) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 31492) (50176 * t + 15746) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 15746) (25088 * t + 7873) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7873) (175616 * t + 55112) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 55112) (87808 * t + 27556) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 27556) (43904 * t + 13778) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13778) (21952 * t + 6889) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6889) (153664 * t + 48224) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 48224) (76832 * t + 24112) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 24112) (38416 * t + 12056) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 12056) (19208 * t + 6028) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 6028) (9604 * t + 3014) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3014) (4802 * t + 1507) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2587 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2587) < 8192 * t + 2587 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2587) (57344 * t + 18108) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 18108) (28672 * t + 9054) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 9054) (14336 * t + 4527) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4527) (100352 * t + 31688) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 31688) (50176 * t + 15844) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 15844) (25088 * t + 7922) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 7922) (12544 * t + 3961) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 3961) (87808 * t + 27728) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 27728) (43904 * t + 13864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 13864) (21952 * t + 6932) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 6932) (10976 * t + 3466) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3466) (5488 * t + 1733) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2699 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2699) < 8192 * t + 2699 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2699) (57344 * t + 18892) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 18892) (28672 * t + 9446) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 9446) (14336 * t + 4723) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4723) (100352 * t + 33060) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 33060) (50176 * t + 16530) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 16530) (25088 * t + 8265) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 8265) (175616 * t + 57856) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 57856) (87808 * t + 28928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 28928) (43904 * t + 14464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 14464) (21952 * t + 7232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7232) (10976 * t + 3616) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3616) (5488 * t + 1808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2787 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2787) < 8192 * t + 2787 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2787) (57344 * t + 19508) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 19508) (28672 * t + 9754) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 9754) (14336 * t + 4877) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4877) (100352 * t + 34140) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 34140) (50176 * t + 17070) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 17070) (25088 * t + 8535) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 8535) (175616 * t + 59744) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 59744) (87808 * t + 29872) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 29872) (43904 * t + 14936) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 14936) (21952 * t + 7468) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7468) (10976 * t + 3734) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3734) (5488 * t + 1867) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2827 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2827) < 8192 * t + 2827 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2827) (57344 * t + 19788) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 19788) (28672 * t + 9894) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 9894) (14336 * t + 4947) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 4947) (100352 * t + 34628) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 34628) (50176 * t + 17314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 17314) (25088 * t + 8657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 8657) (175616 * t + 60600) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 60600) (87808 * t + 30300) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 30300) (43904 * t + 15150) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 15150) (21952 * t + 7575) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7575) (153664 * t + 53024) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 53024) (76832 * t + 26512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 26512) (38416 * t + 13256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 13256) (19208 * t + 6628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 6628) (9604 * t + 3314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3314) (4802 * t + 1657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2899 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2899) < 8192 * t + 2899 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2899) (57344 * t + 20292) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 20292) (28672 * t + 10146) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10146) (14336 * t + 5073) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5073) (100352 * t + 35512) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 35512) (50176 * t + 17756) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 17756) (25088 * t + 8878) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 8878) (12544 * t + 4439) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 4439) (87808 * t + 31072) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 31072) (43904 * t + 15536) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 15536) (21952 * t + 7768) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7768) (10976 * t + 3884) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3884) (5488 * t + 1942) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2923 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2923) < 8192 * t + 2923 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2923) (57344 * t + 20460) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 20460) (28672 * t + 10230) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10230) (14336 * t + 5115) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5115) (100352 * t + 35804) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 35804) (50176 * t + 17902) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 17902) (25088 * t + 8951) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 8951) (175616 * t + 62656) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 62656) (87808 * t + 31328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 31328) (43904 * t + 15664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 15664) (21952 * t + 7832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7832) (10976 * t + 3916) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3916) (5488 * t + 1958) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2955 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2955) < 8192 * t + 2955 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2955) (57344 * t + 20684) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 20684) (28672 * t + 10342) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10342) (14336 * t + 5171) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5171) (100352 * t + 36196) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 36196) (50176 * t + 18098) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18098) (25088 * t + 9049) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9049) (175616 * t + 63344) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 63344) (87808 * t + 31672) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 31672) (43904 * t + 15836) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 15836) (21952 * t + 7918) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7918) (10976 * t + 3959) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3959) (76832 * t + 27712) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 27712) (38416 * t + 13856) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 13856) (19208 * t + 6928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 6928) (9604 * t + 3464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3464) (4802 * t + 1732) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_2963 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 2963) < 8192 * t + 2963 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 2963) (57344 * t + 20740) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 20740) (28672 * t + 10370) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10370) (14336 * t + 5185) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5185) (100352 * t + 36296) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 36296) (50176 * t + 18148) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18148) (25088 * t + 9074) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9074) (12544 * t + 4537) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 4537) (87808 * t + 31760) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 31760) (43904 * t + 15880) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 15880) (21952 * t + 7940) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 7940) (10976 * t + 3970) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 3970) (5488 * t + 1985) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3011 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3011) < 8192 * t + 3011 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3011) (57344 * t + 21076) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 21076) (28672 * t + 10538) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10538) (14336 * t + 5269) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5269) (100352 * t + 36884) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 36884) (50176 * t + 18442) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18442) (25088 * t + 9221) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9221) (175616 * t + 64548) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 64548) (87808 * t + 32274) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 32274) (43904 * t + 16137) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16137) (307328 * t + 112960) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 112960) (153664 * t + 56480) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 56480) (76832 * t + 28240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 28240) (38416 * t + 14120) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 14120) (19208 * t + 7060) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 7060) (9604 * t + 3530) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3530) (4802 * t + 1765) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3035 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3035) < 8192 * t + 3035 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3035) (57344 * t + 21244) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 21244) (28672 * t + 10622) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10622) (14336 * t + 5311) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5311) (100352 * t + 37176) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 37176) (50176 * t + 18588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18588) (25088 * t + 9294) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9294) (12544 * t + 4647) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 4647) (87808 * t + 32528) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 32528) (43904 * t + 16264) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16264) (21952 * t + 8132) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8132) (10976 * t + 4066) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4066) (5488 * t + 2033) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3075 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3075) < 8192 * t + 3075 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3075) (57344 * t + 21524) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 21524) (28672 * t + 10762) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10762) (14336 * t + 5381) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5381) (100352 * t + 37668) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 37668) (50176 * t + 18834) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18834) (25088 * t + 9417) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9417) (175616 * t + 65920) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 65920) (87808 * t + 32960) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 32960) (43904 * t + 16480) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16480) (21952 * t + 8240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8240) (10976 * t + 4120) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4120) (5488 * t + 2060) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3099 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3099) < 8192 * t + 3099 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3099) (57344 * t + 21692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 21692) (28672 * t + 10846) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10846) (14336 * t + 5423) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5423) (100352 * t + 37960) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 37960) (50176 * t + 18980) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 18980) (25088 * t + 9490) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9490) (12544 * t + 4745) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 4745) (87808 * t + 33216) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 33216) (43904 * t + 16608) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16608) (21952 * t + 8304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8304) (10976 * t + 4152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4152) (5488 * t + 2076) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3139 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3139) < 8192 * t + 3139 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3139) (57344 * t + 21972) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 21972) (28672 * t + 10986) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 10986) (14336 * t + 5493) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5493) (100352 * t + 38452) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 38452) (50176 * t + 19226) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 19226) (25088 * t + 9613) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9613) (175616 * t + 67292) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 67292) (87808 * t + 33646) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 33646) (43904 * t + 16823) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 16823) (307328 * t + 117760) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 117760) (153664 * t + 58880) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 58880) (76832 * t + 29440) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 29440) (38416 * t + 14720) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 14720) (19208 * t + 7360) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 7360) (9604 * t + 3680) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3680) (4802 * t + 1840) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3211 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3211) < 8192 * t + 3211 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3211) (57344 * t + 22476) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 22476) (28672 * t + 11238) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11238) (14336 * t + 5619) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5619) (100352 * t + 39332) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 39332) (50176 * t + 19666) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 19666) (25088 * t + 9833) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9833) (175616 * t + 68832) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 68832) (87808 * t + 34416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 34416) (43904 * t + 17208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 17208) (21952 * t + 8604) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8604) (10976 * t + 4302) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4302) (5488 * t + 2151) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3219 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3219) < 8192 * t + 3219 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3219) (57344 * t + 22532) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 22532) (28672 * t + 11266) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11266) (14336 * t + 5633) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5633) (100352 * t + 39432) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 39432) (50176 * t + 19716) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 19716) (25088 * t + 9858) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 9858) (12544 * t + 4929) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 4929) (87808 * t + 34504) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 34504) (43904 * t + 17252) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 17252) (21952 * t + 8626) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8626) (10976 * t + 4313) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4313) (76832 * t + 30192) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 30192) (38416 * t + 15096) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 15096) (19208 * t + 7548) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 7548) (9604 * t + 3774) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3774) (4802 * t + 1887) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3291 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3291) < 8192 * t + 3291 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3291) (57344 * t + 23036) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 23036) (28672 * t + 11518) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11518) (14336 * t + 5759) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5759) (100352 * t + 40312) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 40312) (50176 * t + 20156) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 20156) (25088 * t + 10078) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10078) (12544 * t + 5039) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5039) (87808 * t + 35272) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 35272) (43904 * t + 17636) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 17636) (21952 * t + 8818) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8818) (10976 * t + 4409) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4409) (76832 * t + 30864) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 30864) (38416 * t + 15432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 15432) (19208 * t + 7716) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 7716) (9604 * t + 3858) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3858) (4802 * t + 1929) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3299 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3299) < 8192 * t + 3299 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3299) (57344 * t + 23092) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 23092) (28672 * t + 11546) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11546) (14336 * t + 5773) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5773) (100352 * t + 40412) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 40412) (50176 * t + 20206) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 20206) (25088 * t + 10103) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10103) (175616 * t + 70720) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 70720) (87808 * t + 35360) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 35360) (43904 * t + 17680) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 17680) (21952 * t + 8840) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8840) (10976 * t + 4420) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4420) (5488 * t + 2210) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3347 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3347) < 8192 * t + 3347 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3347) (57344 * t + 23428) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 23428) (28672 * t + 11714) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11714) (14336 * t + 5857) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5857) (100352 * t + 41000) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 41000) (50176 * t + 20500) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 20500) (25088 * t + 10250) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10250) (12544 * t + 5125) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5125) (87808 * t + 35876) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 35876) (43904 * t + 17938) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 17938) (21952 * t + 8969) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 8969) (153664 * t + 62784) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 62784) (76832 * t + 31392) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 31392) (38416 * t + 15696) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 15696) (19208 * t + 7848) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 7848) (9604 * t + 3924) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 3924) (4802 * t + 1962) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3411 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3411) < 8192 * t + 3411 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3411) (57344 * t + 23876) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 23876) (28672 * t + 11938) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11938) (14336 * t + 5969) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5969) (100352 * t + 41784) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 41784) (50176 * t + 20892) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 20892) (25088 * t + 10446) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10446) (12544 * t + 5223) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5223) (87808 * t + 36560) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 36560) (43904 * t + 18280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 18280) (21952 * t + 9140) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9140) (10976 * t + 4570) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4570) (5488 * t + 2285) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3419 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3419) < 8192 * t + 3419 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3419) (57344 * t + 23932) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 23932) (28672 * t + 11966) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 11966) (14336 * t + 5983) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 5983) (100352 * t + 41880) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 41880) (50176 * t + 20940) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 20940) (25088 * t + 10470) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10470) (12544 * t + 5235) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5235) (87808 * t + 36644) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 36644) (43904 * t + 18322) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 18322) (21952 * t + 9161) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9161) (153664 * t + 64128) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 64128) (76832 * t + 32064) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 32064) (38416 * t + 16032) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 16032) (19208 * t + 8016) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 8016) (9604 * t + 4008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4008) (4802 * t + 2004) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3435 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3435) < 8192 * t + 3435 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3435) (57344 * t + 24044) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 24044) (28672 * t + 12022) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12022) (14336 * t + 6011) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6011) (100352 * t + 42076) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 42076) (50176 * t + 21038) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 21038) (25088 * t + 10519) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10519) (175616 * t + 73632) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 73632) (87808 * t + 36816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 36816) (43904 * t + 18408) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 18408) (21952 * t + 9204) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9204) (10976 * t + 4602) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4602) (5488 * t + 2301) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3475 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3475) < 8192 * t + 3475 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3475) (57344 * t + 24324) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 24324) (28672 * t + 12162) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12162) (14336 * t + 6081) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6081) (100352 * t + 42568) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 42568) (50176 * t + 21284) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 21284) (25088 * t + 10642) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10642) (12544 * t + 5321) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5321) (87808 * t + 37248) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 37248) (43904 * t + 18624) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 18624) (21952 * t + 9312) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9312) (10976 * t + 4656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4656) (5488 * t + 2328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3547 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3547) < 8192 * t + 3547 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3547) (57344 * t + 24828) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 24828) (28672 * t + 12414) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12414) (14336 * t + 6207) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6207) (100352 * t + 43448) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 43448) (50176 * t + 21724) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 21724) (25088 * t + 10862) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10862) (12544 * t + 5431) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5431) (87808 * t + 38016) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 38016) (43904 * t + 19008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19008) (21952 * t + 9504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9504) (10976 * t + 4752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4752) (5488 * t + 2376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3587 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3587) < 8192 * t + 3587 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3587) (57344 * t + 25108) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 25108) (28672 * t + 12554) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12554) (14336 * t + 6277) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6277) (100352 * t + 43940) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 43940) (50176 * t + 21970) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 21970) (25088 * t + 10985) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 10985) (175616 * t + 76896) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 76896) (87808 * t + 38448) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 38448) (43904 * t + 19224) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19224) (21952 * t + 9612) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9612) (10976 * t + 4806) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4806) (5488 * t + 2403) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3603 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3603) < 8192 * t + 3603 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3603) (57344 * t + 25220) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 25220) (28672 * t + 12610) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12610) (14336 * t + 6305) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6305) (100352 * t + 44136) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 44136) (50176 * t + 22068) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 22068) (25088 * t + 11034) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11034) (12544 * t + 5517) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5517) (87808 * t + 38620) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 38620) (43904 * t + 19310) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19310) (21952 * t + 9655) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9655) (153664 * t + 67584) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 67584) (76832 * t + 33792) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 33792) (38416 * t + 16896) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 16896) (19208 * t + 8448) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 8448) (9604 * t + 4224) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4224) (4802 * t + 2112) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3611 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3611) < 8192 * t + 3611 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3611) (57344 * t + 25276) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 25276) (28672 * t + 12638) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12638) (14336 * t + 6319) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6319) (100352 * t + 44232) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 44232) (50176 * t + 22116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 22116) (25088 * t + 11058) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11058) (12544 * t + 5529) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5529) (87808 * t + 38704) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 38704) (43904 * t + 19352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19352) (21952 * t + 9676) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9676) (10976 * t + 4838) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4838) (5488 * t + 2419) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3675 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3675) < 8192 * t + 3675 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3675) (57344 * t + 25724) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 25724) (28672 * t + 12862) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 12862) (14336 * t + 6431) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6431) (100352 * t + 45016) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 45016) (50176 * t + 22508) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 22508) (25088 * t + 11254) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11254) (12544 * t + 5627) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5627) (87808 * t + 39388) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 39388) (43904 * t + 19694) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19694) (21952 * t + 9847) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9847) (153664 * t + 68928) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 68928) (76832 * t + 34464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 34464) (38416 * t + 17232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 17232) (19208 * t + 8616) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 8616) (9604 * t + 4308) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4308) (4802 * t + 2154) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3723 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3723) < 8192 * t + 3723 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3723) (57344 * t + 26060) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 26060) (28672 * t + 13030) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13030) (14336 * t + 6515) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6515) (100352 * t + 45604) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 45604) (50176 * t + 22802) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 22802) (25088 * t + 11401) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11401) (175616 * t + 79808) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 79808) (87808 * t + 39904) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 39904) (43904 * t + 19952) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19952) (21952 * t + 9976) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9976) (10976 * t + 4988) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4988) (5488 * t + 2494) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3731 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3731) < 8192 * t + 3731 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3731) (57344 * t + 26116) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 26116) (28672 * t + 13058) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13058) (14336 * t + 6529) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6529) (100352 * t + 45704) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 45704) (50176 * t + 22852) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 22852) (25088 * t + 11426) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11426) (12544 * t + 5713) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5713) (87808 * t + 39992) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 39992) (43904 * t + 19996) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 19996) (21952 * t + 9998) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 9998) (10976 * t + 4999) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 4999) (76832 * t + 34992) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 34992) (38416 * t + 17496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 17496) (19208 * t + 8748) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 8748) (9604 * t + 4374) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4374) (4802 * t + 2187) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3803 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3803) < 8192 * t + 3803 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3803) (57344 * t + 26620) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 26620) (28672 * t + 13310) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13310) (14336 * t + 6655) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6655) (100352 * t + 46584) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 46584) (50176 * t + 23292) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 23292) (25088 * t + 11646) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11646) (12544 * t + 5823) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 5823) (87808 * t + 40760) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 40760) (43904 * t + 20380) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 20380) (21952 * t + 10190) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10190) (10976 * t + 5095) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5095) (76832 * t + 35664) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 35664) (38416 * t + 17832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 17832) (19208 * t + 8916) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 8916) (9604 * t + 4458) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4458) (4802 * t + 2229) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3811 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3811) < 8192 * t + 3811 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3811) (57344 * t + 26676) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 26676) (28672 * t + 13338) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13338) (14336 * t + 6669) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6669) (100352 * t + 46684) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 46684) (50176 * t + 23342) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 23342) (25088 * t + 11671) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11671) (175616 * t + 81696) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 81696) (87808 * t + 40848) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 40848) (43904 * t + 20424) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 20424) (21952 * t + 10212) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10212) (10976 * t + 5106) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5106) (5488 * t + 2553) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3883 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3883) < 8192 * t + 3883 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3883) (57344 * t + 27180) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 27180) (28672 * t + 13590) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13590) (14336 * t + 6795) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6795) (100352 * t + 47564) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 47564) (50176 * t + 23782) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 23782) (25088 * t + 11891) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 11891) (175616 * t + 83236) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 83236) (87808 * t + 41618) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 41618) (43904 * t + 20809) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 20809) (307328 * t + 145664) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 145664) (153664 * t + 72832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 72832) (76832 * t + 36416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 36416) (38416 * t + 18208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 18208) (19208 * t + 9104) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 9104) (9604 * t + 4552) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4552) (4802 * t + 2276) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3923 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3923) < 8192 * t + 3923 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3923) (57344 * t + 27460) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 27460) (28672 * t + 13730) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13730) (14336 * t + 6865) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6865) (100352 * t + 48056) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 48056) (50176 * t + 24028) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24028) (25088 * t + 12014) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12014) (12544 * t + 6007) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6007) (87808 * t + 42048) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 42048) (43904 * t + 21024) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21024) (21952 * t + 10512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10512) (10976 * t + 5256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5256) (5488 * t + 2628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3947 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3947) < 8192 * t + 3947 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3947) (57344 * t + 27628) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 27628) (28672 * t + 13814) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13814) (14336 * t + 6907) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6907) (100352 * t + 48348) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 48348) (50176 * t + 24174) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24174) (25088 * t + 12087) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12087) (175616 * t + 84608) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 84608) (87808 * t + 42304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 42304) (43904 * t + 21152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21152) (21952 * t + 10576) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10576) (10976 * t + 5288) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5288) (5488 * t + 2644) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_3987 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 3987) < 8192 * t + 3987 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 3987) (57344 * t + 27908) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 27908) (28672 * t + 13954) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 13954) (14336 * t + 6977) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 6977) (100352 * t + 48840) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 48840) (50176 * t + 24420) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24420) (25088 * t + 12210) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12210) (12544 * t + 6105) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6105) (87808 * t + 42736) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 42736) (43904 * t + 21368) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21368) (21952 * t + 10684) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10684) (10976 * t + 5342) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5342) (5488 * t + 2671) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4011 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4011) < 8192 * t + 4011 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4011) (57344 * t + 28076) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 28076) (28672 * t + 14038) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14038) (14336 * t + 7019) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7019) (100352 * t + 49132) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 49132) (50176 * t + 24566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24566) (25088 * t + 12283) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12283) (175616 * t + 85980) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 85980) (87808 * t + 42990) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 42990) (43904 * t + 21495) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21495) (307328 * t + 150464) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 150464) (153664 * t + 75232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 75232) (76832 * t + 37616) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 37616) (38416 * t + 18808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 18808) (19208 * t + 9404) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 9404) (9604 * t + 4702) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4702) (4802 * t + 2351) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4059 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4059) < 8192 * t + 4059 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4059) (57344 * t + 28412) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 28412) (28672 * t + 14206) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14206) (14336 * t + 7103) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7103) (100352 * t + 49720) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 49720) (50176 * t + 24860) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24860) (25088 * t + 12430) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12430) (12544 * t + 6215) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6215) (87808 * t + 43504) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 43504) (43904 * t + 21752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21752) (21952 * t + 10876) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10876) (10976 * t + 5438) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5438) (5488 * t + 2719) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4067 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4067) < 8192 * t + 4067 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4067) (57344 * t + 28468) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 28468) (28672 * t + 14234) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14234) (14336 * t + 7117) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7117) (100352 * t + 49820) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 49820) (50176 * t + 24910) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 24910) (25088 * t + 12455) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12455) (175616 * t + 87184) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 87184) (87808 * t + 43592) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 43592) (43904 * t + 21796) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21796) (21952 * t + 10898) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10898) (10976 * t + 5449) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5449) (76832 * t + 38144) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 38144) (38416 * t + 19072) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 19072) (19208 * t + 9536) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 9536) (9604 * t + 4768) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4768) (4802 * t + 2384) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4099 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4099) < 8192 * t + 4099 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4099) (57344 * t + 28692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 28692) (28672 * t + 14346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14346) (14336 * t + 7173) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7173) (100352 * t + 50212) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 50212) (50176 * t + 25106) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 25106) (25088 * t + 12553) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12553) (175616 * t + 87872) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 87872) (87808 * t + 43936) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 43936) (43904 * t + 21968) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 21968) (21952 * t + 10984) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 10984) (10976 * t + 5492) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5492) (5488 * t + 2746) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4123 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4123) < 8192 * t + 4123 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4123) (57344 * t + 28860) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 28860) (28672 * t + 14430) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14430) (14336 * t + 7215) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7215) (100352 * t + 50504) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 50504) (50176 * t + 25252) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 25252) (25088 * t + 12626) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12626) (12544 * t + 6313) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6313) (87808 * t + 44192) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 44192) (43904 * t + 22096) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 22096) (21952 * t + 11048) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11048) (10976 * t + 5524) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5524) (5488 * t + 2762) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4195 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4195) < 8192 * t + 4195 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4195) (57344 * t + 29364) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 29364) (28672 * t + 14682) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14682) (14336 * t + 7341) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7341) (100352 * t + 51388) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 51388) (50176 * t + 25694) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 25694) (25088 * t + 12847) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12847) (175616 * t + 89928) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 89928) (87808 * t + 44964) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 44964) (43904 * t + 22482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 22482) (21952 * t + 11241) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11241) (153664 * t + 78688) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 78688) (76832 * t + 39344) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 39344) (38416 * t + 19672) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 19672) (19208 * t + 9836) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 9836) (9604 * t + 4918) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 4918) (4802 * t + 2459) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4235 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4235) < 8192 * t + 4235 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4235) (57344 * t + 29644) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 29644) (28672 * t + 14822) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 14822) (14336 * t + 7411) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7411) (100352 * t + 51876) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 51876) (50176 * t + 25938) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 25938) (25088 * t + 12969) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 12969) (175616 * t + 90784) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 90784) (87808 * t + 45392) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 45392) (43904 * t + 22696) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 22696) (21952 * t + 11348) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11348) (10976 * t + 5674) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5674) (5488 * t + 2837) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4323 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4323) < 8192 * t + 4323 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4323) (57344 * t + 30260) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 30260) (28672 * t + 15130) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15130) (14336 * t + 7565) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7565) (100352 * t + 52956) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 52956) (50176 * t + 26478) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 26478) (25088 * t + 13239) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13239) (175616 * t + 92672) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 92672) (87808 * t + 46336) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 46336) (43904 * t + 23168) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 23168) (21952 * t + 11584) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11584) (10976 * t + 5792) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5792) (5488 * t + 2896) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4435 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4435) < 8192 * t + 4435 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4435) (57344 * t + 31044) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 31044) (28672 * t + 15522) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15522) (14336 * t + 7761) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7761) (100352 * t + 54328) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 54328) (50176 * t + 27164) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 27164) (25088 * t + 13582) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13582) (12544 * t + 6791) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6791) (87808 * t + 47536) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 47536) (43904 * t + 23768) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 23768) (21952 * t + 11884) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11884) (10976 * t + 5942) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5942) (5488 * t + 2971) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4451 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4451) < 8192 * t + 4451 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4451) (57344 * t + 31156) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 31156) (28672 * t + 15578) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15578) (14336 * t + 7789) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7789) (100352 * t + 54524) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 54524) (50176 * t + 27262) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 27262) (25088 * t + 13631) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13631) (175616 * t + 95416) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 95416) (87808 * t + 47708) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 47708) (43904 * t + 23854) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 23854) (21952 * t + 11927) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11927) (153664 * t + 83488) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 83488) (76832 * t + 41744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 41744) (38416 * t + 20872) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 20872) (19208 * t + 10436) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 10436) (9604 * t + 5218) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5218) (4802 * t + 2609) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4459 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4459) < 8192 * t + 4459 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4459) (57344 * t + 31212) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 31212) (28672 * t + 15606) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15606) (14336 * t + 7803) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7803) (100352 * t + 54620) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 54620) (50176 * t + 27310) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 27310) (25088 * t + 13655) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13655) (175616 * t + 95584) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 95584) (87808 * t + 47792) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 47792) (43904 * t + 23896) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 23896) (21952 * t + 11948) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 11948) (10976 * t + 5974) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 5974) (5488 * t + 2987) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4499 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4499) < 8192 * t + 4499 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4499) (57344 * t + 31492) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 31492) (28672 * t + 15746) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15746) (14336 * t + 7873) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7873) (100352 * t + 55112) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 55112) (50176 * t + 27556) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 27556) (25088 * t + 13778) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13778) (12544 * t + 6889) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6889) (87808 * t + 48224) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 48224) (43904 * t + 24112) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 24112) (21952 * t + 12056) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12056) (10976 * t + 6028) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6028) (5488 * t + 3014) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4571 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4571) < 8192 * t + 4571 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4571) (57344 * t + 31996) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 31996) (28672 * t + 15998) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 15998) (14336 * t + 7999) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 7999) (100352 * t + 55992) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 55992) (50176 * t + 27996) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 27996) (25088 * t + 13998) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 13998) (12544 * t + 6999) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 6999) (87808 * t + 48992) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 48992) (43904 * t + 24496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 24496) (21952 * t + 12248) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12248) (10976 * t + 6124) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6124) (5488 * t + 3062) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4579 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4579) < 8192 * t + 4579 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4579) (57344 * t + 32052) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 32052) (28672 * t + 16026) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16026) (14336 * t + 8013) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8013) (100352 * t + 56092) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 56092) (50176 * t + 28046) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 28046) (25088 * t + 14023) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14023) (175616 * t + 98160) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 98160) (87808 * t + 49080) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 49080) (43904 * t + 24540) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 24540) (21952 * t + 12270) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12270) (10976 * t + 6135) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6135) (76832 * t + 42944) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 42944) (38416 * t + 21472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 21472) (19208 * t + 10736) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 10736) (9604 * t + 5368) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5368) (4802 * t + 2684) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4611 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4611) < 8192 * t + 4611 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4611) (57344 * t + 32276) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 32276) (28672 * t + 16138) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16138) (14336 * t + 8069) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8069) (100352 * t + 56484) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 56484) (50176 * t + 28242) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 28242) (25088 * t + 14121) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14121) (175616 * t + 98848) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 98848) (87808 * t + 49424) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 49424) (43904 * t + 24712) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 24712) (21952 * t + 12356) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12356) (10976 * t + 6178) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6178) (5488 * t + 3089) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4635 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4635) < 8192 * t + 4635 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4635) (57344 * t + 32444) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 32444) (28672 * t + 16222) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16222) (14336 * t + 8111) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8111) (100352 * t + 56776) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 56776) (50176 * t + 28388) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 28388) (25088 * t + 14194) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14194) (12544 * t + 7097) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7097) (87808 * t + 49680) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 49680) (43904 * t + 24840) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 24840) (21952 * t + 12420) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12420) (10976 * t + 6210) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6210) (5488 * t + 3105) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4683 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4683) < 8192 * t + 4683 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4683) (57344 * t + 32780) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 32780) (28672 * t + 16390) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16390) (14336 * t + 8195) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8195) (100352 * t + 57364) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 57364) (50176 * t + 28682) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 28682) (25088 * t + 14341) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14341) (175616 * t + 100388) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 100388) (87808 * t + 50194) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 50194) (43904 * t + 25097) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 25097) (307328 * t + 175680) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 175680) (153664 * t + 87840) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 87840) (76832 * t + 43920) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 43920) (38416 * t + 21960) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 21960) (19208 * t + 10980) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 10980) (9604 * t + 5490) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5490) (4802 * t + 2745) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4747 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4747) < 8192 * t + 4747 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4747) (57344 * t + 33228) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 33228) (28672 * t + 16614) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16614) (14336 * t + 8307) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8307) (100352 * t + 58148) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 58148) (50176 * t + 29074) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 29074) (25088 * t + 14537) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14537) (175616 * t + 101760) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 101760) (87808 * t + 50880) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 50880) (43904 * t + 25440) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 25440) (21952 * t + 12720) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12720) (10976 * t + 6360) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6360) (5488 * t + 3180) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4811 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4811) < 8192 * t + 4811 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4811) (57344 * t + 33676) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 33676) (28672 * t + 16838) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16838) (14336 * t + 8419) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8419) (100352 * t + 58932) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 58932) (50176 * t + 29466) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 29466) (25088 * t + 14733) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14733) (175616 * t + 103132) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 103132) (87808 * t + 51566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 51566) (43904 * t + 25783) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 25783) (307328 * t + 180480) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 180480) (153664 * t + 90240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 90240) (76832 * t + 45120) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 45120) (38416 * t + 22560) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 22560) (19208 * t + 11280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 11280) (9604 * t + 5640) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5640) (4802 * t + 2820) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4835 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4835) < 8192 * t + 4835 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4835) (57344 * t + 33844) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 33844) (28672 * t + 16922) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 16922) (14336 * t + 8461) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8461) (100352 * t + 59228) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 59228) (50176 * t + 29614) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 29614) (25088 * t + 14807) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14807) (175616 * t + 103648) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 103648) (87808 * t + 51824) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 51824) (43904 * t + 25912) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 25912) (21952 * t + 12956) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 12956) (10976 * t + 6478) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6478) (5488 * t + 3239) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4867 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4867) < 8192 * t + 4867 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4867) (57344 * t + 34068) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 34068) (28672 * t + 17034) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17034) (14336 * t + 8517) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8517) (100352 * t + 59620) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 59620) (50176 * t + 29810) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 29810) (25088 * t + 14905) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14905) (175616 * t + 104336) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 104336) (87808 * t + 52168) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 52168) (43904 * t + 26084) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26084) (21952 * t + 13042) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13042) (10976 * t + 6521) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6521) (76832 * t + 45648) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 45648) (38416 * t + 22824) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 22824) (19208 * t + 11412) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 11412) (9604 * t + 5706) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5706) (4802 * t + 2853) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4891 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4891) < 8192 * t + 4891 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4891) (57344 * t + 34236) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 34236) (28672 * t + 17118) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17118) (14336 * t + 8559) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8559) (100352 * t + 59912) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 59912) (50176 * t + 29956) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 29956) (25088 * t + 14978) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 14978) (12544 * t + 7489) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7489) (87808 * t + 52424) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 52424) (43904 * t + 26212) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26212) (21952 * t + 13106) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13106) (10976 * t + 6553) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6553) (76832 * t + 45872) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 45872) (38416 * t + 22936) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 22936) (19208 * t + 11468) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 11468) (9604 * t + 5734) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5734) (4802 * t + 2867) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4947 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4947) < 8192 * t + 4947 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4947) (57344 * t + 34628) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 34628) (28672 * t + 17314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17314) (14336 * t + 8657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8657) (100352 * t + 60600) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 60600) (50176 * t + 30300) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 30300) (25088 * t + 15150) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15150) (12544 * t + 7575) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7575) (87808 * t + 53024) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 53024) (43904 * t + 26512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26512) (21952 * t + 13256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13256) (10976 * t + 6628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6628) (5488 * t + 3314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4971 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4971) < 8192 * t + 4971 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4971) (57344 * t + 34796) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 34796) (28672 * t + 17398) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17398) (14336 * t + 8699) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8699) (100352 * t + 60892) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 60892) (50176 * t + 30446) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 30446) (25088 * t + 15223) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15223) (175616 * t + 106560) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 106560) (87808 * t + 53280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 53280) (43904 * t + 26640) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26640) (21952 * t + 13320) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13320) (10976 * t + 6660) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6660) (5488 * t + 3330) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_4995 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 4995) < 8192 * t + 4995 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 4995) (57344 * t + 34964) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 34964) (28672 * t + 17482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17482) (14336 * t + 8741) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8741) (100352 * t + 61188) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 61188) (50176 * t + 30594) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 30594) (25088 * t + 15297) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15297) (175616 * t + 107080) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 107080) (87808 * t + 53540) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 53540) (43904 * t + 26770) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26770) (21952 * t + 13385) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13385) (153664 * t + 93696) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 93696) (76832 * t + 46848) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 46848) (38416 * t + 23424) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 23424) (19208 * t + 11712) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 11712) (9604 * t + 5856) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5856) (4802 * t + 2928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5011 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5011) < 8192 * t + 5011 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5011) (57344 * t + 35076) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 35076) (28672 * t + 17538) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17538) (14336 * t + 8769) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8769) (100352 * t + 61384) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 61384) (50176 * t + 30692) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 30692) (25088 * t + 15346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15346) (12544 * t + 7673) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7673) (87808 * t + 53712) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 53712) (43904 * t + 26856) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26856) (21952 * t + 13428) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13428) (10976 * t + 6714) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6714) (5488 * t + 3357) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5019 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5019) < 8192 * t + 5019 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5019) (57344 * t + 35132) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 35132) (28672 * t + 17566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17566) (14336 * t + 8783) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8783) (100352 * t + 61480) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 61480) (50176 * t + 30740) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 30740) (25088 * t + 15370) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15370) (12544 * t + 7685) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7685) (87808 * t + 53796) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 53796) (43904 * t + 26898) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 26898) (21952 * t + 13449) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13449) (153664 * t + 94144) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 94144) (76832 * t + 47072) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 47072) (38416 * t + 23536) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 23536) (19208 * t + 11768) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 11768) (9604 * t + 5884) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 5884) (4802 * t + 2942) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5083 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5083) < 8192 * t + 5083 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5083) (57344 * t + 35580) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 35580) (28672 * t + 17790) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17790) (14336 * t + 8895) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8895) (100352 * t + 62264) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 62264) (50176 * t + 31132) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 31132) (25088 * t + 15566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15566) (12544 * t + 7783) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7783) (87808 * t + 54480) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 54480) (43904 * t + 27240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 27240) (21952 * t + 13620) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13620) (10976 * t + 6810) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6810) (5488 * t + 3405) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5123 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5123) < 8192 * t + 5123 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5123) (57344 * t + 35860) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 35860) (28672 * t + 17930) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 17930) (14336 * t + 8965) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 8965) (100352 * t + 62756) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 62756) (50176 * t + 31378) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 31378) (25088 * t + 15689) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15689) (175616 * t + 109824) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 109824) (87808 * t + 54912) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 54912) (43904 * t + 27456) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 27456) (21952 * t + 13728) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13728) (10976 * t + 6864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6864) (5488 * t + 3432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5147 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5147) < 8192 * t + 5147 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5147) (57344 * t + 36028) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 36028) (28672 * t + 18014) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18014) (14336 * t + 9007) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9007) (100352 * t + 63048) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 63048) (50176 * t + 31524) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 31524) (25088 * t + 15762) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 15762) (12544 * t + 7881) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 7881) (87808 * t + 55168) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 55168) (43904 * t + 27584) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 27584) (21952 * t + 13792) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 13792) (10976 * t + 6896) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 6896) (5488 * t + 3448) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5251 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5251) < 8192 * t + 5251 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5251) (57344 * t + 36756) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 36756) (28672 * t + 18378) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18378) (14336 * t + 9189) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9189) (100352 * t + 64324) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 64324) (50176 * t + 32162) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 32162) (25088 * t + 16081) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16081) (175616 * t + 112568) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 112568) (87808 * t + 56284) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 56284) (43904 * t + 28142) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28142) (21952 * t + 14071) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14071) (153664 * t + 98496) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 98496) (76832 * t + 49248) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 49248) (38416 * t + 24624) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 24624) (19208 * t + 12312) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 12312) (9604 * t + 6156) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6156) (4802 * t + 3078) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5259 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5259) < 8192 * t + 5259 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5259) (57344 * t + 36812) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 36812) (28672 * t + 18406) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18406) (14336 * t + 9203) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9203) (100352 * t + 64420) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 64420) (50176 * t + 32210) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 32210) (25088 * t + 16105) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16105) (175616 * t + 112736) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 112736) (87808 * t + 56368) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 56368) (43904 * t + 28184) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28184) (21952 * t + 14092) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14092) (10976 * t + 7046) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7046) (5488 * t + 3523) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5275 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5275) < 8192 * t + 5275 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5275) (57344 * t + 36924) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 36924) (28672 * t + 18462) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18462) (14336 * t + 9231) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9231) (100352 * t + 64616) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 64616) (50176 * t + 32308) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 32308) (25088 * t + 16154) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16154) (12544 * t + 8077) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8077) (87808 * t + 56540) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 56540) (43904 * t + 28270) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28270) (21952 * t + 14135) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14135) (153664 * t + 98944) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 98944) (76832 * t + 49472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 49472) (38416 * t + 24736) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 24736) (19208 * t + 12368) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 12368) (9604 * t + 6184) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6184) (4802 * t + 3092) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5347 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5347) < 8192 * t + 5347 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5347) (57344 * t + 37428) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 37428) (28672 * t + 18714) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18714) (14336 * t + 9357) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9357) (100352 * t + 65500) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 65500) (50176 * t + 32750) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 32750) (25088 * t + 16375) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16375) (175616 * t + 114624) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 114624) (87808 * t + 57312) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 57312) (43904 * t + 28656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28656) (21952 * t + 14328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14328) (10976 * t + 7164) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7164) (5488 * t + 3582) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5379 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5379) < 8192 * t + 5379 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5379) (57344 * t + 37652) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 37652) (28672 * t + 18826) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18826) (14336 * t + 9413) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9413) (100352 * t + 65892) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 65892) (50176 * t + 32946) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 32946) (25088 * t + 16473) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16473) (175616 * t + 115312) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 115312) (87808 * t + 57656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 57656) (43904 * t + 28828) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28828) (21952 * t + 14414) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14414) (10976 * t + 7207) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7207) (76832 * t + 50448) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 50448) (38416 * t + 25224) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 25224) (19208 * t + 12612) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 12612) (9604 * t + 6306) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6306) (4802 * t + 3153) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5403 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5403) < 8192 * t + 5403 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5403) (57344 * t + 37820) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 37820) (28672 * t + 18910) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 18910) (14336 * t + 9455) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9455) (100352 * t + 66184) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 66184) (50176 * t + 33092) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 33092) (25088 * t + 16546) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16546) (12544 * t + 8273) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8273) (87808 * t + 57912) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 57912) (43904 * t + 28956) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 28956) (21952 * t + 14478) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14478) (10976 * t + 7239) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7239) (76832 * t + 50672) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 50672) (38416 * t + 25336) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 25336) (19208 * t + 12668) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 12668) (9604 * t + 6334) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6334) (4802 * t + 3167) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5459 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5459) < 8192 * t + 5459 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5459) (57344 * t + 38212) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 38212) (28672 * t + 19106) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19106) (14336 * t + 9553) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9553) (100352 * t + 66872) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 66872) (50176 * t + 33436) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 33436) (25088 * t + 16718) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16718) (12544 * t + 8359) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8359) (87808 * t + 58512) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 58512) (43904 * t + 29256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 29256) (21952 * t + 14628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14628) (10976 * t + 7314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7314) (5488 * t + 3657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5483 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5483) < 8192 * t + 5483 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5483) (57344 * t + 38380) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 38380) (28672 * t + 19190) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19190) (14336 * t + 9595) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9595) (100352 * t + 67164) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 67164) (50176 * t + 33582) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 33582) (25088 * t + 16791) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16791) (175616 * t + 117536) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 117536) (87808 * t + 58768) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 58768) (43904 * t + 29384) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 29384) (21952 * t + 14692) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14692) (10976 * t + 7346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7346) (5488 * t + 3673) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5523 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5523) < 8192 * t + 5523 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5523) (57344 * t + 38660) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 38660) (28672 * t + 19330) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19330) (14336 * t + 9665) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9665) (100352 * t + 67656) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 67656) (50176 * t + 33828) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 33828) (25088 * t + 16914) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 16914) (12544 * t + 8457) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8457) (87808 * t + 59200) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 59200) (43904 * t + 29600) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 29600) (21952 * t + 14800) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14800) (10976 * t + 7400) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7400) (5488 * t + 3700) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5595 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5595) < 8192 * t + 5595 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5595) (57344 * t + 39164) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 39164) (28672 * t + 19582) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19582) (14336 * t + 9791) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9791) (100352 * t + 68536) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 68536) (50176 * t + 34268) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 34268) (25088 * t + 17134) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17134) (12544 * t + 8567) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8567) (87808 * t + 59968) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 59968) (43904 * t + 29984) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 29984) (21952 * t + 14992) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 14992) (10976 * t + 7496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7496) (5488 * t + 3748) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5635 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5635) < 8192 * t + 5635 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5635) (57344 * t + 39444) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 39444) (28672 * t + 19722) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19722) (14336 * t + 9861) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9861) (100352 * t + 69028) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 69028) (50176 * t + 34514) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 34514) (25088 * t + 17257) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17257) (175616 * t + 120800) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 120800) (87808 * t + 60400) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 60400) (43904 * t + 30200) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 30200) (21952 * t + 15100) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15100) (10976 * t + 7550) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7550) (5488 * t + 3775) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5659 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5659) < 8192 * t + 5659 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5659) (57344 * t + 39612) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 39612) (28672 * t + 19806) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 19806) (14336 * t + 9903) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 9903) (100352 * t + 69320) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 69320) (50176 * t + 34660) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 34660) (25088 * t + 17330) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17330) (12544 * t + 8665) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8665) (87808 * t + 60656) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 60656) (43904 * t + 30328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 30328) (21952 * t + 15164) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15164) (10976 * t + 7582) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7582) (5488 * t + 3791) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5715 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5715) < 8192 * t + 5715 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5715) (57344 * t + 40004) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 40004) (28672 * t + 20002) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20002) (14336 * t + 10001) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10001) (100352 * t + 70008) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 70008) (50176 * t + 35004) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35004) (25088 * t + 17502) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17502) (12544 * t + 8751) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8751) (87808 * t + 61256) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 61256) (43904 * t + 30628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 30628) (21952 * t + 15314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15314) (10976 * t + 7657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7657) (76832 * t + 53600) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 53600) (38416 * t + 26800) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 26800) (19208 * t + 13400) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 13400) (9604 * t + 6700) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6700) (4802 * t + 3350) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5739 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5739) < 8192 * t + 5739 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5739) (57344 * t + 40172) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 40172) (28672 * t + 20086) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20086) (14336 * t + 10043) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10043) (100352 * t + 70300) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 70300) (50176 * t + 35150) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35150) (25088 * t + 17575) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17575) (175616 * t + 123024) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 123024) (87808 * t + 61512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 61512) (43904 * t + 30756) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 30756) (21952 * t + 15378) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15378) (10976 * t + 7689) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7689) (76832 * t + 53824) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 53824) (38416 * t + 26912) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 26912) (19208 * t + 13456) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 13456) (9604 * t + 6728) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6728) (4802 * t + 3364) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5771 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5771) < 8192 * t + 5771 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5771) (57344 * t + 40396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 40396) (28672 * t + 20198) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20198) (14336 * t + 10099) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10099) (100352 * t + 70692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 70692) (50176 * t + 35346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35346) (25088 * t + 17673) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17673) (175616 * t + 123712) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 123712) (87808 * t + 61856) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 61856) (43904 * t + 30928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 30928) (21952 * t + 15464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15464) (10976 * t + 7732) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7732) (5488 * t + 3866) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5843 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5843) < 8192 * t + 5843 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5843) (57344 * t + 40900) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 40900) (28672 * t + 20450) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20450) (14336 * t + 10225) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10225) (100352 * t + 71576) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 71576) (50176 * t + 35788) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35788) (25088 * t + 17894) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17894) (12544 * t + 8947) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 8947) (87808 * t + 62628) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 62628) (43904 * t + 31314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 31314) (21952 * t + 15657) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15657) (153664 * t + 109600) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 109600) (76832 * t + 54800) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 54800) (38416 * t + 27400) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 27400) (19208 * t + 13700) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 13700) (9604 * t + 6850) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6850) (4802 * t + 3425) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5859 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5859) < 8192 * t + 5859 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5859) (57344 * t + 41012) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 41012) (28672 * t + 20506) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20506) (14336 * t + 10253) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10253) (100352 * t + 71772) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 71772) (50176 * t + 35886) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35886) (25088 * t + 17943) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17943) (175616 * t + 125600) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 125600) (87808 * t + 62800) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 62800) (43904 * t + 31400) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 31400) (21952 * t + 15700) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15700) (10976 * t + 7850) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 7850) (5488 * t + 3925) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5867 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5867) < 8192 * t + 5867 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5867) (57344 * t + 41068) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 41068) (28672 * t + 20534) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20534) (14336 * t + 10267) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10267) (100352 * t + 71868) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 71868) (50176 * t + 35934) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 35934) (25088 * t + 17967) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 17967) (175616 * t + 125768) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 125768) (87808 * t + 62884) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 62884) (43904 * t + 31442) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 31442) (21952 * t + 15721) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 15721) (153664 * t + 110048) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 110048) (76832 * t + 55024) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 55024) (38416 * t + 27512) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 27512) (19208 * t + 13756) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 13756) (9604 * t + 6878) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 6878) (4802 * t + 3439) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5971 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5971) < 8192 * t + 5971 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5971) (57344 * t + 41796) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 41796) (28672 * t + 20898) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20898) (14336 * t + 10449) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10449) (100352 * t + 73144) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 73144) (50176 * t + 36572) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 36572) (25088 * t + 18286) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18286) (12544 * t + 9143) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9143) (87808 * t + 64000) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 64000) (43904 * t + 32000) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32000) (21952 * t + 16000) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16000) (10976 * t + 8000) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8000) (5488 * t + 4000) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_5995 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 5995) < 8192 * t + 5995 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 5995) (57344 * t + 41964) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 41964) (28672 * t + 20982) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 20982) (14336 * t + 10491) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10491) (100352 * t + 73436) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 73436) (50176 * t + 36718) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 36718) (25088 * t + 18359) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18359) (175616 * t + 128512) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 128512) (87808 * t + 64256) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 64256) (43904 * t + 32128) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32128) (21952 * t + 16064) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16064) (10976 * t + 8032) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8032) (5488 * t + 4016) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6035 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6035) < 8192 * t + 6035 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6035) (57344 * t + 42244) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 42244) (28672 * t + 21122) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21122) (14336 * t + 10561) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10561) (100352 * t + 73928) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 73928) (50176 * t + 36964) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 36964) (25088 * t + 18482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18482) (12544 * t + 9241) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9241) (87808 * t + 64688) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 64688) (43904 * t + 32344) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32344) (21952 * t + 16172) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16172) (10976 * t + 8086) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8086) (5488 * t + 4043) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6099 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6099) < 8192 * t + 6099 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6099) (57344 * t + 42692) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 42692) (28672 * t + 21346) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21346) (14336 * t + 10673) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10673) (100352 * t + 74712) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 74712) (50176 * t + 37356) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 37356) (25088 * t + 18678) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18678) (12544 * t + 9339) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9339) (87808 * t + 65372) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 65372) (43904 * t + 32686) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32686) (21952 * t + 16343) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16343) (153664 * t + 114400) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 114400) (76832 * t + 57200) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 57200) (38416 * t + 28600) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 28600) (19208 * t + 14300) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 14300) (9604 * t + 7150) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7150) (4802 * t + 3575) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6107 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6107) < 8192 * t + 6107 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6107) (57344 * t + 42748) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 42748) (28672 * t + 21374) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21374) (14336 * t + 10687) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10687) (100352 * t + 74808) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 74808) (50176 * t + 37404) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 37404) (25088 * t + 18702) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18702) (12544 * t + 9351) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9351) (87808 * t + 65456) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 65456) (43904 * t + 32728) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32728) (21952 * t + 16364) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16364) (10976 * t + 8182) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8182) (5488 * t + 4091) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6123 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6123) < 8192 * t + 6123 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6123) (57344 * t + 42860) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 42860) (28672 * t + 21430) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21430) (14336 * t + 10715) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10715) (100352 * t + 75004) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 75004) (50176 * t + 37502) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 37502) (25088 * t + 18751) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18751) (175616 * t + 131256) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 131256) (87808 * t + 65628) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 65628) (43904 * t + 32814) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32814) (21952 * t + 16407) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16407) (153664 * t + 114848) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 114848) (76832 * t + 57424) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 57424) (38416 * t + 28712) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 28712) (19208 * t + 14356) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 14356) (9604 * t + 7178) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7178) (4802 * t + 3589) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6147 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6147) < 8192 * t + 6147 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6147) (57344 * t + 43028) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 43028) (28672 * t + 21514) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21514) (14336 * t + 10757) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10757) (100352 * t + 75300) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 75300) (50176 * t + 37650) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 37650) (25088 * t + 18825) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18825) (175616 * t + 131776) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 131776) (87808 * t + 65888) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 65888) (43904 * t + 32944) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 32944) (21952 * t + 16472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16472) (10976 * t + 8236) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8236) (5488 * t + 4118) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6171 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6171) < 8192 * t + 6171 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6171) (57344 * t + 43196) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 43196) (28672 * t + 21598) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21598) (14336 * t + 10799) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10799) (100352 * t + 75592) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 75592) (50176 * t + 37796) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 37796) (25088 * t + 18898) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 18898) (12544 * t + 9449) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9449) (87808 * t + 66144) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 66144) (43904 * t + 33072) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 33072) (21952 * t + 16536) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16536) (10976 * t + 8268) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8268) (5488 * t + 4134) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6227 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6227) < 8192 * t + 6227 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6227) (57344 * t + 43588) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 43588) (28672 * t + 21794) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21794) (14336 * t + 10897) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10897) (100352 * t + 76280) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 76280) (50176 * t + 38140) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 38140) (25088 * t + 19070) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19070) (12544 * t + 9535) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9535) (87808 * t + 66744) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 66744) (43904 * t + 33372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 33372) (21952 * t + 16686) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16686) (10976 * t + 8343) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8343) (76832 * t + 58400) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 58400) (38416 * t + 29200) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 29200) (19208 * t + 14600) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 14600) (9604 * t + 7300) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7300) (4802 * t + 3650) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6251 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6251) < 8192 * t + 6251 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6251) (57344 * t + 43756) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 43756) (28672 * t + 21878) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21878) (14336 * t + 10939) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10939) (100352 * t + 76572) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 76572) (50176 * t + 38286) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 38286) (25088 * t + 19143) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19143) (175616 * t + 134000) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 134000) (87808 * t + 67000) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 67000) (43904 * t + 33500) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 33500) (21952 * t + 16750) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16750) (10976 * t + 8375) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8375) (76832 * t + 58624) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 58624) (38416 * t + 29312) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 29312) (19208 * t + 14656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 14656) (9604 * t + 7328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7328) (4802 * t + 3664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6283 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6283) < 8192 * t + 6283 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6283) (57344 * t + 43980) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 43980) (28672 * t + 21990) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 21990) (14336 * t + 10995) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 10995) (100352 * t + 76964) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 76964) (50176 * t + 38482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 38482) (25088 * t + 19241) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19241) (175616 * t + 134688) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 134688) (87808 * t + 67344) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 67344) (43904 * t + 33672) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 33672) (21952 * t + 16836) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 16836) (10976 * t + 8418) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8418) (5488 * t + 4209) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6307 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6307) < 8192 * t + 6307 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6307) (57344 * t + 44148) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 44148) (28672 * t + 22074) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22074) (14336 * t + 11037) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11037) (100352 * t + 77260) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 77260) (50176 * t + 38630) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 38630) (25088 * t + 19315) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19315) (175616 * t + 135204) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 135204) (87808 * t + 67602) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 67602) (43904 * t + 33801) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 33801) (307328 * t + 236608) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 236608) (153664 * t + 118304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 118304) (76832 * t + 59152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 59152) (38416 * t + 29576) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 29576) (19208 * t + 14788) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 14788) (9604 * t + 7394) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7394) (4802 * t + 3697) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6371 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6371) < 8192 * t + 6371 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6371) (57344 * t + 44596) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 44596) (28672 * t + 22298) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22298) (14336 * t + 11149) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11149) (100352 * t + 78044) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 78044) (50176 * t + 39022) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 39022) (25088 * t + 19511) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19511) (175616 * t + 136576) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 136576) (87808 * t + 68288) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 68288) (43904 * t + 34144) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 34144) (21952 * t + 17072) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17072) (10976 * t + 8536) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8536) (5488 * t + 4268) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6435 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6435) < 8192 * t + 6435 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6435) (57344 * t + 45044) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 45044) (28672 * t + 22522) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22522) (14336 * t + 11261) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11261) (100352 * t + 78828) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 78828) (50176 * t + 39414) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 39414) (25088 * t + 19707) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19707) (175616 * t + 137948) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 137948) (87808 * t + 68974) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 68974) (43904 * t + 34487) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 34487) (307328 * t + 241408) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 241408) (153664 * t + 120704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 120704) (76832 * t + 60352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 60352) (38416 * t + 30176) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 30176) (19208 * t + 15088) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 15088) (9604 * t + 7544) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7544) (4802 * t + 3772) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6483 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6483) < 8192 * t + 6483 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6483) (57344 * t + 45380) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 45380) (28672 * t + 22690) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22690) (14336 * t + 11345) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11345) (100352 * t + 79416) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 79416) (50176 * t + 39708) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 39708) (25088 * t + 19854) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19854) (12544 * t + 9927) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 9927) (87808 * t + 69488) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 69488) (43904 * t + 34744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 34744) (21952 * t + 17372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17372) (10976 * t + 8686) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8686) (5488 * t + 4343) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6507 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6507) < 8192 * t + 6507 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6507) (57344 * t + 45548) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 45548) (28672 * t + 22774) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22774) (14336 * t + 11387) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11387) (100352 * t + 79708) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 79708) (50176 * t + 39854) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 39854) (25088 * t + 19927) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 19927) (175616 * t + 139488) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 139488) (87808 * t + 69744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 69744) (43904 * t + 34872) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 34872) (21952 * t + 17436) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17436) (10976 * t + 8718) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8718) (5488 * t + 4359) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6539 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6539) < 8192 * t + 6539 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6539) (57344 * t + 45772) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 45772) (28672 * t + 22886) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22886) (14336 * t + 11443) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11443) (100352 * t + 80100) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 80100) (50176 * t + 40050) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40050) (25088 * t + 20025) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20025) (175616 * t + 140176) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 140176) (87808 * t + 70088) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 70088) (43904 * t + 35044) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35044) (21952 * t + 17522) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17522) (10976 * t + 8761) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8761) (76832 * t + 61328) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 61328) (38416 * t + 30664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 30664) (19208 * t + 15332) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 15332) (9604 * t + 7666) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7666) (4802 * t + 3833) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6547 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6547) < 8192 * t + 6547 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6547) (57344 * t + 45828) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 45828) (28672 * t + 22914) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 22914) (14336 * t + 11457) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11457) (100352 * t + 80200) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 80200) (50176 * t + 40100) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40100) (25088 * t + 20050) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20050) (12544 * t + 10025) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10025) (87808 * t + 70176) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 70176) (43904 * t + 35088) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35088) (21952 * t + 17544) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17544) (10976 * t + 8772) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8772) (5488 * t + 4386) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6619 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6619) < 8192 * t + 6619 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6619) (57344 * t + 46332) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 46332) (28672 * t + 23166) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 23166) (14336 * t + 11583) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11583) (100352 * t + 81080) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 81080) (50176 * t + 40540) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40540) (25088 * t + 20270) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20270) (12544 * t + 10135) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10135) (87808 * t + 70944) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 70944) (43904 * t + 35472) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35472) (21952 * t + 17736) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17736) (10976 * t + 8868) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8868) (5488 * t + 4434) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6659 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6659) < 8192 * t + 6659 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6659) (57344 * t + 46612) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 46612) (28672 * t + 23306) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 23306) (14336 * t + 11653) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11653) (100352 * t + 81572) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 81572) (50176 * t + 40786) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40786) (25088 * t + 20393) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20393) (175616 * t + 142752) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 142752) (87808 * t + 71376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 71376) (43904 * t + 35688) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35688) (21952 * t + 17844) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17844) (10976 * t + 8922) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8922) (5488 * t + 4461) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6667 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6667) < 8192 * t + 6667 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6667) (57344 * t + 46668) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 46668) (28672 * t + 23334) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 23334) (14336 * t + 11667) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11667) (100352 * t + 81668) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 81668) (50176 * t + 40834) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40834) (25088 * t + 20417) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20417) (175616 * t + 142920) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 142920) (87808 * t + 71460) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 71460) (43904 * t + 35730) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35730) (21952 * t + 17865) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17865) (153664 * t + 125056) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 125056) (76832 * t + 62528) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 62528) (38416 * t + 31264) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 31264) (19208 * t + 15632) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 15632) (9604 * t + 7816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 7816) (4802 * t + 3908) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6683 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6683) < 8192 * t + 6683 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6683) (57344 * t + 46780) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 46780) (28672 * t + 23390) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 23390) (14336 * t + 11695) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11695) (100352 * t + 81864) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 81864) (50176 * t + 40932) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 40932) (25088 * t + 20466) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20466) (12544 * t + 10233) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10233) (87808 * t + 71632) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 71632) (43904 * t + 35816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 35816) (21952 * t + 17908) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 17908) (10976 * t + 8954) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 8954) (5488 * t + 4477) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6795 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6795) < 8192 * t + 6795 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6795) (57344 * t + 47564) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 47564) (28672 * t + 23782) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 23782) (14336 * t + 11891) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 11891) (100352 * t + 83236) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 83236) (50176 * t + 41618) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 41618) (25088 * t + 20809) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 20809) (175616 * t + 145664) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 145664) (87808 * t + 72832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 72832) (43904 * t + 36416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 36416) (21952 * t + 18208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18208) (10976 * t + 9104) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9104) (5488 * t + 4552) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6883 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6883) < 8192 * t + 6883 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6883) (57344 * t + 48180) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 48180) (28672 * t + 24090) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24090) (14336 * t + 12045) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12045) (100352 * t + 84316) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 84316) (50176 * t + 42158) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 42158) (25088 * t + 21079) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21079) (175616 * t + 147552) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 147552) (87808 * t + 73776) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 73776) (43904 * t + 36888) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 36888) (21952 * t + 18444) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18444) (10976 * t + 9222) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9222) (5488 * t + 4611) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6923 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6923) < 8192 * t + 6923 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6923) (57344 * t + 48460) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 48460) (28672 * t + 24230) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24230) (14336 * t + 12115) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12115) (100352 * t + 84804) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 84804) (50176 * t + 42402) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 42402) (25088 * t + 21201) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21201) (175616 * t + 148408) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 148408) (87808 * t + 74204) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 74204) (43904 * t + 37102) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 37102) (21952 * t + 18551) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18551) (153664 * t + 129856) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 129856) (76832 * t + 64928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 64928) (38416 * t + 32464) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 32464) (19208 * t + 16232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 16232) (9604 * t + 8116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8116) (4802 * t + 4058) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_6995 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 6995) < 8192 * t + 6995 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 6995) (57344 * t + 48964) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 48964) (28672 * t + 24482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24482) (14336 * t + 12241) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12241) (100352 * t + 85688) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 85688) (50176 * t + 42844) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 42844) (25088 * t + 21422) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21422) (12544 * t + 10711) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10711) (87808 * t + 74976) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 74976) (43904 * t + 37488) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 37488) (21952 * t + 18744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18744) (10976 * t + 9372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9372) (5488 * t + 4686) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7019 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7019) < 8192 * t + 7019 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7019) (57344 * t + 49132) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 49132) (28672 * t + 24566) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24566) (14336 * t + 12283) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12283) (100352 * t + 85980) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 85980) (50176 * t + 42990) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 42990) (25088 * t + 21495) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21495) (175616 * t + 150464) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 150464) (87808 * t + 75232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 75232) (43904 * t + 37616) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 37616) (21952 * t + 18808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18808) (10976 * t + 9404) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9404) (5488 * t + 4702) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7051 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7051) < 8192 * t + 7051 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7051) (57344 * t + 49356) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 49356) (28672 * t + 24678) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24678) (14336 * t + 12339) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12339) (100352 * t + 86372) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 86372) (50176 * t + 43186) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 43186) (25088 * t + 21593) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21593) (175616 * t + 151152) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 151152) (87808 * t + 75576) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 75576) (43904 * t + 37788) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 37788) (21952 * t + 18894) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18894) (10976 * t + 9447) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9447) (76832 * t + 66128) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 66128) (38416 * t + 33064) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 33064) (19208 * t + 16532) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 16532) (9604 * t + 8266) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8266) (4802 * t + 4133) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7059 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7059) < 8192 * t + 7059 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7059) (57344 * t + 49412) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 49412) (28672 * t + 24706) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24706) (14336 * t + 12353) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12353) (100352 * t + 86472) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 86472) (50176 * t + 43236) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 43236) (25088 * t + 21618) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21618) (12544 * t + 10809) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10809) (87808 * t + 75664) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 75664) (43904 * t + 37832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 37832) (21952 * t + 18916) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 18916) (10976 * t + 9458) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9458) (5488 * t + 4729) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7107 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7107) < 8192 * t + 7107 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7107) (57344 * t + 49748) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 49748) (28672 * t + 24874) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24874) (14336 * t + 12437) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12437) (100352 * t + 87060) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 87060) (50176 * t + 43530) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 43530) (25088 * t + 21765) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21765) (175616 * t + 152356) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 152356) (87808 * t + 76178) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 76178) (43904 * t + 38089) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 38089) (307328 * t + 266624) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 266624) (153664 * t + 133312) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 133312) (76832 * t + 66656) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 66656) (38416 * t + 33328) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 33328) (19208 * t + 16664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 16664) (9604 * t + 8332) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8332) (4802 * t + 4166) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7131 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7131) < 8192 * t + 7131 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7131) (57344 * t + 49916) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 49916) (28672 * t + 24958) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 24958) (14336 * t + 12479) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12479) (100352 * t + 87352) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 87352) (50176 * t + 43676) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 43676) (25088 * t + 21838) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21838) (12544 * t + 10919) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 10919) (87808 * t + 76432) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 76432) (43904 * t + 38216) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 38216) (21952 * t + 19108) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19108) (10976 * t + 9554) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9554) (5488 * t + 4777) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7171 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7171) < 8192 * t + 7171 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7171) (57344 * t + 50196) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 50196) (28672 * t + 25098) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25098) (14336 * t + 12549) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12549) (100352 * t + 87844) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 87844) (50176 * t + 43922) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 43922) (25088 * t + 21961) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 21961) (175616 * t + 153728) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 153728) (87808 * t + 76864) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 76864) (43904 * t + 38432) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 38432) (21952 * t + 19216) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19216) (10976 * t + 9608) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9608) (5488 * t + 4804) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7195 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7195) < 8192 * t + 7195 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7195) (57344 * t + 50364) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 50364) (28672 * t + 25182) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25182) (14336 * t + 12591) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12591) (100352 * t + 88136) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 88136) (50176 * t + 44068) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 44068) (25088 * t + 22034) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22034) (12544 * t + 11017) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11017) (87808 * t + 77120) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 77120) (43904 * t + 38560) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 38560) (21952 * t + 19280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19280) (10976 * t + 9640) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9640) (5488 * t + 4820) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7235 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7235) < 8192 * t + 7235 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7235) (57344 * t + 50644) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 50644) (28672 * t + 25322) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25322) (14336 * t + 12661) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12661) (100352 * t + 88628) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 88628) (50176 * t + 44314) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 44314) (25088 * t + 22157) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22157) (175616 * t + 155100) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 155100) (87808 * t + 77550) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 77550) (43904 * t + 38775) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 38775) (307328 * t + 271424) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 271424) (153664 * t + 135712) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 135712) (76832 * t + 67856) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 67856) (38416 * t + 33928) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 33928) (19208 * t + 16964) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 16964) (9604 * t + 8482) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8482) (4802 * t + 4241) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7307 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7307) < 8192 * t + 7307 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7307) (57344 * t + 51148) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 51148) (28672 * t + 25574) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25574) (14336 * t + 12787) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12787) (100352 * t + 89508) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 89508) (50176 * t + 44754) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 44754) (25088 * t + 22377) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22377) (175616 * t + 156640) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 156640) (87808 * t + 78320) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 78320) (43904 * t + 39160) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 39160) (21952 * t + 19580) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19580) (10976 * t + 9790) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9790) (5488 * t + 4895) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7315 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7315) < 8192 * t + 7315 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7315) (57344 * t + 51204) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 51204) (28672 * t + 25602) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25602) (14336 * t + 12801) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12801) (100352 * t + 89608) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 89608) (50176 * t + 44804) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 44804) (25088 * t + 22402) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22402) (12544 * t + 11201) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11201) (87808 * t + 78408) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 78408) (43904 * t + 39204) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 39204) (21952 * t + 19602) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19602) (10976 * t + 9801) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9801) (76832 * t + 68608) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 68608) (38416 * t + 34304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 34304) (19208 * t + 17152) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 17152) (9604 * t + 8576) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8576) (4802 * t + 4288) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7387 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7387) < 8192 * t + 7387 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7387) (57344 * t + 51708) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 51708) (28672 * t + 25854) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25854) (14336 * t + 12927) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12927) (100352 * t + 90488) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 90488) (50176 * t + 45244) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 45244) (25088 * t + 22622) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22622) (12544 * t + 11311) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11311) (87808 * t + 79176) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 79176) (43904 * t + 39588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 39588) (21952 * t + 19794) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19794) (10976 * t + 9897) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9897) (76832 * t + 69280) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 69280) (38416 * t + 34640) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 34640) (19208 * t + 17320) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 17320) (9604 * t + 8660) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8660) (4802 * t + 4330) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7395 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7395) < 8192 * t + 7395 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7395) (57344 * t + 51764) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 51764) (28672 * t + 25882) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 25882) (14336 * t + 12941) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 12941) (100352 * t + 90588) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 90588) (50176 * t + 45294) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 45294) (25088 * t + 22647) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22647) (175616 * t + 158528) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 158528) (87808 * t + 79264) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 79264) (43904 * t + 39632) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 39632) (21952 * t + 19816) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19816) (10976 * t + 9908) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 9908) (5488 * t + 4954) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7443 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7443) < 8192 * t + 7443 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7443) (57344 * t + 52100) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 52100) (28672 * t + 26050) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26050) (14336 * t + 13025) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13025) (100352 * t + 91176) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 91176) (50176 * t + 45588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 45588) (25088 * t + 22794) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22794) (12544 * t + 11397) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11397) (87808 * t + 79780) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 79780) (43904 * t + 39890) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 39890) (21952 * t + 19945) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 19945) (153664 * t + 139616) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 139616) (76832 * t + 69808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 69808) (38416 * t + 34904) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 34904) (19208 * t + 17452) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 17452) (9604 * t + 8726) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8726) (4802 * t + 4363) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7507 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7507) < 8192 * t + 7507 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7507) (57344 * t + 52548) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 52548) (28672 * t + 26274) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26274) (14336 * t + 13137) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13137) (100352 * t + 91960) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 91960) (50176 * t + 45980) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 45980) (25088 * t + 22990) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 22990) (12544 * t + 11495) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11495) (87808 * t + 80464) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 80464) (43904 * t + 40232) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 40232) (21952 * t + 20116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20116) (10976 * t + 10058) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10058) (5488 * t + 5029) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7515 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7515) < 8192 * t + 7515 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7515) (57344 * t + 52604) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 52604) (28672 * t + 26302) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26302) (14336 * t + 13151) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13151) (100352 * t + 92056) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 92056) (50176 * t + 46028) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 46028) (25088 * t + 23014) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23014) (12544 * t + 11507) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11507) (87808 * t + 80548) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 80548) (43904 * t + 40274) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 40274) (21952 * t + 20137) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20137) (153664 * t + 140960) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (153664 * t + 140960) (76832 * t + 70480) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 70480) (38416 * t + 35240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 35240) (19208 * t + 17620) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 17620) (9604 * t + 8810) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 8810) (4802 * t + 4405) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7531 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7531) < 8192 * t + 7531 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7531) (57344 * t + 52716) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 52716) (28672 * t + 26358) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26358) (14336 * t + 13179) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13179) (100352 * t + 92252) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 92252) (50176 * t + 46126) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 46126) (25088 * t + 23063) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23063) (175616 * t + 161440) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 161440) (87808 * t + 80720) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 80720) (43904 * t + 40360) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 40360) (21952 * t + 20180) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20180) (10976 * t + 10090) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10090) (5488 * t + 5045) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7571 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7571) < 8192 * t + 7571 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7571) (57344 * t + 52996) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 52996) (28672 * t + 26498) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26498) (14336 * t + 13249) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13249) (100352 * t + 92744) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 92744) (50176 * t + 46372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 46372) (25088 * t + 23186) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23186) (12544 * t + 11593) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11593) (87808 * t + 81152) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 81152) (43904 * t + 40576) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 40576) (21952 * t + 20288) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20288) (10976 * t + 10144) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10144) (5488 * t + 5072) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7643 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7643) < 8192 * t + 7643 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7643) (57344 * t + 53500) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 53500) (28672 * t + 26750) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26750) (14336 * t + 13375) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13375) (100352 * t + 93624) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 93624) (50176 * t + 46812) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 46812) (25088 * t + 23406) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23406) (12544 * t + 11703) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11703) (87808 * t + 81920) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 81920) (43904 * t + 40960) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 40960) (21952 * t + 20480) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20480) (10976 * t + 10240) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10240) (5488 * t + 5120) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7683 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7683) < 8192 * t + 7683 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7683) (57344 * t + 53780) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 53780) (28672 * t + 26890) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26890) (14336 * t + 13445) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13445) (100352 * t + 94116) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 94116) (50176 * t + 47058) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47058) (25088 * t + 23529) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23529) (175616 * t + 164704) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 164704) (87808 * t + 82352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 82352) (43904 * t + 41176) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41176) (21952 * t + 20588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20588) (10976 * t + 10294) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10294) (5488 * t + 5147) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7699 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7699) < 8192 * t + 7699 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7699) (57344 * t + 53892) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 53892) (28672 * t + 26946) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26946) (14336 * t + 13473) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13473) (100352 * t + 94312) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 94312) (50176 * t + 47156) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47156) (25088 * t + 23578) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23578) (12544 * t + 11789) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11789) (87808 * t + 82524) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 82524) (43904 * t + 41262) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41262) (21952 * t + 20631) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20631) (153664 * t + 144416) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 144416) (76832 * t + 72208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 72208) (38416 * t + 36104) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 36104) (19208 * t + 18052) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 18052) (9604 * t + 9026) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9026) (4802 * t + 4513) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7707 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7707) < 8192 * t + 7707 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7707) (57344 * t + 53948) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 53948) (28672 * t + 26974) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 26974) (14336 * t + 13487) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13487) (100352 * t + 94408) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 94408) (50176 * t + 47204) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47204) (25088 * t + 23602) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23602) (12544 * t + 11801) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11801) (87808 * t + 82608) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 82608) (43904 * t + 41304) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41304) (21952 * t + 20652) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20652) (10976 * t + 10326) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10326) (5488 * t + 5163) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7771 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7771) < 8192 * t + 7771 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7771) (57344 * t + 54396) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 54396) (28672 * t + 27198) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27198) (14336 * t + 13599) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13599) (100352 * t + 95192) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 95192) (50176 * t + 47596) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47596) (25088 * t + 23798) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23798) (12544 * t + 11899) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11899) (87808 * t + 83292) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 83292) (43904 * t + 41646) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41646) (21952 * t + 20823) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20823) (153664 * t + 145760) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 145760) (76832 * t + 72880) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 72880) (38416 * t + 36440) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 36440) (19208 * t + 18220) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 18220) (9604 * t + 9110) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9110) (4802 * t + 4555) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7819 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7819) < 8192 * t + 7819 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7819) (57344 * t + 54732) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 54732) (28672 * t + 27366) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27366) (14336 * t + 13683) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13683) (100352 * t + 95780) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 95780) (50176 * t + 47890) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47890) (25088 * t + 23945) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23945) (175616 * t + 167616) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (175616 * t + 167616) (87808 * t + 83808) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 83808) (43904 * t + 41904) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41904) (21952 * t + 20952) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20952) (10976 * t + 10476) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10476) (5488 * t + 5238) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7827 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7827) < 8192 * t + 7827 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7827) (57344 * t + 54788) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 54788) (28672 * t + 27394) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27394) (14336 * t + 13697) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13697) (100352 * t + 95880) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 95880) (50176 * t + 47940) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 47940) (25088 * t + 23970) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 23970) (12544 * t + 11985) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 11985) (87808 * t + 83896) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 83896) (43904 * t + 41948) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 41948) (21952 * t + 20974) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 20974) (10976 * t + 10487) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10487) (76832 * t + 73408) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 73408) (38416 * t + 36704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 36704) (19208 * t + 18352) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 18352) (9604 * t + 9176) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9176) (4802 * t + 4588) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7899 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7899) < 8192 * t + 7899 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7899) (57344 * t + 55292) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 55292) (28672 * t + 27646) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27646) (14336 * t + 13823) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13823) (100352 * t + 96760) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 96760) (50176 * t + 48380) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 48380) (25088 * t + 24190) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24190) (12544 * t + 12095) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 12095) (87808 * t + 84664) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 84664) (43904 * t + 42332) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 42332) (21952 * t + 21166) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21166) (10976 * t + 10583) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10583) (76832 * t + 74080) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 74080) (38416 * t + 37040) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 37040) (19208 * t + 18520) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 18520) (9604 * t + 9260) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9260) (4802 * t + 4630) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7907 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7907) < 8192 * t + 7907 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7907) (57344 * t + 55348) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 55348) (28672 * t + 27674) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27674) (14336 * t + 13837) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13837) (100352 * t + 96860) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 96860) (50176 * t + 48430) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 48430) (25088 * t + 24215) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24215) (175616 * t + 169504) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 169504) (87808 * t + 84752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 84752) (43904 * t + 42376) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 42376) (21952 * t + 21188) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21188) (10976 * t + 10594) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10594) (5488 * t + 5297) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_7979 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 7979) < 8192 * t + 7979 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 7979) (57344 * t + 55852) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 55852) (28672 * t + 27926) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 27926) (14336 * t + 13963) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 13963) (100352 * t + 97740) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 97740) (50176 * t + 48870) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 48870) (25088 * t + 24435) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24435) (175616 * t + 171044) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 171044) (87808 * t + 85522) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 85522) (43904 * t + 42761) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 42761) (307328 * t + 299328) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (307328 * t + 299328) (153664 * t + 149664) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 149664) (76832 * t + 74832) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 74832) (38416 * t + 37416) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 37416) (19208 * t + 18708) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 18708) (9604 * t + 9354) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9354) (4802 * t + 4677) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8019 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8019) < 8192 * t + 8019 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8019) (57344 * t + 56132) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 56132) (28672 * t + 28066) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28066) (14336 * t + 14033) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14033) (100352 * t + 98232) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 98232) (50176 * t + 49116) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49116) (25088 * t + 24558) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24558) (12544 * t + 12279) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 12279) (87808 * t + 85952) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 85952) (43904 * t + 42976) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 42976) (21952 * t + 21488) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21488) (10976 * t + 10744) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10744) (5488 * t + 5372) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8043 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8043) < 8192 * t + 8043 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8043) (57344 * t + 56300) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 56300) (28672 * t + 28150) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28150) (14336 * t + 14075) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14075) (100352 * t + 98524) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 98524) (50176 * t + 49262) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49262) (25088 * t + 24631) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24631) (175616 * t + 172416) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 172416) (87808 * t + 86208) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 86208) (43904 * t + 43104) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 43104) (21952 * t + 21552) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21552) (10976 * t + 10776) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10776) (5488 * t + 5388) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8083 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8083) < 8192 * t + 8083 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8083) (57344 * t + 56580) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 56580) (28672 * t + 28290) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28290) (14336 * t + 14145) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14145) (100352 * t + 99016) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 99016) (50176 * t + 49508) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49508) (25088 * t + 24754) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24754) (12544 * t + 12377) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 12377) (87808 * t + 86640) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (87808 * t + 86640) (43904 * t + 43320) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 43320) (21952 * t + 21660) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21660) (10976 * t + 10830) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10830) (5488 * t + 5415) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8107 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8107) < 8192 * t + 8107 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8107) (57344 * t + 56748) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 56748) (28672 * t + 28374) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28374) (14336 * t + 14187) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14187) (100352 * t + 99308) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 99308) (50176 * t + 49654) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49654) (25088 * t + 24827) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24827) (175616 * t + 173788) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 173788) (87808 * t + 86894) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 86894) (43904 * t + 43447) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 43447) (307328 * t + 304128) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (307328 * t + 304128) (153664 * t + 152064) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (153664 * t + 152064) (76832 * t + 76032) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (76832 * t + 76032) (38416 * t + 38016) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 38016) (19208 * t + 19008) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 19008) (9604 * t + 9504) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9504) (4802 * t + 4752) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8155 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8155) < 8192 * t + 8155 := by
  refine ⟨12, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8155) (57344 * t + 57084) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 57084) (28672 * t + 28542) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28542) (14336 * t + 14271) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14271) (100352 * t + 99896) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (100352 * t + 99896) (50176 * t + 49948) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49948) (25088 * t + 24974) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24974) (12544 * t + 12487) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (12544 * t + 12487) (87808 * t + 87408) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 87408) (43904 * t + 43704) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 43704) (21952 * t + 21852) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21852) (10976 * t + 10926) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10926) (5488 * t + 5463) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma cert_8163 (t : ℕ) : ∃ k : ℕ, f^[k] (8192 * t + 8163) < 8192 * t + 8163 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (8192 * t + 8163) (57344 * t + 57140) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (57344 * t + 57140) (28672 * t + 28570) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (28672 * t + 28570) (14336 * t + 14285) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (14336 * t + 14285) (100352 * t + 99996) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (100352 * t + 99996) (50176 * t + 49998) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (50176 * t + 49998) (25088 * t + 24999) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (25088 * t + 24999) (175616 * t + 174992) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  rw [st (175616 * t + 174992) (87808 * t + 87496) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (87808 * t + 87496) (43904 * t + 43748) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (43904 * t + 43748) (21952 * t + 21874) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (21952 * t + 21874) (10976 * t + 10937) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (10976 * t + 10937) (76832 * t + 76560) (Or.inl ⟨by omega, by omega⟩)]
  rw [st (76832 * t + 76560) (38416 * t + 38280) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (38416 * t + 38280) (19208 * t + 19140) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (19208 * t + 19140) (9604 * t + 9570) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  rw [st (9604 * t + 9570) (4802 * t + 4785) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
  omega

private lemma chunk_12 (n : ℕ) (h : n % 8192 ∈ ([7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7643 := by omega
    rw [hn]; exact cert_7643 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7683 := by omega
    rw [hn]; exact cert_7683 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7699 := by omega
    rw [hn]; exact cert_7699 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7707 := by omega
    rw [hn]; exact cert_7707 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7771 := by omega
    rw [hn]; exact cert_7771 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7819 := by omega
    rw [hn]; exact cert_7819 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7827 := by omega
    rw [hn]; exact cert_7827 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7899 := by omega
    rw [hn]; exact cert_7899 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7907 := by omega
    rw [hn]; exact cert_7907 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7979 := by omega
    rw [hn]; exact cert_7979 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8019 := by omega
    rw [hn]; exact cert_8019 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8043 := by omega
    rw [hn]; exact cert_8043 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8083 := by omega
    rw [hn]; exact cert_8083 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8107 := by omega
    rw [hn]; exact cert_8107 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8155 := by omega
    rw [hn]; exact cert_8155 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 8163 := by omega
    rw [hn]; exact cert_8163 (n / 8192)
  exact False.elim (List.not_mem_nil h)

private lemma chunk_11 (n : ℕ) (h : n % 8192 ∈ ([7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7051 := by omega
    rw [hn]; exact cert_7051 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7059 := by omega
    rw [hn]; exact cert_7059 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7107 := by omega
    rw [hn]; exact cert_7107 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7131 := by omega
    rw [hn]; exact cert_7131 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7171 := by omega
    rw [hn]; exact cert_7171 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7195 := by omega
    rw [hn]; exact cert_7195 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7235 := by omega
    rw [hn]; exact cert_7235 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7307 := by omega
    rw [hn]; exact cert_7307 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7315 := by omega
    rw [hn]; exact cert_7315 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7387 := by omega
    rw [hn]; exact cert_7387 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7395 := by omega
    rw [hn]; exact cert_7395 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7443 := by omega
    rw [hn]; exact cert_7443 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7507 := by omega
    rw [hn]; exact cert_7507 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7515 := by omega
    rw [hn]; exact cert_7515 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7531 := by omega
    rw [hn]; exact cert_7531 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7571 := by omega
    rw [hn]; exact cert_7571 (n / 8192)
  exact chunk_12 n h

private lemma chunk_10 (n : ℕ) (h : n % 8192 ∈ ([6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6307 := by omega
    rw [hn]; exact cert_6307 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6371 := by omega
    rw [hn]; exact cert_6371 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6435 := by omega
    rw [hn]; exact cert_6435 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6483 := by omega
    rw [hn]; exact cert_6483 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6507 := by omega
    rw [hn]; exact cert_6507 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6539 := by omega
    rw [hn]; exact cert_6539 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6547 := by omega
    rw [hn]; exact cert_6547 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6619 := by omega
    rw [hn]; exact cert_6619 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6659 := by omega
    rw [hn]; exact cert_6659 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6667 := by omega
    rw [hn]; exact cert_6667 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6683 := by omega
    rw [hn]; exact cert_6683 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6795 := by omega
    rw [hn]; exact cert_6795 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6883 := by omega
    rw [hn]; exact cert_6883 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6923 := by omega
    rw [hn]; exact cert_6923 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6995 := by omega
    rw [hn]; exact cert_6995 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 7019 := by omega
    rw [hn]; exact cert_7019 (n / 8192)
  exact chunk_11 n h

private lemma chunk_9 (n : ℕ) (h : n % 8192 ∈ ([5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5739 := by omega
    rw [hn]; exact cert_5739 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5771 := by omega
    rw [hn]; exact cert_5771 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5843 := by omega
    rw [hn]; exact cert_5843 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5859 := by omega
    rw [hn]; exact cert_5859 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5867 := by omega
    rw [hn]; exact cert_5867 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5971 := by omega
    rw [hn]; exact cert_5971 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5995 := by omega
    rw [hn]; exact cert_5995 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6035 := by omega
    rw [hn]; exact cert_6035 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6099 := by omega
    rw [hn]; exact cert_6099 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6107 := by omega
    rw [hn]; exact cert_6107 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6123 := by omega
    rw [hn]; exact cert_6123 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6147 := by omega
    rw [hn]; exact cert_6147 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6171 := by omega
    rw [hn]; exact cert_6171 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6227 := by omega
    rw [hn]; exact cert_6227 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6251 := by omega
    rw [hn]; exact cert_6251 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 6283 := by omega
    rw [hn]; exact cert_6283 (n / 8192)
  exact chunk_10 n h

private lemma chunk_8 (n : ℕ) (h : n % 8192 ∈ ([5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5083 := by omega
    rw [hn]; exact cert_5083 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5123 := by omega
    rw [hn]; exact cert_5123 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5147 := by omega
    rw [hn]; exact cert_5147 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5251 := by omega
    rw [hn]; exact cert_5251 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5259 := by omega
    rw [hn]; exact cert_5259 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5275 := by omega
    rw [hn]; exact cert_5275 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5347 := by omega
    rw [hn]; exact cert_5347 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5379 := by omega
    rw [hn]; exact cert_5379 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5403 := by omega
    rw [hn]; exact cert_5403 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5459 := by omega
    rw [hn]; exact cert_5459 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5483 := by omega
    rw [hn]; exact cert_5483 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5523 := by omega
    rw [hn]; exact cert_5523 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5595 := by omega
    rw [hn]; exact cert_5595 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5635 := by omega
    rw [hn]; exact cert_5635 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5659 := by omega
    rw [hn]; exact cert_5659 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5715 := by omega
    rw [hn]; exact cert_5715 (n / 8192)
  exact chunk_9 n h

private lemma chunk_7 (n : ℕ) (h : n % 8192 ∈ ([4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4499 := by omega
    rw [hn]; exact cert_4499 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4571 := by omega
    rw [hn]; exact cert_4571 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4579 := by omega
    rw [hn]; exact cert_4579 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4611 := by omega
    rw [hn]; exact cert_4611 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4635 := by omega
    rw [hn]; exact cert_4635 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4683 := by omega
    rw [hn]; exact cert_4683 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4747 := by omega
    rw [hn]; exact cert_4747 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4811 := by omega
    rw [hn]; exact cert_4811 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4835 := by omega
    rw [hn]; exact cert_4835 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4867 := by omega
    rw [hn]; exact cert_4867 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4891 := by omega
    rw [hn]; exact cert_4891 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4947 := by omega
    rw [hn]; exact cert_4947 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4971 := by omega
    rw [hn]; exact cert_4971 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4995 := by omega
    rw [hn]; exact cert_4995 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5011 := by omega
    rw [hn]; exact cert_5011 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 5019 := by omega
    rw [hn]; exact cert_5019 (n / 8192)
  exact chunk_8 n h

private lemma chunk_6 (n : ℕ) (h : n % 8192 ∈ ([3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3811 := by omega
    rw [hn]; exact cert_3811 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3883 := by omega
    rw [hn]; exact cert_3883 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3923 := by omega
    rw [hn]; exact cert_3923 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3947 := by omega
    rw [hn]; exact cert_3947 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3987 := by omega
    rw [hn]; exact cert_3987 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4011 := by omega
    rw [hn]; exact cert_4011 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4059 := by omega
    rw [hn]; exact cert_4059 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4067 := by omega
    rw [hn]; exact cert_4067 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4099 := by omega
    rw [hn]; exact cert_4099 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4123 := by omega
    rw [hn]; exact cert_4123 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4195 := by omega
    rw [hn]; exact cert_4195 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4235 := by omega
    rw [hn]; exact cert_4235 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4323 := by omega
    rw [hn]; exact cert_4323 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4435 := by omega
    rw [hn]; exact cert_4435 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4451 := by omega
    rw [hn]; exact cert_4451 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 4459 := by omega
    rw [hn]; exact cert_4459 (n / 8192)
  exact chunk_7 n h

private lemma chunk_5 (n : ℕ) (h : n % 8192 ∈ ([3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3219 := by omega
    rw [hn]; exact cert_3219 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3291 := by omega
    rw [hn]; exact cert_3291 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3299 := by omega
    rw [hn]; exact cert_3299 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3347 := by omega
    rw [hn]; exact cert_3347 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3411 := by omega
    rw [hn]; exact cert_3411 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3419 := by omega
    rw [hn]; exact cert_3419 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3435 := by omega
    rw [hn]; exact cert_3435 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3475 := by omega
    rw [hn]; exact cert_3475 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3547 := by omega
    rw [hn]; exact cert_3547 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3587 := by omega
    rw [hn]; exact cert_3587 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3603 := by omega
    rw [hn]; exact cert_3603 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3611 := by omega
    rw [hn]; exact cert_3611 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3675 := by omega
    rw [hn]; exact cert_3675 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3723 := by omega
    rw [hn]; exact cert_3723 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3731 := by omega
    rw [hn]; exact cert_3731 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3803 := by omega
    rw [hn]; exact cert_3803 (n / 8192)
  exact chunk_6 n h

private lemma chunk_4 (n : ℕ) (h : n % 8192 ∈ ([2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2563 := by omega
    rw [hn]; exact cert_2563 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2571 := by omega
    rw [hn]; exact cert_2571 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2587 := by omega
    rw [hn]; exact cert_2587 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2699 := by omega
    rw [hn]; exact cert_2699 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2787 := by omega
    rw [hn]; exact cert_2787 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2827 := by omega
    rw [hn]; exact cert_2827 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2899 := by omega
    rw [hn]; exact cert_2899 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2923 := by omega
    rw [hn]; exact cert_2923 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2955 := by omega
    rw [hn]; exact cert_2955 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2963 := by omega
    rw [hn]; exact cert_2963 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3011 := by omega
    rw [hn]; exact cert_3011 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3035 := by omega
    rw [hn]; exact cert_3035 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3075 := by omega
    rw [hn]; exact cert_3075 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3099 := by omega
    rw [hn]; exact cert_3099 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3139 := by omega
    rw [hn]; exact cert_3139 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3211 := by omega
    rw [hn]; exact cert_3211 (n / 8192)
  exact chunk_5 n h

private lemma chunk_3 (n : ℕ) (h : n % 8192 ∈ ([2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2003 := by omega
    rw [hn]; exact cert_2003 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2011 := by omega
    rw [hn]; exact cert_2011 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2027 := by omega
    rw [hn]; exact cert_2027 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2051 := by omega
    rw [hn]; exact cert_2051 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2075 := by omega
    rw [hn]; exact cert_2075 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2131 := by omega
    rw [hn]; exact cert_2131 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2155 := by omega
    rw [hn]; exact cert_2155 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2187 := by omega
    rw [hn]; exact cert_2187 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2211 := by omega
    rw [hn]; exact cert_2211 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2275 := by omega
    rw [hn]; exact cert_2275 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2339 := by omega
    rw [hn]; exact cert_2339 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2387 := by omega
    rw [hn]; exact cert_2387 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2411 := by omega
    rw [hn]; exact cert_2411 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2443 := by omega
    rw [hn]; exact cert_2443 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2451 := by omega
    rw [hn]; exact cert_2451 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 2523 := by omega
    rw [hn]; exact cert_2523 (n / 8192)
  exact chunk_4 n h

private lemma chunk_2 (n : ℕ) (h : n % 8192 ∈ ([1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1307 := by omega
    rw [hn]; exact cert_1307 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1363 := by omega
    rw [hn]; exact cert_1363 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1387 := by omega
    rw [hn]; exact cert_1387 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1427 := by omega
    rw [hn]; exact cert_1427 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1499 := by omega
    rw [hn]; exact cert_1499 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1539 := by omega
    rw [hn]; exact cert_1539 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1563 := by omega
    rw [hn]; exact cert_1563 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1619 := by omega
    rw [hn]; exact cert_1619 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1643 := by omega
    rw [hn]; exact cert_1643 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1675 := by omega
    rw [hn]; exact cert_1675 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1747 := by omega
    rw [hn]; exact cert_1747 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1763 := by omega
    rw [hn]; exact cert_1763 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1771 := by omega
    rw [hn]; exact cert_1771 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1875 := by omega
    rw [hn]; exact cert_1875 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1899 := by omega
    rw [hn]; exact cert_1899 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1939 := by omega
    rw [hn]; exact cert_1939 (n / 8192)
  exact chunk_3 n h

private lemma chunk_1 (n : ℕ) (h : n % 8192 ∈ ([739, 771, 795, 851, 875, 899, 915, 923, 987, 1027, 1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 739 := by omega
    rw [hn]; exact cert_739 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 771 := by omega
    rw [hn]; exact cert_771 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 795 := by omega
    rw [hn]; exact cert_795 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 851 := by omega
    rw [hn]; exact cert_851 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 875 := by omega
    rw [hn]; exact cert_875 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 899 := by omega
    rw [hn]; exact cert_899 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 915 := by omega
    rw [hn]; exact cert_915 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 923 := by omega
    rw [hn]; exact cert_923 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 987 := by omega
    rw [hn]; exact cert_987 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1027 := by omega
    rw [hn]; exact cert_1027 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1051 := by omega
    rw [hn]; exact cert_1051 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1155 := by omega
    rw [hn]; exact cert_1155 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1163 := by omega
    rw [hn]; exact cert_1163 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1179 := by omega
    rw [hn]; exact cert_1179 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1251 := by omega
    rw [hn]; exact cert_1251 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 1283 := by omega
    rw [hn]; exact cert_1283 (n / 8192)
  exact chunk_2 n h

private lemma chunk_0 (n : ℕ) (h : n % 8192 ∈ ([3, 27, 99, 139, 227, 339, 355, 363, 403, 475, 483, 515, 539, 587, 651, 715, 739, 771, 795, 851, 875, 899, 915, 923, 987, 1027, 1051, 1155, 1163, 1179, 1251, 1283, 1307, 1363, 1387, 1427, 1499, 1539, 1563, 1619, 1643, 1675, 1747, 1763, 1771, 1875, 1899, 1939, 2003, 2011, 2027, 2051, 2075, 2131, 2155, 2187, 2211, 2275, 2339, 2387, 2411, 2443, 2451, 2523, 2563, 2571, 2587, 2699, 2787, 2827, 2899, 2923, 2955, 2963, 3011, 3035, 3075, 3099, 3139, 3211, 3219, 3291, 3299, 3347, 3411, 3419, 3435, 3475, 3547, 3587, 3603, 3611, 3675, 3723, 3731, 3803, 3811, 3883, 3923, 3947, 3987, 4011, 4059, 4067, 4099, 4123, 4195, 4235, 4323, 4435, 4451, 4459, 4499, 4571, 4579, 4611, 4635, 4683, 4747, 4811, 4835, 4867, 4891, 4947, 4971, 4995, 5011, 5019, 5083, 5123, 5147, 5251, 5259, 5275, 5347, 5379, 5403, 5459, 5483, 5523, 5595, 5635, 5659, 5715, 5739, 5771, 5843, 5859, 5867, 5971, 5995, 6035, 6099, 6107, 6123, 6147, 6171, 6227, 6251, 6283, 6307, 6371, 6435, 6483, 6507, 6539, 6547, 6619, 6659, 6667, 6683, 6795, 6883, 6923, 6995, 7019, 7051, 7059, 7107, 7131, 7171, 7195, 7235, 7307, 7315, 7387, 7395, 7443, 7507, 7515, 7531, 7571, 7643, 7683, 7699, 7707, 7771, 7819, 7827, 7899, 7907, 7979, 8019, 8043, 8083, 8107, 8155, 8163] : List ℕ)) :
    ∃ k : ℕ, f^[k] n < n := by
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 3 := by omega
    rw [hn]; exact cert_3 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 27 := by omega
    rw [hn]; exact cert_27 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 99 := by omega
    rw [hn]; exact cert_99 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 139 := by omega
    rw [hn]; exact cert_139 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 227 := by omega
    rw [hn]; exact cert_227 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 339 := by omega
    rw [hn]; exact cert_339 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 355 := by omega
    rw [hn]; exact cert_355 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 363 := by omega
    rw [hn]; exact cert_363 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 403 := by omega
    rw [hn]; exact cert_403 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 475 := by omega
    rw [hn]; exact cert_475 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 483 := by omega
    rw [hn]; exact cert_483 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 515 := by omega
    rw [hn]; exact cert_515 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 539 := by omega
    rw [hn]; exact cert_539 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 587 := by omega
    rw [hn]; exact cert_587 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 651 := by omega
    rw [hn]; exact cert_651 (n / 8192)
  rcases List.mem_cons.mp h with hr | h
  · have hn : n = 8192 * (n / 8192) + 715 := by omega
    rw [hn]; exact cert_715 (n / 8192)
  exact chunk_1 n h

end OMAProof_arxiv_1807_00908_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_1807_00908_R1_H1_R1.H1 := by
  intro n _ hmem
  exact OMAProof_arxiv_1807_00908_R1_H1_R1_H1.chunk_0 n hmem
