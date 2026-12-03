import OMAStatements.S_mo_108713
import Mathlib

private noncomputable def freqBox (n K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(K : ℤ)) (K : ℤ))

private lemma card_freqBox (n K : ℕ) : (freqBox n K).card = (2 * K + 1) ^ n := by
  rw [freqBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

private lemma norm_mFourierCoeff_le (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2 (OMA.S_mo_108713.torusMeasure n)) (ξ : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ ∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n) := by
  calc ‖UnitAddTorus.mFourierCoeff f ξ‖
      = ‖∫ t, UnitAddTorus.mFourier (-ξ) t • f t ∂(OMA.S_mo_108713.torusMeasure n)‖ := rfl
    _ ≤ ∫ t, ‖UnitAddTorus.mFourier (-ξ) t • f t‖ ∂(OMA.S_mo_108713.torusMeasure n) :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n) := by
        congr 1
        ext t
        simp [UnitAddTorus.mFourier, norm_prod, Circle.norm_coe]

private lemma high_mode_le {n K : ℕ}
    {f : MeasureTheory.Lp ℂ 2 (OMA.S_mo_108713.torusMeasure n)}
    {g : Fin n → MeasureTheory.Lp ℂ 2 (OMA.S_mo_108713.torusMeasure n)}
    (hg : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      UnitAddTorus.mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ)
    {ξ : Fin n → ℤ} (hξ : ξ ∉ freqBox n K) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2 ≤
      ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or, not_le] at hξ
  rcases hξ with ⟨j, hj⟩
  have hj_abs : (K : ℤ) + 1 ≤ |ξ j| := by
    rcases hj with h | h
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      omega
  have hj_real : (K : ℝ) + 1 ≤ |(ξ j : ℝ)| := by
    have h1 : (((K : ℤ) + 1 : ℤ) : ℝ) ≤ ((|ξ j| : ℤ) : ℝ) := Int.cast_le.mpr hj_abs
    simpa [Int.cast_abs] using h1
  have hnorm_gj : ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ =
      (2 * Real.pi * |(ξ j : ℝ)|) * ‖UnitAddTorus.mFourierCoeff f ξ‖ := by
    rw [hg j ξ]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
  have hfac : (K : ℝ) + 1 ≤ 2 * Real.pi * |(ξ j : ℝ)| := by
    nlinarith [Real.two_le_pi]
  have hterm : ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2 ≤
      ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 := by
    rw [hnorm_gj, mul_pow, mul_comm ((2 * Real.pi * |(ξ j : ℝ)|) ^ 2)]
    gcongr
  exact hterm.trans (Finset.single_le_sum
    (f := fun i : Fin n => ‖UnitAddTorus.mFourierCoeff (g i) ξ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

private lemma fourier_cutoff_bound (n K : ℕ)
    (f : MeasureTheory.Lp ℂ 2 (OMA.S_mo_108713.torusMeasure n))
    (g : Fin n → MeasureTheory.Lp ℂ 2 (OMA.S_mo_108713.torusMeasure n))
    (hg : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      UnitAddTorus.mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ) :
    (∫ t, ‖f t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)) * ((K : ℝ) + 1) ^ 2 ≤
      ((2 * K + 1) ^ n : ℝ) * ((K : ℝ) + 1) ^ 2 *
        (∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n)) ^ 2 +
      ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n) := by
  let A : ℝ := ∫ t, ‖f t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  let B : ℝ := ∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n)
  let G : ℝ := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  let C : ℝ := ((2 * K + 1) ^ n : ℝ) * ((K : ℝ) + 1) ^ 2 * B ^ 2
  change A * ((K : ℝ) + 1) ^ 2 ≤ C + G
  have hu : HasSum (fun ξ : Fin n → ℤ => ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2)
      (A * ((K : ℝ) + 1) ^ 2) :=
    (UnitAddTorus.hasSum_sq_mFourierCoeff f).mul_right (((K : ℝ) + 1) ^ 2)
  have hv : HasSum (fun ξ : Fin n → ℤ => ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2) G :=
    hasSum_sum fun j _ => UnitAddTorus.hasSum_sq_mFourierCoeff (g j)
  refine le_of_tendsto_of_tendsto' hu (Filter.Tendsto.const_add C hv) fun F => ?_
  rw [← Finset.sum_inter_add_sum_sdiff F (freqBox n K)]
  apply add_le_add
  · calc ∑ ξ ∈ F ∩ freqBox n K, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2
        ≤ ∑ ξ ∈ freqBox n K, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ ≤ ∑ _ξ ∈ freqBox n K, B ^ 2 * ((K : ℝ) + 1) ^ 2 := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          have hle : ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ B := norm_mFourierCoeff_le n f ξ
          gcongr
      _ = C := by
          rw [Finset.sum_const, card_freqBox, nsmul_eq_mul]
          push_cast
          ring
  · calc ∑ ξ ∈ F \ freqBox n K, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 * ((K : ℝ) + 1) ^ 2
        ≤ ∑ ξ ∈ F \ freqBox n K, ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          exact high_mode_le hg (Finset.mem_sdiff.mp hξ).2
      _ ≤ ∑ ξ ∈ F, ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma nash_poly_bound {n : ℕ} (hn : 1 ≤ n) {A B G : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hG : 0 ≤ G)
    (hcut : ∀ K : ℕ, A * ((K : ℝ) + 1) ^ 2 ≤
      ((2 * K + 1) ^ n : ℝ) * ((K : ℝ) + 1) ^ 2 * B ^ 2 + G) :
    A ^ (n + 2) ≤ B ^ 4 * (4 * A + 72 * G) ^ n := by
  classical
  have hex : ∃ K : ℕ, A ≤ 2 * ((2 * K + 1) ^ n : ℝ) * B ^ 2 := by
    let K := ⌈A / (2 * B ^ 2)⌉₊
    refine ⟨K, ?_⟩
    have hK_nat : K ≤ (2 * K + 1) ^ n := by
      calc K ≤ 2 * K + 1 := by omega
        _ = (2 * K + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * K + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    have hK_real : A / (2 * B ^ 2) ≤ ((2 * K + 1) ^ n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hK_nat)
    have h2B : 0 < 2 * B ^ 2 := by positivity
    have hmul := (div_le_iff₀ h2B).mp hK_real
    linarith
  set K₀ := Nat.find hex
  have hK₀ : A ≤ 2 * ((2 * K₀ + 1) ^ n : ℝ) * B ^ 2 := Nat.find_spec hex
  have h4n : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
  rcases Nat.eq_zero_or_pos K₀ with hzero | hpos
  · rw [hzero] at hK₀
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one] at hK₀
    have hA2 : A ^ 2 ≤ 4 * B ^ 4 := by nlinarith
    calc A ^ (n + 2)
        = A ^ 2 * A ^ n := by ring
      _ ≤ (4 * B ^ 4) * A ^ n := by gcongr
      _ = B ^ 4 * (4 * A ^ n) := by ring
      _ ≤ B ^ 4 * ((4 : ℝ) ^ n * A ^ n) := by gcongr
      _ = B ^ 4 * (4 * A) ^ n := by rw [← mul_pow]
      _ ≤ B ^ 4 * (4 * A + 72 * G) ^ n := by
          gcongr
          linarith
  · set m := K₀ - 1
    have hm_eq : K₀ = m + 1 := by omega
    have hmin : 2 * ((2 * m + 1) ^ n : ℝ) * B ^ 2 < A :=
      not_le.mp (Nat.find_min hex (by omega : m < K₀))
    have hcut_m := hcut m
    have hm_pos : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    have hAG : A * ((m : ℝ) + 1) ^ 2 ≤ 2 * G := by nlinarith
    rw [hm_eq] at hK₀
    push_cast at hK₀
    have hbase_nat : (2 * (m + 1) + 1) ^ n ≤ (3 * (m + 1)) ^ n :=
      Nat.pow_le_pow_left (by omega) n
    have hbase_real : (2 * ((m : ℝ) + 1) + 1) ^ n ≤ (3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n := by
      have hcast : (((2 * (m + 1) + 1) ^ n : ℕ) : ℝ) ≤ (((3 * (m + 1)) ^ n : ℕ) : ℝ) :=
        Nat.cast_le.mpr hbase_nat
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        mul_pow] using hcast
    have hA_upper : A ≤ 2 * (3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n * B ^ 2 := by
      calc A ≤ 2 * (2 * ((m : ℝ) + 1) + 1) ^ n * B ^ 2 := hK₀
        _ ≤ 2 * ((3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n) * B ^ 2 := by gcongr
        _ = 2 * (3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n * B ^ 2 := by ring
    have hA2 : A ^ 2 ≤ 4 * ((3 : ℝ) ^ n) ^ 2 * B ^ 4 * (((m : ℝ) + 1) ^ 2) ^ n := by
      have hsq : A ^ 2 ≤ (2 * (3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n * B ^ 2) ^ 2 :=
        pow_le_pow_left₀ hA hA_upper 2
      refine hsq.trans (le_of_eq ?_)
      have hpow_swap : (((m : ℝ) + 1) ^ n) ^ 2 = (((m : ℝ) + 1) ^ 2) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
      calc (2 * (3 : ℝ) ^ n * ((m : ℝ) + 1) ^ n * B ^ 2) ^ 2
          = 4 * ((3 : ℝ) ^ n) ^ 2 * B ^ 4 * (((m : ℝ) + 1) ^ n) ^ 2 := by ring
        _ = 4 * ((3 : ℝ) ^ n) ^ 2 * B ^ 4 * (((m : ℝ) + 1) ^ 2) ^ n := by rw [hpow_swap]
    have hAGn : (A * ((m : ℝ) + 1) ^ 2) ^ n ≤ (2 * G) ^ n :=
      pow_le_pow_left₀ (by positivity) hAG n
    calc A ^ (n + 2)
        = A ^ 2 * A ^ n := by ring
      _ ≤ (4 * ((3 : ℝ) ^ n) ^ 2 * B ^ 4 * (((m : ℝ) + 1) ^ 2) ^ n) * A ^ n := by gcongr
      _ = B ^ 4 * (4 * ((3 : ℝ) ^ n) ^ 2 * (A * ((m : ℝ) + 1) ^ 2) ^ n) := by
          rw [mul_pow]
          ring
      _ ≤ B ^ 4 * (4 * ((3 : ℝ) ^ n) ^ 2 * (2 * G) ^ n) := by gcongr
      _ ≤ B ^ 4 * ((4 : ℝ) ^ n * ((3 : ℝ) ^ n) ^ 2 * (2 * G) ^ n) := by gcongr
      _ = B ^ 4 * (72 * G) ^ n := by
          congr 1
          rw [sq, ← mul_pow, ← mul_pow, ← mul_pow]
          ring_nf
      _ ≤ B ^ 4 * (4 * A + 72 * G) ^ n := by
          gcongr
          linarith

theorem OMA.solution : type_of% @OMA.S_mo_108713.main := by
  intro n hn
  refine ⟨4, 72, by norm_num, by norm_num, ?_⟩
  intro f g hg
  let A : ℝ := ∫ t, ‖f t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  let B : ℝ := ∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n)
  let G : ℝ := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  change (Real.sqrt A) ^ (1 + (n : ℝ) / 2) ≤ B * (4 * A + 72 * G) ^ ((n : ℝ) / 4)
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  rcases hB.eq_or_lt with hB0 | hB_pos
  · have hc0 : ∀ ξ : Fin n → ℤ, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 = 0 := by
      intro ξ
      have hle : ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ 0 :=
        (norm_mFourierCoeff_le n f ξ).trans hB0.symm.le
      have h0 : ‖UnitAddTorus.mFourierCoeff f ξ‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      simp [h0]
    have hA0 : A = 0 := by
      have hsum : HasSum (fun ξ : Fin n → ℤ => ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) A :=
        UnitAddTorus.hasSum_sq_mFourierCoeff f
      simp only [hc0] at hsum
      exact hsum.unique hasSum_zero
    have hexp_ne : (1 + (n : ℝ) / 2) ≠ 0 := by positivity
    rw [hA0, ← hB0, Real.sqrt_zero, Real.zero_rpow hexp_ne, zero_mul]
  · have hpoly : A ^ (n + 2) ≤ B ^ 4 * (4 * A + 72 * G) ^ n :=
      nash_poly_bound hn hA hB_pos hG (fun K => fourier_cutoff_bound n K f g hg)
    have hlhs_nonneg : 0 ≤ (Real.sqrt A) ^ (1 + (n : ℝ) / 2) :=
      Real.rpow_nonneg (Real.sqrt_nonneg A) _
    have hcomb_nonneg : 0 ≤ 4 * A + 72 * G := by positivity
    have hrhs_nonneg : 0 ≤ B * (4 * A + 72 * G) ^ ((n : ℝ) / 4) :=
      mul_nonneg hB (Real.rpow_nonneg hcomb_nonneg _)
    rw [← pow_le_pow_iff_left₀ hlhs_nonneg hrhs_nonneg (by norm_num : (4 : ℕ) ≠ 0)]
    have hlhs4 : ((Real.sqrt A) ^ (1 + (n : ℝ) / 2)) ^ 4 = A ^ (n + 2) := by
      rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg A)]
      have hexp : (1 + (n : ℝ) / 2) * (4 : ℕ) = ((2 * (n + 2) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast, pow_mul, Real.sq_sqrt hA]
    have hrhs4 : (B * (4 * A + 72 * G) ^ ((n : ℝ) / 4)) ^ 4 =
        B ^ 4 * (4 * A + 72 * G) ^ n := by
      rw [mul_pow, ← Real.rpow_mul_natCast hcomb_nonneg]
      have hexp : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hlhs4, hrhs4]
    exact hpoly
