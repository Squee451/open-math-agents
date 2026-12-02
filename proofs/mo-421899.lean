import OMAStatements.S_mo_421899
import Mathlib

open MeasureTheory

private lemma norm_le_norm_smul_add_iso {n : ℕ}
    (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ‖w‖ = 1)
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (horth : ∀ y, inner ℝ (ι y) w = 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖s • w + ι y‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖s • w + ι y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hw, mul_one,
      inner_smul_left, real_inner_comm, horth y, mul_zero, mul_zero, add_zero, ι.norm_map]
    nlinarith [sq_abs s]
  nlinarith [norm_nonneg y, norm_nonneg (s • w + ι y)]

private lemma integrable_weight (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => (1 + ‖y‖) ^ (-((n + 2 : ℕ) : ℝ))) volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < ((n + 2 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  exact integrable_one_add_norm hdim

private lemma schwartz_one_add_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℝ) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 m
  obtain ⟨Ck, hCk⟩ := f.decay' k m
  have hC0_nn : 0 ≤ C0 := le_trans (by positivity) (hC0 0)
  have hCk_nn : 0 ≤ Ck := le_trans (by positivity) (hCk 0)
  refine ⟨(2 : ℝ) ^ k * (C0 + Ck), by positivity, ?_⟩
  intro x
  have h1x : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max (1 : ℝ) ‖x‖ := by
      have h1 : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
      have h2 : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
      linarith
    have hpow : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (max (1 : ℝ) ‖x‖) ^ k := by
      calc (1 + ‖x‖) ^ k ≤ (2 * max (1 : ℝ) ‖x‖) ^ k :=
            pow_le_pow_left₀ (by linarith [norm_nonneg x]) hmax k
        _ = (2 : ℝ) ^ k * (max (1 : ℝ) ‖x‖) ^ k := mul_pow _ _ _
    have hmaxpow : (max (1 : ℝ) ‖x‖) ^ k ≤ 1 + ‖x‖ ^ k := by
      rcases le_total (1 : ℝ) ‖x‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) k]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  have h0 : ‖iteratedFDeriv ℝ m f x‖ ≤ C0 := by
    have := hC0 x
    simp only [pow_zero, one_mul] at this
    exact this
  have hk : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖ ≤ Ck := hCk x
  calc (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m f x‖
      ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) * ‖iteratedFDeriv ℝ m f x‖ :=
        mul_le_mul_of_nonneg_right h1x (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ m f x‖ + ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (C0 + Ck) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  let k : ℕ := n + 2
  have hint_w : Integrable (fun y : EuclideanSpace ℝ (Fin n) => (1 + ‖y‖) ^ (-(k : ℝ))) volume :=
    integrable_weight n
  have hI_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ)) := by
    apply integral_nonneg
    intro y
    positivity
  obtain ⟨C0, hC0_nn, hC0⟩ := schwartz_one_add_bound f k 0
  have hbound0 : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
      ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
        (∀ y, inner ℝ (ι y) w = 0) →
        ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin n)),
          ‖f (s • w + ι y)‖ ≤ C0 * (1 + ‖y‖) ^ (-(k : ℝ)) := by
    intro w hw ι horth s y
    have hny : ‖y‖ ≤ ‖s • w + ι y‖ := norm_le_norm_smul_add_iso w hw ι horth s y
    have h1y_pos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hpow_le : (1 + ‖y‖) ^ k ≤ (1 + ‖s • w + ι y‖) ^ k :=
      pow_le_pow_left₀ (le_of_lt h1y_pos) (by linarith) k
    have hdec := hC0 (s • w + ι y)
    rw [norm_iteratedFDeriv_zero] at hdec
    have hmul : (1 + ‖y‖) ^ k * ‖f (s • w + ι y)‖ ≤ C0 := by
      calc (1 + ‖y‖) ^ k * ‖f (s • w + ι y)‖
          ≤ (1 + ‖s • w + ι y‖) ^ k * ‖f (s • w + ι y)‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ ≤ C0 := hdec
    have hpow_pos : 0 < (1 + ‖y‖) ^ k := pow_pos h1y_pos k
    rw [Real.rpow_neg (le_of_lt h1y_pos), Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀' hpow_pos).mpr hmul
  constructor
  · refine ⟨C0 * ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ)), ?_⟩
    intro w hw ι horth b
    have hint_f : Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (b • w + ι y)) volume := by
      apply Integrable.mono' (hint_w.const_mul C0)
      · exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (hbound0 w hw ι horth b)
    calc |OMA.S_mo_421899.radonTransform f w ι b|
        = ‖∫ y : EuclideanSpace ℝ (Fin n), f (b • w + ι y)‖ := rfl
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖f (b • w + ι y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), C0 * (1 + ‖y‖) ^ (-(k : ℝ)) :=
          integral_mono hint_f.norm (hint_w.const_mul C0) (hbound0 w hw ι horth b)
      _ = C0 * ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ)) := integral_const_mul C0 _
  · obtain ⟨C, hC0', hC⟩ := schwartz_one_add_bound f k 1
    refine ⟨1, C * (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ))) + 1,
      by norm_num, by positivity, ?_⟩
    intro w hw ι horth b b'
    have hint_s : ∀ s : ℝ, Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (s • w + ι y)) volume := by
      intro s
      apply Integrable.mono' (hint_w.const_mul C0)
      · exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (hbound0 w hw ι horth s)
    have hdiff_bound : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤
          (C * (1 + ‖y‖) ^ (-(k : ℝ))) * |b' - b| := by
      intro y
      let g : ℝ → ℝ := fun s => f (s • w + ι y)
      have hg_diff : ∀ s : ℝ, DifferentiableAt ℝ g s := by
        intro s
        exact (f.differentiableAt).comp s ((differentiableAt_id.smul_const w).add (differentiableAt_const _))
      have hg_deriv : ∀ s : ℝ, ‖deriv g s‖ ≤ C * (1 + ‖y‖) ^ (-(k : ℝ)) := by
        intro s
        have hhd : HasDerivAt (fun t : ℝ => t • w + ι y) w s := by
          simpa using ((hasDerivAt_id s).smul_const w).add_const (ι y)
        have hcomp : HasDerivAt g (fderiv ℝ f (s • w + ι y) w) s :=
          (f.differentiableAt.hasFDerivAt).comp_hasDerivAt s hhd
        rw [hcomp.deriv]
        have hny : ‖y‖ ≤ ‖s • w + ι y‖ := norm_le_norm_smul_add_iso w hw ι horth s y
        have h1y_pos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
        have hpow_le : (1 + ‖y‖) ^ k ≤ (1 + ‖s • w + ι y‖) ^ k :=
          pow_le_pow_left₀ (le_of_lt h1y_pos) (by linarith) k
        have hdec := hC (s • w + ι y)
        rw [norm_iteratedFDeriv_one] at hdec
        have hfw : ‖fderiv ℝ f (s • w + ι y) w‖ ≤ ‖fderiv ℝ f (s • w + ι y)‖ := by
          calc ‖fderiv ℝ f (s • w + ι y) w‖
              ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
            _ = ‖fderiv ℝ f (s • w + ι y)‖ := by rw [hw, mul_one]
        have hmul : (1 + ‖y‖) ^ k * ‖fderiv ℝ f (s • w + ι y) w‖ ≤ C := by
          calc (1 + ‖y‖) ^ k * ‖fderiv ℝ f (s • w + ι y) w‖
              ≤ (1 + ‖y‖) ^ k * ‖fderiv ℝ f (s • w + ι y)‖ :=
                mul_le_mul_of_nonneg_left hfw (by positivity)
            _ ≤ (1 + ‖s • w + ι y‖) ^ k * ‖fderiv ℝ f (s • w + ι y)‖ :=
                mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
            _ ≤ C := hdec
        have hpow_pos : 0 < (1 + ‖y‖) ^ k := pow_pos h1y_pos k
        rw [Real.rpow_neg (le_of_lt h1y_pos), Real.rpow_natCast, ← div_eq_mul_inv]
        exact (le_div_iff₀' hpow_pos).mpr hmul
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => hg_diff s)
        (fun s _ => hg_deriv s) convex_univ (Set.mem_univ b) (Set.mem_univ b')
      simpa [g, Real.norm_eq_abs] using hmvt
    have hsub_int : OMA.S_mo_421899.radonTransform f w ι b' - OMA.S_mo_421899.radonTransform f w ι b =
        ∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y)) := by
      unfold OMA.S_mo_421899.radonTransform
      rw [← integral_sub (hint_s b') (hint_s b)]
    rw [hsub_int, Real.rpow_one]
    calc |∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y))|
        = ‖∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y))‖ := rfl
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖f (b' • w + ι y) - f (b • w + ι y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), (C * (1 + ‖y‖) ^ (-(k : ℝ))) * |b' - b| :=
          integral_mono ((hint_s b').sub (hint_s b)).norm
            ((hint_w.const_mul C).mul_const |b' - b|) hdiff_bound
      _ = (C * ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ))) * |b' - b| := by
          rw [integral_mul_const, integral_const_mul]
      _ ≤ (C * (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(k : ℝ))) + 1) * |b' - b| := by
          nlinarith [abs_nonneg (b' - b)]
