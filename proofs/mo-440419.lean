import OMAStatements.S_mo_440419
import Mathlib

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    MeasureTheory.integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    congr 1
    rw [abs_of_nonpos (Set.mem_Iic.mp hx)]
    ring
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    dsimp only
    congr 1
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]

private lemma integrable_exp_neg_mul_norm (d : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖ξ‖)) := by
  let c : ℝ := t / ((d : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hdom : MeasureTheory.Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => ∏ i : Fin d, Real.exp (-c * |ξ i|)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    exact MeasureTheory.Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_abs hc)
  have hmeas : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖ξ‖)) := by
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i : Fin d, |ξ i| ≤ (d : ℝ) * ‖ξ‖ := by
    calc
      ∑ i : Fin d, |ξ i| ≤ ∑ _i : Fin d, ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
      _ = (d : ℝ) * ‖ξ‖ := by simp
  have hsum' : c * ∑ i : Fin d, |ξ i| ≤ t * ‖ξ‖ := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hle : ∑ i : Fin d, |ξ i| ≤ ((d : ℝ) + 1) * ‖ξ‖ := by
      nlinarith [norm_nonneg ξ]
    calc
      c * ∑ i : Fin d, |ξ i| ≤ c * (((d : ℝ) + 1) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hle hc.le
      _ = t * ‖ξ‖ := by
        dsimp [c]
        field_simp [hd1.ne']
  have hneg : ∑ i : Fin d, (-c * |ξ i|) = -(c * ∑ i : Fin d, |ξ i|) := by
    simp [Finset.mul_sum, neg_mul]
  linarith

private lemma exp_neg_mul_rpow_le {d : ℕ} {t s : ℝ} (ht : 0 < t) (hs : (1 / 2 : ℝ) ≤ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-t * ‖ξ‖ ^ (2 * s)) ≤ Real.exp t * Real.exp (-t * ‖ξ‖) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
  · have h0 : 0 ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_nonneg (norm_nonneg ξ) _
    nlinarith
  · have h1 : ‖ξ‖ ≤ ‖ξ‖ ^ (2 * s) := by
      calc
        ‖ξ‖ = ‖ξ‖ ^ (1 : ℝ) := (Real.rpow_one ‖ξ‖).symm
        _ ≤ ‖ξ‖ ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le hξ.le (by linarith)
    nlinarith

private lemma integrable_integrand {d : ℕ} {t s : ℝ} (ht : 0 < t) (hs : (1 / 2 : ℝ) ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ)) := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ)) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))
    · refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ?_))
      exact continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
  refine ((integrable_exp_neg_mul_norm d ht).const_mul (Real.exp t)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_rpow_le ht hs ξ

private lemma P_one_eq_heat (d : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_440419.P d 1 t x = ((OMA.S_mo_440419.heat d t x : ℝ) : ℂ) := by
  unfold OMA.S_mo_440419.P OMA.S_mo_440419.heat
  have hint_eq : (∫ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
    congr 1 with ξ
    rw [mul_one, Real.rpow_two, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint_eq]
  have hb : 0 < (t : ℂ).re := by simpa using ht
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I x]
  rw [Fintype.card_fin]
  have hexp : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [Complex.I_sq]
    push_cast
    ring
  have hpow : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    have hd2 : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hd2, ← Complex.ofReal_cpow (by positivity)]
  rw [hexp, hpow]
  have hpre : (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d = ((((2 * Real.pi)⁻¹ ^ d : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hpre, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc]
  congr 1
  have h1 : ((2 * Real.pi)⁻¹) ^ d = (((2 * Real.pi)⁻¹ ^ 2)) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 * Real.pi)⁻¹) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (2 * Real.pi)⁻¹ ^ 2 * (Real.pi / t) = (4 * Real.pi * t)⁻¹ := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  rw [h2, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]

private lemma norm_P_sub_le {d : ℕ} {t s : ℝ} (ht : 0 < t) (hs : (1 / 2 : ℝ) ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖OMA.S_mo_440419.P d s t x - OMA.S_mo_440419.P d 1 t x‖ ≤
      (2 * Real.pi)⁻¹ ^ d *
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          ‖Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))‖ := by
  unfold OMA.S_mo_440419.P
  rw [← mul_sub, norm_mul]
  have hpre : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d‖ = (2 * Real.pi)⁻¹ ^ d := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpre]
  gcongr
  rw [← MeasureTheory.integral_sub (integrable_integrand ht hs x)
    (integrable_integrand ht (by norm_num) x)]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1 with ξ
  rw [← mul_sub, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real]

theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ξ =>
    ‖Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))‖
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ =>
    2 * (Real.exp t * Real.exp (-t * ‖ξ‖))
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsLT (by norm_num)
  have hF_meas : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      MeasureTheory.AEStronglyMeasurable (F s) MeasureTheory.volume := by
    filter_upwards [hIoo] with s hs
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.norm (Continuous.sub ?_ ?_)
    · refine Real.continuous_exp.comp (continuous_const.mul ?_)
      exact continuous_norm.rpow_const (fun _ => Or.inr (by linarith [hs.1]))
    · refine Real.continuous_exp.comp (continuous_const.mul ?_)
      exact continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))
  have h_bound : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ‖F s ξ‖ ≤ bound ξ := by
    filter_upwards [hIoo] with s hs
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp only [F, bound]
    rw [norm_norm]
    have h1 := exp_neg_mul_rpow_le ht hs.1.le ξ
    have h2 := exp_neg_mul_rpow_le ht (by norm_num : (1 / 2 : ℝ) ≤ 1) ξ
    calc
      ‖Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))‖
        ≤ ‖Real.exp (-t * ‖ξ‖ ^ (2 * s))‖ + ‖Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))‖ :=
          norm_sub_le _ _
      _ = Real.exp (-t * ‖ξ‖ ^ (2 * s)) + Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ 2 * (Real.exp t * Real.exp (-t * ‖ξ‖)) := by linarith
  have bound_integrable : MeasureTheory.Integrable bound :=
    ((integrable_exp_neg_mul_norm d ht).const_mul (Real.exp t)).const_mul 2
  have h_lim : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun s => F s ξ) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    by_cases hξ : ‖ξ‖ = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hIoo] with s hs
      dsimp only [F]
      have hs0 : 2 * s ≠ 0 := by linarith [hs.1]
      rw [hξ, Real.zero_rpow hs0, Real.zero_rpow (by norm_num), sub_self, norm_zero]
    · have hcont : ContinuousAt (fun s : ℝ => F s ξ) 1 := by
        have h1 : ContinuousAt (fun s : ℝ => ‖ξ‖ ^ (2 * s)) 1 :=
          ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id) (Or.inl hξ)
        have h2 : ContinuousAt (fun s : ℝ => Real.exp (-t * ‖ξ‖ ^ (2 * s))) 1 :=
          (continuousAt_const.mul h1).rexp
        exact (h2.sub continuousAt_const).norm
      have hval : F 1 ξ = 0 := by
        dsimp only [F]
        rw [sub_self, norm_zero]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto (fun s => ∫ ξ, F s ξ)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    simpa using MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      hF_meas h_bound bound_integrable h_lim
  have htend' : Filter.Tendsto (fun s => (2 * Real.pi)⁻¹ ^ d * ∫ ξ, F s ξ)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    simpa using htend.const_mul ((2 * Real.pi)⁻¹ ^ d)
  have hlt : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (2 * Real.pi)⁻¹ ^ d * (∫ ξ, F s ξ) < ε :=
    (tendsto_order.1 htend').2 ε hε
  filter_upwards [hIoo, hlt] with s hs hs_lt x
  rw [← P_one_eq_heat d ht x]
  exact (norm_P_sub_le ht hs.1.le x).trans_lt hs_lt
