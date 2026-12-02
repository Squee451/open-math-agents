import OMAStatements.S_mo_212581
import Mathlib

open MeasureTheory

private lemma distKer_sum_eq (φ : ℝ → ℝ) (x : ℝ) :
    (∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv (k : ℕ) (fun t => (![fun _ : ℝ => (0 : ℝ), fun t : ℝ => t] k) t * φ t) x) =
      -deriv (fun t => t * φ t) x := by
  rw [Fin.sum_univ_two]
  simp [iteratedDeriv_one]

private lemma const_of_zero_on_Ioo (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1))
    (hder : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x * deriv v x = 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, v x = v 0 := by
  have hcont : ContinuousOn v (Set.Icc (-1) 1) := hv.continuousOn
  have hdiff_neg : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt v 0 x := by
    intro x hx
    have hmem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
    have hda : DifferentiableAt ℝ v x :=
      (hv.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
    have hmul := hder x hmem
    have hdx : deriv v x = 0 := by
      rcases mul_eq_zero.mp hmul with hx0 | hd0
      · linarith [hx.2]
      · exact hd0
    simpa [hdx] using hda.hasDerivAt
  have hdiff_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v 0 x := by
    intro x hx
    have hmem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans (by norm_num) hx.1, hx.2⟩
    have hda : DifferentiableAt ℝ v x :=
      (hv.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
    have hmul := hder x hmem
    have hdx : deriv v x = 0 := by
      rcases mul_eq_zero.mp hmul with hx0 | hd0
      · linarith [hx.1]
      · exact hd0
    simpa [hdx] using hda.hasDerivAt
  have hneg : ∀ x ∈ Set.Icc (-1 : ℝ) 0, v x = v 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
    · have hlt : x < 0 := lt_of_le_of_ne hx.2 hx0
      have hcont_sub : ContinuousOn v (Set.Icc x 0) :=
        hcont.mono (fun y hy => ⟨le_trans hx.1 hy.1, le_trans hy.2 (by norm_num)⟩)
      have hdiff_sub : ∀ y ∈ Set.Ioo x 0, HasDerivAt v 0 y :=
        fun y hy => hdiff_neg y ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) hlt hcont_sub hdiff_sub
      have : v 0 - v x = 0 := by
        have hne : (0 : ℝ) - x ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = v 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
    · have hlt : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hcont_sub : ContinuousOn v (Set.Icc 0 x) :=
        hcont.mono (fun y hy => ⟨le_trans (by norm_num) hy.1, le_trans hy.2 hx.2⟩)
      have hdiff_sub : ∀ y ∈ Set.Ioo 0 x, HasDerivAt v 0 y :=
        fun y hy => hdiff_pos y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) hlt hcont_sub hdiff_sub
      have : v x - v 0 = 0 := by
        have hne : x - 0 ≠ 0 := by linarith
        exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  intro x hx
  by_cases hx0 : x ≤ 0
  · exact hneg x ⟨hx.1, hx0⟩
  · exact hpos x ⟨le_of_not_ge hx0, hx.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro hall
  let c : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun x => x]
  have hc : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (c k) := by
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_id
  let u : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun _ => (1 : ℝ))
  have hu_ker : OMA.S_mo_212581.InDistKer (-1) 1 c u := by
    refine ⟨?_, ?_⟩
    · have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
      have hbound : ∀ᵐ x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), ‖u x‖ ≤ (1 : ℝ) := by
        filter_upwards with x
        by_cases hx : 0 ≤ x <;> simp [u, hx]
      exact MemLp.of_bound hmeas 1 hbound
    · intro φ hφ _ hsupp
      dsimp only [c]
      simp_rw [distKer_sum_eq]
      have hφ1 : φ 1 = 0 := by
        by_contra hne
        have hmem : (1 : ℝ) ∈ tsupport φ := subset_tsupport φ hne
        have := hsupp hmem
        linarith [this.2]
      have hd_cont : Continuous (fun t => deriv (fun s => s * φ s) t) := by
        have hprod : ContDiff ℝ 1 (fun s : ℝ => s * φ s) :=
          contDiff_id.mul (hφ.of_le (by simp))
        exact ((contDiff_succ_iff_deriv (n := 0)).mp hprod).2.2.continuous
      have hint1 : IntervalIntegrable (fun x => u x * (-deriv (fun t => t * φ t) x)) volume (-1) 0 := by
        have heq : Set.EqOn (fun x => u x * (-deriv (fun t => t * φ t) x)) (fun _ => 0)
            (Set.Ioo (-1 : ℝ) 0) := by
          intro x hx
          have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr hx.2
          simp [u, hnot]
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          (by
            change ∀ᵐ x ∂(volume.restrict (Set.uIoc (-1 : ℝ) 0)), _
            rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
            filter_upwards [ae_iff.mpr (by
              have : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
              rw [this]; exact measure_singleton 0)] with x hx0 hmem
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hmem
            exact (heq ⟨hmem.1, lt_of_le_of_ne hmem.2 hx0⟩).symm)
      have hint2 : IntervalIntegrable (fun x => u x * (-deriv (fun t => t * φ t) x)) volume 0 1 := by
        have hcont_neg : IntervalIntegrable (fun x => -deriv (fun t => t * φ t) x) volume 0 1 :=
          hd_cont.neg.intervalIntegrable 0 1
        refine hcont_neg.congr_ae ?_
        change ∀ᵐ x ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with x hx
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx.1
        simp [u, hx0]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hI1 : ∫ x in (-1 : ℝ)..0, u x * (-deriv (fun t => t * φ t) x) = 0 := by
        trans (∫ _x in (-1 : ℝ)..0, (0 : ℝ))
        · apply intervalIntegral.integral_congr_ae
          filter_upwards [ae_iff.mpr (by
            have : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
            rw [this]; exact measure_singleton 0)] with x hx0 hmem
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hmem
          have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr (lt_of_le_of_ne hmem.2 hx0)
          simp [u, hnot]
        · exact intervalIntegral.integral_zero
      have hI2 : ∫ x in (0 : ℝ)..1, u x * (-deriv (fun t => t * φ t) x) = 0 := by
        have hcongr : ∫ x in (0 : ℝ)..1, u x * (-deriv (fun t => t * φ t) x) =
            ∫ x in (0 : ℝ)..1, -deriv (fun t => t * φ t) x := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
          simp [u, hx.1]
        rw [hcongr, intervalIntegral.integral_neg]
        have hftc : ∫ x in (0 : ℝ)..1, deriv (fun t => t * φ t) x = 1 * φ 1 - 0 * φ 0 := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * φ t)
          · intro x _
            have hprod : ContDiff ℝ 1 (fun s : ℝ => s * φ s) :=
              contDiff_id.mul (hφ.of_le (by simp))
            exact (hprod.differentiable (by norm_num) x).hasDerivAt
          · exact hd_cont.intervalIntegrable 0 1
        rw [hftc, hφ1]
        ring
      rw [hI1, hI2, add_zero]
  obtain ⟨v, hv_smooth, hv_ker, hv_lt⟩ := hall (-1) 1 (by norm_num) 1 c hc u hu_ker (1 / 2) (by norm_num)
  have hder : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x * deriv v x = 0 := by
    intro x0 hx0
    by_contra hne
    have hcont_xdv : ContinuousOn (fun x => x * deriv v x) (Set.Ioo (-1 : ℝ) 1) := by
      have hv_open : ContDiffOn ℝ 1 v (Set.Ioo (-1 : ℝ) 1) :=
        (hv_smooth.of_le (by simp)).mono Set.Ioo_subset_Icc_self
      have hdv_cont : ContinuousOn (deriv v) (Set.Ioo (-1 : ℝ) 1) :=
        (hv_open.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn
      exact continuous_id.continuousOn.mul hdv_cont
    let g : ℝ → ℝ := fun x => x * deriv v x
    have hgt : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ 0 < sgn * g x0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-1, Or.inr rfl, by nlinarith⟩
      · exact ⟨1, Or.inl rfl, by nlinarith⟩
    obtain ⟨sgn, _, hsgn_pos⟩ := hgt
    have hopen : IsOpen {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < sgn * g x} := by
      have hcont_at : ContinuousOn (fun x => sgn * g x) (Set.Ioo (-1 : ℝ) 1) :=
        continuousOn_const.mul hcont_xdv
      exact hcont_at.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x0 ⟨hx0, hsgn_pos⟩
    let B : ContDiffBump x0 := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) B := B.contDiff
    have hB_supp : tsupport B ⊆ Set.Ioo (-1 : ℝ) 1 := by
      intro x hx
      have hmem : x ∈ Metric.closedBall x0 (r / 2) := by
        rw [B.tsupport_eq] at hx
        exact hx
      have hball : x ∈ Metric.ball x0 r := by
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hmem
        linarith
      exact (hr_sub hball).1
    have hB_comp : HasCompactSupport B := B.hasCompactSupport
    have hzero := hv_ker.2 B hB_smooth hB_comp hB_supp
    dsimp only [c] at hzero
    simp_rw [distKer_sum_eq] at hzero
    -- Integration by parts on [-1, 1]
    have hIBP : ∫ x in (-1 : ℝ)..1, v x * (-deriv (fun t => t * B t) x) =
        ∫ x in (-1 : ℝ)..1, g x * B x := by
      have hB_zero : ∀ x, x ∉ Set.Ioo (-1 : ℝ) 1 → B x = 0 := by
        intro x hx
        by_contra hneB
        exact hx (hB_supp (subset_tsupport B hneB))
      have hB_m1 : B (-1) = 0 := hB_zero (-1) (by simp)
      have hB_p1 : B 1 = 0 := hB_zero 1 (by simp)
      have hprod_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt (fun t => v t * (t * B t))
            (deriv v x * (x * B x) + v x * deriv (fun t => t * B t) x) x := by
        intro x hx
        have hv_da : HasDerivAt v (deriv v x) x :=
          ((hv_smooth.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
        have htb_da : HasDerivAt (fun t => t * B t) (deriv (fun t => t * B t) x) x := by
          have hprod : ContDiff ℝ 1 (fun t : ℝ => t * B t) :=
            contDiff_id.mul (hB_smooth.of_le (by simp))
          exact (hprod.differentiable (by norm_num) x).hasDerivAt
        exact hv_da.mul htb_da
      -- Use a subinterval [a', b'] containing tsupport B inside (-1, 1)
      let a' : ℝ := max (-1 + (x0 + 1) / 2) (x0 - r)
      have h_ftc : ∫ x in (-1 : ℝ)..1,
          (deriv v x * (x * B x) + v x * deriv (fun t => t * B t) x) = 0 := by
        have hcont_all : ContinuousOn (fun t => v t * (t * B t)) (Set.Icc (-1 : ℝ) 1) :=
          hv_smooth.continuousOn.mul (continuous_id.mul hB_smooth.continuous).continuousOn
        have hint_sum : IntervalIntegrable
            (fun x => deriv v x * (x * B x) + v x * deriv (fun t => t * B t) x) volume (-1) 1 := by
          have h1 : ContinuousOn (fun x => deriv v x * (x * B x)) (Set.Icc (-1 : ℝ) 1) := by
            intro x hx
            by_cases hxin : x ∈ Set.Ioo (-1 : ℝ) 1
            · have hv_open : ContDiffOn ℝ 1 v (Set.Ioo (-1 : ℝ) 1) :=
                (hv_smooth.of_le (by simp)).mono Set.Ioo_subset_Icc_self
              have hdv_c : ContinuousAt (deriv v) x :=
                (hv_open.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn.continuousAt
                  (Ioo_mem_nhds hxin.1 hxin.2)
              exact (hdv_c.mul (continuous_id.continuousAt.mul hB_smooth.continuous.continuousAt)).continuousWithinAt
            · have hnot : x ∉ tsupport B := fun h => hxin (hB_supp h)
              have hev : (fun y => deriv v y * (y * B y)) =ᶠ[nhds x] (fun _ => 0) := by
                have hopen_c : IsOpen (tsupport B)ᶜ := (isClosed_tsupport (B : ℝ → ℝ)).isOpen_compl
                filter_upwards [hopen_c.mem_nhds hnot] with y hy
                have hBy : B y = 0 := image_eq_zero_of_notMem_tsupport hy
                simp [hBy]
              exact (continuousAt_const.congr hev.symm).continuousWithinAt
          have h2 : ContinuousOn (fun x => v x * deriv (fun t => t * B t) x) (Set.Icc (-1 : ℝ) 1) := by
            have hprod : ContDiff ℝ 1 (fun s : ℝ => s * B s) :=
              contDiff_id.mul (hB_smooth.of_le (by simp))
            have hd_c : Continuous (deriv (fun s : ℝ => s * B s)) :=
              ((contDiff_succ_iff_deriv (n := 0)).mp hprod).2.2.continuous
            exact hv_smooth.continuousOn.mul hd_c.continuousOn
          exact (h1.add h2).intervalIntegrable_of_Icc (by norm_num)
        have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
          hcont_all hprod_deriv hint_sum
        rw [hval, hB_m1, hB_p1]
        ring
      have h1_int : IntervalIntegrable (fun x => deriv v x * (x * B x)) volume (-1) 1 := by
        have h1 : ContinuousOn (fun x => deriv v x * (x * B x)) (Set.Icc (-1 : ℝ) 1) := by
          intro x hx
          by_cases hxin : x ∈ Set.Ioo (-1 : ℝ) 1
          · have hv_open : ContDiffOn ℝ 1 v (Set.Ioo (-1 : ℝ) 1) :=
              (hv_smooth.of_le (by simp)).mono Set.Ioo_subset_Icc_self
            have hdv_c : ContinuousAt (deriv v) x :=
              (hv_open.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn.continuousAt
                (Ioo_mem_nhds hxin.1 hxin.2)
            exact (hdv_c.mul (continuous_id.continuousAt.mul hB_smooth.continuous.continuousAt)).continuousWithinAt
          · have hnot : x ∉ tsupport B := fun h => hxin (hB_supp h)
            have hev : (fun y => deriv v y * (y * B y)) =ᶠ[nhds x] (fun _ => 0) := by
              have hopen_c : IsOpen (tsupport B)ᶜ := (isClosed_tsupport (B : ℝ → ℝ)).isOpen_compl
              filter_upwards [hopen_c.mem_nhds hnot] with y hy
              have hBy : B y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hBy]
            exact (continuousAt_const.congr hev.symm).continuousWithinAt
        exact h1.intervalIntegrable_of_Icc (by norm_num)
      have h2_int : IntervalIntegrable (fun x => v x * deriv (fun t => t * B t) x) volume (-1) 1 := by
        have hprod : ContDiff ℝ 1 (fun s : ℝ => s * B s) :=
          contDiff_id.mul (hB_smooth.of_le (by simp))
        have hd_c : Continuous (deriv (fun s : ℝ => s * B s)) :=
          ((contDiff_succ_iff_deriv (n := 0)).mp hprod).2.2.continuous
        exact (hv_smooth.continuousOn.mul hd_c.continuousOn).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_add h1_int h2_int] at h_ftc
      have hrew : (∫ x in (-1 : ℝ)..1, v x * (-deriv (fun t => t * B t) x)) =
          -(∫ x in (-1 : ℝ)..1, v x * deriv (fun t => t * B t) x) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro x _; ring
      have hrew2 : (∫ x in (-1 : ℝ)..1, deriv v x * (x * B x)) =
          ∫ x in (-1 : ℝ)..1, g x * B x := by
        apply intervalIntegral.integral_congr
        intro x _; dsimp [g]; ring
      linarith
    rw [hIBP] at hzero
    have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, sgn * (g x * B x) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hnonneg : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, 0 ≤ sgn * (g x * B x) := by
        intro x _
        by_cases hxB : x ∈ Metric.ball x0 r
        · have hgpos : 0 < sgn * g x := (hr_sub hxB).2
          have hBnn : 0 ≤ B x := B.nonneg
          nlinarith
        · have hB0 : B x = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hmem
            rw [B.tsupport_eq] at hmem
            apply hxB
            rw [Metric.mem_ball]
            rw [Metric.mem_closedBall] at hmem
            dsimp [B] at hmem
            linarith
          simp [hB0]
      have hcont_integrand : ContinuousOn (fun x => sgn * (g x * B x)) (Set.Icc (-1 : ℝ) 1) := by
        intro x _
        by_cases hxin : x ∈ Set.Ioo (-1 : ℝ) 1
        · have hv_open : ContDiffOn ℝ 1 v (Set.Ioo (-1 : ℝ) 1) :=
            (hv_smooth.of_le (by simp)).mono Set.Ioo_subset_Icc_self
          have hdv_c : ContinuousAt (deriv v) x :=
            (hv_open.deriv_of_isOpen isOpen_Ioo (m := 0) (by norm_num)).continuousOn.continuousAt
              (Ioo_mem_nhds hxin.1 hxin.2)
          exact (continuousAt_const.mul ((continuous_id.continuousAt.mul hdv_c).mul
            hB_smooth.continuous.continuousAt)).continuousWithinAt
        · have hnot : x ∉ tsupport B := fun h => hxin (hB_supp h)
          have hev : (fun y => sgn * (g y * B y)) =ᶠ[nhds x] (fun _ => 0) := by
            have hopen_c : IsOpen (tsupport B)ᶜ := (isClosed_tsupport (B : ℝ → ℝ)).isOpen_compl
            filter_upwards [hopen_c.mem_nhds hnot] with y hy
            have hBy : B y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [hBy]
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
      have hval_x0 : 0 < sgn * (g x0 * B x0) := by
        rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith : 0 ≤ r / 4))]
        linarith
      have hca : ContinuousAt (fun x => sgn * (g x * B x)) x0 :=
        hcont_integrand.continuousAt (Icc_mem_nhds hx0.1 hx0.2)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hca (sgn * (g x0 * B x0) / 2) (by linarith)
      let δ' : ℝ := min δ (min (x0 + 1) (1 - x0)) / 2
      have hδ'_pos : 0 < δ' := by
        dsimp [δ']
        have : 0 < min (x0 + 1) (1 - x0) := lt_min (by linarith [hx0.1]) (by linarith [hx0.2])
        have : 0 < min δ (min (x0 + 1) (1 - x0)) := lt_min hδ_pos this
        linarith
      have hsub_ioc : Set.Ioc (x0 - δ') (x0 + δ') ⊆ Set.Ioc (-1 : ℝ) 1 := by
        intro x hx
        have h1 : δ' ≤ (x0 + 1) / 2 := by
          dsimp [δ']
          have := min_le_right δ (min (x0 + 1) (1 - x0))
          have := min_le_left (x0 + 1) (1 - x0)
          linarith
        have h2 : δ' ≤ (1 - x0) / 2 := by
          dsimp [δ']
          have := min_le_right δ (min (x0 + 1) (1 - x0))
          have := min_le_right (x0 + 1) (1 - x0)
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hge_half : ∀ x ∈ Set.Ioc (x0 - δ') (x0 + δ'),
          sgn * (g x0 * B x0) / 2 ≤ sgn * (g x * B x) := by
        intro x hx
        have hdist : dist x x0 < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : δ' ≤ δ / 2 := by
            dsimp [δ']
            linarith [min_le_left δ (min (x0 + 1) (1 - x0))]
          constructor <;> linarith [hx.1, hx.2]
        have hclose := hδ hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      have hint_ioc : IntegrableOn (fun x => sgn * (g x * B x)) (Set.Ioc (-1 : ℝ) 1) volume :=
        (hcont_integrand.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono1 : ∫ x in Set.Ioc (x0 - δ') (x0 + δ'), (sgn * (g x0 * B x0) / 2) ≤
          ∫ x in Set.Ioc (x0 - δ') (x0 + δ'), sgn * (g x * B x) := by
        apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hint_ioc.mono_set hsub_ioc) measurableSet_Ioc hge_half
      have hmono2 : ∫ x in Set.Ioc (x0 - δ') (x0 + δ'), sgn * (g x * B x) ≤
          ∫ x in Set.Ioc (-1 : ℝ) 1, sgn * (g x * B x) := by
        apply setIntegral_mono_set hint_ioc
        · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnonneg)
        · exact Filter.Eventually.of_forall hsub_ioc
      have hconst_val : ∫ _x in Set.Ioc (x0 - δ') (x0 + δ'), (sgn * (g x0 * B x0) / 2) =
          (2 * δ') * (sgn * (g x0 * B x0) / 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hpos_lhs : 0 < (2 * δ') * (sgn * (g x0 * B x0) / 2) := by positivity
      linarith
    have hzero_sgn : ∫ x in (-1 : ℝ)..1, sgn * (g x * B x) = 0 := by
      rw [intervalIntegral.integral_const_mul, hzero, mul_zero]
    linarith
  have hv_const : ∀ x ∈ Set.Icc (-1 : ℝ) 1, v x = v 0 := const_of_zero_on_Ioo v hv_smooth hder
  let c0 : ℝ := v 0
  have hint_sq : ∫ x in (-1 : ℝ)..1, (u x - v x) ^ 2 = c0 ^ 2 + (1 - c0) ^ 2 := by
    have hcongr : ∫ x in (-1 : ℝ)..1, (u x - v x) ^ 2 = ∫ x in (-1 : ℝ)..1, (u x - c0) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      dsimp only
      rw [hv_const x hx]
    rw [hcongr]
    have hi1 : IntervalIntegrable (fun x => (u x - c0) ^ 2) volume (-1) 0 := by
      refine (intervalIntegrable_const (c := c0 ^ 2)).congr_ae ?_
      change ∀ᵐ x ∂(volume.restrict (Set.uIoc (-1 : ℝ) 0)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_iff.mpr (by
        have : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
        rw [this]; exact measure_singleton 0)] with x hx0 hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hmem
      have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr (lt_of_le_of_ne hmem.2 hx0)
      simp [u, hnot]
    have hi2 : IntervalIntegrable (fun x => (u x - c0) ^ 2) volume 0 1 := by
      refine (intervalIntegrable_const (c := (1 - c0) ^ 2)).congr_ae ?_
      change ∀ᵐ x ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      have hx0 : (0 : ℝ) ≤ x := le_of_lt hmem.1
      simp [u, hx0]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h1 : ∫ x in (-1 : ℝ)..0, (u x - c0) ^ 2 = c0 ^ 2 := by
      have hc1 : ∫ x in (-1 : ℝ)..0, (u x - c0) ^ 2 = ∫ _x in (-1 : ℝ)..0, c0 ^ 2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_iff.mpr (by
          have : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
          rw [this]; exact measure_singleton 0)] with x hx0 hmem
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hmem
        have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr (lt_of_le_of_ne hmem.2 hx0)
        simp [u, hnot]
      rw [hc1, intervalIntegral.integral_const]
      norm_num
    have h2 : ∫ x in (0 : ℝ)..1, (u x - c0) ^ 2 = (1 - c0) ^ 2 := by
      have hc2 : ∫ x in (0 : ℝ)..1, (u x - c0) ^ 2 = ∫ _x in (0 : ℝ)..1, (1 - c0) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        simp [u, hx.1]
      rw [hc2, intervalIntegral.integral_const]
      norm_num
    rw [h1, h2]
  rw [hint_sq] at hv_lt
  nlinarith [sq_nonneg (2 * c0 - 1)]
