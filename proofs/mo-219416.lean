import OMAStatements.S_mo_219416
import Mathlib

private lemma integral_linear_neg_d2 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (a b u v : ℝ) :
    ∫ t in u..v, (a * t + b) * (-(deriv (deriv f) t)) =
      (-(a * v + b) * deriv f v + a * f v) - (-(a * u + b) * deriv f u + a * f u) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf_diff : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (h1.differentiable (by norm_num) t).hasDerivAt
  have hdf_cont : Continuous (deriv (deriv f)) := by
    have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
    exact (contDiff_succ_iff_deriv (n := 0)).mp hd1 |>.2.2.continuous
  have hdf_diff : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
    exact fun t => (hd1.differentiable (by norm_num) t).hasDerivAt
  have hderiv : ∀ t, HasDerivAt (fun x => -(a * x + b) * deriv f x + a * f x)
      ((a * t + b) * (-(deriv (deriv f) t))) t := by
    intro t
    have hlin : HasDerivAt (fun x => -(a * x + b)) (-a) t := by
      have h1 : HasDerivAt (fun x => a * x + b) (a * 1) t :=
        ((hasDerivAt_id' t).const_mul a).add_const b
      have h2 := h1.fun_neg
      simpa using h2
    have hprod := hlin.fun_mul (hdf_diff t)
    have hterm2 := (hf_diff t).const_mul a
    exact (hprod.fun_add hterm2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => (a * t + b) * (-(deriv (deriv f) t)))
      MeasureTheory.volume u v := by
    apply Continuous.intervalIntegrable
    exact ((continuous_const.mul continuous_id).add continuous_const).mul hdf_cont.neg
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  let G : ℝ → ℝ → ℝ := fun s t =>
    min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
  refine ⟨G, fun _ _ => rfl, ?_, ?_⟩
  · intro f hf hf0 hf1 hdf0 hdf1 s hs
    rcases hs with ⟨hs0, hs1⟩
    have hdf_cont : Continuous (deriv (deriv f)) := by
      have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
      exact (contDiff_succ_iff_deriv (n := 0)).mp hd1 |>.2.2.continuous
    have hG_cont : Continuous (fun t => G s t) := by
      dsimp [G]
      fun_prop
    have hint1 : IntervalIntegrable (fun t => G s t * (-(deriv (deriv f) t)))
        MeasureTheory.volume 0 s :=
      (hG_cont.mul hdf_cont.neg).intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t => G s t * (-(deriv (deriv f) t)))
        MeasureTheory.volume s 1 :=
      (hG_cont.mul hdf_cont.neg).intervalIntegrable s 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    let a1 : ℝ := 1 - s + s * (1 - s) * (1 - 2 * s)
    let b1 : ℝ := -(s * (1 - s) ^ 2)
    have hI1 : ∫ t in (0 : ℝ)..s, G s t * (-(deriv (deriv f) t)) =
        ∫ t in (0 : ℝ)..s, (a1 * t + b1) * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs0] at ht
      dsimp [G, a1, b1]
      rw [min_eq_right ht.2]
      ring
    let a2 : ℝ := -s + s * (1 - s) * (1 - 2 * s)
    let b2 : ℝ := s - s * (1 - s) ^ 2
    have hI2 : ∫ t in s..1, G s t * (-(deriv (deriv f) t)) =
        ∫ t in s..1, (a2 * t + b2) * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs1] at ht
      dsimp [G, a2, b2]
      rw [min_eq_left ht.1]
      ring
    rw [hI1, hI2, integral_linear_neg_d2 f hf a1 b1 0 s, integral_linear_neg_d2 f hf a2 b2 s 1,
      hf0, hf1, hdf0, hdf1]
    dsimp [a1, b1, a2, b2]
    ring
  · intro t ht
    rcases ht with ⟨ht0, ht1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [G]
      rw [min_eq_left (le_of_lt ht0)]
      ring
    · dsimp [G]
      rw [min_eq_right (le_of_lt ht1)]
      ring
    · let P0 : ℝ → ℝ := fun s => s - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
      have hP0 : HasDerivAt P0 0 0 := by
        have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' 0
        have h1ms : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hid
        have h1m2s : HasDerivAt (fun s : ℝ => 1 - 2 * s) (0 - 2 * 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hid.const_mul 2)
        have hd := (((hid.fun_sub (hid.mul_const t)).fun_sub
          (hid.fun_mul (h1ms.fun_pow 2))).fun_add
          (((hid.fun_mul h1ms).fun_mul h1m2s).mul_const t))
        exact hd.congr_deriv (by norm_num)
      have heq : (fun s => G s t) =ᶠ[nhdsWithin 0 (Set.Icc 0 1)] P0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht0)] with s hs
        dsimp [G, P0]
        rw [min_eq_left (le_of_lt hs)]
      exact hP0.hasDerivWithinAt.congr_of_eventuallyEq heq (by dsimp [G, P0]; rw [min_eq_left (le_of_lt ht0)])
    · let P1 : ℝ → ℝ := fun s => t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t
      have hP1 : HasDerivAt P1 0 1 := by
        have hid : HasDerivAt (fun s : ℝ => s) 1 1 := hasDerivAt_id' 1
        have h1ms : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) 1 :=
          (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hid
        have h1m2s : HasDerivAt (fun s : ℝ => 1 - 2 * s) (0 - 2 * 1) 1 :=
          (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hid.const_mul 2)
        have hd := ((((hasDerivAt_const (1 : ℝ) t).fun_sub (hid.mul_const t)).fun_sub
          (hid.fun_mul (h1ms.fun_pow 2))).fun_add
          (((hid.fun_mul h1ms).fun_mul h1m2s).mul_const t))
        exact hd.congr_deriv (by norm_num)
      have heq : (fun s => G s t) =ᶠ[nhdsWithin 1 (Set.Icc 0 1)] P1 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht1)] with s hs
        dsimp [G, P1]
        rw [min_eq_right (le_of_lt hs)]
      exact hP1.hasDerivWithinAt.congr_of_eventuallyEq heq (by dsimp [G, P1]; rw [min_eq_right (le_of_lt ht1)])
