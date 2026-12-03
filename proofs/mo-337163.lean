import OMAStatements.S_mo_337163
import Mathlib

namespace Mo337163Proof

open scoped MatrixGroups ModularForm

noncomputable def jfac (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : ℂ :=
  ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma jfac_eq_denom (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    jfac γ τ = UpperHalfPlane.denom γ τ := by
  simp [jfac, UpperHalfPlane.denom]

lemma jfac_ne_zero (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : jfac γ τ ≠ 0 := by
  rw [jfac_eq_denom]
  exact UpperHalfPlane.denom_ne_zero γ τ

noncomputable def sjfac (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : ℂ :=
  (jfac γ τ) ^ (1 / 2 : ℂ)

lemma sjfac_ne_zero (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : sjfac γ τ ≠ 0 := by
  rw [sjfac, Complex.cpow_def_of_ne_zero (jfac_ne_zero γ τ)]
  exact Complex.exp_ne_zero _

lemma sjfac_pow_24 (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    (sjfac γ τ) ^ 24 = (jfac γ τ) ^ 12 := by
  have hz : jfac γ τ ≠ 0 := jfac_ne_zero γ τ
  rw [sjfac, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  have h1 : (24 : ℕ) * (Complex.log (jfac γ τ) * (1 / 2 : ℂ)) =
      (12 : ℕ) * Complex.log (jfac γ τ) := by
    push_cast
    ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_log hz]

lemma continuous_jfac (γ : SL(2, ℤ)) : Continuous (jfac γ) :=
  (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const

lemma continuous_sjfac (γ : SL(2, ℤ)) : Continuous (sjfac γ) := by
  by_cases hc : γ 1 0 = 0
  · have hconst : sjfac γ = fun _ => (((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) := by
      ext τ
      simp [sjfac, jfac, hc]
    rw [hconst]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro τ
    have him : (jfac γ τ).im ≠ 0 := by
      simp only [jfac, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_ne_zero
    have hfun : sjfac γ = Complex.sqrt ∘ jfac γ := by
      ext z
      simp [sjfac, Complex.sqrt, one_div]
    rw [hfun]
    exact (Complex.continuousAt_sqrt (Or.inr him)).comp (continuous_jfac γ).continuousAt

lemma continuous_eta_uhp : Continuous (fun τ : UpperHalfPlane => ModularForm.eta (τ : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).continuousAt.comp
    UpperHalfPlane.continuous_coe.continuousAt

lemma continuous_sl_smul (γ : SL(2, ℤ)) : Continuous (fun τ : UpperHalfPlane => γ • τ) :=
  continuous_const_smul (γ : GL (Fin 2) ℝ)

noncomputable def etaRatio (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : ℂ :=
  ModularForm.eta ((γ • τ : UpperHalfPlane) : ℂ) / (sjfac γ τ * ModularForm.eta (τ : ℂ))

lemma continuous_etaRatio (γ : SL(2, ℤ)) : Continuous (etaRatio γ) := by
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_eta_uhp.comp (continuous_sl_smul γ)
  · exact (continuous_sjfac γ).mul continuous_eta_uhp
  · intro τ
    exact mul_ne_zero (sjfac_ne_zero γ τ) (ModularForm.eta_ne_zero τ.2)

lemma eta_smul_pow_24 (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    ModularForm.eta ((γ • τ : UpperHalfPlane) : ℂ) ^ 24 =
      (jfac γ τ) ^ 12 * ModularForm.eta (τ : ℂ) ^ 24 := by
  have hinv : (ModularForm.discriminant ∣[(12 : ℤ)] γ) = ModularForm.discriminant :=
    SlashInvariantForm.slash_action_generators_SL2Z
      ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant γ
  have hτ : (ModularForm.discriminant ∣[(12 : ℤ)] γ) τ = ModularForm.discriminant τ :=
    congr_fun hinv τ
  rw [ModularForm.slash_action_eq'_iff] at hτ
  simpa [ModularForm.discriminant, jfac] using hτ

lemma etaRatio_pow_24 (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : (etaRatio γ τ) ^ 24 = 1 := by
  rw [etaRatio, div_pow, mul_pow, sjfac_pow_24, eta_smul_pow_24]
  exact div_self (mul_ne_zero (pow_ne_zero 12 (jfac_ne_zero γ τ))
    (pow_ne_zero 24 (ModularForm.eta_ne_zero τ.2)))

lemma const_of_pow_24_eq_one {g : UpperHalfPlane → ℂ} (hg : Continuous g)
    (hpow : ∀ τ, g τ ^ 24 = 1) (τ : UpperHalfPlane) :
    g τ = g UpperHalfPlane.I := by
  have hgI_ne : g UpperHalfPlane.I ≠ 0 := by
    intro h0
    have h1 := hpow UpperHalfPlane.I
    rw [h0, zero_pow (by norm_num)] at h1
    exact zero_ne_one h1
  let u : UpperHalfPlane → ℂ := fun z => g z / g UpperHalfPlane.I
  have hu_cont : Continuous u := hg.div_const (g UpperHalfPlane.I)
  have hu_pow : ∀ z, u z ^ 24 = 1 := by
    intro z
    rw [div_pow, hpow z, hpow UpperHalfPlane.I, div_one]
  have huI : u UpperHalfPlane.I = 1 := div_self hgI_ne
  let P : ℂ → ℂ := fun w => ∑ i ∈ Finset.range 24, w ^ i
  have hP_cont : Continuous P :=
    continuous_finsetSum _ (fun i _ => continuous_pow i)
  have hP1 : P 1 ≠ 0 := by
    simp [P]
  have hdisj : ∀ z, P (u z) = 0 ∨ u z = 1 := by
    intro z
    have hgeom : P (u z) * (u z - 1) = 0 := by
      rw [geom_sum_mul, hu_pow z, sub_self]
    rcases mul_eq_zero.mp hgeom with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let A : Set UpperHalfPlane := {z | u z = 1}
  have hA_closed : IsClosed A := isClosed_eq hu_cont continuous_const
  have hAc_eq : Aᶜ = {z | P (u z) = 0} := by
    ext z
    change ¬ u z = 1 ↔ P (u z) = 0
    constructor
    · intro hne
      rcases hdisj z with h0 | h1
      · exact h0
      · exact absurd h1 hne
    · intro h0 h1
      rw [h1] at h0
      exact hP1 h0
  have hAc_closed : IsClosed Aᶜ := by
    rw [hAc_eq]
    exact isClosed_eq (hP_cont.comp hu_cont) continuous_const
  have hA_clopen : IsClopen A := ⟨hA_closed, isClosed_compl_iff.mp hAc_closed⟩
  have hA_univ : A = Set.univ := hA_clopen.eq_univ ⟨UpperHalfPlane.I, huI⟩
  have hmem : τ ∈ A := by
    rw [hA_univ]
    exact Set.mem_univ τ
  exact (div_eq_one_iff_eq hgI_ne).mp hmem

noncomputable def wMult (γ : SL(2, ℤ)) : ℂ :=
  etaRatio γ UpperHalfPlane.I

lemma wMult_pow_24 (γ : SL(2, ℤ)) : (wMult γ) ^ 24 = 1 :=
  etaRatio_pow_24 γ UpperHalfPlane.I

lemma eta_smul_eq (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    ModularForm.eta ((γ • τ : UpperHalfPlane) : ℂ) =
      wMult γ * sjfac γ τ * ModularForm.eta (τ : ℂ) := by
  have hratio : etaRatio γ τ = wMult γ :=
    const_of_pow_24_eq_one (continuous_etaRatio γ) (etaRatio_pow_24 γ) τ
  have hden : sjfac γ τ * ModularForm.eta (τ : ℂ) ≠ 0 :=
    mul_ne_zero (sjfac_ne_zero γ τ) (ModularForm.eta_ne_zero τ.2)
  rw [etaRatio, div_eq_iff hden] at hratio
  linear_combination hratio

lemma wMult_cocycle (γ γ' : SL(2, ℤ)) (τ : UpperHalfPlane) :
    wMult (γ * γ') * sjfac (γ * γ') τ =
      (wMult γ * sjfac γ (γ' • τ)) * (wMult γ' * sjfac γ' τ) := by
  have h1 := eta_smul_eq (γ * γ') τ
  rw [mul_smul, eta_smul_eq γ (γ' • τ), eta_smul_eq γ' τ] at h1
  apply mul_right_cancel₀ (ModularForm.eta_ne_zero τ.2)
  linear_combination h1.symm

lemma part_one (m : ℤ) :
    ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ ^ 24 = 1) ∧
      ∀ (f : UpperHalfPlane → ℂ) (γ γ' : SL(2, ℤ)),
        OMA.S_mo_337163.hslash m v (OMA.S_mo_337163.hslash m v f γ) γ' =
          OMA.S_mo_337163.hslash m v f (γ * γ') := by
  refine ⟨fun γ => (wMult γ) ^ (-m), ?_, ?_⟩
  · intro γ
    calc ((wMult γ) ^ (-m)) ^ (24 : ℕ)
        = ((wMult γ) ^ (-m)) ^ ((24 : ℕ) : ℤ) := (zpow_natCast _ 24).symm
      _ = (wMult γ) ^ ((-m) * ((24 : ℕ) : ℤ)) := (zpow_mul (wMult γ) (-m) ((24 : ℕ) : ℤ)).symm
      _ = (wMult γ) ^ (((24 : ℕ) : ℤ) * (-m)) := by rw [mul_comm]
      _ = ((wMult γ) ^ ((24 : ℕ) : ℤ)) ^ (-m) := zpow_mul (wMult γ) ((24 : ℕ) : ℤ) (-m)
      _ = ((wMult γ) ^ (24 : ℕ)) ^ (-m) := by rw [zpow_natCast]
      _ = 1 ^ (-m) := by rw [wMult_pow_24 γ]
      _ = 1 := one_zpow (-m)
  · intro f γ γ'
    ext τ
    change (wMult γ') ^ (-m) * (sjfac γ' τ) ^ (-m) *
        ((wMult γ) ^ (-m) * (sjfac γ (γ' • τ)) ^ (-m) * f (γ • (γ' • τ))) =
      (wMult (γ * γ')) ^ (-m) * (sjfac (γ * γ') τ) ^ (-m) * f ((γ * γ') • τ)
    have hcoc : (wMult (γ * γ') * sjfac (γ * γ') τ) ^ (-m) =
        ((wMult γ * sjfac γ (γ' • τ)) * (wMult γ' * sjfac γ' τ)) ^ (-m) :=
      congr_arg (fun z : ℂ => z ^ (-m)) (wMult_cocycle γ γ' τ)
    rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow] at hcoc
    rw [mul_smul]
    linear_combination f (γ • (γ' • τ)) * hcoc.symm

lemma neg_one_mul_neg_one_sl2z : (-1 : SL(2, ℤ)) * (-1 : SL(2, ℤ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma neg_one_cpow_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  simpa only [Complex.sqrt, one_div] using Complex.sqrt_neg_one

lemma I_zpow_sq_of_odd {m : ℤ} (hm : Odd m) :
    Complex.I ^ (-m) * Complex.I ^ (-m) = -1 := by
  obtain ⟨k, rfl⟩ := hm
  calc Complex.I ^ (-(2 * k + 1)) * Complex.I ^ (-(2 * k + 1))
      = (Complex.I * Complex.I) ^ (-(2 * k + 1)) := (mul_zpow Complex.I Complex.I _).symm
    _ = (-1 : ℂ) ^ (-(2 * k + 1)) := by rw [Complex.I_mul_I]
    _ = (-1 : ℂ) ^ ((2 : ℤ) * (-k) + (-1 : ℤ)) := by ring_nf
    _ = ((-1 : ℂ) ^ ((2 : ℤ) * (-k))) * (-1 : ℂ) ^ (-1 : ℤ) :=
        zpow_add₀ (by norm_num) ((2 : ℤ) * (-k)) (-1)
    _ = (((-1 : ℂ) ^ (2 : ℤ)) ^ (-k)) * (-1 : ℂ) ^ (-1 : ℤ) := by
        rw [zpow_mul (-1 : ℂ) 2 (-k)]
    _ = -1 := by norm_num

lemma part_two (m : ℤ) (hm : Odd m) :
    ¬ ∃ v : SL(2, ℤ) → ℂ, (∀ γ, v γ = 1 ∨ v γ = -1) ∧
      ∀ (f : UpperHalfPlane → ℂ) (γ γ' : SL(2, ℤ)),
        OMA.S_mo_337163.hslash m v (OMA.S_mo_337163.hslash m v f γ) γ' =
          OMA.S_mo_337163.hslash m v f (γ * γ') := by
  rintro ⟨v, hv, hact⟩
  have h11 := congr_fun (hact (fun _ => 1) 1 1) UpperHalfPlane.I
  simp only [OMA.S_mo_337163.hslash, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq,
    Int.cast_zero, Int.cast_one, zero_mul, zero_add, Complex.one_cpow, one_zpow,
    mul_one] at h11
  have hv1 : v 1 = 1 := by
    rcases hv 1 with h | h
    · exact h
    · rw [h] at h11
      norm_num at h11
  have hnn := congr_fun (hact (fun _ => 1) (-1) (-1)) UpperHalfPlane.I
  rw [neg_one_mul_neg_one_sl2z] at hnn
  simp only [OMA.S_mo_337163.hslash, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq,
    neg_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add,
    Complex.one_cpow, neg_one_cpow_half, one_zpow, mul_one, hv1] at hnn
  have hvn_sq : v (-1) * v (-1) = 1 := by
    rcases hv (-1) with h | h <;> simp [h]
  have hlhs : v (-1) * Complex.I ^ (-m) * (v (-1) * Complex.I ^ (-m)) = -1 := by
    calc v (-1) * Complex.I ^ (-m) * (v (-1) * Complex.I ^ (-m))
        = (v (-1) * v (-1)) * (Complex.I ^ (-m) * Complex.I ^ (-m)) := by ring
      _ = 1 * (-1) := by rw [hvn_sq, I_zpow_sq_of_odd hm]
      _ = -1 := by norm_num
  rw [hlhs] at hnn
  norm_num at hnn

end Mo337163Proof

theorem OMA.solution : type_of% @OMA.S_mo_337163.main :=
  ⟨Mo337163Proof.part_one, Mo337163Proof.part_two⟩
