import OMAStatements.S_mo_395670
import Mathlib

open Polynomial

private lemma padic_val_three : Padic.valuation (3 : ℚ_[3]) = 1 := by
  simp [Padic.valuation_p (p := 3)]

private lemma padic_val_neg_three : Padic.valuation (-3 : ℚ_[3]) = 1 := by
  have hneg1 : Padic.valuation (-1 : ℚ_[3]) = 0 := by
    have h1 : Padic.valuation ((-1 : ℚ_[3]) * (-1)) = Padic.valuation (1 : ℚ_[3]) := by
      norm_num
    rw [Padic.valuation_mul (by norm_num) (by norm_num), Padic.valuation_one] at h1
    omega
  have h3 : (-3 : ℚ_[3]) = (-1) * 3 := by norm_num
  rw [h3, Padic.valuation_mul (by norm_num) (by norm_num), hneg1, padic_val_three, zero_add]

private lemma not_exists_sq_eq_neg_three : ¬ ∃ b : ℚ_[3], b ^ 2 = -3 := by
  rintro ⟨b, hb⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have hv := congrArg Padic.valuation hb
  rw [sq, Padic.valuation_mul hb0 hb0, padic_val_neg_three] at hv
  omega

private lemma not_exists_cube_eq_three : ¬ ∃ a : ℚ_[3], a ^ 3 = 3 := by
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hv := congrArg Padic.valuation ha
  rw [pow_succ, sq, Padic.valuation_mul (mul_ne_zero ha0 ha0) ha0,
    Padic.valuation_mul ha0 ha0, padic_val_three] at hv
  omega

private lemma irred_of_natDegree_two_or_three {p : Polynomial ℚ_[3]}
    (hdeg : p.natDegree = 2 ∨ p.natDegree = 3) (hno : ∀ x : ℚ_[3], p.eval x ≠ 0) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  refine ⟨fun hu => ?_, fun q r hqr => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hq0 : q ≠ 0 := fun h => hp0 (by rw [hqr, h, zero_mul])
    have hr0 : r ≠ 0 := fun h => hp0 (by rw [hqr, h, mul_zero])
    have hsum : q.natDegree + r.natDegree = p.natDegree := by
      rw [hqr, Polynomial.natDegree_mul hq0 hr0]
    by_cases hq : q.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq]
      rfl
    · by_cases hr : r.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hr0, hr]
        rfl
      · exfalso
        have hlin : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
        rcases hlin with h1 | h1
        · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hq0, h1]; rfl)
          exact hno x (by rw [hqr, eval_mul, hx, zero_mul])
        · obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hr0, h1]; rfl)
          exact hno x (by rw [hqr, eval_mul, hx, mul_zero])

private lemma irred_X_sq_add_three : Irreducible (X ^ 2 + C (3 : ℚ_[3])) := by
  refine irred_of_natDegree_two_or_three (Or.inl (by compute_degree!)) ?_
  intro b hb
  simp only [eval_add, eval_pow, eval_X, eval_C] at hb
  exact not_exists_sq_eq_neg_three ⟨b, by linear_combination hb⟩

private lemma irred_X_cube_sub_three : Irreducible (X ^ 3 - C (3 : ℚ_[3])) := by
  refine irred_of_natDegree_two_or_three (Or.inr (by compute_degree!)) ?_
  intro a ha
  simp only [eval_sub, eval_pow, eval_X, eval_C] at ha
  exact not_exists_cube_eq_three ⟨a, by linear_combination ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  let K := AlgebraicClosure ℚ_[3]
  have hβ_exists : ∃ β : K, β ^ 2 = -3 := by
    have hdeg : (X ^ 2 + C (3 : K)).degree ≠ 0 := by
      have : (X ^ 2 + C (3 : K)).natDegree = 2 := by compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at this; norm_num at this), this]
      decide
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (X ^ 2 + C (3 : K)) hdeg
    simp only [Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hβ
    exact ⟨β, by linear_combination hβ⟩
  have hα_exists : ∃ α : K, α ^ 3 = 3 := by
    have hdeg : (X ^ 3 - C (3 : K)).degree ≠ 0 := by
      have : (X ^ 3 - C (3 : K)).natDegree = 3 := by compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at this; norm_num at this), this]
      decide
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 3 - C (3 : K)) hdeg
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hα
    exact ⟨α, by linear_combination hα⟩
  obtain ⟨β, hβ⟩ := hβ_exists
  obtain ⟨α, hα⟩ := hα_exists
  let γ : K := α * (β - 1) / 2
  have hγ : γ ^ 3 = 3 := by
    dsimp only [γ]
    rw [div_pow, mul_pow, hα]
    have h8 : (2 : K) ^ 3 = 8 := by norm_num
    have h80 : (8 : K) ≠ 0 := by norm_num
    rw [h8, div_eq_iff h80]
    linear_combination 3 * (β - 3) * hβ
  let E : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {β}
  let E₁ : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {α}
  let E₂ : IntermediateField ℚ_[3] K := IntermediateField.adjoin ℚ_[3] {γ}
  have hminβ : minpoly ℚ_[3] β = X ^ 2 + C (3 : ℚ_[3]) :=
    (minpoly.eq_of_irreducible_of_monic irred_X_sq_add_three
      (by simp [hβ, map_ofNat]) (Polynomial.monic_X_pow_add_C 3 (by decide))).symm
  have hminα : minpoly ℚ_[3] α = X ^ 3 - C (3 : ℚ_[3]) :=
    (minpoly.eq_of_irreducible_of_monic irred_X_cube_sub_three
      (by simp [hα, map_ofNat]) (Polynomial.monic_X_pow_sub_C 3 (by decide))).symm
  have hminγ : minpoly ℚ_[3] γ = X ^ 3 - C (3 : ℚ_[3]) :=
    (minpoly.eq_of_irreducible_of_monic irred_X_cube_sub_three
      (by simp [hγ, map_ofNat]) (Polynomial.monic_X_pow_sub_C 3 (by decide))).symm
  have hrankE : Module.finrank ℚ_[3] E = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[3]) β), hminβ]
    compute_degree!
  have hrankE₁ : Module.finrank ℚ_[3] E₁ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[3]) α), hminα]
    compute_degree!
  have hrankE₂ : Module.finrank ℚ_[3] E₂ = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ_[3]) γ), hminγ]
    compute_degree!
  have hfinE₁ : FiniteDimensional ℚ_[3] E₁ :=
    Module.finite_of_finrank_pos (by omega)
  have hfinE₂ : FiniteDimensional ℚ_[3] E₂ :=
    Module.finite_of_finrank_pos (by omega)
  have hdisj : ∀ (F : IntermediateField ℚ_[3] K), Module.finrank ℚ_[3] F = 3 → F ⊓ E = ⊥ := by
    intro F hF
    have hfinF : FiniteDimensional ℚ_[3] F := Module.finite_of_finrank_pos (by omega)
    have hfinE : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_pos (by omega)
    have hd1 : Module.finrank ℚ_[3] ↥(F ⊓ E) ∣ 3 := by
      have h := IntermediateField.finrank_dvd_of_le_right (inf_le_left : F ⊓ E ≤ F)
      rwa [hF] at h
    have hd2 : Module.finrank ℚ_[3] ↥(F ⊓ E) ∣ 2 := by
      have h := IntermediateField.finrank_dvd_of_le_right (inf_le_right : F ⊓ E ≤ E)
      rwa [hrankE] at h
    have h1 : Module.finrank ℚ_[3] ↥(F ⊓ E) = 1 :=
      Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd1 hd2)
    exact IntermediateField.finrank_eq_one_iff.mp h1
  refine ⟨E, E₁, E₂, hrankE, hfinE₁, hfinE₂, hdisj E₁ hrankE₁, hdisj E₂ hrankE₂, ?_,
    by rw [hrankE₁]; decide, by rw [hrankE₂]; decide⟩
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  have hα_mem : α ∈ E₁ ⊔ E₂ :=
    (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (IntermediateField.mem_adjoin_simple_self ℚ_[3] α)
  have hγ_mem : γ ∈ E₁ ⊔ E₂ :=
    (le_sup_right : E₂ ≤ E₁ ⊔ E₂) (IntermediateField.mem_adjoin_simple_self ℚ_[3] γ)
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    norm_num at hα
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hβ_eq : β = 2 * γ / α + 1 := by
    dsimp only [γ]
    rw [mul_div_cancel₀ _ h2, mul_div_cancel_left₀ _ hα0]
    ring
  rw [hβ_eq]
  exact add_mem (div_mem (mul_mem (ofNat_mem _ 2) hγ_mem) hα_mem) (one_mem _)
