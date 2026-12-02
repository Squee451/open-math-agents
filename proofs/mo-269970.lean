import OMAStatements.S_mo_269970
import Mathlib

namespace OMA.Proof_mo_269970

private lemma infDist_S_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) {t : ℝ}
    (ht1 : q ^ (k + 1) ≤ t) (ht2 : t ≤ q ^ k) :
    Metric.infDist t ({0} ∪ Set.range (fun j : ℕ => q ^ j)) =
      min (t - q ^ (k + 1)) (q ^ k - t) := by
  set S : Set ℝ := {0} ∪ Set.range (fun j : ℕ => q ^ j)
  apply le_antisymm
  · apply le_min
    · have hmem : q ^ (k + 1) ∈ S := Or.inr ⟨k + 1, rfl⟩
      have h1 := Metric.infDist_le_dist_of_mem (x := t) hmem
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1)] at h1
      exact h1
    · have hmem : q ^ k ∈ S := Or.inr ⟨k, rfl⟩
      have h1 := Metric.infDist_le_dist_of_mem (x := t) hmem
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht2)] at h1
      exact h1
  · have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
    rw [Metric.le_infDist hne]
    rintro y (rfl | ⟨j, rfl⟩)
    · have hpos : 0 < q ^ (k + 1) := pow_pos hq0 _
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le hpos ht1)]
      exact le_trans (min_le_left _ _) (by linarith)
    · by_cases hjk : j ≤ k
      · have hle : q ^ k ≤ q ^ j := pow_le_pow_of_le_one hq0.le hq1.le hjk
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact le_trans (min_le_right _ _) (by linarith)
      · have hkj : k + 1 ≤ j := by omega
        have hle : q ^ j ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1.le hkj
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact le_trans (min_le_left _ _) (by linarith)

private lemma isEmpty_homotopyEquiv_of_clopen {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace B] {U : Set A} (hU : IsClopen U) {x₁ x₂ : A} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∉ U) :
    IsEmpty (ContinuousMap.HomotopyEquiv A B) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨H⟩ := h.left_inv
  have hpath : ∀ x : A, h.invFun (h.toFun x) ∈ U ↔ x ∈ U := by
    intro x
    let γ : unitInterval → A := fun t => H (t, x)
    have hγ : Continuous γ := H.continuous.comp (Continuous.prodMk_left x)
    have hclopen : IsClopen (γ ⁻¹' U) := hU.preimage hγ
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · constructor
      · intro h0
        have : (0 : unitInterval) ∈ γ ⁻¹' U := by simpa [γ] using h0
        rw [hempty] at this
        exact False.elim this
      · intro h1
        have : (1 : unitInterval) ∈ γ ⁻¹' U := by simpa [γ] using h1
        rw [hempty] at this
        exact False.elim this
    · constructor
      · intro _
        have : (1 : unitInterval) ∈ γ ⁻¹' U := by rw [huniv]; trivial
        simpa [γ] using this
      · intro _
        have : (0 : unitInterval) ∈ γ ⁻¹' U := by rw [huniv]; trivial
        simpa [γ] using this
  have hB : IsClopen (h.invFun ⁻¹' U) := hU.preimage h.invFun.continuous
  rcases isClopen_iff.mp hB with hempty | huniv
  · have h1 : h.toFun x₁ ∈ h.invFun ⁻¹' U := (hpath x₁).mpr hx₁
    rw [hempty] at h1
    exact h1
  · have h2 : h.toFun x₂ ∈ h.invFun ⁻¹' U := by rw [huniv]; trivial
    exact hx₂ ((hpath x₂).mp h2)

end OMA.Proof_mo_269970

theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  let q : ℝ := ε / (4 + 2 * ε)
  have hq_den : 0 < 4 + 2 * ε := by linarith
  have hq0 : 0 < q := div_pos hε hq_den
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one hq_den]
    linarith
  let S : Set ℝ := {0} ∪ Set.range (fun k : ℕ => q ^ k)
  let ψ : ℝ → ℝ := fun s => (1 + ε) * Metric.infDist s S
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    have h0S : (0 : ℝ) ∈ S := Or.inl rfl
    have hle : Metric.infDist (0 : ℝ) S ≤ 0 := by
      simpa using Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) h0S
    rw [le_antisymm hle Metric.infDist_nonneg, mul_zero]
  have hψ_nonneg : ∀ s, 0 ≤ ψ s := fun s =>
    mul_nonneg (by linarith) Metric.infDist_nonneg
  have hψ_lip : ∀ a b, |ψ a - ψ b| ≤ (1 + ε) * |a - b| := by
    intro a b
    dsimp only [ψ]
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
    have hinf : |Metric.infDist a S - Metric.infDist b S| ≤ |a - b| := by
      rw [abs_sub_le_iff]
      constructor
      · have := Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := S)
        rw [Real.dist_eq] at this
        linarith
      · have := Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := S)
        rw [Real.dist_eq, abs_sub_comm] at this
        linarith
    exact mul_le_mul_of_nonneg_left hinf (by linarith)
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y => max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [d]
  · intro x y hxy
    have hle : ‖x - y‖ ≤ d x y := le_max_left _ _
    have h0 : ‖x - y‖ = 0 := le_antisymm (hxy ▸ hle) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro x y
    dsimp only [d]
    rw [norm_sub_rev, abs_sub_comm]
  · intro x y z
    dsimp only [d]
    apply max_le
    · calc ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
        _ ≤ max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖| + max ‖y - z‖ |ψ ‖y‖ - ψ ‖z‖| :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |ψ ‖x‖ - ψ ‖z‖| ≤ |ψ ‖x‖ - ψ ‖y‖| + |ψ ‖y‖ - ψ ‖z‖| := abs_sub_le _ _ _
        _ ≤ max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖| + max ‖y - z‖ |ψ ‖y‖ - ψ ‖z‖| :=
            add_le_add (le_max_right _ _) (le_max_right _ _)
  · intro x y
    have h1 : d x y ≤ (1 + ε) * ‖x - y‖ := by
      dsimp only [d]
      apply max_le
      · nlinarith [norm_nonneg (x - y)]
      · calc |ψ ‖x‖ - ψ ‖y‖| ≤ (1 + ε) * |‖x‖ - ‖y‖| := hψ_lip ‖x‖ ‖y‖
          _ ≤ (1 + ε) * ‖x - y‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by linarith)
    constructor
    · rw [inv_mul_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
      exact h1
    · have h2 : ‖x - y‖ ≤ d x y := le_max_left _ _
      nlinarith [norm_nonneg (x - y)]
  · intro r₀ hr₀
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ hq1
    have hqk : 0 < q ^ k := pow_pos hq0 k
    have h2ε : (0 : ℝ) < 2 + ε := by linarith
    let m : ℝ := (q ^ (k + 1) + q ^ k) / 2
    let r : ℝ := (1 + ε) / (2 + ε) * q ^ k
    let s₁ : ℝ := q ^ (k + 1) + r / (1 + ε)
    have hq_mul : q * (2 + ε) = ε / 2 := by
      dsimp only [q]
      field_simp
      ring
    have hr_pos : 0 < r := mul_pos (div_pos (by linarith) h2ε) hqk
    have hr_lt_qk : r < q ^ k := by
      dsimp only [r]
      have : (1 + ε) / (2 + ε) < 1 := by rw [div_lt_one h2ε]; linarith
      nlinarith
    have hr_lt_r0 : r < r₀ := lt_trans hr_lt_qk hk
    have hqk1 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ']
    have hs1_gt : q ^ (k + 1) < s₁ := by
      dsimp only [s₁]
      have : 0 < r / (1 + ε) := div_pos hr_pos (by linarith)
      linarith
    have hr_div : r / (1 + ε) = q ^ k / (2 + ε) := by
      dsimp only [r]
      field_simp
    have hs1_lt_m : s₁ < m := by
      dsimp only [s₁, m]
      rw [hr_div, hqk1]
      have hkey : q + 1 / (2 + ε) < (q + 1) / 2 := by
        have h1 : (q + 1 / (2 + ε)) * (2 + ε) < ((q + 1) / 2) * (2 + ε) := by
          have : (q + 1 / (2 + ε)) * (2 + ε) = q * (2 + ε) + 1 := by field_simp
          rw [this, hq_mul]
          linarith
        exact lt_of_mul_lt_mul_right h1 h2ε.le
      have hmul := mul_lt_mul_of_pos_right hkey hqk
      have hL : (q + 1 / (2 + ε)) * q ^ k = q * q ^ k + q ^ k / (2 + ε) := by ring
      have hR : (q + 1) / 2 * q ^ k = (q * q ^ k + q ^ k) / 2 := by ring
      linarith
    have hm_lt_r : m < r := by
      dsimp only [m, r]
      rw [hqk1]
      have hkey : (q + 1) / 2 < (1 + ε) / (2 + ε) := by
        have h1 : ((q + 1) / 2) * (2 + ε) < ((1 + ε) / (2 + ε)) * (2 + ε) := by
          rw [div_mul_cancel₀ _ h2ε.ne']
          linarith [hq_mul]
        exact lt_of_mul_lt_mul_right h1 h2ε.le
      nlinarith
    have hd0 : ∀ x : EuclideanSpace ℝ (Fin n), d x 0 = max ‖x‖ (ψ ‖x‖) := by
      intro x
      dsimp only [d]
      rw [sub_zero, norm_zero, hψ0, sub_zero, abs_of_nonneg (hψ_nonneg ‖x‖)]
    have hψ_s1 : ψ s₁ = r := by
      dsimp only [ψ]
      rw [OMA.Proof_mo_269970.infDist_S_eq hq0 hq1 k hs1_gt.le
        (le_trans hs1_lt_m.le (le_trans hm_lt_r.le hr_lt_qk.le))]
      have hmin : min (s₁ - q ^ (k + 1)) (q ^ k - s₁) = s₁ - q ^ (k + 1) :=
        min_eq_left (by dsimp only [m] at hs1_lt_m; linarith)
      rw [hmin]
      have hsub : s₁ - q ^ (k + 1) = r / (1 + ε) := by dsimp only [s₁]; ring
      rw [hsub]
      field_simp
    have hψ_m_gt : r < ψ m := by
      dsimp only [ψ]
      have hq1_lt_m : q ^ (k + 1) ≤ m := le_trans hs1_gt.le hs1_lt_m.le
      have hm_le_qk : m ≤ q ^ k := le_trans hm_lt_r.le hr_lt_qk.le
      rw [OMA.Proof_mo_269970.infDist_S_eq hq0 hq1 k hq1_lt_m hm_le_qk]
      have hmin : min (m - q ^ (k + 1)) (q ^ k - m) = (q ^ k - q ^ (k + 1)) / 2 := by
        have h1 : m - q ^ (k + 1) = (q ^ k - q ^ (k + 1)) / 2 := by dsimp only [m]; ring
        have h2 : q ^ k - m = (q ^ k - q ^ (k + 1)) / 2 := by dsimp only [m]; ring
        rw [h1, h2, min_self]
      rw [hmin, hqk1]
      dsimp only [r]
      have hkey : 1 / (2 + ε) < (1 - q) / 2 := by
        have h1 : (1 / (2 + ε)) * (2 + ε) < ((1 - q) / 2) * (2 + ε) := by
          rw [div_mul_cancel₀ _ h2ε.ne']
          linarith [hq_mul]
        exact lt_of_mul_lt_mul_right h1 h2ε.le
      have h1ε : (0 : ℝ) < 1 + ε := by linarith
      have hmul := mul_lt_mul_of_pos_right hkey (mul_pos h1ε hqk)
      have hL : 1 / (2 + ε) * ((1 + ε) * q ^ k) = (1 + ε) / (2 + ε) * q ^ k := by ring
      have hR : (1 - q) / 2 * ((1 + ε) * q ^ k) = (1 + ε) * ((q ^ k - q * q ^ k) / 2) := by ring
      linarith
    have hψ_r : ψ r = r := by
      dsimp only [ψ]
      have hq1_le_r : q ^ (k + 1) ≤ r := le_trans hs1_gt.le (le_trans hs1_lt_m.le hm_lt_r.le)
      rw [OMA.Proof_mo_269970.infDist_S_eq hq0 hq1 k hq1_le_r hr_lt_qk.le]
      have hmin : min (r - q ^ (k + 1)) (q ^ k - r) = q ^ k - r :=
        min_eq_right (by dsimp only [m] at hm_lt_r; linarith)
      rw [hmin]
      dsimp only [r]
      field_simp
      ring
    let A := {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by
      simp [e]
    have hs1_pos : 0 < s₁ := lt_trans (pow_pos hq0 _) hs1_gt
    have hx1_mem : s₁ • e ∈ A := by
      show d (s₁ • e) 0 = r
      rw [hd0, norm_smul, he, mul_one, Real.norm_of_nonneg hs1_pos.le, hψ_s1]
      exact max_eq_right (le_trans hs1_lt_m.le hm_lt_r.le)
    have hx2_mem : r • e ∈ A := by
      show d (r • e) 0 = r
      rw [hd0, norm_smul, he, mul_one, Real.norm_of_nonneg hr_pos.le, hψ_r, max_self]
    let x₁ : A := ⟨s₁ • e, hx1_mem⟩
    let x₂ : A := ⟨r • e, hx2_mem⟩
    let U : Set A := {x : A | ‖x.1‖ < m}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hU_eq : U = {x : A | ‖x.1‖ ≤ m} := by
      ext x
      change ‖x.1‖ < m ↔ ‖x.1‖ ≤ m
      constructor
      · exact le_of_lt
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hdx : d x.1 0 = r := x.2
          rw [hd0, heq] at hdx
          have : r < max m (ψ m) := lt_of_lt_of_le hψ_m_gt (le_max_right _ _)
          linarith
    have hU_closed : IsClosed U := by
      rw [hU_eq]
      exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hU_clopen : IsClopen U := ⟨hU_closed, hU_open⟩
    have hx1_U : x₁ ∈ U := by
      show ‖s₁ • e‖ < m
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs1_pos.le]
      exact hs1_lt_m
    have hx2_notU : x₂ ∉ U := by
      show ¬ ‖r • e‖ < m
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr_pos.le]
      exact not_lt.mpr hm_lt_r.le
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n)
    have hconn : ∀ R : ℝ, 0 < R →
        ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) := fun R hR =>
      isConnected_iff_connectedSpace.mp
        (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n)) hR.le)
    refine ⟨r, hr_pos, hr_lt_r0, ?_, ?_⟩
    · have := hconn ((1 + ε) * r) (mul_pos (by linarith) hr_pos)
      exact OMA.Proof_mo_269970.isEmpty_homotopyEquiv_of_clopen hU_clopen hx1_U hx2_notU
    · have := hconn ((1 + ε)⁻¹ * r) (mul_pos (inv_pos.mpr (by linarith)) hr_pos)
      exact OMA.Proof_mo_269970.isEmpty_homotopyEquiv_of_clopen hU_clopen hx1_U hx2_notU
