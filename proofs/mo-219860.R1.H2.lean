import OMAReductions.R_mo_219860_R1

/-!
# Proof of `mo-219860.R1.H2`

Proves local `L¹` sequential compactness on countably many unit disks for Borel sets
with uniformly translation-continuous indicators, extracting a fast subsequence with
summable symmetric-difference areas on every test disk `closedBall (d k) 1`.
-/

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff BigOperators
open OMA.S_mo_219860 (Plane)

namespace Mo219860H2Proof

lemma ennreal_mul_le_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h zero_le

lemma ennreal_mul_le_right {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h zero_le

noncomputable def mkPlane (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a else b)

@[simp]
lemma mkPlane_zero (a b : ℝ) : mkPlane a b 0 = a := rfl

@[simp]
lemma mkPlane_one (a b : ℝ) : mkPlane a b 1 = b := rfl

lemma norm_sq_eq_coords (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma abs_sub_coord_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

def cell (h : ℝ) (p : ℤ × ℤ) : Set Plane :=
  {x : Plane | (p.1 : ℝ) * h ≤ x 0 ∧ x 0 < ((p.1 : ℝ) + 1) * h ∧
    (p.2 : ℝ) * h ≤ x 1 ∧ x 1 < ((p.2 : ℝ) + 1) * h}

lemma measurableSet_cell (h : ℝ) (p : ℤ × ℤ) : MeasurableSet (cell h p) := by
  have heq : cell h p =
      (fun x : Plane => x 0) ⁻¹' Ico ((p.1 : ℝ) * h) (((p.1 : ℝ) + 1) * h) ∩
      (fun x : Plane => x 1) ⁻¹' Ico ((p.2 : ℝ) * h) (((p.2 : ℝ) + 1) * h) := by
    ext x
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  rw [heq]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable measurableSet_Ico).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable measurableSet_Ico)

lemma mem_cell_iff_floor {h : ℝ} (hh : 0 < h) (x : Plane) (p : ℤ × ℤ) :
    x ∈ cell h p ↔ ⌊x 0 / h⌋ = p.1 ∧ ⌊x 1 / h⌋ = p.2 := by
  change ((p.1 : ℝ) * h ≤ x 0 ∧ x 0 < ((p.1 : ℝ) + 1) * h ∧
    (p.2 : ℝ) * h ≤ x 1 ∧ x 1 < ((p.2 : ℝ) + 1) * h) ↔ _
  simp only [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
  tauto

lemma mem_cell_floor {h : ℝ} (hh : 0 < h) (x : Plane) :
    x ∈ cell h (⌊x 0 / h⌋, ⌊x 1 / h⌋) :=
  (mem_cell_iff_floor hh x _).mpr ⟨rfl, rfl⟩

lemma pairwiseDisjoint_cell {h : ℝ} (hh : 0 < h) (S : Set (ℤ × ℤ)) :
    S.PairwiseDisjoint (cell h) := by
  intro p _ q _ hpq
  refine Set.disjoint_left.mpr fun x hxp hxq => hpq ?_
  obtain ⟨hp1, hp2⟩ := (mem_cell_iff_floor hh x p).mp hxp
  obtain ⟨hq1, hq2⟩ := (mem_cell_iff_floor hh x q).mp hxq
  exact Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2)

lemma sub_mem_closedBall_of_mem_cell {h : ℝ} (hh : 0 < h) {p : ℤ × ℤ} {x y : Plane}
    (hx : x ∈ cell h p) (hy : y ∈ cell h p) :
    y - x ∈ closedBall (0 : Plane) (2 * h) := by
  rw [mem_closedBall_zero_iff]
  obtain ⟨hx0, hx0', hx1, hx1'⟩ := hx
  obtain ⟨hy0, hy0', hy1, hy1'⟩ := hy
  have h0 : (y 0 - x 0) ^ 2 ≤ h ^ 2 := by nlinarith
  have h1 : (y 1 - x 1) ^ 2 ≤ h ^ 2 := by nlinarith
  have hsq : ‖y - x‖ ^ 2 ≤ (2 * h) ^ 2 := by
    rw [norm_sq_eq_coords]
    simp only [PiLp.sub_apply]
    nlinarith
  nlinarith [norm_nonneg (y - x)]

lemma cell_zero_subset_closedBall {h : ℝ} (hh : 0 < h) :
    cell h (0, 0) ⊆ closedBall (0 : Plane) (2 * h) := by
  intro x hx
  have h0 : (0 : Plane) ∈ cell h (0, 0) := by
    change ((0 : ℤ) : ℝ) * h ≤ (0 : Plane) 0 ∧ (0 : Plane) 0 < (((0 : ℤ) : ℝ) + 1) * h ∧
      ((0 : ℤ) : ℝ) * h ≤ (0 : Plane) 1 ∧ (0 : Plane) 1 < (((0 : ℤ) : ℝ) + 1) * h
    simp [hh]
  simpa using sub_mem_closedBall_of_mem_cell hh h0 hx

lemma closedBall_quarter_subset_cell_zero {h : ℝ} (hh : 0 < h) :
    closedBall (mkPlane (h / 2) (h / 2)) (h / 4) ⊆ cell h (0, 0) := by
  intro x hx
  rw [mem_closedBall] at hx
  have h0 := (abs_sub_coord_le_dist x (mkPlane (h / 2) (h / 2)) 0).trans hx
  have h1 := (abs_sub_coord_le_dist x (mkPlane (h / 2) (h / 2)) 1).trans hx
  simp only [mkPlane_zero, mkPlane_one, abs_le] at h0 h1
  change ((0 : ℤ) : ℝ) * h ≤ x 0 ∧ x 0 < (((0 : ℤ) : ℝ) + 1) * h ∧
    ((0 : ℤ) : ℝ) * h ≤ x 1 ∧ x 1 < (((0 : ℤ) : ℝ) + 1) * h
  simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma volume_cell_eq {h : ℝ} (p : ℤ × ℤ) :
    volume (cell h p) = volume (cell h (0, 0)) := by
  have hpre : (mkPlane (-(p.1 : ℝ) * h) (-(p.2 : ℝ) * h) + ·) ⁻¹' cell h (0, 0) = cell h p := by
    ext x
    change _ ∈ cell h (0, 0) ↔ x ∈ cell h p
    unfold cell
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, mkPlane_zero, mkPlane_one,
      Int.cast_zero, zero_mul, zero_add, one_mul]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← hpre, measure_preimage_add]

lemma volume_cell_zero_pos_and_lt_top {h : ℝ} (hh : 0 < h) :
    0 < volume (cell h (0, 0)) ∧ volume (cell h (0, 0)) ≠ ∞ ∧
      volume (closedBall (0 : Plane) (2 * h)) ≤ 64 * volume (cell h (0, 0)) := by
  have hfin : volume (cell h (0, 0)) ≠ ∞ :=
    measure_ne_top_of_subset (cell_zero_subset_closedBall hh) (measure_closedBall_lt_top ..).ne
  have hsub : closedBall (mkPlane (h / 2) (h / 2)) (h / 4) ⊆ cell h (0, 0) :=
    closedBall_quarter_subset_cell_zero hh
  have hpos : 0 < volume (cell h (0, 0)) := by
    have hbpos : 0 < volume (ball (mkPlane (h / 2) (h / 2)) (h / 4)) :=
      isOpen_ball.measure_pos volume (nonempty_ball.mpr (by linarith))
    exact hbpos.trans_le (measure_mono (ball_subset_closedBall.trans hsub))
  have hscale : volume (closedBall (0 : Plane) (2 * h)) ≤ 64 * volume (cell h (0, 0)) := by
    have h2h : (2 : ℝ) * h = 8 * (h / 4) := by ring
    rw [h2h, Measure.addHaar_closedBall_mul_of_pos volume (0 : Plane) (by norm_num : (0 : ℝ) < 8) (h / 4),
      finrank_euclideanSpace_fin]
    have h64 : ENNReal.ofReal ((8 : ℝ) ^ 2) = 64 := by norm_num
    rw [h64, ← Measure.addHaar_closedBall_center volume (mkPlane (h / 2) (h / 2)) (h / 4)]
    exact ennreal_mul_le_left (measure_mono hsub) 64
  exact ⟨hpos, hfin, hscale⟩

noncomputable def gridSet (c : Plane) (h : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact (Finset.Icc ⌊(c 0 - 2) / h⌋ ⌈(c 0 + 2) / h⌉ ×ˢ
    Finset.Icc ⌊(c 1 - 2) / h⌋ ⌈(c 1 + 2) / h⌉).filter
    (fun p => (cell h p ∩ closedBall c 1).Nonempty)

lemma gridSet_covers_and_sub {c : Plane} {h : ℝ} (hh : 0 < h) (hhle : h ≤ 1 / 2) :
    closedBall c 1 ⊆ (⋃ p ∈ gridSet c h, cell h p) ∧
      (⋃ p ∈ gridSet c h, cell h p) ⊆ closedBall c 2 := by
  classical
  constructor
  · intro x hx
    let p : ℤ × ℤ := (⌊x 0 / h⌋, ⌊x 1 / h⌋)
    have hxp : x ∈ cell h p := mem_cell_floor hh x
    have hdist : dist x c ≤ 1 := mem_closedBall.mp hx
    have h0 := (abs_sub_coord_le_dist x c 0).trans hdist
    have h1 := (abs_sub_coord_le_dist x c 1).trans hdist
    rw [abs_le] at h0 h1
    have hp0lo : ⌊(c 0 - 2) / h⌋ ≤ p.1 :=
      Int.floor_mono ((div_le_div_iff_of_pos_right hh).mpr (by linarith))
    have hp0hi : p.1 ≤ ⌈(c 0 + 2) / h⌉ := by
      have hle : (p.1 : ℝ) ≤ (c 0 + 2) / h :=
        (Int.floor_le (x 0 / h)).trans ((div_le_div_iff_of_pos_right hh).mpr (by linarith))
      exact_mod_cast hle.trans (Int.le_ceil _)
    have hp1lo : ⌊(c 1 - 2) / h⌋ ≤ p.2 :=
      Int.floor_mono ((div_le_div_iff_of_pos_right hh).mpr (by linarith))
    have hp1hi : p.2 ≤ ⌈(c 1 + 2) / h⌉ := by
      have hle : (p.2 : ℝ) ≤ (c 1 + 2) / h :=
        (Int.floor_le (x 1 / h)).trans ((div_le_div_iff_of_pos_right hh).mpr (by linarith))
      exact_mod_cast hle.trans (Int.le_ceil _)
    have hpG : p ∈ gridSet c h := by
      simp only [gridSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp0lo, hp0hi⟩, ⟨hp1lo, hp1hi⟩⟩, ⟨x, hxp, hx⟩⟩
    exact mem_biUnion hpG hxp
  · intro y hy
    rcases mem_iUnion₂.mp hy with ⟨p, hpG, hyp⟩
    simp only [gridSet, Finset.mem_filter] at hpG
    rcases hpG.2 with ⟨z, hzp, hzc⟩
    have hyz : y - z ∈ closedBall (0 : Plane) (2 * h) :=
      sub_mem_closedBall_of_mem_cell hh hzp hyp
    rw [mem_closedBall_zero_iff, ← dist_eq_norm] at hyz
    rw [mem_closedBall]
    exact (dist_triangle y z c).trans (by linarith [mem_closedBall.mp hzc])

lemma eventually_finset_all {α β : Type*} {l : Filter α} (J : Finset β) {P : β → α → Prop}
    (h : ∀ j ∈ J, ∀ᶠ x in l, P j x) : ∀ᶠ x in l, ∀ j ∈ J, P j x := by
  classical
  induction J using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hj => (Finset.notMem_empty _ hj).elim
  | @insert j₀ J _ ih =>
    have h0 := h j₀ (Finset.mem_insert_self j₀ J)
    have hJ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    filter_upwards [h0, hJ] with x hx0 hxJ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hx0
    · exact hxJ j hj'

lemma local_equicont_ball_two {d : ℕ → Plane} {A : ℕ → Set Plane}
    (hd : DenseRange d)
    (hu : ∀ k (ε : ℝ≥0∞), 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 1) < ε)
    (k : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ v ∈ closedBall (0 : Plane) δ, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 2) ≤ η := by
  have hcov : closedBall (d k) 2 ⊆ ⋃ j : ℕ, ball (d j) 1 := by
    intro x _
    rcases Metric.denseRange_iff.mp hd x 1 zero_lt_one with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, mem_ball.mpr hj⟩
  obtain ⟨J, hJcov⟩ :=
    (isCompact_closedBall (d k) 2).elim_finite_subcover (fun j => ball (d j) 1)
      (fun _ => isOpen_ball) hcov
  let ε₀ : ℝ≥0∞ := η / ((J.card : ℝ≥0∞) + 1)
  have hdenom_ne_top : ((J.card : ℝ≥0∞) + 1) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top J.card, ENNReal.one_ne_top⟩
  have hε₀ : 0 < ε₀ := ENNReal.div_pos hη.ne' hdenom_ne_top
  have hev := eventually_finset_all J (fun j _ => hu j ε₀ hε₀)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ₀, hδ₀, hball⟩
  refine ⟨min (δ₀ / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  intro v hv n
  have hvlt : dist v 0 < δ₀ := by
    have hvle : dist v 0 ≤ min (δ₀ / 2) (1 / 2) := mem_closedBall.mp hv
    linarith [min_le_left (δ₀ / 2) (1 / 2)]
  have hall := hball hvlt
  let S := A n ∆ ((fun x => x + v) ⁻¹' A n)
  have hsub : S ∩ closedBall (d k) 2 ⊆ ⋃ j ∈ J, S ∩ closedBall (d j) 1 := by
    intro x ⟨hxS, hxk⟩
    rcases mem_iUnion₂.mp (hJcov hxk) with ⟨j, hjJ, hxj⟩
    exact mem_biUnion hjJ ⟨hxS, ball_subset_closedBall hxj⟩
  calc volume (S ∩ closedBall (d k) 2)
      ≤ volume (⋃ j ∈ J, S ∩ closedBall (d j) 1) := measure_mono hsub
    _ ≤ ∑ j ∈ J, volume (S ∩ closedBall (d j) 1) := measure_biUnion_finset_le J _
    _ ≤ ∑ _j ∈ J, ε₀ := Finset.sum_le_sum fun j hj => (hall j hj n).le
    _ = (J.card : ℝ≥0∞) * ε₀ := by simp
    _ ≤ ((J.card : ℝ≥0∞) + 1) * ε₀ := ennreal_mul_le_right le_self_add ε₀
    _ ≤ η := ENNReal.mul_div_le

lemma cell_prod_le_lintegral_symmDiff {E Q B : Set Plane}
    (hE : MeasurableSet E) (hQ : MeasurableSet Q) (hB : MeasurableSet B)
    (hdiff : ∀ x ∈ Q, ∀ y ∈ Q, y - x ∈ B) :
    volume (E ∩ Q) * volume (Q \ E) ≤
      ∫⁻ w in B, volume ((E ∆ ((fun x => x + w) ⁻¹' E)) ∩ Q) ∂volume := by
  let g : Plane → Plane → ℝ≥0∞ :=
    fun x y => (E ∩ Q).indicator 1 x * (Q \ E).indicator 1 y
  have hm1 : Measurable ((E ∩ Q).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_const.indicator (hE.inter hQ)
  have hm2 : Measurable ((Q \ E).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_const.indicator (hQ.diff hE)
  have hprod_eq : volume (E ∩ Q) * volume (Q \ E) =
      ∫⁻ x, ∫⁻ y, g x y ∂volume ∂volume := by
    have inner : ∀ x, ∫⁻ y, g x y ∂volume = (E ∩ Q).indicator 1 x * volume (Q \ E) := by
      intro x
      dsimp [g]
      rw [lintegral_const_mul _ hm2, lintegral_indicator_one (hQ.diff hE)]
    simp_rw [inner]
    rw [lintegral_mul_const _ hm1, lintegral_indicator_one (hE.inter hQ)]
  have hshift : ∀ x, ∫⁻ y, g x y ∂volume = ∫⁻ w, g x (x + w) ∂volume :=
    fun x => (lintegral_add_left_eq_self (fun y => g x y) x).symm
  have hm_sheared : Measurable (Function.uncurry fun x w : Plane => g x (x + w)) :=
    (hm1.comp measurable_fst).mul (hm2.comp (measurable_fst.add measurable_snd))
  rw [hprod_eq]
  simp_rw [hshift]
  rw [lintegral_lintegral_swap hm_sheared.aemeasurable, ← lintegral_indicator hB]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ B
  · rw [indicator_of_mem hw]
    have hm_sd : MeasurableSet ((E ∆ ((fun x => x + w) ⁻¹' E)) ∩ Q) :=
      (hE.symmDiff ((measurable_id.add measurable_const) hE)).inter hQ
    rw [← lintegral_indicator_one hm_sd]
    refine lintegral_mono fun x => ?_
    dsimp [g]
    by_cases hx1 : x ∈ E ∩ Q
    · by_cases hx2 : x + w ∈ Q \ E
      · have hx_sd : x ∈ (E ∆ ((fun x => x + w) ⁻¹' E)) ∩ Q :=
          ⟨Or.inl ⟨hx1.1, hx2.2⟩, hx1.2⟩
        simp [hx1, hx2, hx_sd]
      · simp [hx1, hx2]
    · simp [hx1]
  · rw [indicator_of_notMem hw]
    have hzero : ∀ x, g x (x + w) = 0 := by
      intro x
      dsimp [g]
      by_cases hx1 : x ∈ E ∩ Q
      · have hx2 : x + w ∉ Q \ E := by
          intro hy
          have hsub := hdiff x hx1.2 (x + w) hy.1
          rw [add_sub_cancel_left] at hsub
          exact hw hsub
        simp [hx1, hx2]
      · simp [hx1]
    simp [hzero]

lemma cell_symmDiff_poly_bound {E F Q : Set Plane}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hQ : MeasurableSet Q)
    (hQfin : volume Q ≠ ∞) :
    volume Q * volume ((E ∆ F) ∩ Q) ≤
      ENNReal.ofReal ((volume.real (E ∩ Q) - volume.real (F ∩ Q)) ^ 2) +
      2 * (volume (E ∩ Q) * volume (Q \ E) + volume (F ∩ Q) * volume (Q \ F)) := by
  let S1 := (E \ F) ∩ Q
  let S2 := (F \ E) ∩ Q
  let S3 := (E ∩ F) ∩ Q
  let S4 := Q \ (E ∪ F)
  have hm2 : MeasurableSet S2 := (hF.diff hE).inter hQ
  have hm3 : MeasurableSet S3 := (hE.inter hF).inter hQ
  have hm4 : MeasurableSet S4 := hQ.diff (hE.union hF)
  have hf1 : volume S1 ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  have hf2 : volume S2 ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  have hf3 : volume S3 ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  have hf4 : volume S4 ≠ ∞ := measure_ne_top_of_subset sdiff_subset hQfin
  have hfEQ : volume (E ∩ Q) ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  have hfFQ : volume (F ∩ Q) ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  have hfQE : volume (Q \ E) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hQfin
  have hfQF : volume (Q \ F) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hQfin
  have hfSD : volume ((E ∆ F) ∩ Q) ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
  let a := volume.real S1
  let b := volume.real S2
  let c := volume.real S3
  let u := volume.real S4
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hu0 : 0 ≤ u := measureReal_nonneg
  have u_sd : S1 ∪ S2 = (E ∆ F) ∩ Q := by
    ext x; simp only [S1, S2, mem_union, mem_inter_iff, Set.mem_sdiff, Set.mem_symmDiff]; tauto
  have d_sd : Disjoint S1 S2 :=
    Set.disjoint_left.mpr fun x hx hy => hx.1.2 hy.1.1
  have hab : volume.real ((E ∆ F) ∩ Q) = a + b := by
    rw [← u_sd, measureReal_union d_sd hm2 hf1 hf2]
  have u_EQ : S1 ∪ S3 = E ∩ Q := by
    ext x; simp only [S1, S3, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have d_EQ : Disjoint S1 S3 :=
    Set.disjoint_left.mpr fun x hx hy => hx.1.2 hy.1.2
  have hac : volume.real (E ∩ Q) = a + c := by
    rw [← u_EQ, measureReal_union d_EQ hm3 hf1 hf3]
  have u_FQ : S2 ∪ S3 = F ∩ Q := by
    ext x; simp only [S2, S3, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have d_FQ : Disjoint S2 S3 :=
    Set.disjoint_left.mpr fun x hx hy => hx.1.2 hy.1.1
  have hbc : volume.real (F ∩ Q) = b + c := by
    rw [← u_FQ, measureReal_union d_FQ hm3 hf2 hf3]
  have u_QE : S2 ∪ S4 = Q \ E := by
    ext x; simp only [S2, S4, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have d_QE : Disjoint S2 S4 :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 (Or.inr hx.1.1)
  have hbu : volume.real (Q \ E) = b + u := by
    rw [← u_QE, measureReal_union d_QE hm4 hf2 hf4]
  have u_QF : S1 ∪ S4 = Q \ F := by
    ext x; simp only [S1, S4, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have d_QF : Disjoint S1 S4 :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 (Or.inl hx.1.1)
  have hau : volume.real (Q \ F) = a + u := by
    rw [← u_QF, measureReal_union d_QF hm4 hf1 hf4]
  have u_Q : (E ∩ Q) ∪ (Q \ E) = Q := by
    ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have d_Q : Disjoint (E ∩ Q) (Q \ E) :=
    Set.disjoint_left.mpr fun x hx hy => hy.2 hx.1
  have hv : volume.real Q = a + b + c + u := by
    have hq0 : volume.real Q = volume.real (E ∩ Q) + volume.real (Q \ E) := by
      conv_lhs => rw [← u_Q]
      exact measureReal_union d_Q (hQ.diff hE) hfEQ hfQE
    linarith [hq0, hac, hbu]
  have hdiff_eq : volume.real (E ∩ Q) - volume.real (F ∩ Q) = a - b := by
    linarith [hac, hbc]
  have halg : volume.real Q * (a + b) ≤
      (a - b) ^ 2 + 2 * ((a + c) * (b + u) + (b + c) * (a + u)) := by
    rw [hv]
    have hnn : 0 ≤ (a + b) * (c + u) + 4 * (c * u) := by positivity
    have hid : (a - b) ^ 2 + 2 * ((a + c) * (b + u) + (b + c) * (a + u)) -
        (a + b + c + u) * (a + b) = (a + b) * (c + u) + 4 * (c * u) := by ring
    linarith
  have hofr := ENNReal.ofReal_le_ofReal halg
  rw [ENNReal.ofReal_mul measureReal_nonneg, ← hab,
    ofReal_measureReal hQfin, ofReal_measureReal hfSD] at hofr
  refine hofr.trans_eq ?_
  rw [hdiff_eq, ← hac, ← hbu, ← hbc, ← hau]
  have hnn1 : 0 ≤ volume.real (E ∩ Q) * volume.real (Q \ E) := by positivity
  have hnn2 : 0 ≤ volume.real (F ∩ Q) * volume.real (Q \ F) := by positivity
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add hnn1 hnn2,
    ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal hfEQ, ofReal_measureReal hfQE,
    ofReal_measureReal hfFQ, ofReal_measureReal hfQF]
  norm_num

lemma grid_L1_bound {c : Plane} {h : ℝ} {η : ℝ≥0∞} {E F : Set Plane}
    (hh : 0 < h) (hhle : h ≤ 1 / 2)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEtr : ∀ w ∈ closedBall (0 : Plane) (2 * h),
      volume ((E ∆ ((fun x => x + w) ⁻¹' E)) ∩ closedBall c 2) ≤ η)
    (hFtr : ∀ w ∈ closedBall (0 : Plane) (2 * h),
      volume ((F ∆ ((fun x => x + w) ⁻¹' F)) ∩ closedBall c 2) ≤ η) :
    let V := volume (cell h (0, 0))
    let G := gridSet c h
    V * volume ((E ∆ F) ∩ closedBall c 1) ≤
      (∑ p ∈ G, ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2)) +
      256 * V * η := by
  intro V G
  obtain ⟨hVpos, hVfin, hBscale⟩ := volume_cell_zero_pos_and_lt_top hh
  obtain ⟨hcov, hsub2⟩ := gridSet_covers_and_sub (c := c) hh hhle
  have hdisj : (G : Set (ℤ × ℤ)).PairwiseDisjoint (cell h) :=
    pairwiseDisjoint_cell hh _
  let B := closedBall (0 : Plane) (2 * h)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have sum_shift_le : ∀ {M : Set Plane}, MeasurableSet M →
      (∀ w ∈ B, volume ((M ∆ ((fun x => x + w) ⁻¹' M)) ∩ closedBall c 2) ≤ η) →
      ∑ p ∈ G, volume (M ∩ cell h p) * volume (cell h p \ M) ≤ 64 * V * η := by
    intro M hM hMtr
    have step1 : ∑ p ∈ G, volume (M ∩ cell h p) * volume (cell h p \ M) ≤
        ∑ p ∈ G, ∫⁻ w in B, volume ((M ∆ ((fun x => x + w) ⁻¹' M)) ∩ cell h p) ∂volume :=
      Finset.sum_le_sum fun p _ =>
        cell_prod_le_lintegral_symmDiff hM (measurableSet_cell h p) hBm
          (fun _ hx _ hy => sub_mem_closedBall_of_mem_cell hh hx hy)
    have hmeas_w : ∀ p ∈ G,
        Measurable (fun w : Plane => volume ((M ∆ ((fun x => x + w) ⁻¹' M)) ∩ cell h p)) := by
      intro p _
      let T : Set (Plane × Plane) :=
        (({qw : Plane × Plane | qw.2 ∈ M} ∆ {qw : Plane × Plane | qw.2 + qw.1 ∈ M}) ∩
          {qw : Plane × Plane | qw.2 ∈ cell h p})
      have hTm : MeasurableSet T := by
        have hmA : MeasurableSet {qw : Plane × Plane | qw.2 ∈ M} := measurable_snd hM
        have hmB : MeasurableSet {qw : Plane × Plane | qw.2 + qw.1 ∈ M} :=
          (measurable_snd.add measurable_fst) hM
        have hmC : MeasurableSet {qw : Plane × Plane | qw.2 ∈ cell h p} :=
          measurable_snd (measurableSet_cell h p)
        exact (hmA.symmDiff hmB).inter hmC
      have hsec : (fun w : Plane => volume ((M ∆ ((fun x => x + w) ⁻¹' M)) ∩ cell h p)) =
          fun w => volume (Prod.mk w ⁻¹' T) := rfl
      rw [hsec]
      exact measurable_measure_prodMk_left hTm
    rw [← lintegral_finsetSum G (fun p hp => hmeas_w p hp)] at step1
    have step2 : (∫⁻ w in B, (∑ p ∈ G, volume ((M ∆ ((fun x => x + w) ⁻¹' M)) ∩ cell h p)) ∂volume) ≤
        ∫⁻ _w in B, η ∂volume := by
      rw [← lintegral_indicator hBm, ← lintegral_indicator hBm]
      refine lintegral_mono fun w => ?_
      by_cases hw : w ∈ B
      · simp only [indicator_of_mem hw]
        let Sw := M ∆ ((fun x => x + w) ⁻¹' M)
        have hmSw : MeasurableSet Sw :=
          hM.symmDiff ((measurable_id.add measurable_const) hM)
        have hdSw : (G : Set (ℤ × ℤ)).PairwiseDisjoint (fun p => Sw ∩ cell h p) :=
          hdisj.mono fun _ => inter_subset_right
        rw [← measure_biUnion_finset hdSw (fun p _ => hmSw.inter (measurableSet_cell h p))]
        have hsub_w : (⋃ p ∈ G, Sw ∩ cell h p) ⊆ Sw ∩ closedBall c 2 := by
          intro x hx
          rcases mem_iUnion₂.mp hx with ⟨p, hpG, hxSw, hxp⟩
          exact ⟨hxSw, hsub2 (mem_biUnion hpG hxp)⟩
        exact (measure_mono hsub_w).trans (hMtr w hw)
      · simp [hw]
    calc ∑ p ∈ G, volume (M ∩ cell h p) * volume (cell h p \ M)
        ≤ ∫⁻ _w in B, η ∂volume := step1.trans step2
      _ = η * volume B := setLIntegral_const B η
      _ = volume B * η := mul_comm _ _
      _ ≤ (64 * V) * η := ennreal_mul_le_right hBscale η
      _ = 64 * V * η := by ring
  have lhs_le : V * volume ((E ∆ F) ∩ closedBall c 1) ≤
      ∑ p ∈ G, volume (cell h p) * volume ((E ∆ F) ∩ cell h p) := by
    have hsub_sd : (E ∆ F) ∩ closedBall c 1 ⊆ ⋃ p ∈ G, (E ∆ F) ∩ cell h p := by
      intro x ⟨hxSD, hxc⟩
      rcases mem_iUnion₂.mp (hcov hxc) with ⟨p, hpG, hxp⟩
      exact mem_biUnion hpG ⟨hxSD, hxp⟩
    calc V * volume ((E ∆ F) ∩ closedBall c 1)
        ≤ V * volume (⋃ p ∈ G, (E ∆ F) ∩ cell h p) :=
          ennreal_mul_le_left (measure_mono hsub_sd) V
      _ ≤ V * ∑ p ∈ G, volume ((E ∆ F) ∩ cell h p) :=
          ennreal_mul_le_left (measure_biUnion_finset_le G _) V
      _ = ∑ p ∈ G, V * volume ((E ∆ F) ∩ cell h p) := Finset.mul_sum _ _ _
      _ = ∑ p ∈ G, volume (cell h p) * volume ((E ∆ F) ∩ cell h p) :=
          Finset.sum_congr rfl fun p _ => by rw [volume_cell_eq p]
  have cell_bounds : ∑ p ∈ G, volume (cell h p) * volume ((E ∆ F) ∩ cell h p) ≤
      ∑ p ∈ G, (ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2) +
        2 * (volume (E ∩ cell h p) * volume (cell h p \ E) +
          volume (F ∩ cell h p) * volume (cell h p \ F))) :=
    Finset.sum_le_sum fun p _ =>
      cell_symmDiff_poly_bound hE hF (measurableSet_cell h p)
        (by rw [volume_cell_eq p]; exact hVfin)
  have hE_sum := sum_shift_le hE hEtr
  have hF_sum := sum_shift_le hF hFtr
  calc V * volume ((E ∆ F) ∩ closedBall c 1)
      ≤ ∑ p ∈ G, (ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2) +
          2 * (volume (E ∩ cell h p) * volume (cell h p \ E) +
            volume (F ∩ cell h p) * volume (cell h p \ F))) := lhs_le.trans cell_bounds
    _ = (∑ p ∈ G, ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2)) +
        2 * ((∑ p ∈ G, volume (E ∩ cell h p) * volume (cell h p \ E)) +
          (∑ p ∈ G, volume (F ∩ cell h p) * volume (cell h p \ F))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ p ∈ G, ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2)) +
        2 * (64 * V * η + 64 * V * η) := by
        gcongr
    _ = (∑ p ∈ G, ENNReal.ofReal ((volume.real (E ∩ cell h p) - volume.real (F ∩ cell h p)) ^ 2)) +
        256 * V * η := by ring

lemma single_scale_step {d : ℕ → Plane} {A : ℕ → Set Plane}
    (hd : DenseRange d) (hA : ∀ n, MeasurableSet (A n))
    (hu : ∀ k (ε : ℝ≥0∞), 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall (d k) 1) < ε)
    (k m : ℕ) :
    ∃ (h : ℝ) (G : Finset (ℤ × ℤ)) (r : ℝ),
      0 < h ∧ 0 < r ∧
      ∀ n1 n2 : ℕ,
        (∀ p ∈ G, |volume.real (A n1 ∩ cell h p) / volume.real (cell h (0, 0)) -
          volume.real (A n2 ∩ cell h p) / volume.real (cell h (0, 0))| ≤ r) →
        volume ((A n1 ∆ A n2) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
  let τ : ℝ := (1 / 2 : ℝ) ^ (m + 1)
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨δ, hδ_pos, hδ_le, hδ_tr⟩ :=
    local_equicont_ball_two hd hu k (ENNReal.ofReal_pos.mpr (show 0 < τ / 256 by positivity))
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_le : h ≤ 1 / 2 := by dsimp [h]; linarith
  obtain ⟨hVpos, hVfin, _⟩ := volume_cell_zero_pos_and_lt_top hh_pos
  let v : ℝ := volume.real (cell h (0, 0))
  have hv0 : 0 < v := ENNReal.toReal_pos hVpos.ne' hVfin
  have hV_eq : volume (cell h (0, 0)) = ENNReal.ofReal v := (ofReal_measureReal hVfin).symm
  let G := gridSet (d k) h
  let r : ℝ := min 1 (τ / ((v + 1) * ((G.card : ℝ) + 1)))
  have hr0 : 0 < r := lt_min zero_lt_one (div_pos hτ_pos (by positivity))
  refine ⟨h, G, r, hh_pos, hr0, fun n1 n2 hclose => ?_⟩
  have h2h : 2 * h = δ := by dsimp [h]; ring
  have hbound := grid_L1_bound (c := d k) hh_pos hh_le (hA n1) (hA n2)
    (fun w hw => by rw [h2h] at hw; exact hδ_tr w hw n1)
    (fun w hw => by rw [h2h] at hw; exact hδ_tr w hw n2)
  dsimp only at hbound
  have hdiff_cell : ∀ p ∈ G,
      (volume.real (A n1 ∩ cell h p) - volume.real (A n2 ∩ cell h p)) ^ 2 ≤ v ^ 2 * r ^ 2 := by
    intro p hpG
    have htheta : |volume.real (A n1 ∩ cell h p) / v -
        volume.real (A n2 ∩ cell h p) / v| ≤ r := hclose p hpG
    have hval : |volume.real (A n1 ∩ cell h p) - volume.real (A n2 ∩ cell h p)| ≤ v * r := by
      have hdiv : volume.real (A n1 ∩ cell h p) - volume.real (A n2 ∩ cell h p) =
          v * (volume.real (A n1 ∩ cell h p) / v - volume.real (A n2 ∩ cell h p) / v) := by
        field_simp [hv0.ne']
      rw [hdiv, abs_mul, abs_of_pos hv0]
      exact mul_le_mul_of_nonneg_left htheta hv0.le
    have hsq := sq_le_sq.mpr (hval.trans_eq (abs_of_nonneg (by positivity)).symm)
    simpa only [mul_pow] using hsq
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_le_frac : r ≤ τ / ((v + 1) * ((G.card : ℝ) + 1)) := min_le_right _ _
  have hr2_le : r ^ 2 ≤ r := by nlinarith [hr0, hr_le_one]
  have hcard_mul : (G.card : ℝ) * (v ^ 2 * r ^ 2) ≤ v * τ := by
    have h1 : r * ((v + 1) * ((G.card : ℝ) + 1)) ≤ τ :=
      (le_div_iff₀ (by positivity)).mp hr_le_frac
    have h2 : v * (G.card : ℝ) * r ^ 2 ≤ v * (G.card : ℝ) * r :=
      mul_le_mul_of_nonneg_left hr2_le (by positivity)
    have h3 : v * (G.card : ℝ) * r ≤ r * ((v + 1) * ((G.card : ℝ) + 1)) := by
      have hcoef : v * (G.card : ℝ) ≤ (v + 1) * ((G.card : ℝ) + 1) := by nlinarith [hv0]
      nlinarith [mul_le_mul_of_nonneg_left hcoef hr0.le]
    nlinarith
  have hsum_sq : (∑ p ∈ G, ENNReal.ofReal
      ((volume.real (A n1 ∩ cell h p) - volume.real (A n2 ∩ cell h p)) ^ 2)) ≤
      ENNReal.ofReal (v * τ) := by
    calc (∑ p ∈ G, ENNReal.ofReal
        ((volume.real (A n1 ∩ cell h p) - volume.real (A n2 ∩ cell h p)) ^ 2))
        ≤ ∑ _p ∈ G, ENNReal.ofReal (v ^ 2 * r ^ 2) :=
          Finset.sum_le_sum fun p hp => ENNReal.ofReal_le_ofReal (hdiff_cell p hp)
      _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (v ^ 2 * r ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((G.card : ℝ) * (v ^ 2 * r ^ 2)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (v * τ) := ENNReal.ofReal_le_ofReal hcard_mul
  have herr_eq : 256 * volume (cell h (0, 0)) * ENNReal.ofReal (τ / 256) =
      ENNReal.ofReal (v * τ) := by
    have h256 : (256 : ℝ≥0∞) = ENNReal.ofReal 256 := by norm_num
    rw [h256, hV_eq, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have htwo_τ : ENNReal.ofReal (v * τ) + ENNReal.ofReal (v * τ) =
      volume (cell h (0, 0)) * ((1 / 2 : ℝ≥0∞) ^ m) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hV_eq]
    have hsum_v : v * τ + v * τ = v * ((1 / 2 : ℝ) ^ m) := by dsimp [τ]; ring
    rw [hsum_v, ENNReal.ofReal_mul hv0.le, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have htot : volume (cell h (0, 0)) * volume ((A n1 ∆ A n2) ∩ closedBall (d k) 1) ≤
      volume (cell h (0, 0)) * ((1 / 2 : ℝ≥0∞) ^ m) := by
    rw [herr_eq] at hbound
    exact (hbound.trans (add_le_add hsum_sq le_rfl)).trans_eq htwo_τ
  calc volume ((A n1 ∆ A n2) ∩ closedBall (d k) 1)
      = (volume (cell h (0, 0)))⁻¹ *
          (volume (cell h (0, 0)) * volume ((A n1 ∆ A n2) ∩ closedBall (d k) 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hVpos.ne' hVfin, one_mul]
    _ ≤ (volume (cell h (0, 0)))⁻¹ *
          (volume (cell h (0, 0)) * ((1 / 2 : ℝ≥0∞) ^ m)) :=
          ennreal_mul_le_left htot _
    _ = (1 / 2 : ℝ≥0∞) ^ m := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hVpos.ne' hVfin, one_mul]

lemma ratio_in_unit_interval (S : Set Plane) {h : ℝ} (hh : 0 < h) (p : ℤ × ℤ) :
    volume.real (S ∩ cell h p) / volume.real (cell h (0, 0)) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hp, hf, _⟩ := volume_cell_zero_pos_and_lt_top hh
  have hv : 0 < volume.real (cell h (0, 0)) := ENNReal.toReal_pos hp.ne' hf
  refine ⟨div_nonneg measureReal_nonneg hv.le, (div_le_one hv).mpr ?_⟩
  have hfp : volume (cell h p) ≠ ∞ := by rw [volume_cell_eq p]; exact hf
  have hle := measureReal_mono (inter_subset_right : S ∩ cell h p ⊆ cell h p) hfp
  simpa only [measureReal_def, volume_cell_eq p] using hle

lemma geom_half_sum_le_two (N : ℕ) : ∑ i ∈ Finset.range N, ((1 / 2 : ℝ≥0∞) ^ i) ≤ 2 := by
  have hreal : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ', ← Finset.mul_sum, pow_zero]
      linarith
  have heq : ∑ i ∈ Finset.range N, ((1 / 2 : ℝ≥0∞) ^ i) =
      ENNReal.ofReal (∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [heq]
  exact (ENNReal.ofReal_le_ofReal (hreal N)).trans_eq (by norm_num)

end Mo219860H2Proof

open Mo219860H2Proof

theorem OMA.solution : OMA.R_mo_219860_R1.H2 := by
  classical
  intro d A hd hA hu
  choose h G r hh_pos hr_pos hstep using single_scale_step hd hA hu
  let seq : ℕ → ∀ _ : ℕ × ℕ × ℤ × ℤ, Icc (0 : ℝ) 1 := fun n idx =>
    ⟨volume.real (A n ∩ cell (h idx.1 idx.2.1) idx.2.2) /
      volume.real (cell (h idx.1 idx.2.1) (0, 0)),
      ratio_in_unit_interval (A n) (hh_pos idx.1 idx.2.1) idx.2.2⟩
  obtain ⟨limPt, ψ, hψ_mono, hψ_conv⟩ := CompactSpace.tendsto_subseq seq
  have hpair_small : ∀ m : ℕ, ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ k ≤ m,
      volume ((A (ψ a) ∆ A (ψ b)) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    have hk_ev : ∀ k : ℕ, ∃ Nk : ℕ, ∀ a b : ℕ, Nk ≤ a → Nk ≤ b →
        volume ((A (ψ a) ∆ A (ψ b)) ∩ closedBall (d k) 1) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      intro k
      have hcoord_ev : ∀ p ∈ G k m, ∀ᶠ a : ℕ in atTop,
          |((seq (ψ a) (k, m, p) : Icc (0 : ℝ) 1) : ℝ) - (limPt (k, m, p) : ℝ)| < r k m / 2 := by
        intro p _
        have hcont : Continuous
            (fun f : ∀ _ : ℕ × ℕ × ℤ × ℤ, Icc (0 : ℝ) 1 => ((f (k, m, p) : Icc (0 : ℝ) 1) : ℝ)) :=
          continuous_subtype_val.comp (continuous_apply (k, m, p))
        exact Metric.tendsto_nhds.mp ((hcont.tendsto limPt).comp hψ_conv)
          (r k m / 2) (half_pos (hr_pos k m))
      obtain ⟨Nk, hNk⟩ := eventually_atTop.mp (eventually_finset_all (G k m) hcoord_ev)
      refine ⟨Nk, fun a b ha hb => hstep k m (ψ a) (ψ b) fun p hpG => ?_⟩
      have ha_p := hNk a ha p hpG
      have hb_p := hNk b hb p hpG
      have hb_symm : |(limPt (k, m, p) : ℝ) - ((seq (ψ b) (k, m, p) : Icc (0 : ℝ) 1) : ℝ)| <
          r k m / 2 := by
        rwa [abs_sub_comm]
      have tri := abs_sub_le
        ((seq (ψ a) (k, m, p) : Icc (0 : ℝ) 1) : ℝ)
        (limPt (k, m, p) : ℝ)
        ((seq (ψ b) (k, m, p) : Icc (0 : ℝ) 1) : ℝ)
      exact (by linarith [ha_p, hb_symm, tri] :
        |((seq (ψ a) (k, m, p) : Icc (0 : ℝ) 1) : ℝ) -
          ((seq (ψ b) (k, m, p) : Icc (0 : ℝ) 1) : ℝ)| ≤ r k m)
    choose Nk hNk using hk_ev
    refine ⟨(Finset.range (m + 1)).sup Nk, fun a b ha hb k hkm => ?_⟩
    have hle : Nk k ≤ (Finset.range (m + 1)).sup Nk :=
      Finset.le_sup (f := Nk) (Finset.mem_range.mpr (by omega))
    exact hNk k a b (hle.trans ha) (hle.trans hb)
  choose Nseq hNseq using hpair_small
  let idx : ℕ → ℕ := Nat.rec (Nseq 0) (fun m prev => max (prev + 1) (Nseq (m + 1)))
  have hidx_strict : StrictMono idx :=
    strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hidx_ge : ∀ m, Nseq m ≤ idx m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  refine ⟨ψ ∘ idx, hψ_mono.comp hidx_strict, fun k => ?_⟩
  let f : ℕ → ℝ≥0∞ := fun n =>
    volume ((A (ψ (idx n)) ∆ A (ψ (idx (n + 1)))) ∩ closedBall (d k) 1)
  have hf_tail : ∀ n, k ≤ n → f n ≤ (1 / 2 : ℝ≥0∞) ^ n := fun n hkn =>
    hNseq n (idx n) (idx (n + 1)) (hidx_ge n)
      ((hidx_ge n).trans (hidx_strict (Nat.lt_succ_self n)).le) k hkn
  have htsum_le : (∑' n, f n) ≤ (∑ i ∈ Finset.range k, f i) + 2 := by
    refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < k) f]
    have hhead : ∑ i ∈ (Finset.range M).filter (fun i => i < k), f i ≤
        ∑ i ∈ Finset.range k, f i :=
      Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have htail : ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < k), f i ≤ 2 := by
      calc ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < k), f i
          ≤ ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < k), ((1 / 2 : ℝ≥0∞) ^ i) :=
            Finset.sum_le_sum fun i hi =>
              hf_tail i (not_lt.mp (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ Finset.range M, ((1 / 2 : ℝ≥0∞) ^ i) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ 2 := geom_half_sum_le_two M
    exact add_le_add hhead htail
  have hhead_lt_top : (∑ i ∈ Finset.range k, f i) < ∞ :=
    ENNReal.sum_lt_top.mpr fun i _ =>
      (measure_mono inter_subset_right).trans_lt (measure_closedBall_lt_top ..)
  exact (htsum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hhead_lt_top, by norm_num⟩)).ne
