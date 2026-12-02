import OMAStatements.S_mo_332991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l (1 : ℝ), ?_⟩
    intro v v' h
    funext i
    ext l
    have hl := h i l
    simp only [EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial] at hl
    exact hl
  · intro k hk q
    have hlt : ∃ i : Fin n, k i < d := by
      by_contra h
      push Not at h
      have hsum : n * d ≤ ∑ i : Fin n, k i := by
        calc n * d = ∑ _i : Fin n, d := by simp
          _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum (fun i _ => h i)
      omega
    obtain ⟨i, hi⟩ := hlt
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range (q i))
    have hS_lt : Module.finrank ℝ S < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      have h1 : Module.finrank ℝ S ≤ k i := by
        have hle := finrank_span_le_card (R := ℝ) (Set.range (q i))
        have hcard : (Set.range (q i)).toFinset.card ≤ k i := by
          calc (Set.range (q i)).toFinset.card
              = (Finset.univ.image (q i)).card := by
                congr 1
                ext x
                simp
            _ ≤ (Finset.univ : Finset (Fin (k i))).card := Finset.card_image_le
            _ = k i := by simp
        exact hle.trans (by simpa [Set.toFinset_card] using hcard)
      rw [finrank_euclideanSpace_fin]
      omega
    have hS_ne : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hS_lt
      exact lt_irrefl _ hS_lt
    have hS_orth_ne : Sᗮ ≠ ⊥ := by
      intro hbot
      have : S = ⊤ := by
        rw [← S.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
      exact hS_ne this
    obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth_ne
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ w)ᗮ
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have hwW : w ∈ W := by rw [htop]; trivial
      have : inner ℝ w w = 0 := hwW w (Submodule.mem_span_singleton_self w)
      exact hw0 (inner_self_eq_zero.mp this)
    let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := W.reflection
    refine ⟨i, W, hW_ne, R, ?_⟩
    intro v hv_unit hv_inj hviW hv_disj
    have hRvi_ne : R (v i) ≠ v i := by
      intro heq
      have hproj : W.reflection (v i) = v i := heq
      rw [Submodule.reflection_apply] at hproj
      have h2 : (2 : ℝ) • (W.orthogonalProjection (v i) : EuclideanSpace ℝ (Fin d)) =
          (2 : ℝ) • v i := by
        have : (2 : ℝ) • (W.orthogonalProjection (v i) : EuclideanSpace ℝ (Fin d)) - v i = v i := by
          simpa [two_smul] using hproj
        have hadd := congrArg (fun x => x + v i) this
        simpa [sub_add_cancel, two_smul] using hadd
      have hEq : (W.orthogonalProjection (v i) : EuclideanSpace ℝ (Fin d)) = v i :=
        smul_right_injective (EuclideanSpace ℝ (Fin d)) (by norm_num : (2 : ℝ) ≠ 0) h2
      have : v i ∈ W := by
        rw [← hEq]
        exact (W.orthogonalProjection (v i)).2
      exact hviW this
    let v' : Fin n → EuclideanSpace ℝ (Fin d) := Function.update v i (R (v i))
    refine ⟨v', ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji
        simp [v', R.norm_map, hv_unit]
      · simp [v', hji, hv_unit]
    · intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha
        simp only [v', Function.update_self, Function.update_of_ne hb] at hab
        exact absurd hab.symm (hv_disj b hb)
      · subst hb
        simp only [v', Function.update_self, Function.update_of_ne ha] at hab
        exact absurd hab (hv_disj a ha)
      · simp only [v', Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hv_inj hab
    · intro heq
      have h1 := congrFun heq i
      simp only [v', Function.update_self] at h1
      exact hRvi_ne h1
    · intro j l
      by_cases hji : j = i
      · subst hji
        simp only [v', Function.update_self]
        have hqW : q j l ∈ W := by
          intro x hx
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨c, rfl⟩ := hx
          have hqw : inner ℝ (q j l) w = 0 :=
            hwS (q j l) (Submodule.subset_span ⟨l, rfl⟩)
          rw [inner_smul_left, real_inner_comm, hqw, mul_zero]
        have hRq : R (q j l) = q j l := by
          change W.reflection (q j l) = q j l
          rw [Submodule.reflection_apply]
          have hproj : W.starProjection (q j l) = q j l :=
            W.starProjection_eq_self_iff.mpr hqW
          rw [hproj, two_smul]
          abel
        calc inner ℝ (q j l) (R (v j))
            = inner ℝ (R (q j l)) (R (v j)) := by rw [hRq]
          _ = inner ℝ (q j l) (v j) := R.inner_map_map (q j l) (v j)
      · simp [v', hji]
