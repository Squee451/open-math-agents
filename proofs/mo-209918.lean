import OMAStatements.S_mo_209918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hU_open hU_preconn hW_an hW_fd
  by_contra h_unb
  push Not at h_unb
  have hU_nonempty : U.Nonempty := by
    obtain ⟨z, hz, _⟩ := h_unb 0
    exact ⟨z, hz⟩
  have h_exists_f : ∀ n : ℕ, ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f U ∧
      (∃ z ∈ U, f z ≠ 0) ∧
      (∀ z ∈ U, Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ n → f z = 0) := by
    intro n
    obtain ⟨z₀, hz₀U, h_lt⟩ := h_unb n
    have h_le : n + 1 ≤ Module.finrank ℂ (LinearMap.range (W z₀ : H →ₗ[ℂ] H)) := h_lt
    have : FiniteDimensional ℂ (LinearMap.range (W z₀ : H →ₗ[ℂ] H)) := hW_fd z₀ hz₀U
    let b := Module.finBasis ℂ (LinearMap.range (W z₀ : H →ₗ[ℂ] H))
    let e : Fin (n + 1) → Fin (Module.finrank ℂ (LinearMap.range (W z₀ : H →ₗ[ℂ] H))) :=
      Fin.castLE h_le
    have h_b_li : LinearIndependent ℂ (fun i : Fin (n + 1) => b (e i)) :=
      b.linearIndependent.comp e (Fin.castLE_injective h_le)
    have h_mem : ∀ i : Fin (n + 1), ∃ u : H, W z₀ u = (b (e i) : H) := fun i => (b (e i)).2
    choose u hu using h_mem
    have h_li : LinearIndependent ℂ (fun i : Fin (n + 1) => W z₀ (u i)) := by
      have h_sub := h_b_li.map' (LinearMap.range (W z₀ : H →ₗ[ℂ] H)).subtype (Submodule.ker_subtype _)
      have h_eq : (fun i : Fin (n + 1) => W z₀ (u i)) =
          ⇑(LinearMap.range (W z₀ : H →ₗ[ℂ] H)).subtype ∘ (fun i => b (e i)) := by
        ext i
        exact hu i
      rw [h_eq]
      exact h_sub
    let M : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun z i j => @inner ℂ H _ (W z₀ (u i)) (W z (u j))
    let f : ℂ → ℂ := fun z => (M z).det
    refine ⟨f, ?_, ⟨z₀, hz₀U, ?_⟩, ?_⟩
    · intro z hz
      have h_entry : ∀ i j : Fin (n + 1), AnalyticAt ℂ (fun w => M w i j) z := by
        intro i j
        let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
          (innerSL ℂ (W z₀ (u i))).comp (ContinuousLinearMap.apply ℂ H (u j))
        have hL : AnalyticAt ℂ L (W z) := L.analyticAt (W z)
        exact hL.comp (hW_an z hz)
      have h_an :=
        Finset.analyticAt_sum (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))) fun σ _ =>
          (analyticAt_const (v := ((Equiv.Perm.sign σ : ℤ) : ℂ))).mul
            (Finset.analyticAt_prod (Finset.univ : Finset (Fin (n + 1))) fun i _ => h_entry (σ i) i)
      refine h_an.congr (Filter.Eventually.of_forall fun w => ?_)
      simp [f, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Finset.sum_apply, Finset.prod_apply]
    · intro hdet
      obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have h_sum_zero : ∑ j : Fin (n + 1), c j • W z₀ (u j) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ)]
        calc
          @inner ℂ H _ (∑ j : Fin (n + 1), c j • W z₀ (u j)) (∑ j : Fin (n + 1), c j • W z₀ (u j))
              = ∑ i : Fin (n + 1), starRingEnd ℂ (c i) *
                  ∑ j : Fin (n + 1), @inner ℂ H _ (W z₀ (u i)) (W z₀ (u j)) * c j := by
                rw [sum_inner]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [inner_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [inner_smul_left, inner_smul_right]
                ring
          _ = ∑ i : Fin (n + 1), starRingEnd ℂ (c i) * (M z₀).mulVec c i := by
                simp only [M, Matrix.mulVec, dotProduct]
          _ = 0 := by
                simp [hMc]
      have hc_zero : c = 0 := by
        ext j
        exact Fintype.linearIndependent_iff.mp h_li c h_sum_zero j
      exact hc_ne hc_zero
    · intro z hzU h_rk
      have : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) := hW_fd z hzU
      let v : Fin (n + 1) → LinearMap.range (W z : H →ₗ[ℂ] H) :=
        fun j => ⟨W z (u j), ⟨u j, rfl⟩⟩
      have h_not_li : ¬ LinearIndependent ℂ v := by
        intro h_v_li
        have h_card := h_v_li.fintype_card_le_finrank
        simp only [Fintype.card_fin] at h_card
        omega
      rw [Fintype.linearIndependent_iff] at h_not_li
      push Not at h_not_li
      obtain ⟨c, hc_sum, j₀, hj₀⟩ := h_not_li
      have hc_ne : c ≠ 0 := fun h => hj₀ (by simp [h])
      have h_sum_H : ∑ j : Fin (n + 1), c j • W z (u j) = 0 := by
        have h_val := congr_arg Subtype.val hc_sum
        simpa [v] using h_val
      have hMc : (M z).mulVec c = 0 := by
        ext i
        simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h_inner : @inner ℂ H _ (W z₀ (u i)) (∑ j : Fin (n + 1), c j • W z (u j)) = 0 := by
          rw [h_sum_H, inner_zero_right]
        rw [inner_sum] at h_inner
        simpa only [inner_smul_right, mul_comm] using h_inner
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hMc⟩
  choose f hf_an hf_nz hf_zero using h_exists_f
  let V : ℕ → Set ℂ := fun n => {z ∈ U | f n z ≠ 0} ∪ (closure U)ᶜ
  have hV_open : ∀ n : ℕ, IsOpen (V n) := by
    intro n
    apply IsOpen.union _ isClosed_closure.isOpen_compl
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hfz⟩
    have h1 : U ∈ nhds z := hU_open.mem_nhds hzU
    have h2 : {w | f n w ≠ 0} ∈ nhds z :=
      (hf_an n z hzU).continuousAt.eventually_ne hfz
    exact Filter.inter_mem h1 h2
  have hV_dense : ∀ n : ℕ, Dense (V n) := by
    intro n
    rw [dense_iff_inter_open]
    intro O hO hO_ne
    obtain ⟨x, hxO⟩ := hO_ne
    by_cases hx : x ∈ closure U
    · obtain ⟨w, hwO, hwU⟩ := mem_closure_iff.mp hx O hO hxO
      by_contra h_empty
      have h_sub : O ∩ U ⊆ {z | f n z = 0} := by
        intro z ⟨hzO, hzU⟩
        by_contra hfz
        exact h_empty ⟨z, hzO, Or.inl ⟨hzU, hfz⟩⟩
      have h_ev : f n =ᶠ[nhds w] 0 := by
        filter_upwards [(hO.inter hU_open).mem_nhds ⟨hwO, hwU⟩] with z hz
        exact h_sub hz
      have h_eq0 : Set.EqOn (f n) 0 U :=
        (hf_an n).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn hwU h_ev
      obtain ⟨z₀, hz₀U, hfz₀⟩ := hf_nz n
      exact hfz₀ (h_eq0 hz₀U)
    · exact ⟨x, hxO, Or.inr hx⟩
  have h_dense_iInter : Dense (⋂ n : ℕ, V n) := dense_iInter_of_isOpen hV_open hV_dense
  obtain ⟨z, hzU, hzV⟩ := h_dense_iInter.inter_open_nonempty U hU_open hU_nonempty
  let N := Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))
  have hzVN : z ∈ V N := Set.mem_iInter.mp hzV N
  rcases hzVN with ⟨_, hfz⟩ | hz_nc
  · exact hfz (hf_zero N z hzU le_rfl)
  · exact hz_nc (subset_closure hzU)
