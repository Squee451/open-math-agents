import OMAStatements.S_mo_181577
import Mathlib

private lemma card_RS {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    (OMA.S_mo_181577.RS n k α).ncard = (Fintype.card F) ^ (k + 1) := by
  let polyOf : (Fin (k + 1) → F) → Polynomial F :=
    fun a => ∑ j : Fin (k + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  let ev : (Fin (k + 1) → F) → (Fin n → F) :=
    fun a i => (polyOf a).eval (α i)
  have hdeg : ∀ a : Fin (k + 1) → F, (polyOf a).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    intro a
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr ?_
    intro j _
    calc (Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).degree
        ≤ (Polynomial.C (a j)).degree + (Polynomial.X ^ (j : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((j : ℕ) : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le (j : ℕ)
      _ = ((j : ℕ) : WithBot ℕ) := zero_add _
      _ < ((k + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
  have hcoeff : ∀ (a : Fin (k + 1) → F) (j : Fin (k + 1)), (polyOf a).coeff (j : ℕ) = a j := by
    intro a j
    dsimp [polyOf]
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro l _ hlj
      have hne : (j : ℕ) ≠ (l : ℕ) := fun h => hlj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hrange : Set.range ev = OMA.S_mo_181577.RS n k α := by
    ext c
    simp only [Set.mem_range, OMA.S_mo_181577.RS, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨polyOf a, hdeg a, fun _ => rfl⟩
    · rintro ⟨p, hp, hc⟩
      refine ⟨fun j => p.coeff (j : ℕ), ?_⟩
      have hp_eq : polyOf (fun j => p.coeff (j : ℕ)) = p := by
        ext m
        by_cases hm : m < k + 1
        · exact hcoeff (fun j => p.coeff (j : ℕ)) ⟨m, hm⟩
        · have h1 : (polyOf (fun j => p.coeff (j : ℕ))).coeff m = 0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact lt_of_lt_of_le (hdeg _) (WithBot.coe_le_coe.mpr (show k + 1 ≤ m by omega))
          have h2 : p.coeff m = 0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (show k + 1 ≤ m by omega))
          rw [h1, h2]
      funext i
      dsimp [ev]
      rw [hp_eq, hc i]
  have hinj : Function.Injective ev := by
    intro a b hab
    have hdiff_zero : polyOf a - polyOf b = 0 := by
      by_contra hne
      have hdeg_lt : (polyOf a - polyOf b).degree < ((k + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hdeg a) (hdeg b))
      have hnatdeg : (polyOf a - polyOf b).natDegree < k + 1 := by
        rw [Polynomial.degree_eq_natDegree hne] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
      have hroots : ∀ x ∈ Finset.univ.image α, (polyOf a - polyOf b).eval x = 0 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have hi := congrFun hab i
        dsimp [ev] at hi
        simp [Polynomial.eval_sub, hi]
      have hcard_roots : n ≤ (polyOf a - polyOf b).roots.card := by
        have hsub : (Finset.univ.image α).val ≤ (polyOf a - polyOf b).roots := by
          rw [Multiset.le_iff_subset (Finset.nodup _)]
          intro x hx
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
          exact hroots x hx
        have hle := Multiset.card_le_card hsub
        rw [Finset.card_val, Finset.card_image_of_injective _ hα, Finset.card_fin] at hle
        exact hle
      have hle_deg := Polynomial.card_roots' (polyOf a - polyOf b)
      omega
    funext j
    have h0 := congrArg (fun p => p.coeff (j : ℕ)) hdiff_zero
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero, hcoeff a j, hcoeff b j, sub_eq_zero] at h0
    exact h0
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

private lemma card_hamming_sphere {F : Type} [Fintype F] [DecidableEq F]
    (n m : ℕ) (c : Fin n → F) :
    (Finset.univ.filter fun r : Fin n → F => hammingDist c r = m).card =
      n.choose m * (Fintype.card F - 1) ^ m := by
  have hpart : (Finset.univ.filter fun r : Fin n → F => hammingDist c r = m).card =
      ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun r : Fin n → F =>
          (Finset.univ.filter fun i : Fin n => c i ≠ r i) = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ, hammingDist]
      constructor
      · intro h
        exact ⟨Finset.univ.filter fun i => c i ≠ r i, h, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact hs
    · intro s1 _ s2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact hne (hr1.symm.trans hr2)
  rw [hpart]
  have hfiber : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter fun r : Fin n → F =>
        (Finset.univ.filter fun i : Fin n => c i ≠ r i) = s).card =
        (Fintype.card F - 1) ^ m := by
    intro s hs
    have hscard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    have hbij : (Finset.univ.filter fun r : Fin n → F =>
        (Finset.univ.filter fun i : Fin n => c i ≠ r i) = s).card =
        Fintype.card ((i : s) → {x : F // x ≠ c i.1}) := by
      rw [← Finset.card_univ]
      apply Finset.card_bij (fun r hr => fun i : s =>
        ⟨r i.1, by
          have hmem : i.1 ∈ Finset.univ.filter (fun j : Fin n => c j ≠ r j) := by
            rw [(Finset.mem_filter.mp hr).2]
            exact i.2
          exact (Finset.mem_filter.mp hmem).2.symm⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro r1 hr1 r2 hr2 h
        have h1 := (Finset.mem_filter.mp hr1).2
        have h2 := (Finset.mem_filter.mp hr2).2
        funext i
        by_cases hi : i ∈ s
        · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
        · have h1i : c i = r1 i := by
            by_contra hne
            exact hi (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          have h2i : c i = r2 i := by
            by_contra hne
            exact hi (h2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [← h1i, ← h2i]
      · intro g _
        refine ⟨fun i => if hi : i ∈ s then (g ⟨i, hi⟩).1 else c i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          by_cases hi : i ∈ s
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hi, hi, iff_true]
            exact (g ⟨i, hi⟩).2.symm
          · simp [hi]
        · funext i
          ext
          simp [i.2]
    rw [hbij, Fintype.card_pi]
    have hsub : ∀ i : s, Fintype.card {x : F // x ≠ c i.1} = Fintype.card F - 1 := by
      intro i
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [hsub, hscard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_hamming_ball {F : Type} [Fintype F] [DecidableEq F]
    (n e : ℕ) (c : Fin n → F) :
    (Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e).card =
      ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  have hunion : (Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e) =
      (Finset.range (e + 1)).biUnion
        (fun i => Finset.univ.filter fun r : Fin n → F => hammingDist c r = i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨hammingDist c r, by omega, rfl⟩
    · rintro ⟨i, hi, heq⟩; omega
  rw [hunion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact card_hamming_sphere n i c
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    exact hij (hr1.symm.trans hr2)

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hkn
  classical
  let C : Finset (Fin n → F) := (OMA.S_mo_181577.RS n k α).toFinset
  have hC_card : C.card = (Fintype.card F) ^ (k + 1) := by
    rw [← Set.ncard_eq_toFinset_card']
    exact card_RS n k α hα hkn
  have hq1 : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  constructor
  · congr 1
    have hnum : (∑ r : Fin n → F,
          (Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ hammingDist c r ≤ e} : ℚ)) =
        (∑ r : Fin n → F,
          ((C.filter fun c => hammingDist c r ≤ e).card : ℚ)) := by
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext c
      simp [C]
    rw [hnum]
    have hnat : ∑ r : Fin n → F, (C.filter fun c => hammingDist c r ≤ e).card =
        C.card * ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
      calc ∑ r : Fin n → F, (C.filter fun c => hammingDist c r ≤ e).card
          = ∑ r : Fin n → F, ∑ c ∈ C, if hammingDist c r ≤ e then 1 else 0 := by
              simp only [Finset.card_filter]
        _ = ∑ c ∈ C, ∑ r : Fin n → F, if hammingDist c r ≤ e then 1 else 0 := Finset.sum_comm
        _ = ∑ c ∈ C, (Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e).card := by
              simp only [Finset.card_filter]
        _ = ∑ _c ∈ C, ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
              apply Finset.sum_congr rfl
              intro c _
              exact card_hamming_ball n e c
        _ = C.card * ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
              simp [Finset.sum_const, smul_eq_mul]
    rw [← Nat.cast_sum, hnat, hC_card]
    push_cast
    simp_rw [hq1]
  · congr 1
    have hnum : (∑ r : Fin n → F,
          (Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ hammingDist c r = e} : ℚ)) =
        (∑ r : Fin n → F,
          ((C.filter fun c => hammingDist c r = e).card : ℚ)) := by
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext c
      simp [C]
    rw [hnum]
    have hnat : ∑ r : Fin n → F, (C.filter fun c => hammingDist c r = e).card =
        C.card * (n.choose e * (Fintype.card F - 1) ^ e) := by
      calc ∑ r : Fin n → F, (C.filter fun c => hammingDist c r = e).card
          = ∑ r : Fin n → F, ∑ c ∈ C, if hammingDist c r = e then 1 else 0 := by
              simp only [Finset.card_filter]
        _ = ∑ c ∈ C, ∑ r : Fin n → F, if hammingDist c r = e then 1 else 0 := Finset.sum_comm
        _ = ∑ c ∈ C, (Finset.univ.filter fun r : Fin n → F => hammingDist c r = e).card := by
              simp only [Finset.card_filter]
        _ = ∑ _c ∈ C, n.choose e * (Fintype.card F - 1) ^ e := by
              apply Finset.sum_congr rfl
              intro c _
              exact card_hamming_sphere n e c
        _ = C.card * (n.choose e * (Fintype.card F - 1) ^ e) := by
              simp [Finset.sum_const, smul_eq_mul]
    rw [← Nat.cast_sum, hnat, hC_card]
    push_cast
    rw [hq1]
