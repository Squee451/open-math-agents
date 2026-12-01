import OMAReductions.R_arxiv_2605_20131_R1
import Mathlib

open scoped BigOperators
open Polynomial

namespace Arxiv2605H3

open OMA.S_arxiv_2605_20131
open OMA.R_arxiv_2605_20131_R1

/-! ## Section 1: Block Permutations, Bruhat Order, R and KL Factorization -/

def block {a b : ℕ} (u : Perm a) (v : Perm b) : Perm (a + b) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr u v)

@[simp] lemma block_castAdd {a b : ℕ} (u : Perm a) (v : Perm b) (i : Fin a) :
    block u v (Fin.castAdd b i) = Fin.castAdd b (u i) := by
  simp [block]

@[simp] lemma block_natAdd {a b : ℕ} (u : Perm a) (v : Perm b) (j : Fin b) :
    block u v (Fin.natAdd a j) = Fin.natAdd a (v j) := by
  simp [block]

lemma block_one_one (a b : ℕ) : block (1 : Perm a) (1 : Perm b) = 1 := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [block]

lemma block_mul {a b : ℕ} (u₁ u₂ : Perm a) (v₁ v₂ : Perm b) :
    block (u₁ * u₂) (v₁ * v₂) = block u₁ v₁ * block u₂ v₂ := by
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [block]

lemma block_injective {a b : ℕ} {u₁ u₂ : Perm a} {v₁ v₂ : Perm b}
    (h : block u₁ v₁ = block u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨Equiv.ext fun i => ?_, Equiv.ext fun j => ?_⟩
  · simpa using Equiv.congr_fun h (Fin.castAdd b i)
  · simpa using Equiv.congr_fun h (Fin.natAdd a j)

lemma block_swap_left {a b : ℕ} (i j : Fin a) :
    block (Equiv.swap i j) (1 : Perm b) = Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) := by
  ext k
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left, block_castAdd, Equiv.swap_apply_def]
    split_ifs with h1 h2 h2 <;> simp_all
  · simp only [finSumFinEquiv_apply_right, block_natAdd, Equiv.Perm.one_apply]
    have h1 : Fin.natAdd a y ≠ Fin.castAdd b i := fun he => by
      have := congrArg Fin.val he; simp at this; omega
    have h2 : Fin.natAdd a y ≠ Fin.castAdd b j := fun he => by
      have := congrArg Fin.val he; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma block_swap_right {a b : ℕ} (i j : Fin b) :
    block (1 : Perm a) (Equiv.swap i j) = Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) := by
  ext k
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left, block_castAdd, Equiv.Perm.one_apply]
    have h1 : Fin.castAdd b x ≠ Fin.natAdd a i := fun he => by
      have := congrArg Fin.val he; simp at this; omega
    have h2 : Fin.castAdd b x ≠ Fin.natAdd a j := fun he => by
      have := congrArg Fin.val he; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [finSumFinEquiv_apply_right, block_natAdd, Equiv.swap_apply_def]
    split_ifs with h1 h2 h2 <;> simp_all

lemma upperPrefixCount_eq_sum {n : ℕ} (w : Perm n) (I J : Fin n) :
    upperPrefixCount w I J = ∑ k : Fin n, if k ≤ I ∧ J ≤ w k then 1 else 0 := by
  classical
  unfold upperPrefixCount
  rw [Finset.sum_boole]
  rfl

lemma upperPrefixCount_block_ll {a b : ℕ} (u : Perm a) (v : Perm b) (i j : Fin a) :
    upperPrefixCount (block u v) (Fin.castAdd b i) (Fin.castAdd b j) = upperPrefixCount u i j := by
  classical
  simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, block_castAdd, block_natAdd]
  have h1 (k : Fin a) : (Fin.castAdd b k ≤ Fin.castAdd b i ∧ Fin.castAdd b j ≤ Fin.castAdd b (u k)) ↔
      (k ≤ i ∧ j ≤ u k) := Iff.rfl
  have h2 (k : Fin b) : ¬ (Fin.natAdd a k ≤ Fin.castAdd b i) := by
    change ¬ (a + k.val ≤ i.val); omega
  simp [h1, h2]

lemma upperPrefixCount_block_lr {a b : ℕ} (u : Perm a) (v : Perm b) (i : Fin a) (j : Fin b) :
    upperPrefixCount (block u v) (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  classical
  simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, block_castAdd, block_natAdd]
  have h1 (k : Fin a) : ¬ (Fin.natAdd a j ≤ Fin.castAdd b (u k)) := by
    change ¬ (a + j.val ≤ (u k).val); omega
  have h2 (k : Fin b) : ¬ (Fin.natAdd a k ≤ Fin.castAdd b i) := by
    change ¬ (a + k.val ≤ i.val); omega
  simp [h1, h2]

lemma upperPrefixCount_block_rl {a b : ℕ} (u : Perm a) (v : Perm b) (i : Fin b) (j : Fin a) :
    upperPrefixCount (block u v) (Fin.natAdd a i) (Fin.castAdd b j) =
      (∑ m : Fin a, if j ≤ m then 1 else 0) + (∑ k : Fin b, if k ≤ i then 1 else 0) := by
  classical
  simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, block_castAdd, block_natAdd]
  have h1 (k : Fin a) : Fin.castAdd b k ≤ Fin.natAdd a i := by
    change k.val ≤ a + i.val; omega
  have h2 (k : Fin a) : Fin.castAdd b j ≤ Fin.castAdd b (u k) ↔ j ≤ u k := Iff.rfl
  have h3 (k : Fin b) : Fin.natAdd a k ≤ Fin.natAdd a i ↔ k ≤ i := by
    change a + k.val ≤ a + i.val ↔ k.val ≤ i.val; omega
  have h4 (k : Fin b) : Fin.castAdd b j ≤ Fin.natAdd a (v k) := by
    change j.val ≤ a + (v k).val; omega
  simp only [h1, true_and, h2, h3, h4, and_true]
  congr 1
  exact Equiv.sum_comp u (fun m : Fin a => if j ≤ m then 1 else 0)

lemma upperPrefixCount_block_rr {a b : ℕ} (u : Perm a) (v : Perm b) (i j : Fin b) :
    upperPrefixCount (block u v) (Fin.natAdd a i) (Fin.natAdd a j) = upperPrefixCount v i j := by
  classical
  simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, block_castAdd, block_natAdd]
  have h1 (k : Fin a) : ¬ (Fin.natAdd a j ≤ Fin.castAdd b (u k)) := by
    change ¬ (a + j.val ≤ (u k).val); omega
  have h2 (k : Fin b) : (Fin.natAdd a k ≤ Fin.natAdd a i ∧ Fin.natAdd a j ≤ Fin.natAdd a (v k)) ↔
      (k ≤ i ∧ j ≤ v k) := by
    change (a + k.val ≤ a + i.val ∧ a + j.val ≤ a + (v k).val) ↔ (k.val ≤ i.val ∧ j.val ≤ (v k).val)
    omega
  simp [h1]

lemma bruhatLE_block_iff {a b : ℕ} (x₁ u : Perm a) (x₂ v : Perm b) :
    BruhatLE (block x₁ x₂) (block u v) ↔ BruhatLE x₁ u ∧ BruhatLE x₂ v := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa [upperPrefixCount_block_ll] using h (Fin.castAdd b i) (Fin.castAdd b j)
    · simpa [upperPrefixCount_block_rr] using h (Fin.natAdd a i) (Fin.natAdd a j)
  · rintro ⟨h1, h2⟩ I J
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective I <;>
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective J
    · simpa [upperPrefixCount_block_ll] using h1 i j
    · simp [upperPrefixCount_block_lr]
    · simp [upperPrefixCount_block_rl]
    · simpa [upperPrefixCount_block_rr] using h2 i j

lemma exists_block_of_bruhatLE {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {z : Perm (a + b)} {u : Perm a} {v : Perm b} (hz : BruhatLE z (block u v)) :
    ∃ (x₁ : Perm a) (x₂ : Perm b), z = block x₁ x₂ := by
  classical
  let i₀ : Fin a := ⟨a - 1, by omega⟩
  let j₀ : Fin b := ⟨0, hb⟩
  have hzero : upperPrefixCount z (Fin.castAdd b i₀) (Fin.natAdd a j₀) = 0 := by
    have hle := hz (Fin.castAdd b i₀) (Fin.natAdd a j₀)
    rw [upperPrefixCount_block_lr] at hle
    omega
  have hleft (i : Fin a) : (z (Fin.castAdd b i)).val < a := by
    by_contra! hge
    have hpos : 0 < upperPrefixCount z (Fin.castAdd b i₀) (Fin.natAdd a j₀) := by
      unfold upperPrefixCount
      apply Finset.card_pos.mpr
      refine ⟨Fin.castAdd b i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · change i.val ≤ a - 1; omega
      · change a + 0 ≤ (z (Fin.castAdd b i)).val; omega
    omega
  let f : Fin a → Fin a := fun i => ⟨(z (Fin.castAdd b i)).val, hleft i⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ he
    have hv : (f i₁).val = (f i₂).val := congrArg Fin.val he
    dsimp [f] at hv
    exact Fin.castAdd_injective a b (z.injective (Fin.ext hv))
  have hf : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  let x₁ : Perm a := Equiv.ofBijective f hf
  have hright (j : Fin b) : a ≤ (z (Fin.natAdd a j)).val := by
    by_contra! hlt
    obtain ⟨i, hi⟩ := hf.2 ⟨(z (Fin.natAdd a j)).val, hlt⟩
    have hv : (f i).val = (z (Fin.natAdd a j)).val := congrArg Fin.val hi
    dsimp [f] at hv
    have hidx := z.injective (Fin.ext hv)
    have := congrArg Fin.val hidx; simp at this; omega
  let g : Fin b → Fin b := fun j => ⟨(z (Fin.natAdd a j)).val - a, by
    have := hright j; have := (z (Fin.natAdd a j)).isLt; omega⟩
  have hginj : Function.Injective g := by
    intro j₁ j₂ he
    have hv : (g j₁).val = (g j₂).val := congrArg Fin.val he
    dsimp [g] at hv
    have h1 := hright j₁; have h2 := hright j₂
    have hzv : z (Fin.natAdd a j₁) = z (Fin.natAdd a j₂) := Fin.ext (by omega)
    exact Fin.natAdd_injective b a (z.injective hzv)
  let x₂ : Perm b := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨x₁, x₂, ?_⟩
  ext k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp [x₁, f]
  · have := hright j
    simp [x₂, g]
    omega

lemma R_block {a b : ℕ} {Ra : PolynomialFamily a} {Rb : PolynomialFamily b} {Rab : PolynomialFamily (a + b)}
    (hRa : RPolynomials Ra) (hRb : RPolynomials Rb) (hRab : RPolynomials Rab)
    (x₁ u : Perm a) (x₂ v : Perm b) :
    Rab (block x₁ x₂) (block u v) = Ra x₁ u * Rb x₂ v := by
  classical
  induction h : inversionCount u + inversionCount v using Nat.strong_induction_on generalizing x₁ u x₂ v with
  | h d ih =>
    by_cases hu : u = 1
    · subst u
      by_cases hv : v = 1
      · subst v
        by_cases hx₁ : x₁ = 1
        · subst x₁
          by_cases hx₂ : x₂ = 1
          · subst x₂; rw [block_one_one, hRab.1, hRa.1, hRb.1, mul_one]
          · have hn2 : ¬ BruhatLE x₂ 1 := fun hb => hx₂ ((bruhatBelowOne x₂).mp hb)
            have hnab : ¬ BruhatLE (block (1 : Perm a) x₂) (block (1 : Perm a) (1 : Perm b)) := by
              rw [bruhatLE_block_iff]; exact fun hh => hn2 hh.2
            rw [hRab.2.1 _ _ hnab, hRb.2.1 _ _ hn2, mul_zero]
        · have hn1 : ¬ BruhatLE x₁ 1 := fun hb => hx₁ ((bruhatBelowOne x₁).mp hb)
          have hnab : ¬ BruhatLE (block x₁ x₂) (block (1 : Perm a) (1 : Perm b)) := by
            rw [bruhatLE_block_iff]; exact fun hh => hn1 hh.1
          rw [hRab.2.1 _ _ hnab, hRa.2.1 _ _ hn1, zero_mul]
      · obtain ⟨i, j, hadj, hdesc⟩ := existsAdjacentDescent v hv
        let s := Equiv.swap i j
        let S := Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j)
        have hcnt := countAfterDescentSwap v i j hadj hdesc
        have hadjS : (Fin.natAdd a j).val = (Fin.natAdd a i).val + 1 := by simp [hadj]; omega
        have hblk_uv : block (1 : Perm a) v * S = block 1 (v * s) := by
          dsimp only [S, s]; rw [← block_swap_right i j, ← block_mul, mul_one]
        have hblk_x : block x₁ x₂ * S = block x₁ (x₂ * s) := by
          dsimp only [S, s]; rw [← block_swap_right i j, ← block_mul, mul_one]
        have hlt_v : inversionCount (v * s) < inversionCount v := by dsimp [s]; omega
        have hlt_S : inversionCount (block (1 : Perm a) v * S) < inversionCount (block (1 : Perm a) v) := by
          rw [hblk_uv]; unfold block; rw [inversionCount_block, inversionCount_block]; omega
        have hlt_x_iff : (inversionCount (block x₁ x₂ * S) < inversionCount (block x₁ x₂)) ↔
            (inversionCount (x₂ * s) < inversionCount x₂) := by
          rw [hblk_x]; unfold block; rw [inversionCount_block, inversionCount_block]; omega
        rw [hRab.2.2 (block x₁ x₂) (block (1 : Perm a) v) (Fin.natAdd a i) (Fin.natAdd a j) hadjS hlt_S,
            hRb.2.2 x₂ v i j hadj hlt_v]
        have ih1 := ih (inversionCount (1 : Perm a) + inversionCount (v * s)) (by omega) x₁ 1 (x₂ * s) (v * s) rfl
        have ih2 := ih (inversionCount (1 : Perm a) + inversionCount (v * s)) (by omega) x₁ 1 x₂ (v * s) rfl
        dsimp only [S, s] at hlt_x_iff hblk_uv hblk_x ih1 ih2 ⊢
        simp only [hlt_x_iff]
        simp only [hblk_uv, hblk_x]
        split_ifs <;> [exact ih1; (rw [ih1, ih2]; ring)]
    · obtain ⟨i, j, hadj, hdesc⟩ := existsAdjacentDescent u hu
      let s := Equiv.swap i j
      let S := Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j)
      have hcnt := countAfterDescentSwap u i j hadj hdesc
      have hadjS : (Fin.castAdd b j).val = (Fin.castAdd b i).val + 1 := by simp [hadj]
      have hblk_uv : block u v * S = block (u * s) v := by
        dsimp only [S, s]; rw [← block_swap_left i j, ← block_mul, mul_one]
      have hblk_x : block x₁ x₂ * S = block (x₁ * s) x₂ := by
        dsimp only [S, s]; rw [← block_swap_left i j, ← block_mul, mul_one]
      have hlt_u : inversionCount (u * s) < inversionCount u := by dsimp [s]; omega
      have hlt_S : inversionCount (block u v * S) < inversionCount (block u v) := by
        rw [hblk_uv]; unfold block; rw [inversionCount_block, inversionCount_block]; omega
      have hlt_x_iff : (inversionCount (block x₁ x₂ * S) < inversionCount (block x₁ x₂)) ↔
          (inversionCount (x₁ * s) < inversionCount x₁) := by
        rw [hblk_x]; unfold block; rw [inversionCount_block, inversionCount_block]; omega
      rw [hRab.2.2 (block x₁ x₂) (block u v) (Fin.castAdd b i) (Fin.castAdd b j) hadjS hlt_S,
          hRa.2.2 x₁ u i j hadj hlt_u]
      have ih1 := ih (inversionCount (u * s) + inversionCount v) (by omega) (x₁ * s) (u * s) x₂ v rfl
      have ih2 := ih (inversionCount (u * s) + inversionCount v) (by omega) x₁ (u * s) x₂ v rfl
      dsimp only [S, s] at hlt_x_iff hblk_uv hblk_x ih1 ih2 ⊢
      simp only [hlt_x_iff]
      simp only [hblk_uv, hblk_x]
      split_ifs <;> [exact ih1; (rw [ih1, ih2]; ring)]

lemma inv_lt_of_bruhatLE_ne {n : ℕ} {R K : PolynomialFamily n} (hK : KLPolynomials R K)
    {x y : Perm n} (hle : BruhatLE x y) (hne : x ≠ y) : inversionCount x < inversionCount y := by
  have hd := (hK.2.2 x y hle hne).1
  omega

lemma bruhatLE_antisymm_of_KL {n : ℕ} {R K : PolynomialFamily n} (hK : KLPolynomials R K)
    {x y : Perm n} (h1 : BruhatLE x y) (h2 : BruhatLE y x) : x = y := by
  by_contra hne
  have := inv_lt_of_bruhatLE_ne hK h1 hne
  have := inv_lt_of_bruhatLE_ne hK h2 (Ne.symm hne)
  omega

lemma reverseAt_K_eq_sum {n : ℕ} {R K : PolynomialFamily n} (hR : RPolynomials R) (hK : KLPolynomials R K)
    {x y : Perm n} (hle : BruhatLE x y) :
    reverseAt (inversionCount y - inversionCount x) (K x y) = ∑ z : Perm n, R x z * K z y := by
  classical
  by_cases hne : x = y
  · subst hne
    rw [Nat.sub_self, hK.1]
    have h0 : reverseAt 0 1 = 1 := by simp [reverseAt]
    rw [h0, Finset.sum_eq_single x]
    · rw [hR.1, hK.1, mul_one]
    · intro z _ hzx
      by_cases hxz : BruhatLE x z
      · have hnot : ¬ BruhatLE z x := fun hzx' => hzx (bruhatLE_antisymm_of_KL hK hxz hzx').symm
        rw [hK.2.1 z x hnot, mul_zero]
      · rw [hR.2.1 x z hxz, zero_mul]
    · simp
  · exact (hK.2.2 x y hle hne).2

lemma coeff_reverseAt (d k : ℕ) (f : Polynomial ℤ) :
    (reverseAt d f).coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  unfold reverseAt
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single (d - k)]
    · have hdk : d - (d - k) = k := by omega
      simp [hdk]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hne' : k ≠ d - i := by omega
      simp [hne']
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i hi
    have hne' : k ≠ d - i := by omega
    simp [hne']

lemma reverseAt_sub (d : ℕ) (f g : Polynomial ℤ) :
    reverseAt d (f - g) = reverseAt d f - reverseAt d g := by
  ext k
  simp only [coeff_sub, coeff_reverseAt]
  split_ifs <;> ring

lemma eq_zero_of_reverseAt_eq_self {d : ℕ} (_hd : 0 < d) {f : Polynomial ℤ}
    (hdeg : 2 * f.natDegree < d) (hrev : reverseAt d f = f) : f = 0 := by
  by_cases hf0 : f = 0
  · exact hf0
  ext k
  rw [coeff_zero]
  by_cases hk : 2 * k < d
  · have hkd : k ≤ d := by omega
    have hgt : f.natDegree < d - k := by omega
    have hc := congrArg (fun p => p.coeff k) hrev
    rw [coeff_reverseAt, if_pos hkd, coeff_eq_zero_of_natDegree_lt hgt] at hc
    exact hc.symm
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma reverseAt_mul {d₁ d₂ : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    reverseAt (d₁ + d₂) (p * q) = reverseAt d₁ p * reverseAt d₂ q := by
  ext k
  rw [coeff_reverseAt]
  conv_rhs => rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (reverseAt d₁ p).coeff i * (reverseAt d₂ q).coeff j)]
  by_cases hk : k ≤ d₁ + d₂
  · rw [if_pos hk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i * q.coeff j)]
    have hL : ∑ i ∈ Finset.range (d₁ + d₂ - k + 1), p.coeff i * q.coeff (d₁ + d₂ - k - i) =
        ∑ i ∈ (Finset.range (d₁ + d₂ - k + 1)).filter (fun i => i ≤ d₁ ∧ d₁ + d₂ - k - i ≤ d₂),
          p.coeff i * q.coeff (d₁ + d₂ - k - i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      simp only [Finset.mem_filter, hi, true_and, not_and] at hnot
      by_cases hi1 : i ≤ d₁
      · have hi2 : d₂ < d₁ + d₂ - k - i := not_le.mp (hnot hi1)
        rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi2), mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)), zero_mul]
    have hR : ∑ j ∈ Finset.range (k + 1), (reverseAt d₁ p).coeff j * (reverseAt d₂ q).coeff (k - j) =
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ d₁ ∧ k - j ≤ d₂),
          p.coeff (d₁ - j) * q.coeff (d₂ - (k - j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun j => j ≤ d₁ ∧ k - j ≤ d₂)]
      have hzero : ∑ j ∈ (Finset.range (k + 1)).filter (fun j => ¬(j ≤ d₁ ∧ k - j ≤ d₂)),
          (reverseAt d₁ p).coeff j * (reverseAt d₂ q).coeff (k - j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [coeff_reverseAt, coeff_reverseAt]
        split_ifs <;> [tauto; ring; ring; ring]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [coeff_reverseAt, coeff_reverseAt, if_pos hj.2.1, if_pos hj.2.2]
    rw [hL, hR]
    refine Finset.sum_bij (fun i _ => d₁ - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨d₁ - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have h1 : d₁ - (d₁ - i) = i := by omega
      have h2 : d₂ - (k - (d₁ - i)) = d₁ + d₂ - k - i := by omega
      rw [h1, h2]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_reverseAt, coeff_reverseAt]
    split_ifs <;> [omega; ring; ring; ring]

lemma K_natDegree_bound {n : ℕ} {R K : PolynomialFamily n} (hK : KLPolynomials R K)
    {x y : Perm n} (hle : BruhatLE x y) :
    (K x y).natDegree ≤ inversionCount y - inversionCount x ∧
      (x ≠ y → 2 * (K x y).natDegree < inversionCount y - inversionCount x) := by
  by_cases hne : x = y
  · subst hne; simp [hK.1]
  · have hd := (hK.2.2 x y hle hne).1
    exact ⟨by omega, fun _ => hd⟩

lemma K_block {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Ra : PolynomialFamily a} {Ka : PolynomialFamily a}
    {Rb : PolynomialFamily b} {Kb : PolynomialFamily b}
    {Rab : PolynomialFamily (a + b)} {Kab : PolynomialFamily (a + b)}
    (hRa : RPolynomials Ra) (hKa : KLPolynomials Ra Ka)
    (hRb : RPolynomials Rb) (hKb : KLPolynomials Rb Kb)
    (hRab : RPolynomials Rab) (hKab : KLPolynomials Rab Kab)
    (x₁ u : Perm a) (x₂ v : Perm b) :
    Kab (block x₁ x₂) (block u v) = Ka x₁ u * Kb x₂ v := by
  classical
  by_cases hle : BruhatLE (block x₁ x₂) (block u v)
  · obtain ⟨hle1, hle2⟩ := (bruhatLE_block_iff x₁ u x₂ v).mp hle
    induction h : (inversionCount u - inversionCount x₁) + (inversionCount v - inversionCount x₂)
        using Nat.strong_induction_on generalizing x₁ x₂ with
    | h d ih =>
      by_cases heq : x₁ = u ∧ x₂ = v
      · rcases heq with ⟨rfl, rfl⟩
        rw [hKab.1, hKa.1, hKb.1, mul_one]
      · have hne_blk : block x₁ x₂ ≠ block u v := fun hh => heq (block_injective hh)
        have hlt1 : x₁ = u ∨ inversionCount x₁ < inversionCount u :=
          or_iff_not_imp_left.mpr (inv_lt_of_bruhatLE_ne hKa hle1)
        have hlt2 : x₂ = v ∨ inversionCount x₂ < inversionCount v :=
          or_iff_not_imp_left.mpr (inv_lt_of_bruhatLE_ne hKb hle2)
        have hd_pos : 0 < d := by
          rcases hlt1 with rfl | h1 <;> rcases hlt2 with rfl | h2
          · exact (heq ⟨rfl, rfl⟩).elim
          · omega
          · omega
          · omega
        have hd_eq : inversionCount (block u v) - inversionCount (block x₁ x₂) = d := by
          unfold block
          rw [inversionCount_block, inversionCount_block]
          rcases hlt1 with rfl | h1 <;> rcases hlt2 with rfl | h2 <;> omega
        let P := Ka x₁ u * Kb x₂ v
        have hdegP : 2 * P.natDegree < d := by
          rcases eq_or_ne x₁ u with rfl | hne1
          · have hne2 : x₂ ≠ v := fun hh => heq ⟨rfl, hh⟩
            dsimp [P]; rw [hKa.1, one_mul]
            have := (hKb.2.2 x₂ v hle2 hne2).1; omega
          · rcases eq_or_ne x₂ v with rfl | hne2
            · dsimp [P]; rw [hKb.1, mul_one]
              have := (hKa.2.2 x₁ u hle1 hne1).1; omega
            · have h1 := (hKa.2.2 x₁ u hle1 hne1).1
              have h2 := (hKb.2.2 x₂ v hle2 hne2).1
              have hm := Polynomial.natDegree_mul_le (p := Ka x₁ u) (q := Kb x₂ v)
              dsimp [P]; omega
        have hdegQ : 2 * (Kab (block x₁ x₂) (block u v)).natDegree < d := by
          simpa [hd_eq] using (hKab.2.2 _ _ hle hne_blk).1
        have hrevQ : reverseAt d (Kab (block x₁ x₂) (block u v)) =
            ∑ z : Perm (a + b), Rab (block x₁ x₂) z * Kab z (block u v) := by
          simpa [hd_eq] using (hKab.2.2 _ _ hle hne_blk).2
        have hrevP : reverseAt d P =
            ∑ z₁ : Perm a, ∑ z₂ : Perm b, Rab (block x₁ x₂) (block z₁ z₂) * (Ka z₁ u * Kb z₂ v) := by
          dsimp [P]
          rw [← h, reverseAt_mul (K_natDegree_bound hKa hle1).1 (K_natDegree_bound hKb hle2).1,
              reverseAt_K_eq_sum hRa hKa hle1, reverseAt_K_eq_sum hRb hKb hle2, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro z₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z₂ _
          rw [R_block hRa hRb hRab x₁ z₁ x₂ z₂]; ring
        have hsum_blk : (∑ z : Perm (a + b), Rab (block x₁ x₂) z * Kab z (block u v)) =
            ∑ z₁ : Perm a, ∑ z₂ : Perm b, Rab (block x₁ x₂) (block z₁ z₂) * Kab (block z₁ z₂) (block u v) := by
          let img := (Finset.univ : Finset (Perm a × Perm b)).image (fun p => block p.1 p.2)
          have hsub : (∑ z : Perm (a + b), Rab (block x₁ x₂) z * Kab z (block u v)) =
              ∑ z ∈ img, Rab (block x₁ x₂) z * Kab z (block u v) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro z _ hznot
            by_cases hzv : BruhatLE z (block u v)
            · obtain ⟨z₁, z₂, rfl⟩ := exists_block_of_bruhatLE ha hb hzv
              exact (hznot (Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_univ _, rfl⟩)).elim
            · rw [hKab.2.1 _ _ hzv, mul_zero]
          rw [hsub, Finset.sum_image]
          · rw [Fintype.sum_prod_type]
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ he
            obtain ⟨rfl, rfl⟩ := block_injective he; rfl
        rw [hsum_blk] at hrevQ
        let diff := Kab (block x₁ x₂) (block u v) - P
        have hdeg_diff : 2 * diff.natDegree < d := by
          have hm := Polynomial.natDegree_sub_le (Kab (block x₁ x₂) (block u v)) P
          dsimp [diff]; omega
        have hrev_diff : reverseAt d diff = diff := by
          dsimp [diff]
          rw [reverseAt_sub, hrevQ, hrevP, ← Finset.sum_sub_distrib]
          have hpair : ∑ z₁ : Perm a, (∑ z₂ : Perm b, Rab (block x₁ x₂) (block z₁ z₂) * Kab (block z₁ z₂) (block u v) -
              ∑ z₂ : Perm b, Rab (block x₁ x₂) (block z₁ z₂) * (Ka z₁ u * Kb z₂ v)) =
              ∑ p : Perm a × Perm b, Rab (block x₁ x₂) (block p.1 p.2) *
                (Kab (block p.1 p.2) (block u v) - Ka p.1 u * Kb p.2 v) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro z₁ _
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro z₂ _; ring
          rw [hpair, Finset.sum_eq_single (x₁, x₂)]
          · rw [hRab.1, one_mul]
          · rintro ⟨z₁, z₂⟩ _ hne_p
            by_cases hxz : BruhatLE (block x₁ x₂) (block z₁ z₂)
            · by_cases hzu : BruhatLE (block z₁ z₂) (block u v)
              · obtain ⟨hz1, hz2⟩ := (bruhatLE_block_iff z₁ u z₂ v).mp hzu
                obtain ⟨hxz1, hxz2⟩ := (bruhatLE_block_iff x₁ z₁ x₂ z₂).mp hxz
                have hne_b : block x₁ x₂ ≠ block z₁ z₂ := fun hh =>
                  hne_p (Prod.ext (block_injective hh).1 (block_injective hh).2).symm
                have hinv_lt : inversionCount (block x₁ x₂) < inversionCount (block z₁ z₂) :=
                  inv_lt_of_bruhatLE_ne hKab hxz hne_b
                have hd' : (inversionCount u - inversionCount z₁) + (inversionCount v - inversionCount z₂) < d := by
                  unfold block at hinv_lt
                  rw [inversionCount_block, inversionCount_block] at hinv_lt
                  have h1 : inversionCount z₁ ≤ inversionCount u := by
                    rcases eq_or_ne z₁ u with rfl | hne1; · rfl
                    · exact (inv_lt_of_bruhatLE_ne hKa hz1 hne1).le
                  have h2 : inversionCount z₂ ≤ inversionCount v := by
                    rcases eq_or_ne z₂ v with rfl | hne2; · rfl
                    · exact (inv_lt_of_bruhatLE_ne hKb hz2 hne2).le
                  have hx1 : inversionCount x₁ ≤ inversionCount z₁ := by
                    rcases eq_or_ne x₁ z₁ with rfl | hne1; · rfl
                    · exact (inv_lt_of_bruhatLE_ne hKa hxz1 hne1).le
                  have hx2 : inversionCount x₂ ≤ inversionCount z₂ := by
                    rcases eq_or_ne x₂ z₂ with rfl | hne2; · rfl
                    · exact (inv_lt_of_bruhatLE_ne hKb hxz2 hne2).le
                  omega
                rw [ih _ hd' z₁ z₂ hzu hz1 hz2 rfl, sub_self, mul_zero]
              · rw [hKab.2.1 _ _ hzu]
                rw [bruhatLE_block_iff, not_and_or] at hzu
                rcases hzu with h1 | h2
                · rw [hKa.2.1 _ _ h1, zero_mul, sub_self, mul_zero]
                · rw [hKb.2.1 _ _ h2, mul_zero, sub_self, mul_zero]
            · rw [hRab.2.1 _ _ hxz, zero_mul]
          · simp
        exact sub_eq_zero.mp (eq_zero_of_reverseAt_eq_self hd_pos hdeg_diff hrev_diff)
  · rw [hKab.2.1 _ _ hle]
    rw [bruhatLE_block_iff, not_and_or] at hle
    rcases hle with h1 | h2
    · rw [hKa.2.1 _ _ h1, zero_mul]
    · rw [hKb.2.1 _ _ h2, mul_zero]

/-! ## Section 2: Hecke Algebra Relations and Reduced-Word Invariance -/

noncomputable def heckeStepM {n : ℕ} (M : ℕ) (step : Fin n × Fin n) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ) := by
  classical
  exact fun target source =>
    let swapped := source ∘ Equiv.swap step.1 step.2
    if source step.1 = source step.2 then
      if target = source then Polynomial.X else 0
    else if source step.1 < source step.2 then
      if target = swapped then 1 else 0
    else
      (if target = swapped then Polynomial.X else 0) +
        (if target = source then Polynomial.X - 1 else 0)

lemma heckeStep_eq_heckeStepM {n : ℕ} (step : Fin n × Fin n) :
    heckeStep step = heckeStepM n step := rfl

noncomputable def actElem {n M : ℕ} (step : Fin n × Fin n)
    (f : (Fin n → Fin M) → Polynomial ℤ) (src : Fin n → Fin M) : Polynomial ℤ :=
  if src step.1 = src step.2 then
    f src * Polynomial.X
  else if src step.1 < src step.2 then
    f (src ∘ Equiv.swap step.1 step.2)
  else
    f (src ∘ Equiv.swap step.1 step.2) * Polynomial.X + f src * (Polynomial.X - 1)

lemma mul_heckeStepM_apply {n M : ℕ} (A : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ))
    (step : Fin n × Fin n) (tgt src : Fin n → Fin M) :
    (A * heckeStepM M step) tgt src = actElem step (A tgt) src := by
  classical
  rw [Matrix.mul_apply]
  unfold heckeStepM actElem
  dsimp only
  split_ifs with h1 h2
  · simp [mul_ite]
  · simp [mul_ite]
  · simp [mul_add, mul_ite, Finset.sum_add_distrib]

lemma mul_heckeStepM_row {n M : ℕ} (A : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ))
    (step : Fin n × Fin n) (tgt : Fin n → Fin M) :
    (A * heckeStepM M step) tgt = actElem step (A tgt) := by
  funext src
  exact mul_heckeStepM_apply A step tgt src

lemma swap_comm_disj {α : Type*} [DecidableEq α] {i j k l : α}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> tauto

lemma swap_braid {α : Type*} [DecidableEq α] {i j l : α}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Equiv.swap i j * Equiv.swap j l * Equiv.swap i j =
      Equiv.swap j l * Equiv.swap i j * Equiv.swap j l := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> tauto

lemma heckeStepM_comm {n M : ℕ} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    heckeStepM M (i, j) * heckeStepM M (k, l) = heckeStepM M (k, l) * heckeStepM M (i, j) := by
  refine Matrix.ext fun tgt src => ?_
  have hL : (heckeStepM M (i, j) * heckeStepM M (k, l)) tgt src =
      actElem (k, l) (actElem (i, j) ((1 : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ)) tgt)) src := by
    rw [mul_heckeStepM_apply, ← Matrix.one_mul (heckeStepM M (i, j)), mul_heckeStepM_row]
  have hR : (heckeStepM M (k, l) * heckeStepM M (i, j)) tgt src =
      actElem (i, j) (actElem (k, l) ((1 : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ)) tgt)) src := by
    rw [mul_heckeStepM_apply, ← Matrix.one_mul (heckeStepM M (k, l)), mul_heckeStepM_row]
  rw [hL, hR]
  generalize (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ)) tgt = f
  have hsw_comm : (src ∘ Equiv.swap k l) ∘ Equiv.swap i j = (src ∘ Equiv.swap i j) ∘ Equiv.swap k l := by
    ext x; simp only [Function.comp_apply, ← Equiv.Perm.mul_apply]
    rw [swap_comm_disj hik hil hjk hjl]
  have hi_kl : (src ∘ Equiv.swap k l) i = src i := by simp [Equiv.swap_apply_of_ne_of_ne hik hil]
  have hj_kl : (src ∘ Equiv.swap k l) j = src j := by simp [Equiv.swap_apply_of_ne_of_ne hjk hjl]
  have hk_ij : (src ∘ Equiv.swap i j) k = src k := by
    simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hl_ij : (src ∘ Equiv.swap i j) l = src l := by
    simp [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  unfold actElem
  dsimp only
  simp only [hi_kl, hj_kl, hk_ij, hl_ij, hsw_comm]
  split_ifs <;> ring

lemma braid_comp_eq {n M : ℕ} {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (src : Fin n → Fin M) :
    ((src ∘ Equiv.swap i j) ∘ Equiv.swap j l) ∘ Equiv.swap i j =
      ((src ∘ Equiv.swap j l) ∘ Equiv.swap i j) ∘ Equiv.swap j l := by
  funext x
  change src ((Equiv.swap i j * Equiv.swap j l * Equiv.swap i j) x) =
    src ((Equiv.swap j l * Equiv.swap i j * Equiv.swap j l) x)
  rw [swap_braid hij hjl hil]

lemma actElem_braid {n M : ℕ} {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (f : (Fin n → Fin M) → Polynomial ℤ) (src : Fin n → Fin M) :
    actElem (i, j) (actElem (j, l) (actElem (i, j) f)) src =
      actElem (j, l) (actElem (i, j) (actElem (j, l) f)) src := by
  let s := Equiv.swap i j
  let t := Equiv.swap j l
  have hbr : ((src ∘ t) ∘ s) ∘ t = ((src ∘ s) ∘ t) ∘ s := (braid_comp_eq hij hjl hil src).symm
  have hs_i : (src ∘ s) i = src j := by simp [s]
  have hs_j : (src ∘ s) j = src i := by simp [s]
  have hs_l : (src ∘ s) l = src l := by simp [s, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have ht_i : (src ∘ t) i = src i := by simp [t, Equiv.swap_apply_of_ne_of_ne hij hil]
  have ht_j : (src ∘ t) j = src l := by simp [t]
  have ht_l : (src ∘ t) l = src j := by simp [t]
  have hts_i : ((src ∘ t) ∘ s) i = src l := by simp [s, t]
  have hts_j : ((src ∘ t) ∘ s) j = src i := by simp [s, t, Equiv.swap_apply_of_ne_of_ne hij hil]
  have hts_l : ((src ∘ t) ∘ s) l = src j := by
    simp [s, t, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have hst_i : ((src ∘ s) ∘ t) i = src j := by
    simp [s, t, Equiv.swap_apply_of_ne_of_ne hij hil]
  have hst_j : ((src ∘ s) ∘ t) j = src l := by
    simp [s, t, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have hst_l : ((src ∘ s) ∘ t) l = src i := by simp [s, t]
  have eq_ij (h : src i = src j) : src ∘ s = src := by
    funext x; simp only [Function.comp_apply, s, Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> simp [h]
  have eq_jl (h : src j = src l) : src ∘ t = src := by
    funext x; simp only [Function.comp_apply, t, Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> simp [h]
  have eq_ij_st (h : src i = src j) : (src ∘ s) ∘ t = src ∘ t := by rw [eq_ij h]
  have eq_jl_ts (h : src j = src l) : (src ∘ t) ∘ s = src ∘ s := by rw [eq_jl h]
  have hss : (src ∘ s) ∘ s = src := by
    funext x; simp [Function.comp_apply, s]
  have htt : (src ∘ t) ∘ t = src := by
    funext x; simp [Function.comp_apply, t]
  -- Expand the three layers of actElem explicitly
  unfold actElem
  dsimp only
  simp only [show Equiv.swap i j = s from rfl, show Equiv.swap j l = t from rfl,
    hs_i, hs_j, hs_l, ht_i, ht_j, ht_l, hts_i, hts_j, hts_l, hst_i, hst_j, hst_l, hbr, hss, htt]
  rcases lt_trichotomy (src i) (src j) with hij_lt | hij_eq | hij_gt
  · -- src i < src j
    have hij_ne : src i ≠ src j := ne_of_lt hij_lt
    have hji_ne : src j ≠ src i := hij_ne.symm
    have hji_nlt : ¬ (src j < src i) := not_lt_of_gt hij_lt
    rcases lt_trichotomy (src j) (src l) with hjl_lt | hjl_eq | hjl_gt
    · -- src i < src j < src l
      have hil_lt : src i < src l := hij_lt.trans hjl_lt
      have hjl_ne : src j ≠ src l := ne_of_lt hjl_lt
      have hil_ne : src i ≠ src l := ne_of_lt hil_lt
      have hli_ne : src l ≠ src i := hil_ne.symm
      have hli_nlt : ¬ (src l < src i) := not_lt_of_gt hil_lt
      simp only [hij_ne, hji_ne, hjl_ne, hil_ne, hli_ne, hij_lt, hjl_lt, hil_lt, hji_nlt, hli_nlt, if_true, if_false]
    · -- src i < src j = src l
      have hil_lt : src i < src l := hjl_eq ▸ hij_lt
      have hil_ne : src i ≠ src l := ne_of_lt hil_lt
      simp only [hjl_eq, hij_ne, hil_ne, hij_lt, hil_lt, lt_self_iff_false, if_true, if_false,
        eq_jl hjl_eq, eq_jl_ts hjl_eq]
    · -- src i < src j and src l < src j
      have hjl_ne : src j ≠ src l := ne_of_gt hjl_gt
      have hlj_ne : src l ≠ src j := hjl_ne.symm
      have hjl_nlt : ¬ (src j < src l) := not_lt_of_gt hjl_gt
      rcases lt_trichotomy (src i) (src l) with hil_lt | hil_eq | hil_gt
      · have hil_ne : src i ≠ src l := ne_of_lt hil_lt
        have hli_ne : src l ≠ src i := hil_ne.symm
        have hli_nlt : ¬ (src l < src i) := not_lt_of_gt hil_lt
        simp only [hij_ne, hji_ne, hjl_ne, hlj_ne, hil_ne, hli_ne,
          hij_lt, hil_lt, hjl_gt, hji_nlt, hjl_nlt, hli_nlt, if_true, if_false]
      · simp only [hil_eq, hij_ne, hji_ne, hjl_ne, hlj_ne,
          hij_lt, hjl_gt, hji_nlt, hjl_nlt, lt_self_iff_false, if_true, if_false, hss, htt]
        ring
      · have hil_ne : src i ≠ src l := ne_of_gt hil_gt
        have hli_ne : src l ≠ src i := hil_ne.symm
        have hil_nlt : ¬ (src i < src l) := not_lt_of_gt hil_gt
        simp only [hij_ne, hji_ne, hjl_ne, hlj_ne, hil_ne, hli_ne,
          hij_lt, hil_gt, hjl_gt, hji_nlt, hjl_nlt, hil_nlt, if_true, if_false]
        ring
  · -- src i = src j
    rcases lt_trichotomy (src j) (src l) with hjl_lt | hjl_eq | hjl_gt
    · have hil_lt : src i < src l := hij_eq ▸ hjl_lt
      have hjl_ne : src j ≠ src l := ne_of_lt hjl_lt
      have hlj_ne : src l ≠ src j := hjl_ne.symm
      have hlj_nlt : ¬ (src l < src j) := not_lt_of_gt hjl_lt
      simp only [hij_eq, hjl_ne, hlj_ne, hjl_lt, hlj_nlt, lt_self_iff_false, if_true, if_false,
        eq_ij hij_eq, eq_ij_st hij_eq]
    · simp only [hij_eq, hjl_eq, if_true, eq_ij hij_eq, eq_jl hjl_eq]
    · have hjl_ne : src j ≠ src l := ne_of_gt hjl_gt
      have hlj_ne : src l ≠ src j := hjl_ne.symm
      have hjl_nlt : ¬ (src j < src l) := not_lt_of_gt hjl_gt
      simp only [hij_eq, hjl_ne, hlj_ne, hjl_gt, hjl_nlt, lt_self_iff_false, if_true, if_false,
        eq_ij hij_eq, eq_ij_st hij_eq, htt]
      ring
  · -- src j < src i
    have hij_ne : src i ≠ src j := ne_of_gt hij_gt
    have hji_ne : src j ≠ src i := hij_ne.symm
    have hij_nlt : ¬ (src i < src j) := not_lt_of_gt hij_gt
    rcases lt_trichotomy (src j) (src l) with hjl_lt | hjl_eq | hjl_gt
    · have hjl_ne : src j ≠ src l := ne_of_lt hjl_lt
      have hlj_ne : src l ≠ src j := hjl_ne.symm
      have hlj_nlt : ¬ (src l < src j) := not_lt_of_gt hjl_lt
      rcases lt_trichotomy (src i) (src l) with hil_lt | hil_eq | hil_gt
      · have hil_ne : src i ≠ src l := ne_of_lt hil_lt
        have hli_ne : src l ≠ src i := hil_ne.symm
        have hli_nlt : ¬ (src l < src i) := not_lt_of_gt hil_lt
        simp only [hij_ne, hji_ne, hjl_ne, hlj_ne, hil_ne, hli_ne,
          hij_gt, hjl_lt, hil_lt, hij_nlt, hlj_nlt, hli_nlt, if_true, if_false]
      · simp only [hil_eq, hij_ne, hji_ne, hjl_ne, hlj_ne,
          hij_gt, hjl_lt, hij_nlt, hlj_nlt, lt_self_iff_false, if_true, if_false, hss, htt]
        ring
      · have hil_ne : src i ≠ src l := ne_of_gt hil_gt
        have hli_ne : src l ≠ src i := hil_ne.symm
        have hil_nlt : ¬ (src i < src l) := not_lt_of_gt hil_gt
        simp only [hij_ne, hji_ne, hjl_ne, hlj_ne, hil_ne, hli_ne,
          hij_gt, hjl_lt, hil_gt, hij_nlt, hlj_nlt, hil_nlt, if_true, if_false, hss, htt]
        ring
    · have hil_gt : src l < src i := hjl_eq ▸ hij_gt
      have hil_ne : src i ≠ src l := ne_of_gt hil_gt
      have hil_nlt : ¬ (src i < src l) := not_lt_of_gt hil_gt
      simp only [hjl_eq, hij_ne, hji_ne, hil_ne, hil_ne.symm, hij_gt, hil_gt, hij_nlt, hil_nlt,
        lt_self_iff_false, if_true, if_false, eq_jl hjl_eq, eq_jl_ts hjl_eq, hss]
      ring
    · have hil_gt : src l < src i := hjl_gt.trans hij_gt
      have hjl_ne : src j ≠ src l := ne_of_gt hjl_gt
      have hlj_ne : src l ≠ src j := hjl_ne.symm
      have hil_ne : src i ≠ src l := ne_of_gt hil_gt
      have hli_ne : src l ≠ src i := hil_ne.symm
      have hjl_nlt : ¬ (src j < src l) := not_lt_of_gt hjl_gt
      have hil_nlt : ¬ (src i < src l) := not_lt_of_gt hil_gt
      simp only [hij_ne, hji_ne, hjl_ne, hlj_ne, hil_ne, hli_ne,
        hij_gt, hjl_gt, hil_gt, hij_nlt, hjl_nlt, hil_nlt, if_true, if_false, hss, htt]
      ring

lemma heckeStepM_braid {n M : ℕ} {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    heckeStepM M (i, j) * heckeStepM M (j, l) * heckeStepM M (i, j) =
      heckeStepM M (j, l) * heckeStepM M (i, j) * heckeStepM M (j, l) := by
  refine Matrix.ext fun tgt src => ?_
  have h3 (a b c : Fin n × Fin n) :
      (heckeStepM M a * heckeStepM M b * heckeStepM M c) tgt src =
        actElem c (actElem b (actElem a ((1 : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ)) tgt))) src := by
    rw [mul_heckeStepM_apply, mul_heckeStepM_row, ← Matrix.one_mul (heckeStepM M a), mul_heckeStepM_row]
  rw [h3, h3]
  exact actElem_braid hij hjl hil _ src

lemma inv_adjSwap_dichotomy {n : ℕ} (w : Perm n) (i j : Fin n) (hadj : j.val = i.val + 1) :
    (w j < w i ∧ inversionCount (w * Equiv.swap i j) + 1 = inversionCount w) ∨
      (w i < w j ∧ inversionCount w + 1 = inversionCount (w * Equiv.swap i j)) := by
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  rcases lt_trichotomy (w j) (w i) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, countAfterDescentSwap w i j hadj hlt⟩
  · exact (hij (w.injective heq).symm).elim
  · right
    refine ⟨hgt, ?_⟩
    let s := Equiv.swap i j
    have hdesc : (w * s) j < (w * s) i := by
      simp [s, Equiv.Perm.mul_apply, hgt]
    have hc := countAfterDescentSwap (w * s) i j hadj hdesc
    have hss : w * s * s = w := by simp [s, mul_assoc]
    rwa [hss] at hc

lemma inversionCount_prod_le_length {n : ℕ} (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    inversionCount (steps.map fun st => Equiv.swap st.1 st.2).prod ≤ steps.length := by
  induction steps using List.reverseRecOn with
  | nil =>
    have hnot (x y : Fin n) : ¬ (x < y ∧ y < x) := fun h => h.1.not_gt h.2
    simp [inversionCount, hnot]
  | append_singleton init st ih =>
    have hadj_init : ∀ x ∈ init, x.2.val = x.1.val + 1 :=
      fun x hx => hadj x (List.mem_append_left _ hx)
    have hadj_st : st.2.val = st.1.val + 1 := hadj st (by simp)
    have hle := ih hadj_init
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton]
    rcases inv_adjSwap_dichotomy (init.map fun s => Equiv.swap s.1 s.2).prod st.1 st.2 hadj_st with
      ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega

lemma reducedExpression_snoc_iff {n : ℕ} {w : Perm n} {init : AdjacentWord n} {i j : Fin n} :
    ReducedExpression w (init ++ [(i, j)]) ↔
      j.val = i.val + 1 ∧ w j < w i ∧ ReducedExpression (w * Equiv.swap i j) init := by
  constructor
  · rintro ⟨hadj, hprod, hlen⟩
    have hij_adj : j.val = i.val + 1 := hadj (i, j) (by simp)
    have hinit_adj : ∀ st ∈ init, st.2.val = st.1.val + 1 :=
      fun st hst => hadj st (List.mem_append_left _ hst)
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at hprod
    have hprod_init : (init.map fun st => Equiv.swap st.1 st.2).prod = w * Equiv.swap i j := by
      calc _ = (init.map fun st => Equiv.swap st.1 st.2).prod * Equiv.swap i j * Equiv.swap i j := by
            simp [mul_assoc]
        _ = w * Equiv.swap i j := by rw [hprod]
    have hbound := inversionCount_prod_le_length init hinit_adj
    rw [hprod_init] at hbound
    simp only [List.length_append, List.length_singleton] at hlen
    rcases inv_adjSwap_dichotomy w i j hij_adj with ⟨hdesc, hcnt⟩ | ⟨hasc, hcnt⟩
    · exact ⟨hij_adj, hdesc, hinit_adj, hprod_init, by omega⟩
    · omega
  · rintro ⟨hij_adj, hdesc, hinit_adj, hprod_init, hlen_init⟩
    have hcnt := countAfterDescentSwap w i j hij_adj hdesc
    refine ⟨?_, ?_, ?_⟩
    · intro st hst
      rcases List.mem_append.mp hst with h | h
      · exact hinit_adj st h
      · obtain rfl := List.mem_singleton.mp h; exact hij_adj
    · simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        hprod_init, mul_assoc, Equiv.swap_mul_self, mul_one]
    · simp [hlen_init, hcnt]

lemma heckeProdM_eq_of_reducedExpression {n M : ℕ} {w : Perm n} {steps₁ steps₂ : AdjacentWord n}
    (h1 : ReducedExpression w steps₁) (h2 : ReducedExpression w steps₂) :
    (steps₁.map (heckeStepM M)).prod = (steps₂.map (heckeStepM M)).prod := by
  classical
  induction hL : inversionCount w using Nat.strong_induction_on generalizing w steps₁ steps₂ with
  | h L ih =>
    rcases steps₁.eq_nil_or_concat with rfl | ⟨init₁, ⟨i, j⟩, rfl⟩
    · have hw0 : L = 0 := by have := h1.2.2; simp [hL] at this; omega
      have hlen2 : steps₂.length = 0 := by have := h2.2.2; omega
      rw [List.eq_nil_of_length_eq_zero hlen2]
    · rcases steps₂.eq_nil_or_concat with rfl | ⟨init₂, ⟨k, l⟩, rfl⟩
      · have hw0 : L = 0 := by have := h2.2.2; simp [hL] at this; omega
        have := h1.2.2; simp [List.concat_eq_append] at this; omega
      · rw [List.concat_eq_append] at h1 h2 ⊢
        rw [List.concat_eq_append]
        obtain ⟨hadj1, hdesc1, hred1⟩ := reducedExpression_snoc_iff.mp h1
        obtain ⟨hadj2, hdesc2, hred2⟩ := reducedExpression_snoc_iff.mp h2
        let s := Equiv.swap i j
        let t := Equiv.swap k l
        have hcnt1 := countAfterDescentSwap w i j hadj1 hdesc1
        have hcnt2 := countAfterDescentSwap w k l hadj2 hdesc2
        -- Auxiliary function for the non-overlapping case i.val + 2 ≤ k.val
        have far_case : ∀ {a₁ b₁ c₁ d₁ : Fin n} {in₁ in₂ : AdjacentWord n},
            b₁.val = a₁.val + 1 → d₁.val = c₁.val + 1 → a₁.val + 2 ≤ c₁.val →
            w b₁ < w a₁ → w d₁ < w c₁ →
            ReducedExpression (w * Equiv.swap a₁ b₁) in₁ →
            ReducedExpression (w * Equiv.swap c₁ d₁) in₂ →
            ((in₁ ++ [(a₁, b₁)]).map (heckeStepM M)).prod =
              ((in₂ ++ [(c₁, d₁)]).map (heckeStepM M)).prod := by
          intro a₁ b₁ c₁ d₁ in₁ in₂ hb₁ hd₁ hgap hda₁ hdc₁ hr₁ hr₂
          have hac : a₁ ≠ c₁ := fun e => by have := congrArg Fin.val e; omega
          have had : a₁ ≠ d₁ := fun e => by have := congrArg Fin.val e; omega
          have hbc : b₁ ≠ c₁ := fun e => by have := congrArg Fin.val e; omega
          have hbd : b₁ ≠ d₁ := fun e => by have := congrArg Fin.val e; omega
          let s₁ := Equiv.swap a₁ b₁
          let t₁ := Equiv.swap c₁ d₁
          have hst_comm : s₁ * t₁ = t₁ * s₁ := swap_comm_disj hac had hbc hbd
          have hc_a : inversionCount (w * s₁) + 1 = L := hL ▸ countAfterDescentSwap w a₁ b₁ hb₁ hda₁
          have hc_c : inversionCount (w * t₁) + 1 = L := hL ▸ countAfterDescentSwap w c₁ d₁ hd₁ hdc₁
          have hdesc_ws : (w * s₁) d₁ < (w * s₁) c₁ := by
            simp [s₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
              Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, hdc₁]
          have hdesc_wt : (w * t₁) b₁ < (w * t₁) a₁ := by
            simp [t₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had,
              Equiv.swap_apply_of_ne_of_ne hbc hbd, hda₁]
          obtain ⟨γ, hγ⟩ := allReducedExpressions (w * s₁ * t₁)
          have hγ_t : ReducedExpression (w * t₁ * s₁) γ := by rwa [mul_assoc, ← hst_comm, ← mul_assoc]
          have hred_γ1 : ReducedExpression (w * s₁) (γ ++ [(c₁, d₁)]) :=
            reducedExpression_snoc_iff.mpr ⟨hd₁, hdesc_ws, hγ⟩
          have hred_γ2 : ReducedExpression (w * t₁) (γ ++ [(a₁, b₁)]) :=
            reducedExpression_snoc_iff.mpr ⟨hb₁, hdesc_wt, hγ_t⟩
          dsimp only [s₁, t₁] at hc_a hc_c
          have ih1 := ih (L - 1) (by omega) hr₁ hred_γ1 (by omega)
          have ih2 := ih (L - 1) (by omega) hr₂ hred_γ2 (by omega)
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at ih1 ih2 ⊢
          rw [ih1, ih2, mul_assoc, mul_assoc, heckeStepM_comm hac had hbc hbd]
        -- Auxiliary function for the braid case c₁ = b₁
        have braid_case : ∀ {a₁ b₁ d₁ : Fin n} {in₁ in₂ : AdjacentWord n},
            b₁.val = a₁.val + 1 → d₁.val = b₁.val + 1 →
            w b₁ < w a₁ → w d₁ < w b₁ →
            ReducedExpression (w * Equiv.swap a₁ b₁) in₁ →
            ReducedExpression (w * Equiv.swap b₁ d₁) in₂ →
            ((in₁ ++ [(a₁, b₁)]).map (heckeStepM M)).prod =
              ((in₂ ++ [(b₁, d₁)]).map (heckeStepM M)).prod := by
          intro a₁ b₁ d₁ in₁ in₂ hb₁ hd₁ hda₁ hdb₁ hr₁ hr₂
          have hab : a₁ ≠ b₁ := fun e => by have := congrArg Fin.val e; omega
          have hbd : b₁ ≠ d₁ := fun e => by have := congrArg Fin.val e; omega
          have had : a₁ ≠ d₁ := fun e => by have := congrArg Fin.val e; omega
          let s₁ := Equiv.swap a₁ b₁
          let t₁ := Equiv.swap b₁ d₁
          have hsts : s₁ * t₁ * s₁ = t₁ * s₁ * t₁ := swap_braid hab hbd had
          have hc_a : inversionCount (w * s₁) + 1 = L := hL ▸ countAfterDescentSwap w a₁ b₁ hb₁ hda₁
          have hc_b : inversionCount (w * t₁) + 1 = L := hL ▸ countAfterDescentSwap w b₁ d₁ hd₁ hdb₁
          have hd_ws_t : (w * s₁) d₁ < (w * s₁) b₁ := by
            simp [s₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
            exact hdb₁.trans hda₁
          have hd_wst_s : (w * s₁ * t₁) b₁ < (w * s₁ * t₁) a₁ := by
            simp [s₁, t₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab had,
              Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, hdb₁]
          have hd_wt_s : (w * t₁) b₁ < (w * t₁) a₁ := by
            simp [t₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab had]
            exact hdb₁.trans hda₁
          have hd_wts_t : (w * t₁ * s₁) d₁ < (w * t₁ * s₁) b₁ := by
            simp [s₁, t₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
              Equiv.swap_apply_of_ne_of_ne hab had, hda₁]
          obtain ⟨γ, hγ⟩ := allReducedExpressions (w * s₁ * t₁ * s₁)
          have hassoc : w * s₁ * t₁ * s₁ = w * t₁ * s₁ * t₁ := by
            simp only [mul_assoc] at hsts ⊢
            rw [hsts]
          have hγ' : ReducedExpression (w * t₁ * s₁ * t₁) γ := hassoc ▸ hγ
          have hred_γ1 : ReducedExpression (w * s₁) ((γ ++ [(a₁, b₁)]) ++ [(b₁, d₁)]) :=
            reducedExpression_snoc_iff.mpr ⟨hd₁, hd_ws_t,
              reducedExpression_snoc_iff.mpr ⟨hb₁, hd_wst_s, hγ⟩⟩
          have hred_γ2 : ReducedExpression (w * t₁) ((γ ++ [(b₁, d₁)]) ++ [(a₁, b₁)]) :=
            reducedExpression_snoc_iff.mpr ⟨hb₁, hd_wt_s,
              reducedExpression_snoc_iff.mpr ⟨hd₁, hd_wts_t, hγ'⟩⟩
          dsimp only [s₁, t₁] at hc_a hc_b
          have ih1 := ih (L - 1) (by omega) hr₁ hred_γ1 (by omega)
          have ih2 := ih (L - 1) (by omega) hr₂ hred_γ2 (by omega)
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at ih1 ih2 ⊢
          rw [ih1, ih2]
          simp only [mul_assoc]
          rw [← mul_assoc (heckeStepM M (a₁, b₁)), heckeStepM_braid hab hbd had, mul_assoc]
        -- Dispatch the 5 relative positions of i.val and k.val
        by_cases hik_eq : i.val = k.val
        · have hi_eq : i = k := Fin.ext hik_eq
          have hj_eq : j = l := Fin.ext (by omega)
          subst hi_eq hj_eq
          have ih0 := ih (L - 1) (by omega) hred1 hred2 (by omega)
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ih0]
        · by_cases hik_far1 : i.val + 2 ≤ k.val
          · exact far_case hadj1 hadj2 hik_far1 hdesc1 hdesc2 hred1 hred2
          · by_cases hik_far2 : k.val + 2 ≤ i.val
            · exact (far_case hadj2 hadj1 hik_far2 hdesc2 hdesc1 hred2 hred1).symm
            · by_cases hik_br1 : k.val = i.val + 1
              · have hkj : k = j := Fin.ext (by omega)
                subst hkj
                exact braid_case hadj1 hadj2 hdesc1 hdesc2 hred1 hred2
              · have hik_br2 : i.val = k.val + 1 := by omega
                have hil : i = l := Fin.ext (by omega)
                subst hil
                exact (braid_case hadj2 hadj1 hdesc2 hdesc1 hred2 hred1).symm



/-! ## Section 3: Color-Swap Invariance and Partition Trace Identification -/

def HasMult {n M : ℕ} (c : Fin M → ℕ) (w : Fin n → Fin M) : Prop :=
  ∀ i : Fin M, (Finset.univ.filter fun j : Fin n => w j = i).card = c i

noncomputable def traceMult {n : ℕ} (M : ℕ) (c : Fin M → ℕ) (steps : AdjacentWord n) : Polynomial ℤ := by
  classical
  let action := (steps.map (heckeStepM M)).prod
  exact ∑ w : Fin n → Fin M, if HasMult c w then action w w else 0

lemma traceMult_eq_inducedTrivialTrace_self {n : ℕ} (shape : Nat.Partition n) (steps : AdjacentWord n) :
    traceMult n (fun i : Fin n => ((shape.parts.sort (· ≥ ·))[i.val]?.getD 0)) steps =
      inducedTrivialTrace shape steps := by
  classical
  unfold traceMult inducedTrivialTrace HasMult HasWeight
  have hfn : (@heckeStep n) = heckeStepM n := rfl
  rw [hfn]

lemma hasMult_comp_perm {n M : ℕ} (c : Fin M → ℕ) (w : Fin n → Fin M) (σ : Perm n) :
    HasMult c (w ∘ σ) ↔ HasMult c w := by
  unfold HasMult
  refine forall_congr' fun i => ?_
  have hcard : (Finset.univ.filter fun j : Fin n => w (σ j) = i).card =
      (Finset.univ.filter fun j : Fin n => w j = i).card := by
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j₁ _ j₂ _ he; exact σ.injective he
    · intro k hk; exact ⟨σ.symm k, by simpa using hk, σ.apply_symm_apply k⟩
  rw [Function.comp_def, hcard]

lemma heckeStepM_ne_zero_cases {n M : ℕ} {step : Fin n × Fin n} {tgt src : Fin n → Fin M}
    (h : heckeStepM M step tgt src ≠ 0) :
    tgt = src ∨ tgt = src ∘ Equiv.swap step.1 step.2 := by
  classical
  by_contra! hn
  rcases hn with ⟨h1, h2⟩
  unfold heckeStepM at h
  dsimp only at h
  simp only [h1, h2, ↓reduceIte, add_zero] at h
  split_ifs at h <;> exact h rfl

lemma heckeProdM_preserves_mult {n M : ℕ} (steps : AdjacentWord n) {tgt src : Fin n → Fin M}
    (h : (steps.map (heckeStepM M)).prod tgt src ≠ 0) (c : Fin M → ℕ) :
    HasMult c tgt ↔ HasMult c src := by
  classical
  induction steps generalizing tgt src with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply] at h
    split_ifs at h with heq
    · subst heq; rfl
    · exact (h rfl).elim
  | cons st rest ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
    obtain ⟨mid, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : heckeStepM M st tgt mid ≠ 0 := left_ne_zero_of_mul hmul
    have h2 : (rest.map (heckeStepM M)).prod mid src ≠ 0 := right_ne_zero_of_mul hmul
    have ihm := ih h2
    rcases heckeStepM_ne_zero_cases h1 with rfl | rfl
    · exact ihm
    · exact (hasMult_comp_perm c mid _).trans ihm

noncomputable def prefCount {n M : ℕ} (r' : Fin M) (p : Fin n) (w : Fin n → Fin M) : ℕ :=
  (Finset.univ.filter fun k : Fin n => k < p ∧ w k = r').card

noncomputable def F_pos {n M : ℕ} (r r' : Fin M) (p : Fin n) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ) := by
  classical
  exact fun tgt src =>
    if src p = r ∧ tgt = Function.update src p r' then
      Polynomial.X ^ prefCount r' p src
    else 0

noncomputable def F_tot {n M : ℕ} (r r' : Fin M) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ) :=
  ∑ p : Fin n, F_pos r r' p

lemma mul_F_pos_apply {n M : ℕ} (A : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ))
    (r r' : Fin M) (p : Fin n) (tgt src : Fin n → Fin M) :
    (A * F_pos r r' p) tgt src =
      if src p = r then A tgt (Function.update src p r') * Polynomial.X ^ prefCount r' p src else 0 := by
  classical
  rw [Matrix.mul_apply]
  unfold F_pos
  by_cases hs : src p = r
  · simp [hs, mul_ite]
  · simp [hs]

lemma update_inv_iff {n M : ℕ} {r r' : Fin M} (_hrr : r ≠ r') (p : Fin n) (tgt mid : Fin n → Fin M) :
    (mid p = r ∧ tgt = Function.update mid p r') ↔ (tgt p = r' ∧ mid = Function.update tgt p r) := by
  constructor
  · rintro ⟨hm, rfl⟩
    refine ⟨Function.update_self p r' mid, ?_⟩
    funext x
    by_cases hx : x = p
    · subst hx; simp [hm]
    · simp [hx]
  · rintro ⟨ht, rfl⟩
    refine ⟨Function.update_self p r tgt, ?_⟩
    funext x
    by_cases hx : x = p
    · subst hx; simp [ht]
    · simp [hx]

lemma F_pos_mul_apply {n M : ℕ} (B : Matrix (Fin n → Fin M) (Fin n → Fin M) (Polynomial ℤ))
    {r r' : Fin M} (hrr : r ≠ r') (p : Fin n) (tgt src : Fin n → Fin M) :
    (F_pos r r' p * B) tgt src =
      if tgt p = r' then
        Polynomial.X ^ prefCount r' p (Function.update tgt p r) * B (Function.update tgt p r) src
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  unfold F_pos
  simp_rw [update_inv_iff hrr p tgt]
  by_cases ht : tgt p = r'
  · simp [ht, ite_mul]
  · simp [ht]

lemma prefCount_congr_lt {n M : ℕ} (r' : Fin M) (p : Fin n) {w₁ w₂ : Fin n → Fin M}
    (h : ∀ k : Fin n, k < p → w₁ k = w₂ k) :
    prefCount r' p w₁ = prefCount r' p w₂ := by
  unfold prefCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hk => by rw [h k hk]

lemma prefCount_succ_adj {n M : ℕ} (r' : Fin M) {i j : Fin n} (hadj : j.val = i.val + 1)
    (w : Fin n → Fin M) :
    prefCount r' j w = prefCount r' i w + (if w i = r' then 1 else 0) := by
  classical
  unfold prefCount
  have hset : (Finset.univ.filter fun k : Fin n => k < j ∧ w k = r') =
      if w i = r' then insert i (Finset.univ.filter fun k : Fin n => k < i ∧ w k = r')
      else (Finset.univ.filter fun k : Fin n => k < i ∧ w k = r') := by
    ext k
    have hlt_iff : k < j ↔ k < i ∨ k = i := by
      change k.val < j.val ↔ k.val < i.val ∨ k = i
      rw [Fin.ext_iff]; omega
    split_ifs with hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hlt_iff]
      constructor
      · rintro ⟨hk | rfl, hwk⟩
        · exact Or.inr ⟨hk, hwk⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hk, hwk⟩)
        · exact ⟨Or.inr rfl, hi⟩
        · exact ⟨Or.inl hk, hwk⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_iff]
      constructor
      · rintro ⟨hk | rfl, hwk⟩
        · exact ⟨hk, hwk⟩
        · exact (hi hwk).elim
      · rintro ⟨hk, hwk⟩
        exact ⟨Or.inl hk, hwk⟩
  rw [hset]
  split_ifs with hi
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma heckeStepM_eq_zero_of_ne_outside {n M : ℕ} {i j k : Fin n} {tgt src : Fin n → Fin M}
    (hki : k ≠ i) (hkj : k ≠ j) (hne : tgt k ≠ src k) :
    heckeStepM M (i, j) tgt src = 0 := by
  by_contra h0
  rcases heckeStepM_ne_zero_cases h0 with rfl | rfl
  · exact hne rfl
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj] at hne

noncomputable def H2x2 {M : ℕ} (c d a b : Fin M) : Polynomial ℤ :=
  if a = b then
    if c = a ∧ d = b then Polynomial.X else 0
  else if a < b then
    if c = b ∧ d = a then 1 else 0
  else
    (if c = b ∧ d = a then Polynomial.X else 0) +
      (if c = a ∧ d = b then Polynomial.X - 1 else 0)

lemma H2x2_ne_zero_cases {M : ℕ} {c d a b : Fin M} (h : H2x2 c d a b ≠ 0) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  unfold H2x2 at h
  split_ifs at h <;> simp_all

lemma heckeStepM_eq_H2x2 {n M : ℕ} {i j : Fin n} (_hij : i ≠ j) {tgt src : Fin n → Fin M}
    (hagree : ∀ k : Fin n, k ≠ i → k ≠ j → tgt k = src k) :
    heckeStepM M (i, j) tgt src = H2x2 (tgt i) (tgt j) (src i) (src j) := by
  classical
  have eq_id : (tgt = src) ↔ (tgt i = src i ∧ tgt j = src j) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hi, hj⟩; funext k
      by_cases hki : k = i; · subst hki; exact hi
      by_cases hkj : k = j; · subst hkj; exact hj
      exact hagree k hki hkj
  have eq_sw : (tgt = src ∘ Equiv.swap i j) ↔ (tgt i = src j ∧ tgt j = src i) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨hi, hj⟩; funext k
      by_cases hki : k = i; · subst hki; simpa using hi
      by_cases hkj : k = j; · subst hkj; simpa using hj
      simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hagree k hki hkj]
  unfold heckeStepM H2x2
  dsimp only
  simp only [eq_id, eq_sw]

lemma fin_four_cases {M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1) (x : Fin M) :
    x < r ∨ x = r ∨ x = r' ∨ r' < x := by
  by_cases h1 : x.val < r.val
  · exact Or.inl h1
  · by_cases h2 : x.val = r.val
    · exact Or.inr (Or.inl (Fin.ext h2))
    · by_cases h3 : x.val = r'.val
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
      · exact Or.inr (Or.inr (Or.inr (show r'.val < x.val by omega)))

lemma three_eq_cases {α : Type*} (x p q s : α) :
    x = p ∨ x = q ∨ x = s ∨ (x ≠ p ∧ x ≠ q ∧ x ≠ s) := by
  tauto

lemma local_R_F_comm {M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    (m : ℕ) (a b c d : Fin M) :
    (if a = r then H2x2 c d r' b * Polynomial.X ^ m else 0) +
      (if b = r then H2x2 c d a r' * Polynomial.X ^ (m + if a = r' then 1 else 0) else 0) =
    (if c = r' then Polynomial.X ^ m * H2x2 r d a b else 0) +
      (if d = r' then Polynomial.X ^ (m + if c = r' then 1 else 0) * H2x2 c r a b else 0) := by
  have hrr_lt : r < r' := by change r.val < r'.val; omega
  have hrr_ne : r ≠ r' := ne_of_lt hrr_lt
  by_cases hab : a = r ∨ b = r
  · by_cases hcd : c = r' ∨ d = r'
    · rcases hab with ha_eq | hb_eq
      · rw [ha_eq]
        rcases hcd with hc_eq | hd_eq
        · rw [hc_eq]
          rcases fin_four_cases hr b with hb_lt | hb_r | hb_r' | hb_gt
          · have hb1 : b < r' := hb_lt.trans hrr_lt
            have hbr : b ≠ r := ne_of_lt hb_lt
            have hbr' : b ≠ r' := ne_of_lt hb1
            have hn1 : ¬ (r < b) := not_lt_of_gt hb_lt
            have hn2 : ¬ (r' < b) := not_lt_of_gt hb1
            unfold H2x2
            rcases three_eq_cases d r r' b with hd | hd | hd | ⟨hd1, hd2, hd3⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2, hd1, hd2, hd3]
          · rw [hb_r]; unfold H2x2
            rcases three_eq_cases d r r' r with hd | hd | hd | ⟨hd1, hd2, _⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hd1, hd2]
          · rw [hb_r']; unfold H2x2
            rcases three_eq_cases d r r' r' with hd | hd | hd | ⟨hd1, hd2, _⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hd1, hd2]
          · have hb1 : r < b := hrr_lt.trans hb_gt
            have hbr : b ≠ r := ne_of_gt hb1
            have hbr' : b ≠ r' := ne_of_gt hb_gt
            have hn1 : ¬ (b < r) := not_lt_of_gt hb1
            have hn2 : ¬ (b < r') := not_lt_of_gt hb_gt
            unfold H2x2
            rcases three_eq_cases d r r' b with hd | hd | hd | ⟨hd1, hd2, hd3⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2, hd1, hd2, hd3]
        · rw [hd_eq]
          rcases fin_four_cases hr b with hb_lt | hb_r | hb_r' | hb_gt
          · have hb1 : b < r' := hb_lt.trans hrr_lt
            have hbr : b ≠ r := ne_of_lt hb_lt
            have hbr' : b ≠ r' := ne_of_lt hb1
            have hn1 : ¬ (r < b) := not_lt_of_gt hb_lt
            have hn2 : ¬ (r' < b) := not_lt_of_gt hb1
            unfold H2x2
            rcases three_eq_cases c r r' b with hc | hc | hc | ⟨hc1, hc2, hc3⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_lt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2, hc1, hc2, hc3]
          · rw [hb_r]; unfold H2x2
            rcases three_eq_cases c r r' r with hc | hc | hc | ⟨hc1, hc2, _⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hc1, hc2]
          · rw [hb_r']; unfold H2x2
            rcases three_eq_cases c r r' r' with hc | hc | hc | ⟨hc1, hc2, _⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hc1, hc2]
          · have hb1 : r < b := hrr_lt.trans hb_gt
            have hbr : b ≠ r := ne_of_gt hb1
            have hbr' : b ≠ r' := ne_of_gt hb_gt
            have hn1 : ¬ (b < r) := not_lt_of_gt hb1
            have hn2 : ¬ (b < r') := not_lt_of_gt hb_gt
            unfold H2x2
            rcases three_eq_cases c r r' b with hc | hc | hc | ⟨hc1, hc2, hc3⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2]
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hb_gt, hb1, hbr, hbr.symm, hbr', hbr'.symm, hn1, hn2, hc1, hc2, hc3]
      · rw [hb_eq]
        rcases hcd with hc_eq | hd_eq
        · rw [hc_eq]
          rcases fin_four_cases hr a with ha_lt | ha_r | ha_r' | ha_gt
          · have ha1 : a < r' := ha_lt.trans hrr_lt
            have har : a ≠ r := ne_of_lt ha_lt
            have har' : a ≠ r' := ne_of_lt ha1
            have hn1 : ¬ (r < a) := not_lt_of_gt ha_lt
            have hn2 : ¬ (r' < a) := not_lt_of_gt ha1
            unfold H2x2
            rcases three_eq_cases d r r' a with hd | hd | hd | ⟨hd1, hd2, hd3⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2, hd1, hd2, hd3]
          · rw [ha_r]; unfold H2x2
            rcases three_eq_cases d r r' r with hd | hd | hd | ⟨hd1, hd2, _⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hd1, hd2]
          · rw [ha_r']; unfold H2x2
            rcases three_eq_cases d r r' r' with hd | hd | hd | ⟨hd1, hd2, _⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one, hd1, hd2]
          · have ha1 : r < a := hrr_lt.trans ha_gt
            have har : a ≠ r := ne_of_gt ha1
            have har' : a ≠ r' := ne_of_gt ha_gt
            have hn1 : ¬ (a < r) := not_lt_of_gt ha1
            have hn2 : ¬ (a < r') := not_lt_of_gt ha_gt
            unfold H2x2
            rcases three_eq_cases d r r' a with hd | hd | hd | ⟨hd1, hd2, hd3⟩
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hd]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2, hd1, hd2, hd3]
        · rw [hd_eq]
          rcases fin_four_cases hr a with ha_lt | ha_r | ha_r' | ha_gt
          · have ha1 : a < r' := ha_lt.trans hrr_lt
            have har : a ≠ r := ne_of_lt ha_lt
            have har' : a ≠ r' := ne_of_lt ha1
            have hn1 : ¬ (r < a) := not_lt_of_gt ha_lt
            have hn2 : ¬ (r' < a) := not_lt_of_gt ha1
            unfold H2x2
            rcases three_eq_cases c r r' a with hc | hc | hc | ⟨hc1, hc2, hc3⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_lt, ha1, har, har.symm, har', har'.symm, hn1, hn2, hc1, hc2, hc3]
          · rw [ha_r]; unfold H2x2
            rcases three_eq_cases c r r' r with hc | hc | hc | ⟨hc1, hc2, _⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, hc1, hc2]
          · rw [ha_r']; unfold H2x2
            rcases three_eq_cases c r r' r' with hc | hc | hc | ⟨hc1, hc2, _⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, pow_add, pow_one, hc1, hc2]
          · have ha1 : r < a := hrr_lt.trans ha_gt
            have har : a ≠ r := ne_of_gt ha1
            have har' : a ≠ r' := ne_of_gt ha_gt
            have hn1 : ¬ (a < r) := not_lt_of_gt ha1
            have hn2 : ¬ (a < r') := not_lt_of_gt ha_gt
            unfold H2x2
            rcases three_eq_cases c r r' a with hc | hc | hc | ⟨hc1, hc2, hc3⟩
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]
            · rw [hc]; simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2]; ring
            · simp [hrr_lt, hrr_ne, hrr_ne.symm, not_lt_of_gt hrr_lt, ha_gt, ha1, har, har.symm, har', har'.symm, hn1, hn2, hc1, hc2, hc3]
    · push Not at hcd
      rcases hcd with ⟨hc, hd⟩
      have h1 : H2x2 c d r' b = 0 := by
        by_contra h0; rcases H2x2_ne_zero_cases h0 with ⟨e, _⟩ | ⟨_, e⟩ <;> exact absurd e (by assumption)
      have h2 : H2x2 c d a r' = 0 := by
        by_contra h0; rcases H2x2_ne_zero_cases h0 with ⟨_, e⟩ | ⟨e, _⟩ <;> exact absurd e (by assumption)
      simp [hc, hd, h1, h2]
  · push Not at hab
    rcases hab with ⟨ha, hb⟩
    have h1 : H2x2 r d a b = 0 := by
      by_contra h0; rcases H2x2_ne_zero_cases h0 with ⟨e, _⟩ | ⟨e, _⟩ <;> exact absurd e.symm (by assumption)
    have h2 : H2x2 c r a b = 0 := by
      by_contra h0; rcases H2x2_ne_zero_cases h0 with ⟨_, e⟩ | ⟨_, e⟩ <;> exact absurd e.symm (by assumption)
    simp [ha, hb, h1, h2]

lemma prefCount_split_ij {n M : ℕ} (r' : Fin M) {i j p : Fin n} (hij : i ≠ j) (w : Fin n → Fin M) :
    prefCount r' p w =
      (if i < p ∧ w i = r' then 1 else 0) +
      (if j < p ∧ w j = r' then 1 else 0) +
      (Finset.univ.filter fun k : Fin n => k < p ∧ k ≠ i ∧ k ≠ j ∧ w k = r').card := by
  classical
  unfold prefCount
  have h1 : (if i < p ∧ w i = r' then 1 else 0) =
      ∑ k : Fin n, if k = i then (if k < p ∧ w k = r' then 1 else 0) else 0 := by simp
  have h2 : (if j < p ∧ w j = r' then 1 else 0) =
      ∑ k : Fin n, if k = j then (if k < p ∧ w k = r' then 1 else 0) else 0 := by simp
  have hc1 : (Finset.univ.filter fun k : Fin n => k < p ∧ w k = r').card =
      ∑ k : Fin n, if k < p ∧ w k = r' then 1 else 0 := by simp [Finset.sum_boole]
  have hc2 : (Finset.univ.filter fun k : Fin n => k < p ∧ k ≠ i ∧ k ≠ j ∧ w k = r').card =
      ∑ k : Fin n, if k < p ∧ k ≠ i ∧ k ≠ j ∧ w k = r' then 1 else 0 := by simp [Finset.sum_boole]
  rw [hc1, hc2, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

lemma heckeStepM_F_pos_comm_far {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    {i j p : Fin n} (hadj : j.val = i.val + 1) (hpi : p ≠ i) (hpj : p ≠ j) :
    heckeStepM M (i, j) * F_pos r r' p = F_pos r r' p * heckeStepM M (i, j) := by
  have hrr : r ≠ r' := fun e => by have := congrArg Fin.val e; omega
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  refine Matrix.ext fun tgt src => ?_
  rw [mul_F_pos_apply, F_pos_mul_apply _ hrr]
  by_cases hsp : src p = r
  · by_cases htp : tgt p = r'
    · rw [if_pos hsp, if_pos htp]
      by_cases hagree : ∀ k : Fin n, k ≠ i → k ≠ j → k ≠ p → tgt k = src k
      · have hag1 : ∀ k : Fin n, k ≠ i → k ≠ j → tgt k = (Function.update src p r') k := by
          intro k hki hkj
          by_cases hkp : k = p
          · subst hkp; simp [htp]
          · simp [hkp, hagree k hki hkj]
        have hag2 : ∀ k : Fin n, k ≠ i → k ≠ j → (Function.update tgt p r) k = src k := by
          intro k hki hkj
          by_cases hkp : k = p
          · subst hkp; simp [hsp]
          · simp [hkp, hagree k hki hkj]
        rw [heckeStepM_eq_H2x2 hij hag1, heckeStepM_eq_H2x2 hij hag2]
        simp only [Function.update_of_ne hpi.symm, Function.update_of_ne hpj.symm]
        by_cases hH0 : H2x2 (tgt i) (tgt j) (src i) (src j) = 0
        · simp [hH0]
        · have hpref : prefCount r' p (Function.update tgt p r) = prefCount r' p src := by
            rw [prefCount_split_ij r' hij (Function.update tgt p r), prefCount_split_ij r' hij src]
            simp only [Function.update_of_ne hpi.symm, Function.update_of_ne hpj.symm]
            have hlt_eq : (i < p) ↔ (j < p) := by
              change i.val < p.val ↔ j.val < p.val
              have hpi_v : p.val ≠ i.val := fun e => hpi (Fin.ext e)
              have hpj_v : p.val ≠ j.val := fun e => hpj (Fin.ext e)
              omega
            have hrest : (Finset.univ.filter fun k : Fin n => k < p ∧ k ≠ i ∧ k ≠ j ∧ (Function.update tgt p r) k = r') =
                (Finset.univ.filter fun k : Fin n => k < p ∧ k ≠ i ∧ k ≠ j ∧ src k = r') := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine and_congr_right fun hkp => and_congr_right fun hki => and_congr_right fun hkj => ?_
              have hk_ne_p : k ≠ p := ne_of_lt hkp
              rw [Function.update_of_ne hk_ne_p, hagree k hki hkj hk_ne_p]
            rw [hrest]
            rcases H2x2_ne_zero_cases hH0 with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
            · rw [hi_eq, hj_eq]
            · simp only [hi_eq, hj_eq, ← hlt_eq]
              omega
          rw [hpref, mul_comm]
      · push Not at hagree
        obtain ⟨k, hki, hkj, hkp, hne⟩ := hagree
        have h0L : heckeStepM M (i, j) tgt (Function.update src p r') = 0 :=
          heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hkp] using hne)
        have h0R : heckeStepM M (i, j) (Function.update tgt p r) src = 0 :=
          heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hkp] using hne)
        rw [h0L, h0R, zero_mul, mul_zero]
    · rw [if_pos hsp, if_neg htp]
      have h0 : heckeStepM M (i, j) tgt (Function.update src p r') = 0 :=
        heckeStepM_eq_zero_of_ne_outside hpi hpj (by simpa using htp)
      rw [h0, zero_mul]
  · rw [if_neg hsp]
    by_cases htp : tgt p = r'
    · rw [if_pos htp]
      have h0 : heckeStepM M (i, j) (Function.update tgt p r) src = 0 :=
        heckeStepM_eq_zero_of_ne_outside hpi hpj (by simp [Ne.symm hsp])
      rw [h0, mul_zero]
    · rw [if_neg htp]

lemma heckeStepM_F_pos_comm_adj {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    {i j : Fin n} (hadj : j.val = i.val + 1) :
    heckeStepM M (i, j) * (F_pos r r' i + F_pos r r' j) =
      (F_pos r r' i + F_pos r r' j) * heckeStepM M (i, j) := by
  have hrr : r ≠ r' := fun e => by have := congrArg Fin.val e; omega
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  refine Matrix.ext fun tgt src => ?_
  rw [mul_add, add_mul, Matrix.add_apply, Matrix.add_apply,
      mul_F_pos_apply, mul_F_pos_apply, F_pos_mul_apply _ hrr, F_pos_mul_apply _ hrr]
  by_cases hagree : ∀ k : Fin n, k ≠ i → k ≠ j → tgt k = src k
  · have hag_si : ∀ k : Fin n, k ≠ i → k ≠ j → tgt k = (Function.update src i r') k := by
      intro k hki hkj; simp [hki, hagree k hki hkj]
    have hag_sj : ∀ k : Fin n, k ≠ i → k ≠ j → tgt k = (Function.update src j r') k := by
      intro k hki hkj; simp [hkj, hagree k hki hkj]
    have hag_ti : ∀ k : Fin n, k ≠ i → k ≠ j → (Function.update tgt i r) k = src k := by
      intro k hki hkj; simp [hki, hagree k hki hkj]
    have hag_tj : ∀ k : Fin n, k ≠ i → k ≠ j → (Function.update tgt j r) k = src k := by
      intro k hki hkj; simp [hkj, hagree k hki hkj]
    rw [heckeStepM_eq_H2x2 hij hag_si, heckeStepM_eq_H2x2 hij hag_sj,
        heckeStepM_eq_H2x2 hij hag_ti, heckeStepM_eq_H2x2 hij hag_tj]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm]
    let m := prefCount r' i src
    have hp1 : prefCount r' i src = m := rfl
    have hp2 : prefCount r' j src = m + (if src i = r' then 1 else 0) :=
      prefCount_succ_adj r' hadj src
    have hp3 : prefCount r' i (Function.update tgt i r) = m := by
      apply prefCount_congr_lt
      intro k hk
      have hki : k ≠ i := ne_of_lt hk
      have hkj : k ≠ j := fun e => by rw [e] at hk; change j.val < i.val at hk; omega
      rw [Function.update_of_ne hki, hagree k hki hkj]
    have hp4 : prefCount r' j (Function.update tgt j r) = m + (if tgt i = r' then 1 else 0) := by
      rw [prefCount_succ_adj r' hadj (Function.update tgt j r), Function.update_of_ne hij]
      congr 1
      apply prefCount_congr_lt
      intro k hk
      have hki : k ≠ i := ne_of_lt hk
      have hkj : k ≠ j := fun e => by rw [e] at hk; change j.val < i.val at hk; omega
      rw [Function.update_of_ne hkj, hagree k hki hkj]
    rw [hp1, hp2, hp3, hp4]
    exact local_R_F_comm hr m (src i) (src j) (tgt i) (tgt j)
  · push Not at hagree
    obtain ⟨k, hki, hkj, hne⟩ := hagree
    have h1 : heckeStepM M (i, j) tgt (Function.update src i r') = 0 :=
      heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hki] using hne)
    have h2 : heckeStepM M (i, j) tgt (Function.update src j r') = 0 :=
      heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hkj] using hne)
    have h3 : heckeStepM M (i, j) (Function.update tgt i r) src = 0 :=
      heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hki] using hne)
    have h4 : heckeStepM M (i, j) (Function.update tgt j r) src = 0 :=
      heckeStepM_eq_zero_of_ne_outside hki hkj (by simpa [hkj] using hne)
    simp [h1, h2, h3, h4]

lemma heckeStepM_F_tot_comm {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    {i j : Fin n} (hadj : j.val = i.val + 1) :
    heckeStepM M (i, j) * F_tot r r' = F_tot r r' * heckeStepM M (i, j) := by
  classical
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  have htot : F_tot (n := n) r r' = (F_pos r r' i + F_pos r r' j) +
      ∑ p ∈ (Finset.univ.erase i).erase j, F_pos r r' p := by
    unfold F_tot
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
  rw [htot, mul_add, add_mul, heckeStepM_F_pos_comm_adj hr hadj]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpj : p ≠ j := (Finset.mem_erase.mp hp).1
  have hpi : p ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  exact heckeStepM_F_pos_comm_far hr hadj hpi hpj

lemma heckeProdM_F_tot_comm {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    (steps : AdjacentWord n) (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    (steps.map (heckeStepM M)).prod * F_tot r r' = F_tot r r' * (steps.map (heckeStepM M)).prod := by
  induction steps with
  | nil => simp
  | cons st rest ih =>
    have hst : st.2.val = st.1.val + 1 := hadj st (by simp)
    have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 := fun x hx => hadj x (by simp [hx])
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih hrest, ← mul_assoc, heckeStepM_F_tot_comm hr hst, mul_assoc]

lemma heckeProdM_F_tot_pow_comm {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    (steps : AdjacentWord n) (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) (d : ℕ) :
    (steps.map (heckeStepM M)).prod * (F_tot r r') ^ d =
      (F_tot r r') ^ d * (steps.map (heckeStepM M)).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, heckeProdM_F_tot_comm hr steps hadj, ← mul_assoc]


noncomputable def ev1 : Polynomial ℤ →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1)

@[simp] lemma ev1_X_pow (m : ℕ) : ev1 (Polynomial.X ^ m) = 1 := by
  simp [ev1]

noncomputable def colorCnt {n M : ℕ} (c : Fin M) (w : Fin n → Fin M) : ℕ :=
  (Finset.univ.filter fun k : Fin n => w k = c).card

noncomputable def wtDiff {n M : ℕ} (r r' : Fin M) (w : Fin n → Fin M) : ℚ :=
  (colorCnt r w : ℚ) - (colorCnt r' w : ℚ)

noncomputable def F1_pos {n M : ℕ} (r r' : Fin M) (p : Fin n) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ := by
  classical
  exact fun tgt src => if src p = r ∧ tgt = Function.update src p r' then 1 else 0

noncomputable def F1_mat {n M : ℕ} (r r' : Fin M) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ :=
  ∑ p : Fin n, F1_pos r r' p

noncomputable def H1_mat {n M : ℕ} (r r' : Fin M) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ := by
  classical
  exact Matrix.diagonal (wtDiff r r')

lemma map_ev1_F_tot {n M : ℕ} (r r' : Fin M) :
    (F_tot (n := n) r r').map ev1 = F1_mat (n := n) r r' := by
  classical
  refine Matrix.ext fun tgt src => ?_
  rw [Matrix.map_apply]
  unfold F_tot F1_mat
  rw [Matrix.sum_apply, map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  unfold F_pos F1_pos
  split_ifs <;> simp

lemma map_ev1_F_tot_pow {n M : ℕ} (r r' : Fin M) (d : ℕ) :
    ((F_tot (n := n) r r') ^ d).map ev1 = (F1_mat (n := n) r r') ^ d := by
  classical
  change (RingHom.mapMatrix ev1) ((F_tot (n := n) r r') ^ d) = (F1_mat (n := n) r r') ^ d
  rw [map_pow]
  congr 1
  exact map_ev1_F_tot (n := n) r r'

lemma colorCnt_update_src {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') {p : Fin n} {src : Fin n → Fin M}
    (hp : src p = r) (c : Fin M) :
    colorCnt c (Function.update src p r') =
      if c = r then colorCnt r src - 1
      else if c = r' then colorCnt r' src + 1
      else colorCnt c src := by
  classical
  unfold colorCnt
  by_cases hcr : c = r
  · subst hcr
    rw [if_pos rfl]
    have hmem : p ∈ Finset.univ.filter (fun k : Fin n => src k = c) := by simp [hp]
    have her : Finset.univ.filter (fun k : Fin n => Function.update src p r' k = c) =
        (Finset.univ.filter (fun k : Fin n => src k = c)).erase p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hkp : k = p
      · subst hkp; simp [hrr.symm]
      · simp [hkp]
    rw [her, Finset.card_erase_of_mem hmem]
  · rw [if_neg hcr]
    by_cases hcr' : c = r'
    · subst hcr'
      rw [if_pos rfl]
      have hnot : p ∉ Finset.univ.filter (fun k : Fin n => src k = c) := by simp [hp, hrr]
      have hins : Finset.univ.filter (fun k : Fin n => Function.update src p c k = c) =
          insert p (Finset.univ.filter (fun k : Fin n => src k = c)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hkp : k = p
        · subst hkp; simp
        · simp [hkp]
      rw [hins, Finset.card_insert_of_notMem hnot]
    · rw [if_neg hcr']
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hkp : k = p
      · subst hkp; simp [hp, Ne.symm hcr, Ne.symm hcr']
      · simp [hkp]

lemma colorCnt_pos_of_eq {n M : ℕ} {p : Fin n} {src : Fin n → Fin M} {r : Fin M} (hp : src p = r) :
    1 ≤ colorCnt r src := by
  classical
  unfold colorCnt
  exact Finset.card_pos.mpr ⟨p, by simp [hp]⟩

lemma wtDiff_update {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') {p : Fin n} {src : Fin n → Fin M}
    (hp : src p = r) :
    wtDiff r r' (Function.update src p r') = wtDiff r r' src - 2 := by
  have hc1 := colorCnt_update_src hrr hp r
  have hc2 := colorCnt_update_src hrr hp r'
  have hpos := colorCnt_pos_of_eq hp
  simp only [ ↓reduceIte, hrr.symm] at hc1 hc2
  unfold wtDiff
  rw [hc1, hc2, Nat.cast_sub hpos, Nat.cast_add]
  norm_num
  ring

lemma H1_mul_F1 {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') :
    H1_mat r r' * F1_mat r r' =
      F1_mat r r' * (H1_mat r r' - (2 : ℚ) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ)) := by
  classical
  have hdiag : H1_mat r r' - (2 : ℚ) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ) =
      Matrix.diagonal (fun w => wtDiff r r' w - 2) := by
    refine Matrix.ext fun a b => ?_
    unfold H1_mat
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [hdiag]
  unfold H1_mat F1_mat
  refine Matrix.ext fun tgt src => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply,
      Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold F1_pos
  split_ifs with h
  · rcases h with ⟨hp, rfl⟩
    rw [wtDiff_update hrr hp]; ring
  · ring

lemma wtDiff_swap {n M : ℕ} (r r' : Fin M) (w : Fin n → Fin M) :
    wtDiff r' r w = - wtDiff r r' w := by
  unfold wtDiff; ring

lemma H1_swap {n M : ℕ} (r r' : Fin M) :
    H1_mat (n := n) r' r = - H1_mat r r' := by
  classical
  refine Matrix.ext fun a b => ?_
  unfold H1_mat
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.diagonal_apply_eq, wtDiff_swap]
  · simp [hab]

lemma H1_mul_E1 {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') :
    H1_mat r r' * F1_mat r' r =
      F1_mat r' r * (H1_mat r r' + (2 : ℚ) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ)) := by
  have h := H1_mul_F1 (n := n) hrr.symm
  rw [H1_swap] at h
  refine Matrix.ext fun a b => ?_
  have hab := congrArg (fun M => M a b) h
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_add,
    Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply] at hab ⊢
  linarith

lemma F1_pos_mul_F1_pos_apply {n M : ℕ} (r₁ r₂ s₁ s₂ : Fin M) (p q : Fin n)
    (tgt src : Fin n → Fin M) :
    (F1_pos r₁ r₂ p * F1_pos s₁ s₂ q) tgt src =
      if src q = s₁ ∧ (Function.update src q s₂) p = r₁ ∧
          tgt = Function.update (Function.update src q s₂) p r₂ then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  unfold F1_pos
  by_cases hq : src q = s₁
  · simp only [hq, true_and]
    rw [Finset.sum_eq_single (Function.update src q s₂)]
    · split_ifs <;> simp_all
    · intro mid _ hne; simp [hne]
    · simp
  · simp [hq]

lemma sl2_comm_one {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') :
    F1_mat (n := n) r' r * F1_mat r r' - F1_mat r r' * F1_mat r' r = H1_mat r r' := by
  classical
  refine Matrix.ext fun tgt src => ?_
  unfold F1_mat H1_mat
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply]
  have hcomm1 : (∑ q : Fin n, ∑ p : Fin n, (F1_pos r' r p * F1_pos r r' q) tgt src) =
      ∑ p : Fin n, ∑ q : Fin n, (F1_pos r' r p * F1_pos r r' q) tgt src := Finset.sum_comm
  rw [hcomm1, ← Finset.sum_sub_distrib]
  have hp (p : Fin n) :
      (∑ q : Fin n, (F1_pos r' r p * F1_pos r r' q) tgt src) -
        (∑ q : Fin n, (F1_pos r r' q * F1_pos r' r p) tgt src) =
      if tgt = src then ((if src p = r then (1 : ℚ) else 0) - (if src p = r' then 1 else 0)) else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
    · rw [F1_pos_mul_F1_pos_apply, F1_pos_mul_F1_pos_apply]
      simp only [Function.update_self, Function.update_idem]
      have hupd_r (hs : src p = r) : Function.update src p r = src := by
        funext x; by_cases hxp : x = p; · subst hxp; simp [hs]
        · simp [hxp]
      have hupd_r' (hs : src p = r') : Function.update src p r' = src := by
        funext x; by_cases hxp : x = p; · subst hxp; simp [hs]
        · simp [hxp]
      by_cases h1 : src p = r
      · simp [h1, hrr, hupd_r h1]
      · by_cases h2 : src p = r'
        · simp [h2, hrr.symm, hupd_r' h2]; split_ifs <;> ring
        · simp [h1, h2]
    · intro q _ hqp
      rw [F1_pos_mul_F1_pos_apply, F1_pos_mul_F1_pos_apply]
      simp only [Function.update_of_ne hqp.symm, Function.update_of_ne hqp]
      rw [Function.update_comm hqp r' r src]
      by_cases h1 : src q = r <;> by_cases h2 : src p = r' <;> simp [h1, h2]
    · simp
  simp_rw [hp]
  by_cases hts : tgt = src
  · subst hts
    simp only [ ↓reduceIte, Matrix.diagonal_apply_eq, Finset.sum_sub_distrib]
    unfold wtDiff colorCnt
    simp [Finset.sum_boole]
  · simp [hts]

lemma sl2_comm_pow {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') (k : ℕ) :
    F1_mat (n := n) r' r * (F1_mat r r') ^ (k + 1) - (F1_mat r r') ^ (k + 1) * F1_mat r' r =
      ((k + 1 : ℕ) : ℚ) • ((F1_mat r r') ^ k *
        (H1_mat r r' - (k : ℚ) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ))) := by
  classical
  induction k with
  | zero =>
    simp [sl2_comm_one hrr]
  | succ k ih =>
    let E := F1_mat (n := n) r' r
    let F := F1_mat (n := n) r r'
    let H := H1_mat (n := n) r r'
    let I : Matrix (Fin n → Fin M) (Fin n → Fin M) ℚ := 1
    change E * F ^ (k + 2) - F ^ (k + 2) * E = ((k + 2 : ℕ) : ℚ) • (F ^ (k + 1) * (H - ((k + 1 : ℕ) : ℚ) • I))
    have hsplit : E * F ^ (k + 2) - F ^ (k + 2) * E =
        (E * F ^ (k + 1) - F ^ (k + 1) * E) * F + F ^ (k + 1) * (E * F - F * E) := by
      have hp : F ^ (k + 2) = F ^ (k + 1) * F := pow_succ F (k + 1)
      rw [hp, sub_mul, mul_sub]
      simp only [mul_assoc]
      abel
    have hHF : (H - (k : ℚ) • I) * F = F * (H - ((k : ℚ) + 2) • I) := by
      dsimp only [H, F, I]
      rw [sub_mul, H1_mul_F1 hrr, smul_mul_assoc, Matrix.one_mul,
          mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_one]
      refine Matrix.ext fun x y => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, ih, sl2_comm_one hrr]
    change (((k + 1 : ℕ) : ℚ) • (F ^ k * (H - (k : ℚ) • I))) * F + F ^ (k + 1) * H = _
    rw [smul_mul_assoc, mul_assoc (F ^ k), hHF, ← mul_assoc (F ^ k), ← pow_succ]
    refine Matrix.ext fun a b => ?_
    have hd1 : H - (((k : ℚ) + 2) • I) = Matrix.diagonal (fun w => wtDiff r r' w - ((k : ℚ) + 2)) := by
      refine Matrix.ext fun x y => ?_
      dsimp [H, I, H1_mat]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    have hd2 : H - (((k + 1 : ℕ) : ℚ) • I) = Matrix.diagonal (fun w => wtDiff r r' w - ((k + 1 : ℕ) : ℚ)) := by
      refine Matrix.ext fun x y => ?_
      dsimp [H, I, H1_mat]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    rw [hd1, hd2]
    dsimp only [H, H1_mat]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma sl2_descend_F {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') {m : ℕ}
    {U : Matrix (Fin n → Fin M) Unit ℚ}
    (hH : H1_mat (n := n) r r' * U = (m : ℚ) • U)
    (hE : F1_mat (n := n) r' r * U = 0) :
    ∀ k ≤ m, (F1_mat (n := n) r r') ^ k * U = 0 → U = 0 := by
  intro k hkm hk0
  induction k with
  | zero => rw [pow_zero, Matrix.one_mul] at hk0; exact hk0
  | succ k ih =>
    apply ih (by omega)
    have hcomm := congrArg (· * U) (sl2_comm_pow (n := n) hrr k)
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hk0, Matrix.mul_zero, hE, sub_self,
      Matrix.smul_mul, hH, Matrix.one_mul] at hcomm
    have hsub : (m : ℚ) • U - (k : ℚ) • U = ((m : ℚ) - (k : ℚ)) • U := (sub_smul (m : ℚ) (k : ℚ) U).symm
    rw [hsub, Matrix.mul_smul, smul_smul] at hcomm
    have hcoef_ne : (((k + 1 : ℕ) : ℚ) * ((m : ℚ) - (k : ℚ))) ≠ 0 := by
      have hk1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have hmk : (0 : ℚ) < (m : ℚ) - (k : ℚ) := by
        have hlt : (k : ℚ) < (m : ℚ) := by exact_mod_cast (show k < m by omega)
        linarith
      exact mul_ne_zero hk1.ne' hmk.ne'
    exact (smul_eq_zero.mp hcomm.symm).resolve_left hcoef_ne

lemma sl2_ker_zero {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') :
    ∀ (s m : ℕ) (U : Matrix (Fin n → Fin M) Unit ℚ),
      0 < m →
      H1_mat (n := n) r r' * U = (m : ℚ) • U →
      (F1_mat (n := n) r' r) ^ s * U = 0 →
      (F1_mat (n := n) r r') ^ m * U = 0 →
      U = 0 := by
  intro s
  induction s with
  | zero =>
    intro m U _ _ hE0 _
    rw [pow_zero, Matrix.one_mul] at hE0
    exact hE0
  | succ s ih =>
    intro m U hm hH hEs hFm
    let U' := F1_mat (n := n) r' r * U
    have hEs' : (F1_mat (n := n) r' r) ^ s * U' = 0 := by
      dsimp only [U']
      rw [← Matrix.mul_assoc]
      rwa [pow_succ] at hEs
    have hH' : H1_mat (n := n) r r' * U' = ((m + 2 : ℕ) : ℚ) • U' := by
      dsimp only [U']
      rw [← Matrix.mul_assoc, H1_mul_E1 hrr, Matrix.mul_assoc, Matrix.add_mul, hH,
          Matrix.smul_mul, Matrix.one_mul, ← add_smul, Matrix.mul_smul]
      push_cast; rfl
    have hFm1 : (F1_mat (n := n) r r') ^ (m + 1) * U = 0 := by
      rw [pow_succ', Matrix.mul_assoc, hFm, Matrix.mul_zero]
    have hFm2 : (F1_mat (n := n) r r') ^ (m + 2) * U = 0 := by
      rw [pow_succ', Matrix.mul_assoc, hFm1, Matrix.mul_zero]
    have hFm' : (F1_mat (n := n) r r') ^ (m + 2) * U' = 0 := by
      have hcomm := congrArg (· * U) (sl2_comm_pow (n := n) hrr (m + 1))
      simp only [Matrix.sub_mul, Matrix.mul_assoc, hFm2, Matrix.mul_zero, zero_sub,
        Matrix.smul_mul, hH, Matrix.one_mul] at hcomm
      have hrhs : (F1_mat (n := n) r r') ^ (m + 1) * ((m : ℚ) • U - ((m + 1 : ℕ) : ℚ) • U) = 0 := by
        rw [← sub_smul, Matrix.mul_smul, hFm1, smul_zero]
      rw [hrhs, smul_zero] at hcomm
      exact neg_eq_zero.mp hcomm
    have hU'0 : U' = 0 := ih (m + 2) U' (by omega) hH' hEs' hFm'
    exact sl2_descend_F hrr hH hU'0 m le_rfl hFm


def shiftMult {M : ℕ} (r r' : Fin M) (k : ℕ) (c : Fin M → ℕ) : Fin M → ℕ :=
  fun x => if x = r then c r - k else if x = r' then c r' + k else c x

lemma F1_mat_hasMult {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') {tgt src : Fin n → Fin M}
    (h : F1_mat r r' tgt src ≠ 0) {c : Fin M → ℕ} (hc : HasMult c src) :
    1 ≤ c r ∧ HasMult (shiftMult r r' 1 c) tgt := by
  classical
  unfold F1_mat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨p, _, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold F1_pos at hp0
  split_ifs at hp0 with hcond
  swap
  · exact (hp0 rfl).elim
  rcases hcond with ⟨hp_eq, rfl⟩
  have hcr : colorCnt r src = c r := hc r
  have hpos : 1 ≤ c r := hcr ▸ colorCnt_pos_of_eq hp_eq
  refine ⟨hpos, fun x => ?_⟩
  change colorCnt x (Function.update src p r') = shiftMult r r' 1 c x
  rw [colorCnt_update_src hrr hp_eq x]
  unfold shiftMult
  have hx := hc x
  have hr_eq := hc r
  have hr'_eq := hc r'
  change colorCnt x src = c x at hx
  change colorCnt r src = c r at hr_eq
  change colorCnt r' src = c r' at hr'_eq
  split_ifs <;> omega

lemma shiftMult_add {M : ℕ} {r r' : Fin M} (hrr : r ≠ r') (a b : ℕ) (c : Fin M → ℕ) :
    shiftMult r r' a (shiftMult r r' b c) = shiftMult r r' (b + a) c := by
  funext x
  unfold shiftMult
  by_cases hxr : x = r
  · subst hxr; simp; omega
  · by_cases hxr' : x = r'
    · subst hxr'; simp [hrr.symm]; omega
    · simp [hxr, hxr']

lemma F1_pow_hasMult {n M : ℕ} {r r' : Fin M} (hrr : r ≠ r') :
    ∀ (k : ℕ) {tgt src : Fin n → Fin M},
      ((F1_mat r r') ^ k) tgt src ≠ 0 →
      ∀ {c : Fin M → ℕ}, HasMult c src → k ≤ c r ∧ HasMult (shiftMult r r' k c) tgt := by
  classical
  intro k
  induction k with
  | zero =>
    intro tgt src h c hc
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with heq
    · subst heq
      refine ⟨Nat.zero_le _, ?_⟩
      have h0 : shiftMult r r' 0 c = c := by
        funext x; unfold shiftMult; split_ifs <;> subst_vars <;> omega
      rwa [h0]
    · exact (h rfl).elim
  | succ k ih =>
    intro tgt src h c hc
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨mid, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : F1_mat r r' tgt mid ≠ 0 := left_ne_zero_of_mul hmul
    have h2 : ((F1_mat r r') ^ k) mid src ≠ 0 := right_ne_zero_of_mul hmul
    obtain ⟨hk_le, hmid⟩ := ih h2 hc
    obtain ⟨h1_le, htgt⟩ := F1_mat_hasMult hrr h1 hmid
    have h1_le' : 1 ≤ c r - k := by
      unfold shiftMult at h1_le; simpa using h1_le
    rw [shiftMult_add hrr 1 k c] at htgt
    exact ⟨by omega, htgt⟩

lemma shiftMult_eq_comp_swap {M : ℕ} {r r' : Fin M} (hrr : r ≠ r') {c : Fin M → ℕ}
    (hle : c r' ≤ c r) :
    shiftMult r r' (c r - c r') c = c ∘ Equiv.swap r r' := by
  funext x
  unfold shiftMult
  by_cases hxr : x = r
  · subst hxr; simp; omega
  · by_cases hxr' : x = r'
    · subst hxr'; simp [hrr.symm]; omega
    · simp [hxr, hxr', Equiv.swap_apply_of_ne_of_ne hxr hxr']

lemma hasMult_comp_color_swap {n M : ℕ} (r r' : Fin M) (c : Fin M → ℕ) (w : Fin n → Fin M) :
    HasMult (c ∘ Equiv.swap r r') (Equiv.swap r r' ∘ w) ↔ HasMult c w := by
  unfold HasMult
  constructor
  · intro h i
    have hi := h (Equiv.swap r r' i)
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hi
    rw [← hi]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.injective (Equiv.swap r r')).eq_iff.symm
  · intro h i
    have hi := h (Equiv.swap r r' i)
    simp only [Function.comp_apply]
    rw [← hi]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he; rw [← he, Equiv.swap_apply_self]
    · intro he; rw [he, Equiv.swap_apply_self]

def flipColorEquiv {n M : ℕ} (r r' : Fin M) (c : Fin M → ℕ) :
    {w : Fin n → Fin M // HasMult c w} ≃ {u : Fin n → Fin M // HasMult (c ∘ Equiv.swap r r') u} where
  toFun w := ⟨Equiv.swap r r' ∘ w.1, (hasMult_comp_color_swap r r' c w.1).mpr w.2⟩
  invFun u := ⟨Equiv.swap r r' ∘ u.1, by
    have h := (hasMult_comp_color_swap r r' (c ∘ Equiv.swap r r') u.1).mpr u.2
    have hcc : (c ∘ Equiv.swap r r') ∘ Equiv.swap r r' = c := by funext x; simp
    rwa [hcc] at h⟩
  left_inv w := Subtype.ext (by funext j; simp)
  right_inv u := Subtype.ext (by funext j; simp)

lemma trace_eq_of_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B J : Matrix ι ι (Polynomial ℤ)} (hinter : A * J = J * B) (hdet : J.det ≠ 0) :
    Matrix.trace A = Matrix.trace B := by
  have h1 : A * (J * J.adjugate) = J * (B * J.adjugate) := by
    rw [← mul_assoc, hinter, mul_assoc]
  rw [Matrix.mul_adjugate, mul_smul_comm, Matrix.mul_one] at h1
  have ht := congrArg Matrix.trace h1
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm J (B * J.adjugate),
      mul_assoc, Matrix.adjugate_mul, mul_smul_comm, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul] at ht
  exact mul_left_cancel₀ hdet ht

lemma traceMult_swap_adj_gt {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    {c : Fin M → ℕ} (hgt : c r' < c r) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceMult M (c ∘ Equiv.swap r r') steps = traceMult M c steps := by
  classical
  have hrr : r ≠ r' := fun e => by have := congrArg Fin.val e; omega
  let c' := c ∘ Equiv.swap r r'
  let Sc := {w : Fin n → Fin M // HasMult c w}
  let e := flipColorEquiv (n := n) r r' c
  let d := c r - c r'
  have hd_pos : 0 < d := by omega
  let A := (steps.map (heckeStepM M)).prod
  let Ac : Matrix Sc Sc (Polynomial ℤ) := fun w₁ w₂ => A w₁.1 w₂.1
  let Ac' : Matrix Sc Sc (Polynomial ℤ) := fun w₁ w₂ => A (e w₁).1 (e w₂).1
  let J : Matrix Sc Sc (Polynomial ℤ) := fun w₁ w₂ => ((F_tot r r') ^ d) (e w₁).1 w₂.1
  have hcomm := heckeProdM_F_tot_pow_comm (n := n) hr steps hadj d
  change A * (F_tot r r') ^ d = (F_tot r r') ^ d * A at hcomm
  have hinter : Ac' * J = J * Ac := by
    refine Matrix.ext fun w₁ w₂ => ?_
    have hentry := congrArg (fun M => M (e w₁).1 w₂.1) hcomm
    rw [Matrix.mul_apply, Matrix.mul_apply] at hentry ⊢
    dsimp only [Ac', J, Ac]
    have hL : (∑ x : Fin n → Fin M, A (e w₁).1 x * ((F_tot r r') ^ d) x w₂.1) =
        ∑ k : Sc, A (e w₁).1 (e k).1 * ((F_tot r r') ^ d) (e k).1 w₂.1 := by
      rw [← Finset.sum_filter_of_ne (p := HasMult c')]
      · rw [Finset.sum_subtype (p := HasMult c') _ (by simp)]
        exact (Equiv.sum_comp e (fun u => A (e w₁).1 u.1 * ((F_tot r r') ^ d) u.1 w₂.1)).symm
      · intro x _ hmul
        have hAx : A (e w₁).1 x ≠ 0 := left_ne_zero_of_mul hmul
        exact (heckeProdM_preserves_mult steps hAx c').mp (e w₁).2
    have hR : (∑ x : Fin n → Fin M, ((F_tot r r') ^ d) (e w₁).1 x * A x w₂.1) =
        ∑ k : Sc, ((F_tot r r') ^ d) (e w₁).1 k.1 * A k.1 w₂.1 := by
      rw [← Finset.sum_filter_of_ne (p := HasMult c)]
      · exact Finset.sum_subtype (p := HasMult c) _ (by simp) _
      · intro x _ hmul
        have hAx : A x w₂.1 ≠ 0 := right_ne_zero_of_mul hmul
        exact (heckeProdM_preserves_mult steps hAx c).mpr w₂.2
    rw [← hL, ← hR, hentry]
  have hJdet : J.det ≠ 0 := by
    intro hdet0
    have hev_det : (J.map ev1).det = 0 := by
      change (ev1.mapMatrix J).det = 0
      rw [← RingHom.map_det ev1 J, hdet0, map_zero]
    have hinj : Function.Injective (J.map ev1).mulVec := by
      change Function.Injective ⇑(Matrix.mulVecLin (J.map ev1))
      rw [← LinearMap.ker_eq_bot (f := Matrix.mulVecLin (J.map ev1)), Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      let U : Matrix (Fin n → Fin M) Unit ℚ :=
        fun w _ => if hw : HasMult c w then v ⟨w, hw⟩ else 0
      have hU_supp : ∀ w, U w () ≠ 0 → HasMult c w := by
        intro w hne
        by_cases hw : HasMult c w
        · exact hw
        · dsimp [U] at hne; rw [dif_neg hw] at hne; exact (hne rfl).elim
      have hHU : H1_mat (n := n) r r' * U = (d : ℚ) • U := by
        refine Matrix.ext fun w ⟨⟩ => ?_
        unfold H1_mat
        rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
        by_cases hw : HasMult c w
        · have hwt : wtDiff r r' w = (d : ℚ) := by
            unfold wtDiff colorCnt
            rw [hw r, hw r']
            dsimp [d]
            rw [Nat.cast_sub hgt.le]
          rw [hwt]
        · have hU0 : U w () = 0 := by dsimp [U]; rw [dif_neg hw]
          rw [hU0, mul_zero, mul_zero]
      have hEU : (F1_mat (n := n) r' r) ^ (c r' + 1) * U = 0 := by
        refine Matrix.ext fun tgt ⟨⟩ => ?_
        rw [Matrix.mul_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro src _
        by_cases hU0 : U src () = 0
        · rw [hU0, mul_zero]
        · have hc_src := hU_supp src hU0
          by_cases hE0 : ((F1_mat r' r) ^ (c r' + 1)) tgt src = 0
          · rw [hE0, zero_mul]
          · obtain ⟨hle, _⟩ := F1_pow_hasMult hrr.symm (c r' + 1) hE0 hc_src
            omega
      have hFU : (F1_mat (n := n) r r') ^ d * U = 0 := by
        refine Matrix.ext fun tgt ⟨⟩ => ?_
        rw [Matrix.mul_apply, Matrix.zero_apply]
        by_cases htgt : HasMult c' tgt
        · let k₀ : Sc := e.symm ⟨tgt, htgt⟩
          have hek : (e k₀).1 = tgt := congrArg Subtype.val (e.apply_symm_apply ⟨tgt, htgt⟩)
          have hsum : (∑ src : Fin n → Fin M, ((F1_mat r r') ^ d) tgt src * U src ()) =
              ((J.map ev1).mulVec v) k₀ := by
            rw [← Finset.sum_filter_of_ne (p := HasMult c)]
            · rw [Finset.sum_subtype (p := HasMult c) _ (by simp)]
              unfold Matrix.mulVec dotProduct
              apply Finset.sum_congr rfl
              rintro ⟨src, hsrc⟩ _
              have hU_eq : U src () = v ⟨src, hsrc⟩ := by dsimp [U]; rw [dif_pos hsrc]
              have hJ_eq : (J.map ev1) k₀ ⟨src, hsrc⟩ = ((F1_mat r r') ^ d) tgt src := by
                change ev1 (((F_tot (n := n) r r') ^ d) (e k₀).1 src) = ((F1_mat (n := n) r r') ^ d) tgt src
                rw [hek, ← map_ev1_F_tot_pow]
                rfl
              dsimp only
              rw [hU_eq, hJ_eq]
            · intro src _ hmul
              exact hU_supp src (right_ne_zero_of_mul hmul)
          rw [hsum, hv, Pi.zero_apply]
        · apply Finset.sum_eq_zero
          intro src _
          by_cases hU0 : U src () = 0
          · rw [hU0, mul_zero]
          · have hc_src := hU_supp src hU0
            by_cases hF0 : ((F1_mat r r') ^ d) tgt src = 0
            · rw [hF0, zero_mul]
            · obtain ⟨_, hsh⟩ := F1_pow_hasMult hrr d hF0 hc_src
              rw [shiftMult_eq_comp_swap hrr hgt.le] at hsh
              exact (htgt hsh).elim
      have hU0 := sl2_ker_zero hrr (c r' + 1) d U hd_pos hHU hEU hFU
      ext ⟨w, hw⟩
      have hw0 := congrArg (fun M => M w ()) hU0
      simpa [U, hw] using hw0
    have hisUnit : IsUnit (J.map ev1) := (Matrix.mulVec_injective_iff_isUnit).mp hinj
    have hdetUnit : IsUnit (J.map ev1).det := (Matrix.isUnit_iff_isUnit_det (J.map ev1)).mp hisUnit
    exact hdetUnit.ne_zero hev_det
  have htr := trace_eq_of_intertwiner hinter hJdet
  have htr_c : Matrix.trace Ac = traceMult M c steps := by
    unfold Matrix.trace Matrix.diag Ac traceMult
    dsimp only [A]
    rw [← Finset.sum_filter, Finset.sum_subtype (p := HasMult c) _ (by simp)]
  have htr_c' : Matrix.trace Ac' = traceMult M c' steps := by
    unfold Matrix.trace Matrix.diag Ac' traceMult
    dsimp only [A]
    rw [← Finset.sum_filter, Finset.sum_subtype (p := HasMult c') _ (by simp)]
    exact Equiv.sum_comp e (fun u => A u.1 u.1)
  rw [← htr_c', ← htr_c, htr]

lemma traceMult_swap_adj {n M : ℕ} {r r' : Fin M} (hr : r'.val = r.val + 1)
    (c : Fin M → ℕ) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceMult M (c ∘ Equiv.swap r r') steps = traceMult M c steps := by
  rcases lt_trichotomy (c r') (c r) with hlt | heq | hgt
  · exact traceMult_swap_adj_gt hr hlt steps hadj
  · have hsame : c ∘ Equiv.swap r r' = c := by
      funext x
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp [heq]
    rw [hsame]
  · let c' := c ∘ Equiv.swap r r'
    have hlt' : c' r' < c' r := by
      have hrr : r ≠ r' := fun e => by have := congrArg Fin.val e; omega
      dsimp [c']
      simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt
    have hcc : c' ∘ Equiv.swap r r' = c := by funext x; simp [c']
    have h := traceMult_swap_adj_gt hr hlt' steps hadj
    rw [hcc] at h
    exact h.symm

lemma traceMult_comp_wordProd {n M : ℕ} (γ : AdjacentWord M)
    (hγ_adj : ∀ st ∈ γ, st.2.val = st.1.val + 1) (c : Fin M → ℕ) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceMult M (c ∘ ⇑(γ.map fun s => Equiv.swap s.1 s.2).prod) steps = traceMult M c steps := by
  induction γ generalizing c with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rfl
  | cons st rest ih =>
    have hst : st.2.val = st.1.val + 1 := hγ_adj st (by simp)
    have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 := fun x hx => hγ_adj x (by simp [hx])
    simp only [List.map_cons, List.prod_cons]
    have hcomp : c ∘ ⇑(Equiv.swap st.1 st.2 * (rest.map fun s => Equiv.swap s.1 s.2).prod) =
        (c ∘ Equiv.swap st.1 st.2) ∘ ⇑(rest.map fun s => Equiv.swap s.1 s.2).prod := rfl
    rw [hcomp, ih hrest (c ∘ Equiv.swap st.1 st.2), traceMult_swap_adj hst c steps hadj]

lemma traceMult_comp_perm {n M : ℕ} (σ : Perm M) (c : Fin M → ℕ) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceMult M (c ∘ σ) steps = traceMult M c steps := by
  obtain ⟨γ, hγ_adj, hγ_prod, _⟩ := allReducedExpressions σ
  rw [← hγ_prod]
  exact traceMult_comp_wordProd γ hγ_adj c steps hadj

def embColor {n M M' : ℕ} (hMM : M ≤ M') (w : Fin n → Fin M) : Fin n → Fin M' :=
  fun j => Fin.castLE hMM (w j)

lemma embColor_injective {n M M' : ℕ} (hMM : M ≤ M') :
    Function.Injective (embColor (n := n) hMM) := by
  intro w₁ w₂ he
  funext j
  have hv : (embColor hMM w₁ j).val = (embColor hMM w₂ j).val := congrArg Fin.val (congrFun he j)
  exact Fin.ext hv

lemma heckeStepM_embColor_eq_zero_of_not_range {n M M' : ℕ} (hMM : M ≤ M')
    (step : Fin n × Fin n) {u : Fin n → Fin M'} (src : Fin n → Fin M)
    (hnot : ∀ w : Fin n → Fin M, u ≠ embColor hMM w) :
    heckeStepM M' step u (embColor hMM src) = 0 := by
  by_contra h0
  rcases heckeStepM_ne_zero_cases h0 with rfl | rfl
  · exact hnot src rfl
  · exact hnot (src ∘ Equiv.swap step.1 step.2) rfl

lemma heckeStepM_embColor {n M M' : ℕ} (hMM : M ≤ M') (step : Fin n × Fin n)
    (tgt src : Fin n → Fin M) :
    heckeStepM M' step (embColor hMM tgt) (embColor hMM src) =
      heckeStepM M step tgt src := by
  classical
  have eq1 : (embColor hMM tgt = embColor hMM src) ↔ (tgt = src) :=
    (embColor_injective hMM).eq_iff
  have eq2 : (embColor hMM tgt = embColor hMM src ∘ Equiv.swap step.1 step.2) ↔
      (tgt = src ∘ Equiv.swap step.1 step.2) :=
    (embColor_injective hMM).eq_iff
  have eq3 : (embColor hMM src step.1 = embColor hMM src step.2) ↔ (src step.1 = src step.2) := by
    simp [embColor, Fin.ext_iff]
  have eq4 : (embColor hMM src step.1 < embColor hMM src step.2) ↔ (src step.1 < src step.2) := Iff.rfl
  unfold heckeStepM
  dsimp only
  simp only [eq1, eq2, eq3, eq4]

lemma heckeProdM_embColor_out {n M M' : ℕ} (hMM : M ≤ M') (steps : AdjacentWord n) :
    (∀ {u : Fin n → Fin M'} (src : Fin n → Fin M),
      (∀ w, u ≠ embColor hMM w) → (steps.map (heckeStepM M')).prod u (embColor hMM src) = 0) ∧
    (∀ (tgt src : Fin n → Fin M),
      (steps.map (heckeStepM M')).prod (embColor hMM tgt) (embColor hMM src) =
        (steps.map (heckeStepM M)).prod tgt src) := by
  classical
  induction steps with
  | nil =>
    refine ⟨fun {u} src hnot => ?_, fun tgt src => ?_⟩
    · simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      rw [if_neg (hnot src)]
    · simp only [List.map_nil, List.prod_nil, Matrix.one_apply, (embColor_injective hMM).eq_iff]
  | cons st rest ih =>
    refine ⟨fun {u} src hnot => ?_, fun tgt src => ?_⟩
    · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro mid _
      by_cases hmid : ∃ w, mid = embColor hMM w
      · obtain ⟨w, rfl⟩ := hmid
        rw [heckeStepM_embColor_eq_zero_of_not_range hMM st w hnot, zero_mul]
      · push Not at hmid
        rw [ih.1 src hmid, mul_zero]
    · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      have hsub : (∑ x : Fin n → Fin M', heckeStepM M' st (embColor hMM tgt) x *
          (rest.map (heckeStepM M')).prod x (embColor hMM src)) =
          ∑ x ∈ Finset.univ.image (embColor (n := n) hMM),
            heckeStepM M' st (embColor hMM tgt) x * (rest.map (heckeStepM M')).prod x (embColor hMM src) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hxnot
        have hnot : ∀ w, x ≠ embColor hMM w := fun w hw =>
          hxnot (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw.symm⟩)
        rw [ih.1 src hnot, mul_zero]
      rw [hsub, Finset.sum_image (fun a _ b _ he => embColor_injective hMM he)]
      apply Finset.sum_congr rfl
      intro w _
      rw [heckeStepM_embColor hMM st tgt w, ih.2 w src]

def padMult {M M' : ℕ} (_hMM : M ≤ M') (c : Fin M → ℕ) : Fin M' → ℕ :=
  fun i => if h : i.val < M then c ⟨i.val, h⟩ else 0

lemma traceMult_castLE {n M M' : ℕ} (hMM : M ≤ M') (c : Fin M → ℕ) (steps : AdjacentWord n) :
    traceMult M' (padMult hMM c) steps = traceMult M c steps := by
  classical
  unfold traceMult
  dsimp only
  have hsub : (∑ u : Fin n → Fin M', if HasMult (padMult hMM c) u then
      (steps.map (heckeStepM M')).prod u u else 0) =
      ∑ u ∈ Finset.univ.image (embColor (n := n) hMM),
        if HasMult (padMult hMM c) u then (steps.map (heckeStepM M')).prod u u else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hunot
    rw [if_neg]
    intro hu
    have hall : ∀ j : Fin n, (u j).val < M := by
      intro j
      by_contra hge
      have hpad0 : padMult hMM c (u j) = 0 := by simp [padMult, hge]
      have hpos : 0 < (Finset.univ.filter fun k : Fin n => u k = u j).card :=
        Finset.card_pos.mpr ⟨j, by simp⟩
      have hcard := hu (u j)
      omega
    exact hunot (Finset.mem_image.mpr ⟨fun j => ⟨(u j).val, hall j⟩, Finset.mem_univ _,
      funext fun j => Fin.ext rfl⟩)
  rw [hsub, Finset.sum_image (fun a _ b _ he => embColor_injective hMM he)]
  apply Finset.sum_congr rfl
  intro w _
  have hmult_iff : HasMult (padMult hMM c) (embColor hMM w) ↔ HasMult c w := by
    constructor
    · intro h i
      have hi := h (Fin.castLE hMM i)
      have hpad : padMult hMM c (Fin.castLE hMM i) = c i := by simp [padMult]
      rw [hpad] at hi
      rw [← hi]
      congr 1; ext j
      simp [embColor, Fin.ext_iff]
    · intro h i
      unfold padMult
      by_cases hi : i.val < M
      · rw [dif_pos hi, ← h ⟨i.val, hi⟩]
        congr 1; ext j
        simp [embColor, Fin.ext_iff]
      · rw [dif_neg hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ heq
        have hj : (embColor hMM w j).val < M := (w j).isLt
        rw [heq] at hj
        exact hi hj
  rw [(heckeProdM_embColor_out hMM steps).2 w w]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hmult_iff.mp h1)).elim
  · exact (h1 (hmult_iff.mpr h2)).elim
  · rfl

lemma exists_perm_of_fiber_card {N : ℕ} {f g : Fin N → ℕ}
    (hnz : ∀ k : ℕ, k ≠ 0 →
      (Finset.univ.filter fun i : Fin N => f i = k).card =
      (Finset.univ.filter fun i : Fin N => g i = k).card) :
    ∃ σ : Perm N, f = g ∘ σ := by
  classical
  have hall : ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin N => f i = k).card =
      (Finset.univ.filter fun i : Fin N => g i = k).card := by
    intro k
    by_cases hk : k = 0
    · subst hk
      let S := (Finset.univ.image f ∪ Finset.univ.image g).erase 0
      have hsum_f : (Finset.univ.filter fun i : Fin N => f i = 0).card +
          ∑ x ∈ S, (Finset.univ.filter fun i : Fin N => f i = x).card = N := by
        have h0_not : (0 : ℕ) ∉ S := Finset.notMem_erase 0 _
        rw [← Finset.sum_insert (f := fun x => (Finset.univ.filter fun i : Fin N => f i = x).card) h0_not,
            ← Finset.card_biUnion]
        · have hu : (insert 0 S).biUnion (fun x => Finset.univ.filter fun i : Fin N => f i = x) =
              Finset.univ := by
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            by_cases hfi : f i = 0
            · exact ⟨0, Or.inl rfl, hfi⟩
            · exact ⟨f i, Or.inr (Finset.mem_erase.mpr ⟨hfi, Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩), rfl⟩
          rw [hu, Finset.card_univ, Fintype.card_fin]
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro i _ hx hy; exact hxy (hx.symm.trans hy)
      have hsum_g : (Finset.univ.filter fun i : Fin N => g i = 0).card +
          ∑ x ∈ S, (Finset.univ.filter fun i : Fin N => g i = x).card = N := by
        have h0_not : (0 : ℕ) ∉ S := Finset.notMem_erase 0 _
        rw [← Finset.sum_insert (f := fun x => (Finset.univ.filter fun i : Fin N => g i = x).card) h0_not,
            ← Finset.card_biUnion]
        · have hu : (insert 0 S).biUnion (fun x => Finset.univ.filter fun i : Fin N => g i = x) =
              Finset.univ := by
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            by_cases hgi : g i = 0
            · exact ⟨0, Or.inl rfl, hgi⟩
            · exact ⟨g i, Or.inr (Finset.mem_erase.mpr ⟨hgi, Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ i))⟩), rfl⟩
          rw [hu, Finset.card_univ, Fintype.card_fin]
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro i _ hx hy; exact hxy (hx.symm.trans hy)
      have hS_eq : (∑ x ∈ S, (Finset.univ.filter fun i : Fin N => f i = x).card) =
          ∑ x ∈ S, (Finset.univ.filter fun i : Fin N => g i = x).card := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hnz x (Finset.mem_erase.mp hx).1
      omega
    · exact hnz k hk
  have heq_type : ∀ k : ℕ, Fintype.card {i : Fin N // f i = k} = Fintype.card {i : Fin N // g i = k} := by
    intro k
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i => f i = k) (by simp),
        Fintype.card_of_subtype (Finset.univ.filter fun i => g i = k) (by simp),
        hall k]
  let e : ∀ k : ℕ, {i : Fin N // f i = k} ≃ {i : Fin N // g i = k} :=
    fun k => Fintype.equivOfCardEq (heq_type k)
  let σ : Perm N :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, ?_⟩
  funext i
  exact ((e (f i) ⟨i, rfl⟩).2).symm

lemma part_card_le_sum {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have hle : p.parts.card ≤ p.parts.sum := by
    have h1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
    calc p.parts.card = (Multiset.map (fun _ => 1) p.parts).sum := by simp
      _ ≤ (Multiset.map id p.parts).sum := Multiset.sum_map_le_sum_map _ _ h1
      _ = p.parts.sum := by simp
  exact hle.trans_eq p.parts_sum

lemma count_ofFn_eq_card_filter {M : ℕ} (c : Fin M → ℕ) (k : ℕ) :
    (List.ofFn c).count k = (Finset.univ.filter fun i : Fin M => c i = k).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => c i.succ)]
    have h1 : (Finset.univ.filter fun i : Fin (M + 1) => c i = k).card =
        ∑ i : Fin (M + 1), if c i = k then 1 else 0 := by simp [Finset.sum_boole]
    have h2 : (Finset.univ.filter fun i : Fin M => c i.succ = k).card =
        ∑ i : Fin M, if c i.succ = k then 1 else 0 := by simp [Finset.sum_boole]
    rw [h1, h2, Fin.sum_univ_succ]
    by_cases h0 : c 0 = k <;> simp [h0, add_comm]

lemma card_filter_padMult_nz {M M' : ℕ} (hMM : M ≤ M') (c : Fin M → ℕ) {k : ℕ} (hk : k ≠ 0) :
    (Finset.univ.filter fun i : Fin M' => padMult hMM c i = k).card =
      (Finset.univ.filter fun i : Fin M => c i = k).card := by
  classical
  refine Finset.card_bij (fun i hi => ⟨i.val, by
    rw [Finset.mem_filter] at hi
    by_contra hge
    have : padMult hMM c i = 0 := by simp [padMult, hge]
    exact hk (hi.2.symm.trans this)⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : i.val < M := by
      by_contra hge; have : padMult hMM c i = 0 := by simp [padMult, hge]
      exact hk (hi.2.symm.trans this)
    simpa [padMult, hlt] using hi.2
  · intro i₁ _ i₂ _ he
    exact Fin.ext (by simpa using congrArg Fin.val he)
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨Fin.castLE hMM j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa [padMult, j.isLt] using hj.2

lemma card_filter_shapeVec_nz {n : ℕ} (part : Nat.Partition n) {k : ℕ} (hk : k ≠ 0) :
    (Finset.univ.filter fun i : Fin n => ((part.parts.sort (· ≥ ·))[i.val]?.getD 0) = k).card =
      part.parts.count k := by
  classical
  let L := part.parts.sort (· ≥ ·)
  have hL_len : L.length ≤ n := by
    simpa [L, Multiset.length_sort] using part_card_le_sum part
  have hcount : L.count k = part.parts.count k := by
    have hm : (L : Multiset ℕ) = part.parts := Multiset.sort_eq _ _
    rw [← Multiset.coe_count, hm]
  rw [← hcount, ← count_ofFn_eq_card_filter]
  have hofFn : List.ofFn (fun i : Fin n => L[i.val]?.getD 0) =
      L ++ List.replicate (n - L.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hiL : i < L.length
      · rw [List.getElem_append_left hiL, List.getElem?_eq_getElem hiL, Option.getD_some]
      · rw [List.getElem_append_right (not_lt.mp hiL), List.getElem_replicate,
            List.getElem?_eq_none (not_lt.mp hiL), Option.getD_none]
  rw [hofFn, List.count_append, List.count_replicate]
  simp [beq_iff_eq, hk.symm]

lemma traceMult_eq_inducedTrivialTrace_ofSums {n M : ℕ} (c : Fin M → ℕ)
    (hc : ∑ i : Fin M, c i = n) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceMult M c steps =
      inducedTrivialTrace (Nat.Partition.ofSums n (Multiset.ofList (List.ofFn c))
        (by simp [List.sum_ofFn, hc])) steps := by
  classical
  have hsum_m : (Multiset.ofList (List.ofFn c)).sum = n := by simp [List.sum_ofFn, hc]
  let part := Nat.Partition.ofSums n (Multiset.ofList (List.ofFn c)) hsum_m
  let shapeVec : Fin n → ℕ := fun i => (part.parts.sort (· ≥ ·))[i.val]?.getD 0
  rw [← traceMult_eq_inducedTrivialTrace_self part steps]
  change traceMult M c steps = traceMult n shapeVec steps
  have hM_le : M ≤ M + n := Nat.le_add_right M n
  have hn_le : n ≤ M + n := Nat.le_add_left n M
  rw [← traceMult_castLE hM_le c steps, ← traceMult_castLE hn_le shapeVec steps]
  obtain ⟨σ, hσ⟩ := exists_perm_of_fiber_card (f := padMult hM_le c) (g := padMult hn_le shapeVec) (by
    intro k hk
    rw [card_filter_padMult_nz hM_le c hk, card_filter_padMult_nz hn_le shapeVec hk,
        card_filter_shapeVec_nz part hk, Nat.Partition.count_ofSums_of_ne_zero hsum_m hk,
        Multiset.coe_count, count_ofFn_eq_card_filter])
  rw [hσ, traceMult_comp_perm σ _ steps hadj]



/-! ## Section 4A: Parabolic Block Splitting of Hecke Traces -/

def liftLeft {a b : ℕ} (s : AdjacentWord a) : AdjacentWord (a + b) :=
  s.map fun st => (Fin.castAdd b st.1, Fin.castAdd b st.2)

def liftRight {a b : ℕ} (s : AdjacentWord b) : AdjacentWord (a + b) :=
  s.map fun st => (Fin.natAdd a st.1, Fin.natAdd a st.2)

lemma liftLeft_swap_prod {a b : ℕ} (s : AdjacentWord a) :
    ((liftLeft (b := b) s).map fun st => Equiv.swap st.1 st.2).prod =
      block ((s.map fun st => Equiv.swap st.1 st.2).prod) (1 : Perm b) := by
  induction s with
  | nil => simp [liftLeft, block_one_one]
  | cons st rest ih =>
    rw [liftLeft, List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change Equiv.swap (Fin.castAdd b st.1) (Fin.castAdd b st.2) *
        ((liftLeft (b := b) rest).map fun s => Equiv.swap s.1 s.2).prod = _
    rw [ih, ← block_swap_left st.1 st.2, ← block_mul, mul_one]

lemma liftRight_swap_prod {a b : ℕ} (s : AdjacentWord b) :
    ((liftRight (a := a) s).map fun st => Equiv.swap st.1 st.2).prod =
      block (1 : Perm a) ((s.map fun st => Equiv.swap st.1 st.2).prod) := by
  induction s with
  | nil => simp [liftRight, block_one_one]
  | cons st rest ih =>
    rw [liftRight, List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change Equiv.swap (Fin.natAdd a st.1) (Fin.natAdd a st.2) *
        ((liftRight (a := a) rest).map fun s => Equiv.swap s.1 s.2).prod = _
    rw [ih, ← block_swap_right st.1 st.2, ← block_mul, one_mul]

lemma liftLeft_adj {a b : ℕ} {s₁ : AdjacentWord a} (h1 : ∀ st ∈ s₁, st.2.val = st.1.val + 1) :
    ∀ st ∈ liftLeft (b := b) s₁, st.2.val = st.1.val + 1 := by
  intro st hst
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hst
  simpa using h1 p hp

lemma liftRight_adj {a b : ℕ} {s₂ : AdjacentWord b} (h2 : ∀ st ∈ s₂, st.2.val = st.1.val + 1) :
    ∀ st ∈ liftRight (a := a) s₂, st.2.val = st.1.val + 1 := by
  intro st hst
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hst
  have hp_adj := h2 p hp
  simp [hp_adj]; omega

lemma reducedExpression_liftAppend {a b : ℕ} {x₁ : Perm a} {x₂ : Perm b}
    {s₁ : AdjacentWord a} {s₂ : AdjacentWord b}
    (h1 : ReducedExpression x₁ s₁) (h2 : ReducedExpression x₂ s₂) :
    ReducedExpression (block x₁ x₂) (liftLeft s₁ ++ liftRight s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st hst
    rcases List.mem_append.mp hst with hl | hr
    · exact liftLeft_adj h1.1 st hl
    · exact liftRight_adj h2.1 st hr
  · rw [List.map_append, List.prod_append, liftLeft_swap_prod, liftRight_swap_prod,
        h1.2.1, h2.2.1, ← block_mul, mul_one, one_mul]
  · rw [List.length_append, liftLeft, liftRight, List.length_map, List.length_map,
        h1.2.2, h2.2.2]
    unfold block
    rw [inversionCount_block]

def joinWord {a b M : ℕ} (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) : Fin (a + b) → Fin M :=
  Fin.addCases w₁ w₂

@[simp] lemma joinWord_castAdd {a b M : ℕ} (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) (i : Fin a) :
    joinWord w₁ w₂ (Fin.castAdd b i) = w₁ i :=
  Fin.addCases_left i

@[simp] lemma joinWord_natAdd {a b M : ℕ} (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) (j : Fin b) :
    joinWord w₁ w₂ (Fin.natAdd a j) = w₂ j :=
  Fin.addCases_right j

def joinWordEquiv (a b M : ℕ) : ((Fin a → Fin M) × (Fin b → Fin M)) ≃ (Fin (a + b) → Fin M) where
  toFun p := joinWord p.1 p.2
  invFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv w := by
    funext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

@[simp] lemma joinWordEquiv_apply {a b M : ℕ} (p : (Fin a → Fin M) × (Fin b → Fin M)) :
    joinWordEquiv a b M p = joinWord p.1 p.2 := rfl

lemma joinWord_inj_iff {a b M : ℕ} {t₁ u₁ : Fin a → Fin M} {t₂ u₂ : Fin b → Fin M} :
    joinWord t₁ t₂ = joinWord u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by
  change joinWordEquiv a b M (t₁, t₂) = joinWordEquiv a b M (u₁, u₂) ↔ _
  rw [(joinWordEquiv a b M).injective.eq_iff, Prod.mk.injEq]

lemma joinWord_comp_swap_left {a b M : ℕ} (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) (i j : Fin a) :
    joinWord w₁ w₂ ∘ Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) =
      joinWord (w₁ ∘ Equiv.swap i j) w₂ := by
  funext k
  change joinWord w₁ w₂ ((Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j)) k) = _
  rw [← block_swap_left i j]
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective k <;> simp

lemma joinWord_comp_swap_right {a b M : ℕ} (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) (i j : Fin b) :
    joinWord w₁ w₂ ∘ Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) =
      joinWord w₁ (w₂ ∘ Equiv.swap i j) := by
  funext k
  change joinWord w₁ w₂ ((Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j)) k) = _
  rw [← block_swap_right i j]
  obtain ⟨x | y, rfl⟩ := finSumFinEquiv.surjective k <;> simp

lemma heckeStepM_liftLeft_apply {a b M : ℕ} (st : Fin a × Fin a)
    (t₁ u₁ : Fin a → Fin M) (t₂ u₂ : Fin b → Fin M) :
    heckeStepM M (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord t₁ t₂) (joinWord u₁ u₂) =
      if t₂ = u₂ then heckeStepM M st t₁ u₁ else 0 := by
  classical
  unfold heckeStepM
  dsimp only
  rw [joinWord_comp_swap_left]
  simp only [joinWord_castAdd, joinWord_inj_iff]
  by_cases ht₂ : t₂ = u₂
  · simp [ht₂]
  · simp [ht₂]

lemma heckeStepM_liftRight_apply {a b M : ℕ} (st : Fin b × Fin b)
    (t₁ u₁ : Fin a → Fin M) (t₂ u₂ : Fin b → Fin M) :
    heckeStepM M (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord t₁ t₂) (joinWord u₁ u₂) =
      if t₁ = u₁ then heckeStepM M st t₂ u₂ else 0 := by
  classical
  unfold heckeStepM
  dsimp only
  rw [joinWord_comp_swap_right]
  simp only [joinWord_natAdd, joinWord_inj_iff]
  by_cases ht₁ : t₁ = u₁
  · simp [ht₁]
  · simp [ht₁]

lemma heckeProdM_liftLeft_apply {a b M : ℕ} (s₁ : AdjacentWord a)
    (t₁ u₁ : Fin a → Fin M) (t₂ u₂ : Fin b → Fin M) :
    ((liftLeft (b := b) s₁).map (heckeStepM M)).prod (joinWord t₁ t₂) (joinWord u₁ u₂) =
      if t₂ = u₂ then (s₁.map (heckeStepM M)).prod t₁ u₁ else 0 := by
  classical
  induction s₁ generalizing t₁ t₂ with
  | nil =>
    simp only [liftLeft, List.map_nil, List.prod_nil, Matrix.one_apply, joinWord_inj_iff]
    by_cases ht₂ : t₂ = u₂ <;> simp [ht₂]
  | cons st rest ih =>
    rw [liftLeft, List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        Matrix.mul_apply, ← Equiv.sum_comp (joinWordEquiv a b M), Fintype.sum_prod_type]
    have hstep (m₁ : Fin a → Fin M) (m₂ : Fin b → Fin M) :
        heckeStepM M (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (m₁, m₂)) *
          (liftLeft rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (m₁, m₂)) (joinWord u₁ u₂) =
        (if t₂ = m₂ then heckeStepM M st t₁ m₁ else 0) *
          (if m₂ = u₂ then (rest.map (heckeStepM M)).prod m₁ u₁ else 0) := by
      change heckeStepM M (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord t₁ t₂) (joinWord m₁ m₂) *
          (liftLeft rest |>.map (heckeStepM M)).prod (joinWord m₁ m₂) (joinWord u₁ u₂) = _
      rw [heckeStepM_liftLeft_apply, ih]
    have hcongr : (∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
        heckeStepM M (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (x, y)) *
          (liftLeft rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (x, y)) (joinWord u₁ u₂)) =
        ∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
          (if t₂ = y then heckeStepM M st t₁ x else 0) *
            (if y = u₂ then (rest.map (heckeStepM M)).prod x u₁ else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hstep x y
    change (∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
        heckeStepM M (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (x, y)) *
          (liftLeft rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (x, y)) (joinWord u₁ u₂)) = _
    rw [hcongr]
    by_cases ht₂ : t₂ = u₂
    · subst ht₂
      rw [if_pos rfl, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro m₁ _
      rw [Finset.sum_eq_single t₂]
      · rw [if_pos rfl, if_pos rfl]
      · intro m₂ _ hm₂
        rw [if_neg (Ne.symm hm₂), zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · rw [if_neg ht₂]
      apply Finset.sum_eq_zero
      intro m₁ _
      apply Finset.sum_eq_zero
      intro m₂ _
      by_cases hm : t₂ = m₂
      · subst hm
        rw [if_pos rfl, if_neg ht₂, mul_zero]
      · rw [if_neg hm, zero_mul]

lemma heckeProdM_liftRight_apply {a b M : ℕ} (s₂ : AdjacentWord b)
    (t₁ u₁ : Fin a → Fin M) (t₂ u₂ : Fin b → Fin M) :
    ((liftRight (a := a) s₂).map (heckeStepM M)).prod (joinWord t₁ t₂) (joinWord u₁ u₂) =
      if t₁ = u₁ then (s₂.map (heckeStepM M)).prod t₂ u₂ else 0 := by
  classical
  induction s₂ generalizing t₁ t₂ with
  | nil =>
    simp only [liftRight, List.map_nil, List.prod_nil, Matrix.one_apply, joinWord_inj_iff]
    by_cases ht₁ : t₁ = u₁ <;> simp [ht₁]
  | cons st rest ih =>
    rw [liftRight, List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        Matrix.mul_apply, ← Equiv.sum_comp (joinWordEquiv a b M), Fintype.sum_prod_type]
    have hstep (m₁ : Fin a → Fin M) (m₂ : Fin b → Fin M) :
        heckeStepM M (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (m₁, m₂)) *
          (liftRight rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (m₁, m₂)) (joinWord u₁ u₂) =
        (if t₁ = m₁ then heckeStepM M st t₂ m₂ else 0) *
          (if m₁ = u₁ then (rest.map (heckeStepM M)).prod m₂ u₂ else 0) := by
      change heckeStepM M (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord t₁ t₂) (joinWord m₁ m₂) *
          (liftRight rest |>.map (heckeStepM M)).prod (joinWord m₁ m₂) (joinWord u₁ u₂) = _
      rw [heckeStepM_liftRight_apply, ih]
    have hcongr : (∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
        heckeStepM M (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (x, y)) *
          (liftRight rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (x, y)) (joinWord u₁ u₂)) =
        ∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
          (if t₁ = x then heckeStepM M st t₂ y else 0) *
            (if x = u₁ then (rest.map (heckeStepM M)).prod y u₂ else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hstep x y
    change (∑ x : Fin a → Fin M, ∑ y : Fin b → Fin M,
        heckeStepM M (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord t₁ t₂) (joinWordEquiv a b M (x, y)) *
          (liftRight rest |>.map (heckeStepM M)).prod (joinWordEquiv a b M (x, y)) (joinWord u₁ u₂)) = _
    rw [hcongr]
    by_cases ht₁ : t₁ = u₁
    · subst ht₁
      rw [if_pos rfl, Matrix.mul_apply]
      rw [Finset.sum_eq_single t₁]
      · apply Finset.sum_congr rfl
        intro m₂ _
        rw [if_pos rfl, if_pos rfl]
      · intro m₁ _ hm₁
        apply Finset.sum_eq_zero
        intro m₂ _
        rw [if_neg (Ne.symm hm₁), zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · rw [if_neg ht₁]
      apply Finset.sum_eq_zero
      intro m₁ _
      apply Finset.sum_eq_zero
      intro m₂ _
      by_cases hm : t₁ = m₁
      · subst hm
        rw [if_pos rfl, if_neg ht₁, mul_zero]
      · rw [if_neg hm, zero_mul]

lemma heckeProdM_liftAppend_apply {a b M : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b)
    (t₁ u₁ : Fin a → Fin M) (t₂ u₂ : Fin b → Fin M) :
    (((liftLeft s₁ ++ liftRight s₂).map (heckeStepM M)).prod) (joinWord t₁ t₂) (joinWord u₁ u₂) =
      (s₁.map (heckeStepM M)).prod t₁ u₁ * (s₂.map (heckeStepM M)).prod t₂ u₂ := by
  classical
  rw [List.map_append, List.prod_append, Matrix.mul_apply, ← Equiv.sum_comp (joinWordEquiv a b M)]
  simp only [joinWordEquiv_apply]
  rw [Finset.sum_eq_single (u₁, t₂)]
  · rw [heckeProdM_liftLeft_apply, heckeProdM_liftRight_apply, if_pos rfl, if_pos rfl]
  · rintro ⟨m₁, m₂⟩ _ hne
    dsimp only
    rw [heckeProdM_liftLeft_apply, heckeProdM_liftRight_apply]
    by_cases hm₂ : t₂ = m₂
    · have hm₁ : m₁ ≠ u₁ := fun e => hne (Prod.ext e hm₂.symm)
      simp [hm₂, hm₁]
    · simp [hm₂]
  · simp

lemma colorCnt_joinWord {a b M : ℕ} (i : Fin M) (w₁ : Fin a → Fin M) (w₂ : Fin b → Fin M) :
    colorCnt i (joinWord w₁ w₂) = colorCnt i w₁ + colorCnt i w₂ := by
  classical
  unfold colorCnt
  have h1 : (Finset.univ.filter fun k : Fin (a + b) => joinWord w₁ w₂ k = i).card =
      ∑ k : Fin (a + b), if joinWord w₁ w₂ k = i then 1 else 0 := by simp [Finset.sum_boole]
  have h2 : (Finset.univ.filter fun k : Fin a => w₁ k = i).card =
      ∑ k : Fin a, if w₁ k = i then 1 else 0 := by simp [Finset.sum_boole]
  have h3 : (Finset.univ.filter fun k : Fin b => w₂ k = i).card =
      ∑ k : Fin b, if w₂ k = i then 1 else 0 := by simp [Finset.sum_boole]
  rw [h1, h2, h3, Fin.sum_univ_add]
  simp

abbrev SplitMult {M : ℕ} (c : Fin M → ℕ) := ∀ i : Fin M, Fin (c i + 1)

lemma traceMult_liftAppend {a b M : ℕ} (c : Fin M → ℕ) (s₁ : AdjacentWord a) (s₂ : AdjacentWord b) :
    traceMult M c (liftLeft s₁ ++ liftRight s₂) =
      ∑ sp : SplitMult c,
        traceMult M (fun i => (sp i).val) s₁ * traceMult M (fun i => c i - (sp i).val) s₂ := by
  classical
  unfold traceMult
  dsimp only
  rw [← Equiv.sum_comp (joinWordEquiv a b M)]
  simp only [joinWordEquiv_apply]
  simp_rw [heckeProdM_liftAppend_apply]
  -- Rewrite RHS as double sum over sp and (w₁, w₂), then swap sums!
  have hrhs : (∑ sp : SplitMult c,
      (∑ w₁ : Fin a → Fin M, if HasMult (fun i => (sp i).val) w₁ then (s₁.map (heckeStepM M)).prod w₁ w₁ else 0) *
      (∑ w₂ : Fin b → Fin M, if HasMult (fun i => c i - (sp i).val) w₂ then (s₂.map (heckeStepM M)).prod w₂ w₂ else 0)) =
      ∑ p : (Fin a → Fin M) × (Fin b → Fin M),
        ∑ sp : SplitMult c,
          if HasMult (fun i => (sp i).val) p.1 ∧ HasMult (fun i => c i - (sp i).val) p.2 then
            (s₁.map (heckeStepM M)).prod p.1 p.1 * (s₂.map (heckeStepM M)).prod p.2 p.2
          else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro sp _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w₂ _
    dsimp only
    by_cases h1 : HasMult (fun i => (sp i).val) w₁ <;>
      by_cases h2 : HasMult (fun i => c i - (sp i).val) w₂ <;>
      simp [h1, h2]
  rw [hrhs]
  apply Finset.sum_congr rfl
  rintro ⟨w₁, w₂⟩ _
  dsimp only
  by_cases hcw : HasMult c (joinWord w₁ w₂)
  · rw [if_pos hcw]
    have hle : ∀ i : Fin M, colorCnt i w₁ ≤ c i := by
      intro i
      have hi : colorCnt i (joinWord w₁ w₂) = c i := hcw i
      rw [colorCnt_joinWord] at hi
      omega
    let sp₀ : SplitMult c := fun i => ⟨colorCnt i w₁, Nat.lt_succ_of_le (hle i)⟩
    rw [Finset.sum_eq_single sp₀]
    · rw [if_pos]
      refine ⟨fun i => rfl, fun i => ?_⟩
      have hi : colorCnt i (joinWord w₁ w₂) = c i := hcw i
      rw [colorCnt_joinWord] at hi
      change colorCnt i w₂ = c i - colorCnt i w₁
      omega
    · intro sp _ hne
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hne
      funext i
      exact Fin.ext (h1 i).symm
    · simp
  · rw [if_neg hcw]
    symm
    apply Finset.sum_eq_zero
    intro sp _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hcw
    intro i
    change colorCnt i (joinWord w₁ w₂) = c i
    rw [colorCnt_joinWord]
    have e1 : colorCnt i w₁ = (sp i).val := h1 i
    have e2 : colorCnt i w₂ = c i - (sp i).val := h2 i
    have hlt := (sp i).isLt
    omega

lemma hasMult_sum_eq {n M : ℕ} {c : Fin M → ℕ} {w : Fin n → Fin M} (hc : HasMult c w) :
    ∑ i : Fin M, c i = n := by
  classical
  have h1 : (∑ i : Fin M, c i) = ∑ i : Fin M, (Finset.univ.filter fun j : Fin n => w j = i).card := by
    apply Finset.sum_congr rfl
    intro i _; exact (hc i).symm
  rw [h1, ← Finset.card_biUnion]
  · have hu : (Finset.univ : Finset (Fin M)).biUnion
        (fun i => Finset.univ.filter fun j : Fin n => w j = i) = Finset.univ := by
      ext j; simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro j _ hx hy; exact hxy (hx.symm.trans hy)

lemma traceMult_eq_zero_of_sum_ne {n M : ℕ} (c : Fin M → ℕ) (steps : AdjacentWord n)
    (hne : ∑ i : Fin M, c i ≠ n) :
    traceMult M c steps = 0 := by
  classical
  unfold traceMult
  dsimp only
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with hw
  · exact (hne (hasMult_sum_eq hw)).elim
  · rfl



/-! ## Section 4B: Symmetric Polynomial Coproduct, Involution, and Dual Trace Functional -/

section SymmMonomial

lemma multiset_eq_sum_replicate_count {σ : Type*} [Fintype σ] [DecidableEq σ] (m : Multiset σ) :
    (∑ i : σ, Multiset.replicate (m.count i) i) = m := by
  ext x
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  simp

lemma multiset_map_prod_finset_sum {ι α M : Type*} [CommMonoid M]
    (s : Finset ι) (f : ι → Multiset α) (g : α → M) :
    ((∑ i ∈ s, f i).map g).prod = ∏ i ∈ s, ((f i).map g).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

lemma multiset_prod_map_X_eq_monomial {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (m : Multiset σ) :
    (m.map (MvPolynomial.X : σ → MvPolynomial σ R)).prod =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => m.count i) 1 := by
  conv_lhs => rw [← multiset_eq_sum_replicate_count m]
  rw [multiset_map_prod_finset_sum]
  have hterm (i : σ) :
      ((Multiset.replicate (m.count i) i).map (MvPolynomial.X : σ → MvPolynomial σ R)).prod =
        MvPolynomial.monomial (Finsupp.single i (m.count i)) (1 : R) := by
    rw [Multiset.map_replicate, Multiset.prod_replicate, MvPolynomial.X_pow_eq_monomial]
  simp_rw [hterm]
  rw [← MvPolynomial.monomial_sum_one]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : R)) ?_
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

noncomputable def symEquivFinsuppAntidiag (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) :
    Sym σ k ≃ (Finset.univ : Finset σ).finsuppAntidiag k where
  toFun s := ⟨Finsupp.equivFunOnFinite.symm fun i => s.1.count i, by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    change ∑ i : σ, s.1.count i = k
    have hm := congrArg Multiset.card (multiset_eq_sum_replicate_count s.1)
    simpa [Multiset.card_sum, s.2] using hm⟩
  invFun d := ⟨∑ i : σ, Multiset.replicate (d.1 i) i, by
    have hd := (Finset.mem_finsuppAntidiag.mp d.2).1
    simpa [Multiset.card_sum] using hd⟩
  left_inv s := by
    apply Subtype.ext
    simpa [Sym.val_eq_coe] using multiset_eq_sum_replicate_count s.1
  right_inv d := by
    apply Subtype.ext
    ext i
    change (∑ j : σ, Multiset.replicate (d.1 j) j).count i = d.1 i
    rw [Multiset.count_sum']
    simp [Multiset.count_replicate]

@[simp] lemma symEquivFinsuppAntidiag_coe (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) (s : Sym σ k) :
    (symEquivFinsuppAntidiag σ k s).1 = Finsupp.equivFunOnFinite.symm (fun i => s.1.count i) := rfl

lemma hsymm_eq_sum_finsuppAntidiag (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R] (k : ℕ) :
    MvPolynomial.hsymm σ R k =
      ∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag k, MvPolynomial.monomial d (1 : R) := by
  rw [MvPolynomial.hsymm, ← Finset.sum_coe_sort ((Finset.univ : Finset σ).finsuppAntidiag k)]
  refine Fintype.sum_equiv (symEquivFinsuppAntidiag σ k) _ _ fun s => ?_
  rw [symEquivFinsuppAntidiag_coe]
  exact multiset_prod_map_X_eq_monomial (R := R) s.1

lemma ofSym_parts_eq_filter_univ (σ : Type*) [Fintype σ] [DecidableEq σ] {k : ℕ} (s : Sym σ k) :
    (Nat.Partition.ofSym s).parts =
      ((Finset.univ : Finset σ).val.map fun i => s.1.count i).filter (· ≠ 0) := by
  unfold Nat.Partition.ofSym
  have hsub : s.1.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hdisj : Disjoint s.1.toFinset ((Finset.univ : Finset σ) \ s.1.toFinset) :=
    Finset.disjoint_sdiff
  have huniv : (Finset.univ : Finset σ) =
      s.1.toFinset.disjUnion ((Finset.univ : Finset σ) \ s.1.toFinset) hdisj := by
    ext x
    rw [Finset.mem_disjUnion, ← Finset.mem_union, Finset.union_sdiff_of_subset hsub]
  have hsplit : (Finset.univ : Finset σ).val =
      s.1.toFinset.val + ((Finset.univ : Finset σ) \ s.1.toFinset).val := by
    conv_lhs => rw [huniv]
    rfl
  change s.1.toFinset.val.map (fun i => s.1.count i) = _
  rw [hsplit, Multiset.map_add, Multiset.filter_add]
  have h1 : (s.1.toFinset.val.map fun i => s.1.count i).filter (· ≠ 0) =
      s.1.toFinset.val.map fun i => s.1.count i := by
    rw [Multiset.filter_eq_self]
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
    have hi' : i ∈ s.1 := Multiset.mem_toFinset.mp hi
    exact (Multiset.count_pos.mpr hi').ne'
  have h2 : (((Finset.univ : Finset σ) \ s.1.toFinset).val.map fun i => s.1.count i).filter (· ≠ 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hm
    have hni : i ∉ s.1 := Multiset.mem_toFinset.not.mp (Finset.mem_sdiff.mp hi).2
    have hc0 : Multiset.count i s.1 = 0 := Multiset.count_eq_zero_of_notMem hni
    rw [hc0]; exact not_not.mpr rfl
  rw [h1, h2, add_zero]

lemma msymm_eq_sum_finsuppAntidiag (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.msymm σ R μ =
      ∑ d ∈ ((Finset.univ : Finset σ).finsuppAntidiag n).filter
        (fun d : σ →₀ ℕ => ((Finset.univ : Finset σ).val.map ⇑d).filter (· ≠ 0) = μ.parts),
        MvPolynomial.monomial d (1 : R) := by
  rw [MvPolynomial.msymm,
      ← Finset.sum_coe_sort (((Finset.univ : Finset σ).finsuppAntidiag n).filter
        (fun d : σ →₀ ℕ => ((Finset.univ : Finset σ).val.map ⇑d).filter (· ≠ 0) = μ.parts))]
  have heq_pred (s : Sym σ n) :
      (Nat.Partition.ofSym s = μ) ↔
        (((Finset.univ : Finset σ).val.map ⇑(symEquivFinsuppAntidiag σ n s).1).filter (· ≠ 0) = μ.parts) := by
    rw [Nat.Partition.ext_iff, ofSym_parts_eq_filter_univ]
    simp [symEquivFinsuppAntidiag_coe]
  let e : {s : Sym σ n // Nat.Partition.ofSym s = μ} ≃
      {d : σ →₀ ℕ // d ∈ ((Finset.univ : Finset σ).finsuppAntidiag n).filter
        (fun d : σ →₀ ℕ => ((Finset.univ : Finset σ).val.map ⇑d).filter (· ≠ 0) = μ.parts)} :=
    { toFun := fun s => ⟨(symEquivFinsuppAntidiag σ n s.1).1, Finset.mem_filter.mpr
        ⟨(symEquivFinsuppAntidiag σ n s.1).2, (heq_pred s.1).mp s.2⟩⟩
      invFun := fun d => ⟨(symEquivFinsuppAntidiag σ n).symm ⟨d.1, (Finset.mem_filter.mp d.2).1⟩, by
        have hd2 := (Finset.mem_filter.mp d.2).2
        rw [heq_pred]
        simpa using hd2⟩
      left_inv := fun s => by
        dsimp only
        apply Subtype.ext
        exact (symEquivFinsuppAntidiag σ n).symm_apply_apply s.1
      right_inv := fun d => by
        dsimp only
        apply Subtype.ext
        have h := (symEquivFinsuppAntidiag σ n).apply_symm_apply ⟨d.1, (Finset.mem_filter.mp d.2).1⟩
        exact congrArg (fun x : (Finset.univ : Finset σ).finsuppAntidiag n => x.1) h }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  change (s.1.1.map MvPolynomial.X).prod = MvPolynomial.monomial (symEquivFinsuppAntidiag σ n s.1).1 1
  rw [symEquivFinsuppAntidiag_coe]
  exact multiset_prod_map_X_eq_monomial (R := R) s.1.1

-- Zeilberger involution for ∑_{i=0}^k (-1)^i * esymm i * hsymm (k - i) = 0 (1 ≤ k)
lemma sum_esymm_mul_hsymm_eq_zero (n k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin n) ℚ) ^ i *
        MvPolynomial.esymm (Fin n) ℚ i * MvPolynomial.hsymm (Fin n) ℚ (k - i) = 0 := by
  classical
  let U : Finset (Fin n) := Finset.univ
  let P : Finset (Finset (Fin n) × (Fin n →₀ ℕ)) :=
    (Finset.range (k + 1)).biUnion fun i => U.powersetCard i ×ˢ U.finsuppAntidiag (k - i)
  let wt (td : Finset (Fin n) × (Fin n →₀ ℕ)) : MvPolynomial (Fin n) ℚ :=
    (-1 : MvPolynomial (Fin n) ℚ) ^ td.1.card *
      MvPolynomial.monomial ((∑ x ∈ td.1, Finsupp.single x 1) + td.2) 1
  have hsum_eq : (∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin n) ℚ) ^ i *
        MvPolynomial.esymm (Fin n) ℚ i * MvPolynomial.hsymm (Fin n) ℚ (k - i)) =
      ∑ td ∈ P, wt td := by
    dsimp only [P]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [MvPolynomial.esymm_eq_sum_monomial, hsymm_eq_sum_finsuppAntidiag,
          mul_assoc, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      rintro ⟨t, d⟩ htd
      have ht : t ∈ U.powersetCard i := (Finset.mem_product.mp htd).1
      have hcard : t.card = i := (Finset.mem_powersetCard.mp ht).2
      dsimp only [wt]
      rw [hcard, MvPolynomial.monomial_mul, mul_one]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨t, d⟩ h1 h2
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1).2
      exact hij (hc1.symm.trans hc2)
  rw [hsum_eq]
  have hmem_P (td : Finset (Fin n) × (Fin n →₀ ℕ)) :
      td ∈ P ↔ td.1.card + (∑ x : Fin n, td.2 x) = k := by
    dsimp only [P, U]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard_univ, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    constructor
    · rintro ⟨i, hi, rfl, hd⟩
      change ∑ x : Fin n, td.2 x = k - td.1.card at hd
      omega
    · intro hsum
      refine ⟨td.1.card, by omega, rfl, ?_⟩
      change ∑ x : Fin n, td.2 x = k - td.1.card
      omega
  have hsupp_ne {td : Finset (Fin n) × (Fin n →₀ ℕ)} (htd : td ∈ P) :
      (td.1 ∪ td.2.support).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    rcases hemp with ⟨ht0, hd0⟩
    rw [Finsupp.support_eq_empty] at hd0
    have hs := (hmem_P td).mp htd
    simp [ht0, hd0] at hs
    omega
  let inv (td : Finset (Fin n) × (Fin n →₀ ℕ)) : Finset (Fin n) × (Fin n →₀ ℕ) :=
    if h : (td.1 ∪ td.2.support).Nonempty then
      let x₀ := (td.1 ∪ td.2.support).min' h
      if x₀ ∈ td.1 then (td.1.erase x₀, td.2 + Finsupp.single x₀ 1)
      else (insert x₀ td.1, td.2 - Finsupp.single x₀ 1)
    else td
  have hinv_eq {td : Finset (Fin n) × (Fin n →₀ ℕ)} (hne : (td.1 ∪ td.2.support).Nonempty) :
      inv td = if (td.1 ∪ td.2.support).min' hne ∈ td.1 then
        (td.1.erase ((td.1 ∪ td.2.support).min' hne),
          td.2 + Finsupp.single ((td.1 ∪ td.2.support).min' hne) 1)
      else
        (insert ((td.1 ∪ td.2.support).min' hne) td.1,
          td.2 - Finsupp.single ((td.1 ∪ td.2.support).min' hne) 1) := by
    dsimp only [inv]; rw [dif_pos hne]
  have hunion_inv {td : Finset (Fin n) × (Fin n →₀ ℕ)} (htd : td ∈ P) :
      (inv td).1 ∪ (inv td).2.support = td.1 ∪ td.2.support := by
    have hne := hsupp_ne htd
    rw [hinv_eq hne]
    set x₀ := (td.1 ∪ td.2.support).min' hne
    have hx₀_mem : x₀ ∈ td.1 ∪ td.2.support := Finset.min'_mem _ hne
    by_cases hx : x₀ ∈ td.1
    · rw [if_pos hx]
      ext y
      simp only [Finset.mem_union, Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_apply]
      by_cases hy : x₀ = y
      · subst hy; simp [hx]
      · simp [hy, Ne.symm hy]
    · rw [if_neg hx]
      have hx_supp : x₀ ∈ td.2.support := (Finset.mem_union.mp hx₀_mem).resolve_left hx
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        Finsupp.single_apply]
      by_cases hy : x₀ = y
      · subst hy; simp [Finsupp.mem_support_iff.mp hx_supp]
      · simp [hy, Ne.symm hy]
  refine Finset.sum_involution (fun td _ => inv td) ?_ ?_ ?_ ?_
  · -- wt td + wt (inv td) = 0
    intro td htd
    have hne := hsupp_ne htd
    rw [hinv_eq hne]
    set x₀ := (td.1 ∪ td.2.support).min' hne
    have hx₀_mem : x₀ ∈ td.1 ∪ td.2.support := Finset.min'_mem _ hne
    by_cases hx : x₀ ∈ td.1
    · rw [if_pos hx]
      dsimp only [wt]
      have hexp : (∑ x ∈ td.1.erase x₀, Finsupp.single x (1 : ℕ)) + (td.2 + Finsupp.single x₀ 1) =
          (∑ x ∈ td.1, Finsupp.single x 1) + td.2 := by
        rw [← add_assoc, add_right_comm _ td.2, Finset.sum_erase_add _ _ hx]
      have hcard : td.1.card = (td.1.erase x₀).card + 1 := (Finset.card_erase_add_one hx).symm
      rw [hexp, hcard, pow_succ]
      ring
    · rw [if_neg hx]
      dsimp only [wt]
      have hx_supp : x₀ ∈ td.2.support := (Finset.mem_union.mp hx₀_mem).resolve_left hx
      have hge1 : 1 ≤ td.2 x₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx_supp)
      have hexp : (∑ x ∈ insert x₀ td.1, Finsupp.single x (1 : ℕ)) + (td.2 - Finsupp.single x₀ 1) =
          (∑ x ∈ td.1, Finsupp.single x 1) + td.2 := by
        rw [Finset.sum_insert hx]
        ext y
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hy : x₀ = y
        · subst hy; simp; omega
        · simp [hy]
      have hcard : (insert x₀ td.1).card = td.1.card + 1 := Finset.card_insert_of_notMem hx
      rw [hexp, hcard, pow_succ]
      ring
  · -- inv td ≠ td
    intro td htd _
    have hne := hsupp_ne htd
    rw [hinv_eq hne]
    set x₀ := (td.1 ∪ td.2.support).min' hne
    by_cases hx : x₀ ∈ td.1
    · rw [if_pos hx]
      intro he
      have h1 : td.1.erase x₀ = td.1 := congrArg Prod.fst he
      have hmem : x₀ ∈ td.1.erase x₀ := by rw [h1]; exact hx
      exact (Finset.mem_erase.mp hmem).1 rfl
    · rw [if_neg hx]
      intro he
      have h1 : insert x₀ td.1 = td.1 := congrArg Prod.fst he
      have hmem : x₀ ∈ td.1 := by rw [← h1]; exact Finset.mem_insert_self x₀ td.1
      exact hx hmem
  · -- inv td ∈ P
    intro td htd
    have hne := hsupp_ne htd
    have hsum := (hmem_P td).mp htd
    rw [hmem_P, hinv_eq hne]
    set x₀ := (td.1 ∪ td.2.support).min' hne
    have hx₀_mem : x₀ ∈ td.1 ∪ td.2.support := Finset.min'_mem _ hne
    by_cases hx : x₀ ∈ td.1
    · rw [if_pos hx]
      dsimp only
      have hc : (td.1.erase x₀).card + 1 = td.1.card := Finset.card_erase_add_one hx
      have hs : (∑ x : Fin n, ((td.2 + Finsupp.single x₀ 1 : Fin n →₀ ℕ) x)) = (∑ x : Fin n, td.2 x) + 1 := by
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      omega
    · rw [if_neg hx]
      dsimp only
      have hx_supp : x₀ ∈ td.2.support := (Finset.mem_union.mp hx₀_mem).resolve_left hx
      have hge1 : 1 ≤ td.2 x₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx_supp)
      have hc : (insert x₀ td.1).card = td.1.card + 1 := Finset.card_insert_of_notMem hx
      have hs : (∑ x : Fin n, ((td.2 - Finsupp.single x₀ 1 : Fin n →₀ ℕ) x)) + 1 = ∑ x : Fin n, td.2 x := by
        have hpt : ∀ x : Fin n, ((td.2 - Finsupp.single x₀ 1 : Fin n →₀ ℕ) x) +
            ((Finsupp.single x₀ (1 : ℕ) : Fin n →₀ ℕ) x) = td.2 x := by
          intro x
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hx0 : x₀ = x
          · subst hx0; simp; omega
          · simp [hx0]
        have hsum_pt := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun x _ => hpt x)
        rw [Finset.sum_add_distrib] at hsum_pt
        simpa [Finsupp.single_apply] using hsum_pt
      omega
  · -- inv (inv td) = td
    intro td htd
    have hne := hsupp_ne htd
    have hun := hunion_inv htd
    have hne' : ((inv td).1 ∪ (inv td).2.support).Nonempty := hun.symm ▸ hne
    have hmin_eq : ((inv td).1 ∪ (inv td).2.support).min' hne' = (td.1 ∪ td.2.support).min' hne := by
      congr 1
    rw [hinv_eq hne', hmin_eq, hinv_eq hne]
    set x₀ := (td.1 ∪ td.2.support).min' hne
    have hx₀_mem : x₀ ∈ td.1 ∪ td.2.support := Finset.min'_mem _ hne
    by_cases hx : x₀ ∈ td.1
    · simp only [hx, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        Finset.insert_erase hx]
      ext y
      · rfl
      · simp [Finsupp.single_apply]
    · have hx_supp : x₀ ∈ td.2.support := (Finset.mem_union.mp hx₀_mem).resolve_left hx
      have hge1 : 1 ≤ td.2 x₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx_supp)
      simp only [hx, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hx]
      ext y
      · rfl
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hy : x₀ = y
        · subst hy; simp; omega
        · simp [hy]

end SymmMonomial


section CoprodAndDual

noncomputable def expL {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) : Fin a →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d (Sum.inl i)

noncomputable def expR {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) : Fin b →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (Sum.inr j)

noncomputable def expJoin {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) : (Fin a ⊕ Fin b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim d₁ d₂)

@[simp] lemma expL_apply {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) (i : Fin a) :
    expL d i = d (Sum.inl i) := by simp [expL]

@[simp] lemma expR_apply {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) (j : Fin b) :
    expR d j = d (Sum.inr j) := by simp [expR]

@[simp] lemma expJoin_inl {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) (i : Fin a) :
    expJoin d₁ d₂ (Sum.inl i) = d₁ i := by simp [expJoin]

@[simp] lemma expJoin_inr {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) (j : Fin b) :
    expJoin d₁ d₂ (Sum.inr j) = d₂ j := by simp [expJoin]

@[simp] lemma expL_expJoin {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) :
    expL (expJoin d₁ d₂) = d₁ := by ext i; simp

@[simp] lemma expR_expJoin {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) :
    expR (expJoin d₁ d₂) = d₂ := by ext j; simp

@[simp] lemma expJoin_expL_expR {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) :
    expJoin (expL d) (expR d) = d := by
  ext x
  rcases x with i | j <;> simp

lemma sum_univ_sum_exp {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) :
    (∑ x : Fin a ⊕ Fin b, d x) = (∑ i : Fin a, expL d i) + (∑ j : Fin b, expR d j) := by
  rw [Fintype.sum_sum_type]
  simp

lemma mapDomain_inl_add_inr {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) :
    d₁.mapDomain (Sum.inl : Fin a → Fin a ⊕ Fin b) +
      d₂.mapDomain (Sum.inr : Fin b → Fin a ⊕ Fin b) = expJoin d₁ d₂ := by
  ext x
  rcases x with i | j
  · simp only [Finsupp.add_apply, expJoin_inl]
    rw [Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; cases hy), add_zero]
  · simp only [Finsupp.add_apply, expJoin_inr]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; cases hy),
        Finsupp.mapDomain_apply Sum.inr_injective, zero_add]

lemma rename_inl_monomial_mul_inr {a b : ℕ} (d₁ : Fin a →₀ ℕ) (d₂ : Fin b →₀ ℕ) (c₁ c₂ : ℚ) :
    MvPolynomial.rename (Sum.inl : Fin a → Fin a ⊕ Fin b) (MvPolynomial.monomial d₁ c₁) *
      MvPolynomial.rename (Sum.inr : Fin b → Fin a ⊕ Fin b) (MvPolynomial.monomial d₂ c₂) =
      MvPolynomial.monomial (expJoin d₁ d₂) (c₁ * c₂) := by
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul, mapDomain_inl_add_inr]

lemma multiset_map_sum_univ {a b : ℕ} (d : (Fin a ⊕ Fin b) →₀ ℕ) :
    (Finset.univ : Finset (Fin a ⊕ Fin b)).val.map ⇑d =
      (Finset.univ : Finset (Fin a)).val.map ⇑(expL d) +
        (Finset.univ : Finset (Fin b)).val.map ⇑(expR d) := by
  let L : Finset (Fin a ⊕ Fin b) := (Finset.univ : Finset (Fin a)).map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (Fin a ⊕ Fin b) := (Finset.univ : Finset (Fin b)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxL
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hxR
    cases hj
  have huniv : (Finset.univ : Finset (Fin a ⊕ Fin b)) = L.disjUnion R hdisj := by
    ext x; rcases x with i | j <;> simp [L, R]
  have hsplit : (Finset.univ : Finset (Fin a ⊕ Fin b)).val = L.val + R.val := by
    rw [huniv]; rfl
  rw [hsplit, Multiset.map_add]
  congr 1
  · simp [L, Finset.map_val, Multiset.map_map, Function.comp_def]
  · simp [R, Finset.map_val, Multiset.map_map, Function.comp_def]

lemma hsymm_coprod (a b k : ℕ) :
    MvPolynomial.hsymm (Fin a ⊕ Fin b) ℚ k =
      ∑ r : Fin (k + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ r.val) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (k - r.val)) := by
  classical
  have hrng : (∑ r : Fin (k + 1),
      MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ r.val) *
        MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (k - r.val))) =
      ∑ r ∈ Finset.range (k + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ r) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (k - r)) :=
    Fin.sum_univ_eq_sum_range
      (fun r => MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ r) *
        MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (k - r))) (k + 1)
  rw [hsymm_eq_sum_finsuppAntidiag, hrng]
  let S := (Finset.univ : Finset (Fin a ⊕ Fin b)).finsuppAntidiag k
  have hmaps : ∀ d ∈ S, (∑ i : Fin a, expL d i) ∈ Finset.range (k + 1) := by
    intro d hd
    have hsum : ∑ x : Fin a ⊕ Fin b, d x = k := (Finset.mem_finsuppAntidiag.mp hd).1
    rw [sum_univ_sum_exp] at hsum
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [hsymm_eq_sum_finsuppAntidiag, hsymm_eq_sum_finsuppAntidiag,
      map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, rename_inl_monomial_mul_inr, mul_one]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => expJoin p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
    have hs1 : ∑ i : Fin a, d₁ i = r := (Finset.mem_finsuppAntidiag.mp hd₁).1
    have hs2 : ∑ j : Fin b, d₂ j = k - r := (Finset.mem_finsuppAntidiag.mp hd₂).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · change ∑ x : Fin a ⊕ Fin b, expJoin d₁ d₂ x = k
      rw [sum_univ_sum_exp, expL_expJoin, expR_expJoin, hs1, hs2]
      omega
    · simp [hs1]
  · rintro ⟨d₁, d₂⟩ _ ⟨e₁, e₂⟩ _ he
    have h1 : d₁ = e₁ := by simpa using congrArg expL he
    have h2 : d₂ = e₂ := by simpa using congrArg expR he
    exact Prod.ext h1 h2
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdS, hdr⟩
    have hsum : ∑ x : Fin a ⊕ Fin b, d x = k := (Finset.mem_finsuppAntidiag.mp hdS).1
    rw [sum_univ_sum_exp, hdr] at hsum
    refine ⟨(expL d, expR d), Finset.mem_product.mpr ⟨?_, ?_⟩, expJoin_expL_expR d⟩
    · exact Finset.mem_finsuppAntidiag.mpr ⟨hdr, Finset.subset_univ _⟩
    · refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
      change ∑ j : Fin b, expR d j = k - r
      omega
  · rintro ⟨d₁, d₂⟩ _; rfl

-- Involution ω and extraction φ_H on symmetric polynomials over ℚ

noncomputable def hsymmAlgHom (n : ℕ) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial.symmetricSubalgebra (Fin n) ℚ :=
  MvPolynomial.aeval (fun i : Fin n =>
    ⟨MvPolynomial.hsymm (Fin n) ℚ (i.val + 1), MvPolynomial.hsymm_isSymmetric (Fin n) ℚ (i.val + 1)⟩)

lemma hsymmAlgHom_apply (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    (hsymmAlgHom n p).val = MvPolynomial.aeval (R := ℚ) (fun i : Fin n => MvPolynomial.hsymm (Fin n) ℚ (i.val + 1)) p :=
  (Subalgebra.mvPolynomial_aeval_coe _ _ _).symm

noncomputable def omegaVec (n : ℕ) : ℕ → ℕ → MvPolynomial (Fin n) ℚ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
      if j = k + 1 then
        ∑ i ∈ Finset.range (k + 1),
          (-1 : MvPolynomial (Fin n) ℚ) ^ (k - i) *
            (if h : k - i < n then MvPolynomial.X ⟨k - i, h⟩ else 0) *
            omegaVec n k i
      else
        omegaVec n k j

noncomputable def omegaSeq (n m : ℕ) : MvPolynomial (Fin n) ℚ :=
  omegaVec n m m

lemma omegaVec_eq_omegaSeq (n : ℕ) :
    ∀ (m j : ℕ), j ≤ m → omegaVec n m j = omegaSeq n j := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rfl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk
      rfl
    · rw [omegaVec, if_neg hjk]
      exact ih j (by omega)

lemma omegaSeq_zero (n : ℕ) : omegaSeq n 0 = 1 := rfl

lemma omegaSeq_succ (n k : ℕ) :
    omegaSeq n (k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin n) ℚ) ^ (k - j) *
          (if h : k - j < n then MvPolynomial.X ⟨k - j, h⟩ else 0) *
          omegaSeq n j := by
  conv_lhs => rw [omegaSeq, omegaVec, if_pos rfl]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [omegaVec_eq_omegaSeq n k j hle]

lemma esymm_eq_zero_of_gt (n m : ℕ) (hgt : n < m) :
    MvPolynomial.esymm (Fin n) ℚ m = 0 := by
  unfold MvPolynomial.esymm
  have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hgt)
  simp [hemp]

lemma esymmAlgHom_omegaSeq (n m : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℚ n (omegaSeq n m)).val = MvPolynomial.hsymm (Fin n) ℚ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [omegaSeq_zero, map_one, Subalgebra.coe_one, MvPolynomial.hsymm_zero]
    | succ k =>
      rw [omegaSeq_succ, MvPolynomial.esymmAlgHom_apply, map_sum]
      trans (∑ j ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin n) ℚ) ^ (k - j) *
          MvPolynomial.esymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.hsymm (Fin n) ℚ j)
      · apply Finset.sum_congr rfl
        intro j hj
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        have hj_ih : (MvPolynomial.aeval (R := ℚ) fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i.val + 1))
            (omegaSeq n j) = MvPolynomial.hsymm (Fin n) ℚ j := by
          rw [← MvPolynomial.esymmAlgHom_apply]
          exact ih j hj_lt
        rw [map_mul, map_mul, map_pow, map_neg, map_one, hj_ih]
        congr 1
        congr 1
        by_cases hlt : k - j < n
        · rw [dif_pos hlt, MvPolynomial.aeval_X]
          congr 1; simp only; omega
        · rw [dif_neg hlt, map_zero, esymm_eq_zero_of_gt n (k + 1 - j) (by omega)]
      · have hnewton := sum_esymm_mul_hsymm_eq_zero n (k + 1) (by omega)
        rw [Finset.sum_range_succ' _ (k + 1)] at hnewton
        simp only [pow_zero, MvPolynomial.esymm_zero, Nat.sub_zero, one_mul] at hnewton
        have hrefl : (∑ i ∈ Finset.range (k + 1),
            (-1 : MvPolynomial (Fin n) ℚ) ^ (i + 1) *
              MvPolynomial.esymm (Fin n) ℚ (i + 1) * MvPolynomial.hsymm (Fin n) ℚ (k + 1 - (i + 1))) =
            -(∑ j ∈ Finset.range (k + 1),
              (-1 : MvPolynomial (Fin n) ℚ) ^ (k - j) *
                MvPolynomial.esymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.hsymm (Fin n) ℚ j) := by
          rw [← Finset.sum_range_reflect _ (k + 1), ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : k + 1 - 1 - j + 1 = k + 1 - j := by omega
          simp only [hsub1]
          rw [show k + 1 - (k + 1 - j) = j by omega]
          have hpow1 : (-1 : MvPolynomial (Fin n) ℚ) ^ (k + 1 - j) = -((-1) ^ (k - j)) := by
            rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
            ring
          rw [hpow1]
          ring
        rw [hrefl] at hnewton
        exact neg_add_eq_zero.mp hnewton

lemma hsymmAlgHom_omegaSeq_of_le (n m : ℕ) (hm : m ≤ n) :
    (hsymmAlgHom n (omegaSeq n m)).val = MvPolynomial.esymm (Fin n) ℚ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [omegaSeq_zero, map_one, Subalgebra.coe_one, MvPolynomial.esymm_zero]
    | succ k =>
      rw [omegaSeq_succ, hsymmAlgHom_apply, map_sum]
      trans (∑ j ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin n) ℚ) ^ (k - j) *
          MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.esymm (Fin n) ℚ j)
      · apply Finset.sum_congr rfl
        intro j hj
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj
        have hlt_n : k - j < n := by omega
        have hj_ih : (MvPolynomial.aeval (R := ℚ) fun i : Fin n => MvPolynomial.hsymm (Fin n) ℚ (i.val + 1))
            (omegaSeq n j) = MvPolynomial.esymm (Fin n) ℚ j := by
          rw [← hsymmAlgHom_apply]
          exact ih j hj_lt (by omega)
        rw [dif_pos hlt_n, map_mul, map_mul, map_pow, map_neg, map_one,
            MvPolynomial.aeval_X, hj_ih]
        congr 2; congr 1; simp only; omega
      · have hnewton := sum_esymm_mul_hsymm_eq_zero n (k + 1) (by omega)
        rw [Finset.sum_range_succ _ (k + 1)] at hnewton
        simp only [Nat.sub_self, MvPolynomial.hsymm_zero, mul_one] at hnewton
        have hmul := congrArg (fun x => (-1 : MvPolynomial (Fin n) ℚ) ^ k * x) hnewton
        simp only [mul_add, Finset.mul_sum, mul_zero] at hmul
        have hsum_sign : (∑ j ∈ Finset.range (k + 1),
            (-1 : MvPolynomial (Fin n) ℚ) ^ k *
              ((-1) ^ j * MvPolynomial.esymm (Fin n) ℚ j * MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j))) =
            ∑ j ∈ Finset.range (k + 1),
              (-1 : MvPolynomial (Fin n) ℚ) ^ (k - j) *
                MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.esymm (Fin n) ℚ j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : (-1 : MvPolynomial (Fin n) ℚ) ^ k * (-1) ^ j = (-1) ^ (k - j) := by
            rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]
            norm_num
          calc (-1 : MvPolynomial (Fin n) ℚ) ^ k *
                ((-1) ^ j * MvPolynomial.esymm (Fin n) ℚ j * MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j))
              = ((-1) ^ k * (-1) ^ j) * MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.esymm (Fin n) ℚ j := by ring
            _ = (-1) ^ (k - j) * MvPolynomial.hsymm (Fin n) ℚ (k + 1 - j) * MvPolynomial.esymm (Fin n) ℚ j := by rw [hpow]
        have hlast_sign : (-1 : MvPolynomial (Fin n) ℚ) ^ k * ((-1) ^ (k + 1) * MvPolynomial.esymm (Fin n) ℚ (k + 1)) =
            -MvPolynomial.esymm (Fin n) ℚ (k + 1) := by
          have hpow : (-1 : MvPolynomial (Fin n) ℚ) ^ k * (-1) ^ (k + 1) = -1 := by
            rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
            norm_num
          calc (-1 : MvPolynomial (Fin n) ℚ) ^ k * ((-1) ^ (k + 1) * MvPolynomial.esymm (Fin n) ℚ (k + 1))
              = ((-1) ^ k * (-1) ^ (k + 1)) * MvPolynomial.esymm (Fin n) ℚ (k + 1) := by ring
            _ = -MvPolynomial.esymm (Fin n) ℚ (k + 1) := by rw [hpow]; ring
        rw [hsum_sign, hlast_sign] at hmul
        exact add_neg_eq_zero.mp hmul

noncomputable def omegaAlgHom (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun i : Fin n => omegaSeq n (i.val + 1))

lemma esymmAlgHom_comp_omegaAlgHom (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℚ n).comp (omegaAlgHom n) = hsymmAlgHom n := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, omegaAlgHom, MvPolynomial.aeval_X, esymmAlgHom_omegaSeq]
  simp [hsymmAlgHom]

lemma hsymmAlgHom_comp_omegaAlgHom (n : ℕ) :
    (hsymmAlgHom n).comp (omegaAlgHom n) = MvPolynomial.esymmAlgHom (Fin n) ℚ n := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, omegaAlgHom, MvPolynomial.aeval_X,
    hsymmAlgHom_omegaSeq_of_le n (i.val + 1) i.isLt]
  simp [MvPolynomial.esymmAlgHom]

lemma omegaAlgHom_involutive (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    omegaAlgHom n (omegaAlgHom n p) = p := by
  apply MvPolynomial.esymmAlgHom_fin_injective ℚ (le_rfl : n ≤ n)
  have h1 := AlgHom.congr_fun (esymmAlgHom_comp_omegaAlgHom n) (omegaAlgHom n p)
  have h2 := AlgHom.congr_fun (hsymmAlgHom_comp_omegaAlgHom n) p
  simpa using h1.trans h2

noncomputable def phiH (n : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  (omegaAlgHom n).comp (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm.toAlgHom

lemma phiH_hsymmAlgHom (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    phiH n (hsymmAlgHom n p) = p := by
  unfold phiH
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have h1 : hsymmAlgHom n p =
      MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n) (omegaAlgHom n p) := by
    rw [MvPolynomial.esymmAlgEquiv_apply]
    exact (AlgHom.congr_fun (esymmAlgHom_comp_omegaAlgHom n) p).symm
  rw [h1, AlgEquiv.symm_apply_apply, omegaAlgHom_involutive]

noncomputable def partExp {n : ℕ} (μ : Nat.Partition n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => μ.parts.count (i.val + 1)

@[simp] lemma partExp_apply {n : ℕ} (μ : Nat.Partition n) (i : Fin n) :
    partExp μ i = μ.parts.count (i.val + 1) := by simp [partExp]

lemma count_parts_eq_zero_of_out {n : ℕ} (μ : Nat.Partition n) {m : ℕ} (hm : m = 0 ∨ n < m) :
    μ.parts.count m = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro hmem
  rcases hm with rfl | hgt
  · exact (μ.parts_pos hmem).ne' rfl
  · exact hgt.not_ge (Nat.Partition.le_of_mem_parts hmem)

lemma partExp_injective {n : ℕ} : Function.Injective (partExp (n := n)) := by
  intro μ ν h
  rw [Nat.Partition.ext_iff, Multiset.ext]
  intro m
  by_cases hm0 : m = 0
  · rw [count_parts_eq_zero_of_out μ (Or.inl hm0), count_parts_eq_zero_of_out ν (Or.inl hm0)]
  · by_cases hmn : n < m
    · rw [count_parts_eq_zero_of_out μ (Or.inr hmn), count_parts_eq_zero_of_out ν (Or.inr hmn)]
    · have hi := congrArg (fun d => d ⟨m - 1, by omega⟩) h
      simp only [partExp_apply] at hi
      rwa [show m - 1 + 1 = m by omega] at hi

lemma partition_parts_eq_sum_fin {n : ℕ} (μ : Nat.Partition n) :
    μ.parts = ∑ i : Fin n, Multiset.replicate (μ.parts.count (i.val + 1)) (i.val + 1) := by
  ext m
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hm0 : m = 0
  · subst hm0
    rw [count_parts_eq_zero_of_out μ (Or.inl rfl)]
    symm; apply Finset.sum_eq_zero; intro i _; simp
  · by_cases hmn : n < m
    · rw [count_parts_eq_zero_of_out μ (Or.inr hmn)]
      symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
    · symm
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · simp [show m - 1 + 1 = m by omega]
      · intro i _ hne
        rw [if_neg]
        intro heq
        apply hne
        exact Fin.ext (by dsimp; omega)
      · simp

lemma hsymmPart_isSymmetric (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (μ : Nat.Partition n) :
    MvPolynomial.IsSymmetric (MvPolynomial.hsymmPart σ R μ) := by
  unfold MvPolynomial.hsymmPart
  induction μ.parts using Multiset.induction_on with
  | empty => simp [MvPolynomial.IsSymmetric.one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (MvPolynomial.hsymm_isSymmetric σ R a).mul ih

lemma hsymmPart_mem_symm (n : ℕ) (μ : Nat.Partition n) :
    MvPolynomial.hsymmPart (Fin n) ℚ μ ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℚ :=
  (MvPolynomial.mem_symmetricSubalgebra _).mpr (hsymmPart_isSymmetric (Fin n) ℚ μ)

lemma hsymmAlgHom_monomial_partExp {n : ℕ} (μ : Nat.Partition n) :
    hsymmAlgHom n (MvPolynomial.monomial (partExp μ) 1) =
      ⟨MvPolynomial.hsymmPart (Fin n) ℚ μ, hsymmPart_mem_symm n μ⟩ := by
  apply Subtype.ext
  change (hsymmAlgHom n (MvPolynomial.monomial (partExp μ) 1)).val = MvPolynomial.hsymmPart (Fin n) ℚ μ
  rw [hsymmAlgHom_apply, MvPolynomial.aeval_monomial, map_one, one_mul]
  have hprod : ((partExp μ).prod fun i k => MvPolynomial.hsymm (Fin n) ℚ (i.val + 1) ^ k) =
      ∏ i : Fin n, MvPolynomial.hsymm (Fin n) ℚ (i.val + 1) ^ (partExp μ i) :=
    Finsupp.prod_fintype (partExp μ) (fun i k => MvPolynomial.hsymm (Fin n) ℚ (i.val + 1) ^ k)
      (fun _ => pow_zero _)
  rw [hprod]
  simp only [partExp_apply]
  unfold MvPolynomial.hsymmPart
  conv_rhs => rw [partition_parts_eq_sum_fin μ]
  rw [multiset_map_prod_finset_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Multiset.map_replicate, Multiset.prod_replicate]

lemma phiH_hsymmPart {n : ℕ} (μ : Nat.Partition n) :
    phiH n ⟨MvPolynomial.hsymmPart (Fin n) ℚ μ, hsymmPart_mem_symm n μ⟩ =
      MvPolynomial.monomial (partExp μ) 1 := by
  rw [← hsymmAlgHom_monomial_partExp μ, phiH_hsymmAlgHom]

-- Homogeneous projection, symmetrization, and traceFull functional

lemma degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ i : σ, d i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)

lemma hsymm_isHomogeneous (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) :
    (MvPolynomial.hsymm σ ℚ k).IsHomogeneous k := by
  rw [hsymm_eq_sum_finsuppAntidiag, ← MvPolynomial.mem_homogeneousSubmodule]
  apply Submodule.sum_mem
  intro d hd
  rw [MvPolynomial.mem_homogeneousSubmodule]
  apply MvPolynomial.isHomogeneous_monomial
  rw [degree_eq_sum_univ]
  exact (Finset.mem_finsuppAntidiag.mp hd).1

lemma prod_hsymm_isHomogeneous {n M : ℕ} (d : Fin M → ℕ) :
    (∏ i : Fin M, MvPolynomial.hsymm (Fin n) ℚ (d i)).IsHomogeneous (∑ i : Fin M, d i) := by
  classical
  have h : ∀ s : Finset (Fin M),
      (∏ i ∈ s, MvPolynomial.hsymm (Fin n) ℚ (d i)).IsHomogeneous (∑ i ∈ s, d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) ℚ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hsymm_isHomogeneous (Fin n) (d a)).mul ih
  exact h Finset.univ

lemma hsymmPart_isHomogeneous {n : ℕ} (μ : Nat.Partition n) :
    (MvPolynomial.hsymmPart (Fin n) ℚ μ).IsHomogeneous n := by
  have hm : ∀ s : Multiset ℕ, ((s.map (MvPolynomial.hsymm (Fin n) ℚ)).prod).IsHomogeneous s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) ℚ
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      exact (hsymm_isHomogeneous (Fin n) a).mul ih
  simpa [MvPolynomial.hsymmPart, μ.parts_sum] using hm μ.parts

noncomputable def symmetrize (n : ℕ) :
    MvPolynomial (Fin n) ℚ →ₗ[ℚ] MvPolynomial.symmetricSubalgebra (Fin n) ℚ where
  toFun p := ⟨((Fintype.card (Perm n) : ℚ)⁻¹) • ∑ σ : Perm n, MvPolynomial.rename σ p, by
    intro τ
    rw [AlgHom.map_smul_of_tower, map_sum]
    congr 1
    simp_rw [MvPolynomial.rename_rename]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Perm n => MvPolynomial.rename σ p)⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [map_add, Finset.sum_add_distrib, smul_add, Subalgebra.coe_add]
  map_smul' r p := by
    apply Subtype.ext
    simp only [AlgHom.map_smul_of_tower, ← Finset.smul_sum, smul_comm ((Fintype.card (Perm n) : ℚ)⁻¹) r,
      RingHom.id_apply, SetLike.val_smul]

lemma symmetrize_of_isSymmetric {n : ℕ} {p : MvPolynomial (Fin n) ℚ} (hp : p.IsSymmetric) :
    symmetrize n p = ⟨p, (MvPolynomial.mem_symmetricSubalgebra _).mpr hp⟩ := by
  apply Subtype.ext
  dsimp only [symmetrize, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ σ : Perm n, MvPolynomial.rename σ p) = (Fintype.card (Perm n) : ℚ) • p := by
    simp_rw [hp _]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
  have hcard_ne : (Fintype.card (Perm n) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  rw [hsum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

noncomputable def polyToRat : Polynomial ℤ →+* Polynomial ℚ :=
  Polynomial.mapRingHom (Int.castRingHom ℚ)

lemma polyToRat_injective : Function.Injective polyToRat :=
  Polynomial.map_injective _ Int.cast_injective

lemma polyToRat_C (z : ℤ) : polyToRat (Polynomial.C z) = Polynomial.C (z : ℚ) := by
  simp [polyToRat]

noncomputable def traceSymm (n : ℕ) (steps : AdjacentWord n) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun f := ∑ μ : Nat.Partition n,
    Polynomial.C (MvPolynomial.coeff (partExp μ) (phiH n f)) * polyToRat (inducedTrivialTrace μ steps)
  map_add' f g := by
    simp only [map_add, MvPolynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [AlgHom.map_smul_of_tower, MvPolynomial.coeff_smul, smul_eq_mul, map_mul,
      RingHom.id_apply, Polynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

noncomputable def traceFull (n : ℕ) (steps : AdjacentWord n) :
    MvPolynomial (Fin n) ℚ →ₗ[ℚ] Polynomial ℚ :=
  (traceSymm n steps).comp ((symmetrize n).comp (MvPolynomial.homogeneousComponent n))

lemma traceFull_hsymmPart {n : ℕ} (steps : AdjacentWord n) (ν : Nat.Partition n) :
    traceFull n steps (MvPolynomial.hsymmPart (Fin n) ℚ ν) =
      polyToRat (inducedTrivialTrace ν steps) := by
  unfold traceFull
  simp only [LinearMap.comp_apply]
  rw [MvPolynomial.homogeneousComponent_eq_self (hsymmPart_isHomogeneous ν),
      symmetrize_of_isSymmetric (hsymmPart_isSymmetric (Fin n) ℚ ν)]
  unfold traceSymm
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [phiH_hsymmPart ν, Finset.sum_eq_single ν]
  · simp [MvPolynomial.coeff_monomial]
  · intro μ _ hne
    have hpe : partExp ν ≠ partExp μ := fun he => hne (partExp_injective he).symm
    simp [MvPolynomial.coeff_monomial, hpe]
  · simp

lemma prod_hsymm_eq_hsymmPart_ofSums {n M : ℕ} (d : Fin M → ℕ) (hd : ∑ i : Fin M, d i = n) :
    (∏ i : Fin M, MvPolynomial.hsymm (Fin n) ℚ (d i)) =
      MvPolynomial.hsymmPart (Fin n) ℚ
        (Nat.Partition.ofSums n (Multiset.ofList (List.ofFn d)) (by simp [List.sum_ofFn, hd])) := by
  unfold MvPolynomial.hsymmPart
  rw [Nat.Partition.ofSums_parts]
  let m : Multiset ℕ := Multiset.ofList (List.ofFn d)
  have hm_prod : (m.map (MvPolynomial.hsymm (Fin n) ℚ)).prod =
      ∏ i : Fin M, MvPolynomial.hsymm (Fin n) ℚ (d i) := by
    simp [m, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [← hm_prod]
  conv_lhs => rw [← Multiset.filter_add_not (· = 0) m]
  rw [Multiset.map_add, Multiset.prod_add]
  have h0 : ((Multiset.filter (· = 0) m).map (MvPolynomial.hsymm (Fin n) ℚ)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
    have hx0 : x = 0 := (Multiset.mem_filter.mp hx).2
    subst hx0
    exact MvPolynomial.hsymm_zero (Fin n) ℚ
  rw [h0, one_mul]

lemma traceFull_prod_hsymm {n M : ℕ} (d : Fin M → ℕ) (steps : AdjacentWord n)
    (hadj : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceFull n steps (∏ i : Fin M, MvPolynomial.hsymm (Fin n) ℚ (d i)) =
      polyToRat (traceMult M d steps) := by
  by_cases hd : ∑ i : Fin M, d i = n
  · rw [prod_hsymm_eq_hsymmPart_ofSums d hd, traceFull_hsymmPart,
        traceMult_eq_inducedTrivialTrace_ofSums d hd steps hadj]
  · have hhom0 : MvPolynomial.homogeneousComponent n (∏ i : Fin M, MvPolynomial.hsymm (Fin n) ℚ (d i)) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (prod_hsymm_isHomogeneous d), if_neg (Ne.symm hd)]
    unfold traceFull
    simp only [LinearMap.comp_apply, hhom0, map_zero,
      traceMult_eq_zero_of_sum_ne d steps hd]

lemma traceFull_monomial_eq_zero_of_ne {n : ℕ} (steps : AdjacentWord n) (d : Fin n →₀ ℕ)
    (hne : ∑ i : Fin n, d i ≠ n) :
    traceFull n steps (MvPolynomial.monomial d 1) = 0 := by
  have hdeg : d.degree ≠ n := by rwa [degree_eq_sum_univ]
  have hhom0 : MvPolynomial.homogeneousComponent n (MvPolynomial.monomial d (1 : ℚ)) = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial 1 rfl),
        if_neg hdeg.symm]
  unfold traceFull
  simp only [LinearMap.comp_apply, hhom0, map_zero]

lemma map_msymm_int_rat (σ : Type*) [Fintype σ] [DecidableEq σ] {n : ℕ} (shape : Nat.Partition n) :
    MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.msymm σ ℤ shape) =
      MvPolynomial.msymm σ ℚ shape := by
  simp [MvPolynomial.msymm, ← Multiset.prod_hom']

lemma map_hsymmPart_int_rat (σ : Type*) [Fintype σ] [DecidableEq σ] {n : ℕ} (part : Nat.Partition n) :
    MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.hsymmPart σ ℤ part) =
      MvPolynomial.hsymmPart σ ℚ part := by
  simp [MvPolynomial.hsymmPart, ← Multiset.prod_hom', MvPolynomial.map_hsymm]

lemma msymm_eq_weights_hsymmPart_rat (σ : Type*) [Fintype σ] [DecidableEq σ]
    {n : ℕ} (hcard : Fintype.card σ = n) {shape : Nat.Partition n} {weights : Nat.Partition n →₀ ℤ}
    (hw : MonomialWeights shape weights) :
    MvPolynomial.msymm σ ℚ shape =
      weights.sum fun part c => MvPolynomial.C (c : ℚ) * MvPolynomial.hsymmPart σ ℚ part := by
  let e : Fin n ≃ σ := (Fintype.equivFinOfCardEq hcard).symm
  have hZ := (monomial_weights_iff_h_basis shape weights).mp hw n
  have hQ := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hZ
  unfold Finsupp.sum at hQ ⊢
  rw [map_msymm_int_rat, map_sum] at hQ
  have hren := congrArg (MvPolynomial.rename e) hQ
  rw [MvPolynomial.rename_msymm, map_sum] at hren
  rw [hren]
  apply Finset.sum_congr rfl
  intro part _
  dsimp only
  rw [map_mul, MvPolynomial.map_C, Int.coe_castRingHom, map_hsymmPart_int_rat, map_mul, MvPolynomial.rename_C]
  congr 1
  unfold MvPolynomial.hsymmPart
  induction part.parts using Multiset.induction_on with
  | empty => simp
  | cons k s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, MvPolynomial.rename_hsymm, ih]

lemma traceFull_msymm {n : ℕ} (steps : AdjacentWord n) {shape : Nat.Partition n}
    {weights : Nat.Partition n →₀ ℤ} (hw : MonomialWeights shape weights) :
    traceFull n steps (MvPolynomial.msymm (Fin n) ℚ shape) =
      polyToRat (weights.sum fun part c => Polynomial.C c * inducedTrivialTrace part steps) := by
  rw [msymm_eq_weights_hsymmPart_rat (Fin n) (Fintype.card_fin n) hw]
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro part _
  dsimp only
  rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      traceFull_hsymmPart, map_mul, polyToRat_C]

-- Bilinear evaluation evalBi on MvPolynomial (Fin a ⊕ Fin b) ℚ

noncomputable def evalBi {a b : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b) :
    MvPolynomial (Fin a ⊕ Fin b) ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun p := ∑ d ∈ p.support,
    Polynomial.C (MvPolynomial.coeff d p) *
      traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
      traceFull b s₂ (MvPolynomial.monomial (expR d) 1)
  map_add' p q := by
    classical
    let S := p.support ∪ q.support
    have hp : (∑ d ∈ p.support, Polynomial.C (MvPolynomial.coeff d p) *
        traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR d) 1)) =
        ∑ d ∈ S, Polynomial.C (MvPolynomial.coeff d p) *
          traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
          traceFull b s₂ (MvPolynomial.monomial (expR d) 1) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro d _ hd; simp [MvPolynomial.notMem_support_iff.mp hd]
    have hq : (∑ d ∈ q.support, Polynomial.C (MvPolynomial.coeff d q) *
        traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR d) 1)) =
        ∑ d ∈ S, Polynomial.C (MvPolynomial.coeff d q) *
          traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
          traceFull b s₂ (MvPolynomial.monomial (expR d) 1) := by
      apply Finset.sum_subset Finset.subset_union_right
      intro d _ hd; simp [MvPolynomial.notMem_support_iff.mp hd]
    have hpq : (∑ d ∈ (p + q).support, Polynomial.C (MvPolynomial.coeff d (p + q)) *
        traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR d) 1)) =
        ∑ d ∈ S, Polynomial.C (MvPolynomial.coeff d (p + q)) *
          traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
          traceFull b s₂ (MvPolynomial.monomial (expR d) 1) := by
      apply Finset.sum_subset MvPolynomial.support_add
      intro d _ hd; simp [MvPolynomial.notMem_support_iff.mp hd]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [MvPolynomial.coeff_add, map_add]
    ring
  map_smul' r p := by
    classical
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Finset.mul_sum]
    have hrp : (∑ d ∈ (r • p).support, Polynomial.C (MvPolynomial.coeff d (r • p)) *
        traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR d) 1)) =
        ∑ d ∈ p.support, Polynomial.C (MvPolynomial.coeff d (r • p)) *
          traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
          traceFull b s₂ (MvPolynomial.monomial (expR d) 1) := by
      apply Finset.sum_subset MvPolynomial.support_smul
      intro d _ hd; simp [MvPolynomial.notMem_support_iff.mp hd]
    rw [hrp]
    apply Finset.sum_congr rfl
    intro d _
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]
    ring

lemma evalBi_monomial {a b : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b)
    (d : (Fin a ⊕ Fin b) →₀ ℕ) (c : ℚ) :
    evalBi s₁ s₂ (MvPolynomial.monomial d c) =
      Polynomial.C c *
        traceFull a s₁ (MvPolynomial.monomial (expL d) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR d) 1) := by
  classical
  unfold evalBi
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : (∑ e ∈ (MvPolynomial.monomial d c).support,
      Polynomial.C (MvPolynomial.coeff e (MvPolynomial.monomial d c)) *
        traceFull a s₁ (MvPolynomial.monomial (expL e) 1) *
        traceFull b s₂ (MvPolynomial.monomial (expR e) 1)) =
      ∑ e ∈ ({d} : Finset ((Fin a ⊕ Fin b) →₀ ℕ)),
        Polynomial.C (MvPolynomial.coeff e (MvPolynomial.monomial d c)) *
          traceFull a s₁ (MvPolynomial.monomial (expL e) 1) *
          traceFull b s₂ (MvPolynomial.monomial (expR e) 1) := by
    apply Finset.sum_subset MvPolynomial.support_monomial_subset
    intro e _ he
    simp [MvPolynomial.notMem_support_iff.mp he]
  rw [hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma evalBi_inl_mul_inr {a b : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b)
    (f : MvPolynomial (Fin a) ℚ) (g : MvPolynomial (Fin b) ℚ) :
    evalBi s₁ s₂ (MvPolynomial.rename Sum.inl f * MvPolynomial.rename Sum.inr g) =
      traceFull a s₁ f * traceFull b s₂ g := by
  induction f using MvPolynomial.induction_on' with
  | monomial d₁ c₁ =>
    induction g using MvPolynomial.induction_on' with
    | monomial d₂ c₂ =>
      rw [rename_inl_monomial_mul_inr, evalBi_monomial, expL_expJoin, expR_expJoin]
      have hm1 : MvPolynomial.monomial d₁ c₁ = c₁ • MvPolynomial.monomial d₁ (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hm2 : MvPolynomial.monomial d₂ c₂ = c₂ • MvPolynomial.monomial d₂ (1 : ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm1, hm2, LinearMap.map_smul, LinearMap.map_smul,
          Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul]
      ring
    | add g₁ g₂ ih1 ih2 =>
      simp only [map_add, mul_add, ih1, ih2]
  | add f₁ f₂ ih1 ih2 =>
    simp only [map_add, add_mul, ih1, ih2]

lemma hsymmPart_eq_prod_shapeVec (σ : Type*) [Fintype σ] [DecidableEq σ] {N : ℕ}
    (part : Nat.Partition N) :
    MvPolynomial.hsymmPart σ ℚ part =
      ∏ i : Fin N, MvPolynomial.hsymm σ ℚ (((part.parts.sort (· ≥ ·))[i.val]?.getD 0)) := by
  unfold MvPolynomial.hsymmPart
  let L := part.parts.sort (· ≥ ·)
  have hL_len : L.length ≤ N := by
    simpa [L, Multiset.length_sort] using part_card_le_sum part
  have hofFn : List.ofFn (fun i : Fin N => L[i.val]?.getD 0) =
      L ++ List.replicate (N - L.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases hiL : i < L.length
      · rw [List.getElem_append_left hiL, List.getElem?_eq_getElem hiL, Option.getD_some]
      · rw [List.getElem_append_right (not_lt.mp hiL), List.getElem_replicate,
            List.getElem?_eq_none (not_lt.mp hiL), Option.getD_none]
  have hprod : (∏ i : Fin N, MvPolynomial.hsymm σ ℚ (L[i.val]?.getD 0)) =
      ((List.ofFn (fun i : Fin N => L[i.val]?.getD 0)).map (MvPolynomial.hsymm σ ℚ)).prod := by
    simp [List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [hprod, hofFn, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      MvPolynomial.hsymm_zero, one_pow, mul_one]
  have hm : (L : Multiset ℕ) = part.parts := Multiset.sort_eq _ _
  rw [← hm]
  simp

lemma evalBi_hsymmPart {a b : ℕ} {s₁ : AdjacentWord a} {s₂ : AdjacentWord b}
    (hadj1 : ∀ st ∈ s₁, st.2.val = st.1.val + 1)
    (hadj2 : ∀ st ∈ s₂, st.2.val = st.1.val + 1)
    (part : Nat.Partition (a + b)) :
    evalBi s₁ s₂ (MvPolynomial.hsymmPart (Fin a ⊕ Fin b) ℚ part) =
      polyToRat (inducedTrivialTrace part (liftLeft s₁ ++ liftRight s₂)) := by
  classical
  let c : Fin (a + b) → ℕ := fun i => (part.parts.sort (· ≥ ·))[i.val]?.getD 0
  rw [hsymmPart_eq_prod_shapeVec (Fin a ⊕ Fin b) part]
  change evalBi s₁ s₂ (∏ i : Fin (a + b), MvPolynomial.hsymm (Fin a ⊕ Fin b) ℚ (c i)) = _
  simp_rw [hsymm_coprod a b]
  rw [Fintype.prod_sum]
  change evalBi s₁ s₂ (∑ sp : SplitMult c, ∏ i : Fin (a + b),
      MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ (sp i).val) *
        MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (c i - (sp i).val))) = _
  rw [map_sum]
  have hsum : (∑ sp : SplitMult c, evalBi s₁ s₂ (∏ i : Fin (a + b),
      MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℚ (sp i).val) *
        MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℚ (c i - (sp i).val)))) =
      ∑ sp : SplitMult c,
        polyToRat (traceMult (a + b) (fun i => (sp i).val) s₁) *
          polyToRat (traceMult (a + b) (fun i => c i - (sp i).val) s₂) := by
    apply Finset.sum_congr rfl
    intro sp _
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, evalBi_inl_mul_inr,
        traceFull_prod_hsymm _ s₁ hadj1, traceFull_prod_hsymm _ s₂ hadj2]
  rw [hsum]
  simp_rw [← map_mul]
  rw [← map_sum, ← traceMult_liftAppend c s₁ s₂, traceMult_eq_inducedTrivialTrace_self part]

lemma evalBi_msymm_lhs {a b : ℕ} {s₁ : AdjacentWord a} {s₂ : AdjacentWord b}
    (hadj1 : ∀ st ∈ s₁, st.2.val = st.1.val + 1)
    (hadj2 : ∀ st ∈ s₂, st.2.val = st.1.val + 1)
    {shape : Nat.Partition (a + b)} {weights : Nat.Partition (a + b) →₀ ℤ}
    (hw : MonomialWeights shape weights) :
    evalBi s₁ s₂ (MvPolynomial.msymm (Fin a ⊕ Fin b) ℚ shape) =
      polyToRat (weights.sum fun part c =>
        Polynomial.C c * inducedTrivialTrace part (liftLeft s₁ ++ liftRight s₂)) := by
  have hcard : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  rw [msymm_eq_weights_hsymmPart_rat (Fin a ⊕ Fin b) hcard hw]
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro part _
  dsimp only
  rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      evalBi_hsymmPart hadj1 hadj2 part, map_mul, polyToRat_C]

lemma msymm_bihomog_sum (a b : ℕ) (shape : Nat.Partition (a + b)) :
    (∑ d ∈ (((Finset.univ : Finset (Fin a ⊕ Fin b)).finsuppAntidiag (a + b)).filter
        (fun d : (Fin a ⊕ Fin b) →₀ ℕ =>
          ((Finset.univ : Finset (Fin a ⊕ Fin b)).val.map ⇑d).filter (· ≠ 0) = shape.parts)).filter
        (fun d : (Fin a ⊕ Fin b) →₀ ℕ => ∑ i : Fin a, expL d i = a),
        MvPolynomial.monomial d (1 : ℚ)) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          MvPolynomial.rename Sum.inl (MvPolynomial.msymm (Fin a) ℚ pair.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.msymm (Fin b) ℚ pair.2)
        else 0 := by
  classical
  let Sa := (Finset.univ : Finset (Fin a)).finsuppAntidiag a
  let Sb := (Finset.univ : Finset (Fin b)).finsuppAntidiag b
  let partsA (d₁ : Fin a →₀ ℕ) : Multiset ℕ := ((Finset.univ : Finset (Fin a)).val.map ⇑d₁).filter (· ≠ 0)
  let partsB (d₂ : Fin b →₀ ℕ) : Multiset ℕ := ((Finset.univ : Finset (Fin b)).val.map ⇑d₂).filter (· ≠ 0)
  have hrhs : (∑ pair : Nat.Partition a × Nat.Partition b,
      if pair.1.parts + pair.2.parts = shape.parts then
        MvPolynomial.rename Sum.inl (MvPolynomial.msymm (Fin a) ℚ pair.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.msymm (Fin b) ℚ pair.2)
      else 0) =
      ∑ p ∈ (Sa ×ˢ Sb).filter (fun p => partsA p.1 + partsB p.2 = shape.parts),
        MvPolynomial.monomial (expJoin p.1 p.2) (1 : ℚ) := by
    have hprod_expand (pair : Nat.Partition a × Nat.Partition b) :
        MvPolynomial.rename (Sum.inl : Fin a → Fin a ⊕ Fin b) (MvPolynomial.msymm (Fin a) ℚ pair.1) *
          MvPolynomial.rename (Sum.inr : Fin b → Fin a ⊕ Fin b) (MvPolynomial.msymm (Fin b) ℚ pair.2) =
          ∑ p ∈ Sa ×ˢ Sb,
            if partsA p.1 = pair.1.parts ∧ partsB p.2 = pair.2.parts then
              MvPolynomial.monomial (expJoin p.1 p.2) (1 : ℚ)
            else 0 := by
      rw [msymm_eq_sum_finsuppAntidiag, msymm_eq_sum_finsuppAntidiag,
          map_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, rename_inl_monomial_mul_inr, mul_one]
      rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨d₁, d₂⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      dsimp only [Sa, Sb, partsA, partsB]
      tauto
    simp_rw [hprod_expand]
    have hite (pair : Nat.Partition a × Nat.Partition b) :
        (if pair.1.parts + pair.2.parts = shape.parts then
          ∑ p ∈ Sa ×ˢ Sb,
            (if partsA p.1 = pair.1.parts ∧ partsB p.2 = pair.2.parts then
              MvPolynomial.monomial (expJoin p.1 p.2) (1 : ℚ) else 0)
        else (0 : MvPolynomial (Fin a ⊕ Fin b) ℚ)) =
        ∑ p ∈ Sa ×ˢ Sb,
          if pair.1.parts + pair.2.parts = shape.parts ∧
              partsA p.1 = pair.1.parts ∧ partsB p.2 = pair.2.parts then
            MvPolynomial.monomial (expJoin p.1 p.2) (1 : ℚ)
          else 0 := by
      by_cases hc : pair.1.parts + pair.2.parts = shape.parts <;> simp [hc]
    simp_rw [hite]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
    have hs1 : ((Finset.univ : Finset (Fin a)).val.map ⇑d₁).sum = a :=
      (Finset.mem_finsuppAntidiag.mp hd₁).1
    have hs2 : ((Finset.univ : Finset (Fin b)).val.map ⇑d₂).sum = b :=
      (Finset.mem_finsuppAntidiag.mp hd₂).1
    let μ₀ : Nat.Partition a := Nat.Partition.ofSums a _ hs1
    let ν₀ : Nat.Partition b := Nat.Partition.ofSums b _ hs2
    rw [Finset.sum_eq_single (μ₀, ν₀)]
    · dsimp only
      simp only [μ₀, ν₀, Nat.Partition.ofSums_parts]
      have hp1 : ((Finset.univ : Finset (Fin a)).val.map ⇑d₁).filter (· ≠ 0) = partsA d₁ := rfl
      have hp2 : ((Finset.univ : Finset (Fin b)).val.map ⇑d₂).filter (· ≠ 0) = partsB d₂ := rfl
      rw [hp1, hp2]
      by_cases hc : partsA d₁ + partsB d₂ = shape.parts <;> simp [hc]
    · rintro ⟨μ, ν⟩ _ hne
      rw [if_neg]
      rintro ⟨_, h1, h2⟩
      apply hne
      exact Prod.ext (Nat.Partition.ext h1.symm) (Nat.Partition.ext h2.symm)
    · simp
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun p _ => expJoin p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hparts⟩
    rcases Finset.mem_product.mp hprod with ⟨hd₁, hd₂⟩
    have hs1 : ∑ i : Fin a, d₁ i = a := (Finset.mem_finsuppAntidiag.mp hd₁).1
    have hs2 : ∑ j : Fin b, d₂ j = b := (Finset.mem_finsuppAntidiag.mp hd₂).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩, ?_⟩
    · change ∑ x : Fin a ⊕ Fin b, expJoin d₁ d₂ x = a + b
      rw [sum_univ_sum_exp, expL_expJoin, expR_expJoin, hs1, hs2]
    · rw [multiset_map_sum_univ, Multiset.filter_add, expL_expJoin, expR_expJoin]
      exact hparts
    · simp [hs1]
  · rintro ⟨d₁, d₂⟩ _ ⟨e₁, e₂⟩ _ he
    exact Prod.ext (by simpa using congrArg expL he) (by simpa using congrArg expR he)
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd1, hdegL⟩
    rcases Finset.mem_filter.mp hd1 with ⟨hdS, hparts⟩
    have hsum : ∑ x : Fin a ⊕ Fin b, d x = a + b := (Finset.mem_finsuppAntidiag.mp hdS).1
    rw [sum_univ_sum_exp, hdegL] at hsum
    have hdegR : ∑ j : Fin b, expR d j = b := by omega
    refine ⟨(expL d, expR d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, expJoin_expL_expR d⟩
    · exact Finset.mem_finsuppAntidiag.mpr ⟨hdegL, Finset.subset_univ _⟩
    · exact Finset.mem_finsuppAntidiag.mpr ⟨hdegR, Finset.subset_univ _⟩
    · dsimp only [partsA, partsB]
      rw [← Multiset.filter_add, ← multiset_map_sum_univ]
      exact hparts
  · rintro ⟨d₁, d₂⟩ _; rfl

lemma evalBi_msymm_rhs {a b : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b)
    (shape : Nat.Partition (a + b)) :
    evalBi s₁ s₂ (MvPolynomial.msymm (Fin a ⊕ Fin b) ℚ shape) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          traceFull a s₁ (MvPolynomial.msymm (Fin a) ℚ pair.1) *
            traceFull b s₂ (MvPolynomial.msymm (Fin b) ℚ pair.2)
        else 0 := by
  classical
  let S : Finset ((Fin a ⊕ Fin b) →₀ ℕ) :=
    ((Finset.univ : Finset (Fin a ⊕ Fin b)).finsuppAntidiag (a + b)).filter
      (fun d : (Fin a ⊕ Fin b) →₀ ℕ =>
        ((Finset.univ : Finset (Fin a ⊕ Fin b)).val.map ⇑d).filter (· ≠ 0) = shape.parts)
  have hfilter : evalBi s₁ s₂ (MvPolynomial.msymm (Fin a ⊕ Fin b) ℚ shape) =
      evalBi s₁ s₂ (∑ d ∈ S.filter (fun d : (Fin a ⊕ Fin b) →₀ ℕ => ∑ i : Fin a, expL d i = a),
        MvPolynomial.monomial d 1) := by
    rw [msymm_eq_sum_finsuppAntidiag, map_sum, map_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ S)
    intro d hdS hnot
    have hne : ∑ i : Fin a, expL d i ≠ a := fun ha => hnot (Finset.mem_filter.mpr ⟨hdS, ha⟩)
    rw [evalBi_monomial, traceFull_monomial_eq_zero_of_ne s₁ (expL d) hne]
    simp
  rw [hfilter, msymm_bihomog_sum, map_sum]
  apply Finset.sum_congr rfl
  intro pair _
  by_cases hp : pair.1.parts + pair.2.parts = shape.parts
  · rw [if_pos hp, if_pos hp, evalBi_inl_mul_inr]
  · rw [if_neg hp, if_neg hp, map_zero]

lemma inducedTrivialTrace_eq_of_reducedExpression {n : ℕ} (part : Nat.Partition n)
    {w : Perm n} {s₁ s₂ : AdjacentWord n}
    (h1 : ReducedExpression w s₁) (h2 : ReducedExpression w s₂) :
    inducedTrivialTrace part s₁ = inducedTrivialTrace part s₂ := by
  classical
  unfold inducedTrivialTrace
  have hfn : (@heckeStep n) = heckeStepM n := rfl
  dsimp only
  simp_rw [hfn, heckeProdM_eq_of_reducedExpression h1 h2]

end CoprodAndDual

end Arxiv2605H3

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H3 := by
  classical
  dsimp only [OMA.R_arxiv_2605_20131_R1.H3]
  intro F hF a b ha hb u v shape
  change F (a + b) shape (Arxiv2605H3.block u v) = _
  obtain ⟨Ra, Ka, word_a, hRa, hKa, hred_a, hw_a_all⟩ := hF a
  obtain ⟨Rb, Kb, word_b, hRb, hKb, hred_b, hw_b_all⟩ := hF b
  obtain ⟨Rab, Kab, word_ab, hRab, hKab, hred_ab, hw_ab_all⟩ := hF (a + b)
  choose weights_a hweights_a hFa_eval using hw_a_all
  choose weights_b hweights_b hFb_eval using hw_b_all
  obtain ⟨weights_ab, hweights_ab, hFab_eval⟩ := hw_ab_all shape
  rw [hFab_eval (Arxiv2605H3.block u v)]
  unfold OMA.S_arxiv_2605_20131.monomialEvaluation
  let img : Finset (OMA.S_arxiv_2605_20131.Perm (a + b)) :=
    (Finset.univ : Finset (OMA.S_arxiv_2605_20131.Perm a × OMA.S_arxiv_2605_20131.Perm b)).image
      (fun p => Arxiv2605H3.block p.1 p.2)
  have hsub : (∑ z : OMA.S_arxiv_2605_20131.Perm (a + b),
      Kab z (Arxiv2605H3.block u v) *
        weights_ab.sum (fun part c => Polynomial.C c *
          OMA.S_arxiv_2605_20131.inducedTrivialTrace part (word_ab z))) =
      ∑ z ∈ img, Kab z (Arxiv2605H3.block u v) *
        weights_ab.sum (fun part c => Polynomial.C c *
          OMA.S_arxiv_2605_20131.inducedTrivialTrace part (word_ab z)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hznot
    by_cases hzv : OMA.S_arxiv_2605_20131.BruhatLE z (Arxiv2605H3.block u v)
    · obtain ⟨z₁, z₂, rfl⟩ := Arxiv2605H3.exists_block_of_bruhatLE ha hb hzv
      exact (hznot (Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_univ _, rfl⟩)).elim
    · rw [hKab.2.1 _ _ hzv, zero_mul]
  rw [hsub, Finset.sum_image (by
    rintro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _ he
    obtain ⟨rfl, rfl⟩ := Arxiv2605H3.block_injective he; rfl)]
  have htrace_split (x₁ : OMA.S_arxiv_2605_20131.Perm a) (x₂ : OMA.S_arxiv_2605_20131.Perm b) :
      weights_ab.sum (fun part c => Polynomial.C c *
        OMA.S_arxiv_2605_20131.inducedTrivialTrace part (word_ab (Arxiv2605H3.block x₁ x₂))) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (weights_a pair.1).sum (fun p₁ c₁ => Polynomial.C c₁ *
            OMA.S_arxiv_2605_20131.inducedTrivialTrace p₁ (word_a x₁)) *
          (weights_b pair.2).sum (fun p₂ c₂ => Polynomial.C c₂ *
            OMA.S_arxiv_2605_20131.inducedTrivialTrace p₂ (word_b x₂))
        else 0 := by
    have hred_blk := Arxiv2605H3.reducedExpression_liftAppend (hred_a x₁) (hred_b x₂)
    have hword_eq : weights_ab.sum (fun part c => Polynomial.C c *
          OMA.S_arxiv_2605_20131.inducedTrivialTrace part (word_ab (Arxiv2605H3.block x₁ x₂))) =
        weights_ab.sum (fun part c => Polynomial.C c *
          OMA.S_arxiv_2605_20131.inducedTrivialTrace part
            (Arxiv2605H3.liftLeft (word_a x₁) ++ Arxiv2605H3.liftRight (word_b x₂))) := by
      unfold Finsupp.sum
      apply Finset.sum_congr rfl
      intro part _
      dsimp only
      rw [Arxiv2605H3.inducedTrivialTrace_eq_of_reducedExpression part
        (hred_ab (Arxiv2605H3.block x₁ x₂)) hred_blk]
    rw [hword_eq]
    apply Arxiv2605H3.polyToRat_injective
    rw [← Arxiv2605H3.evalBi_msymm_lhs (hred_a x₁).1 (hred_b x₂).1 hweights_ab,
        Arxiv2605H3.evalBi_msymm_rhs, map_sum]
    apply Finset.sum_congr rfl
    intro pair _
    by_cases hp : pair.1.parts + pair.2.parts = shape.parts
    · rw [if_pos hp, if_pos hp, map_mul,
          Arxiv2605H3.traceFull_msymm (word_a x₁) (hweights_a pair.1),
          Arxiv2605H3.traceFull_msymm (word_b x₂) (hweights_b pair.2)]
    · rw [if_neg hp, if_neg hp, map_zero]
  have hterm_eq : (∑ p : OMA.S_arxiv_2605_20131.Perm a × OMA.S_arxiv_2605_20131.Perm b,
      Kab (Arxiv2605H3.block p.1 p.2) (Arxiv2605H3.block u v) *
        weights_ab.sum (fun part c => Polynomial.C c *
          OMA.S_arxiv_2605_20131.inducedTrivialTrace part (word_ab (Arxiv2605H3.block p.1 p.2)))) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        ∑ p : OMA.S_arxiv_2605_20131.Perm a × OMA.S_arxiv_2605_20131.Perm b,
          if pair.1.parts + pair.2.parts = shape.parts then
            (Ka p.1 u * (weights_a pair.1).sum (fun p₁ c₁ => Polynomial.C c₁ *
              OMA.S_arxiv_2605_20131.inducedTrivialTrace p₁ (word_a p.1))) *
            (Kb p.2 v * (weights_b pair.2).sum (fun p₂ c₂ => Polynomial.C c₂ *
              OMA.S_arxiv_2605_20131.inducedTrivialTrace p₂ (word_b p.2)))
          else 0 := by
    rw [← Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨x₁, x₂⟩ _
    rw [Arxiv2605H3.K_block ha hb hRa hKa hRb hKb hRab hKab x₁ u x₂ v,
        htrace_split x₁ x₂, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro pair _
    by_cases hp : pair.1.parts + pair.2.parts = shape.parts
    · rw [if_pos hp, if_pos hp]; ring
    · rw [if_neg hp, if_neg hp, mul_zero]
  rw [hterm_eq]
  apply Finset.sum_congr rfl
  intro pair _
  by_cases hp : pair.1.parts + pair.2.parts = shape.parts
  · simp only [hp, ↓reduceIte]
    rw [hFa_eval pair.1 u, hFb_eval pair.2 v]
    unfold OMA.S_arxiv_2605_20131.monomialEvaluation
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x₁ _
    rw [Finset.mul_sum]
  · simp [hp]
