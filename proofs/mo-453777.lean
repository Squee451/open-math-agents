import OMAStatements.S_mo_453777
import Mathlib

private lemma int_eq_zero_of_forall_pow_dvd (m : ℤ) (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ k : ℕ, ((b ^ k : ℕ) : ℤ) ∣ m) : m = 0 := by
  by_contra hm
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hdvd : b ^ m.natAbs ∣ m.natAbs := by
    have hk := h m.natAbs
    exact Int.ofNat_dvd_left.mp hk
  have hle : b ^ m.natAbs ≤ m.natAbs := Nat.le_of_dvd hpos hdvd
  have hlt : m.natAbs < b ^ m.natAbs :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n := m.natAbs)) (Nat.pow_le_pow_left hb m.natAbs)
  omega

private lemma addMonoidHom_eq_zero_of_single (ψ : (ℕ → ℤ) →+ ℤ)
    (hsingle : ∀ i : ℕ, ψ (Pi.single i 1) = 0) : ∀ a : ℕ → ℤ, ψ a = 0 := by
  have hfin : ∀ (k : ℕ) (a : ℕ → ℤ), ψ (fun i => if i < k then a i else 0) = 0 := by
    intro k a
    have hsum : (fun i => if i < k then a i else 0) =
        ∑ j ∈ Finset.range k, a j • Pi.single j (1 : ℤ) := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i < k
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hi) hmem
      · rw [if_neg hi]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hji : i ≠ j := by
          have := Finset.mem_range.mp hj
          omega
        simp [Pi.single_eq_of_ne hji]
    rw [hsum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_zsmul, hsingle j, smul_zero]
  have hpow_zero : ∀ (b : ℕ), 2 ≤ b → ∀ (u : ℕ → ℤ),
      ψ (fun i => u i * ((b ^ i : ℕ) : ℤ)) = 0 := by
    intro b hb u
    apply int_eq_zero_of_forall_pow_dvd _ b hb
    intro k
    let f : ℕ → ℤ := fun i => u i * ((b ^ i : ℕ) : ℤ)
    let head : ℕ → ℤ := fun i => if i < k then f i else 0
    let tail : ℕ → ℤ := fun i => if i < k then 0 else u i * ((b ^ (i - k) : ℕ) : ℤ)
    have hsplit : f = head + (b ^ k : ℕ) • tail := by
      funext i
      dsimp [f, head, tail]
      by_cases hi : i < k
      · simp [hi]
      · simp only [if_neg hi, zero_add]
        have hpow : (b : ℤ) ^ i = (b : ℤ) ^ k * (b : ℤ) ^ (i - k) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        push_cast
        rw [hpow]
        ring
    have hψ : ψ f = ((b ^ k : ℕ) : ℤ) * ψ tail := by
      conv_lhs => rw [hsplit]
      rw [map_add, hfin k f, zero_add, map_nsmul, nsmul_eq_mul]
    exact ⟨ψ tail, hψ⟩
  intro a
  have hcop : ∀ i : ℕ, ∃ r s : ℤ, r * ((2 ^ i : ℕ) : ℤ) + s * ((3 ^ i : ℕ) : ℤ) = 1 := by
    intro i
    have hc : Nat.Coprime (2 ^ i) (3 ^ i) := (by decide : Nat.Coprime 2 3).pow i i
    refine ⟨Int.gcdA ((2 ^ i : ℕ) : ℤ) ((3 ^ i : ℕ) : ℤ), Int.gcdB ((2 ^ i : ℕ) : ℤ) ((3 ^ i : ℕ) : ℤ), ?_⟩
    have hbez := Int.gcd_eq_gcd_ab ((2 ^ i : ℕ) : ℤ) ((3 ^ i : ℕ) : ℤ)
    have hgcd : Int.gcd ((2 ^ i : ℕ) : ℤ) ((3 ^ i : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hc.gcd_eq_one
    rw [hgcd, Nat.cast_one] at hbez
    linear_combination -hbez
  choose r s hrs using hcop
  have hsplit : a = (fun i => (a i * r i) * ((2 ^ i : ℕ) : ℤ)) +
      (fun i => (a i * s i) * ((3 ^ i : ℕ) : ℤ)) := by
    funext i
    dsimp
    have hi := hrs i
    calc a i = a i * 1 := (mul_one _).symm
      _ = a i * (r i * ((2 ^ i : ℕ) : ℤ) + s i * ((3 ^ i : ℕ) : ℤ)) := by rw [hi]
      _ = a i * r i * ((2 ^ i : ℕ) : ℤ) + a i * s i * ((3 ^ i : ℕ) : ℤ) := by ring
  rw [hsplit, map_add, hpow_zero 2 (by norm_num), hpow_zero 3 (by norm_num), add_zero]

private def ProdInt : Type := ℕ → ℤ

private instance : CommRing ProdInt := Pi.commRing

private def singleAt (n : ℕ) (z : ℤ) : ProdInt := Pi.single n z

theorem OMA.solution : type_of% @OMA.S_mo_453777.main := by
  refine ⟨ProdInt, inferInstance, ?_, ?_⟩
  · intro μ hμ
    apply LinearMap.ext
    intro v
    funext n
    simp only [LinearMap.zero_apply]
    change μ v n = 0
    let en : ProdInt := singleAt n 1
    have hsmul : (en • v) = fun i => singleAt n (v i n) := by
      funext i m
      change en m * v i m = singleAt n (v i n) m
      dsimp [en, singleAt]
      by_cases hm : m = n
      · subst hm; simp
      · simp [Pi.single_eq_of_ne hm]
    have hval : μ v n = μ (fun i => singleAt n (v i n)) n := by
      have h1 : (en * μ v) n = μ v n := by
        change en n * μ v n = μ v n
        dsimp [en, singleAt]; simp
      rw [← h1, ← smul_eq_mul, ← map_smul, hsmul]
    rw [hval]
    let ψ : (ℕ → ℤ) →+ ℤ :=
      { toFun := fun a => μ (fun i => singleAt n (a i)) n
        map_zero' := by
          have h0 : (fun i : ℕ => singleAt n ((0 : ℕ → ℤ) i)) = (0 : ℕ → ProdInt) := by
            funext i m; change Pi.single (M := fun _ : ℕ => ℤ) n (0 : ℤ) m = 0; simp
          rw [h0, map_zero]
          rfl
        map_add' := fun a b => by
          have hadd : (fun i : ℕ => singleAt n ((a + b) i)) =
              (fun i : ℕ => singleAt n (a i)) + (fun i : ℕ => singleAt n (b i)) := by
            funext i m
            change Pi.single (M := fun _ : ℕ => ℤ) n (a i + b i) m =
              Pi.single (M := fun _ : ℕ => ℤ) n (a i) m + Pi.single (M := fun _ : ℕ => ℤ) n (b i) m
            by_cases hm : m = n
            · subst hm; simp
            · simp [Pi.single_eq_of_ne hm]
          rw [hadd, map_add]
          rfl }
    have hψ_single : ∀ i : ℕ, ψ (Pi.single i 1) = 0 := by
      intro i
      dsimp [ψ]
      have heq : (fun j : ℕ => singleAt n (Pi.single (M := fun _ : ℕ => ℤ) i (1 : ℤ) j)) =
          en • Pi.single (M := fun _ : ℕ => ProdInt) i (1 : ProdInt) := by
        funext j m
        change Pi.single (M := fun _ : ℕ => ℤ) n (Pi.single (M := fun _ : ℕ => ℤ) i (1 : ℤ) j) m =
          en m * (Pi.single (M := fun _ : ℕ => ProdInt) i (1 : ProdInt) j) m
        dsimp [en, singleAt]
        by_cases hj : j = i
        · subst hj
          by_cases hm : m = n
          · subst hm; simp; rfl
          · simp [Pi.single_eq_of_ne hm]
        · rw [Pi.single_eq_of_ne (M := fun _ : ℕ => ℤ) hj,
              Pi.single_eq_of_ne (M := fun _ : ℕ => ProdInt) hj]
          change Pi.single (M := fun _ : ℕ => ℤ) n (0 : ℤ) m =
            Pi.single (M := fun _ : ℕ => ℤ) n (1 : ℤ) m * 0
          simp
      rw [heq, map_smul, hμ i, smul_zero]
      rfl
    exact addMonoidHom_eq_zero_of_single ψ hψ_single (fun i => v i n)
  · intro hspec
    let diag : (ℕ → ProdInt) →ₗ[ProdInt] ProdInt :=
      { toFun := fun v n => v n n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨x, hx⟩ := hspec diag
    let k : ℕ := x.support.sup id + 1
    have hk_not_mem : k ∉ x.support := by
      intro hmem
      have hle : k ≤ x.support.sup id := Finset.le_sup (f := id) hmem
      omega
    let ek : ℕ → ProdInt := Pi.single (M := fun _ : ℕ => ProdInt) k (1 : ProdInt)
    have hval := congrFun (hx ek) k
    have hlhs : diag ek k = 1 := by
      change ek k k = 1
      dsimp [ek]
      simp
      rfl
    have hrhs : (x.sum fun i a => ek i * a) k = 0 := by
      rw [Finsupp.sum]
      change (∑ i ∈ x.support, fun m => ek i m * x i m) k = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i hi
      have hik : i ≠ k := fun h => hk_not_mem (h ▸ hi)
      have heki : ek i = 0 := Pi.single_eq_of_ne (M := fun _ : ℕ => ProdInt) hik (1 : ProdInt)
      rw [heki]
      change (0 : ℤ) * x i k = 0
      simp
    rw [hlhs, hrhs] at hval
    exact one_ne_zero hval
