import OMAStatements.S_mo_454737
import Mathlib

noncomputable section

open scoped DirectSum

namespace MO454737

abbrev QZ : Type := AddCircle (1 : ℚ)

instance : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩

abbrev P (p : ℕ) : Type := ∀ n : ℕ, ZMod (p ^ n)

def phi (p n : ℕ) : ZMod (p ^ n) →+ QZ :=
  ZMod.lift (p ^ n)
    ⟨CharacterModule.int.divByNat (p ^ n), CharacterModule.int.divByNat_self (p ^ n)⟩

lemma phi_natCast (p n m : ℕ) :
    phi p n (m : ZMod (p ^ n)) = ((↑m / ↑(p ^ n) : ℚ) : QZ) := by
  have hm : (m : ZMod (p ^ n)) = ((m : ℤ) : ZMod (p ^ n)) := by simp
  rw [hm, phi, ZMod.lift_coe]
  change (m : ℤ) • (QuotientAddGroup.mk ((p ^ n : ℕ) : ℚ)⁻¹ : QZ) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, div_eq_mul_inv]

def phiSum (p : ℕ) : (⨁ n : ℕ, ZMod (p ^ n)) →+ QZ :=
  DirectSum.toAddMonoid (phi p)

lemma coeFn_injective (p : ℕ) :
    Function.Injective (DirectSum.coeFnAddMonoidHom (fun n : ℕ ↦ ZMod (p ^ n))) :=
  fun _ _ h ↦ DirectSum.ext (congr_fun h)

lemma exists_psi (p : ℕ) :
    ∃ ψ : P p →+ QZ,
      ψ.comp (DirectSum.coeFnAddMonoidHom (fun n : ℕ ↦ ZMod (p ^ n))) = phiSum p :=
  (Module.Baer.of_divisible QZ).extension_property_addMonoidHom
    (DirectSum.coeFnAddMonoidHom (fun n : ℕ ↦ ZMod (p ^ n))) (coeFn_injective p) (phiSum p)

def psi (p : ℕ) : P p →+ QZ := (exists_psi p).choose

lemma psi_comp (p : ℕ) :
    (psi p).comp (DirectSum.coeFnAddMonoidHom (fun n : ℕ ↦ ZMod (p ^ n))) = phiSum p :=
  (exists_psi p).choose_spec

def singleP (p n : ℕ) (z : ZMod (p ^ n)) : P p :=
  DirectSum.coeFnAddMonoidHom (fun k : ℕ ↦ ZMod (p ^ k))
    (DirectSum.of (fun k : ℕ ↦ ZMod (p ^ k)) n z)

lemma psi_singleP (p n : ℕ) (z : ZMod (p ^ n)) :
    psi p (singleP p n z) = phi p n z := by
  have h := DFunLike.congr_fun (psi_comp p) (DirectSum.of (fun k : ℕ ↦ ZMod (p ^ k)) n z)
  simpa [singleP, phiSum] using h

lemma nsmul_singleP (p n : ℕ) (z : ZMod (p ^ n)) :
    (p ^ n) • singleP p n z = 0 := by
  funext k
  change (p ^ n) • (DirectSum.of (fun j : ℕ ↦ ZMod (p ^ j)) n z k) = 0
  by_cases hk : k = n
  · subst hk
    simp [nsmul_eq_mul]
  · rw [DirectSum.of_eq_of_ne (β := fun j : ℕ ↦ ZMod (p ^ j)) n k z hk, smul_zero]

def piQ : ℚ →+ QZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

def SubA (p : ℕ) : AddSubgroup (ℚ × P p) :=
  (piQ.comp (AddMonoidHom.fst ℚ (P p)) - (psi p).comp (AddMonoidHom.snd ℚ (P p))).ker

lemma mem_SubA {p : ℕ} {x : ℚ × P p} :
    x ∈ SubA p ↔ piQ x.1 = psi p x.2 := by
  change piQ x.1 - psi p x.2 = 0 ↔ piQ x.1 = psi p x.2
  exact sub_eq_zero

lemma mem_pPow_iff {p : ℕ} (hp : p.Prime) (x : SubA p) (n : ℕ) :
    x ∈ OMA.S_mo_454737.pPow p (SubA p) n ↔ ∃ d : P p, (p ^ n) • d = x.1.2 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.2, rfl⟩
  · rintro ⟨d, hd⟩
    have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
    have hpn_q : ((p ^ n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpn_pos.ne'
    let q' : ℚ := x.1.1 / (p ^ n : ℕ)
    have hq' : (p ^ n) • q' = x.1.1 := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hpn_q]
    have hx : piQ x.1.1 = psi p x.1.2 := mem_SubA.mp x.2
    have hu : (p ^ n) • (piQ q' - psi p d) = 0 := by
      rw [smul_sub, ← map_nsmul, ← map_nsmul, hq', hd, sub_eq_zero]
      exact hx
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hpn_pos).mp hu
    let d' : P p := d + singleP p n (m : ZMod (p ^ n))
    have hd'1 : piQ q' = psi p d' := by
      rw [map_add, psi_singleP, phi_natCast]
      have hm' : ((↑m / ↑(p ^ n) : ℚ) : QZ) = piQ q' - psi p d := by
        simpa [mul_one] using hm
      rw [hm', add_sub_cancel]
    have hd'2 : (p ^ n) • d' = x.1.2 := by
      rw [smul_add, hd, nsmul_singleP, add_zero]
    refine ⟨⟨(q', d'), mem_SubA.mpr hd'1⟩, ?_⟩
    exact Subtype.ext (Prod.ext hq' hd'2)

lemma zmod_nsmul_eq_zero_of_le (p : ℕ) {k n : ℕ} (hkn : k ≤ n) (z : ZMod (p ^ k)) :
    (p ^ n) • z = 0 := by
  have hpow : p ^ n = p ^ k * p ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [nsmul_eq_mul, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

lemma omega_complete {p : ℕ} (hp : p.Prime)
    (a : ℕ → SubA p) (ha : ∀ n, a (n + 1) - a n ∈ OMA.S_mo_454737.pPow p (SubA p) n) :
    ∃ x : SubA p, ∀ n, x - a n ∈ OMA.S_mo_454737.pPow p (SubA p) n := by
  have hconst : ∀ {k n : ℕ}, k ≤ n → (a n).1.2 k = (a k).1.2 k := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ m hkm ih =>
      obtain ⟨d, hd⟩ := (mem_pPow_iff hp (a (m + 1) - a m) m).mp (ha m)
      have hdk : (a (m + 1)).1.2 k - (a m).1.2 k = (p ^ m) • d k := by
        simpa using (congr_fun hd k).symm
      rw [zmod_nsmul_eq_zero_of_le p hkm (d k)] at hdk
      rw [sub_eq_zero.mp hdk, ih]
  have hdiff : ∀ {n k : ℕ}, n ≤ k → ∃ d : P p, (p ^ n) • d = (a k).1.2 - (a n).1.2 := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact ⟨0, by simp⟩
    | succ m hnm ih =>
      obtain ⟨d₁, hd₁⟩ := ih
      obtain ⟨d₂, hd₂⟩ := (mem_pPow_iff hp (a (m + 1) - a m) m).mp (ha m)
      refine ⟨(p ^ (m - n)) • d₂ + d₁, ?_⟩
      have hpow : p ^ (m - n) * p ^ n = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hnm]
      rw [smul_add, ← mul_nsmul, hpow, hd₂, hd₁]
      exact sub_add_sub_cancel (a (m + 1)).1.2 (a m).1.2 (a n).1.2
  let c : P p := fun k ↦ (a k).1.2 k
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) (psi p c)
  let x : SubA p := ⟨(q, c), mem_SubA.mpr hq⟩
  refine ⟨x, fun n ↦ (mem_pPow_iff hp (x - a n) n).mpr ?_⟩
  have hcoord : ∀ k : ℕ, ∃ w : ZMod (p ^ k), (p ^ n) • w = (x - a n).1.2 k := by
    intro k
    change ∃ w : ZMod (p ^ k), (p ^ n) • w = (a k).1.2 k - (a n).1.2 k
    rcases le_total k n with hkn | hnk
    · refine ⟨0, ?_⟩
      rw [smul_zero, hconst hkn, sub_self]
    · obtain ⟨d, hd⟩ := hdiff hnk
      exact ⟨d k, congr_fun hd k⟩
  choose d hd using hcoord
  exact ⟨d, funext hd⟩

def iotaZ (p : ℕ) : ℤ →+ SubA p where
  toFun m := ⟨((m : ℚ), 0), mem_SubA.mpr (by
    rw [map_zero]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mpr ⟨m, by simp⟩)⟩
  map_zero' := Subtype.ext (Prod.ext (by simp) rfl)
  map_add' x y := Subtype.ext (Prod.ext (Int.cast_add x y) (zero_add 0).symm)

lemma iotaZ_injective (p : ℕ) : Function.Injective (iotaZ p) :=
  fun _ _ h ↦ Int.cast_injective (congr_arg (fun z : SubA p ↦ z.1.1) h)

lemma pOmega_eq_range {p : ℕ} (hp : p.Prime) :
    OMA.S_mo_454737.pOmega p (SubA p) = (iotaZ p).range := by
  ext z
  rw [OMA.S_mo_454737.pOmega, AddSubgroup.mem_iInf, AddMonoidHom.mem_range]
  constructor
  · intro hz
    have hz2 : z.1.2 = 0 := by
      funext k
      obtain ⟨d, hd⟩ := (mem_pPow_iff hp z k).mp (hz k)
      have hdk : z.1.2 k = (p ^ k) • d k := (congr_fun hd k).symm
      rw [hdk, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rfl
    have hpi : piQ z.1.1 = 0 := by
      rw [mem_SubA.mp z.2, hz2, map_zero]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp hpi
    have hmq : (m : ℚ) = z.1.1 := by simpa using hm
    exact ⟨m, Subtype.ext (Prod.ext hmq hz2.symm)⟩
  · rintro ⟨m, rfl⟩ n
    exact (mem_pPow_iff hp (iotaZ p m) n).mpr ⟨0, smul_zero _⟩

lemma mem_pOmegaPlus_iff {p : ℕ} (hp : p.Prime) (y : SubA p) (n : ℕ) :
    y ∈ OMA.S_mo_454737.pOmegaPlus p (SubA p) n ↔ ∃ m : ℤ, iotaZ p ((p : ℤ) ^ n * m) = y := by
  rw [OMA.S_mo_454737.pOmegaPlus, pOmega_eq_range hp, AddSubgroup.mem_map]
  constructor
  · rintro ⟨w, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    change iotaZ p ((p : ℤ) ^ n * m) = (p ^ n) • iotaZ p m
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  · rintro ⟨m, rfl⟩
    refine ⟨iotaZ p m, ⟨m, rfl⟩, ?_⟩
    change (p ^ n) • iotaZ p m = iotaZ p ((p : ℤ) ^ n * m)
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow]

lemma not_omega_plus_complete {p : ℕ} (hp : p.Prime) :
    ¬ (∀ a : ℕ → SubA p, (∀ n, a (n + 1) - a n ∈ OMA.S_mo_454737.pOmegaPlus p (SubA p) n) →
      ∃ x : SubA p, ∀ n, x - a n ∈ OMA.S_mo_454737.pOmegaPlus p (SubA p) n) := by
  intro hall
  let s : ℕ → ℤ := fun n ↦ ∑ j ∈ Finset.range n, ((p : ℤ) ^ 2) ^ j
  let a : ℕ → SubA p := fun n ↦ iotaZ p (s n)
  have hpow2 : ∀ n : ℕ, ((p : ℤ) ^ 2) ^ n = (p : ℤ) ^ n * (p : ℤ) ^ n := by
    intro n
    rw [← pow_mul, two_mul, pow_add]
  have ha : ∀ n, a (n + 1) - a n ∈ OMA.S_mo_454737.pOmegaPlus p (SubA p) n := by
    intro n
    rw [mem_pOmegaPlus_iff hp]
    refine ⟨(p : ℤ) ^ n, ?_⟩
    change iotaZ p ((p : ℤ) ^ n * (p : ℤ) ^ n) = iotaZ p (s (n + 1)) - iotaZ p (s n)
    rw [← map_sub, ← hpow2 n]
    congr 1
    simp only [s, Finset.sum_range_succ, add_sub_cancel_left]
  obtain ⟨x, hx⟩ := hall a ha
  obtain ⟨m₀, hm₀⟩ := (mem_pOmegaPlus_iff hp (x - a 0) 0).mp (hx 0)
  have hx0 : x = iotaZ p m₀ := by
    have ha0 : a 0 = 0 := by simp [a, s]
    simpa [ha0] using hm₀.symm
  have hdvd : ∀ n : ℕ, (p : ℤ) ^ n ∣ m₀ - s n := by
    intro n
    obtain ⟨m, hm⟩ := (mem_pOmegaPlus_iff hp (x - a n) n).mp (hx n)
    refine ⟨m, ?_⟩
    apply iotaZ_injective p
    rw [map_sub, ← hx0, hm]
  have hgeom : ∀ n : ℕ, ((p : ℤ) ^ 2 - 1) * s n = ((p : ℤ) ^ 2) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have hs : s (n + 1) = s n + ((p : ℤ) ^ 2) ^ n := Finset.sum_range_succ _ n
      rw [hs, mul_add, ih, pow_succ]
      ring
  let K : ℤ := ((p : ℤ) ^ 2 - 1) * m₀ + 1
  have hdvdK : ∀ n : ℕ, (p : ℤ) ^ n ∣ K := by
    intro n
    have hKeq : K = ((p : ℤ) ^ 2 - 1) * (m₀ - s n) + (p : ℤ) ^ n * (p : ℤ) ^ n := by
      calc
        K = ((p : ℤ) ^ 2 - 1) * (m₀ - s n) + (((p : ℤ) ^ 2 - 1) * s n + 1) := by dsimp [K]; ring
        _ = ((p : ℤ) ^ 2 - 1) * (m₀ - s n) + ((p : ℤ) ^ 2) ^ n := by rw [hgeom n]; ring
        _ = ((p : ℤ) ^ 2 - 1) * (m₀ - s n) + (p : ℤ) ^ n * (p : ℤ) ^ n := by rw [hpow2 n]
    rw [hKeq]
    exact dvd_add (dvd_mul_of_dvd_right (hdvd n) _) ⟨(p : ℤ) ^ n, rfl⟩
  have hp2 : (2 : ℤ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le
  have hp3 : 3 ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  have hK0 : K ≠ 0 := by
    rcases le_or_gt 0 m₀ with hm | hm
    · have h1 : 0 ≤ ((p : ℤ) ^ 2 - 1) * m₀ := mul_nonneg (by omega) hm
      dsimp [K]
      omega
    · have h1 : ((p : ℤ) ^ 2 - 1) * m₀ ≤ ((p : ℤ) ^ 2 - 1) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      dsimp [K]
      omega
  have hdvdAbs : p ^ K.natAbs ∣ K.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr (hdvdK K.natAbs)
    simpa [Int.natAbs_pow] using h1
  have hle : p ^ K.natAbs ≤ K.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hK0) hdvdAbs
  have hlt : K.natAbs < p ^ K.natAbs := Nat.lt_pow_self hp.one_lt
  omega

end MO454737

theorem OMA.solution : type_of% @OMA.S_mo_454737.main := by
  intro p hp
  exact ⟨MO454737.SubA p, inferInstance, MO454737.omega_complete hp,
    MO454737.not_omega_plus_complete hp⟩
