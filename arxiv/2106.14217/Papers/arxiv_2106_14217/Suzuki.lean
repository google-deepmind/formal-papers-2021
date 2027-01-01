module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generated
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Torus
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Candidate

import Papers.arxiv_2106_14217.Minimal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generation

/-!
# Suzuki Groups (`arXiv:2106.14217` §5.1, Theorem 5.4)

This file formalizes the arithmetic coprimality and structural properties of the Suzuki groups
`Sz(q) = TauCeti.suzukiGroup m` (`q = 2 ^ (2 * m + 1)`, `r = 2 ^ (m + 1)`, `m ≥ 1`):

* `suzuki_four_coprime`: the four numbers `4`, `q - 1`, `q + r + 1`, and `q - r + 1` are pairwise
  coprime.
* `suzuki_card`: `Nat.card (TauCeti.suzukiGroup m) = q ^ 2 * (q ^ 2 + 1) * (q - 1)`.
* `torus_injective`: the diagonal torus `TauCeti.Suzuki.torus m` injects `𝔽_qˣ` into `Sz(q)`.
* `isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup`: if `Sz(q)` is a power-cograph group, then
  `q - 1` is a prime power or product of two distinct primes.
* `centralizer_unipotent_le_unipotentSubgroupOf`: the centralizer of any non-identity element of
  the unipotent subgroup `U` lies inside `U`.
* `centralizer_torus_eq_torusRange`: the centralizer of any non-identity element of the torus `H`
  equals `H`.
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti TauCeti.Suzuki

section Arithmetic

/-- Basic factorization `(q + r + 1) * (q - r + 1) = q ^ 2 + 1` for `q = 2^(2m+1)`, `r = 2^(m+1)`.
-/
lemma suzuki_mul_eq (m : ℕ) :
    (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) * (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) =
      (2 ^ (2 * m + 1)) ^ 2 + 1 := by
  have hle : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsq : (2 ^ (m + 1)) ^ 2 = 2 * 2 ^ (2 * m + 1) := by
    rw [← pow_mul, show (m + 1) * 2 = (2 * m + 1) + 1 from by omega, pow_succ']
  zify [hle] at hsq ⊢
  nlinarith

/-- `q - 1`, `q + r + 1`, and `q - r + 1` are odd for `q = 2^(2m+1)`, `r = 2^(m+1)`. -/
lemma suzuki_orders_odd (m : ℕ) :
    Odd (2 ^ (2 * m + 1) - 1) ∧
    Odd (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) ∧
    Odd (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) := by
  have hle : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hq_even : Even (2 ^ (2 * m + 1)) :=
    ⟨2 ^ (2 * m), by rw [pow_succ']; ring⟩
  have hr_even : Even (2 ^ (m + 1)) :=
    ⟨2 ^ m, by rw [pow_succ']; ring⟩
  obtain ⟨a, ha⟩ := hq_even
  obtain ⟨b, hb⟩ := hr_even
  have ha1 : 1 ≤ a := by
    have : 2 ≤ 2 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 2
    omega
  refine ⟨⟨a - 1, by omega⟩, ⟨a + b, by omega⟩, ⟨a - b, by omega⟩⟩

/-- **Pairwise coprimality of the four maximal cyclic orders of `Sz(q)`**
(`arXiv:2106.14217` proof of Theorem 5.4): `4`, `q - 1`, `q + r + 1`, and `q - r + 1` are
pairwise coprime for `q = 2 ^ (2 * m + 1)`, `r = 2 ^ (m + 1)`. -/
theorem suzuki_four_coprime (m : ℕ) :
    Nat.Coprime 4 (2 ^ (2 * m + 1) - 1) ∧
    Nat.Coprime 4 (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) ∧
    Nat.Coprime 4 (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) ∧
    Nat.Coprime (2 ^ (2 * m + 1) - 1) (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) ∧
    Nat.Coprime (2 ^ (2 * m + 1) - 1) (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) ∧
    Nat.Coprime (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1) (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) := by
  have hle : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hq1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  obtain ⟨ho0, hop, hom⟩ := suzuki_orders_odd m
  have hcop4 : ∀ {n : ℕ}, Odd n → Nat.Coprime 4 n := fun ho ↦ by
    rw [show (4 : ℕ) = 2 ^ 2 from by decide]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 ↦ by obtain ⟨k, hk⟩ := ho; omega)).pow_left 2
  have hcop_pm : Nat.Coprime (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1)
      (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1)
      (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1)).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hdp : p ∣ 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hdm : p ∣ 2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1 :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hdiff : p ∣ 2 ^ (m + 2) := by
      have : 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1 =
          (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1) + 2 ^ (m + 2) := by
        rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) from by rw [pow_succ']]
        omega
      rw [this] at hdp
      exact (Nat.dvd_add_right hdm).mp hdp
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiff)
    rw [hp2] at hdp
    obtain ⟨k, hk⟩ := hop
    omega
  have hcop_0_div : ∀ {x : ℕ}, x ∣ (2 ^ (2 * m + 1)) ^ 2 + 1 →
      Nat.Coprime (2 ^ (2 * m + 1) - 1) x := fun {x} hx ↦ by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (2 ^ (2 * m + 1) - 1) x).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hd0 : p ∣ 2 ^ (2 * m + 1) - 1 :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hdx : p ∣ (2 ^ (2 * m + 1)) ^ 2 + 1 :=
      ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)).trans hx
    have hsq : p ∣ (2 ^ (2 * m + 1)) ^ 2 - 1 := by
      have : (2 ^ (2 * m + 1)) ^ 2 - 1 =
          (2 ^ (2 * m + 1) - 1) * (2 ^ (2 * m + 1) + 1) := by
        zify [hq1, Nat.one_le_pow 2 (2 ^ (2 * m + 1)) (by omega)]
        ring
      rw [this]
      exact dvd_mul_of_dvd_left hd0 _
    have h2 : p ∣ 2 := by
      have : (2 ^ (2 * m + 1)) ^ 2 + 1 = ((2 ^ (2 * m + 1)) ^ 2 - 1) + 2 := by
        have : 1 ≤ (2 ^ (2 * m + 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        omega
      rw [this] at hdx
      exact (Nat.dvd_add_right hsq).mp hdx
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    rw [hp2] at hd0
    obtain ⟨k, hk⟩ := ho0
    omega
  exact ⟨hcop4 ho0, hcop4 hop, hcop4 hom,
    hcop_0_div ⟨2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1, (suzuki_mul_eq m).symm⟩,
    hcop_0_div ⟨2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1, by
      rw [mul_comm (2 ^ (2 * m + 1) - 2 ^ (m + 1) + 1)]; exact (suzuki_mul_eq m).symm⟩,
    hcop_pm⟩

/-- Elementary identity `gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1`. -/
lemma gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  have hdvd_eq : ∀ u v : ℕ, u ∣ v → 2 ^ u - 1 ∣ 2 ^ v - 1 := fun u v h ↦
    Nat.pow_sub_one_dvd_pow_sub_one 2 h
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (hdvd_eq _ _ (Nat.gcd_dvd_left a b))
    (hdvd_eq _ _ (Nat.gcd_dvd_right a b)))
  set d := Nat.gcd (2 ^ a - 1) (2 ^ b - 1)
  have hmod_of_dvd : ∀ n : ℕ, d ∣ 2 ^ n - 1 → 2 ^ n ≡ 1 [MOD d] := fun n hn ↦
    ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ n)).mpr hn).symm
  have ha_mod : 2 ^ a ≡ 1 [MOD d] := hmod_of_dvd a (Nat.gcd_dvd_left _ _)
  have hb_mod : 2 ^ b ≡ 1 [MOD d] := hmod_of_dvd b (Nat.gcd_dvd_right _ _)
  have hstep : ∀ x y : ℕ, 2 ^ x ≡ 1 [MOD d] → 2 ^ y ≡ 1 [MOD d] →
      2 ^ Nat.gcd x y ≡ 1 [MOD d] := by
    intro x y
    induction x, y using Nat.gcd.induction with
    | H0 y => simp
    | H1 x y hx ih =>
      intro hx' hy'
      rw [Nat.gcd_rec]
      apply ih _ hx'
      have hy_eq : y = y % x + x * (y / x) := (Nat.mod_add_div y x).symm
      have hdiv : 2 ^ (x * (y / x)) ≡ 1 [MOD d] := by
        rw [pow_mul]; simpa using hx'.pow (y / x)
      have hmul : 2 ^ (y % x) * 2 ^ (x * (y / x)) ≡ 2 ^ (y % x) * 1 [MOD d] :=
        Nat.ModEq.mul_left _ hdiv
      rw [← pow_add, ← hy_eq, mul_one] at hmul
      exact hmul.symm.trans hy'
  have hgcd_mod : 2 ^ Nat.gcd a b ≡ 1 [MOD d] := hstep a b ha_mod hb_mod
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2 ^ Nat.gcd a b)).mp hgcd_mod.symm

/-- `gcd(2^(m+1) - 2, 2^(2m+1) - 1) = 1`. -/
lemma suzuki_coprime_theta_sub_two (m : ℕ) (hm : 1 ≤ m) :
    Nat.Coprime (2 ^ (m + 1) - 2) (2 ^ (2 * m + 1) - 1) := by
  have h2m : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  have h1q : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  have hfact : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m from by rw [pow_succ']]
    omega
  rw [hfact]
  refine Nat.Coprime.mul_left ?_ ?_
  · exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      obtain ⟨k, hk⟩ := (suzuki_orders_odd m).1
      omega
  · rw [Nat.coprime_iff_gcd_eq_one, gcd_two_pow_sub_one]
    have hcop_exp : Nat.gcd m (2 * m + 1) = 1 := by
      rw [show 2 * m + 1 = m * 2 + 1 from by ring, Nat.gcd_mul_left_add_right]
      simp
    simp [hcop_exp]

/-- `gcd(2^(m+1) - 1, 2^(2m+1) - 1) = 1`. -/
lemma suzuki_coprime_theta_sub_one (m : ℕ) :
    Nat.Coprime (2 ^ (m + 1) - 1) (2 ^ (2 * m + 1) - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one, gcd_two_pow_sub_one]
  have hcop_exp : Nat.gcd (m + 1) (2 * m + 1) = 1 := by
    have h1 : Nat.gcd (m + 1) (2 * m + 1) = Nat.gcd (m + 1) m := by
      rw [show 2 * m + 1 = m + (m + 1) from by omega, Nat.gcd_add_self_right]
    rw [h1, Nat.gcd_comm]
    simp
  simp [hcop_exp]

/-- `gcd(2^(m+1), 2^(2m+1) - 1) = 1`. -/
lemma suzuki_coprime_theta (m : ℕ) :
    Nat.Coprime (2 ^ (m + 1)) (2 ^ (2 * m + 1) - 1) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    obtain ⟨k, hk⟩ := (suzuki_orders_odd m).1
    omega).pow_left (m + 1)

end Arithmetic

section Structure

variable (m : ℕ)

/-- The diagonal torus homomorphism `TauCeti.Suzuki.torus m` is injective. -/
theorem torus_injective : Function.Injective (torus m) := by
  intro κ₁ κ₂ h
  have h00 := congrArg
    (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
      (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 0) h
  simp only [coe_torus, torusMatrix_apply, Matrix.diagonal_apply_eq] at h00
  exact Units.ext h00

/-- The torus viewed inside `TauCeti.suzukiGroup m`. -/
noncomputable def torusHom : (GaloisField 2 (2 * m + 1))ˣ →* TauCeti.suzukiGroup m :=
  (torus m).codRestrict (TauCeti.suzukiGroup m) (torus_mem_suzukiGroup m)

@[simp]
lemma torusHom_val (κ : (GaloisField 2 (2 * m + 1))ˣ) :
    (torusHom m κ).val = torus m κ := by
  simp [torusHom]

theorem torusHom_injective : Function.Injective (torusHom m) := by
  intro κ₁ κ₂ h
  exact torus_injective m (congrArg Subtype.val h)

/-- **Cardinality of `Sz(q)`**: `|Sz(2^(2m+1))| = q^2 * (q^2 + 1) * (q - 1)` for `m ≥ 1`. -/
theorem suzuki_card (hm : 1 ≤ m) :
    Nat.card (TauCeti.suzukiGroup m) =
      (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1) := by
  classical
  let q := 2 ^ (2 * m + 1)
  have hcardF : Nat.card (GaloisField 2 (2 * m + 1)) = q :=
    GaloisField.card 2 (2 * m + 1) (by omega)
  have hcardU : Nat.card (GaloisField 2 (2 * m + 1))ˣ = q - 1 := by
    let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardF]
  have hvalid : (LieTypeIndex.suzuki m).Valid := by
    simpa [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff] using hm
  let B := borelSubgroupOf m
  have hB_eq : Nat.card B = q * q * (q - 1) := by
    let e : (GaloisField 2 (2 * m + 1))ˣ × GaloisField 2 (2 * m + 1) ×
        GaloisField 2 (2 * m + 1) ≃ B :=
      Equiv.ofBijective
        (fun ⟨κ, a, b⟩ ↦
          ⟨⟨torus m κ * unipotent m a b,
              borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩,
            mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩⟩)
        ⟨by
          rintro ⟨κ₁, a₁, b₁⟩ ⟨κ₂, a₂, b₂⟩ h
          have hv : torus m κ₁ * unipotent m a₁ b₁ = torus m κ₂ * unipotent m a₂ b₂ :=
            congrArg (fun x : B ↦ (x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1)))) h
          have h00 := congrArg
            (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
              (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 0) hv
          simp only [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply,
            Fin.sum_univ_four, torusMatrix_apply, unipotentMatrix_apply,
            Matrix.diagonal_apply] at h00
          have hκ : κ₁ = κ₂ := Units.ext (by simpa using h00)
          subst hκ
          have hu : unipotent m a₁ b₁ = unipotent m a₂ b₂ := mul_left_cancel hv
          obtain ⟨ha, hb⟩ := (unipotent_inj m).mp hu
          simp [ha, hb],
         by
          rintro ⟨⟨g, hg⟩, hB⟩
          obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroup.mp hB
          exact ⟨⟨κ, a, b⟩, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, hcardU, hcardF]
    ring
  let bigCell : Set (TauCeti.suzukiGroup m) :=
    {g | ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
      Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 ≠ 0}
  have hdisj : Disjoint (B : Set (TauCeti.suzukiGroup m)) bigCell := by
    rw [Set.disjoint_left]
    rintro ⟨g, hg⟩ hB hbig
    obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroup.mp hB
    apply hbig
    simp [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply,
      torusMatrix_apply, unipotentMatrix_apply, Matrix.diagonal_apply]
  have hunion : (B : Set (TauCeti.suzukiGroup m)) ∪ bigCell = Set.univ := by
    ext ⟨g, hg⟩
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
    by_cases h03 : ((g : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
        Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 = 0
    · left
      have hfg : g ∈ SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
        rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]; exact hg
      obtain ⟨κ, a, b, rfl⟩ := SuzukiLieIndex.exists_eq_torus_mul_unipotent hfg h03
      exact mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩
    · right; exact h03
  let eBig : GaloisField 2 (2 * m + 1) × GaloisField 2 (2 * m + 1) × B ≃ bigCell :=
    Equiv.ofBijective
      (fun ⟨a, b, x⟩ ↦
        ⟨⟨unipotent m a b * weyl m * x.val.val,
            mul_mem (mul_mem (unipotent_mem_suzukiGroup a b) weyl_mem_suzukiGroup) x.val.2⟩, by
          obtain ⟨κ, c, d, hx⟩ := mem_borelSubgroup.mp x.2
          change ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
            Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 ≠ 0
          have hx' : x.val.val = torus m κ * unipotent m c d := hx.symm
          rw [hx']
          simp [Units.val_mul, coe_unipotent, coe_weyl, coe_torus, Matrix.mul_apply,
            Fin.sum_univ_four, torusMatrix_apply, unipotentMatrix_apply, weylMatrix_apply,
            Matrix.diagonal_apply]⟩)
      ⟨by
        rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩ h
        have hv : unipotent m a₁ b₁ * weyl m * x₁.val.val =
            unipotent m a₂ b₂ * weyl m * x₂.val.val :=
          congrArg (fun z : bigCell ↦ z.val.val) h
        have hcol : ∀ (a b : GaloisField 2 (2 * m + 1)) (x : B),
            ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
              Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 1 3 =
              a * ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
                Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 ∧
            ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
              Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 2 3 =
              (a * a ^ 2 ^ (m + 1) + b) *
                ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
                  Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 ∧
            ((unipotent m a b * weyl m * x.val.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
              Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 ≠ 0 := by
          intro a b x
          obtain ⟨κ, c, d, hx⟩ := mem_borelSubgroup.mp x.2
          have hx' : x.val.val = torus m κ * unipotent m c d := hx.symm
          rw [hx']
          simp [Units.val_mul, coe_unipotent, coe_weyl, coe_torus, Matrix.mul_apply,
            Fin.sum_univ_four, torusMatrix_apply, unipotentMatrix_apply, weylMatrix_apply,
            Matrix.diagonal_apply]
        obtain ⟨h1_1, h2_1, hne1⟩ := hcol a₁ b₁ x₁
        obtain ⟨h1_2, h2_2, _⟩ := hcol a₂ b₂ x₂
        have h03_eq := congrArg
          (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
            (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3) hv
        have h13_eq := congrArg
          (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
            (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 1 3) hv
        have h23_eq := congrArg
          (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) ↦
            (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 2 3) hv
        rw [h1_1, h1_2, h03_eq] at h13_eq
        have ha : a₁ = a₂ := mul_right_cancel₀ (h03_eq ▸ hne1) h13_eq
        subst ha
        rw [h2_1, h2_2, h03_eq] at h23_eq
        have hb : b₁ = b₂ := add_left_cancel (mul_right_cancel₀ (h03_eq ▸ hne1) h23_eq)
        subst hb
        have hx_eq : x₁ = x₂ := Subtype.ext (Subtype.ext (mul_left_cancel hv))
        simp [hx_eq],
       by
        rintro ⟨⟨g, hg⟩, hbig⟩
        have hfg : g ∈ SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
          rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]; exact hg
        obtain ⟨a, b, κ, c, d, rfl⟩ :=
          SuzukiLieIndex.exists_eq_unipotent_mul_weyl_mul_torus_mul_unipotent hfg hbig
        exact ⟨⟨a, b, ⟨⟨torus m κ * unipotent m c d,
            borelSubgroup_le_suzukiGroup m (mem_borelSubgroup.mpr ⟨κ, c, d, rfl⟩)⟩,
            mem_borelSubgroup.mpr ⟨κ, c, d, rfl⟩⟩⟩, rfl⟩⟩
  have hcard_big : Nat.card bigCell = q * q * Nat.card B := by
    rw [← Nat.card_congr eBig, Nat.card_prod, Nat.card_prod, hcardF]
    ring
  have htotal : Nat.card (TauCeti.suzukiGroup m) = Nat.card B + Nat.card bigCell := by
    have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ] at h1
    have hB_ncard : (B : Set (TauCeti.suzukiGroup m)).ncard = Nat.card B :=
      (Nat.card_coe_set_eq (B : Set (TauCeti.suzukiGroup m))).symm
    have hbig_ncard : bigCell.ncard = Nat.card bigCell :=
      (Nat.card_coe_set_eq bigCell).symm
    rw [hB_ncard, hbig_ncard] at h1
    exact h1
  rw [htotal, hcard_big, hB_eq]
  ring

/-- **Theorem 5.4 (`Sz(q)`, `q - 1` factor)**: if `Sz(2^(2m+1))` is a power-cograph group, then
`2 ^ (2 * m + 1) - 1` is a prime power or product of two distinct primes. -/
theorem isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup
    (hPCG : IsPCG (TauCeti.suzukiGroup m)) :
    (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime := by
  classical
  let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
  have hcardU : Nat.card (GaloisField 2 (2 * m + 1))ˣ = 2 ^ (2 * m + 1) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 (2 * m + 1) (by omega)]
  have hH_pcg : IsPCG (GaloisField 2 (2 * m + 1))ˣ :=
    hPCG.of_injective (torusHom m) (torusHom_injective m)
  rw [← hcardU, ← Group.isCograph_powerGraph_of_isCyclic_iff]
  exact isPCG_iff.mp hH_pcg

/-- **Centralizer of any non-identity unipotent element lies in `U`.** -/
theorem centralizer_unipotent_le_unipotentSubgroupOf (hm : 1 ≤ m)
    {u : TauCeti.suzukiGroup m} (hu : u ∈ unipotentSubgroupOf m) (hu1 : u ≠ 1) :
    Subgroup.centralizer {u} ≤ unipotentSubgroupOf m := by
  have hvalid : (LieTypeIndex.suzuki m).Valid := by
    simpa [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff] using hm
  obtain ⟨a, b, hab⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hu)
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hu1
    exact Subtype.ext (by simp [← hab, h.1, h.2])
  intro g hg
  have hcomm : g.val * u.val = u.val * g.val := by
    have := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hg)
    exact this
  -- First show `g` fixes `∞`, i.e., `g 0 3 = 0`.
  have hg03 : ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
      Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 = 0 := by
    by_contra h03
    have hfg : g.val ∈ SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
      rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]; exact g.2
    obtain ⟨c, d, κ, e, f, hg_eq⟩ :=
      SuzukiLieIndex.exists_eq_unipotent_mul_weyl_mul_torus_mul_unipotent hfg h03
    have hg_comm : unipotent m a b * (unipotent m c d * weyl m *
        (torus m κ * unipotent m e f)) =
        (unipotent m c d * weyl m * (torus m κ * unipotent m e f)) * unipotent m a b := by
      simpa [hg_eq, ← hab] using hcomm.symm
    have hu'_eq : (unipotent m c d)⁻¹ * unipotent m a b * unipotent m c d =
        unipotent m a (b + c * a ^ 2 ^ (m + 1) + a * c ^ 2 ^ (m + 1)) := by
      rw [unipotent_inv, unipotent_mul_unipotent, unipotent_mul_unipotent]
      congr 1
      · linear_combination c * (CharTwo.two_eq_zero : (2 : GaloisField 2 (2 * m + 1)) = 0)
      · linear_combination (d + c * c ^ 2 ^ (m + 1)) *
          (CharTwo.two_eq_zero : (2 : GaloisField 2 (2 * m + 1)) = 0)
    have hmem : weyl m * ((unipotent m c d)⁻¹ * unipotent m a b * unipotent m c d) * weyl m ∈
        borelSubgroup m := by
      have h1 : weyl m * ((unipotent m c d)⁻¹ * unipotent m a b * unipotent m c d) * weyl m =
          (torus m κ * unipotent m e f) * unipotent m a b * (torus m κ * unipotent m e f)⁻¹ := by
        rw [← weyl_inv]
        have : (unipotent m c d * weyl m)⁻¹ * unipotent m a b * (unipotent m c d * weyl m) =
            (torus m κ * unipotent m e f) * unipotent m a b *
              (torus m κ * unipotent m e f)⁻¹ := by
          calc (unipotent m c d * weyl m)⁻¹ * unipotent m a b * (unipotent m c d * weyl m)
              = (unipotent m c d * weyl m)⁻¹ *
                  (unipotent m a b * (unipotent m c d * weyl m *
                    (torus m κ * unipotent m e f))) *
                  (torus m κ * unipotent m e f)⁻¹ := by group
            _ = (unipotent m c d * weyl m)⁻¹ *
                  ((unipotent m c d * weyl m * (torus m κ * unipotent m e f)) *
                    unipotent m a b) *
                  (torus m κ * unipotent m e f)⁻¹ := by rw [hg_comm]
            _ = (torus m κ * unipotent m e f) * unipotent m a b *
                  (torus m κ * unipotent m e f)⁻¹ := by group
        rw [mul_inv_rev, weyl_inv] at this
        have h' : weyl m * (unipotent m c d)⁻¹ * unipotent m a b * unipotent m c d * weyl m =
            (torus m κ * unipotent m e f) * unipotent m a b *
              (torus m κ * unipotent m e f)⁻¹ := by
          rw [mul_assoc, mul_assoc] at this
          rw [mul_assoc, mul_assoc, mul_assoc]
          exact this
        rw [weyl_inv]
        rw [← h']
        simp only [mul_assoc]
      rw [h1]
      have hB_u : unipotent m a b ∈ borelSubgroup m :=
        unipotentSubgroup_le_borelSubgroup m (mem_unipotentSubgroup.mpr ⟨a, b, rfl⟩)
      have hB_t : torus m κ * unipotent m e f ∈ borelSubgroup m :=
        mem_borelSubgroup.mpr ⟨κ, e, f, rfl⟩
      exact mul_mem (mul_mem hB_t hB_u) (inv_mem hB_t)
    rw [hu'_eq] at hmem
    obtain ⟨ha0, hb0⟩ := (weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff m).mp hmem
    rcases hne with ha | hb
    · exact absurd ha0 ha
    · exact absurd (by simpa [ha0] using hb0) hb
  -- Now `g ∈ B = H U`, so `g = h(κ) * u(c, d)`.
  have hfg : g.val ∈ SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
    rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]; exact g.2
  obtain ⟨κ, c, d, hg_eq⟩ := SuzukiLieIndex.exists_eq_torus_mul_unipotent hfg hg03
  have hconj : torus m κ * (unipotent m c d * unipotent m a b * (unipotent m c d)⁻¹) *
      (torus m κ)⁻¹ = unipotent m a b := by
    have hg_comm : torus m κ * unipotent m c d * unipotent m a b =
        unipotent m a b * (torus m κ * unipotent m c d) := by
      rw [← hg_eq, hab]
      exact hcomm
    calc torus m κ * (unipotent m c d * unipotent m a b * (unipotent m c d)⁻¹) * (torus m κ)⁻¹
        = (torus m κ * unipotent m c d * unipotent m a b) * (torus m κ * unipotent m c d)⁻¹ := by
          group
      _ = (unipotent m a b * (torus m κ * unipotent m c d)) * (torus m κ * unipotent m c d)⁻¹ := by
          rw [hg_comm]
      _ = unipotent m a b := by group
  have huc : unipotent m c d * unipotent m a b * (unipotent m c d)⁻¹ =
      unipotent m a (b + c * a ^ 2 ^ (m + 1) + a * c ^ 2 ^ (m + 1)) := by
    rw [unipotent_inv, unipotent_mul_unipotent, unipotent_mul_unipotent]
    congr 1
    · linear_combination c * (CharTwo.two_eq_zero : (2 : GaloisField 2 (2 * m + 1)) = 0)
    · linear_combination (d + c * c ^ 2 ^ (m + 1)) *
        (CharTwo.two_eq_zero : (2 : GaloisField 2 (2 * m + 1)) = 0)
  rw [huc, torus_mul_unipotent_mul_torus_inv, unipotent_inj] at hconj
  have hκ1 : κ = 1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hne.resolve_left (not_not.mpr ha)
      have hb_eq := hconj.2
      simp only [ha, zero_pow (pow_ne_zero _ two_ne_zero), mul_zero, zero_mul, add_zero] at hb_eq
      have hpow_eq : (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) = 1 := by
        have h1 : b = b * (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) :=
          (div_eq_iff (pow_ne_zero _ κ.ne_zero)).mp hb_eq
        exact mul_left_cancel₀ hb (by simpa using h1.symm)
      have hpow_u : κ ^ 2 ^ (m + 1) = 1 := Units.ext (by simpa using hpow_eq)
      have hord_dvd1 : orderOf κ ∣ 2 ^ (m + 1) := orderOf_dvd_of_pow_eq_one hpow_u
      have hord_dvd2 : orderOf κ ∣ 2 ^ (2 * m + 1) - 1 := by
        have hc : Nat.card (GaloisField 2 (2 * m + 1))ˣ = 2 ^ (2 * m + 1) - 1 := by
          classical
          let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
            GaloisField.card 2 (2 * m + 1) (by omega)]
        rw [← hc]; exact orderOf_dvd_natCard κ
      have hgcd := Nat.dvd_gcd hord_dvd1 hord_dvd2
      rw [Nat.coprime_iff_gcd_eq_one.mp (suzuki_coprime_theta m)] at hgcd
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)
    · have ha_eq : (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) /
          (κ : GaloisField 2 (2 * m + 1)) ^ 2 = 1 :=
        mul_right_cancel₀ ha (by simpa using hconj.1)
      have hpow_eq : (κ : GaloisField 2 (2 * m + 1)) ^ (2 ^ (m + 1) - 2) = 1 := by
        have h2m : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
        rw [pow_sub₀ _ κ.ne_zero h2m, ← div_eq_mul_inv]
        exact ha_eq
      have hpow_u : κ ^ (2 ^ (m + 1) - 2) = 1 := Units.ext (by simpa using hpow_eq)
      have hord_dvd1 : orderOf κ ∣ 2 ^ (m + 1) - 2 := orderOf_dvd_of_pow_eq_one hpow_u
      have hord_dvd2 : orderOf κ ∣ 2 ^ (2 * m + 1) - 1 := by
        have hc : Nat.card (GaloisField 2 (2 * m + 1))ˣ = 2 ^ (2 * m + 1) - 1 := by
          classical
          let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
            GaloisField.card 2 (2 * m + 1) (by omega)]
        rw [← hc]; exact orderOf_dvd_natCard κ
      have hgcd := Nat.dvd_gcd hord_dvd1 hord_dvd2
      rw [Nat.coprime_iff_gcd_eq_one.mp (suzuki_coprime_theta_sub_two m hm)] at hgcd
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)
  rw [Subgroup.mem_subgroupOf, hg_eq, hκ1, map_one, one_mul]
  exact mem_unipotentSubgroup.mpr ⟨c, d, rfl⟩

/-- **Centralizer of any non-identity torus element equals the torus `H`.** -/
theorem centralizer_torus_eq_torusRange (hm : 1 ≤ m)
    {κ : (GaloisField 2 (2 * m + 1))ˣ} (hκ : κ ≠ 1) :
    Subgroup.centralizer {torusHom m κ} = (torusHom m).range := by
  classical
  have hvalid : (LieTypeIndex.suzuki m).Valid := by
    simpa [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff] using hm
  have hord_dvd_q : orderOf κ ∣ 2 ^ (2 * m + 1) - 1 := by
    let _ : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
    have hc : Fintype.card (GaloisField 2 (2 * m + 1))ˣ = 2 ^ (2 * m + 1) - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card,
        GaloisField.card 2 (2 * m + 1) (by omega)]
    rw [← hc]; exact orderOf_dvd_card
  have hord_ne1 : orderOf κ ≠ 1 := fun h1 ↦ hκ (orderOf_eq_one_iff.mp h1)
  have hne_pow : ∀ k : ℕ, Nat.Coprime k (2 ^ (2 * m + 1) - 1) → κ ^ k ≠ 1 := by
    intro k hcop hk
    have hd : orderOf κ ∣ Nat.gcd k (2 ^ (2 * m + 1) - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) hord_dvd_q
    rw [hcop.gcd_eq_one] at hd
    exact hord_ne1 (Nat.dvd_one.mp hd)
  have h2m : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
  have hcop2 : Nat.Coprime 2 (2 ^ (2 * m + 1) - 1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      obtain ⟨k, hk⟩ := (suzuki_orders_odd m).1; omega
  have hsub2 : ∀ {x : (GaloisField 2 (2 * m + 1))ˣ},
      x ^ (2 ^ (m + 1) - 2) = x ^ 2 ^ (m + 1) * x⁻¹ * x⁻¹ := by
    intro x
    have hmul : x ^ (2 ^ (m + 1) - 2) * x ^ 2 = x ^ 2 ^ (m + 1) := by
      rw [← pow_add, Nat.sub_add_cancel h2m]
    rw [← hmul]; group
  have hne01 : κ ≠ κ ^ 2 ^ (m + 1) * κ⁻¹ := fun h ↦
    hne_pow (2 ^ (m + 1) - 2) (suzuki_coprime_theta_sub_two m hm)
      (by rw [hsub2, mul_comm (κ ^ 2 ^ (m + 1) * κ⁻¹), ← h, inv_mul_cancel])
  have hne02 : κ ≠ κ * (κ ^ 2 ^ (m + 1))⁻¹ := fun h ↦
    hne_pow (2 ^ (m + 1)) (suzuki_coprime_theta m)
      (by
        have h1 : (κ ^ 2 ^ (m + 1))⁻¹ = 1 := by
          calc (κ ^ 2 ^ (m + 1))⁻¹ = κ⁻¹ * (κ * (κ ^ 2 ^ (m + 1))⁻¹) := by group
            _ = κ⁻¹ * κ := by rw [← h]
            _ = 1 := inv_mul_cancel κ
        exact inv_eq_one.mp h1)
  have hne03 : κ ≠ κ⁻¹ := fun h ↦ hne_pow 2 hcop2 (by
    rw [sq]; conv_lhs => arg 1; rw [h]
    exact inv_mul_cancel κ)
  have hne12 : κ ^ 2 ^ (m + 1) * κ⁻¹ ≠ κ * (κ ^ 2 ^ (m + 1))⁻¹ := fun h ↦
    hne_pow (2 * (2 ^ (m + 1) - 1)) (hcop2.mul_left (suzuki_coprime_theta_sub_one m)) (by
      rw [show 2 * (2 ^ (m + 1) - 1) = (2 ^ (m + 1) - 1) * 2 from mul_comm _ _, pow_mul, sq]
      have h1 : κ ^ (2 ^ (m + 1) - 1) = κ ^ 2 ^ (m + 1) * κ⁻¹ := by
        calc κ ^ (2 ^ (m + 1) - 1) = κ ^ (2 ^ (m + 1) - 1) * κ * κ⁻¹ := by group
          _ = κ ^ (2 ^ (m + 1) - 1 + 1) * κ⁻¹ := by rw [← pow_succ]
          _ = κ ^ 2 ^ (m + 1) * κ⁻¹ := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
      rw [h1]
      calc (κ ^ 2 ^ (m + 1) * κ⁻¹) * (κ ^ 2 ^ (m + 1) * κ⁻¹)
          = (κ ^ 2 ^ (m + 1) * κ⁻¹) * (κ * (κ ^ 2 ^ (m + 1))⁻¹) := by rw [← h]
        _ = 1 := by group)
  have hne13 : κ ^ 2 ^ (m + 1) * κ⁻¹ ≠ κ⁻¹ := fun h ↦
    hne_pow (2 ^ (m + 1)) (suzuki_coprime_theta m)
      (by
        calc κ ^ 2 ^ (m + 1) = (κ ^ 2 ^ (m + 1) * κ⁻¹) * κ := by group
          _ = κ⁻¹ * κ := by rw [h]
          _ = 1 := inv_mul_cancel κ)
  have hne23 : κ * (κ ^ 2 ^ (m + 1))⁻¹ ≠ κ⁻¹ := fun h ↦
    hne_pow (2 ^ (m + 1) - 2) (suzuki_coprime_theta_sub_two m hm)
      (by
        have hinv1 : (κ ^ (2 ^ (m + 1) - 2))⁻¹ = 1 := by
          rw [hsub2]
          calc (κ ^ 2 ^ (m + 1) * κ⁻¹ * κ⁻¹)⁻¹
              = κ * (κ * (κ ^ 2 ^ (m + 1))⁻¹) := by group
            _ = κ * κ⁻¹ := by rw [h]
            _ = 1 := mul_inv_cancel κ
        exact inv_eq_one.mp hinv1)
  have hdiag_inj : Function.Injective
      (![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] : Fin 4 → _) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [] at hij
    · rfl
    · exact absurd hij hne01
    · exact absurd hij hne02
    · exact absurd hij hne03
    · exact absurd hij.symm hne01
    · rfl
    · exact absurd hij hne12
    · exact absurd hij hne13
    · exact absurd hij.symm hne02
    · exact absurd hij.symm hne12
    · rfl
    · exact absurd hij hne23
    · exact absurd hij.symm hne03
    · exact absurd hij.symm hne13
    · exact absurd hij.symm hne23
    · rfl
  ext g
  constructor
  · intro hg
    have hcomm : (torus m κ : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) *
        (g.val : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) =
        (g.val : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) *
          (torus m κ : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) := by
      have hsub : (torusHom m κ * g).val = (g * torusHom m κ).val :=
        congrArg Subtype.val ((Subgroup.mem_centralizer_singleton_iff.mp hg).symm.eq)
      exact congrArg Units.val hsub
    have hoff : ∀ i j : Fin 4, i ≠ j →
        ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
          Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) i j = 0 := by
      intro i j hij
      have htorus_eq : torusMatrix m κ =
          Matrix.diagonal (fun k : Fin 4 ↦
            ((![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] k) :
              GaloisField 2 (2 * m + 1))) := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [torusMatrix_apply]
      have hentry := congr_fun₂ hcomm i j
      rw [coe_torus, htorus_eq, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have hne_d : (![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] i :
            GaloisField 2 (2 * m + 1)) ≠
          (![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] j :
            GaloisField 2 (2 * m + 1)) :=
        fun h ↦ hij (hdiag_inj (Units.ext h))
      have hmul : ((![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] i :
            GaloisField 2 (2 * m + 1)) -
          (![κ, κ ^ 2 ^ (m + 1) * κ⁻¹, κ * (κ ^ 2 ^ (m + 1))⁻¹, κ⁻¹] j :
            GaloisField 2 (2 * m + 1))) *
          ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
            Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) i j = 0 := by
        linear_combination hentry
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne_d)
    have hfg : g.val ∈ SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
      rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]; exact g.2
    obtain ⟨μ, a, b, hg_eq⟩ := SuzukiLieIndex.exists_eq_torus_mul_unipotent hfg
      (hoff 0 3 (by decide))
    have h10 : ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
        Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 1 0 = 0 := hoff 1 0 (by decide)
    have h31 : ((g.val : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
        Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 3 1 = 0 := hoff 3 1 (by decide)
    rw [hg_eq] at h10 h31
    simp only [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply, Fin.sum_univ_four,
      torusMatrix_apply, unipotentMatrix_apply, Matrix.diagonal_apply] at h10 h31
    have ha0 : a = 0 := by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add] at h10
      exact (mul_eq_zero.mp h10).resolve_left (mul_ne_zero (pow_ne_zero _ μ.ne_zero)
        (inv_ne_zero μ.ne_zero))
    have hb0 : b = 0 := by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add] at h31
      exact (mul_eq_zero.mp h31).resolve_left (inv_ne_zero μ.ne_zero)
    exact ⟨μ, Subtype.ext (by simp [hg_eq, ha0, hb0, torusHom])⟩
  · rintro ⟨μ, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.all μ κ).map (torusHom m))

/-- Every unipotent element `u(a, b)` satisfies `u(a, b)^2 = u(0, a * a^(2^(m+1)))`. -/
lemma unipotent_sq (a b : GaloisField 2 (2 * m + 1)) :
    unipotent m a b ^ 2 = unipotent m 0 (a * a ^ 2 ^ (m + 1)) := by
  rw [sq, unipotent_mul_unipotent, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add]

/-- Every unipotent element `u(a, b)` has fourth power `1`. -/
lemma unipotent_pow_four (a b : GaloisField 2 (2 * m + 1)) :
    unipotent m a b ^ 4 = 1 := by
  have h4 : unipotent m a b ^ 4 = (unipotent m a b ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4, unipotent_sq, unipotent_sq]
  simp [unipotent_zero_zero]

/-- Every non-identity element of the unipotent subgroup `U` has order `2` (if `a = 0`) or `4`
(if `a ≠ 0`). -/
lemma orderOf_unipotent_eq_two_or_four (a b : GaloisField 2 (2 * m + 1)) (hne : a ≠ 0 ∨ b ≠ 0) :
    orderOf (unipotent m a b) = 2 ∨ orderOf (unipotent m a b) = 4 := by
  by_cases ha : a = 0
  · left
    have hb : b ≠ 0 := hne.resolve_left (not_not.mpr ha)
    have h2 : unipotent m a b ^ 2 = 1 := by simp [unipotent_sq, ha, unipotent_zero_zero]
    have h1 : unipotent m a b ≠ 1 := fun h ↦ by
      have := (unipotent_inj (n := m)).mp (h.trans (unipotent_zero_zero (n := m)).symm)
      exact hb this.2
    exact orderOf_eq_prime h2 h1
  · right
    have h4 : unipotent m a b ^ 4 = 1 := unipotent_pow_four m a b
    have h2ne : unipotent m a b ^ 2 ≠ 1 := fun h ↦ by
      rw [unipotent_sq, ← unipotent_zero_zero, unipotent_inj] at h
      have hmul := h.2
      rcases mul_eq_zero.mp hmul with h1 | h1
      · exact ha h1
      · exact ha (eq_zero_of_pow_eq_zero h1)
    have hdvd : orderOf (unipotent m a b) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hne1 : orderOf (unipotent m a b) ≠ 1 := fun h1 ↦
      h2ne (by rw [orderOf_eq_one_iff.mp h1, one_pow])
    have hne2 : orderOf (unipotent m a b) ≠ 2 := fun h2 ↦ by
      have hpo : unipotent m a b ^ orderOf (unipotent m a b) = 1 := pow_orderOf_eq_one _
      rw [h2] at hpo
      exact h2ne hpo
    have hle : orderOf (unipotent m a b) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf (unipotent m a b)
    · exact absurd hdvd (by decide)
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exact absurd hdvd (by decide)
    · rfl

/-- **Theorem 5.4 (`Sz(q)`, `q - 1` factor on `SuzukiLieIndex.Group`)**: transported across
`TauCeti.SuzukiLieIndex.groupEquivSuzukiGroup`. -/
theorem isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiLieGroup
    (hm : 1 ≤ m)
    (hvalid : (LieTypeIndex.suzuki m).Valid)
    (hPCG : IsPCG (SuzukiLieIndex.of m hvalid).Group) :
    (2 ^ (2 * m + 1) - 1).IsPrimePowOrSemiprime := by
  let _ := hm
  let e := SuzukiLieIndex.groupEquivSuzukiGroup m hvalid
  exact isPrimePowOrSemiprime_sub_one_of_isPCG_suzukiGroup m
    (hPCG.of_injective e.symm.toMonoidHom e.symm.injective)

end Structure

end Papers.arxiv_2106_14217
