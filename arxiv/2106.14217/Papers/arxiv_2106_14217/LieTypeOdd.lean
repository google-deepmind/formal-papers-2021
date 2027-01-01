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
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.LieTypeFinite
public import TauCeti.GroupTheory.SpecificGroups.CFSG.OrdinarySteinberg
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.ClosedRootSubgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.Square

import Papers.arxiv_2106_14217.Minimal

/-!
# Odd-Characteristic Untwisted Groups of Lie Type (`arXiv:2106.14217` §§5.2–5.3, Theorem 5.7)

A single uniform proof using `not_isPCG_of_commute_two` shows that **every** untwisted finite
simple group of Lie type of rank `≥ 2` in odd characteristic `p ≥ 3` is not a power-cograph group:

* `B_l(q)` (`l ≥ 3`), `D_l(q)` (`l ≥ 4`), `F_4(q)`, `E_6(q)`, `E_7(q)`, `E_8(q)`, and `G_2(q)`
  (Theorem 5.7, odd `q`).
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti

/-- Abstract group-theoretic core of the odd-characteristic Lie-type obstruction: inside a finite
quotient `C / Z(C)` of `C = [FP, FP]`, elements `x, y, y', z ∈ C` with `x^2 = 1`, `y^p = y'^p = 1`,
`x` commuting with `y, y'` but not `z`, and `y, y'` not commuting yield `¬ IsPCG (C / Z(C))`. -/
private lemma not_isPCG_commutator_mod_center
    {FP : Type*} [Group FP] {p : ℕ} (hp : p.Prime) (hp_ne_two : p ≠ 2)
    (hfin : Finite (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)))
    {xF yF y'F zF : FP}
    (hxC : xF ∈ commutator FP) (hyC : yF ∈ commutator FP)
    (hy'C : y'F ∈ commutator FP) (hzC : zF ∈ commutator FP)
    (hx_sq : xF ^ 2 = 1) (hy_p : yF ^ p = 1) (hy'_p : y'F ^ p = 1)
    (hxy : Commute xF yF) (hxy' : Commute xF y'F)
    (hxz : ¬ Commute xF zF) (hyy' : ¬ Commute yF y'F) :
    ¬ IsPCG (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)) := by
  let _ := hfin
  have : Fact p.Prime := ⟨hp⟩
  let x : ↥(commutator FP) := ⟨xF, hxC⟩
  let y : ↥(commutator FP) := ⟨yF, hyC⟩
  let y' : ↥(commutator FP) := ⟨y'F, hy'C⟩
  let z : ↥(commutator FP) := ⟨zF, hzC⟩
  let qHom : ↥(commutator FP) →* (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)) :=
    QuotientGroup.mk' (Subgroup.center ↥(commutator FP))
  have hnc_x : x ∉ Subgroup.center ↥(commutator FP) := fun hc ↦
    hxz (congrArg Subtype.val ((Subgroup.mem_center_iff.mp hc z).symm))
  have hnc_y : y ∉ Subgroup.center ↥(commutator FP) := fun hc ↦
    hyy' (congrArg Subtype.val ((Subgroup.mem_center_iff.mp hc y').symm))
  have hnc_y' : y' ∉ Subgroup.center ↥(commutator FP) := fun hc ↦
    hyy' (congrArg Subtype.val (Subgroup.mem_center_iff.mp hc y))
  have hne : ∀ g : ↥(commutator FP), g ∉ Subgroup.center ↥(commutator FP) → qHom g ≠ 1 :=
    fun g hg h1 ↦ hg ((QuotientGroup.eq_one_iff g).mp h1)
  have hord_x : orderOf (qHom x) = 2 :=
    orderOf_eq_prime (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hx_sq)) (hne x hnc_x)
  have hord_y : orderOf (qHom y) = p :=
    orderOf_eq_prime (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hy_p)) (hne y hnc_y)
  have hord_y' : orderOf (qHom y') = p :=
    orderOf_eq_prime (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hy'_p)) (hne y' hnc_y')
  have hy_not_mem : qHom y ∉ Subgroup.zpowers (qHom y') := fun hmem ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hcent : y' ^ m * y⁻¹ ∈ Subgroup.center ↥(commutator FP) := by
      have h1 : qHom (y' ^ m * y⁻¹) = 1 := by
        rw [map_mul, map_zpow, map_inv, hm, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff _).mp h1
    have hcomm_pow : Commute (y'F ^ m) yF := by
      have hc : (y'F ^ m * yF⁻¹) * yF = yF * (y'F ^ m * yF⁻¹) :=
        congrArg Subtype.val ((Subgroup.mem_center_iff.mp hcent y).symm)
      rw [Commute, SemiconjBy]
      calc y'F ^ m * yF = (y'F ^ m * yF⁻¹) * yF * yF := by group
        _ = yF * (y'F ^ m * yF⁻¹) * yF := by rw [hc]
        _ = yF * y'F ^ m := by group
    have hnot_dvd : ¬ ((p : ℤ) ∣ m) := fun ⟨t, ht⟩ ↦ by
      have : qHom y' ^ m = 1 := by
        rw [ht, zpow_mul, zpow_natCast, ← hord_y', pow_orderOf_eq_one, one_zpow]
      rw [this] at hm
      exact hne y hnc_y hm.symm
    have hcop : Nat.Coprime m.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ hnot_dvd (Int.natCast_dvd.mpr hd)).symm
    have hab := Int.gcd_eq_gcd_ab m p
    set a := Int.gcdA m p
    set b := Int.gcdB m p
    have hg1 : Int.gcd m p = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hg1, Nat.cast_one] at hab
    have hy'_eq : y'F = (y'F ^ m) ^ a := by
      calc y'F = y'F ^ (1 : ℤ) := (zpow_one y'F).symm
        _ = y'F ^ (m * a + (p : ℤ) * b) := by rw [← hab]
        _ = (y'F ^ m) ^ a * (y'F ^ p) ^ b := by rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast]
        _ = (y'F ^ m) ^ a := by rw [hy'_p, one_zpow, mul_one]
    have hc : Commute y'F yF := by
      rw [hy'_eq]
      exact hcomm_pow.zpow_left a
    exact hyy' hc.symm
  exact not_isPCG_of_commute_two Nat.prime_two hp hp_ne_two.symm hord_x hord_y hord_y'
    ((show Commute x y from Subtype.ext hxy).map qHom)
    ((show Commute x y' from Subtype.ext hxy').map qHom)
    hy_not_mem

private lemma torusCharacter_mulSingle_neg_one_simpleRoot
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R]
    (i j : Fin t.rank) (hodd : Odd (t.cartanMatrix i j)) :
    (torusCharacter (Pi.mulSingle j (-1 : Rˣ))
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) : R) = -1 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) j (-1) r) ^
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) r) : Rˣ) =
      (-1 : Rˣ) ^ ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) j) := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcart : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) j = t.cartanMatrix i j :=
    by simp
  rw [hprod, hcart, hodd.neg_one_zpow, Units.val_neg, Units.val_one]

private lemma torusCharacter_mulSingle_neg_one_simpleRoot_self
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R] (i : Fin t.rank) :
    (torusCharacter (Pi.mulSingle i (-1 : Rˣ))
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) : R) = 1 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) i (-1) r) ^
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) r) : Rˣ) =
      (-1 : Rˣ) ^ ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcart : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) i = 2 := by simp
  rw [hprod, hcart]; norm_num

private lemma torusCharacter_mulSingle_neg_one_neg_simpleRoot_self
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R] (i : Fin t.rank) :
    (torusCharacter (Pi.mulSingle i (-1 : Rˣ))
      (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) : R) = 1 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) i (-1) r) ^
      ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) r) : Rˣ) =
      (-1 : Rˣ) ^ ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcart : (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) i = -2 := by simp
  rw [hprod, hcart]; norm_num

private lemma torusCharacter_mulSingle_neg_one_neg_simpleRoot
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R]
    (i j : Fin t.rank) (hodd : Odd (t.cartanMatrix i j)) :
    (torusCharacter (Pi.mulSingle j (-1 : Rˣ))
      (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) : R) = -1 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) j (-1) r) ^
      ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) r) : Rˣ) =
      (-1 : Rˣ) ^ ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) j) := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcart : (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) j =
      -t.cartanMatrix i j := by simp
  rw [hprod, hcart, hodd.neg.neg_one_zpow, Units.val_neg, Units.val_one]

/-- **Generic odd-characteristic obstruction on diagram-fixed nodes**: works for both untwisted
families (`d.diagramPerm = 1`) and graph-twisted families (`²D_l`, `²E₆`) whenever two Bourbaki
nodes `i, k` are fixed by `d.diagramPerm` and have odd off-diagonal Cartan entries `A_{i,k}` and
`A_{k,i}`. -/
theorem not_isPCG_geckCandidate_of_odd_char_fixed
    (d : GraphTwistedIndex)
    (hp_odd : Odd d.1.characteristic)
    (i k : Fin d.1.rank)
    (hfix_i : d.diagramPerm i = i) (hfix_k : d.diagramPerm k = k)
    (hik : Odd (d.1.dynkinType.cartanMatrix i k))
    (hki : Odd (d.1.dynkinType.cartanMatrix k i))
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  classical
  set p : ℕ := d.1.characteristic
  have hp : p.Prime := d.1.characteristic_prime
  have hp_ne_two : p ≠ 2 := by rintro h2; exact absurd hp_odd (by rw [h2]; decide)
  have hchar : CharP d.1.Closure p := by
    simpa [p] using (inferInstance : CharP d.1.Closure d.1.characteristic)
  have htwo_ne : (2 : d.1.Closure) ≠ 0 := fun h0 ↦
    hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff d.1.Closure p 2).mp (by simpa using h0)))
  have hneg_one_ne_one : (-1 : d.1.Closure) ≠ 1 := fun h ↦
    htwo_ne (by linear_combination -h)
  have hq_odd : Odd d.1.fieldOrder := by
    rw [d.1.fieldOrder_eq_characteristic_pow]; exact hp_odd.pow
  let rootPt (r : Fin d.1.rank ⊕ Fin d.1.rank) : Multiplicative d.1.Closure →* d.1.GeckGroup :=
    d.1.geckRootSubgroup r
  let xG : d.1.GeckGroup := d.1.geckWeightTorus (Pi.mulSingle i (-1))
  let sKG : d.1.GeckGroup := d.1.geckWeightTorus (Pi.mulSingle k (-1))
  let yG : d.1.GeckGroup := rootPt (.inl i) (Multiplicative.ofAdd 1)
  let y'G : d.1.GeckGroup := rootPt (.inr i) (Multiplicative.ofAdd 1)
  let zG : d.1.GeckGroup := rootPt (.inl k) (Multiplicative.ofAdd 1)
  let niG : d.1.GeckGroup :=
    d.1.dynkinType.geckSimpleWeylPoint d.1.dynkinType_valid i d.1.Closure
  have hmem_neg1 : ∀ j : Fin d.1.rank, d.diagramPerm j = j →
      d.1.geckWeightTorus (Pi.mulSingle j (-1)) ∈ fixedSubgroup d.geckSteinberg := fun j hfj ↦ by
    refine d.geckWeightTorus_mem_fixedSubgroup_geckSteinberg _ fun r ↦ ?_
    have hiff : d.diagramPerm⁻¹ r = j ↔ r = j := by
      constructor
      · intro h; have := congrArg d.diagramPerm h; simpa [hfj] using this
      · intro h; subst h; exact (Equiv.Perm.inv_eq_iff_eq).mpr hfj.symm
    by_cases hr : r = j
    · subst hr; rw [hiff.mpr rfl]; simp [hq_odd.neg_one_pow]
    · rw [Pi.mulSingle_eq_of_ne hr, Pi.mulSingle_eq_of_ne (mt hiff.mp hr), one_pow]
  have hroot_fix : ∀ r : Fin d.1.rank ⊕ Fin d.1.rank,
      DynkinType.diagramRootGeneratorPerm d.diagramPerm r = r →
      ∀ u : d.1.Closure, u ^ d.1.fieldOrder = u →
      rootPt r (Multiplicative.ofAdd u) ∈ fixedSubgroup d.geckSteinberg := fun r hfr u hu ↦ by
    rw [mem_fixedSubgroup, d.geckSteinberg_geckRootSubgroup, hfr]
    change d.1.geckRootSubgroup r (Multiplicative.ofAdd (u ^ d.1.fieldOrder)) = _
    rw [hu]
  have hfr_inli : DynkinType.diagramRootGeneratorPerm d.diagramPerm (.inl i) = .inl i := by
    rw [DynkinType.diagramRootGeneratorPerm_apply_inl, hfix_i]
  have hfr_inri : DynkinType.diagramRootGeneratorPerm d.diagramPerm (.inr i) = .inr i := by
    rw [DynkinType.diagramRootGeneratorPerm_apply_inr, hfix_i]
  have hfr_inlk : DynkinType.diagramRootGeneratorPerm d.diagramPerm (.inl k) = .inl k := by
    rw [DynkinType.diagramRootGeneratorPerm_apply_inl, hfix_k]
  have htwo_pow_q : (2 : d.1.Closure) ^ d.1.fieldOrder = (2 : d.1.Closure) := by
    rw [d.1.fieldOrder_eq_characteristic_pow]
    have hpow : ∀ n : ℕ, (2 : d.1.Closure) ^ (p ^ n) = (2 : d.1.Closure) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, ih]
        have hmap := congrArg (ZMod.castHom (dvd_refl p) d.1.Closure) (ZMod.pow_card (2 : ZMod p))
        simpa only [map_pow, map_ofNat] using hmap
    exact hpow d.1.fieldExponent
  have hhalf_fix : (-(2⁻¹ : d.1.Closure)) ^ d.1.fieldOrder = -(2⁻¹ : d.1.Closure) := by
    rw [neg_pow, hq_odd.neg_one_pow, neg_mul, one_mul, inv_pow, htwo_pow_q]
  have hroot_inj : ∀ r : Fin d.1.rank ⊕ Fin d.1.rank, Function.Injective (rootPt r) :=
    fun r u v huv ↦ by
      refine d.1.dynkinType.geckRootSubgroupPoints_injective d.1.dynkinType_valid r d.1.Closure ?_
      have h1 := congrArg (fun g : d.1.GeckGroup ↦
        (g : Matrix.GeneralLinearGroup
          (Fin (d.1.dynkinType.geckDim d.1.dynkinType_valid)) d.1.Closure)) huv
      simp only [rootPt, ValidLieTypeIndex.coe_geckRootSubgroup] at h1
      apply Subtype.ext
      rw [d.1.dynkinType.coe_geckRootSubgroupPoints, d.1.dynkinType.coe_geckRootSubgroupPoints]
      exact h1
  have hroot_pow_p : ∀ r : Fin d.1.rank ⊕ Fin d.1.rank, ∀ u : d.1.Closure,
      rootPt r (Multiplicative.ofAdd u) ^ p = 1 := fun r u ↦ by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      ofAdd_zero, map_one]
  have hx_sq : xG ^ 2 = 1 := by
    rw [show xG = d.1.geckWeightTorus (Pi.mulSingle i (-1)) from rfl,
      ← map_pow d.1.geckWeightTorus, ← Pi.mulSingle_pow, neg_one_sq, Pi.mulSingle_one, map_one]
  have hx_conj_z : xG * zG * xG⁻¹ = rootPt (.inl k) (Multiplicative.ofAdd (-1)) := by
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex k
      (Pi.mulSingle i (-1)) (Multiplicative.ofAdd 1)
    rw [torusCharacter_mulSingle_neg_one_simpleRoot _ _ _ k i hki] at h
    simp [xG, zG, rootPt, h]
  have hx_not_comm_z : ¬ Commute xG zG := fun hc ↦ by
    have hconj : xG * zG * xG⁻¹ = zG := by rw [hc.eq, mul_inv_cancel_right]
    rw [hx_conj_z] at hconj
    exact hneg_one_ne_one (Multiplicative.ofAdd.injective (hroot_inj (.inl k) hconj))
  have hx_ne_one : xG ≠ 1 := fun h1 ↦ hx_not_comm_z (h1 ▸ Commute.one_left zG)
  have hx_comm_y : Commute xG yG := by
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex i
      (Pi.mulSingle i (-1)) (Multiplicative.ofAdd 1)
    rw [torusCharacter_mulSingle_neg_one_simpleRoot_self] at h
    simp [xG, yG, rootPt] at h ⊢
  have hx_comm_y' : Commute xG y'G := by
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_neg_root_simpleIndex i
      (Pi.mulSingle i (-1)) (Multiplicative.ofAdd 1)
    rw [torusCharacter_mulSingle_neg_one_neg_simpleRoot_self] at h
    simp [xG, y'G, rootPt] at h ⊢
  have hni_def : niG = yG * y'G⁻¹ * yG := by
    have hdef := d.1.dynkinType.geckSimpleWeylPoint_eq_mul d.1.dynkinType_valid i d.1.Closure
    have hy_eq : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inl i) d.1.Closure
        (Multiplicative.ofAdd 1) = yG := Subtype.ext (by
      rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
      exact (d.1.coe_geckRootSubgroup (.inl i) (Multiplicative.ofAdd 1)).symm)
    have hy'_eq : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inr i) d.1.Closure
        (Multiplicative.ofAdd (-1)) = y'G⁻¹ := Subtype.ext (by
      have hinv : y'G⁻¹ = rootPt (.inr i) (Multiplicative.ofAdd (-1)) := by
        rw [← map_inv]; rfl
      rw [hinv, d.1.dynkinType.coe_geckRootSubgroupPoints]
      exact (d.1.coe_geckRootSubgroup (.inr i) (Multiplicative.ofAdd (-1))).symm)
    exact hdef.trans (by rw [hy_eq, hy'_eq])
  have hni_sq : niG ^ 2 = xG :=
    (d.1.dynkinType.geckSimpleWeylPoint_sq d.1.dynkinType_valid i d.1.Closure).trans
      (Subtype.ext (by
        rw [d.1.dynkinType.coe_geckWeightTorusPoints]
        exact (d.1.coe_geckWeightTorus (Pi.mulSingle i (-1))).symm))
  have hy_not_comm_y' : ¬ Commute yG y'G := fun hcomm ↦ by
    have hni_eq : niG = yG ^ 2 * y'G⁻¹ := by
      rw [hni_def, mul_assoc, hcomm.inv_right.symm.eq, ← mul_assoc, sq]
    have hcomm2 : Commute (yG ^ 2) y'G⁻¹ := (hcomm.pow_left 2).inv_right
    have hx_pow_p_one : xG ^ p = 1 := by
      rw [← hni_sq, hni_eq, ← pow_mul, mul_comm 2 p, pow_mul, hcomm2.mul_pow,
        ← pow_mul, mul_comm 2 p, pow_mul, hroot_pow_p (.inl i) 1, one_pow, one_mul,
        inv_pow, hroot_pow_p (.inr i) 1, inv_one, one_pow]
    obtain ⟨t, ht⟩ := hp_odd
    exact hx_ne_one (by
      calc xG = xG ^ p := by rw [ht, pow_add, pow_mul, hx_sq, one_pow, one_mul, pow_one]
        _ = 1 := hx_pow_p_one)
  let FP := fixedSubgroup d.geckSteinberg
  let xF : FP := ⟨xG, hmem_neg1 i hfix_i⟩
  let sKF : FP := ⟨sKG, hmem_neg1 k hfix_k⟩
  let yF : FP := ⟨yG, hroot_fix (.inl i) hfr_inli 1 (one_pow _)⟩
  let y'F : FP := ⟨y'G, hroot_fix (.inr i) hfr_inri 1 (one_pow _)⟩
  let zF : FP := ⟨zG, hroot_fix (.inl k) hfr_inlk 1 (one_pow _)⟩
  let mkComm (r : Fin d.1.rank ⊕ Fin d.1.rank)
      (hfr : DynkinType.diagramRootGeneratorPerm d.diagramPerm r = r) (s : FP)
      (hc : s.val * rootPt r (Multiplicative.ofAdd (-(2⁻¹ : d.1.Closure))) * s.val⁻¹ =
        rootPt r (Multiplicative.ofAdd (-(-(2⁻¹ : d.1.Closure))))) :
      (⟨rootPt r (Multiplicative.ofAdd 1), hroot_fix r hfr 1 (one_pow _)⟩ : FP) ∈
        commutator FP := by
    let u0 : d.1.Closure := -(2⁻¹ : d.1.Closure)
    have hadd : -u0 + -u0 = 1 := by simp only [u0, neg_neg]; field_simp; ring
    have hw : rootPt r (Multiplicative.ofAdd u0) ∈ FP := hroot_fix r hfr u0 hhalf_fix
    have hcw : s * ⟨_, hw⟩ * s⁻¹ * (⟨_, hw⟩ : FP)⁻¹ = ⟨_, hroot_fix r hfr 1 (one_pow _)⟩ := by
      apply Subtype.ext
      change s.val * rootPt r (Multiplicative.ofAdd u0) * s.val⁻¹ *
        (rootPt r (Multiplicative.ofAdd u0))⁻¹ = rootPt r (Multiplicative.ofAdd 1)
      rw [hc, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, hadd]
    exact hcw ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top _)
  have hyC : yF ∈ commutator FP := mkComm (.inl i) hfr_inli sKF (by
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex i
      (Pi.mulSingle k (-1)) (Multiplicative.ofAdd (-(2⁻¹ : d.1.Closure)))
    rw [torusCharacter_mulSingle_neg_one_simpleRoot _ _ _ i k hik, neg_one_mul] at h; exact h)
  have hy'C : y'F ∈ commutator FP := mkComm (.inr i) hfr_inri sKF (by
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_neg_root_simpleIndex i
      (Pi.mulSingle k (-1)) (Multiplicative.ofAdd (-(2⁻¹ : d.1.Closure)))
    rw [torusCharacter_mulSingle_neg_one_neg_simpleRoot _ _ _ i k hik, neg_one_mul] at h; exact h)
  have hzC : zF ∈ commutator FP := mkComm (.inl k) hfr_inlk xF (by
    have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex k
      (Pi.mulSingle i (-1)) (Multiplicative.ofAdd (-(2⁻¹ : d.1.Closure)))
    rw [torusCharacter_mulSingle_neg_one_simpleRoot _ _ _ k i hki, neg_one_mul] at h; exact h)
  have hxC : xF ∈ commutator FP := by
    have heq : xF = (yF * y'F⁻¹ * yF) ^ 2 :=
      Subtype.ext (by change xG = (yG * y'G⁻¹ * yG) ^ 2; rw [← hni_def, hni_sq])
    rw [heq]; exact pow_mem (mul_mem (mul_mem hyC (inv_mem hy'C)) hyC) 2
  exact not_isPCG_commutator_mod_center hp hp_ne_two hfin hxC hyC hy'C hzC
    (Subtype.ext hx_sq) (Subtype.ext (hroot_pow_p (.inl i) 1))
    (Subtype.ext (hroot_pow_p (.inr i) 1))
    (Subtype.ext hx_comm_y) (Subtype.ext hx_comm_y')
    (fun h ↦ hx_not_comm_z (congrArg Subtype.val h))
    (fun h ↦ hy_not_comm_y' (congrArg Subtype.val h))

/-- **Generic odd-characteristic obstruction** for `FixedPointCandidate d.geckSteinberg` on any
untwisted `GraphTwistedIndex` of rank `≥ 2` having two Bourbaki nodes `i, k` with odd off-diagonal
Cartan entries `A_{i,k}` and `A_{k,i}`. -/
theorem not_isPCG_geckCandidate_of_odd_char
    (d : GraphTwistedIndex) (hdiag : d.diagramPerm = 1)
    (hp_odd : Odd d.1.characteristic)
    (i k : Fin d.1.rank)
    (hik : Odd (d.1.dynkinType.cartanMatrix i k))
    (hki : Odd (d.1.dynkinType.cartanMatrix k i))
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) :=
  not_isPCG_geckCandidate_of_odd_char_fixed d hp_odd i k
    (by rw [hdiag]; rfl) (by rw [hdiag]; rfl) hik hki hfin

private theorem not_isPCG_of_dynkinType_eq
    (d : GraphTwistedIndex) (hdiag : d.diagramPerm = 1)
    (hp_odd : Odd d.1.characteristic)
    (t : DynkinType) (ht : d.1.dynkinType = t)
    (i k : Fin t.rank)
    (hik : Odd (t.cartanMatrix i k))
    (hki : Odd (t.cartanMatrix k i))
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  have hrank : d.1.rank = t.rank := congrArg DynkinType.rank ht
  have heq : ∀ a b : Fin t.rank,
      d.1.dynkinType.cartanMatrix (a.cast hrank.symm) (b.cast hrank.symm) =
        t.cartanMatrix a b := fun a b ↦ by
    cases ht; rfl
  exact not_isPCG_geckCandidate_of_odd_char d hdiag hp_odd
    (i.cast hrank.symm) (k.cast hrank.symm)
    (heq i k ▸ hik) (heq k i ▸ hki) hfin

/-- **Theorem 5.7 (odd `q`)**: for every odd prime power `q`, `G₂(q)` (`FixedPointCandidate
d.geckSteinberg`) is not a power-cograph group. -/
theorem not_isPCG_G2_of_odd_char {q : PrimePower} (hv : (LieTypeIndex.G2 q).Valid)
    (hp_odd : Odd (LieTypeIndex.G2 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.G2 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.G2 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.G2 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_G2 hv) hp_odd .G2 rfl
    (0 : Fin 2) (1 : Fin 2)
    (by simp [DynkinType.cartanMatrix_G2, CartanMatrix.G₂])
    (by simp only [Fin.isValue, DynkinType.cartanMatrix_G2, Matrix.transpose_apply, CartanMatrix.G₂,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; decide)
    hfin

/-- **Section 5.3 (odd `q`)**: for every odd prime power `q`, `F₄(q)` is not a power-cograph
group. -/
theorem not_isPCG_F4_of_odd_char {q : PrimePower} (hv : (LieTypeIndex.F4 q).Valid)
    (hp_odd : Odd (LieTypeIndex.F4 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_F4 hv) hp_odd .F4 rfl
    (0 : Fin 4) (1 : Fin 4)
    (by simp [DynkinType.cartanMatrix_F4, CartanMatrix.F₄])
    (by simp [DynkinType.cartanMatrix_F4, CartanMatrix.F₄])
    hfin

/-- **Section 5.3 (odd `q`)**: for every odd prime power `q`, `E₆(q)` is not a power-cograph
group. -/
theorem not_isPCG_E6_of_odd_char {q : PrimePower} (hv : (LieTypeIndex.E6 q).Valid)
    (hp_odd : Odd (LieTypeIndex.E6 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E6 hv) hp_odd .E6 rfl
    (0 : Fin 6) (2 : Fin 6)
    (by simp [DynkinType.cartanMatrix_E6, CartanMatrix.E])
    (by simp [DynkinType.cartanMatrix_E6, CartanMatrix.E])
    hfin

/-- **Section 5.3 (odd `q`)**: for every odd prime power `q`, `E₇(q)` is not a power-cograph
group. -/
theorem not_isPCG_E7_of_odd_char {q : PrimePower} (hv : (LieTypeIndex.E7 q).Valid)
    (hp_odd : Odd (LieTypeIndex.E7 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E7 hv) hp_odd .E7 rfl
    (0 : Fin 7) (2 : Fin 7)
    (by simp [DynkinType.cartanMatrix_E7, CartanMatrix.E])
    (by simp [DynkinType.cartanMatrix_E7, CartanMatrix.E])
    hfin

/-- **Section 5.3 (odd `q`)**: for every odd prime power `q`, `E₈(q)` is not a power-cograph
group. -/
theorem not_isPCG_E8_of_odd_char {q : PrimePower} (hv : (LieTypeIndex.E8 q).Valid)
    (hp_odd : Odd (LieTypeIndex.E8 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E8 hv) hp_odd .E8 rfl
    (0 : Fin 8) (2 : Fin 8)
    (by simp [DynkinType.cartanMatrix_E8, CartanMatrix.E])
    (by simp [DynkinType.cartanMatrix_E8, CartanMatrix.E])
    hfin

/-- **Section 5.3 (odd `q`)**: for `l ≥ 3` and every odd prime power `q`, `B_l(q)` is not a
power-cograph group. -/
theorem not_isPCG_B_of_odd_char {l : ℕ} (hl : 3 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.B l q).Valid) (hp_odd : Odd (LieTypeIndex.B l q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_B hv) hp_odd (.B l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨1, by omega⟩ : Fin l)
    (by
      rw [DynkinType.cartanMatrix_B]
      have h : CartanMatrix.B l ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 := by
        unfold CartanMatrix.B; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [h]; decide)
    (by
      rw [DynkinType.cartanMatrix_B]
      have h : CartanMatrix.B l ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
        unfold CartanMatrix.B; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]; decide)
    hfin

/-- **Section 5.3 (odd `q`)**: for `l ≥ 4` and every odd prime power `q`, `D_l(q)` is not a
power-cograph group. -/
theorem not_isPCG_D_of_odd_char {l : ℕ} (hl : 4 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.D l q).Valid) (hp_odd : Odd (LieTypeIndex.D l q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_of_dynkinType_eq
    ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_D hv) hp_odd (.D l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨1, by omega⟩ : Fin l)
    (by
      rw [DynkinType.cartanMatrix_D]
      have h : CartanMatrix.D l ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 := by
        unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]; decide)
    (by
      rw [DynkinType.cartanMatrix_D]
      have h : CartanMatrix.D l ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
        unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]; decide)
    hfin

private theorem not_isPCG_fixed_of_dynkinType_eq
    (d : GraphTwistedIndex)
    (hp_odd : Odd d.1.characteristic)
    (t : DynkinType) (ht : d.1.dynkinType = t)
    (i k : Fin t.rank)
    (hfix_i : d.diagramPerm (i.cast (congrArg DynkinType.rank ht).symm) =
      i.cast (congrArg DynkinType.rank ht).symm)
    (hfix_k : d.diagramPerm (k.cast (congrArg DynkinType.rank ht).symm) =
      k.cast (congrArg DynkinType.rank ht).symm)
    (hik : Odd (t.cartanMatrix i k))
    (hki : Odd (t.cartanMatrix k i))
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  have hrank : d.1.rank = t.rank := congrArg DynkinType.rank ht
  have heq : ∀ a b : Fin t.rank,
      d.1.dynkinType.cartanMatrix (a.cast hrank.symm) (b.cast hrank.symm) =
        t.cartanMatrix a b := fun a b ↦ by
    cases ht; rfl
  exact not_isPCG_geckCandidate_of_odd_char_fixed d hp_odd
    (i.cast hrank.symm) (k.cast hrank.symm) hfix_i hfix_k
    (heq i k ▸ hik) (heq k i ▸ hki) hfin

private lemma graphPermD_fixes {l : ℕ} (hl : 2 ≤ l) (j : Fin l) (hj : j.val + 2 < l) :
    graphPermD l hl j = j :=
  graphPermD_apply_of_ne_of_ne l hl j (by omega) (by omega)

/-- **Section 5.3 (twisted `²D_l(q)`, odd `q`)**: for `l ≥ 4` and every odd prime power `q`,
`²D_l(q)` is not a power-cograph group. -/
theorem not_isPCG_twistedD_of_odd_char {l : ℕ} (hl : 4 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.twistedD l q).Valid)
    (hp_odd : Odd (LieTypeIndex.twistedD l q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_fixed_of_dynkinType_eq
    ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    hp_odd (.D l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨1, by omega⟩ : Fin l)
    (by
      rw [GraphTwistedIndex.diagramPerm_twistedD hv]
      exact graphPermD_fixes (by omega) ⟨0, by omega⟩ (show 0 + 2 < l by omega))
    (by
      rw [GraphTwistedIndex.diagramPerm_twistedD hv]
      exact graphPermD_fixes (by omega) ⟨1, by omega⟩ (show 1 + 2 < l by omega))
    (by
      rw [DynkinType.cartanMatrix_D]
      have h : CartanMatrix.D l ⟨0, by omega⟩ ⟨1, by omega⟩ = -1 := by
        unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]; decide)
    (by
      rw [DynkinType.cartanMatrix_D]
      have h : CartanMatrix.D l ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
        unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
        rw [ite_eq_right (fun h ↦ by cases h),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h]; decide)
    hfin

/-- **Section 5.3 (twisted `²E₆(q)`, odd `q`)**: for every odd prime power `q`, `²E₆(q)` is not
a power-cograph group. -/
theorem not_isPCG_twistedE6_of_odd_char {q : PrimePower}
    (hv : (LieTypeIndex.twistedE6 q).Valid)
    (hp_odd : Odd (LieTypeIndex.twistedE6 q).characteristic)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedE6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedE6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_fixed_of_dynkinType_eq
    ⟨⟨.twistedE6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    hp_odd .E6 rfl
    (1 : Fin 6) (3 : Fin 6)
    (by rw [GraphTwistedIndex.diagramPerm_twistedE6 hv]; exact graphPermE6_apply_one)
    (by rw [GraphTwistedIndex.diagramPerm_twistedE6 hv]; exact graphPermE6_apply_three)
    (by simp [DynkinType.cartanMatrix_E6, CartanMatrix.E])
    (by simp [DynkinType.cartanMatrix_E6, CartanMatrix.E])
    hfin

end Papers.arxiv_2106_14217
