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
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.SimpleRootRelations
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.Square

import Papers.arxiv_2106_14217.SporadicCoxeter

/-!
# Even-Characteristic Untwisted Groups of Lie Type (`arXiv:2106.14217` §§5.2–5.3)

For any untwisted finite simple group of Lie type over a field of characteristic `2` and order
`q = 2^e ≥ 4` (`e ≥ 2`) having two orthogonal simple roots `i, k` (`A_{i, k} = 0`), the two
corresponding `SL₂(2) ≅ S₃` subgroups generate an `S₃ × S₃` configuration inside
`commutator (fixedSubgroup d.geckSteinberg) ⧸ Z(commutator (fixedSubgroup d.geckSteinberg))`,
so the group is not a power-cograph group (`not_isPCG_of_two_disjoint_A2`).

Concrete family corollaries cover `B_l(2^e)` (`l ≥ 3`), `D_l(2^e)` (`l ≥ 4`), `F_4(2^e)`,
`E_6(2^e)`, `E_7(2^e)`, and `E_8(2^e)` for all `e ≥ 2`.
-/

public section

namespace Papers.arxiv_2106_14217

open TauCeti

/-- In an algebraically closed field of characteristic `2`, for any `e ≥ 2` there exists an element
`t` with `t ≠ 0`, `t ≠ 1`, and `t ^ (2 ^ e) = t`. -/
private lemma exists_frob_fixed_ne_zero_ne_one {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
    {e : ℕ} (he : 2 ≤ e) :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ t ^ (2 ^ e) = t := by
  classical
  set q : ℕ := 2 ^ e
  have hq_ge : 4 ≤ q := calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have htwo_dvd : 2 ∣ q := dvd_pow_self 2 (by omega)
  have hq_cast : (q : K) = 0 := (CharP.cast_eq_zero_iff K 2 q).mpr htwo_dvd
  let f : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hdeg : f.natDegree = q := by
    have h1 : (Polynomial.X : Polynomial K).natDegree <
        (Polynomial.X ^ q : Polynomial K).natDegree := by
      simp; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1).trans (by simp)
  have hne0 : f ≠ 0 := fun h0 ↦ by
    have : f.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  have hderiv : Polynomial.derivative f = -1 := by
    simp [f, Polynomial.derivative_X_pow, hq_cast]
  have hsep : f.Separable := by
    rw [Polynomial.Separable, hderiv]
    exact isCoprime_one_right.neg_right
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : f.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hsplits.natDegree_eq_card_roots.symm, hdeg]
  have hlt : ({0, 1} : Finset K).card < f.roots.toFinset.card := by
    have hle : ({0, 1} : Finset K).card ≤ 2 := by
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  obtain ⟨t, ht_mem, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hroot : Polynomial.eval t f = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0] at ht_mem
    exact ht_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
  refine ⟨t, ht_not.1, ht_not.2, ?_⟩
  simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hroot
  exact hroot

/-- In characteristic `2`, the `h_i(t)` torus character on the simple root `i` is `t^2`. -/
private lemma torusCharacter_mulSingle_simpleRoot_self
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R] (i : Fin t.rank) (u : Rˣ) :
    (torusCharacter (Pi.mulSingle i u)
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) : R) = (u : R) ^ 2 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) i u r) ^
      ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) r) : Rˣ) =
      u ^ ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcart : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) i = 2 := by simp
  rw [hprod, hcart]; simp

/-- In characteristic `2`, the `h_i(t)` torus character on the negative simple root `i` is
`t⁻²`. -/
private lemma torusCharacter_mulSingle_neg_simpleRoot_self
    (t : DynkinType) (ht : t.Valid) (R : Type*) [CommRing R] (i : Fin t.rank) (u : Rˣ) :
    (torusCharacter (Pi.mulSingle i u)
      (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) : R) =
      ((u⁻¹ : Rˣ) : R) ^ 2 := by
  rw [torusCharacter_def]
  have hprod : (∏ r : Fin t.rank, (Pi.mulSingle (M := fun _ ↦ Rˣ) i u r) ^
      ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) r) : Rˣ) =
      u ^ ((-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hr; rw [Pi.mulSingle_eq_of_ne hr, one_zpow]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcart : (-((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) i = -2 := by simp
  rw [hprod, hcart]; simp [zpow_neg]

/-- If `y^2 = 1` and `y * a * y⁻¹ = b`, then `y * b * y⁻¹ = a`. -/
private lemma conj_inv_of_sq_eq_one {G : Type*} [Group G] {y a b : G}
    (hy2 : y ^ 2 = 1) (h : y * a * y⁻¹ = b) : y * b * y⁻¹ = a := by
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hy_mul : y * y = 1 := by rwa [← sq]
  rw [← h]
  calc y * (y * a * y⁻¹) * y⁻¹
      = (y * y) * a * (y⁻¹ * y⁻¹) := by group
    _ = 1 * a * 1 := by rw [hy_mul, hy_inv, hy_mul]
    _ = a := by rw [one_mul, mul_one]

/-- Abstract core: given `s₁, s₂, s₃, s₄ ∈ commutator FP` forming two commuting `S₃` configurations
with `s₁ ≠ s₂` and `s₃ ≠ s₄`, the quotient `commutator FP ⧸ Z(commutator FP)` is not a
power-cograph group. -/
private lemma not_isPCG_commutator_mod_center_of_two_A2
    {FP : Type*} [Group FP]
    (hfin : Finite (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)))
    {s₁ s₂ s₃ s₄ : FP}
    (hs1C : s₁ ∈ commutator FP) (hs2C : s₂ ∈ commutator FP)
    (hs3C : s₃ ∈ commutator FP) (hs4C : s₄ ∈ commutator FP)
    (hs1_sq : s₁ ^ 2 = 1) (hs2_sq : s₂ ^ 2 = 1)
    (hs3_sq : s₃ ^ 2 = 1) (hs4_sq : s₄ ^ 2 = 1)
    (he12 : (s₁ * s₂) ^ 3 = 1) (he34 : (s₃ * s₄) ^ 3 = 1)
    (hc13 : Commute s₁ s₃) (hc14 : Commute s₁ s₄)
    (hc23 : Commute s₂ s₃) (hc24 : Commute s₂ s₄)
    (hne12 : s₁ ≠ s₂) (hne34 : s₃ ≠ s₄) :
    ¬ IsPCG (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)) := by
  let _ := hfin
  let c1 : ↥(commutator FP) := ⟨s₁, hs1C⟩
  let c2 : ↥(commutator FP) := ⟨s₂, hs2C⟩
  let c3 : ↥(commutator FP) := ⟨s₃, hs3C⟩
  let c4 : ↥(commutator FP) := ⟨s₄, hs4C⟩
  let qHom : ↥(commutator FP) →* (↥(commutator FP) ⧸ Subgroup.center ↥(commutator FP)) :=
    QuotientGroup.mk' (Subgroup.center ↥(commutator FP))
  have hnc_pair : ∀ {a b : FP} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hab : (a * b) ^ 3 = 1)
      (hne : a ≠ b), ¬ Commute a b := fun {a b} ha hb hab hne hc ↦ by
    have h2 : (a * b) ^ 2 = 1 := by rw [hc.mul_pow, ha, hb, one_mul]
    have h1 : a * b = 1 := by
      have h3 : (a * b) ^ 2 * (a * b) = 1 := by simpa [pow_succ] using hab
      rwa [h2, one_mul] at h3
    have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    exact hne (by calc a = a⁻¹ := ha_inv.symm
      _ = b := inv_eq_of_mul_eq_one_right h1)
  have hnc12 : ¬ Commute s₁ s₂ := hnc_pair hs1_sq hs2_sq he12 hne12
  have hnc34 : ¬ Commute s₃ s₄ := hnc_pair hs3_sq hs4_sq he34 hne34
  have hqne1 : qHom c1 ≠ 1 := fun h1 ↦ by
    have hcent := (QuotientGroup.eq_one_iff c1).mp h1
    exact hnc12 (congrArg Subtype.val ((Subgroup.mem_center_iff.mp hcent c2).symm))
  have hqne2 : qHom c2 ≠ 1 := fun h1 ↦ by
    have hcent := (QuotientGroup.eq_one_iff c2).mp h1
    exact hnc12 (congrArg Subtype.val (Subgroup.mem_center_iff.mp hcent c1))
  have hqne_pair : ∀ {a b : ↥(commutator FP)}, ¬ Commute a.val b.val → qHom a ≠ qHom b :=
    fun {a b} hnc heq ↦ by
      have hcent : a * b⁻¹ ∈ Subgroup.center ↥(commutator FP) := by
        have h1 : qHom (a * b⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hc : (a.val * b.val⁻¹) * b.val = b.val * (a.val * b.val⁻¹) :=
        congrArg Subtype.val ((Subgroup.mem_center_iff.mp hcent b).symm)
      apply hnc
      rw [Commute, SemiconjBy]
      calc a.val * b.val = (a.val * b.val⁻¹) * b.val * b.val := by group
        _ = b.val * (a.val * b.val⁻¹) * b.val := by rw [hc]
        _ = b.val * a.val := by group
  exact not_isPCG_of_two_disjoint_A2
    (s₁ := qHom c1) (s₂ := qHom c2) (s₃ := qHom c3) (s₄ := qHom c4)
    (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hs1_sq))
    (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hs2_sq))
    (by rw [← map_pow]; exact congrArg qHom (Subtype.ext hs3_sq))
    (by rw [← map_mul, ← map_pow]; exact congrArg qHom (Subtype.ext he34))
    ((show Commute c1 c3 from Subtype.ext hc13).map qHom)
    ((show Commute c1 c4 from Subtype.ext hc14).map qHom)
    ((show Commute c2 c3 from Subtype.ext hc23).map qHom)
    ((show Commute c2 c4 from Subtype.ext hc24).map qHom)
    hqne1 hqne2 (hqne_pair hnc12) (hqne_pair hnc34)

/-- **Generic even-characteristic obstruction on diagram-fixed nodes (`q = 2^e ≥ 4`)**: works
for both untwisted families (`d.diagramPerm = 1`) and graph-twisted families (`²D_l`, `l ≥ 5`)
whenever two orthogonal Bourbaki nodes `i, k` (`A_{i, k} = 0`) are fixed by `d.diagramPerm`. -/
theorem not_isPCG_geckCandidate_of_even_char_ge_four_fixed
    (d : GraphTwistedIndex)
    (hchar2 : d.1.characteristic = 2)
    (he : 2 ≤ d.1.fieldExponent)
    (i k : Fin d.1.rank)
    (hfix_i : d.diagramPerm i = i) (hfix_k : d.diagramPerm k = k)
    (hik : d.1.dynkinType.cartanMatrix i k = 0)
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  classical
  have : CharP d.1.Closure 2 :=
    ⟨fun x ↦ (CharP.cast_eq_zero_iff d.1.Closure d.1.characteristic x).trans (by rw [hchar2])⟩
  have hneg1 : (-1 : d.1.Closure) = 1 := CharTwo.neg_eq 1
  have hik_ne : i ≠ k := by
    rintro rfl
    simp at hik
  obtain ⟨t, ht0, ht1, ht_fix⟩ := exists_frob_fixed_ne_zero_ne_one (K := d.1.Closure) he
  have ht_q : t ^ d.1.fieldOrder = t := by
    rw [d.1.fieldOrder_eq_characteristic_pow,
      show d.1.characteristic ^ d.1.fieldExponent = 2 ^ d.1.fieldExponent from
        congrArg (· ^ d.1.fieldExponent) hchar2]
    exact ht_fix
  let tUnit : d.1.Closureˣ := Units.mk0 t ht0
  have ht_sq_ne_one : t ^ 2 ≠ 1 := fun h ↦ by
    have : (t - 1) ^ 2 = 0 := by
      rw [sub_sq, h, one_pow]
      simp [CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]
    exact ht1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero this))
  have ht_sq_add_one_ne : t ^ 2 + 1 ≠ 0 := fun h ↦
    ht_sq_ne_one (by rw [← CharTwo.add_eq_zero]; exact h)
  have ht_inv_sq_add_one_ne : (t⁻¹) ^ 2 + 1 ≠ 0 := fun h ↦ by
    apply ht_sq_add_one_ne
    have hmul : (t ^ 2) * ((t⁻¹) ^ 2 + 1) = 0 := by rw [h, mul_zero]
    have : t ^ 2 * (t⁻¹) ^ 2 + t ^ 2 = 0 := by simpa [mul_add, mul_one] using hmul
    rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow, add_comm] at this
    exact this
  let rootPt (r : Fin d.1.rank ⊕ Fin d.1.rank) : Multiplicative d.1.Closure →* d.1.GeckGroup :=
    d.1.geckRootSubgroup r
  let FP := fixedSubgroup d.geckSteinberg
  have hroot_fix : ∀ r : Fin d.1.rank ⊕ Fin d.1.rank,
      DynkinType.diagramRootGeneratorPerm d.diagramPerm r = r →
      ∀ u : d.1.Closure, u ^ d.1.fieldOrder = u → rootPt r (Multiplicative.ofAdd u) ∈ FP :=
    fun r hfr u hu ↦ by
      rw [mem_fixedSubgroup, d.geckSteinberg_geckRootSubgroup, hfr]
      change d.1.geckRootSubgroup r (Multiplicative.ofAdd (u ^ d.1.fieldOrder)) = _
      rw [hu]
  have hmem_torus : ∀ j : Fin d.1.rank, d.diagramPerm j = j →
      d.1.geckWeightTorus (Pi.mulSingle j tUnit) ∈ FP := fun j hfj ↦ by
    refine d.geckWeightTorus_mem_fixedSubgroup_geckSteinberg _ fun r ↦ ?_
    have hiff : d.diagramPerm⁻¹ r = j ↔ r = j := by
      constructor
      · intro h; have := congrArg d.diagramPerm h; simpa [hfj] using this
      · intro h; subst h; exact (Equiv.Perm.inv_eq_iff_eq).mpr hfj.symm
    by_cases hr : r = j
    · subst hr; rw [hiff.mpr rfl]; exact Units.ext (by simpa [tUnit] using ht_q)
    · rw [Pi.mulSingle_eq_of_ne hr, Pi.mulSingle_eq_of_ne (mt hiff.mp hr), one_pow]
  have hroot_sq : ∀ r : Fin d.1.rank ⊕ Fin d.1.rank, ∀ u : d.1.Closure,
      rootPt r (Multiplicative.ofAdd u) ^ 2 = 1 := fun r u ↦ by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul,
      ofAdd_zero, map_one]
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
  have hroot_cube : ∀ j : Fin d.1.rank,
      (rootPt (.inl j) (Multiplicative.ofAdd 1) *
        rootPt (.inr j) (Multiplicative.ofAdd 1)) ^ 3 = 1 := fun j ↦ by
    let y : d.1.GeckGroup := rootPt (.inl j) (Multiplicative.ofAdd 1)
    let y' : d.1.GeckGroup := rootPt (.inr j) (Multiplicative.ofAdd 1)
    let n : d.1.GeckGroup :=
      d.1.dynkinType.geckSimpleWeylPoint d.1.dynkinType_valid j d.1.Closure
    have hy2 : y ^ 2 = 1 := hroot_sq (.inl j) 1
    have hy'2 : y' ^ 2 = 1 := hroot_sq (.inr j) 1
    have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    have hy'_inv : y'⁻¹ = y' := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    have hn_def : n = y * y' * y := by
      have hdef := d.1.dynkinType.geckSimpleWeylPoint_eq_mul d.1.dynkinType_valid j d.1.Closure
      have h1 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inl j) d.1.Closure
          (Multiplicative.ofAdd 1) = y := Subtype.ext (by
        rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup (.inl j) (Multiplicative.ofAdd 1)).symm)
      have h2 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inr j) d.1.Closure
          (Multiplicative.ofAdd (-1)) = y' := Subtype.ext (by
        rw [hneg1, d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup (.inr j) (Multiplicative.ofAdd 1)).symm)
      exact hdef.trans (by rw [h1, h2])
    have hn_inv : n⁻¹ = n := by
      rw [hn_def, mul_inv_rev, mul_inv_rev, hy_inv, hy'_inv, mul_assoc]
    have hconj : n * y * n⁻¹ = y' := by
      have hc := d.1.dynkinType.geckSimpleWeylPoint_conj_geckRootSubgroupPoints
        d.1.dynkinType_valid j d.1.Closure 1
      have h1 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inl j) d.1.Closure
          (Multiplicative.ofAdd 1) = y := Subtype.ext (by
        rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup (.inl j) (Multiplicative.ofAdd 1)).symm)
      have h2 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inr j) d.1.Closure
          (Multiplicative.ofAdd (-1)) = y' := Subtype.ext (by
        rw [hneg1, d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup (.inr j) (Multiplicative.ofAdd 1)).symm)
      rwa [h1, h2] at hc
    rw [hn_inv, hn_def] at hconj
    have hyy'y : y * y' * y * y' * y = y' := by
      have hsq : y * y = 1 := by rwa [← sq]
      calc y * y' * y * y' * y
          = y * y' * (y * y * y) * y' * y := by rw [hsq, one_mul]
        _ = y * y' * y * y * (y * y' * y) := by group
        _ = y' := hconj
    calc (y * y') ^ 3
        = (y * y' * y * y' * y) * y' := by simp [pow_succ, mul_assoc]
      _ = y' * y' := by rw [hyy'y]
      _ = 1 := by rwa [← sq]
  have hroot_ne_opp : ∀ j : Fin d.1.rank,
      rootPt (.inl j) (Multiplicative.ofAdd 1) ≠ rootPt (.inr j) (Multiplicative.ofAdd 1) :=
    fun j heq ↦ by
      let y : d.1.GeckGroup := rootPt (.inl j) (Multiplicative.ofAdd 1)
      let y' : d.1.GeckGroup := rootPt (.inr j) (Multiplicative.ofAdd 1)
      have hy2 : y ^ 2 = 1 := hroot_sq (.inl j) 1
      have h1 : y * y' = 1 := by rw [show y' = y from heq.symm, ← sq, hy2]
      have hconj : d.1.geckWeightTorus (Pi.mulSingle j tUnit) * y *
          (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
          rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2)) := by
        have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex j
          (Pi.mulSingle j tUnit) (Multiplicative.ofAdd 1)
        rw [torusCharacter_mulSingle_simpleRoot_self] at h
        simp [y, rootPt, tUnit] at h ⊢
      have hconj' : d.1.geckWeightTorus (Pi.mulSingle j tUnit) * y' *
          (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
          rootPt (.inr j) (Multiplicative.ofAdd ((t⁻¹) ^ 2)) := by
        have h := d.1.geckWeightTorus_conj_geckRootSubgroup_neg_root_simpleIndex j
          (Pi.mulSingle j tUnit) (Multiplicative.ofAdd 1)
        rw [torusCharacter_mulSingle_neg_simpleRoot_self] at h
        simp [y', rootPt, tUnit] at h ⊢
      let n : d.1.GeckGroup :=
        d.1.dynkinType.geckSimpleWeylPoint d.1.dynkinType_valid j d.1.Closure
      have hn_eq_y : n = y := by
        have hdef := d.1.dynkinType.geckSimpleWeylPoint_eq_mul d.1.dynkinType_valid j d.1.Closure
        have ha : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inl j) d.1.Closure
            (Multiplicative.ofAdd 1) = y := Subtype.ext (by
          rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
          exact (d.1.coe_geckRootSubgroup (.inl j) (Multiplicative.ofAdd 1)).symm)
        have hb : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid (.inr j) d.1.Closure
            (Multiplicative.ofAdd (-1)) = y' := Subtype.ext (by
          rw [hneg1, d.1.dynkinType.coe_geckRootSubgroupPoints]
          exact (d.1.coe_geckRootSubgroup (.inr j) (Multiplicative.ofAdd 1)).symm)
        calc n = y * y' * y := hdef.trans (by rw [ha, hb])
          _ = 1 * y := by rw [h1]
          _ = y := one_mul y
      have hnt := d.1.dynkinType.geckSimpleWeylPoint_conj_geckWeightTorusPoints
        d.1.dynkinType_valid j d.1.Closure (Pi.mulSingle j tUnit)
      have hrefl : d.1.dynkinType.geckSimpleReflectionTorusPoint d.1.dynkinType_valid j d.1.Closure
          (Pi.mulSingle j tUnit) = Pi.mulSingle j tUnit⁻¹ := by
        funext r
        rw [DynkinType.geckSimpleReflectionTorusPoint_def, weylReflectTorusPoint_apply]
        by_cases hr : r = j
        · subst hr; simp [sq, mul_inv_rev, ← mul_assoc]
        · simp [Pi.mulSingle_eq_of_ne hr]
      rw [hrefl] at hnt
      have hny : y * d.1.geckWeightTorus (Pi.mulSingle j tUnit) * y⁻¹ =
          d.1.geckWeightTorus (Pi.mulSingle j tUnit⁻¹) := by
        rw [← hn_eq_y]
        have hT1 : d.1.dynkinType.geckWeightTorusPoints d.1.dynkinType_valid d.1.Closure
            (Pi.mulSingle j tUnit) = d.1.geckWeightTorus (Pi.mulSingle j tUnit) := Subtype.ext (by
          rw [d.1.dynkinType.coe_geckWeightTorusPoints]
          exact (d.1.coe_geckWeightTorus _).symm)
        have hT2 : d.1.dynkinType.geckWeightTorusPoints d.1.dynkinType_valid d.1.Closure
            (Pi.mulSingle j tUnit⁻¹) =
            d.1.geckWeightTorus (Pi.mulSingle j tUnit⁻¹) := Subtype.ext (by
          rw [d.1.dynkinType.coe_geckWeightTorusPoints]
          exact (d.1.coe_geckWeightTorus _).symm)
        rwa [hT1, hT2] at hnt
      have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rwa [← sq])
      have hyt2 : rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 + 1)) =
          d.1.geckWeightTorus (Pi.mulSingle j (tUnit ^ 2)) := by
        have hLHS : d.1.geckWeightTorus (Pi.mulSingle j tUnit) * y *
            (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ * y⁻¹ =
            rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 + 1)) := by
          rw [hconj, hy_inv]
          change rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2)) *
            rootPt (.inl j) (Multiplicative.ofAdd 1) = _
          rw [← map_mul, ← ofAdd_add]
        rw [← hLHS]
        have hinvT : (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
            d.1.geckWeightTorus (Pi.mulSingle j tUnit⁻¹) := by
          rw [← map_inv, ← Pi.mulSingle_inv]
        have hsqT : d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
            d.1.geckWeightTorus (Pi.mulSingle j tUnit) =
            d.1.geckWeightTorus (Pi.mulSingle j (tUnit ^ 2)) := by
          rw [← map_mul, ← Pi.mulSingle_mul, sq]
        calc d.1.geckWeightTorus (Pi.mulSingle j tUnit) * y *
              (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ * y⁻¹
            = d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
              (y * d.1.geckWeightTorus (Pi.mulSingle j tUnit⁻¹) * y⁻¹) := by
                rw [hinvT]; group
          _ = d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
              d.1.geckWeightTorus (Pi.mulSingle j tUnit) := by
                rw [conj_inv_of_sq_eq_one hy2 hny]
          _ = d.1.geckWeightTorus (Pi.mulSingle j (tUnit ^ 2)) := hsqT
      have hcommT : d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
          rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 + 1)) *
          (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
          rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 + 1)) := by
        rw [hyt2, ← map_mul, ← map_inv, ← map_mul, ← Pi.mulSingle_mul, ← Pi.mulSingle_inv,
          ← Pi.mulSingle_mul, mul_comm tUnit (tUnit ^ 2), mul_assoc, mul_inv_cancel, mul_one]
      have hconj_sum : d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
          rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 + 1)) *
          (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
          rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 * (t ^ 2 + 1))) := by
        have h := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex j
          (Pi.mulSingle j tUnit) (Multiplicative.ofAdd (t ^ 2 + 1))
        rw [torusCharacter_mulSingle_simpleRoot_self] at h
        simpa [rootPt, tUnit] using h
      rw [hconj_sum] at hcommT
      have heq_f : t ^ 2 * (t ^ 2 + 1) = t ^ 2 + 1 :=
        Multiplicative.ofAdd.injective (hroot_inj (.inl j) hcommT)
      have hzero : (t ^ 2 + 1) * (t ^ 2 + 1) = 0 := by
        have : t ^ 2 * (t ^ 2 + 1) + (t ^ 2 + 1) = 0 := by
          rw [heq_f, CharTwo.add_self_eq_zero]
        rwa [← add_one_mul] at this
      exact ht_sq_add_one_ne ((mul_eq_zero.mp hzero).elim id id)
  have hmem_comm_pos : ∀ j : Fin d.1.rank, ∀ hfj : d.diagramPerm j = j,
      (⟨rootPt (.inl j) (Multiplicative.ofAdd 1),
        hroot_fix (.inl j) (by rw [DynkinType.diagramRootGeneratorPerm_apply_inl, hfj]) 1
          (one_pow _)⟩ : FP) ∈ commutator FP := fun j hfj ↦ by
    have hfr : DynkinType.diagramRootGeneratorPerm d.diagramPerm (.inl j) = .inl j := by
      rw [DynkinType.diagramRootGeneratorPerm_apply_inl, hfj]
    let u0 : d.1.Closure := (t ^ 2 + 1)⁻¹
    have hu0_fix : u0 ^ d.1.fieldOrder = u0 := by
      have hfq : d.1.fieldOrder = 2 ^ d.1.fieldExponent := by
        rw [d.1.fieldOrder_eq_characteristic_pow, hchar2]
      rw [hfq]
      simp only [u0, inv_pow, add_pow_char_pow, one_pow]
      rw [← pow_mul, mul_comm 2 (2 ^ d.1.fieldExponent), pow_mul, ht_fix]
    have hmul : t ^ 2 * u0 + u0 = 1 := by
      simp only [u0]
      rw [← add_one_mul, mul_inv_cancel₀ ht_sq_add_one_ne]
    let hF : FP := ⟨d.1.geckWeightTorus (Pi.mulSingle j tUnit), hmem_torus j hfj⟩
    let wF : FP :=
      ⟨rootPt (.inl j) (Multiplicative.ofAdd u0), hroot_fix (.inl j) hfr u0 hu0_fix⟩
    have hcw : hF * wF * hF⁻¹ * wF⁻¹ =
        ⟨rootPt (.inl j) (Multiplicative.ofAdd 1), hroot_fix (.inl j) hfr 1 (one_pow _)⟩ := by
      apply Subtype.ext
      change d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
        rootPt (.inl j) (Multiplicative.ofAdd u0) *
        (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ *
        (rootPt (.inl j) (Multiplicative.ofAdd u0))⁻¹ =
        rootPt (.inl j) (Multiplicative.ofAdd 1)
      have hc := d.1.geckWeightTorus_conj_geckRootSubgroup_root_simpleIndex j
        (Pi.mulSingle j tUnit) (Multiplicative.ofAdd u0)
      rw [torusCharacter_mulSingle_simpleRoot_self] at hc
      change d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
        rootPt (.inl j) (Multiplicative.ofAdd u0) *
        (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
        rootPt (.inl j) (Multiplicative.ofAdd (t ^ 2 * u0)) at hc
      rw [hc, ← map_inv, ← map_mul, ← ofAdd_neg, CharTwo.neg_eq, ← ofAdd_add, hmul]
    exact hcw ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top hF) (Subgroup.mem_top wF)
  have hmem_comm_neg : ∀ j : Fin d.1.rank, ∀ hfj : d.diagramPerm j = j,
      (⟨rootPt (.inr j) (Multiplicative.ofAdd 1),
        hroot_fix (.inr j) (by rw [DynkinType.diagramRootGeneratorPerm_apply_inr, hfj]) 1
          (one_pow _)⟩ : FP) ∈ commutator FP := fun j hfj ↦ by
    have hfr : DynkinType.diagramRootGeneratorPerm d.diagramPerm (.inr j) = .inr j := by
      rw [DynkinType.diagramRootGeneratorPerm_apply_inr, hfj]
    let u0 : d.1.Closure := ((t⁻¹) ^ 2 + 1)⁻¹
    have hu0_fix : u0 ^ d.1.fieldOrder = u0 := by
      have hfq : d.1.fieldOrder = 2 ^ d.1.fieldExponent := by
        rw [d.1.fieldOrder_eq_characteristic_pow, hchar2]
      rw [hfq]
      simp only [u0, inv_pow, add_pow_char_pow, one_pow]
      rw [← pow_mul, mul_comm 2 (2 ^ d.1.fieldExponent), pow_mul, ht_fix]
    have hmul : (t⁻¹) ^ 2 * u0 + u0 = 1 := by
      simp only [u0]
      rw [← add_one_mul, mul_inv_cancel₀ ht_inv_sq_add_one_ne]
    let hF : FP := ⟨d.1.geckWeightTorus (Pi.mulSingle j tUnit), hmem_torus j hfj⟩
    let wF : FP :=
      ⟨rootPt (.inr j) (Multiplicative.ofAdd u0), hroot_fix (.inr j) hfr u0 hu0_fix⟩
    have hcw : hF * wF * hF⁻¹ * wF⁻¹ =
        ⟨rootPt (.inr j) (Multiplicative.ofAdd 1), hroot_fix (.inr j) hfr 1 (one_pow _)⟩ := by
      apply Subtype.ext
      change d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
        rootPt (.inr j) (Multiplicative.ofAdd u0) *
        (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ *
        (rootPt (.inr j) (Multiplicative.ofAdd u0))⁻¹ =
        rootPt (.inr j) (Multiplicative.ofAdd 1)
      have hc := d.1.geckWeightTorus_conj_geckRootSubgroup_neg_root_simpleIndex j
        (Pi.mulSingle j tUnit) (Multiplicative.ofAdd u0)
      rw [torusCharacter_mulSingle_neg_simpleRoot_self] at hc
      change d.1.geckWeightTorus (Pi.mulSingle j tUnit) *
        rootPt (.inr j) (Multiplicative.ofAdd u0) *
        (d.1.geckWeightTorus (Pi.mulSingle j tUnit))⁻¹ =
        rootPt (.inr j) (Multiplicative.ofAdd ((t⁻¹) ^ 2 * u0)) at hc
      rw [hc, ← map_inv, ← map_mul, ← ofAdd_neg, CharTwo.neg_eq, ← ofAdd_add, hmul]
    exact hcw ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top hF) (Subgroup.mem_top wF)
  have hlift_comm : ∀ {r₁ r₂ : Fin d.1.rank ⊕ Fin d.1.rank},
      Commute (d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid r₁ d.1.Closure
        (Multiplicative.ofAdd 1))
        (d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid r₂ d.1.Closure
          (Multiplicative.ofAdd 1)) →
      Commute (rootPt r₁ (Multiplicative.ofAdd 1)) (rootPt r₂ (Multiplicative.ofAdd 1)) :=
    fun {r₁ r₂} hc ↦ by
      have h1 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid r₁ d.1.Closure
          (Multiplicative.ofAdd 1) = rootPt r₁ (Multiplicative.ofAdd 1) := Subtype.ext (by
        rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup r₁ (Multiplicative.ofAdd 1)).symm)
      have h2 : d.1.dynkinType.geckRootSubgroupPoints d.1.dynkinType_valid r₂ d.1.Closure
          (Multiplicative.ofAdd 1) = rootPt r₂ (Multiplicative.ofAdd 1) := Subtype.ext (by
        rw [d.1.dynkinType.coe_geckRootSubgroupPoints]
        exact (d.1.coe_geckRootSubgroup r₂ (Multiplicative.ofAdd 1)).symm)
      rwa [h1, h2] at hc
  exact not_isPCG_commutator_mod_center_of_two_A2 hfin
    (hmem_comm_pos i hfix_i) (hmem_comm_neg i hfix_i)
    (hmem_comm_pos k hfix_k) (hmem_comm_neg k hfix_k)
    (Subtype.ext (hroot_sq (.inl i) 1)) (Subtype.ext (hroot_sq (.inr i) 1))
    (Subtype.ext (hroot_sq (.inl k) 1)) (Subtype.ext (hroot_sq (.inr k) 1))
    (Subtype.ext (hroot_cube i)) (Subtype.ext (hroot_cube k))
    (Subtype.ext (hlift_comm (d.1.dynkinType.commute_geckSimpleRaisingPoints
      d.1.dynkinType_valid i k hik d.1.Closure _ _)))
    (Subtype.ext (hlift_comm (d.1.dynkinType.commute_geckSimpleRaising_loweringPoints
      d.1.dynkinType_valid i k hik_ne d.1.Closure _ _)))
    (Subtype.ext (hlift_comm (d.1.dynkinType.commute_geckSimpleLowering_raisingPoints
      d.1.dynkinType_valid i k hik_ne d.1.Closure _ _)))
    (Subtype.ext (hlift_comm (d.1.dynkinType.commute_geckSimpleLoweringPoints
      d.1.dynkinType_valid i k hik d.1.Closure _ _)))
    (fun h ↦ hroot_ne_opp i (congrArg Subtype.val h))
    (fun h ↦ hroot_ne_opp k (congrArg Subtype.val h))

/-- **Generic even-characteristic obstruction (`q = 2^e ≥ 4`)** for
`FixedPointCandidate d.geckSteinberg` on any untwisted `GraphTwistedIndex` having two orthogonal
simple roots `i, k` (`A_{i, k} = 0`). -/
theorem not_isPCG_geckCandidate_of_even_char_ge_four
    (d : GraphTwistedIndex) (hdiag : d.diagramPerm = 1)
    (hchar2 : d.1.characteristic = 2)
    (he : 2 ≤ d.1.fieldExponent)
    (i k : Fin d.1.rank)
    (hik : d.1.dynkinType.cartanMatrix i k = 0)
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) :=
  not_isPCG_geckCandidate_of_even_char_ge_four_fixed d hchar2 he i k
    (by rw [hdiag]; rfl) (by rw [hdiag]; rfl) hik hfin

private theorem not_isPCG_even_of_dynkinType_eq
    (d : GraphTwistedIndex) (hdiag : d.diagramPerm = 1)
    (hchar2 : d.1.characteristic = 2)
    (he : 2 ≤ d.1.fieldExponent)
    (t : DynkinType) (ht : d.1.dynkinType = t)
    (i k : Fin t.rank)
    (hik : t.cartanMatrix i k = 0)
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  have hrank : d.1.rank = t.rank := congrArg DynkinType.rank ht
  have heq : ∀ a b : Fin t.rank,
      d.1.dynkinType.cartanMatrix (a.cast hrank.symm) (b.cast hrank.symm) =
        t.cartanMatrix a b := fun a b ↦ by
    cases ht; rfl
  exact not_isPCG_geckCandidate_of_even_char_ge_four d hdiag hchar2 he
    (i.cast hrank.symm) (k.cast hrank.symm) (heq i k ▸ hik) hfin

/-- **Section 5.3 (even `q ≥ 4`)**: for `l ≥ 3`, `B_l(2^e)` (`e ≥ 2`) is not a power-cograph
group. -/
theorem not_isPCG_B_of_even_char_ge_four {l : ℕ} (hl : 3 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.B l q).Valid) (hchar2 : (LieTypeIndex.B l q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.B l q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.B l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_B hv) hchar2 he (.B l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨2, by omega⟩ : Fin l)
    (by
      rw [DynkinType.cartanMatrix_B]; unfold CartanMatrix.B; rw [Matrix.of_apply]; dsimp only
      rw [ite_eq_right (fun h ↦ by cases h),
          ite_eq_right (by omega), ite_eq_right (by omega)])
    hfin

/-- **Section 5.3 (even `q ≥ 4`)**: for `l ≥ 4`, `D_l(2^e)` (`e ≥ 2`) is not a power-cograph
group. -/
theorem not_isPCG_D_of_even_char_ge_four {l : ℕ} (hl : 4 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.D l q).Valid) (hchar2 : (LieTypeIndex.D l q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.D l q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.D l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_D hv) hchar2 he (.D l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨2, by omega⟩ : Fin l)
    (by
      rw [DynkinType.cartanMatrix_D]; unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
      rw [ite_eq_right (fun h ↦ by cases h),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)])
    hfin

/-- **Section 5.3 (even `q ≥ 4`)**: `F₄(2^e)` (`e ≥ 2`) is not a power-cograph group. -/
theorem not_isPCG_F4_of_even_char_ge_four {q : PrimePower} (hv : (LieTypeIndex.F4 q).Valid)
    (hchar2 : (LieTypeIndex.F4 q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.F4 q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.F4 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_F4 hv) hchar2 he .F4 rfl
    (0 : Fin 4) (2 : Fin 4)
    (by simp only [Fin.isValue, DynkinType.cartanMatrix_F4, CartanMatrix.F₄,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val])
    hfin

/-- **Section 5.3 (even `q ≥ 4`)**: `E₆(2^e)` (`e ≥ 2`) is not a power-cograph group. -/
theorem not_isPCG_E6_of_even_char_ge_four {q : PrimePower} (hv : (LieTypeIndex.E6 q).Valid)
    (hchar2 : (LieTypeIndex.E6 q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.E6 q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.E6 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E6 hv) hchar2 he .E6 rfl
    (0 : Fin 6) (1 : Fin 6)
    (by simp [DynkinType.cartanMatrix_E6, CartanMatrix.E])
    hfin

/-- **Section 5.3 (even `q ≥ 4`)**: `E₇(2^e)` (`e ≥ 2`) is not a power-cograph group. -/
theorem not_isPCG_E7_of_even_char_ge_four {q : PrimePower} (hv : (LieTypeIndex.E7 q).Valid)
    (hchar2 : (LieTypeIndex.E7 q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.E7 q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.E7 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E7 hv) hchar2 he .E7 rfl
    (0 : Fin 7) (1 : Fin 7)
    (by simp [DynkinType.cartanMatrix_E7, CartanMatrix.E])
    hfin

/-- **Section 5.3 (even `q ≥ 4`)**: `E₈(2^e)` (`e ≥ 2`) is not a power-cograph group. -/
theorem not_isPCG_E8_of_even_char_ge_four {q : PrimePower} (hv : (LieTypeIndex.E8 q).Valid)
    (hchar2 : (LieTypeIndex.E8 q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.E8 q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_of_dynkinType_eq
    ⟨⟨.E8 q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    (GraphTwistedIndex.diagramPerm_E8 hv) hchar2 he .E8 rfl
    (0 : Fin 8) (1 : Fin 8)
    (by simp [DynkinType.cartanMatrix_E8, CartanMatrix.E])
    hfin

private lemma graphPermD_fixes_even {l : ℕ} (hl : 2 ≤ l) (j : Fin l) (hj : j.val + 2 < l) :
    graphPermD l hl j = j :=
  graphPermD_apply_of_ne_of_ne l hl j (by omega) (by omega)

private theorem not_isPCG_even_fixed_of_dynkinType_eq
    (d : GraphTwistedIndex)
    (hchar2 : d.1.characteristic = 2)
    (he : 2 ≤ d.1.fieldExponent)
    (t : DynkinType) (ht : d.1.dynkinType = t)
    (i k : Fin t.rank)
    (hfix_i : d.diagramPerm (i.cast (congrArg DynkinType.rank ht).symm) =
      i.cast (congrArg DynkinType.rank ht).symm)
    (hfix_k : d.diagramPerm (k.cast (congrArg DynkinType.rank ht).symm) =
      k.cast (congrArg DynkinType.rank ht).symm)
    (hik : t.cartanMatrix i k = 0)
    (hfin : Finite (FixedPointCandidate d.geckSteinberg)) :
    ¬ IsPCG (FixedPointCandidate d.geckSteinberg) := by
  have hrank : d.1.rank = t.rank := congrArg DynkinType.rank ht
  have heq : ∀ a b : Fin t.rank,
      d.1.dynkinType.cartanMatrix (a.cast hrank.symm) (b.cast hrank.symm) =
        t.cartanMatrix a b := fun a b ↦ by
    cases ht; rfl
  exact not_isPCG_geckCandidate_of_even_char_ge_four_fixed d hchar2 he
    (i.cast hrank.symm) (k.cast hrank.symm) hfix_i hfix_k (heq i k ▸ hik) hfin

/-- **Section 5.3 (twisted `²D_l(2^e)`, `l ≥ 5`, `e ≥ 2`)**: `²D_l(2^e)` is not a power-cograph
group. -/
theorem not_isPCG_twistedD_of_even_char_ge_four {l : ℕ} (hl : 5 ≤ l) {q : PrimePower}
    (hv : (LieTypeIndex.twistedD l q).Valid)
    (hchar2 : (LieTypeIndex.twistedD l q).characteristic = 2)
    (he : 2 ≤ (LieTypeIndex.twistedD l q).fieldExponent)
    (hfin : Finite (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩))) :
    ¬ IsPCG (FixedPointCandidate
      (GraphTwistedIndex.geckSteinberg
        ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩)) :=
  not_isPCG_even_fixed_of_dynkinType_eq
    ⟨⟨.twistedD l q, hv⟩, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩
    hchar2 he (.D l) rfl
    (⟨0, by omega⟩ : Fin l) (⟨2, by omega⟩ : Fin l)
    (by
      rw [GraphTwistedIndex.diagramPerm_twistedD hv]
      exact graphPermD_fixes_even (by omega) ⟨0, by omega⟩ (show 0 + 2 < l by omega))
    (by
      rw [GraphTwistedIndex.diagramPerm_twistedD hv]
      exact graphPermD_fixes_even (by omega) ⟨2, by omega⟩ (show 2 + 2 < l by omega))
    (by
      rw [DynkinType.cartanMatrix_D]; unfold CartanMatrix.D; rw [Matrix.of_apply]; dsimp only
      rw [ite_eq_right (fun h ↦ by cases h),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)])
    hfin

end Papers.arxiv_2106_14217
