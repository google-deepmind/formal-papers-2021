module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Arala, "On the density of a set of
   primes associated to an elliptic curve", arXiv:2111.02562, https://arxiv.org/abs/2111.02562,
   DOI: https://doi.org/10.1016/j.jnt.2022.06.007. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Multiples
public import PaperLib.NumberTheory.IntegralLattice.TorsionIntegralPoints.Reduction
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Papers.arxiv_2111_02562.Defs

import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Denominator
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Reciprocal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Valuation.RamificationGroup

/-!
# Theorem 1: Non-Existence of Cyclotomic Integral Points (`arXiv:2111.02562`)

This file formalizes Theorem 1 (`main.tex:318-327`) of Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **Equivalence of `(E - 0)(ℤ[ζ_{p^n}])` and `integralPointSet`** (`main.tex:327`):
   - `mem_integralPointSet_iff_forall_reduction_ne`: over a number field `K` (or any Dedekind
     domain `A` with fraction field `K`), a point `P` on an integral model `W` lies in
     `W.integralPointSet K` iff `P ≠ 0` and `P` never reduces to `0` at any finite prime `v`.
   - `minimalModel_trivial_iff`: triviality of `E(ℚ)` is invariant under passing to the reduced
     minimal model `minimalModel E`.
   - `algebraMap_some_mem_integralPointSet_of_equation`: any integral solution `(x, y) ∈ (𝓞 K)²`
     to `(minimalIntegralModel E).baseChange K` gives a point in
     `((minimalIntegralModel E).baseChange (𝓞 K)).integralPointSet K`.
2. **Theorem 1** (`main.tex:318-322`):
   - If `E/ℚ` is an elliptic curve with `E(ℚ) = {0}`, `p ∈ ramifiedDensitySet E`, `1 ≤ n`, and
     `K` is a `p^n`-th cyclotomic extension of `ℚ`, then
     `((minimalIntegralModel E).baseChange (𝓞 K)).integralPointSet K = ∅`
     (`integralPointSet_cyclotomic_eq_empty`), equivalently every nonzero `K`-point reduces to `0`
     at some prime of `𝓞 K` (`no_nonzero_reduction_cyclotomic_points`), and the minimal
     Weierstrass equation has no solutions `(x, y) ∈ (𝓞 K)²`
     (`no_cyclotomic_integral_weierstrass_solutions`).
3. **Joint non-vacuity witness (`368b1`)**:
   - `witnessCurve368b1` (`y² = x³ - x - 1`, `Δ = -368`) is an elliptic curve in reduced minimal
     form with trivial rational torsion (certified at `p = 3` where `#E(𝔽₃) = 1`), rank `0` (via
     `2`-descent over `ℚ[X]/(X³ - X - 1)` combined with a `2`-adic mod-`4` obstruction), hence
     `E(ℚ) = {0}`, and `3 ∈ ramifiedDensitySet witnessCurve368b1` (`exists_theorem_one_witness`).
-/

public section
namespace WeierstrassCurve
export PaperLib.WeierstrassCurve (integralPointSet)
end WeierstrassCurve
end

namespace Papers.arxiv_2111_02562

open IsDedekindDomain IsLocalRing NumberField Polynomial WeierstrassCurve
open scoped Papers.arxiv_2111_02562 PaperLib.WeierstrassCurve WeierstrassCurve

public section

noncomputable section

/-! ### 1. Equivalence of `(E - 0)(𝓞 K)` and `integralPointSet` -/

section IntegralPointEquivalence

theorem baseChange_baseChange_eq {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K] (W : WeierstrassCurve R) :
    (W.baseChange S).baseChange K = W.baseChange K := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_map, IsScalarTower.algebraMap_eq R S K]

private lemma baseChange_rat_self (W : WeierstrassCurve ℚ) : W.baseChange ℚ = W := by
  simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self]

/-- Over a Dedekind domain `A` with fraction field `K`, a point `P` on the base change of an
integral Weierstrass curve `W : WeierstrassCurve A` belongs to `W.integralPointSet K` if and only
if `P ≠ 0` and its reduction modulo every height-one prime `v` of `A` is distinct from `0`. -/
theorem mem_integralPointSet_iff_forall_reduction_ne {A : Type*} [CommRing A]
    [IsDedekindDomain A] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (W : WeierstrassCurve A) (P : (W.baseChange K).toAffine.Point) :
    P ∈ W.integralPointSet K ↔
      P ≠ 0 ∧ ∀ v : HeightOneSpectrum A,
        Affine.Point.reduction (v.valuation K) P ≠
          Affine.Point.reduction (v.valuation K) (0 : (W.baseChange K).toAffine.Point) := by
  constructor
  · intro hP
    refine ⟨PaperLib.WeierstrassCurve.ne_zero_of_mem_integralPointSet (W := W) hP, fun v ↦ ?_⟩
    exact PaperLib.WeierstrassCurve.reduction_ne_reduction_zero_of_mem_integralPointSet
      (E := W) v hP
  · rintro ⟨hP0, hred⟩
    obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
    have hx_le : ∀ v : HeightOneSpectrum A, v.valuation K x ≤ 1 := by
      intro v
      by_contra! hv
      have h0 := hred v
      rw [Affine.Point.reduction_some_of_one_lt (v.valuation K) hns hv,
        Affine.Point.reduction_zero] at h0
      exact h0 rfl
    obtain ⟨x₀, hx₀⟩ :=
      RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one K x hx_le)
    exact (PaperLib.WeierstrassCurve.some_mem_integralPointSet_iff_isInteger_x (W := W) hns).mpr
      ⟨x₀, hx₀⟩

/-- `E(ℚ)` is trivial if and only if `(minimalModel E)(ℚ)` is trivial. -/
theorem minimalModel_trivial_iff (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∀ P : E.toAffine.Point, P = 0) ↔ ∀ P : (minimalModel E).toAffine.Point, P = 0 := by
  classical
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hCm : C • E = minimalModel E := hC.trans (minimalModel_def E).symm
  let e : (minimalModel E).toAffine.Point ≃+ E.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hCm.symm).trans
      (Affine.Point.addEquivVariableChange E C)
  constructor
  · intro hE P
    exact e.injective ((hE (e P)).trans (map_zero e).symm)
  · intro hm P
    have hP : e.symm P = 0 := hm (e.symm P)
    simpa only [AddEquiv.apply_symm_apply, map_zero] using congrArg e hP

/-- An `(𝓞 K)`-solution `(x, y)` to the Weierstrass equation of `W : WeierstrassCurve ℤ` (over
`K`) produces an integral point in `(W.baseChange (𝓞 K)).integralPointSet K`. -/
theorem algebraMap_some_mem_integralPointSet_of_equation {K : Type*} [Field K]
    (W : WeierstrassCurve ℤ) [(W.baseChange K).IsElliptic] {x y : 𝓞 K}
    (hEq : (W.baseChange K).toAffine.Equation (x : K) (y : K)) :
    let hns : ((W.baseChange (𝓞 K)).baseChange K).toAffine.Nonsingular
        (algebraMap (𝓞 K) K x) (algebraMap (𝓞 K) K y) :=
      (baseChange_baseChange_eq (S := 𝓞 K) (K := K) W).symm ▸
        (Affine.equation_iff_nonsingular.mp hEq)
    (Affine.Point.some (algebraMap (𝓞 K) K x) (algebraMap (𝓞 K) K y) hns :
        ((W.baseChange (𝓞 K)).baseChange K).toAffine.Point) ∈
      (W.baseChange (𝓞 K)).integralPointSet K :=
  PaperLib.WeierstrassCurve.algebraMap_some_mem_integralPointSet
    (W := W.baseChange (𝓞 K)) x y _

end IntegralPointEquivalence

/-! ### 2. Theorem 1: Non-Existence of Cyclotomic Integral Points -/

section TheoremOne

private lemma ringOfIntegers_map_primesOver {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (σ : K ≃ₐ[ℚ] K) {P : Ideal (𝓞 K)} [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] :
    (P.comap ((NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 K ≃+* 𝓞 K) :
        𝓞 K →+* 𝓞 K)).IsPrime ∧
      (P.comap ((NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : 𝓞 K ≃+* 𝓞 K) :
        𝓞 K →+* 𝓞 K)).LiesOver (Ideal.span {(p : ℤ)}) := by
  let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  refine ⟨inferInstance, ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under_def, Ideal.comap_comap]
  have hcomp : ((σO : 𝓞 K →+* 𝓞 K).comp (algebraMap ℤ (𝓞 K))) = algebraMap ℤ (𝓞 K) := by
    ext n
    simp [σO]
  rw [hcomp, ← Ideal.under_def, ← P.over_def (Ideal.span {(p : ℤ)})]

private lemma valuation_map_eq_of_unique_prime {K : Type*} [Field K] [NumberField K]
    {p k : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]
    (𝔓 : HeightOneSpectrum (𝓞 K)) [𝔓.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : K ≃ₐ[ℚ] K) (x : K) :
    𝔓.valuation K (σ x) = 𝔓.valuation K x := by
  let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcard := IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow p k K
  have hmem₁ : 𝔓.asIdeal ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
    ⟨𝔓.isPrime, inferInstance⟩
  have hmem₂ : 𝔓.asIdeal.comap (σO : 𝓞 K →+* 𝓞 K) ∈
      Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) := by
    obtain ⟨h1, h2⟩ := ringOfIntegers_map_primesOver σ (p := p) (P := 𝔓.asIdeal)
    exact ⟨h1, h2⟩
  have hsub : Set.Subsingleton (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) := by
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hcard
    rw [hQ]
    exact Set.subsingleton_singleton
  have heq : 𝔓.asIdeal.comap (σO : 𝓞 K →+* 𝓞 K) = 𝔓.asIdeal := hsub hmem₂ hmem₁
  have hmap₁ : 𝔓.asIdeal.map (σO : 𝓞 K →+* 𝓞 K) ≤ 𝔓.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr heq.ge
  have hmap₂ : 𝔓.asIdeal.map (σO.symm : 𝓞 K →+* 𝓞 K) ≤ 𝔓.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, ← heq, Ideal.mem_comap]
    simpa using hy
  suffices hInt : ∀ a : 𝓞 K, 𝔓.intValuation (σO a) = 𝔓.intValuation a by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    have hσb : (algebraMap (𝓞 K) K (σO b)) ≠ 0 := by
      intro h0
      apply nonZeroDivisors.ne_zero hb
      have h0' : σO b = 0 := (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using h0)
      exact σO.injective (by simpa using h0')
    have hmap : σ (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
        algebraMap (𝓞 K) K (σO a) / algebraMap (𝓞 K) K (σO b) := by
      rw [map_div₀]
      rfl
    rw [hmap, map_div₀, map_div₀, 𝔓.valuation_of_algebraMap, 𝔓.valuation_of_algebraMap,
      𝔓.valuation_of_algebraMap, 𝔓.valuation_of_algebraMap, hInt a, hInt b]
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have haσ : σO a ≠ 0 := fun h ↦ ha (σO.injective (by simpa using h))
  have hle : ∀ m : ℕ, 𝔓.intValuation (σO a) ≤ WithZero.exp (-↑m) ↔
      𝔓.intValuation a ≤ WithZero.exp (-↑m) := by
    intro m
    rw [𝔓.intValuation_le_pow_iff_mem, 𝔓.intValuation_le_pow_iff_mem]
    constructor
    · intro hmem
      have hm := Ideal.mem_map_of_mem (σO.symm : 𝓞 K →+* 𝓞 K) hmem
      rw [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at hm
      exact Ideal.pow_right_mono hmap₂ m (Ideal.map_pow (σO.symm : 𝓞 K →+* 𝓞 K) 𝔓.asIdeal m ▸ hm)
    · intro hmem
      have hm := Ideal.mem_map_of_mem (σO : 𝓞 K →+* 𝓞 K) hmem
      exact Ideal.pow_right_mono hmap₁ m (Ideal.map_pow (σO : 𝓞 K →+* 𝓞 K) 𝔓.asIdeal m ▸ hm)
  let n₁ := multiplicity 𝔓.asIdeal (Ideal.span {σO a})
  let n₂ := multiplicity 𝔓.asIdeal (Ideal.span {a})
  have hv₁ : 𝔓.intValuation (σO a) = WithZero.exp (-↑n₁) :=
    𝔓.intValuation_eq_exp_neg_multiplicity haσ
  have hv₂ : 𝔓.intValuation a = WithZero.exp (-↑n₂) :=
    𝔓.intValuation_eq_exp_neg_multiplicity ha
  exact le_antisymm
    (hv₂ ▸ (hle n₂).mpr (hv₂ ▸ le_rfl))
    (hv₁ ▸ (hle n₁).mp (hv₁ ▸ le_rfl))

private lemma quotient_equiv_zmod_of_inertiaDeg_eq_one {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hdeg : P.inertiaDeg ℤ = 1) :
    Nonempty (ZMod p ≃+* (𝓞 K ⧸ P)) ∧
      Function.Surjective (algebraMap ℤ (𝓞 K ⧸ P)) := by
  classical
  have habs : P.absNorm = p := by
    have hpow := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) P
    rw [hdeg, pow_one, Ideal.absNorm_span_singleton] at hpow
    simpa using hpow.symm
  have hcardP : Nat.card (𝓞 K ⧸ P) = p := by
    rw [← Ideal.absNorm_eq_natCard, habs]
  have hfinP : Finite (𝓞 K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hcardP]; exact (Fact.out : p.Prime).ne_zero)
  have hmaxP : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  have hmaxp : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let f : (ℤ ⧸ Ideal.span {(p : ℤ)}) →+* (𝓞 K ⧸ P) :=
    Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (algebraMap ℤ (𝓞 K ⧸ P)) fun n hn ↦ by
      have hn' : algebraMap ℤ (𝓞 K) n ∈ P := by
        rw [← Ideal.mem_comap, ← Ideal.under_def, ← P.over_def (Ideal.span {(p : ℤ)})]
        exact hn
      rw [IsScalarTower.algebraMap_apply ℤ (𝓞 K) (𝓞 K ⧸ P), Ideal.Quotient.algebraMap_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn'
  have hinj : Function.Injective f := RingHom.injective f
  let : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Fintype.ofEquiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hcard_eq : Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = Fintype.card (𝓞 K ⧸ P) := by
    rw [Fintype.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, ZMod.card,
      ← Nat.card_eq_fintype_card, hcardP]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  refine ⟨⟨(Int.quotientSpanNatEquivZMod p).symm.trans (RingEquiv.ofBijective f hbij)⟩, ?_⟩
  intro y
  obtain ⟨z0, hz0⟩ := hbij.2 y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z0
  refine ⟨z, ?_⟩
  simpa [f, Ideal.Quotient.lift_mk] using hz0

private lemma residueField_equiv_zmod_of_inertiaDeg_eq_one {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (𝔓 : HeightOneSpectrum (𝓞 K))
    [𝔓.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hdeg : 𝔓.asIdeal.inertiaDeg ℤ = 1) :
    Nonempty (ZMod p ≃+* ResidueField (𝔓.valuation K).valuationSubring) := by
  have hmax : 𝔓.asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal 𝔓.asIdeal (Ideal.span {(p : ℤ)})
  let O := (𝔓.valuation K).valuationSubring
  let fO : 𝓞 K →+* O :=
    { toFun a := ⟨algebraMap (𝓞 K) K a,
        ((𝔓.valuation K).mem_valuationSubring_iff _).mpr (𝔓.valuation_le_one a)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' a b := Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' a b := Subtype.ext (map_add _ a b) }
  let : Algebra (𝓞 K) O := RingHom.toAlgebra fO
  let : IsScalarTower (𝓞 K) O K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsLocalization.AtPrime O 𝔓.asIdeal := 𝔓.isLocalization_valuationSubring
  let e₁ : (𝓞 K ⧸ 𝔓.asIdeal) ≃+* ResidueField O :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔓.asIdeal O).toRingEquiv
  obtain ⟨⟨e₀⟩, _⟩ := quotient_equiv_zmod_of_inertiaDeg_eq_one (p := p) 𝔓.asIdeal hdeg
  exact ⟨e₀.trans e₁⟩

private lemma mem_inertiaSubgroup_of_unique_prime_of_inertiaDeg_eq_one {K : Type*} [Field K]
    [NumberField K] {p k : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]
    (𝔓 : HeightOneSpectrum (𝓞 K)) [𝔓.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hdeg : 𝔓.asIdeal.inertiaDeg ℤ = 1) (σ : K ≃ₐ[ℚ] K) :
    ∃ g : (𝔓.valuation K).valuationSubring.decompositionSubgroup ℚ,
      (g : K ≃ₐ[ℚ] K) = σ ∧
      g ∈ (𝔓.valuation K).valuationSubring.inertiaSubgroup ℚ := by
  have hval := valuation_map_eq_of_unique_prime (p := p) (k := k) 𝔓 σ
  have hg : σ ∈ (𝔓.valuation K).valuationSubring.decompositionSubgroup ℚ :=
    Valuation.mem_decompositionSubgroup_valuationSubring (𝔓.valuation K) hval
  let g : (𝔓.valuation K).valuationSubring.decompositionSubgroup ℚ := ⟨σ, hg⟩
  refine ⟨g, rfl, ?_⟩
  rw [Valuation.mem_inertiaSubgroup_valuationSubring_iff]
  intro x hx
  have hsurj : Function.Surjective (algebraMap ℤ (𝓞 K ⧸ 𝔓.asIdeal)) :=
    (quotient_equiv_zmod_of_inertiaDeg_eq_one (p := p) 𝔓.asIdeal hdeg).2
  have hmax : 𝔓.asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal 𝔓.asIdeal (Ideal.span {(p : ℤ)})
  have step : ∀ (a b : 𝓞 K), b ∉ 𝔓.asIdeal →
      x * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a →
      𝔓.valuation K ((g : K ≃ₐ[ℚ] K) x - x) < 1 := by
    intro a b hb hxa
    obtain ⟨b', i, hi, hbi⟩ := hmax.exists_inv hb
    obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk 𝔓.asIdeal (a * b'))
    have hsub : a - z * b ∈ 𝔓.asIdeal := by
      have h1 : (Ideal.Quotient.mk 𝔓.asIdeal) (a * b' - z) = 0 := by
        rw [map_sub]
        change Ideal.Quotient.mk 𝔓.asIdeal (a * b') -
          (algebraMap ℤ (𝓞 K ⧸ 𝔓.asIdeal)) z = 0
        rw [hz, sub_self]
      have h1' : a * b' - (z : 𝓞 K) ∈ 𝔓.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have h2 : a - z * b = a * (1 - b * b') + b * (a * b' - z) := by ring
      have h1b : 1 - b * b' ∈ 𝔓.asIdeal := by
        have hbi' : 1 - b * b' = i := by
          rw [mul_comm]
          exact sub_eq_iff_eq_add'.mpr hbi.symm
        rw [hbi']
        exact hi
      rw [h2]
      exact add_mem (Ideal.mul_mem_left _ _ h1b) (Ideal.mul_mem_left _ _ h1')
    have hvsub : 𝔓.valuation K (algebraMap (𝓞 K) K (a - z * b)) < 1 := by
      rw [𝔓.valuation_lt_one_iff_mem]
      exact hsub
    have hvb : 𝔓.valuation K (algebraMap (𝓞 K) K b) = 1 :=
      𝔓.valuation_eq_one_iff_notMem.mpr hb
    have hxz : 𝔓.valuation K (x - (z : K)) < 1 := by
      have hmul : (x - (z : K)) * algebraMap (𝓞 K) K b =
          algebraMap (𝓞 K) K (a - z * b) := by
        rw [sub_mul, hxa, map_sub, map_mul, map_intCast]
      have hveq : 𝔓.valuation K (x - (z : K)) * 1 =
          𝔓.valuation K (algebraMap (𝓞 K) K (a - z * b)) := by
        rw [← hvb, ← map_mul, hmul]
      rw [← mul_one (𝔓.valuation K (x - (z : K))), hveq]
      exact hvsub
    have hσz : σ (z : K) = (z : K) := by simp
    have hdiff : σ x - x = σ (x - (z : K)) - (x - (z : K)) := by
      rw [map_sub, hσz]
      ring
    rw [show (g : K ≃ₐ[ℚ] K) x - x = σ x - x from rfl, hdiff]
    exact Valuation.map_sub_lt (𝔓.valuation K) (by rw [hval]; exact hxz) hxz
  obtain ⟨a, b, hxa⟩ := 𝔓.exists_primeCompl_mul_eq_or_mul_eq x
  rcases hxa with hxa | hxa
  · exact step a b b.2 hxa
  · have hvb : 𝔓.valuation K (algebraMap (𝓞 K) K (b : 𝓞 K)) = 1 :=
      𝔓.valuation_eq_one_iff_notMem.mpr b.2
    have hva : 𝔓.valuation K (algebraMap (𝓞 K) K a) ≤ 1 := 𝔓.valuation_le_one a
    have hmul : 𝔓.valuation K x * 𝔓.valuation K (algebraMap (𝓞 K) K a) = 1 := by
      rw [← map_mul, hxa, hvb]
    have hxa_one : 𝔓.valuation K (algebraMap (𝓞 K) K a) = 1 := by
      by_contra hne
      have hlt : 𝔓.valuation K (algebraMap (𝓞 K) K a) < 1 := lt_of_le_of_ne hva hne
      have hlt2 : (1 : WithZero (Multiplicative ℤ)) < 1 :=
        calc (1 : WithZero (Multiplicative ℤ))
            = 𝔓.valuation K x * 𝔓.valuation K (algebraMap (𝓞 K) K a) := hmul.symm
          _ ≤ 1 * 𝔓.valuation K (algebraMap (𝓞 K) K a) := mul_le_mul_left hx _
          _ = 𝔓.valuation K (algebraMap (𝓞 K) K a) := one_mul _
          _ < 1 := hlt
      exact lt_irrefl 1 hlt2
    have ha_not : a ∉ 𝔓.asIdeal := by
      rw [← 𝔓.valuation_lt_one_iff_mem (K := K), hxa_one]
      exact lt_irrefl 1
    exact step b a ha_not hxa

private lemma point_map_comp {R S F K L : Type*} [CommRing R] [CommRing S] [Field F] [Field K]
    [Field L] [DecidableEq F] [DecidableEq K] [DecidableEq L] [Algebra R S] [Algebra R F]
    [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra R L] [Algebra S L] [IsScalarTower R S L] {W : WeierstrassCurve R}
    (f : F →ₐ[S] K) (g : K →ₐ[S] L) (P : (W⁄F).toAffine.Point) :
    Affine.Point.map g (Affine.Point.map f P) = Affine.Point.map (g.comp f) P := by
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h => simp [Affine.Point.map_some]

private lemma isElliptic_integralModel_of_eq {O K : Type*} [CommRing O] [Field K] [Algebra O K]
    {V₁ V₂ : WeierstrassCurve K} (hV : V₁ = V₂) [IsIntegral O V₁]
    (hEll₁ : (integralModel O V₁).IsElliptic) [IsIntegral O V₂] :
    (integralModel O V₂).IsElliptic := by
  subst hV
  exact hEll₁

private lemma reductionHom_cast_eq_zero_iff {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [DecidableEq K]
    [DecidableEq (ResidueField v.valuationSubring)] {V₁ V₂ : WeierstrassCurve K} (hV : V₁ = V₂)
    [h1 : IsIntegral v.valuationSubring V₁]
    [h2 : (integralModel v.valuationSubring V₁).IsElliptic]
    [h3 : IsIntegral v.valuationSubring V₂]
    [h4 : (integralModel v.valuationSubring V₂).IsElliptic]
    (P : V₁.toAffine.Point) :
    @Affine.Point.reductionHom K Γ₀ _ _ v V₂.toAffine h3 h4 _ _
        (cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) hV) P) = 0 ↔
      @Affine.Point.reductionHom K Γ₀ _ _ v V₁.toAffine h1 h2 _ _ P = 0 := by
  subst hV
  rfl

private lemma cast_point_eq_zero_iff {K : Type*} [Field K] {V₁ V₂ : WeierstrassCurve K}
    (hV : V₁ = V₂) (P : V₁.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) hV) P =
        (0 : V₂.toAffine.Point) ↔ P = 0 := by
  subst hV
  rfl

private lemma reduction_cast_eq_zero_iff {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {V₁ V₂ : WeierstrassCurve K}
    (hV : V₁ = V₂) [h1 : IsIntegral v.valuationSubring V₁]
    [h2 : IsIntegral v.valuationSubring V₂] (P : V₁.toAffine.Point) :
    @Affine.Point.reduction K Γ₀ _ _ v V₂.toAffine h2
        (cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) hV) P) =
      @Affine.Point.reduction K Γ₀ _ _ v V₂.toAffine h2 (0 : V₂.toAffine.Point) ↔
      @Affine.Point.reduction K Γ₀ _ _ v V₁.toAffine h1 P =
        @Affine.Point.reduction K Γ₀ _ _ v V₁.toAffine h1 (0 : V₁.toAffine.Point) := by
  subst hV
  rfl

private lemma card_point_residueField {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}
    (W : WeierstrassCurve ℤ) (e : ZMod p ≃+* ResidueField O) :
    Nat.card ((W.map (algebraMap ℤ O)).map (residue O)).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have hR_eq : (W.map (algebraMap ℤ O)).map (residue O) =
      (W.map (Int.castRingHom (ZMod p))).map e.toRingHom := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [hR_eq,
    Nat.card_congr
      ((W.map (Int.castRingHom (ZMod p))).map e.toRingHom).toAffine.nonsingularPointEquiv,
    Nat.card_congr (W.map (Int.castRingHom (ZMod p))).toAffine.nonsingularPointEquiv]
  exact (Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun xy ↦
    (Affine.map_nonsingular _ e.injective xy.1 xy.2).symm).optionCongr).symm

/-- **Theorem 1 (`main.tex:318-322`, membership form)**: If `E/ℚ` is an elliptic curve with
`E(ℚ) = {0}`, `p ∈ ramifiedDensitySet E`, `1 ≤ n`, and `K` is a `p^n`-th cyclotomic extension of
`ℚ`, then `((minimalIntegralModel E).baseChange (𝓞 K)).integralPointSet K` contains no point. -/
theorem notMem_integralPointSet_cyclotomic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hE0 : ∀ P : E.toAffine.Point, P = 0) {p n : ℕ} (hp : p ∈ ramifiedDensitySet E)
    (hn : 1 ≤ n) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K]
    (P : (((minimalIntegralModel E).baseChange (𝓞 K)).baseChange K).toAffine.Point) :
    P ∉ ((minimalIntegralModel E).baseChange (𝓞 K)).integralPointSet K := by
  classical
  intro hP
  obtain ⟨hp_prime, hpN, hcop⟩ := (mem_ramifiedDensitySet_iff (E := E)).mp hp
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  subst hk
  let W := minimalIntegralModel E
  let W₀ := minimalModel E
  have hW_rat : W.baseChange ℚ = W₀ := minimalIntegralModel_baseChange E
  have hW_eq : (W.baseChange (𝓞 K)).baseChange K = W₀.baseChange K := by
    rw [baseChange_baseChange_eq W, ← hW_rat, baseChange_baseChange_eq W]
  let P' : (W₀.baseChange K).toAffine.Point :=
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) hW_eq) P
  have hpmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P_id, hPmax, hPover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) fun x hx ↦ by
      rw [RingHom.mem_ker, ← map_zero (algebraMap ℤ (𝓞 K)),
        (FaithfulSMul.algebraMap_injective ℤ (𝓞 K)).eq_iff] at hx
      subst hx
      exact Ideal.zero_mem _
  have hPne : P_id ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : 𝓞 K) ∈ P_id := by
      have : (p : ℤ) ∈ Ideal.under ℤ P_id := by
        rw [hPover]
        exact Ideal.subset_span rfl
      simpa using this
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact Nat.cast_ne_zero.mpr hp_prime.ne_zero hp_mem
  let 𝔓 : HeightOneSpectrum (𝓞 K) := ⟨P_id, hPmax.isPrime, hPne⟩
  have : 𝔓.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hPover.symm⟩
  have hdeg : 𝔓.asIdeal.inertiaDeg ℤ = 1 :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow p k K 𝔓.asIdeal
  have hΔ_not : (W.baseChange (𝓞 K)).Δ ∉ 𝔓.asIdeal := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, ← Ideal.mem_comap,
      ← Ideal.under_def, ← 𝔓.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]
    exact (not_dvd_conductor_iff_not_dvd_Δ E hp_prime).mp hpN
  let hIntW_base : IsIntegral (𝔓.valuation K).valuationSubring
      ((W.baseChange (𝓞 K)).baseChange K) :=
    PaperLib.WeierstrassCurve.instIsIntegralValuationSubringBaseChange (W.baseChange (𝓞 K)) 𝔓
  let hEllW_base : (integralModel (𝔓.valuation K).valuationSubring
      ((W.baseChange (𝓞 K)).baseChange K)).IsElliptic :=
    PaperLib.WeierstrassCurve.isElliptic_integralModel_baseChange_of_notMem
      (W.baseChange (𝓞 K)) (F := K) 𝔓 hΔ_not
  let hIntW : IsIntegral (𝔓.valuation K).valuationSubring (W₀.baseChange K) := by
    rw [← hW_eq]
    exact hIntW_base
  let hEllW : (integralModel (𝔓.valuation K).valuationSubring (W₀.baseChange K)).IsElliptic :=
    isElliptic_integralModel_of_eq hW_eq hEllW_base
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ k.succ} ℚ K
  let : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  let Q : (W₀.baseChange K).toAffine.Point :=
    ∑ σ : (K ≃ₐ[ℚ] K), Affine.Point.map σ.toAlgHom P'
  have hQ_inv : ∀ τ : (K ≃ₐ[ℚ] K), Affine.Point.map τ.toAlgHom Q = Q := by
    intro τ
    dsimp [Q]
    rw [map_sum]
    have hcomp : ∀ σ : (K ≃ₐ[ℚ] K),
        Affine.Point.map τ.toAlgHom (Affine.Point.map σ.toAlgHom P') =
          Affine.Point.map (τ * σ).toAlgHom P' := fun σ ↦ by
      change Affine.Point.map τ.toAlgHom (Affine.Point.map σ.toAlgHom P') =
        Affine.Point.map (τ.toAlgHom.comp σ.toAlgHom) P'
      exact point_map_comp σ.toAlgHom τ.toAlgHom P'
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : (K ≃ₐ[ℚ] K) ↦ Affine.Point.map σ.toAlgHom P')
  have hQ_coords : Q.xCoord ∈ Set.range (algebraMap ℚ K) ∧
      Q.yCoord ∈ Set.range (algebraMap ℚ K) := by
    have hfix : ∀ s : K, (∀ τ : (K ≃ₐ[ℚ] K), τ s = s) → s ∈ Set.range (algebraMap ℚ K) := by
      intro s hs
      have hs1 : s ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) :=
        fun τ ↦ hs τ.1
      rw [IsGalois.fixedField_top] at hs1
      exact IntermediateField.mem_bot.mp hs1
    refine ⟨hfix _ fun τ ↦ ?_, hfix _ fun τ ↦ ?_⟩
    · have h := congrArg Affine.Point.xCoord (hQ_inv τ)
      rwa [Affine.Point.xCoord_map] at h
    · have h := congrArg Affine.Point.yCoord (hQ_inv τ)
      rwa [Affine.Point.yCoord_map] at h
  have hQ0 : Q = 0 := by
    obtain ⟨Q₀, hQ₀⟩ := (Affine.Point.exists_map_eq_iff Q (Algebra.ofId ℚ K)).mpr hQ_coords
    have hQ₀0 : Q₀ = 0 := by
      by_contra hne
      obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
      have hns' : W₀.toAffine.Nonsingular x y := baseChange_rat_self W₀ ▸ hns
      exact Affine.Point.some_ne_zero hns' ((minimalModel_trivial_iff E).mp hE0 (.some x y hns'))
    rw [← hQ₀, hQ₀0, Affine.Point.map_zero]
  have hred_sum :
      Fintype.card (K ≃ₐ[ℚ] K) • Affine.Point.reductionHom (𝔓.valuation K) P' = 0 := by
    have h0 : Affine.Point.reductionHom (𝔓.valuation K) Q = 0 := by
      rw [hQ0, map_zero]
    dsimp [Q] at h0
    rw [map_sum] at h0
    have hσ : ∀ σ : (K ≃ₐ[ℚ] K),
        Affine.Point.reductionHom (𝔓.valuation K) (Affine.Point.map σ.toAlgHom P') =
          Affine.Point.reductionHom (𝔓.valuation K) P' := by
      intro σ
      obtain ⟨g, hg, hgin⟩ :=
        mem_inertiaSubgroup_of_unique_prime_of_inertiaDeg_eq_one (p := p) (k := k) 𝔓 hdeg σ
      have hg' : (g : K ≃ₐ[ℚ] K).toAlgHom = σ.toAlgHom := by
        ext x
        exact congrArg (fun f : K ≃ₐ[ℚ] K ↦ f x) hg
      rw [← hg']
      exact Affine.Point.reductionHom_map_of_mem_inertiaSubgroup (𝔓.valuation K) hgin P'
    simp_rw [hσ, Finset.sum_const, Finset.card_univ] at h0
    exact h0
  have hcard_gal : Fintype.card (K ≃ₐ[ℚ] K) = p ^ k * (p - 1) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K]
    have hpos : 0 < p ^ k.succ := pow_pos hp_prime.pos _
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hpos)]
    exact Nat.totient_prime_pow_succ hp_prime k
  rw [hcard_gal] at hred_sum
  have hred_mod : cardModP E p • Affine.Point.reductionHom (𝔓.valuation K) P' = 0 := by
    let O := (𝔓.valuation K).valuationSubring
    obtain ⟨e⟩ := residueField_equiv_zmod_of_inertiaDeg_eq_one (p := p) 𝔓 hdeg
    have hmodO : integralModel O (W₀.baseChange K) = W.map (algebraMap ℤ O) := by
      apply WeierstrassCurve.integralModel_eq_of_baseChange_eq
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      have hcomp : (algebraMap O K).comp (algebraMap ℤ O) = algebraMap ℤ K :=
        RingHom.ext_int _ _
      rw [hcomp]
      change W.baseChange K = W₀.baseChange K
      rw [← hW_rat, baseChange_baseChange_eq (S := ℚ) (K := K) W]
    have hcard_R :
        Nat.card ((integralModel O (W₀.baseChange K)).map (residue O)).toAffine.Point =
          cardModP E p := by
      rw [hmodO, cardModP_def]
      exact card_point_residueField W e
    have hkill := card_nsmul_eq_zero' (x := Affine.Point.reductionHom (𝔓.valuation K) P')
    rwa [hcard_R] at hkill
  have hcop_pow : Nat.Coprime (p ^ k * (p - 1)) (cardModP E p) :=
    ((hcop.coprime_dvd_left (dvd_mul_right p (p - 1))).pow_left k).mul_left
      (hcop.coprime_dvd_left (dvd_mul_left (p - 1) p))
  have hzero' : Affine.Point.reductionHom (𝔓.valuation K) P' = 0 := by
    have hdvd₁ : addOrderOf (Affine.Point.reductionHom (𝔓.valuation K) P') ∣ p ^ k * (p - 1) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hred_sum
    have hdvd₂ : addOrderOf (Affine.Point.reductionHom (𝔓.valuation K) P') ∣ cardModP E p :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hred_mod
    have hord1 : addOrderOf (Affine.Point.reductionHom (𝔓.valuation K) P') = 1 :=
      Nat.dvd_one.mp (hcop_pow ▸ Nat.dvd_gcd hdvd₁ hdvd₂)
    rw [← one_nsmul (Affine.Point.reductionHom (𝔓.valuation K) P'), ← hord1,
      addOrderOf_nsmul_eq_zero]
  have hzero : @Affine.Point.reductionHom K (WithZero (Multiplicative ℤ)) _ _ (𝔓.valuation K)
      ((W.baseChange (𝓞 K)).baseChange K).toAffine hIntW_base hEllW_base _ _ P = 0 := by
    exact (@reductionHom_cast_eq_zero_iff K _ (WithZero (Multiplicative ℤ)) _ (𝔓.valuation K) _ _
      ((W.baseChange (𝓞 K)).baseChange K) (W₀.baseChange K) hW_eq
      hIntW_base hEllW_base hIntW hEllW P).mp hzero'
  exact PaperLib.WeierstrassCurve.reductionHom_ne_zero_of_notMem_of_mem_integralPointSet
    (W.baseChange (𝓞 K)) 𝔓 hΔ_not hP hzero

/-- **Theorem 1 (`main.tex:318-322`, empty integral-point set form)**: Under the hypotheses of
Theorem 1, the `(𝓞 K)`-integral point set of `minimalIntegralModel E` is empty. -/
theorem integralPointSet_cyclotomic_eq_empty (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hE0 : ∀ P : E.toAffine.Point, P = 0) {p n : ℕ} (hp : p ∈ ramifiedDensitySet E)
    (hn : 1 ≤ n) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K] :
    ((minimalIntegralModel E).baseChange (𝓞 K)).integralPointSet K = ∅ :=
  Set.eq_empty_of_forall_notMem fun P ↦ notMem_integralPointSet_cyclotomic E hE0 hp hn P

/-- **Theorem 1 (`main.tex:327`, reduction-to-zero form)**: Every nonzero `K`-point on
`minimalIntegralModel E` reduces to `0` modulo some finite prime of `𝓞 K`. -/
theorem no_nonzero_reduction_cyclotomic_points (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hE0 : ∀ P : E.toAffine.Point, P = 0) {p n : ℕ} (hp : p ∈ ramifiedDensitySet E)
    (hn : 1 ≤ n) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K]
    (P : ((minimalIntegralModel E).baseChange K).toAffine.Point) (hP : P ≠ 0) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      Affine.Point.reduction (v.valuation K) P =
        Affine.Point.reduction (v.valuation K)
          (0 : ((minimalIntegralModel E).baseChange K).toAffine.Point) := by
  let W := minimalIntegralModel E
  have hW : W.baseChange K = (W.baseChange (𝓞 K)).baseChange K :=
    (baseChange_baseChange_eq W).symm
  let P' : ((W.baseChange (𝓞 K)).baseChange K).toAffine.Point :=
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) hW) P
  have hP'0 : P' ≠ 0 := by
    intro h0
    exact hP ((cast_point_eq_zero_iff hW P).mp h0)
  have hnot : P' ∉ (W.baseChange (𝓞 K)).integralPointSet K :=
    notMem_integralPointSet_cyclotomic E hE0 hp hn P'
  rw [mem_integralPointSet_iff_forall_reduction_ne] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot hP'0
  refine ⟨v, ?_⟩
  let h1 : IsIntegral (v.valuation K).valuationSubring (W.baseChange K) := by
    rw [hW]
    exact PaperLib.WeierstrassCurve.instIsIntegralValuationSubringBaseChange
      (W.baseChange (𝓞 K)) v
  let h2 : IsIntegral (v.valuation K).valuationSubring ((W.baseChange (𝓞 K)).baseChange K) :=
    PaperLib.WeierstrassCurve.instIsIntegralValuationSubringBaseChange (W.baseChange (𝓞 K)) v
  exact (@reduction_cast_eq_zero_iff K _ (WithZero (Multiplicative ℤ)) _ (v.valuation K)
    (W.baseChange K) ((W.baseChange (𝓞 K)).baseChange K) hW h1 h2 P).mp hv

/-- **Theorem 1 (`main.tex:318-322`, Weierstrass equation form)**: The minimal integral
Weierstrass equation of `E` has no solutions `(x, y) ∈ (𝓞 K)²` over `K`. -/
theorem no_cyclotomic_integral_weierstrass_solutions (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hE0 : ∀ P : E.toAffine.Point, P = 0) {p n : ℕ} (hp : p ∈ ramifiedDensitySet E)
    (hn : 1 ≤ n) {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K]
    (x y : 𝓞 K) :
    ¬ ((minimalIntegralModel E).baseChange K).toAffine.Equation (x : K) (y : K) := by
  intro hEq
  have : (((minimalIntegralModel E).baseChange K).IsElliptic) := by
    rw [← baseChange_baseChange_eq (R := ℤ) (S := ℚ) (K := K),
      minimalIntegralModel_baseChange]
    have := isElliptic_minimalModel E
    infer_instance
  exact notMem_integralPointSet_cyclotomic E hE0 hp hn _
    (algebraMap_some_mem_integralPointSet_of_equation (minimalIntegralModel E) hEq)

end TheoremOne

/-! ### 3. Joint Non-Vacuity Witness (`y² = x³ - x - 1`) -/

section WitnessCurve368b1

/-- The rational elliptic curve `y² = x³ - x - 1` (discriminant `-368`). -/
def witnessCurve368b1 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, -1⟩

theorem witnessCurve368b1_def : witnessCurve368b1 = ⟨0, 0, 0, -1, -1⟩ := by rfl

/-- The integral Weierstrass model `y² = x³ - x - 1` over `ℤ`. -/
def witnessCurve368b1Int : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, -1⟩

theorem witnessCurve368b1Int_def : witnessCurve368b1Int = ⟨0, 0, 0, -1, -1⟩ := by rfl

theorem Δ_witnessCurve368b1Int : witnessCurve368b1Int.Δ = -368 := by
  norm_num [witnessCurve368b1Int, Δ, b₂, b₄, b₆, b₈]

theorem Δ_witnessCurve368b1 : witnessCurve368b1.Δ = -368 := by
  norm_num [witnessCurve368b1, Δ, b₂, b₄, b₆, b₈]

instance isElliptic_witnessCurve368b1 : witnessCurve368b1.IsElliptic := by
  rw [isElliptic_iff, Δ_witnessCurve368b1]
  norm_num

instance isCharNeTwoNF_witnessCurve368b1 : witnessCurve368b1.IsCharNeTwoNF :=
  ⟨by simp [witnessCurve368b1], by simp [witnessCurve368b1]⟩

theorem witnessCurve368b1Int_baseChange :
    witnessCurve368b1Int.baseChange ℚ = witnessCurve368b1 := by
  ext <;> simp [WeierstrassCurve.baseChange, witnessCurve368b1Int, witnessCurve368b1]

/-- `y² = x³ - x - 1` is globally minimal over `ℤ`, since `|-368| < 2¹²`. -/
theorem isGlobalMinimal_witnessCurve368b1 :
    WeierstrassCurve.IsGlobalMinimal ℤ witnessCurve368b1 := by
  refine WeierstrassCurve.IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  rw [← witnessCurve368b1Int_baseChange]
  refine WeierstrassCurve.isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ witnessCurve368b1Int
    fun hdvd ↦ ?_
  have hle : Ideal.span {witnessCurve368b1Int.Δ} ≤ v.asIdeal ^ 12 := Ideal.dvd_iff_le.mp hdvd
  have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_pow, Δ_witnessCurve368b1Int, Ideal.absNorm_span_singleton] at hnorm_dvd
  have hnorm_ge : 2 ≤ Ideal.absNorm v.asIdeal := by
    by_contra! hlt
    have hcases : Ideal.absNorm v.asIdeal = 0 ∨ Ideal.absNorm v.asIdeal = 1 := by omega
    rcases hcases with h0 | h1
    · have := Int.ideal_span_absNorm_eq_self v.asIdeal
      rw [h0] at this
      exact v.ne_bot (by simpa using this.symm)
    · have := Int.ideal_span_absNorm_eq_self v.asIdeal
      rw [h1] at this
      exact v.isPrime.ne_top (by simpa using this.symm)
  have hpow : 2 ^ 12 ≤ Ideal.absNorm v.asIdeal ^ 12 := Nat.pow_le_pow_left hnorm_ge 12
  have hle368 : Ideal.absNorm v.asIdeal ^ 12 ≤ 368 :=
    Nat.le_of_dvd (by norm_num) (by simpa using hnorm_dvd)
  omega

/-- `y² = x³ - x - 1` is in reduced minimal form over `ℚ`. -/
theorem isReducedMinimal_witnessCurve368b1 :
    WeierstrassCurve.IsReducedMinimal witnessCurve368b1 :=
  isReducedMinimal_iff.mpr ⟨isGlobalMinimal_witnessCurve368b1, by simp [witnessCurve368b1]⟩

theorem minimalModel_witnessCurve368b1 :
    minimalModel witnessCurve368b1 = witnessCurve368b1 := by
  rw [minimalModel_def]
  exact (WeierstrassCurve.eq_reducedMinimalModel isReducedMinimal_witnessCurve368b1 1
    (one_smul _ _)).symm

theorem minimalIntegralModel_witnessCurve368b1 :
    minimalIntegralModel witnessCurve368b1 = witnessCurve368b1Int := by
  rw [minimalIntegralModel_def]
  exact WeierstrassCurve.integralModel_eq_of_baseChange_eq
    (witnessCurve368b1Int_baseChange.trans minimalModel_witnessCurve368b1.symm)

theorem not_three_dvd_conductor_witnessCurve368b1 :
    ¬ 3 ∣ conductor witnessCurve368b1 := by
  rw [not_dvd_conductor_iff_not_dvd_Δ witnessCurve368b1 Nat.prime_three,
    minimalIntegralModel_witnessCurve368b1, Δ_witnessCurve368b1Int]
  norm_num

theorem card_point_witnessCurve368b1Int_zmod_three :
    Nat.card (witnessCurve368b1Int.map (Int.castRingHom (ZMod 3))).toAffine.Point = 1 := by
  have hEll : (witnessCurve368b1Int.map (Int.castRingHom (ZMod 3))).IsElliptic := by
    rw [isElliptic_iff]
    decide
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod 3 × ZMod 3 ↦ xy.2 ^ 2 = xy.1 ^ 3 - xy.1 - 1)
      fun xy ↦ by rw [Affine.equation_iff]; simp [witnessCurve368b1Int, sub_eq_add_neg]),
    Nat.card_eq_fintype_card]
  decide

theorem cardModP_witnessCurve368b1_three : cardModP witnessCurve368b1 3 = 1 := by
  rw [cardModP_def, minimalIntegralModel_witnessCurve368b1,
    card_point_witnessCurve368b1Int_zmod_three]

/-- `3 ∈ ramifiedDensitySet witnessCurve368b1`, since `3 ∤ 368` and `#E(𝔽₃) = 1`. -/
theorem three_mem_ramifiedDensitySet_witnessCurve368b1 :
    3 ∈ ramifiedDensitySet witnessCurve368b1 :=
  (mem_ramifiedDensitySet_iff (E := witnessCurve368b1)).mpr
    ⟨Nat.prime_three, not_three_dvd_conductor_witnessCurve368b1,
      by rw [cardModP_witnessCurve368b1_three]; decide⟩

/-- The rational torsion subgroup of `y² = x³ - x - 1` is trivial, certified at `p = 3`. -/
theorem torsion_witnessCurve368b1_eq_bot :
    AddCommGroup.torsion witnessCurve368b1.toAffine.Point = ⊥ := by
  have hdvd : Nat.card (AddCommGroup.torsion (witnessCurve368b1Int.baseChange ℚ).toAffine.Point) ∣
      Nat.card (witnessCurve368b1Int.map (Int.castRingHom (ZMod 3))).toAffine.Point :=
    PaperLib.WeierstrassCurve.card_torsion_dvd_card_point_zmod_of_odd_prime witnessCurve368b1Int
      Nat.prime_three (by decide) (by rw [Δ_witnessCurve368b1Int]; norm_num)
  rw [card_point_witnessCurve368b1Int_zmod_three, Nat.dvd_one] at hdvd
  rw [← witnessCurve368b1Int_baseChange]
  rw [Nat.card_eq_one_iff_unique] at hdvd
  obtain ⟨huniq, _⟩ := hdvd
  refine le_antisymm (fun P hP ↦ AddSubgroup.mem_bot.mpr ?_) bot_le
  exact congrArg Subtype.val (@Subsingleton.elim _ huniq ⟨P, hP⟩ 0)

private lemma f_witnessCurve368b1 :
    witnessCurve368b1.toAffine.f = X ^ 3 - X - 1 := by
  simp [Affine.f, witnessCurve368b1, sub_eq_add_neg]

private lemma discr_f_witnessCurve368b1 :
    witnessCurve368b1.toAffine.f.discr = ((-23 : ℤ) : ℚ) := by
  rw [f_witnessCurve368b1, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_one]

private lemma irreducible_f_witnessCurve368b1 :
    Irreducible witnessCurve368b1.toAffine.f := by
  rw [f_witnessCurve368b1]
  have := Polynomial.Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (g := (X ^ 3 - X - 1 : ℤ[X])) (by monicity!) (by compute_degree!) fun m hm ↦ by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_sub, eval_pow, eval_X, eval_one] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

private noncomputable instance uniqueFactors_witnessCurve368b1 :
    Unique witnessCurve368b1.toAffine.f.Factors where
  default := ⟨_, irreducible_f_witnessCurve368b1, Affine.monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (Affine.monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_witnessCurve368b1 p.dvd

private lemma finrank_units_and_pid_witnessCurve368b1
    (p : witnessCurve368b1.toAffine.f.Factors) :
    Module.finrank ℤ (Additive (witnessCurve368b1.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 1 ∧
      IsPrincipalIdealRing (witnessCurve368b1.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) := by
  have hp : (p : ℚ[X]) = X ^ 3 - X - 1 := by
    rw [Subsingleton.elim p default]
    exact f_witnessCurve368b1
  have : NumberField (AdjoinRoot (p : ℚ[X])) := .of_module_finite ℚ _
  let r := -AdjoinRoot.root (p : ℚ[X])
  have hr : r ^ 3 - r + 1 = 0 := by
    have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - X - 1 : ℚ[X]) = 0 := by
      rw [← hp]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simp only [map_sub, map_pow, aeval_X, map_one] at h
    dsimp [r]
    linear_combination -h
  have hgen : Algebra.adjoin ℚ {r} = ⊤ := by
    have htop : Algebra.adjoin ℚ {AdjoinRoot.root (p : ℚ[X])} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    refine top_unique (le_trans (le_of_eq htop.symm) (Algebra.adjoin_le_iff.mpr ?_))
    rw [Set.singleton_subset_iff, SetLike.mem_coe]
    simpa [r] using neg_mem (Algebra.self_mem_adjoin_singleton ℚ r)
  obtain ⟨θ, hmin, hθ⟩ :=
    TauCeti.NumberField.Cubic23.exists_minpoly_eq_and_adjoin_eq_top_of_root hr hgen
  exact ⟨(NumberField.finrank_units_integralClosure ℚ _).trans
      (TauCeti.NumberField.Cubic23.units_rank_eq_one hmin hθ),
    (NumberField.isPrincipalIdealRing_integralClosure_iff ℚ _).mpr
      (TauCeti.NumberField.Cubic23.classNumber_eq_one hmin hθ)⟩

private lemma card_selmerGroupA_witnessCurve368b1 :
    Nat.card (witnessCurve368b1.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  classical
  let W := witnessCurve368b1.toAffine
  obtain ⟨hu, hpid⟩ := finrank_units_and_pid_witnessCurve368b1 default
  have : NumberField (AdjoinRoot ((default : W.f.Factors) : ℚ[X])) := .of_module_finite ℚ _
  have hc : Nat.card (ClassGroup (W.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hfg : Monoid.FG (W.ringOfIntegersFactor (𝓞 ℚ) default)ˣ :=
    Group.fg_iff_monoid_fg.mp (NumberField.fg_units_integralClosure ℚ _)
  rw [W.card_selmerGroupA (𝓞 ℚ) ∅, Fintype.prod_unique, W.card_selmerGroupFactor_empty (𝓞 ℚ), hu]
  have hc' : Nat.card (powMonoidHom 2 : ClassGroup (W.ringOfIntegersFactor (𝓞 ℚ) default) →*
      ClassGroup (W.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    apply Nat.dvd_one.mp
    rw [← hc]
    exact Subgroup.card_subgroup_dvd_card _
  rw [hc', mul_one]
  norm_num

private lemma isUnit_T_witnessCurve368b1 :
    IsUnit (AdjoinRoot.mk witnessCurve368b1.toAffine.f X) := by
  let T := AdjoinRoot.mk witnessCurve368b1.toAffine.f X
  have hT : T ^ 3 - T - 1 = 0 := by
    have h0 : AdjoinRoot.mk witnessCurve368b1.toAffine.f (X ^ 3 - X - 1) = 0 := by
      rw [← f_witnessCurve368b1, AdjoinRoot.mk_self]
    simpa [T] using h0
  refine IsUnit.of_mul_eq_one (T ^ 2 - 1) ?_
  change T * (T ^ 2 - 1) = 1
  linear_combination hT

private noncomputable def selmerClassT : witnessCurve368b1.toAffine.M :=
  QuotientGroup.mk isUnit_T_witnessCurve368b1.unit

private lemma normM_selmerClassT : witnessCurve368b1.toAffine.normM selmerClassT = 1 := by
  let W := witnessCurve368b1.toAffine
  rw [selmerClassT, Affine.normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  refine ⟨1, ?_⟩
  simp only [one_pow, Units.coe_map, IsUnit.unit_spec]
  have hnorm_neg : Algebra.norm ℚ (-AdjoinRoot.mk W.f X) = -1 := by
    have h := AdjoinRoot.norm_algebraMap_sub_root W.monic_f (0 : ℚ)
    rw [map_zero, zero_sub, AdjoinRoot.root] at h
    have hev : W.f.eval 0 = -1 := by rw [f_witnessCurve368b1]; simp
    exact h.trans hev
  have hfin : Module.finrank ℚ W.A = 3 := by
    rw [(AdjoinRoot.powerBasis W.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Affine.natDegree_f]
  have hneg1 : Algebra.norm ℚ (-1 : W.A) = -1 := by
    rw [← map_one (algebraMap ℚ W.A), ← map_neg, Algebra.norm_algebraMap, hfin]
    norm_num
  have hmul : Algebra.norm ℚ (-AdjoinRoot.mk W.f X) =
      Algebra.norm ℚ (-1 : W.A) * Algebra.norm ℚ (AdjoinRoot.mk W.f X) := by
    rw [← map_mul, neg_one_mul]
  rw [hnorm_neg, hneg1] at hmul
  linarith

private lemma selmerClassT_mem_selmerGroupA :
    selmerClassT ∈ witnessCurve368b1.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  let W := witnessCurve368b1.toAffine
  rw [W.mem_selmerGroupA_iff (𝓞 ℚ) ∅ selmerClassT]
  intro p
  rw [selmerClassT, AdjoinRoot.modPowEquivPiFactors_mk, W.mem_selmerGroupFactor_unit_iff (𝓞 ℚ) ∅ p]
  intro w _
  let uL := Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toRingHom.toMonoidHom
    isUnit_T_witnessCurve368b1.unit
  have hp : (p : ℚ[X]) = X ^ 3 - X - 1 := by
    rw [Subsingleton.elim p default]
    exact f_witnessCurve368b1
  let L := AdjoinRoot (p : ℚ[X])
  have huL_val : (uL : L) = AdjoinRoot.root (p : ℚ[X]) := by
    rw [show (uL : L) = (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)
      (AdjoinRoot.mk W.f X) from rfl, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
  have hr : (uL : L) ^ 3 - (uL : L) - 1 = 0 := by
    rw [huL_val]
    have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - X - 1 : ℚ[X]) = 0 := by
      rw [← hp]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simpa using h
  have hr_int : _root_.IsIntegral (𝓞 ℚ) (uL : L) := ⟨X ^ 3 - X - 1, by monicity!, by simpa using hr⟩
  have hinv : ((uL⁻¹ : Lˣ) : L) = (uL : L) ^ 2 - 1 := by
    rw [Units.val_inv_eq_inv_val]
    symm
    exact eq_inv_of_mul_eq_one_right (by linear_combination hr)
  have hr_inv_int : _root_.IsIntegral (𝓞 ℚ) ((uL⁻¹ : Lˣ) : L) := by
    rw [hinv]
    exact (hr_int.pow 2).sub isIntegral_one
  have hv1 : w.valuation L (uL : L) ≤ 1 := w.valuation_le_one ⟨(uL : L), hr_int⟩
  have hv2 : w.valuation L ((uL⁻¹ : Lˣ) : L) ≤ 1 :=
    w.valuation_le_one ⟨((uL⁻¹ : Lˣ) : L), hr_inv_int⟩
  have hprod : w.valuation L (uL : L) * w.valuation L ((uL⁻¹ : Lˣ) : L) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hv_eq : w.valuation L (uL : L) = 1 := by
    apply le_antisymm hv1
    calc (1 : WithZero (Multiplicative ℤ))
        = w.valuation L (uL : L) * w.valuation L ((uL⁻¹ : Lˣ) : L) := hprod.symm
      _ ≤ w.valuation L (uL : L) * 1 := mul_le_mul_right hv2 _
      _ = w.valuation L (uL : L) := mul_one _
  rw [(w.valuationOfNeZero_eq_one_iff uL).mpr hv_eq, toAdd_one]
  exact dvd_zero 2

private noncomputable def twoPrimeRat : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two).choose

private lemma absNorm_twoPrimeRat : Ideal.absNorm twoPrimeRat.asIdeal = 2 :=
  (Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two).choose_spec

private lemma valued_intCast_le_one (k : ℤ) :
    Valued.v (k : twoPrimeRat.adicCompletion ℚ) ≤ 1 := by
  have hk : Valued.v (k : twoPrimeRat.adicCompletion ℚ) = twoPrimeRat.valuation ℚ (k : ℚ) := by
    simpa [Algebra.cast] using twoPrimeRat.valuedAdicCompletion_eq_valuation (K := ℚ) (k : 𝓞 ℚ)
  rw [hk, show (k : ℚ) = algebraMap (𝓞 ℚ) ℚ (k : 𝓞 ℚ) from by simp,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact twoPrimeRat.intValuation_le_one _

private lemma valued_two_eq_exp_neg_one :
    Valued.v (2 : twoPrimeRat.adicCompletion ℚ) = WithZero.exp (-1) := by
  have hnat : Rat.HeightOneSpectrum.natGenerator twoPrimeRat = 2 := by
    rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, absNorm_twoPrimeRat]
  have h : Valued.v (2 : twoPrimeRat.adicCompletion ℚ) = twoPrimeRat.valuation ℚ (2 : ℚ) := by
    simpa [Algebra.cast, map_ofNat] using
      twoPrimeRat.valuedAdicCompletion_eq_valuation (K := ℚ) (2 : 𝓞 ℚ)
  rw [h, show (2 : ℚ) = (Rat.HeightOneSpectrum.natGenerator twoPrimeRat : ℕ) by
    rw [hnat]; norm_num]
  simp [Rat.HeightOneSpectrum.valuation_natGenerator]

private lemma val_lt_one_le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  · rw [← WithZero.exp_log hx0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.mpr (by omega)

private lemma val_le_exp_neg_one_or_sub_one (z : twoPrimeRat.adicCompletion ℚ)
    (hz : Valued.v z ≤ 1) :
    Valued.v z ≤ WithZero.exp (-1) ∨ Valued.v (z - 1) ≤ WithZero.exp (-1) := by
  let K₂ := twoPrimeRat.adicCompletion ℚ
  have hzO : z ∈ twoPrimeRat.adicCompletionIntegers ℚ :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ twoPrimeRat).mpr hz
  obtain ⟨a, ha⟩ := twoPrimeRat.exists_valued_sub_le (K := ℚ) ⟨z, hzO⟩ 1
  let m : ℤ := Rat.ringOfIntegersEquiv a
  have ha_eq : a = (m : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by simp [m])
  rw [ha_eq, map_intCast] at ha
  have htwo_mul_le : ∀ k : ℤ, Valued.v (2 * (k : K₂)) ≤ WithZero.exp (-1) := fun k ↦ by
    rw [map_mul, valued_two_eq_exp_neg_one]
    exact mul_le_of_le_one_right zero_le (valued_intCast_le_one k)
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
  · left; obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm0
    have hk' : (m : K₂) = 2 * (k : K₂) := by exact_mod_cast hk
    rw [show z = (z - (m : K₂)) + 2 * (k : K₂) from by rw [← hk']; ring]
    exact Valuation.map_add_le _ ha (htwo_mul_le k)
  · right; obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (by omega : (m - 1) % 2 = 0)
    have hk' : (m : K₂) - 1 = 2 * (k : K₂) := by exact_mod_cast hk
    rw [show z - 1 = (z - (m : K₂)) + 2 * (k : K₂) from by rw [← hk']; ring]
    exact Valuation.map_add_le _ ha (htwo_mul_le k)

private lemma mul_exp_neg_one_le {u v : twoPrimeRat.adicCompletion ℚ}
    (hu : Valued.v u ≤ WithZero.exp (-1)) (hv : Valued.v v ≤ WithZero.exp (-1)) :
    Valued.v (u * v) ≤ WithZero.exp (-2) := by
  rw [map_mul]
  calc Valued.v u * Valued.v v
      ≤ WithZero.exp (-1) * WithZero.exp (-1) := mul_le_mul hu hv zero_le zero_le
    _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num

private lemma val_sq_le_exp_neg_two {x : twoPrimeRat.adicCompletion ℚ}
    (hx : Valued.v x ≤ WithZero.exp (-1)) : Valued.v (x ^ 2) ≤ WithZero.exp (-2) := by
  rw [map_pow]
  calc Valued.v x ^ 2 ≤ (WithZero.exp (-1)) ^ 2 := pow_le_pow_left₀ zero_le hx 2
    _ = WithZero.exp (-2) := by rw [← WithZero.exp_nsmul]; simp

private lemma val_cube_le_exp_neg_three {x : twoPrimeRat.adicCompletion ℚ}
    (hx : Valued.v x ≤ WithZero.exp (-1)) : Valued.v (x ^ 3) ≤ WithZero.exp (-3) := by
  rw [map_pow]
  calc Valued.v x ^ 3 ≤ (WithZero.exp (-1)) ^ 3 := pow_le_pow_left₀ zero_le hx 3
    _ = WithZero.exp (-3) := by rw [← WithZero.exp_nsmul]; simp

private lemma two_mul_val_lt_one {x y : twoPrimeRat.adicCompletion ℚ}
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (2 * x * y) < 1 := by
  rw [map_mul, map_mul, valued_two_eq_exp_neg_one]
  calc WithZero.exp (-1) * Valued.v x * Valued.v y
      ≤ WithZero.exp (-1) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le) hy zero_le zero_le
    _ < 1 := by simp [← WithZero.exp_zero, WithZero.exp_lt_exp]

private lemma val_cubic_sub_of_sub_one_le {x : twoPrimeRat.adicCompletion ℚ}
    (hx : Valued.v (x - 1) ≤ WithZero.exp (-1)) :
    Valued.v (x ^ 3 - x) ≤ WithZero.exp (-2) := by
  let δ := x - 1
  rw [show x ^ 3 - x = δ * (2 + 3 * δ + δ ^ 2) from by dsimp [δ]; ring]
  refine mul_exp_neg_one_le hx ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (le_of_eq valued_two_eq_exp_neg_one) ?_)
    ((val_sq_le_exp_neg_two hx).trans (WithZero.exp_le_exp.mpr (by omega)))
  rw [map_mul]
  exact mul_le_of_le_one_of_le (valued_intCast_le_one 3) hx

private lemma f_witnessCurve368b1_baseChange (K : Type*) [Field K] [Algebra ℚ K] :
    (WeierstrassCurve.toAffine (witnessCurve368b1.toAffine.baseChange K)).f = X ^ 3 - X - 1 := by
  rw [Affine.baseChange_f, f_witnessCurve368b1]
  simp

private lemma sq_quad_eq_in_A2 (a₀ a₁ a₂ b₀ b₁ b₂ : twoPrimeRat.adicCompletion ℚ)
    (h : (AdjoinRoot.mk (WeierstrassCurve.toAffine
            (witnessCurve368b1.toAffine.baseChange (twoPrimeRat.adicCompletion ℚ))).f
          (C a₂ * X ^ 2 + C a₁ * X + C a₀)) ^ 2 =
        AdjoinRoot.mk (WeierstrassCurve.toAffine
            (witnessCurve368b1.toAffine.baseChange (twoPrimeRat.adicCompletion ℚ))).f
          (C b₂ * X ^ 2 + C b₁ * X + C b₀)) :
    a₀ ^ 2 + 2 * a₁ * a₂ = b₀ ∧
      2 * a₀ * a₁ + 2 * a₁ * a₂ + a₂ ^ 2 = b₁ ∧
      a₁ ^ 2 + 2 * a₀ * a₂ + a₂ ^ 2 = b₂ := by
  let K₂ := twoPrimeRat.adicCompletion ℚ
  let W₂ := WeierstrassCurve.toAffine (witnessCurve368b1.toAffine.baseChange K₂)
  have hf₂ : W₂.f = X ^ 3 - X - 1 := f_witnessCurve368b1_baseChange K₂
  let q : K₂[X] := C (a₁ ^ 2 + 2 * a₀ * a₂ + a₂ ^ 2) * X ^ 2 +
    C (2 * a₀ * a₁ + 2 * a₁ * a₂ + a₂ ^ 2) * X + C (a₀ ^ 2 + 2 * a₁ * a₂)
  let r : K₂[X] := C b₂ * X ^ 2 + C b₁ * X + C b₀
  have hpoly : (C a₂ * X ^ 2 + C a₁ * X + C a₀) ^ 2 =
      (C (a₂ ^ 2) * X + C (2 * a₁ * a₂)) * W₂.f + q := by
    rw [hf₂]; simp only [q, C_eq_algebraMap]; algebra
  change (AdjoinRoot.mk W₂.f (C a₂ * X ^ 2 + C a₁ * X + C a₀)) ^ 2 = AdjoinRoot.mk W₂.f r at h
  have hmk : AdjoinRoot.mk W₂.f q = AdjoinRoot.mk W₂.f r := by
    have h1 := congrArg (AdjoinRoot.mk W₂.f) hpoly
    rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_pow] at h1
    exact h1.symm.trans h
  have hqr : q = r := (AdjoinRoot.mk_eq_mk_iff_of_degree_lt W₂.monic_f
    (W₂.degree_lt_degree_f (by dsimp [q]; compute_degree!))
    (W₂.degree_lt_degree_f (by dsimp [r]; compute_degree!))).mp hmk
  have hc0 := congrArg (fun p : K₂[X] ↦ p.coeff 0) hqr
  have hc1 := congrArg (fun p : K₂[X] ↦ p.coeff 1) hqr
  have hc2 := congrArg (fun p : K₂[X] ↦ p.coeff 2) hqr
  simp only [q, r, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  exact ⟨hc0, hc1, hc2⟩

private lemma val_le_one_of_sq_quad (a₀ a₁ a₂ b₀ b₁ b₂ : twoPrimeRat.adicCompletion ℚ)
    (hb₀ : Valued.v b₀ ≤ 1) (hb₁ : Valued.v b₁ ≤ 1) (hb₂ : Valued.v b₂ ≤ 1)
    (h0 : a₀ ^ 2 + 2 * a₁ * a₂ = b₀) (h1 : 2 * a₀ * a₁ + 2 * a₁ * a₂ + a₂ ^ 2 = b₁)
    (h2 : a₁ ^ 2 + 2 * a₀ * a₂ + a₂ ^ 2 = b₂) :
    Valued.v a₀ ≤ 1 ∧ Valued.v a₁ ≤ 1 ∧ Valued.v a₂ ≤ 1 := by
  by_contra hnot
  let K₂ := twoPrimeRat.adicCompletion ℚ
  let m : K₂ := if Valued.v a₀ ≤ Valued.v a₁ then
    (if Valued.v a₁ ≤ Valued.v a₂ then a₂ else a₁) else
    (if Valued.v a₀ ≤ Valued.v a₂ then a₂ else a₀)
  have hm_all :
      Valued.v a₀ ≤ Valued.v m ∧ Valued.v a₁ ≤ Valued.v m ∧ Valued.v a₂ ≤ Valued.v m := by
    dsimp [m]
    split_ifs with h01 h12 h02
    · exact ⟨h01.trans h12, h12, le_rfl⟩
    · exact ⟨h01, le_rfl, (not_le.mp h12).le⟩
    · exact ⟨h02, (not_le.mp h01).le.trans h02, le_rfl⟩
    · exact ⟨le_rfl, (not_le.mp h01).le, (not_le.mp h02).le⟩
  obtain ⟨hm_a0, hm_a1, hm_a2⟩ := hm_all
  have hm1 : 1 < Valued.v m := by
    by_contra! hle
    exact hnot ⟨hm_a0.trans hle, hm_a1.trans hle, hm_a2.trans hle⟩
  have hm0 : m ≠ 0 := fun h0z ↦ by rw [h0z, map_zero] at hm1; exact hm1.not_ge zero_le_one
  let d₀ := a₀ / m; let d₁ := a₁ / m; let d₂ := a₂ / m
  have hd0 : Valued.v d₀ ≤ 1 := by dsimp [d₀]; rw [map_div₀]; exact div_le_one_of_le₀ hm_a0 zero_le
  have hd1 : Valued.v d₁ ≤ 1 := by dsimp [d₁]; rw [map_div₀]; exact div_le_one_of_le₀ hm_a1 zero_le
  have hd2 : Valued.v d₂ ≤ 1 := by dsimp [d₂]; rw [map_div₀]; exact div_le_one_of_le₀ hm_a2 zero_le
  have hm_sq : 1 < Valued.v (m ^ 2) := by rw [map_pow]; exact one_lt_pow₀ hm1 two_ne_zero
  have hb_lt (b : K₂) (hb : Valued.v b ≤ 1) : Valued.v (b / m ^ 2) < 1 := by
    by_contra! hge
    have hmul := mul_le_mul_of_nonneg_right hge (zero_le : 0 ≤ Valued.v (m ^ 2))
    rw [← map_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hm0), one_mul] at hmul
    exact hm_sq.not_ge (hmul.trans hb)
  have hd0_sq : d₀ ^ 2 = b₀ / m ^ 2 - 2 * d₁ * d₂ := by
    dsimp [d₀, d₁, d₂]; field_simp; linear_combination h0
  have hd2_sq : d₂ ^ 2 = b₁ / m ^ 2 - 2 * d₀ * d₁ - 2 * d₁ * d₂ := by
    dsimp [d₀, d₁, d₂]; field_simp; linear_combination h1
  have hd1_sq : d₁ ^ 2 = b₂ / m ^ 2 - 2 * d₀ * d₂ - d₂ ^ 2 := by
    dsimp [d₀, d₁, d₂]; field_simp; linear_combination h2
  have hd0_lt : Valued.v d₀ < 1 := by
    by_contra! hge
    have hsq : Valued.v (d₀ ^ 2) < 1 := by
      rw [hd0_sq]; exact Valuation.map_sub_lt _ (hb_lt b₀ hb₀) (two_mul_val_lt_one hd1 hd2)
    rw [map_pow] at hsq; exact (one_le_pow₀ hge).not_gt hsq
  have hd2_lt : Valued.v d₂ < 1 := by
    by_contra! hge
    have hsq : Valued.v (d₂ ^ 2) < 1 := by
      rw [hd2_sq]; exact Valuation.map_sub_lt _
        (Valuation.map_sub_lt _ (hb_lt b₁ hb₁) (two_mul_val_lt_one hd0 hd1))
        (two_mul_val_lt_one hd1 hd2)
    rw [map_pow] at hsq; exact (one_le_pow₀ hge).not_gt hsq
  have hd1_lt : Valued.v d₁ < 1 := by
    by_contra! hge
    have hsq : Valued.v (d₁ ^ 2) < 1 := by
      rw [hd1_sq]; exact Valuation.map_sub_lt _
        (Valuation.map_sub_lt _ (hb_lt b₂ hb₂) (two_mul_val_lt_one hd0 hd2))
        (by rw [map_pow]; exact pow_lt_one₀ zero_le hd2_lt two_ne_zero)
    rw [map_pow] at hsq; exact (one_le_pow₀ hge).not_gt hsq
  have hm_mem : m = a₀ ∨ m = a₁ ∨ m = a₂ := by dsimp [m]; split_ifs <;> simp
  rcases hm_mem with h | h | h
  · simp [d₀, ← h, div_self hm0] at hd0_lt
  · simp [d₁, ← h, div_self hm0] at hd1_lt
  · simp [d₂, ← h, div_self hm0] at hd2_lt

private lemma no_sq_quad_of_val_b_zero_one_lt (a₀ a₁ a₂ b₁ b₂ : twoPrimeRat.adicCompletion ℚ)
    (hb₁ : Valued.v b₁ = 1) (hb₂ : Valued.v b₂ < 1) (h0 : a₀ ^ 2 + 2 * a₁ * a₂ = 0)
    (h1 : 2 * a₀ * a₁ + 2 * a₁ * a₂ + a₂ ^ 2 = b₁)
    (h2 : a₁ ^ 2 + 2 * a₀ * a₂ + a₂ ^ 2 = b₂) : False := by
  obtain ⟨ha0, ha1, ha2⟩ := val_le_one_of_sq_quad a₀ a₁ a₂ 0 b₁ b₂ (by simp) hb₁.le hb₂.le h0 h1 h2
  have ha0_lt : Valued.v a₀ < 1 := by
    by_contra! hge
    have hsq_lt : Valued.v (a₀ ^ 2) < 1 := by
      rw [show a₀ ^ 2 = -(2 * a₁ * a₂) from by linear_combination h0, Valuation.map_neg]
      exact two_mul_val_lt_one ha1 ha2
    rw [map_pow] at hsq_lt; exact (one_le_pow₀ hge).not_gt hsq_lt
  have ha0_sq_le := val_sq_le_exp_neg_two (val_lt_one_le_exp_neg_one ha0_lt)
  have ha2_eq : Valued.v a₂ = 1 := by
    have hsub : a₂ ^ 2 = b₁ - (2 * a₀ * a₁ + 2 * a₁ * a₂) := by linear_combination h1
    have hsmall : Valued.v (2 * a₀ * a₁ + 2 * a₁ * a₂) < Valued.v b₁ := by
      rw [hb₁]
      exact Valuation.map_add_lt _ (two_mul_val_lt_one ha0 ha1) (two_mul_val_lt_one ha1 ha2)
    have hsq1 : Valued.v a₂ ^ 2 = 1 := by
      rw [← map_pow, hsub, Valuation.map_sub_eq_of_lt_left _ hsmall, hb₁]
    exact (pow_eq_one_iff_left two_ne_zero).mp hsq1
  have ha1_eq : Valued.v a₁ = 1 := by
    have hsub : a₁ ^ 2 = (-a₂ ^ 2) - (2 * a₀ * a₂ - b₂) := by linear_combination h2
    have hneg_a2 : Valued.v (-a₂ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, ha2_eq, one_pow]
    have hsmall : Valued.v (2 * a₀ * a₂ - b₂) < Valued.v (-a₂ ^ 2) := by
      rw [hneg_a2]; exact Valuation.map_sub_lt _ (two_mul_val_lt_one ha0 ha2) hb₂
    have hsq1 : Valued.v a₁ ^ 2 = 1 := by
      rw [← map_pow, hsub, Valuation.map_sub_eq_of_lt_left _ hsmall, hneg_a2]
    exact (pow_eq_one_iff_left two_ne_zero).mp hsq1
  have hcontr : Valued.v (a₀ ^ 2) = WithZero.exp (-1) := by
    rw [show a₀ ^ 2 = -(2 * a₁ * a₂) from by linear_combination h0, Valuation.map_neg,
      map_mul, map_mul, valued_two_eq_exp_neg_one, ha1_eq, ha2_eq, mul_one, mul_one]
  rw [hcontr, WithZero.exp_le_exp] at ha0_sq_le; omega

private lemma no_sq_quad_of_point_le_one (a₀ a₁ a₂ x y : twoPrimeRat.adicCompletion ℚ)
    (hx_le : Valued.v x ≤ 1) (heq : y ^ 2 = x ^ 3 - x - 1) (h0 : a₀ ^ 2 + 2 * a₁ * a₂ = 0)
    (h1 : 2 * a₀ * a₁ + 2 * a₁ * a₂ + a₂ ^ 2 = x)
    (h2 : a₁ ^ 2 + 2 * a₀ * a₂ + a₂ ^ 2 = -1) : False := by
  let K₂ := twoPrimeRat.adicCompletion ℚ
  have h2_val : Valued.v (2 : K₂) = WithZero.exp (-1) := valued_two_eq_exp_neg_one
  have hy_le : Valued.v y ≤ 1 := by
    have hysq : Valued.v y ^ 2 ≤ 1 := by
      rw [← map_pow, heq]
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hx_le) (by simp)
      rw [map_pow]; exact pow_le_one₀ zero_le hx_le
    by_contra! hgt; exact (one_lt_pow₀ hgt two_ne_zero).not_ge hysq
  have hsq_sub_one : ∀ η : K₂, Valued.v η ≤ WithZero.exp (-1) →
      Valued.v ((1 + η) ^ 2 - 1) ≤ WithZero.exp (-2) := fun η hη ↦ by
    rw [show (1 + η) ^ 2 - 1 = η * (2 + η) from by ring]
    exact mul_exp_neg_one_le hη (Valuation.map_add_le _ (le_of_eq h2_val) hη)
  have hx_le_exp : Valued.v x ≤ WithZero.exp (-1) := by
    rcases val_le_exp_neg_one_or_sub_one x hx_le with h | hsub
    · exact h
    · exfalso
      have hr : Valued.v (y ^ 2 + 1) ≤ WithZero.exp (-2) := by
        rw [show y ^ 2 + 1 = x ^ 3 - x from by linear_combination heq]
        exact val_cubic_sub_of_sub_one_le hsub
      rcases val_le_exp_neg_one_or_sub_one y hy_le with hy1 | hy1
      · have h1_le : Valued.v (1 : K₂) ≤ WithZero.exp (-2) := by
          rw [show (1 : K₂) = (y ^ 2 + 1) - y ^ 2 from by ring]
          exact Valuation.map_sub_le _ hr (val_sq_le_exp_neg_two hy1)
        rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1_le; omega
      · have htwo_le : Valued.v (2 : K₂) ≤ WithZero.exp (-2) := by
          rw [show (2 : K₂) = (y ^ 2 + 1) - ((1 + (y - 1)) ^ 2 - 1) from by ring]
          exact Valuation.map_sub_le _ hr (hsq_sub_one (y - 1) hy1)
        rw [h2_val, WithZero.exp_le_exp] at htwo_le; omega
  have hy_sub1 : Valued.v (y - 1) ≤ WithZero.exp (-1) := by
    rcases val_le_exp_neg_one_or_sub_one y hy_le with hy0 | hy1
    · exfalso
      have hx3 : Valued.v (x ^ 3 - x) ≤ WithZero.exp (-1) :=
        Valuation.map_sub_le _ ((val_cube_le_exp_neg_three hx_le_exp).trans
          (WithZero.exp_le_exp.mpr (by omega))) hx_le_exp
      have h1_le : Valued.v (1 : K₂) ≤ WithZero.exp (-1) := by
        rw [show (1 : K₂) = (x ^ 3 - x) - y ^ 2 from by linear_combination heq]
        exact Valuation.map_sub_le _ hx3
          ((val_sq_le_exp_neg_two hy0).trans (WithZero.exp_le_exp.mpr (by omega)))
      rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1_le; omega
    · exact hy1
  have hx_val : Valued.v x = WithZero.exp (-1) := by
    have hx_add2 : Valued.v (x + 2) ≤ WithZero.exp (-2) := by
      rw [show x + 2 = x ^ 3 - ((1 + (y - 1)) ^ 2 - 1) from by linear_combination heq]
      exact Valuation.map_sub_le _ ((val_cube_le_exp_neg_three hx_le_exp).trans
        (WithZero.exp_le_exp.mpr (by omega))) (hsq_sub_one (y - 1) hy_sub1)
    have hlt : Valued.v (x + 2) < Valued.v (2 : K₂) := by
      rw [h2_val]; exact hx_add2.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    rw [show x = (x + 2) - 2 from by ring, Valuation.map_sub_eq_of_lt_right _ hlt, h2_val]
  obtain ⟨ha0, ha1, ha2⟩ :=
    val_le_one_of_sq_quad a₀ a₁ a₂ 0 x (-1) (by simp) hx_le (by simp) h0 h1 h2
  have ha0_lt : Valued.v a₀ < 1 := by
    by_contra! hge
    have hsq_lt : Valued.v (a₀ ^ 2) < 1 := by
      rw [show a₀ ^ 2 = -(2 * a₁ * a₂) from by linear_combination h0, Valuation.map_neg]
      exact two_mul_val_lt_one ha1 ha2
    rw [map_pow] at hsq_lt; exact (one_le_pow₀ hge).not_gt hsq_lt
  have ha0_exp := val_lt_one_le_exp_neg_one ha0_lt
  have h2a1a2_le : Valued.v (2 * a₁ * a₂) ≤ WithZero.exp (-2) := by
    rw [show 2 * a₁ * a₂ = -(a₀ ^ 2) from by linear_combination h0, Valuation.map_neg]
    exact val_sq_le_exp_neg_two ha0_exp
  have ha2_lt : Valued.v a₂ < 1 := by
    by_contra! hge
    have hsq_lt : Valued.v (a₂ ^ 2) < 1 := by
      rw [show a₂ ^ 2 = x - 2 * a₀ * a₁ - 2 * a₁ * a₂ from by linear_combination h1]
      refine Valuation.map_sub_lt _ (Valuation.map_sub_lt _ ?_ (two_mul_val_lt_one ha0 ha1)) ?_
      · rw [hx_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      · exact h2a1a2_le.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    rw [map_pow] at hsq_lt; exact (one_le_pow₀ hge).not_gt hsq_lt
  have hx_exp2 : Valued.v x ≤ WithZero.exp (-2) := by
    rw [← h1]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ h2a1a2_le)
      (val_sq_le_exp_neg_two (val_lt_one_le_exp_neg_one ha2_lt))
    rw [mul_assoc]
    refine mul_exp_neg_one_le (le_of_eq h2_val) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ha1).trans ha0_exp
  rw [hx_val, WithZero.exp_le_exp] at hx_exp2; omega

private lemma eval_f_ne_zero_in_completion (x : twoPrimeRat.adicCompletion ℚ) :
    (WeierstrassCurve.toAffine
      (witnessCurve368b1.toAffine.baseChange (twoPrimeRat.adicCompletion ℚ))).f.eval x ≠ 0 := by
  let K₂ := twoPrimeRat.adicCompletion ℚ
  rw [f_witnessCurve368b1_baseChange K₂]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  intro h0
  rcases lt_or_ge 1 (Valued.v x) with hx | hx
  · have hx3 : Valued.v x < Valued.v (x ^ 3) := by
      rw [map_pow]
      calc Valued.v x = Valued.v x * 1 := (mul_one _).symm
        _ < Valued.v x * Valued.v x ^ 2 :=
          mul_lt_mul_of_pos_left (one_lt_pow₀ hx two_ne_zero) (zero_lt_one.trans hx)
        _ = Valued.v x ^ 3 := by rw [← pow_succ']
    have hlt : Valued.v (x + 1) < Valued.v (x ^ 3) :=
      Valuation.map_add_lt _ hx3 (by rw [map_one]; exact hx.trans hx3)
    have hval0 := Valuation.map_sub_eq_of_lt_left _ hlt
    rw [show x ^ 3 - (x + 1) = x ^ 3 - x - 1 from by ring, h0, map_zero, map_pow] at hval0
    exact (pow_pos (zero_lt_one.trans hx) 3).ne hval0
  · have hsub_le : Valued.v (x ^ 3 - x) ≤ WithZero.exp (-1) := by
      rcases val_le_exp_neg_one_or_sub_one x hx with hx1 | hxsub
      · exact Valuation.map_sub_le _ ((val_cube_le_exp_neg_three hx1).trans
          (WithZero.exp_le_exp.mpr (by omega))) hx1
      · exact (val_cubic_sub_of_sub_one_le hxsub).trans (WithZero.exp_le_exp.mpr (by omega))
    have hlt : Valued.v (x ^ 3 - x) < Valued.v (1 : K₂) := by
      rw [map_one]
      exact hsub_le.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hval := Valuation.map_sub_eq_of_lt_right _ hlt
    rw [show (x ^ 3 - x) - 1 = x ^ 3 - x - 1 from rfl, h0, map_zero, map_one] at hval
    exact zero_ne_one hval

private lemma notMem_localCondition_selmerClassT :
    selmerClassT ∉ witnessCurve368b1.toAffine.localCondition (twoPrimeRat.adicCompletion ℚ) := by
  classical
  let K₂ := twoPrimeRat.adicCompletion ℚ
  let W := witnessCurve368b1.toAffine
  let W₂ := WeierstrassCurve.toAffine (W.baseChange K₂)
  intro hmem
  rw [Affine.mem_localCondition_iff] at hmem
  obtain ⟨P', hP'⟩ := hmem
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [Affine.μ_apply, selmerClassT, Affine.localRes_mk] at hP'
  let u : W₂.Aˣ := Units.map (W.mapA K₂).toMonoidHom isUnit_T_witnessCurve368b1.unit
  have hu : (u : W₂.A) = AdjoinRoot.mk W₂.f X := by
    rw [show (u : W₂.A) = W.mapA K₂ (AdjoinRoot.mk W.f X) from rfl,
      Affine.mapA_mk, Polynomial.map_X]
  change W₂.μ₀ P = QuotientGroup.mk u at hP'
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, Affine.μ₀_zero] at hP'
    have h1 : (QuotientGroup.mk u : W₂.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow, hu] at h1
    obtain ⟨z, hz⟩ := h1
    obtain ⟨a₂, a₁, a₀, rfl⟩ := W₂.exists_mk_quadratic_eq z
    have hz' : (AdjoinRoot.mk W₂.f (C a₂ * X ^ 2 + C a₁ * X + C a₀)) ^ 2 =
        AdjoinRoot.mk W₂.f (C 0 * X ^ 2 + C 1 * X + C 0) := by simpa using hz
    obtain ⟨h0, h1, h2⟩ := sq_quad_eq_in_A2 a₀ a₁ a₂ 0 1 0 hz'
    exact no_sq_quad_of_val_b_zero_one_lt a₀ a₁ a₂ 1 0 (by simp) (by simp) h0 h1 h2
  | some x y hns =>
    rw [Affine.μ₀_some] at hP'
    have hfx : W₂.f.eval x ≠ 0 := eval_f_ne_zero_in_completion x
    rw [Affine.μX_of_eval_f_ne_zero hfx] at hP'
    have hmul1 : QuotientGroup.mk (u * (Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hfx).unit) =
        (1 : W₂.M) := by rw [QuotientGroup.mk_mul, ← hP', Affine.M.mul_self]
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hmul1
    obtain ⟨z, hz⟩ := hmul1
    obtain ⟨a₂, a₁, a₀, rfl⟩ := W₂.exists_mk_quadratic_eq z
    have hprod : ((u * (Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hfx).unit : W₂.Aˣ) : W₂.A) =
        AdjoinRoot.mk W₂.f (C (-1) * X ^ 2 + C x * X + C 0) := by
      rw [Units.val_mul, hu, IsUnit.unit_spec, ← map_mul]
      congr 1; simp only [map_neg, map_one, map_zero]; ring
    rw [hprod] at hz
    obtain ⟨h0, h1, h2⟩ := sq_quad_eq_in_A2 a₀ a₁ a₂ 0 x (-1) hz
    have heq_xy : y ^ 2 = x ^ 3 - x - 1 := by
      have hEq := (Affine.equation_iff_eval_f_eq_sq W₂ x y).mp hns.1
      rw [f_witnessCurve368b1_baseChange K₂] at hEq
      simp only [eval_sub, eval_pow, eval_X, eval_one] at hEq
      exact hEq.symm
    rcases lt_or_ge 1 (Valued.v x) with hx | hx
    · have hInt : WeierstrassCurve.IsIntegral
          (Valued.v : Valuation K₂ (WithZero (Multiplicative ℤ))).valuationSubring W₂ :=
        WeierstrassCurve.isIntegral_of_exists_lift _
          ⟨0, by simp [W₂, W, witnessCurve368b1]⟩ ⟨0, by simp [W₂, W, witnessCurve368b1]⟩
          ⟨0, by simp [W₂, W, witnessCurve368b1]⟩ ⟨-1, by simp [W₂, W, witnessCurve368b1]⟩
          ⟨-1, by simp [W₂, W, witnessCurve368b1]⟩
      obtain ⟨e, ⟨he_pos, hx_val, -⟩, -⟩ :=
        PaperLib.WeierstrassCurve.Affine.existsUnique_pole_order_of_one_lt_valuation_x
          (W := W₂) Valued.v hns.1 hx
      let s : K₂ := (2 : K₂) ^ e
      have hs_val : Valued.v s = WithZero.exp (-(e : ℤ)) := by
        dsimp [s]; rw [map_pow, valued_two_eq_exp_neg_one, ← WithZero.exp_nsmul]; simp
      let x' := s ^ 2 * x
      have hx'_val : Valued.v x' = 1 := by
        dsimp [x']
        rw [map_mul, map_pow, hs_val, hx_val, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        rw [show (2 : ℕ) • (-(e : ℤ)) + ((2 * e : ℕ) : ℤ) = 0 by
          simp only [nsmul_eq_mul]; omega, WithZero.exp_zero]
      have hs2_lt : Valued.v (-(s ^ 2)) < 1 := by
        rw [Valuation.map_neg, map_pow, hs_val, ← WithZero.exp_nsmul,
          ← WithZero.exp_zero, WithZero.exp_lt_exp]
        simp only [smul_neg, nsmul_eq_mul]; omega
      have h0' : (s * a₀) ^ 2 + 2 * (s * a₁) * (s * a₂) = 0 := by linear_combination s ^ 2 * h0
      have h1' : 2 * (s * a₀) * (s * a₁) + 2 * (s * a₁) * (s * a₂) + (s * a₂) ^ 2 = x' := by
        dsimp [x']; linear_combination s ^ 2 * h1
      have h2' : (s * a₁) ^ 2 + 2 * (s * a₀) * (s * a₂) + (s * a₂) ^ 2 = -(s ^ 2) := by
        linear_combination s ^ 2 * h2
      exact no_sq_quad_of_val_b_zero_one_lt (s * a₀) (s * a₁) (s * a₂) x' (-(s ^ 2))
        hx'_val hs2_lt h0' h1' h2'
    · exact no_sq_quad_of_point_le_one a₀ a₁ a₂ x y hx heq_xy h0 h1 h2

/-- The Mordell–Weil rank of `y² = x³ - x - 1` over `ℚ` is `0`. -/
theorem finrank_point_witnessCurve368b1_eq_zero :
    Module.finrank ℤ witnessCurve368b1.toAffine.Point = 0 := by
  classical
  let W := witnessCurve368b1.toAffine
  let Loc := fun _ : Unit ↦ ℚ
  have ha₂ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ W.a₂ ≤ 1 := fun v ↦ by
    simp [W, witnessCurve368b1]
  have ha₄ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ W.a₄ ≤ 1 := fun v ↦ by
    simp [W, witnessCurve368b1]
  have ha₆ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ W.a₆ ≤ 1 := fun v ↦ by
    simp [W, witnessCurve368b1]
  have hsq : Squarefree (-23 : ℤ) :=
    Int.squarefree_natAbs.mp (by decide : Nat.Prime 23).squarefree
  have hd : ∀ v : HeightOneSpectrum (𝓞 ℚ), WithZero.exp (-1) ≤ v.valuation ℚ W.f.discr :=
    fun v ↦ discr_f_witnessCurve368b1 ▸ Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  have hneg1 : ¬ IsSquare (-1 : ℚ) := fun h ↦ by linarith [h.nonneg]
  have hA_fin : Finite (W.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [card_selmerGroupA_witnessCurve368b1]; decide)
  let φ := W.normM.domRestrict (W.selmerGroupA (𝓞 ℚ) ∅)
  have hne : φ ⟨_, W.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩ ≠ 1 := by
    rw [MonoidHom.domRestrict_apply, Affine.normM_neg_one, Ne,
      TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    exact hneg1 ⟨z, by rw [← sq, hz, Units.val_neg, Units.val_one]⟩
  have hfin_range : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have hrange : 2 ≤ Nat.card φ.range :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨1, ⟨_, _, rfl⟩, fun h1 ↦ hne (congrArg Subtype.val h1).symm⟩⟩
  have hprod : Nat.card φ.ker * Nat.card φ.range = 4 := by
    rw [Subgroup.card_ker_mul_card_range φ]
    exact card_selmerGroupA_witnessCurve368b1
  have hker_le : Nat.card φ.ker ≤ 2 := by nlinarith
  let x₀ : φ.ker := ⟨⟨selmerClassT, selmerClassT_mem_selmerGroupA⟩, normM_selmerClassT⟩
  have hx₀_ne : x₀ ≠ 1 := fun h1 ↦ by
    have heq : selmerClassT = 1 :=
      congrArg (fun x : φ.ker ↦ ((x : W.selmerGroupA (𝓞 ℚ) ∅) : W.M)) h1
    exact notMem_localCondition_selmerClassT (heq ▸ one_mem _)
  have hSel_bot : W.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
    refine le_antisymm (fun m hm ↦ Subgroup.mem_bot.mpr ?_) bot_le
    have hmA : m ∈ W.selmerGroupA (𝓞 ℚ) ∅ :=
      W.selmerGroup₂_le_selmerGroupA Loc (fun v _ ↦ ha₂ v) (fun v _ ↦ ha₄ v)
        (fun v _ ↦ ha₆ v) (fun v _ ↦ hd v) hm
    have hm_norm : W.normM m = 1 := ((W.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
    have hm_loc := ((W.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 twoPrimeRat
    have hAlg : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ twoPrimeRat =
        DivisionRing.toRatAlgebra := Algebra.algebra_ext _ _ fun q ↦ by simp
    rw [hAlg] at hm_loc
    let y : φ.ker := ⟨⟨m, hmA⟩, hm_norm⟩
    have hy_ne_x₀ : y ≠ x₀ := fun hyx ↦ by
      have heq : m = selmerClassT :=
        congrArg (fun x : φ.ker ↦ ((x : W.selmerGroupA (𝓞 ℚ) ∅) : W.M)) hyx
      exact notMem_localCondition_selmerClassT (heq ▸ hm_loc)
    by_contra hm1
    have hy_ne_1 : y ≠ 1 := fun hy1 ↦
      hm1 (congrArg (fun x : φ.ker ↦ ((x : W.selmerGroupA (𝓞 ℚ) ∅) : W.M)) hy1)
    let : Fintype φ.ker := Fintype.ofFinite φ.ker
    have hcard3 : ({1, x₀, y} : Finset φ.ker).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy_ne_x₀.symm]
      · simp [hx₀_ne.symm, hy_ne_1.symm]
    have hle_card : ({1, x₀, y} : Finset φ.ker).card ≤ Fintype.card φ.ker :=
      Finset.card_le_univ _
    rw [hcard3, ← Nat.card_eq_fintype_card] at hle_card
    omega
  have hSel_card : Nat.card (W.selmerGroup₂ (𝓞 ℚ) Loc) = 1 := by
    rw [hSel_bot]; exact Nat.card_unique
  have hbound := W.pow_rank_le_card_selmerGroup₂ Loc
  have heq_dec : (fun a b : ℚ ↦ Classical.propDecidable (a = b)) = instDecidableEqRat :=
    Subsingleton.elim _ _
  rw [heq_dec, hSel_card] at hbound
  have hker2 : (nsmulAddMonoidHom (α := W.Point) 2).ker = ⊥ := by
    refine le_antisymm (fun P hP ↦ AddSubgroup.mem_bot.mpr ?_) bot_le
    have htor : P ∈ AddCommGroup.torsion W.Point :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, hP⟩
    rw [torsion_witnessCurve368b1_eq_bot, AddSubgroup.mem_bot] at htor
    exact htor
  have hker2_card : Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 1 := by
    rw [hker2]; exact Nat.card_unique
  rw [hker2_card, mul_one] at hbound
  have hpow_pos : 1 ≤ 2 ^ Module.finrank ℤ W.Point := Nat.one_le_pow _ _ (by norm_num)
  exact (Nat.pow_eq_one.mp (le_antisymm hbound hpow_pos)).resolve_left (by norm_num)

/-- Every rational point on `y² = x³ - x - 1` is `0`. -/
theorem witnessCurve368b1_point_eq_zero :
    ∀ P : witnessCurve368b1.toAffine.Point, P = 0 := by
  intro P
  obtain ⟨a, ha, hP⟩ := Module.finrank_eq_zero_iff.mp finrank_point_witnessCurve368b1_eq_zero P
  have htor : IsOfFinAddOrder P := isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a, ha, hP⟩
  have hmem : P ∈ AddCommGroup.torsion witnessCurve368b1.toAffine.Point := htor
  rw [torsion_witnessCurve368b1_eq_bot, AddSubgroup.mem_bot] at hmem
  exact hmem

/-- **Joint non-vacuity witness**: `y² = x³ - x - 1` (`witnessCurve368b1`) satisfies all
hypotheses of Theorem 1 with `p = 3` and `n = 1`. -/
theorem exists_theorem_one_witness :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      (∀ P : E.toAffine.Point, P = 0) ∧
      ∃ p ∈ ramifiedDensitySet E,
        ((minimalIntegralModel E).baseChange (𝓞 (CyclotomicField (p ^ 1) ℚ))).integralPointSet
          (CyclotomicField (p ^ 1) ℚ) = ∅ := by
  refine ⟨witnessCurve368b1, isElliptic_witnessCurve368b1, witnessCurve368b1_point_eq_zero,
    3, three_mem_ramifiedDensitySet_witnessCurve368b1, ?_⟩
  let : NeZero (3 ^ 1) := ⟨by decide⟩
  let : IsCyclotomicExtension {3 ^ 1} ℚ (CyclotomicField (3 ^ 1) ℚ) :=
    CyclotomicField.isCyclotomicExtension (3 ^ 1) ℚ
  exact integralPointSet_cyclotomic_eq_empty witnessCurve368b1
    witnessCurve368b1_point_eq_zero three_mem_ramifiedDensitySet_witnessCurve368b1 le_rfl

end WitnessCurve368b1

end

end

end Papers.arxiv_2111_02562
