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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.Data.ZMod.Divisibility
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Shared Definitions and Coherent Galois Representations for `arXiv:2111.02562`

This file provides the canonical shared definitions for Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **Models, conductors, and prime sets**: `minimalModel`, `minimalIntegralModel`,
   `conductor`, `cardModP`, `ramifiedDensitySet`, `ramifiedDensityPrimeSet`,
   `coprimePrimeSet`, `localCoprimePrimeSet`, and `avoidFinsetPrimeSet`.
2. **Coherent torsion bases and Galois representations**: a coherent `ℤ̂`-basis chosen from the
   `ℓ`-adic Tate modules of `E` yields `galRepPadic`, `galRepAdelic`, `galRepMod`, compatible
   `torsionBasis` for all `N ≥ 1`, and the injective `galRepDivisionField` representation on
   `Gal(ℚ(E[N])/ℚ)`.
3. **Serre condition and conjectural densities**: `sgnGL2F2`, `quadField`, `quadDiscr`,
   `serreChar`, `serreModChar`, `serreSubgroupMod`, `serreAdelicChar`, `serreSubgroup`,
   `IsSerreCurve`, `localDensity`, `deltaFinset`, `aralaConstant`, `entanglementFactor`,
   `conjecturalDensity`, and `AralaConjecture`.
-/

namespace Papers.arxiv_2111_02562

open TauCeti IsDedekindDomain NumberField
open scoped WeierstrassCurve

public section

noncomputable section

/-! ### 1. Minimal Models, Conductors, and Prime Sets -/

section ModelsAndPrimeSets

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The unique reduced minimal Weierstrass model over `ℚ` isomorphic to `E`. -/
def minimalModel : WeierstrassCurve ℚ :=
  WeierstrassCurve.reducedMinimalModel E

theorem minimalModel_def : minimalModel E = WeierstrassCurve.reducedMinimalModel E := by rfl

instance isElliptic_minimalModel : (minimalModel E).IsElliptic :=
  WeierstrassCurve.isElliptic_reducedMinimalModel E

theorem isReducedMinimal_minimalModel :
    WeierstrassCurve.IsReducedMinimal (minimalModel E) :=
  WeierstrassCurve.isReducedMinimal_reducedMinimalModel E

theorem isGlobalMinimal_minimalModel :
    WeierstrassCurve.IsGlobalMinimal ℤ (minimalModel E) :=
  (isReducedMinimal_minimalModel E).isGlobalMinimal

instance isIntegral_minimalModel : WeierstrassCurve.IsIntegral ℤ (minimalModel E) :=
  (isGlobalMinimal_minimalModel E).isIntegral

/-- The integral reduced minimal Weierstrass model over `ℤ` for `E`. -/
def minimalIntegralModel : WeierstrassCurve ℤ :=
  WeierstrassCurve.integralModel ℤ (minimalModel E)

theorem minimalIntegralModel_def :
    minimalIntegralModel E = WeierstrassCurve.integralModel ℤ (minimalModel E) := by
  rfl

@[simp]
theorem minimalIntegralModel_baseChange :
    (minimalIntegralModel E).baseChange ℚ = minimalModel E :=
  WeierstrassCurve.baseChange_integralModel_eq ℤ (minimalModel E)

theorem isElliptic_minimalIntegralModel_baseChange :
    ((minimalIntegralModel E).baseChange ℚ).IsElliptic := by
  rw [minimalIntegralModel_baseChange]
  exact isElliptic_minimalModel E

/-- The conductor `𝒩_E` of `E`, as a positive natural number. -/
def conductor : ℕ :=
  Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E)

theorem conductor_def :
    conductor E = Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E) := by rfl

theorem conductor_pos : 0 < conductor E := by
  rw [conductor_def, Nat.pos_iff_ne_zero]
  intro h0
  rw [Ideal.absNorm_eq_zero_iff] at h0
  exact WeierstrassCurve.algorithmicConductor_ne_bot ℤ E h0

theorem not_dvd_conductor_iff_not_dvd_Δ {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ conductor E ↔ ¬ (p : ℤ) ∣ (minimalIntegralModel E).Δ := by
  have hred : WeierstrassCurve.algorithmicConductor ℤ E =
      WeierstrassCurve.algorithmicConductor ℤ (minimalModel E) := by
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
    have hsmul := WeierstrassCurve.algorithmicConductor_smul ℤ C E
    have hcm : C • E = minimalModel E := hC.trans (minimalModel_def E).symm
    clear hC
    convert hsmul.symm
    exact hcm.symm
  rw [conductor_def, hred]
  exact not_iff_not.mpr
    ((isGlobalMinimal_minimalModel E).dvd_absNorm_algorithmicConductor_iff
      (minimalIntegralModel_baseChange E) hp)

theorem isElliptic_minimalIntegralModel_map_zmod {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ conductor E) :
    ((minimalIntegralModel E).map (Int.castRingHom (ZMod p))).IsElliptic := by
  have : Fact p.Prime := ⟨hp⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, WeierstrassCurve.map_Δ, eq_intCast]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact (not_dvd_conductor_iff_not_dvd_Δ E hp).mp hpN h0

/-- The number of points `#E(𝔽_p)` on the reduction modulo `p` of the minimal integral model. -/
def cardModP (p : ℕ) : ℕ :=
  Nat.card (((minimalIntegralModel E).map (Int.castRingHom (ZMod p))).toAffine.Point)

theorem cardModP_def (p : ℕ) :
    cardModP E p =
      Nat.card (((minimalIntegralModel E).map (Int.castRingHom (ZMod p))).toAffine.Point) := by
  rfl

theorem cardModP_eq_pointCount {p : ℕ} [Fact p.Prime] (hpN : ¬ p ∣ conductor E) :
    cardModP E p = ((minimalIntegralModel E).map (Int.castRingHom (ZMod p))).pointCount := by
  have := isElliptic_minimalIntegralModel_map_zmod E Fact.out hpN
  rw [cardModP_def, WeierstrassCurve.pointCount_eq_card_point]

/-- The set `R_E = {p ∤ 𝒩_E prime : gcd(p(p - 1), #E(𝔽_p)) = 1}` from Theorem 1. -/
def ramifiedDensitySet : Set ℕ :=
  {p : ℕ | p.Prime ∧ ¬ p ∣ conductor E ∧ Nat.Coprime (p * (p - 1)) (cardModP E p)}

theorem ramifiedDensitySet_def :
    ramifiedDensitySet E =
      {p : ℕ | p.Prime ∧ ¬ p ∣ conductor E ∧ Nat.Coprime (p * (p - 1)) (cardModP E p)} := by rfl

@[simp]
theorem mem_ramifiedDensitySet_iff {p : ℕ} :
    p ∈ ramifiedDensitySet E ↔
      p.Prime ∧ ¬ p ∣ conductor E ∧ Nat.Coprime (p * (p - 1)) (cardModP E p) := Iff.rfl

/-- Height-one places of `ℚ` corresponding to `R_E`. -/
def ramifiedDensityPrimeSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | ¬ Ideal.absNorm v.asIdeal ∣ conductor E ∧
    Nat.Coprime (Ideal.absNorm v.asIdeal * (Ideal.absNorm v.asIdeal - 1))
      (cardModP E (Ideal.absNorm v.asIdeal))}

theorem ramifiedDensityPrimeSet_def :
    ramifiedDensityPrimeSet E =
      {v | ¬ Ideal.absNorm v.asIdeal ∣ conductor E ∧
        Nat.Coprime (Ideal.absNorm v.asIdeal * (Ideal.absNorm v.asIdeal - 1))
          (cardModP E (Ideal.absNorm v.asIdeal))} := by rfl

@[simp]
theorem mem_ramifiedDensityPrimeSet_iff {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ ramifiedDensityPrimeSet E ↔ Ideal.absNorm v.asIdeal ∈ ramifiedDensitySet E := by
  rw [ramifiedDensityPrimeSet_def, mem_ramifiedDensitySet_iff]
  simp only [Set.mem_ofPred_eq, Rat.HeightOneSpectrum.absNorm_asIdeal,
    Rat.HeightOneSpectrum.prime_natGenerator, true_and]

/-- Places of `ℚ` satisfying `gcd(#E(𝔽_p), p - 1) = 1`. -/
def coprimePrimeSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | Nat.Coprime (Ideal.absNorm v.asIdeal - 1) (cardModP E (Ideal.absNorm v.asIdeal))}

theorem coprimePrimeSet_def :
    coprimePrimeSet E =
      {v | Nat.Coprime (Ideal.absNorm v.asIdeal - 1) (cardModP E (Ideal.absNorm v.asIdeal))} := by
  rfl

@[simp]
theorem mem_coprimePrimeSet_iff {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ coprimePrimeSet E ↔
      Nat.Coprime (Ideal.absNorm v.asIdeal - 1) (cardModP E (Ideal.absNorm v.asIdeal)) := Iff.rfl

/-- Places of `ℚ` where `ℓ` is not a common factor of `p - 1` and `#E(𝔽_p)`. -/
def localCoprimePrimeSet (ℓ : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal))}

theorem localCoprimePrimeSet_def (ℓ : ℕ) :
    localCoprimePrimeSet E ℓ =
      {v | ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal))} := by
  rfl

@[simp]
theorem mem_localCoprimePrimeSet_iff {ℓ : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ localCoprimePrimeSet E ℓ ↔
      ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal)) := Iff.rfl

/-- Places of `ℚ` where no `ℓ ∈ S` is a common factor of `p - 1` and `#E(𝔽_p)`. -/
def avoidFinsetPrimeSet (S : Finset ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | ∀ ℓ ∈ S, ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal))}

theorem avoidFinsetPrimeSet_def (S : Finset ℕ) :
    avoidFinsetPrimeSet E S =
      {v | ∀ ℓ ∈ S,
        ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal))} := by
  rfl

@[simp]
theorem mem_avoidFinsetPrimeSet_iff {S : Finset ℕ} {v : HeightOneSpectrum (𝓞 ℚ)} :
    v ∈ avoidFinsetPrimeSet E S ↔
      ∀ ℓ ∈ S, ¬ (ℓ ∣ Ideal.absNorm v.asIdeal - 1 ∧ ℓ ∣ cardModP E (Ideal.absNorm v.asIdeal)) :=
  Iff.rfl

theorem avoidFinsetPrimeSet_singleton (ℓ : ℕ) :
    avoidFinsetPrimeSet E {ℓ} = localCoprimePrimeSet E ℓ := by
  ext v
  simp

theorem avoidFinsetPrimeSet_eq_iInter (S : Finset ℕ) :
    avoidFinsetPrimeSet E S = ⋂ ℓ ∈ S, localCoprimePrimeSet E ℓ := by
  ext v
  simp

end ModelsAndPrimeSets

/-! ### 2. Coherent `ℤ̂`-Basis and Galois Representations -/

section GaloisRepresentations

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private theorem prime_char_ne_zero (ℓ : Nat.Primes) :
    ((ℓ : ℕ) : SeparableClosure ℚ) ≠ 0 := by
  exact_mod_cast ℓ.prop.ne_zero

private theorem nat_neZero_cast_ne_zero (N : ℕ) [NeZero N] :
    (N : SeparableClosure ℚ) ≠ 0 := by
  exact_mod_cast NeZero.ne N

/-- Scoped decidable equality on `SeparableClosure ℚ` for elliptic-curve point addition. -/
scoped instance instDecidableEqSeparableClosureRat : DecidableEq (SeparableClosure ℚ) :=
  Classical.decEq (SeparableClosure ℚ)

/-- Chosen `ℤ_[ℓ]`-linear isomorphism `T_ℓ E ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]^2` for each prime `ℓ`. -/
def tateIso (ℓ : Nat.Primes) :
    TateModule ℓ.1 (E⁄(SeparableClosure ℚ)).toAffine.Point ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]) := by
  have h := WeierstrassCurve.nonempty_linearEquiv_tateModule
    (W := (E⁄(SeparableClosure ℚ))) (ℓ := ℓ.1) (prime_char_ne_zero ℓ)
  have heq : (fun a b : SeparableClosure ℚ ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (SeparableClosure ℚ)) := by
    funext a b
    exact Subsingleton.elim _ _
  rw [heq] at h
  exact Classical.choice h

private noncomputable def tateActionLinearEquiv (ℓ : Nat.Primes)
    (σ : AbsoluteGaloisGroup ℚ) :
    TateModule ℓ.1 (E⁄(SeparableClosure ℚ)).toAffine.Point ≃ₗ[ℤ_[ℓ]]
      TateModule ℓ.1 (E⁄(SeparableClosure ℚ)).toAffine.Point :=
  { toLinearMap := E.tateModuleGaloisRepresentation ℓ.1 σ
    invFun := E.tateModuleGaloisRepresentation ℓ.1 σ⁻¹
    left_inv x := by
      have hm : (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1 σ⁻¹).comp
          (E.tateModuleGaloisRepresentation ℓ.1 σ) = LinearMap.id := by
        rw [← Module.End.mul_eq_comp,
          ← (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_mul,
          inv_mul_cancel,
          (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_one]
        rfl
      exact LinearMap.congr_fun hm x
    right_inv x := by
      have hm : (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1 σ).comp
          (E.tateModuleGaloisRepresentation ℓ.1 σ⁻¹) = LinearMap.id := by
        rw [← Module.End.mul_eq_comp,
          ← (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_mul,
          mul_inv_cancel,
          (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_one]
        rfl
      exact LinearMap.congr_fun hm x }

/-- The `ℓ`-adic Galois representation `G_ℚ →* GL₂(ℤ_ℓ)` induced by `tateIso E ℓ`. -/
def galRepPadic (ℓ : Nat.Primes) : AbsoluteGaloisGroup ℚ →* GL (Fin 2) ℤ_[ℓ] :=
  { toFun σ := (Pi.basisFun ℤ_[ℓ] (Fin 2)).toGL
      ((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans (tateIso E ℓ)))
    map_one' := by
      rw [← map_one (Pi.basisFun ℤ_[ℓ] (Fin 2)).toGL]
      congr 1
      ext1 x
      have h1 : E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1 1 = 1 :=
        (E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_one
      change tateIso E ℓ (E.tateModuleGaloisRepresentation ℓ.1 1 ((tateIso E ℓ).symm x)) = x
      rw [h1, one_apply_eq_self, LinearEquiv.apply_symm_apply]
    map_mul' σ τ := by
      rw [← map_mul]
      congr 1
      ext1 x
      have hm : E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1 (σ * τ) =
          (E.tateModuleGaloisRepresentation ℓ.1 σ).comp
            (E.tateModuleGaloisRepresentation ℓ.1 τ) := by
        rw [(E.tateModuleGaloisRepresentation (K := SeparableClosure ℚ) ℓ.1).map_mul,
          Module.End.mul_eq_comp]
      rw [mul_apply_eq_comp]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, tateActionLinearEquiv,
        LinearEquiv.coe_mk, hm, LinearMap.comp_apply] }

/-- The adelic Galois representation `ρ_E : G_ℚ →* GL₂(ℤ̂)` assembled from `galRepPadic`. -/
def galRepAdelic : AbsoluteGaloisGroup ℚ →* GL (Fin 2) (Additive zHat.{0}) :=
  (Matrix.GeneralLinearGroup.mapEquiv (Fin 2)
      zHat.ringEquivPiPadicInt.{0}.symm).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.piEquiv (n := Fin 2)
        (R := fun ℓ : Nat.Primes ↦ ℤ_[ℓ])).symm.toMonoidHom.comp
      (MonoidHom.pi fun ℓ : Nat.Primes ↦ galRepPadic E ℓ))

theorem galRepPadic_eq_map_galRepAdelic (ℓ : Nat.Primes) :
    (Matrix.GeneralLinearGroup.map (zHat.component.{0} ℓ.1)).comp (galRepAdelic E) =
      galRepPadic E ℓ := by
  refine MonoidHom.ext fun σ ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [MonoidHom.comp_apply, Matrix.GeneralLinearGroup.map_apply, galRepAdelic,
    MulEquiv.coe_toMonoidHom, Matrix.GeneralLinearGroup.coe_mapEquiv_apply,
    RingEquiv.mapMatrix_apply, Matrix.map_apply]
  have hpi :
      ((Matrix.GeneralLinearGroup.piEquiv (n := Fin 2)
        (R := fun p : Nat.Primes ↦ ℤ_[p])).symm
          ((MonoidHom.pi fun p : Nat.Primes ↦ galRepPadic E p) σ)) i j =
        fun p : Nat.Primes ↦ (galRepPadic E p σ) i j := rfl
  rw [hpi]
  exact zHat.component_ringEquivPiPadicInt_symm.{0}
    (fun p : Nat.Primes ↦ (galRepPadic E p σ) i j) ℓ

/-- Reduction map `ℤ̂ →+* ℤ/Nℤ` for `N ≥ 1` with explicit `ZMod N` codomain. -/
def zHatToZMod (N : ℕ) [NeZero N] : Additive zHat.{0} →+* ZMod N :=
  zHat.toZMod.{0} ⟨N, NeZero.pos N⟩

theorem zHatToZMod_def (N : ℕ) [NeZero N] :
    zHatToZMod N = zHat.toZMod.{0} ⟨N, NeZero.pos N⟩ := by rfl

/-- The modulo-`N` Galois representation `ρ_{E,N} : G_ℚ →* GL₂(ℤ/Nℤ)` for `N ≥ 1`. -/
def galRepMod (N : ℕ) [NeZero N] : AbsoluteGaloisGroup ℚ →* GL (Fin 2) (ZMod N) :=
  (Matrix.GeneralLinearGroup.map (zHatToZMod N)).comp (galRepAdelic E)

theorem galRepMod_eq_map_galRepAdelic (N : ℕ) [NeZero N] :
    galRepMod E N =
      (Matrix.GeneralLinearGroup.map (zHatToZMod N)).comp (galRepAdelic E) := by
  rfl

theorem galRepMod_comp_castHom {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N) :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hMN (ZMod M))).comp (galRepMod E N) =
      galRepMod E M := by
  rw [galRepMod_eq_map_galRepAdelic, galRepMod_eq_map_galRepAdelic, ← MonoidHom.comp_assoc,
    ← Matrix.GeneralLinearGroup.map_comp]
  have hcast :
      (ZMod.castHom hMN (ZMod M)).comp (zHatToZMod N) = zHatToZMod M :=
    zHat.castHom_comp_toZMod (m := ⟨M, NeZero.pos M⟩) (n := ⟨N, NeZero.pos N⟩) hMN
  rw [hcast]

theorem castHom_galRepMod_primePow {N p k : ℕ} [NeZero N] [Fact p.Prime] (hpk : p ^ k ∣ N)
    (σ : AbsoluteGaloisGroup ℚ) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hpk (ZMod (p ^ k))) (galRepMod E N σ) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k)
        (galRepPadic E ⟨p, Fact.out⟩ σ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [galRepMod_eq_map_galRepAdelic]
  simp only [Matrix.GeneralLinearGroup.map_apply, ZMod.castHom_apply]
  change ZMod.cast (zHat.toZMod.{0} ⟨N, NeZero.pos N⟩ ((galRepAdelic E σ) i j)) =
    PadicInt.toZModPow k ((galRepPadic E ⟨p, Fact.out⟩ σ) i j)
  rw [zHat.cast_toZMod_eq_toZModPow_component ⟨N, NeZero.pos N⟩ hpk,
    ← galRepPadic_eq_map_galRepAdelic E ⟨p, Fact.out⟩]
  simp

private def addEquivToZModLinearEquiv {N : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod N) A]
    (e : A ≃+ A) : A ≃ₗ[ZMod N] A where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' c x := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    simp only [RingHom.id_apply, Int.cast_smul_eq_zsmul, map_zsmul]

/-- The `ZMod N`-linear automorphism of `E[N]` induced by `σ ∈ G_ℚ`. -/
def torsionActionLinearEquiv (N : ℕ) (σ : AbsoluteGaloisGroup ℚ) :
    AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) ≃ₗ[ZMod N]
      AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) :=
  addEquivToZModLinearEquiv (Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ))

omit [E.IsElliptic] in
@[simp]
theorem torsionActionLinearEquiv_apply_coe (N : ℕ) (σ : AbsoluteGaloisGroup ℚ)
    (P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) :
    (torsionActionLinearEquiv E N σ P : (E⁄(SeparableClosure ℚ)).toAffine.Point) =
      WeierstrassCurve.Affine.Point.map σ.toAlgHom P.1 := by
  rw [torsionActionLinearEquiv, addEquivToZModLinearEquiv]
  exact (E.torsionGaloisAction_apply_coe (N : ℤ) σ P).trans
    (E.pointGaloisAction_apply σ P.1)

omit [E.IsElliptic] in
theorem torsionActionLinearEquiv_mul (N : ℕ) (σ τ : AbsoluteGaloisGroup ℚ) :
    torsionActionLinearEquiv E N (σ * τ) =
      (torsionActionLinearEquiv E N τ).trans (torsionActionLinearEquiv E N σ) := by
  ext1 P
  apply Subtype.ext
  change (torsionActionLinearEquiv E N (σ * τ) P :
      (E⁄(SeparableClosure ℚ)).toAffine.Point) =
    (torsionActionLinearEquiv E N σ (torsionActionLinearEquiv E N τ P) :
      (E⁄(SeparableClosure ℚ)).toAffine.Point)
  rw [torsionActionLinearEquiv_apply_coe, torsionActionLinearEquiv_apply_coe,
    torsionActionLinearEquiv_apply_coe, ← E.pointGaloisAction_apply,
    ← E.pointGaloisAction_apply, ← E.pointGaloisAction_apply, map_mul]
  rfl

omit [E.IsElliptic] in
private noncomputable def torsionIncl {q N : ℕ} (hqN : q ∣ N) :
    AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (q : ℤ) →+
      AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) where
  toFun P := ⟨P.1, by
    change (N : ℤ) • P.1 = 0
    obtain ⟨m, hm⟩ := hqN
    have hm' : (N : ℤ) = (m : ℤ) * (q : ℤ) := by exact_mod_cast by linarith
    have hP : (q : ℤ) • P.1 = 0 := P.2
    rw [hm', mul_zsmul, hP, smul_zero]⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

omit [E.IsElliptic] in
private theorem torsionIncl_smul {q N : ℕ} (hqN : q ∣ N) (c : ZMod N)
    (P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (q : ℤ)) :
    c • torsionIncl E hqN P = torsionIncl E hqN (ZMod.castHom hqN (ZMod q) c • P) := by
  ext
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
  simp only [Int.cast_smul_eq_zsmul, map_intCast]
  rfl

private noncomputable def torsionBasisVec (N : ℕ) (j : Fin 2) :
    AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) :=
  ∑ p : N.primeFactors,
    torsionIncl E (Nat.ordProj_dvd N p)
      (TateModule.proj (N.factorization p)
        ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1)))

private noncomputable def torsionBasisLinearMap (N : ℕ) :
    (Fin 2 → ZMod N) →ₗ[ZMod N]
      AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) where
  toFun c := c 0 • torsionBasisVec E N 0 + c 1 • torsionBasisVec E N 1
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

private theorem torsionBasisLinearMap_injective (N : ℕ) [NeZero N] :
    Function.Injective (torsionBasisLinearMap E N) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hN0 : N ≠ 0 := NeZero.ne N
  have hcast : ∀ p : N.primeFactors, ∀ j : Fin 2,
      ZMod.castHom (Nat.ordProj_dvd N p) (ZMod ((p : ℕ) ^ N.factorization p)) (c j) = 0 := by
    intro p _
    let q := (p : ℕ) ^ N.factorization p
    let m := N / q
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    have hmq : m * q = N := Nat.div_mul_cancel (Nat.ordProj_dvd N p)
    have hcop : Nat.Coprime m q := (Nat.coprime_ordCompl hp hN0).symm.pow_right _
    have hm_ann : ∀ p' : N.primeFactors, p' ≠ p → ∀ j : Fin 2,
        m • torsionIncl E (Nat.ordProj_dvd N p')
          (TateModule.proj (N.factorization p')
            ((tateIso E ⟨p', Nat.prime_of_mem_primeFactors p'.2⟩).symm (Pi.single j 1))) = 0 := by
      intro p' hne j
      have hq'm : (p' : ℕ) ^ N.factorization p' ∣ m := by
        have hq'N : (p' : ℕ) ^ N.factorization p' ∣ m * q := hmq.symm ▸ Nat.ordProj_dvd N p'
        have hp' : (p' : ℕ).Prime := Nat.prime_of_mem_primeFactors p'.2
        have hcop_qq : Nat.Coprime ((p' : ℕ) ^ N.factorization p') q :=
          ((Nat.coprime_primes hp' hp).mpr (Subtype.coe_ne_coe.mpr hne)).pow _ _
        exact hcop_qq.dvd_of_dvd_mul_right hq'N
      obtain ⟨r, hr⟩ := hq'm
      ext
      simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
      rw [hr, mul_nsmul]
      let x := TateModule.proj (N.factorization p')
        ((tateIso E ⟨p', Nat.prime_of_mem_primeFactors p'.2⟩).symm (Pi.single j 1))
      have hx : ((p' : ℕ) ^ N.factorization p') •
          (x : (E⁄(SeparableClosure ℚ)).toAffine.Point) = 0 := by
        have hx' : (((p' : ℕ) ^ N.factorization p' : ℕ) : ℤ) •
            (x : (E⁄(SeparableClosure ℚ)).toAffine.Point) = 0 := x.2
        rwa [← natCast_zsmul]
      change r • (((p' : ℕ) ^ N.factorization p') •
        (x : (E⁄(SeparableClosure ℚ)).toAffine.Point)) = 0
      rw [hx, smul_zero]
    have hmc : m • (c 0 • torsionBasisVec E N 0 + c 1 • torsionBasisVec E N 1) = 0 := by
      change m • torsionBasisLinearMap E N c = 0
      rw [hc, smul_zero]
    have hterm : ∀ j : Fin 2,
        m • (c j • torsionBasisVec E N j) =
          torsionIncl E (Nat.ordProj_dvd N p)
            (((m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c j)) •
              TateModule.proj (N.factorization p)
                ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1))) := by
      intro j
      rw [torsionBasisVec, Finset.smul_sum, Finset.smul_sum]
      have hp_term : m • c j • torsionIncl E (Nat.ordProj_dvd N p)
          (TateModule.proj (N.factorization p)
            ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1))) =
          torsionIncl E (Nat.ordProj_dvd N p)
            (((m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c j)) •
              TateModule.proj (N.factorization p)
                ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1))) := by
        rw [torsionIncl_smul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod q) m, mul_smul]
      rw [← hp_term]
      refine Finset.sum_eq_single p ?_ ?_
      · intro p' _ hne
        rw [smul_comm m (c j), hm_ann p' hne j, smul_zero]
      · intro hp_mem
        exact absurd (Finset.mem_univ p) hp_mem
    rw [smul_add, hterm 0, hterm 1, ← map_add] at hmc
    have hq_zero :
        ((m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c 0)) •
          TateModule.proj (N.factorization p)
            ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single 0 1)) +
         ((m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c 1)) •
          TateModule.proj (N.factorization p)
            ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single 1 1)) = 0 := by
      ext
      simpa [torsionIncl] using
        congrArg (Subtype.val : AddSubgroup.torsionBy _ (N : ℤ) → _) hmc
    let u0 := (m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c 0)
    let u1 := (m : ZMod q) * ZMod.castHom (Nat.ordProj_dvd N p) (ZMod q) (c 1)
    have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
    let a0 : ℤ_[p] := (u0.val : ℤ_[p])
    let a1 : ℤ_[p] := (u1.val : ℤ_[p])
    have ha0 : PadicInt.toZModPow (N.factorization p) a0 = u0 := by simp [a0]
    have ha1 : PadicInt.toZModPow (N.factorization p) a1 = u1 := by simp [a1]
    have hproj_zero :
        TateModule.proj (N.factorization p)
          (a0 • (tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single 0 1) +
           a1 • (tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single 1 1)) = 0 := by
      rw [map_add, TateModule.proj_smul, TateModule.proj_smul, ha0, ha1]
      exact hq_zero
    rw [TateModule.proj_eq_zero_iff] at hproj_zero
    obtain ⟨y, hy⟩ := hproj_zero
    have hy_iso := congrArg (tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩) hy
    rw [map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_nsmul] at hy_iso
    have hu_eq : ∀ j : Fin 2,
        u0 * ((Pi.single (0 : Fin 2) (1 : ZMod q) : Fin 2 → ZMod q) j) +
          u1 * ((Pi.single (1 : Fin 2) (1 : ZMod q) : Fin 2 → ZMod q) j) = 0 := by
      intro j
      have hj := congrArg (fun f : Fin 2 → ℤ_[p] ↦ PadicInt.toZModPow (N.factorization p) (f j))
        hy_iso
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        map_add, map_mul, map_natCast, ha0, ha1] at hj
      have hqj : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
      simp only [q, hqj, zero_mul] at hj
      simpa [Pi.single_apply] using hj
    have hu0 : u0 = 0 := by simpa using hu_eq 0
    have hu1 : u1 = 0 := by simpa using hu_eq 1
    have hunit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
    cases ‹Fin 2› using Fin.cases with
    | zero => exact hunit.mul_right_eq_zero.mp hu0
    | succ j =>
      fin_cases j
      exact hunit.mul_right_eq_zero.mp hu1
  ext j
  apply (ZMod.equivPi N hN0).injective
  ext p
  simp only [Pi.zero_apply, ZMod.equivPi_apply, map_zero]
  exact hcast p j

private theorem torsionBasisLinearMap_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (torsionBasisLinearMap E N) := by
  have hinj := torsionBasisLinearMap_injective E N
  have hcard_raw := WeierstrassCurve.natCard_torsionBy (W := E⁄(SeparableClosure ℚ))
    (n := (N : ℤ)) (nat_neZero_cast_ne_zero N)
  have heq : (fun a b : SeparableClosure ℚ ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (SeparableClosure ℚ)) := by
    funext a b
    exact Subsingleton.elim _ _
  rw [heq] at hcard_raw
  have hcard : Nat.card (Fin 2 → ZMod N) =
      Nat.card (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) := by
    rw [hcard_raw]
    simp [ZMod.card, Int.natAbs_natCast]
  have hfin : Finite (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard_raw]
      simp [Int.natAbs_natCast, NeZero.ne N])
  let : Fintype (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) :=
    Fintype.ofFinite _
  have hcard' : Fintype.card (Fin 2 → ZMod N) =
      Fintype.card (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact hcard
  exact (Fintype.bijective_iff_injective_and_card (torsionBasisLinearMap E N)).mpr ⟨hinj, hcard'⟩

/-- The compatible `ZMod N`-basis `(b₀, b₁)` of `E[N]` induced by the coherent `ℤ̂`-basis. -/
def torsionBasis (N : ℕ) [NeZero N] :
    Module.Basis (Fin 2) (ZMod N)
      (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) :=
  (Pi.basisFun (ZMod N) (Fin 2)).map
    (LinearEquiv.ofBijective (torsionBasisLinearMap E N) (torsionBasisLinearMap_bijective E N))

private theorem torsionBasis_apply (N : ℕ) [NeZero N] (j : Fin 2) :
    torsionBasis E N j = torsionBasisVec E N j := by
  rw [torsionBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change torsionBasisLinearMap E N (Pi.single j 1) = torsionBasisVec E N j
  fin_cases j <;> simp [torsionBasisLinearMap]

private theorem torsionActionLinearEquiv_torsionBasis (N : ℕ) [NeZero N]
    (σ : AbsoluteGaloisGroup ℚ) (j : Fin 2) :
    torsionActionLinearEquiv E N σ (torsionBasis E N j) =
      ∑ i : Fin 2, (galRepMod E N σ i j) • torsionBasis E N i := by
  rw [torsionBasis_apply, torsionBasisVec, map_sum]
  have hp_term : ∀ p : N.primeFactors,
      torsionActionLinearEquiv E N σ (torsionIncl E (Nat.ordProj_dvd N p)
        (TateModule.proj (N.factorization p)
          ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1)))) =
        ∑ i : Fin 2, (galRepMod E N σ i j) • torsionIncl E (Nat.ordProj_dvd N p)
          (TateModule.proj (N.factorization p)
            ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single i 1))) := by
    intro p
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    let ℓ : Nat.Primes := ⟨p, hp⟩
    let k := N.factorization p
    let v : Fin 2 → TateModule ℓ.1 (E⁄(SeparableClosure ℚ)).toAffine.Point :=
      fun r ↦ (tateIso E ℓ).symm (Pi.single r 1)
    have hact_padic :
        E.tateModuleGaloisRepresentation ℓ.1 σ (v j) =
          ∑ i : Fin 2, (galRepPadic E ℓ σ i j) • v i := by
      have hM : (galRepPadic E ℓ σ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) =
          LinearMap.toMatrix (Pi.basisFun ℤ_[ℓ] (Fin 2)) (Pi.basisFun ℤ_[ℓ] (Fin 2))
            ((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans (tateIso E ℓ))) := by
        simp [galRepPadic]
      have hvec :
          ((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans (tateIso E ℓ)))
            (Pi.single j 1) =
            ∑ i : Fin 2, (galRepPadic E ℓ σ i j) • Pi.single i (1 : ℤ_[ℓ]) := by
        calc
          ((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans (tateIso E ℓ)))
              (Pi.single j 1)
              = ∑ i : Fin 2,
                  ((Pi.basisFun ℤ_[ℓ] (Fin 2)).repr
                    (((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans
                      (tateIso E ℓ))) (Pi.single j 1)) i) •
                    Pi.basisFun ℤ_[ℓ] (Fin 2) i := by
                simpa [Pi.basisFun_apply] using
                  ((Pi.basisFun ℤ_[ℓ] (Fin 2)).sum_repr
                    (((tateIso E ℓ).symm.trans ((tateActionLinearEquiv E ℓ σ).trans
                      (tateIso E ℓ))) (Pi.single j 1))).symm
          _ = ∑ i : Fin 2, (galRepPadic E ℓ σ i j) • Pi.single i (1 : ℤ_[ℓ]) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hM, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply]
                rfl
      have hsymm := congrArg (tateIso E ℓ).symm hvec
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, map_sum, map_smul] at hsymm
      exact hsymm
    have hproj_act :
        TateModule.proj k (E.tateModuleGaloisRepresentation ℓ.1 σ (v j)) =
          ∑ i : Fin 2, (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod ((p : ℕ) ^ k))
              (galRepMod E N σ i j)) • TateModule.proj k (v i) := by
      rw [hact_padic, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TateModule.proj_smul]
      have hcast_ij := congrArg (fun M : GL (Fin 2) (ZMod ((p : ℕ) ^ k)) ↦ M i j)
        (castHom_galRepMod_primePow E (Nat.ordProj_dvd N p) σ)
      simp only [Matrix.GeneralLinearGroup.map_apply] at hcast_ij
      rw [hcast_ij]
    apply Subtype.ext
    change (torsionActionLinearEquiv E N σ _ : (E⁄(SeparableClosure ℚ)).toAffine.Point) =
      ((∑ i : Fin 2, galRepMod E N σ i j • torsionIncl E (Nat.ordProj_dvd N p)
        (TateModule.proj k (v i)) :
          AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) :
        (E⁄(SeparableClosure ℚ)).toAffine.Point)
    rw [torsionActionLinearEquiv_apply_coe]
    have hcoe_proj := E.coe_proj_tateModuleGaloisRepresentation (ℓ := ℓ.1) σ (v j) k
    change WeierstrassCurve.Affine.Point.map σ.toAlgHom (TateModule.proj k (v j) :
        (E⁄(SeparableClosure ℚ)).toAffine.Point) = _
    rw [← hcoe_proj, hproj_act, Fin.sum_univ_two, Fin.sum_univ_two,
      AddSubgroup.coe_add, AddSubgroup.coe_add, torsionIncl_smul, torsionIncl_smul]
    rfl
  calc
    ∑ p : N.primeFactors,
        torsionActionLinearEquiv E N σ (torsionIncl E (Nat.ordProj_dvd N p)
          (TateModule.proj (N.factorization p)
            ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single j 1))))
        = ∑ p : N.primeFactors, ∑ i : Fin 2,
            (galRepMod E N σ i j) • torsionIncl E (Nat.ordProj_dvd N p)
              (TateModule.proj (N.factorization p)
                ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single i 1))) :=
      Finset.sum_congr rfl fun p _ ↦ hp_term p
    _ = ∑ i : Fin 2, ∑ p : N.primeFactors,
            (galRepMod E N σ i j) • torsionIncl E (Nat.ordProj_dvd N p)
              (TateModule.proj (N.factorization p)
                ((tateIso E ⟨p, Nat.prime_of_mem_primeFactors p.2⟩).symm (Pi.single i 1))) :=
      Finset.sum_comm
    _ = ∑ i : Fin 2, (galRepMod E N σ i j) • torsionBasis E N i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.smul_sum, torsionBasis_apply, torsionBasisVec]

theorem galRepMod_eq_toGL (N : ℕ) [NeZero N] (σ : AbsoluteGaloisGroup ℚ) :
    galRepMod E N σ = (torsionBasis E N).toGL (torsionActionLinearEquiv E N σ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  symm
  rw [Module.Basis.coe_toGL, LinearMap.toMatrix_apply]
  change (torsionBasis E N).repr (torsionActionLinearEquiv E N σ (torsionBasis E N j)) i =
    galRepMod E N σ i j
  rw [torsionActionLinearEquiv_torsionBasis E N σ j, map_sum]
  simp only [map_smul, Module.Basis.repr_self]
  fin_cases i <;> simp

private def sepClosureTauCetiDecEq : DecidableEq (SeparableClosure ℚ) :=
  fun a b ↦ @Subtype.instDecidableEq _ _ (fun x y ↦ Classical.propDecidable (x = y)) a b

omit [E.IsElliptic] in
private def pointCoeffFun : (E⁄(SeparableClosure ℚ)).toAffine.Point ≃ E.PointCoeff :=
  @AddEquiv.toEquiv _ _
    (@WeierstrassCurve.Affine.Point.instAdd (SeparableClosure ℚ) _
      (E⁄(SeparableClosure ℚ)).toAffine sepClosureTauCetiDecEq)
    _ E.pointCoeffEquiv

omit [E.IsElliptic] in
private lemma mem_torsionBy_congr (d₁ d₂ : DecidableEq (SeparableClosure ℚ))
    (N : ℕ) (Q : (E⁄(SeparableClosure ℚ)).toAffine.Point) :
    Q ∈ @AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup (SeparableClosure ℚ) _
        (E⁄(SeparableClosure ℚ)).toAffine d₁) (N : ℤ) ↔
    Q ∈ @AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup (SeparableClosure ℚ) _
        (E⁄(SeparableClosure ℚ)).toAffine d₂) (N : ℤ) := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma mem_torsionBy_map_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℤ) (x : A) :
    x ∈ AddSubgroup.torsionBy A n ↔ e x ∈ AddSubgroup.torsionBy B n := by
  change n • x = 0 ↔ n • e x = 0
  rw [← map_zsmul]
  exact ⟨fun h ↦ h ▸ map_zero e, fun h ↦ e.injective (h.trans (map_zero e).symm)⟩

omit [E.IsElliptic] in
private theorem mem_torsionBy_point_iff_pointCoeff (N : ℕ)
    (Q : (E⁄(SeparableClosure ℚ)).toAffine.Point) :
    Q ∈ AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) ↔
      pointCoeffFun E Q ∈ AddSubgroup.torsionBy E.PointCoeff N := by
  rw [mem_torsionBy_congr E instDecidableEqSeparableClosureRat sepClosureTauCetiDecEq N Q]
  exact @mem_torsionBy_map_equiv _ _
    (@WeierstrassCurve.Affine.Point.instAddCommGroup (SeparableClosure ℚ) _
      (E⁄(SeparableClosure ℚ)).toAffine sepClosureTauCetiDecEq)
    _ E.pointCoeffEquiv (N : ℤ) Q

theorem ker_galRepMod_eq_fixingSubgroup (N : ℕ) [NeZero N] :
    (galRepMod E N).ker = (E.divisionField N).fixingSubgroup := by
  classical
  ext σ
  rw [MonoidHom.mem_ker, galRepMod_eq_toGL, WeierstrassCurve.mem_fixingSubgroup_divisionField_iff]
  have h1 : (torsionBasis E N).toGL (1 : _ ≃ₗ[ZMod N] _) = 1 := map_one _
  rw [← h1, (torsionBasis E N).toGL.injective.eq_iff]
  constructor
  · intro hσ P
    let Q₀ : (E⁄(SeparableClosure ℚ)).toAffine.Point := (pointCoeffFun E).symm P.1
    have hQ₀ : Q₀ ∈ AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) := by
      rw [mem_torsionBy_point_iff_pointCoeff]
      change pointCoeffFun E ((pointCoeffFun E).symm P.1) ∈ AddSubgroup.torsionBy E.PointCoeff N
      rw [(pointCoeffFun E).apply_symm_apply]
      exact P.2
    let Q : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) := ⟨Q₀, hQ₀⟩
    have hQ : torsionActionLinearEquiv E N σ Q = Q := by rw [hσ]; rfl
    have hact := congrArg (fun x : AddSubgroup.torsionBy _ (N : ℤ) ↦
      (x : (E⁄(SeparableClosure ℚ)).toAffine.Point)) hQ
    rw [torsionActionLinearEquiv_apply_coe] at hact
    apply Subtype.ext
    change σ • (P : E.PointCoeff) = P.1
    have hsmul := E.pointCoeffEquiv_symm_smul σ P.1
    change (pointCoeffFun E).symm (σ • P.1) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom ((pointCoeffFun E).symm P.1) at hsmul
    apply (pointCoeffFun E).symm.injective
    exact hsmul.trans hact
  · intro hσ
    ext1 Q
    apply Subtype.ext
    have hPmem : pointCoeffFun E Q.1 ∈ AddSubgroup.torsionBy E.PointCoeff N :=
      (mem_torsionBy_point_iff_pointCoeff E N Q.1).mp Q.2
    let P : E.TorsionCoeff N := ⟨pointCoeffFun E Q.1, hPmem⟩
    have hP := congrArg Subtype.val (hσ P)
    change σ • pointCoeffFun E Q.1 = pointCoeffFun E Q.1 at hP
    have hsmul := E.pointCoeffEquiv_symm_smul σ (pointCoeffFun E Q.1)
    change (pointCoeffFun E).symm (σ • pointCoeffFun E Q.1) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom
          ((pointCoeffFun E).symm (pointCoeffFun E Q.1)) at hsmul
    rw [hP, (pointCoeffFun E).symm_apply_apply] at hsmul
    change (torsionActionLinearEquiv E N σ Q : (E⁄(SeparableClosure ℚ)).toAffine.Point) = Q.1
    rw [torsionActionLinearEquiv_apply_coe]
    exact hsmul.symm

private lemma ker_galRepMod_of_restrictNormal_eq_one (N : ℕ) [NeZero N]
    {σ : AbsoluteGaloisGroup ℚ}
    (h : AlgEquiv.restrictNormalHom (E.divisionField N) σ = 1) :
    σ ∈ (galRepMod E N).ker := by
  rw [ker_galRepMod_eq_fixingSubgroup E N, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h1 := congrArg Subtype.val (AlgEquiv.ext_iff.mp h ⟨x, hx⟩)
  exact (AlgEquiv.restrictNormal_commutes σ (E.divisionField N) ⟨x, hx⟩).symm.trans h1

/-- The injective representation `Gal(ℚ(E[N])/ℚ) →* GL₂(ℤ/Nℤ)` factoring `galRepMod E N`. -/
def galRepDivisionField (N : ℕ) [NeZero N] :
    Gal(E.divisionField N / ℚ) →* GL (Fin 2) (ZMod N) :=
  let res : AbsoluteGaloisGroup ℚ →* Gal(E.divisionField N / ℚ) :=
    AlgEquiv.restrictNormalHom (E.divisionField N)
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ)
  { toFun τ := galRepMod E N (Function.surjInv hsurj τ)
    map_one' := by
      have hker : Function.surjInv hsurj 1 ∈ (galRepMod E N).ker :=
        ker_galRepMod_of_restrictNormal_eq_one E N (Function.surjInv_eq hsurj 1)
      simpa [MonoidHom.mem_ker] using hker
    map_mul' τ₁ τ₂ := by
      have h1 : res ((Function.surjInv hsurj τ₁ * Function.surjInv hsurj τ₂)⁻¹ *
          Function.surjInv hsurj (τ₁ * τ₂)) = 1 := by
        simp [res, map_mul, map_inv, Function.surjInv_eq hsurj]
      have hker := ker_galRepMod_of_restrictNormal_eq_one E N h1
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, inv_mul_eq_iff_eq_mul, mul_one] at hker
      exact hker }

theorem galRepDivisionField_comp_restrictNormalHom (N : ℕ) [NeZero N] :
    (galRepDivisionField E N).comp (AlgEquiv.restrictNormalHom (E.divisionField N)) =
      galRepMod E N := by
  ext σ i j
  let res : AbsoluteGaloisGroup ℚ →* Gal(E.divisionField N / ℚ) :=
    AlgEquiv.restrictNormalHom (E.divisionField N)
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ)
  have h1 : res (σ⁻¹ * Function.surjInv hsurj (res σ)) = 1 := by
    simp [res, map_mul, map_inv, Function.surjInv_eq hsurj]
  have hker := ker_galRepMod_of_restrictNormal_eq_one E N h1
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_iff_eq_mul, mul_one] at hker
  exact congrArg (fun M : GL (Fin 2) (ZMod N) ↦ M i j) hker

theorem galRepDivisionField_injective (N : ℕ) [NeZero N] :
    Function.Injective (galRepDivisionField E N) := by
  let res := AlgEquiv.restrictNormalHom (F := ℚ) (E.divisionField N) (K₁ := SeparableClosure ℚ)
  rw [injective_iff_map_eq_one]
  intro τ hτ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
  have hmem : σ ∈ (galRepMod E N).ker := by
    rw [MonoidHom.mem_ker, ← galRepDivisionField_comp_restrictNormalHom E N, MonoidHom.comp_apply]
    exact hτ
  rw [ker_galRepMod_eq_fixingSubgroup E N, IntermediateField.mem_fixingSubgroup_iff] at hmem
  ext1 x; apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ (E.divisionField N) x).trans (hmem x.1 x.2)

private lemma coe_zmod_smul_additive_rootsOfUnity {N : ℕ} [NeZero N] (c : ZMod N)
    (w : Additive (rootsOfUnity N (SeparableClosure ℚ))) :
    (((c • w).toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) =
      ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^ c.val := by
  have hsmul : c • w = c.val • w := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul (ZMod N) c.val w
  rw [hsmul, toMul_nsmul]; rfl

private lemma weilPairing_on_basis (N : ℕ) [NeZero N] (σ : AbsoluteGaloisGroup ℚ) :
    let B := TauCeti.Isogeny.weilPairingBilin
      (E⁄(SeparableClosure ℚ)) N (nat_neZero_cast_ne_zero N)
    let w := B (torsionBasis E N 0) (torsionBasis E N 1)
    IsPrimitiveRoot ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) N ∧
      σ ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) =
        ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^
          ((galRepMod E N σ).det : ZMod N).val := by
  intro B w
  let b₀ := torsionBasis E N 0
  let b₁ := torsionBasis E N 1
  have hB00 : B b₀ b₀ = 0 :=
    TauCeti.Isogeny.isAlt_weilPairingBilin (E⁄(SeparableClosure ℚ)) N _ b₀
  have hB11 : B b₁ b₁ = 0 :=
    TauCeti.Isogeny.isAlt_weilPairingBilin (E⁄(SeparableClosure ℚ)) N _ b₁
  have hB10 : B b₁ b₀ = -w := by
    dsimp [w]
    rw [TauCeti.Isogeny.weilPairingBilin_apply, TauCeti.Isogeny.weilPairingBilin_apply,
      TauCeti.Isogeny.neg_weilPairing]
  have hB_expand : ∀ a₀ a₁ c₀ c₁ : ZMod N,
      B (a₀ • b₀ + a₁ • b₁) (c₀ • b₀ + c₁ • b₁) = (a₀ * c₁ - a₁ * c₀) • w := by
    intro a₀ a₁ c₀ c₁
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hB00, hB11, hB10, smul_zero, add_zero, zero_add, smul_neg, ← mul_smul]
    rw [sub_smul, sub_eq_add_neg, mul_comm c₀ a₁, mul_comm c₁ a₀]; exact add_comm _ _
  have hprim : IsPrimitiveRoot ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) N := by
    obtain ⟨S₀, T₀, hST⟩ := TauCeti.Isogeny.exists_isPrimitiveRoot_weilPairing
      (W := E⁄(SeparableClosure ℚ)) (N := N) (nat_neZero_cast_ne_zero N)
    let S : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) := ⟨S₀.1, S₀.2⟩
    let T : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ) := ⟨T₀.1, T₀.2⟩
    let s₀ := (torsionBasis E N).repr S 0
    let s₁ := (torsionBasis E N).repr S 1
    let t₀ := (torsionBasis E N).repr T 0
    let t₁ := (torsionBasis E N).repr T 1
    have hS : S = s₀ • b₀ + s₁ • b₁ := by
      have hs := ((torsionBasis E N).sum_repr S).symm; rwa [Fin.sum_univ_two] at hs
    have hT : T = t₀ • b₀ + t₁ • b₁ := by
      have ht := ((torsionBasis E N).sum_repr T).symm; rwa [Fin.sum_univ_two] at ht
    have heST : B S T = (s₀ * t₁ - s₁ * t₀) • w := by rw [hS, hT]; exact hB_expand s₀ s₁ t₀ t₁
    have hB_eq : ((B S T).toMul : (SeparableClosure ℚ)ˣ) =
        (TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
          (nat_neZero_cast_ne_zero N) S₀ T₀).toMul := by
      rw [TauCeti.Isogeny.weilPairingBilin_apply]; rfl
    have hpow : ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^
        (s₀ * t₁ - s₁ * t₀).val =
        (((TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
          (nat_neZero_cast_ne_zero N) S₀ T₀).toMul : (SeparableClosure ℚ)ˣ) :
          SeparableClosure ℚ) := by rw [← hB_eq, heST, coe_zmod_smul_additive_rootsOfUnity]
    have hw_pow_N : ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^ N = 1 :=
      congrArg Units.val ((mem_rootsOfUnity N (w.toMul : (SeparableClosure ℚ)ˣ)).mp w.toMul.2)
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hw_pow_N, fun l hl ↦ ?_⟩
    rw [← hST.pow_eq_one_iff_dvd, ← hpow, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
  refine ⟨hprim, ?_⟩
  let M := galRepMod E N σ
  let act := Multiplicative.toAdd (E.torsionGaloisAction (N : ℤ) σ)
  have hact₀ : (⟨(act ⟨b₀.1, b₀.2⟩).1, (act ⟨b₀.1, b₀.2⟩).2⟩ :
      AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) =
      M 0 0 • b₀ + M 1 0 • b₁ := by
    have ht := torsionActionLinearEquiv_torsionBasis E N σ 0; rwa [Fin.sum_univ_two] at ht
  have hact₁ : (⟨(act ⟨b₁.1, b₁.2⟩).1, (act ⟨b₁.1, b₁.2⟩).2⟩ :
      AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ)) =
      M 0 1 • b₀ + M 1 1 • b₁ := by
    have ht := torsionActionLinearEquiv_torsionBasis E N σ 1; rwa [Fin.sum_univ_two] at ht
  have hweil_gal := WeierstrassCurve.weilPairing_torsionGaloisAction E N
    (nat_neZero_cast_ne_zero N) σ ⟨b₀.1, b₀.2⟩ ⟨b₁.1, b₁.2⟩
  have hleft :
      ((TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
          (nat_neZero_cast_ne_zero N) (act ⟨b₀.1, b₀.2⟩) (act ⟨b₁.1, b₁.2⟩)).toMul :
        (SeparableClosure ℚ)ˣ) =
        (((M.det : ZMod N) • w).toMul : (SeparableClosure ℚ)ˣ) := by
    have hB : B ⟨(act ⟨b₀.1, b₀.2⟩).1, (act ⟨b₀.1, b₀.2⟩).2⟩
        ⟨(act ⟨b₁.1, b₁.2⟩).1, (act ⟨b₁.1, b₁.2⟩).2⟩ = (M.det : ZMod N) • w := by
      rw [hact₀, hact₁, hB_expand]
      have hdet : (M.det : ZMod N) = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; ring
      rw [hdet]
    rw [TauCeti.Isogeny.weilPairingBilin_apply] at hB
    exact congrArg (fun x : Additive (rootsOfUnity N (SeparableClosure ℚ)) ↦
      (x.toMul : (SeparableClosure ℚ)ˣ)) hB
  have hval := congrArg (fun x : Additive (rootsOfUnity N (SeparableClosure ℚ)) ↦
    ((x.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ)) hweil_gal
  have hrhs :
      (((Additive.ofMul (restrictRootsOfUnity σ N
        (TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
          (nat_neZero_cast_ne_zero N) ⟨b₀.1, b₀.2⟩ ⟨b₁.1, b₁.2⟩).toMul)).toMul :
        (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) =
        σ ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) := by
    have hw_eq : (TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
        (nat_neZero_cast_ne_zero N) ⟨b₀.1, b₀.2⟩ ⟨b₁.1, b₁.2⟩).toMul = w.toMul := by
      rw [← TauCeti.Isogeny.weilPairingBilin_apply]; rfl
    change σ (((TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N
        (nat_neZero_cast_ne_zero N) ⟨b₀.1, b₀.2⟩ ⟨b₁.1, b₁.2⟩).toMul :
      (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) = _
    rw [hw_eq]
  have hlhs :
      (((TauCeti.Isogeny.weilPairing (E⁄(SeparableClosure ℚ)) N (nat_neZero_cast_ne_zero N)
          (act ⟨b₀.1, b₀.2⟩) (act ⟨b₁.1, b₁.2⟩)).toMul : (SeparableClosure ℚ)ˣ) :
        SeparableClosure ℚ) =
      ((w.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ) ^
        ((galRepMod E N σ).det : ZMod N).val := by
    rw [hleft, coe_zmod_smul_additive_rootsOfUnity]
  exact hrhs.symm.trans (hval.symm.trans hlhs)

/-- For every `N ≥ 1`, `σ ∈ G_ℚ` acts on any `N`-th root of unity `ζ ∈ SeparableClosure ℚ`
via `ζ ↦ ζ ^ det(ρ_{E,N}(σ))`. -/
theorem galRepMod_det_pow (N : ℕ) [NeZero N] (σ : AbsoluteGaloisGroup ℚ)
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ ((galRepMod E N σ).det : ZMod N).val := by
  obtain ⟨hprim, hpow⟩ := weilPairing_on_basis E N σ
  obtain ⟨i, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one hζ
  rw [map_pow, hpow, ← pow_mul, mul_comm, pow_mul]

/-- Every `N`-th root of unity in `SeparableClosure ℚ` lies in `E.divisionField N`. -/
theorem mem_divisionField_of_pow_eq_one (N : ℕ) [NeZero N] {ζ : SeparableClosure ℚ}
    (hζ : ζ ^ N = 1) : ζ ∈ E.divisionField N := by
  rw [← IntermediateField.fixedField_fixingSubgroup (E.divisionField N)]
  intro σ
  by_cases hN1 : N = 1
  · subst hN1
    have hζ1 : ζ = 1 := by simpa using hζ
    change σ.1 ζ = ζ
    rw [hζ1, map_one]
  · have hker : σ.1 ∈ (galRepMod E N).ker := by
      rw [ker_galRepMod_eq_fixingSubgroup E N]
      exact σ.2
    rw [MonoidHom.mem_ker] at hker
    have h1N : 1 < N := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne N)) (Ne.symm hN1)
    have : Fact (1 < N) := ⟨h1N⟩
    have hdet : ((galRepMod E N σ.1).det : ZMod N).val = 1 := by
      rw [hker, map_one, Units.val_one, ZMod.val_one]
    have h1 : σ.1 ζ = ζ ^ 1 := by
      rw [galRepMod_det_pow E N σ.1 hζ, hdet]
    change σ.1 ζ = ζ
    rw [h1, pow_one]

/-- There exists a primitive `N`-th root of unity in `E.divisionField N`. -/
theorem exists_isPrimitiveRoot_mem_divisionField (N : ℕ) [NeZero N] :
    ∃ ζ : E.divisionField N, IsPrimitiveRoot ζ N := by
  obtain ⟨hprim, _⟩ := weilPairing_on_basis E N 1
  refine ⟨⟨_, mem_divisionField_of_pow_eq_one E N hprim.pow_eq_one⟩, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by apply Subtype.ext; push_cast; exact hprim.pow_eq_one, fun l hl ↦ ?_⟩
  exact (hprim.pow_eq_one_iff_dvd l).mp (congrArg Subtype.val hl)

/-- For `τ ∈ Gal(ℚ(E[N])/ℚ)` and `ζ ∈ E.divisionField N` with `ζ ^ N = 1`,
`τ ζ = ζ ^ det(overline{ρ}_{E,N}(τ))`. -/
theorem galRepDivisionField_det_pow (N : ℕ) [NeZero N]
    (τ : Gal(E.divisionField N/ℚ)) {ζ : E.divisionField N} (hζ : ζ ^ N = 1) :
    τ ζ = ζ ^ ((galRepDivisionField E N τ).det : ZMod N).val := by
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
  apply Subtype.ext
  have hcoe : ((AlgEquiv.restrictNormalHom (E.divisionField N) σ ζ :
      E.divisionField N) : SeparableClosure ℚ) = σ (ζ : SeparableClosure ℚ) :=
    AlgEquiv.restrictNormal_commutes σ (E.divisionField N) ζ
  have hdet : galRepDivisionField E N (AlgEquiv.restrictNormalHom (E.divisionField N) σ) =
      galRepMod E N σ :=
    DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σ
  rw [hcoe, hdet]
  have hζ' : (ζ : SeparableClosure ℚ) ^ N = 1 := by exact_mod_cast hζ
  simpa using galRepMod_det_pow E N σ hζ'

end GaloisRepresentations

/-! ### 3. Serre Signature, Quadratic Discriminant, and Serre Subgroup -/

section SerreCondition

private lemma mulVec_ne_zero_of_ne_zero (γ : GL (Fin 2) (ZMod 2)) {v : Fin 2 → ZMod 2}
    (hv : v ≠ 0) : Matrix.mulVec γ.1 v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg (Matrix.mulVec (γ⁻¹).1) h
  rwa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1

/-- Permutation of the three nonzero elements of `𝔽₂²` induced by `γ ∈ GL₂(𝔽₂)`. -/
def nonzeroVecPerm (γ : GL (Fin 2) (ZMod 2)) :
    Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun v := ⟨Matrix.mulVec γ.1 v.1, mulVec_ne_zero_of_ne_zero γ v.2⟩
  invFun v := ⟨Matrix.mulVec (γ⁻¹).1 v.1, mulVec_ne_zero_of_ne_zero γ⁻¹ v.2⟩
  left_inv v := Subtype.ext <| by
    change Matrix.mulVec (γ⁻¹).1 (Matrix.mulVec γ.1 v.1) = v.1
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  right_inv v := Subtype.ext <| by
    change Matrix.mulVec γ.1 (Matrix.mulVec (γ⁻¹).1 v.1) = v.1
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]

@[simp]
theorem nonzeroVecPerm_apply_coe (γ : GL (Fin 2) (ZMod 2)) (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    (nonzeroVecPerm γ v : Fin 2 → ZMod 2) = Matrix.mulVec γ.1 v.1 := by rfl

/-- The sign of the permutation of nonzero elements of `𝔽₂²` induced by `γ ∈ GL₂(𝔽₂)`. -/
def sgnGL2F2 : GL (Fin 2) (ZMod 2) →* ℤˣ :=
  Equiv.Perm.sign.comp
    { toFun := nonzeroVecPerm
      map_one' := by ext v i; simp
      map_mul' _ _ := by ext v i; simp [Matrix.mulVec_mulVec] }

theorem sgnGL2F2_apply (γ : GL (Fin 2) (ZMod 2)) :
    sgnGL2F2 γ = Equiv.Perm.sign (nonzeroVecPerm γ) := by rfl

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private theorem exists_squarefree_root_of_Δ :
    ∃ (d : ℤ) (c : ℚ) (r : SeparableClosure ℚ),
      Squarefree d ∧ c ≠ 0 ∧ E.Δ = (d : ℚ) * c ^ 2 ∧
        r ^ 2 = algebraMap ℤ (SeparableClosure ℚ) d := by
  have hΔ : E.Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff E).mp inferInstance).ne_zero
  obtain ⟨d, c, hsf, hc, hdc⟩ := Rat.exists_squarefree_int_mul_sq hΔ
  have hd0 : d ≠ 0 := fun hd ↦ hΔ (by rw [hdc, hd, Int.cast_zero, zero_mul])
  let a : SeparableClosure ℚ := algebraMap ℤ (SeparableClosure ℚ) d
  have ha0 : a ≠ 0 := by
    dsimp [a]
    rw [IsScalarTower.algebraMap_apply ℤ ℚ (SeparableClosure ℚ), eq_intCast]
    exact (map_ne_zero _).mpr (Int.cast_ne_zero.mpr hd0)
  let P : Polynomial (SeparableClosure ℚ) := Polynomial.X ^ 2 - Polynomial.C a
  have hPdeg : P.degree ≠ 0 := by rw [Polynomial.degree_X_pow_sub_C (by norm_num) a]; decide
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root P hPdeg
    (Polynomial.separable_X_pow_sub_C a (by norm_num) ha0)
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact ⟨d, c, r, hsf, hc, hdc, hr⟩

private def sfRadicand : ℤ := Classical.choose (exists_squarefree_root_of_Δ E)

private def sfFactor : ℚ := Classical.choose (Classical.choose_spec (exists_squarefree_root_of_Δ E))

private def sfRoot : SeparableClosure ℚ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_squarefree_root_of_Δ E)))

private theorem sf_spec :
    Squarefree (sfRadicand E) ∧ sfFactor E ≠ 0 ∧
      E.Δ = (sfRadicand E : ℚ) * (sfFactor E) ^ 2 ∧
      (sfRoot E) ^ 2 = algebraMap ℤ (SeparableClosure ℚ) (sfRadicand E) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_squarefree_root_of_Δ E)))

/-- Chosen square root `√Δ` in `SeparableClosure ℚ`. -/
def sqrtΔ : SeparableClosure ℚ := algebraMap ℚ (SeparableClosure ℚ) (sfFactor E) * sfRoot E

theorem sqrtΔ_sq : (sqrtΔ E) ^ 2 = algebraMap ℚ (SeparableClosure ℚ) E.Δ := by
  obtain ⟨_, _, hΔ, hr⟩ := sf_spec E
  rw [sqrtΔ, mul_pow, hr, hΔ, map_mul, map_pow,
    IsScalarTower.algebraMap_apply ℤ ℚ (SeparableClosure ℚ)]
  simp only [eq_intCast]; ring

theorem sqrtΔ_ne_zero : sqrtΔ E ≠ 0 := by
  intro h0
  have hΔ : E.Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff E).mp inferInstance).ne_zero
  have hsq : (sqrtΔ E) ^ 2 = 0 := by rw [h0]; norm_num
  rw [sqrtΔ_sq, map_eq_zero] at hsq
  exact hΔ hsq

/-- The quadratic (or rational) subfield `ℚ(√Δ)` inside `SeparableClosure ℚ`. -/
def quadField : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.adjoin ℚ {sqrtΔ E}

theorem quadField_def : quadField E = IntermediateField.adjoin ℚ {sqrtΔ E} := by rfl

theorem sqrtΔ_mem_quadField : sqrtΔ E ∈ quadField E := by
  rw [quadField_def]; exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

private theorem quadField_eq_adjoin_sfRoot :
    quadField E = IntermediateField.adjoin ℚ {sfRoot E} := by
  obtain ⟨_, hc, _, _⟩ := sf_spec E
  apply le_antisymm
  · rw [quadField, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    rw [sqrtΔ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    have hsf : sfRoot E = algebraMap ℚ (SeparableClosure ℚ) (sfFactor E)⁻¹ * sqrtΔ E := by
      rw [sqrtΔ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hsf]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))

instance instNumberFieldQuadField : NumberField (quadField E) :=
  have hxint : IsIntegral ℚ (sqrtΔ E) := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [sqrtΔ_sq]; exact isIntegral_algebraMap)
  { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hxint }

/-- The discriminant `D` of the number field `ℚ(√Δ)`. -/
def quadDiscr : ℤ := NumberField.discr (quadField E)

theorem quadDiscr_def : quadDiscr E = NumberField.discr (quadField E) := by rfl

private theorem quadDiscr_eq_fundamentalDiscriminant :
    quadDiscr E = Multiquadratic.fundamentalDiscriminant (sfRadicand E) := by
  obtain ⟨hsf, hc, hΔ, hr⟩ := sf_spec E
  by_cases hsq : IsSquare E.Δ
  · have hsq_d : IsSquare ((sfRadicand E : ℤ) : ℚ) := by rwa [hΔ, isSquare_mul_sq_iff hc] at hsq
    have hd1 : sfRadicand E = 1 :=
      by_contra fun hne ↦ not_isSquare_intCast_of_squarefree_of_ne_one hsf hne hsq_d
    have hr1 : sfRoot E = 1 ∨ sfRoot E = -1 :=
      sq_eq_one_iff.mp (by simpa [hd1] using hr)
    have hbot : quadField E = ⊥ := by
      rw [quadField_eq_adjoin_sfRoot]
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) bot_le
      rintro _ rfl
      rcases hr1 with h | h <;> simp [h, one_mem]
    have hdiscr : NumberField.discr (quadField E) = 1 := by
      have e : (quadField E) ≃ₐ[ℚ] ℚ :=
        (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ (SeparableClosure ℚ))
      rw [NumberField.discr_eq_discr_of_algEquiv (quadField E) e, Rat.numberField_discr]
    rw [quadDiscr, hdiscr, hd1, Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one rfl]
  · have hnsq_d : ¬ IsSquare ((sfRadicand E : ℤ) : ℚ) := by rwa [hΔ, isSquare_mul_sq_iff hc] at hsq
    have hxint : IsIntegral ℚ (sfRoot E) := IsIntegral.of_pow (n := 2) (by norm_num) (by
      rw [hr, IsScalarTower.algebraMap_apply ℤ ℚ (SeparableClosure ℚ)]; exact isIntegral_algebraMap)
    let : NumberField (IntermediateField.adjoin ℚ {sfRoot E}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hxint }
    have e : (quadField E) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {sfRoot E}) :=
      IntermediateField.equivOfEq (quadField_eq_adjoin_sfRoot E)
    have hdiscr := Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant hsf hr hnsq_d
    rw [quadDiscr, NumberField.discr_eq_discr_of_algEquiv (quadField E) e]
    convert hdiscr

theorem quadDiscr_eq_fundamentalDiscriminant_of_Δ_eq {d : ℤ} {c : ℚ}
    (hsf : Squarefree d) (hc : c ≠ 0) (hΔ : E.Δ = (d : ℚ) * c ^ 2) :
    quadDiscr E = Multiquadratic.fundamentalDiscriminant d := by
  obtain ⟨hsf₀, _, hΔ₀, _⟩ := sf_spec E
  let r : ℚ := c⁻¹ * sfFactor E
  have hdc : (sfRadicand E : ℚ) * r ^ 2 = (d : ℚ) := by
    have h1 : (d : ℚ) * c ^ 2 = (sfRadicand E : ℚ) * (sfFactor E) ^ 2 := hΔ.symm.trans hΔ₀
    dsimp [r]; field_simp [hc] at h1 ⊢; linear_combination -h1
  have hnum_div : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hZ : sfRadicand E * r.num ^ 2 = d * (r.den : ℤ) ^ 2 := by
    have hq : ((sfRadicand E * r.num ^ 2 : ℤ) : ℚ) = ((d * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
      rw [hnum_div] at hdc
      push_cast
      field_simp [hdenQ] at hdc
      linear_combination hdc
    exact Int.cast_injective hq
  have hnat : (sfRadicand E).natAbs * r.num.natAbs ^ 2 = d.natAbs * r.den ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hZ
  have hnum_dvd : r.num.natAbs ^ 2 ∣ d.natAbs :=
    (r.reduced.pow 2 2).dvd_of_dvd_mul_right ⟨(sfRadicand E).natAbs, by linear_combination -hnat⟩
  have hden_dvd : r.den ^ 2 ∣ (sfRadicand E).natAbs :=
    (r.reduced.symm.pow 2 2).dvd_of_dvd_mul_right ⟨d.natAbs, by linear_combination hnat⟩
  have hnum_u : IsUnit (r.num.natAbs : ℤ) := hsf (r.num.natAbs : ℤ) <| by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) ∣ d := Int.ofNat_dvd_left.mpr hnum_dvd
    rwa [Nat.cast_pow, sq] at h1
  have hden_u : IsUnit (r.den : ℤ) := hsf₀ (r.den : ℤ) <| by
    have h1 : ((r.den ^ 2 : ℕ) : ℤ) ∣ sfRadicand E := Int.ofNat_dvd_left.mpr hden_dvd
    rwa [Nat.cast_pow, sq] at h1
  have hnum_abs : r.num.natAbs = 1 := by
    rcases Int.isUnit_iff.mp hnum_u with h | h <;> omega
  have hnum_sq : r.num ^ 2 = 1 := by
    rw [← Int.natAbs_sq r.num, hnum_abs]; norm_num
  have hden_sq : (r.den : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hden_u with h | h <;> simp [h]
  rw [hnum_sq, hden_sq, mul_one, mul_one] at hZ
  rw [quadDiscr_eq_fundamentalDiscriminant, hZ]

theorem isFundamentalDiscr_quadDiscr : Int.IsFundamentalDiscr (quadDiscr E) := by
  rw [quadDiscr_eq_fundamentalDiscriminant]
  exact Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant (sf_spec E).1

theorem quadDiscr_ne_zero : quadDiscr E ≠ 0 := by
  rw [quadDiscr]; exact NumberField.discr_ne_zero (quadField E)

instance instNeZeroQuadDiscrNatAbs : NeZero (quadDiscr E).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (quadDiscr_ne_zero E)⟩

theorem quadDiscr_mod_four : quadDiscr E % 4 = 0 ∨ quadDiscr E % 4 = 1 := by
  rw [quadDiscr_eq_fundamentalDiscriminant, Multiquadratic.fundamentalDiscriminant_def]
  split_ifs with h
  · right; exact h
  · left; omega

theorem exists_rat_mul_sqrtΔ_sq_eq_quadDiscr :
    ∃ q : ℚ, q ≠ 0 ∧
      (algebraMap ℚ (SeparableClosure ℚ) q * sqrtΔ E) ^ 2 =
        ((quadDiscr E : ℚ) : SeparableClosure ℚ) := by
  obtain ⟨_, hc, hΔ, hr⟩ := sf_spec E
  rw [quadDiscr_eq_fundamentalDiscriminant, Multiquadratic.fundamentalDiscriminant_def]
  split_ifs with hmod
  · refine ⟨(sfFactor E)⁻¹, inv_ne_zero hc, ?_⟩
    rw [sqrtΔ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, hr,
      IsScalarTower.algebraMap_apply ℤ ℚ (SeparableClosure ℚ)]
    simp [eq_intCast]
  · refine ⟨2 * (sfFactor E)⁻¹, mul_ne_zero (by norm_num) (inv_ne_zero hc), ?_⟩
    have hsf : algebraMap ℚ (SeparableClosure ℚ) (2 * (sfFactor E)⁻¹) * sqrtΔ E = 2 * sfRoot E := by
      rw [sqrtΔ, ← mul_assoc, ← map_mul]
      have : (2 * (sfFactor E)⁻¹) * sfFactor E = 2 := by field_simp [hc]
      rw [this, map_ofNat]
    rw [hsf, mul_pow, hr, IsScalarTower.algebraMap_apply ℤ ℚ (SeparableClosure ℚ)]
    simp only [eq_intCast, eq_ratCast, Int.cast_mul, Int.cast_ofNat, Rat.cast_mul,
      Rat.cast_intCast, Rat.cast_ofNat]
    ring

/-- The primitive quadratic Dirichlet character modulo `D` associated to `ℚ(√Δ)`. -/
def serreChar : DirichletCharacter ℤ (quadDiscr E).natAbs :=
  Multiquadratic.fundamentalDiscriminantChar (quadDiscr E) (isFundamentalDiscr_quadDiscr E)

theorem serreChar_def :
    serreChar E =
      Multiquadratic.fundamentalDiscriminantChar (quadDiscr E)
        (isFundamentalDiscr_quadDiscr E) := by
  rfl

theorem isPrimitive_serreChar : (serreChar E).IsPrimitive :=
  Multiquadratic.isPrimitive_fundamentalDiscriminantChar (isFundamentalDiscr_quadDiscr E)

private lemma intUnits_mul_eq_one_iff (a b : ℤˣ) : a * b = 1 ↔ (a : ℤ) = (b : ℤ) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

/-- The sign character `M ↦ χ(det(M mod D)) * sgn(M mod 2)` on `GL₂(ℤ/Nℤ)`. -/
def serreModChar {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N) :
    GL (Fin 2) (ZMod N) →* ℤˣ where
  toFun M :=
    (serreChar E).toUnitHom
        (Matrix.GeneralLinearGroup.map (ZMod.castHom hD (ZMod (quadDiscr E).natAbs)) M).det *
      sgnGL2F2 (Matrix.GeneralLinearGroup.map (ZMod.castHom h2 (ZMod 2)) M)
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul]; rw [mul_mul_mul_comm]

theorem serreModChar_apply {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N)
    (M : GL (Fin 2) (ZMod N)) :
    serreModChar E hD h2 M =
      (serreChar E).toUnitHom
          (Matrix.GeneralLinearGroup.map (ZMod.castHom hD (ZMod (quadDiscr E).natAbs)) M).det *
        sgnGL2F2 (Matrix.GeneralLinearGroup.map (ZMod.castHom h2 (ZMod 2)) M) := by rfl

/-- The index-`2` subgroup of `GL₂(ℤ/Nℤ)` where `χ(det(M mod D)) = sgn(M mod 2)`. -/
def serreSubgroupMod {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N) :
    Subgroup (GL (Fin 2) (ZMod N)) := (serreModChar E hD h2).ker

theorem serreSubgroupMod_def {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N) :
    serreSubgroupMod E hD h2 = (serreModChar E hD h2).ker := by rfl

theorem mem_serreSubgroupMod_iff {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N)
    (M : GL (Fin 2) (ZMod N)) :
    M ∈ serreSubgroupMod E hD h2 ↔
      serreChar E
          ((Matrix.GeneralLinearGroup.map (ZMod.castHom hD (ZMod (quadDiscr E).natAbs)) M).det :
            ZMod (quadDiscr E).natAbs) =
        (sgnGL2F2 (Matrix.GeneralLinearGroup.map (ZMod.castHom h2 (ZMod 2)) M) : ℤ) := by
  rw [serreSubgroupMod, MonoidHom.mem_ker, serreModChar, MonoidHom.coe_mk, OneHom.coe_mk,
    intUnits_mul_eq_one_iff, MulChar.coe_toUnitHom]

/-- The adelic Serre character `M ↦ χ(det(M mod D)) * sgn(M mod 2)` on `GL₂(ℤ̂)`. -/
def serreAdelicChar : GL (Fin 2) (Additive zHat.{0}) →* ℤˣ where
  toFun M :=
    (serreChar E).toUnitHom
        (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M).det *
      sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M)
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul]; rw [mul_mul_mul_comm]

theorem serreAdelicChar_apply (M : GL (Fin 2) (Additive zHat.{0})) :
    serreAdelicChar E M =
      (serreChar E).toUnitHom
          (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M).det *
        sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M) := by rfl

/-- The Serre subgroup `G_E ⊆ GL₂(ℤ̂)` defined in Proposition 4.2 (`serrecond`). -/
def serreSubgroup : Subgroup (GL (Fin 2) (Additive zHat.{0})) := (serreAdelicChar E).ker

theorem serreSubgroup_def : serreSubgroup E = (serreAdelicChar E).ker := by rfl

theorem mem_serreSubgroup_iff (M : GL (Fin 2) (Additive zHat.{0})) :
    M ∈ serreSubgroup E ↔
      serreChar E
          ((Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M).det :
            ZMod (quadDiscr E).natAbs) =
        (sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M) : ℤ) := by
  rw [serreSubgroup, MonoidHom.mem_ker, serreAdelicChar, MonoidHom.coe_mk, OneHom.coe_mk,
    intUnits_mul_eq_one_iff, MulChar.coe_toUnitHom]

/-- An elliptic curve `E/ℚ` is a Serre curve if `ρ_E(G_ℚ) = G_E`. -/
def IsSerreCurve : Prop := (galRepAdelic E).range = serreSubgroup E

theorem isSerreCurve_def : IsSerreCurve E ↔ (galRepAdelic E).range = serreSubgroup E := by
  exact Iff.rfl

end SerreCondition

/-! ### 4. Local Densities, Constants, and Conjecture 1 -/

section ConstantsAndConjecture

/-- The local density `1 - ℓ / ((ℓ - 1)² (ℓ + 1))` from Lemma 3.1. -/
def localDensity (ℓ : ℕ) : ℝ := 1 - (ℓ : ℝ) / (((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1))

theorem localDensity_def (ℓ : ℕ) :
    localDensity ℓ = 1 - (ℓ : ℝ) / (((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1)) := by rfl

/-- The finite-set product `δ_S = ∏_{ℓ ∈ S} (1 - ℓ / ((ℓ - 1)² (ℓ + 1)))`. -/
def deltaFinset (S : Finset ℕ) : ℝ := ∏ ℓ ∈ S, localDensity ℓ

theorem deltaFinset_def (S : Finset ℕ) : deltaFinset S = ∏ ℓ ∈ S, localDensity ℓ := by rfl

/-- The Arala constant `C = ∏_{ℓ prime} (1 - ℓ / ((ℓ - 1)² (ℓ + 1)))`. -/
def aralaConstant : ℝ := ∏' ℓ : Nat.Primes, localDensity (ℓ : ℕ)

theorem aralaConstant_def : aralaConstant = ∏' ℓ : Nat.Primes, localDensity (ℓ : ℕ) := by rfl

/-- The entanglement correction factor for discriminant `D`. -/
def entanglementFactor (D : ℤ) : ℝ :=
  if D % 4 = 0 then 1
  else 1 + ∏ ℓ ∈ D.natAbs.primeFactors,
    (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1)

theorem entanglementFactor_def (D : ℤ) :
    entanglementFactor D =
      if D % 4 = 0 then 1
      else 1 + ∏ ℓ ∈ D.natAbs.primeFactors,
        (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1) := by rfl

/-- The conjectural density for a Serre curve `E/ℚ` from Conjecture 1 (`conj`). -/
def conjecturalDensity (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℝ :=
  entanglementFactor (quadDiscr E) * aralaConstant

theorem conjecturalDensity_def (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    conjecturalDensity E = entanglementFactor (quadDiscr E) * aralaConstant := by rfl

/-- Conjecture 1 (`main.tex:344-352, 624-633`) for a Serre curve `E/ℚ`. -/
def AralaConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  IsSerreCurve E → NumberField.Set.HasNaturalDensity (coprimePrimeSet E) (conjecturalDensity E)

theorem aralaConjecture_def (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    AralaConjecture E ↔
      (IsSerreCurve E →
        NumberField.Set.HasNaturalDensity (coprimePrimeSet E) (conjecturalDensity E)) := Iff.rfl

end ConstantsAndConjecture

end

end

end Papers.arxiv_2111_02562
