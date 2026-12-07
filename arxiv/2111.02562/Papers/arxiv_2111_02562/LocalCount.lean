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

public import Papers.arxiv_2111_02562.Defs
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Reciprocal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The Local Count for `arXiv:2111.02562`

This module formalizes Section 3 (*The local count*) of Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`),
along with the reusable general-`N` Chebotarev-to-`GL₂(ℤ/Nℤ)` density bridge and a concrete
non-vacuity witness:

1. **Eigenvalue-one criterion (`Proposition \ref{fprop}`)**: `ℓ ∣ #E(𝔽_p)` if and only if
   `overline{ρ}_{E,ℓ}(σ_Q)` has `1` as an eigenvalue (`ell_dvd_cardModP_iff_eigenvalue_one`).
2. **Determinant criterion (`Proposition \ref{fprop2}`)**: the general-`N` Frobenius determinant
   identity `det(overline{ρ}_{E,N}(σ_Q)) = p mod N` (`galRepDivisionField_det_arithFrobAt`), and
   its prime specialization `ℓ ∣ p - 1 ↔ det(overline{ρ}_{E,ℓ}(σ_Q)) = 1`
   (`ell_dvd_sub_one_iff_det_eq_one`).
3. **General-`N` Chebotarev bridge**: `frobeniusGLSet`, `hasNaturalDensity_frobeniusGLSet`, and
   its `(galRepMod E N).range` and surjective specializations, plus finiteness of the symmetric
   difference between `localCoprimePrimeSet E ℓ` and `frobeniusGLSet E ℓ (¬ IsBadGL2Mod ·)`.
4. **Bad-matrix count in `GL₂(𝔽_ℓ)` and `Lemma \ref{local}`**: classification up to conjugation
   by the transvection `T = ![![1, 1], ![0, 1]]`, stabilizer and conjugacy-class cardinalities
   (`1 + (ℓ² - 1) = ℓ²`), and `hasNaturalDensity_localCoprimePrimeSet`.
5. **Non-vacuity witness**: `localWitness368b1` (`y² = x³ - x - 1`), proving surjectivity of
   `galRepMod localWitness368b1 2` and `HasNaturalDensity (localCoprimePrimeSet _ 2) (1 / 3)`.
-/

namespace Papers.arxiv_2111_02562

open TauCeti IsDedekindDomain NumberField
open scoped WeierstrassCurve Papers.arxiv_2111_02562

public section

noncomputable section

local instance instNumberFieldDivisionField (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] : NumberField (E.divisionField N) :=
  NumberField.of_module_finite ℚ (E.divisionField N)

private lemma mem_torsionBy_congr {F : Type*} [Field F] (W : WeierstrassCurve F)
    (d₁ d₂ : DecidableEq F) (N : ℤ) (P : W.toAffine.Point) :
    @Membership.mem _ _ _ (@AddSubgroup.torsionBy W.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ W.toAffine d₁) N) P ↔
    @Membership.mem _ _ _ (@AddSubgroup.torsionBy W.toAffine.Point
      (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ W.toAffine d₂) N) P := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-! ### 1. Eigenvalue One and `Proposition \ref{fprop}` -/

section FrobeniusEigenvalue

/-- A matrix `M ∈ GL₂(ℤ/Nℤ)` has `1` as an eigenvalue if there exists a nonzero vector
`u : Fin 2 → ZMod N` fixed by `M`. -/
def hasEigenvalueOne {N : ℕ} (M : GL (Fin 2) (ZMod N)) : Prop :=
  ∃ u : Fin 2 → ZMod N, u ≠ 0 ∧ Matrix.mulVec M.1 u = u

theorem hasEigenvalueOne_def {N : ℕ} (M : GL (Fin 2) (ZMod N)) :
    hasEigenvalueOne M ↔ ∃ u : Fin 2 → ZMod N, u ≠ 0 ∧ Matrix.mulVec M.1 u = u := by
  exact Iff.rfl

theorem hasEigenvalueOne_conj {N : ℕ} (g M : GL (Fin 2) (ZMod N)) :
    hasEigenvalueOne (g * M * g⁻¹) ↔ hasEigenvalueOne M := by
  have key : ∀ a b : GL (Fin 2) (ZMod N),
      hasEigenvalueOne b → hasEigenvalueOne (a * b * a⁻¹) := by
    intro a b ⟨u, hu0, hu⟩
    refine ⟨Matrix.mulVec a.1 u, fun h ↦ hu0 ?_, ?_⟩
    · have h1 := congrArg (Matrix.mulVec (a⁻¹).1) h
      rwa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    · have hab : (a * b * a⁻¹ : GL (Fin 2) (ZMod N)) * a = a * b := by simp [mul_assoc]
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, hab,
        Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hu]
  refine ⟨fun h ↦ ?_, key g M⟩
  have h' := key g⁻¹ (g * M * g⁻¹) h
  simpa [mul_assoc] using h'

theorem hasEigenvalueOne_iff_det_sub_one_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    (M : GL (Fin 2) (ZMod ℓ)) :
    hasEigenvalueOne M ↔ ((M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) - 1).det = 0 := by
  rw [hasEigenvalueOne_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

private theorem hasEigenvalueOne_galRepMod_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {N : ℕ} [NeZero N] (σ : AbsoluteGaloisGroup ℚ) :
    hasEigenvalueOne (galRepMod E N σ) ↔
      ∃ P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ),
        P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map σ.toAlgHom P.1 = P.1 := by
  let b := torsionBasis E N
  let T := torsionActionLinearEquiv E N σ
  have hrepr : ∀ P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (N : ℤ),
      ⇑(b.repr (T P)) = Matrix.mulVec (galRepMod E N σ).1 ⇑(b.repr P) := fun P ↦ by
    rw [galRepMod_eq_toGL E N σ, Module.Basis.coe_toGL]
    exact (LinearMap.toMatrix_mulVec_repr b b (T : _ →ₗ[ZMod N] _) P).symm
  constructor
  · rintro ⟨u, hu0, hu⟩
    let P := b.repr.symm (Finsupp.equivFunOnFinite.symm u)
    have hPu : (b.repr P : Fin 2 → ZMod N) = u := by simp [P]
    refine ⟨P, fun h0 ↦ hu0 ?_, ?_⟩
    · rw [← hPu, h0, map_zero]; rfl
    · have hTP : T P = P := b.repr.injective <| by
        ext i
        have hi := congrFun (hrepr P) i
        rw [hPu] at hi
        exact (hi.trans (congrFun hu i)).trans (congrFun hPu i).symm
      have hTP' := congrArg (fun x : AddSubgroup.torsionBy _ (N : ℤ) ↦
        (x : (E⁄(SeparableClosure ℚ)).toAffine.Point)) hTP
      rwa [torsionActionLinearEquiv_apply_coe] at hTP'
  · rintro ⟨P, hP0, hP⟩
    refine ⟨b.repr P, fun h0 ↦ hP0 (b.repr.injective <| by ext i; simp [congrFun h0 i]), ?_⟩
    have hTP : T P = P := Subtype.ext ((torsionActionLinearEquiv_apply_coe E N σ P).trans hP)
    simpa [hrepr] using congrArg (fun x ↦ (b.repr x : Fin 2 → ZMod N)) hTP

private theorem hasEigenvalueOne_galRepDivisionField_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {N : ℕ} [NeZero N] (σ : Gal(E.divisionField N/ℚ)) :
    hasEigenvalueOne (galRepDivisionField E N σ) ↔
      ∃ P : AddSubgroup.torsionBy (E⁄(E.divisionField N)).toAffine.Point (N : ℤ),
        P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map σ.toAlgHom P.1 = P.1 := by
  let L := E.divisionField N
  obtain ⟨σtilde, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) σ
  have hcomp : galRepDivisionField E N (AlgEquiv.restrictNormalHom L σtilde) =
      galRepMod E N σtilde :=
    DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σtilde
  rw [hcomp, hasEigenvalueOne_galRepMod_iff]
  have halg : σtilde.toAlgHom.comp L.val =
      L.val.comp (AlgEquiv.restrictNormalHom L σtilde).toAlgHom :=
    AlgHom.ext fun x ↦ (AlgEquiv.restrictNormalHom_apply L σtilde x).symm
  constructor
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨Q, hQ⟩ := WeierstrassCurve.divisionField_le_iff_forall_exists_map_eq.1 le_rfl P.1
      ((mem_torsionBy_congr (E⁄(SeparableClosure ℚ)) _ _ (N : ℤ) P.1).mp P.2)
    have hQ' : WeierstrassCurve.Affine.Point.map L.val Q = P.1 := hQ
    have hQtor : (N : ℤ) • Q = 0 :=
      WeierstrassCurve.Affine.Point.map_injective (W' := E) L.val
        (by rw [map_zsmul, hQ', map_zero]; exact P.2)
    refine ⟨⟨Q, hQtor⟩, fun h0 ↦ hP0 <| Subtype.ext ?_, ?_⟩
    · rw [← hQ', show Q = 0 from congrArg Subtype.val h0, map_zero]; rfl
    · apply WeierstrassCurve.Affine.Point.map_injective (W' := E) L.val
      change WeierstrassCurve.Affine.Point.map L.val _ = WeierstrassCurve.Affine.Point.map L.val Q
      rw [WeierstrassCurve.Affine.Point.map_map, ← halg,
        ← WeierstrassCurve.Affine.Point.map_map, hQ', hP]
  · rintro ⟨Q, hQ0, hQ⟩
    let P₁ := WeierstrassCurve.Affine.Point.map (W' := E) L.val Q.1
    refine ⟨⟨P₁, by change (N : ℤ) • P₁ = 0; rw [← map_zsmul, show (N : ℤ) • Q.1 = 0 from Q.2,
      map_zero]⟩, fun h0 ↦ hQ0 <| Subtype.ext <|
      WeierstrassCurve.Affine.Point.map_injective (W' := E) L.val ?_, ?_⟩
    · exact (congrArg Subtype.val h0).trans (map_zero _).symm
    · change WeierstrassCurve.Affine.Point.map σtilde.toAlgHom P₁ = P₁
      rw [WeierstrassCurve.Affine.Point.map_map, halg,
        ← WeierstrassCurve.Affine.Point.map_map, hQ]

private theorem isArithFrobAt_valuation_sub_pow_lt_one {L : Type*} [Field L] [NumberField L]
    {p : ℕ} (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {σ : Gal(L/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    let w : HeightOneSpectrum (𝓞 L) :=
      ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ p) < 1 := by
  intro w x hx
  have hcard : Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) = p := by
    rw [← Q.over_def v.asIdeal, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hv]
  have hfrob : ∀ a : 𝓞 L, σ • a - a ^ p ∈ Q := by
    intro a
    have h := hσ a
    rwa [hcard, MulSemiringAction.toAlgHom_apply] at h
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  have hd_notMem : (d : 𝓞 L) ∉ Q := d.2
  have hdp_notMem : (d : 𝓞 L) ^ p ∉ Q :=
    fun h ↦ hd_notMem ((inferInstance : Q.IsPrime).mem_of_pow_mem p h)
  have hσd_notMem : σ • (d : 𝓞 L) ∉ Q := by
    intro h
    apply hdp_notMem
    have := Q.sub_mem h (hfrob (d : 𝓞 L))
    simpa only [sub_sub_cancel] using this
  have hmul_notMem : (σ • (d : 𝓞 L)) * (d : 𝓞 L) ^ p ∉ Q :=
    (inferInstance : Q.IsPrime).mul_notMem hσd_notMem hdp_notMem
  have hden_val : w.valuation L (algebraMap (𝓞 L) L ((σ • (d : 𝓞 L)) * (d : 𝓞 L) ^ p)) = 1 :=
    (w.valuation_eq_one_iff_notMem).mpr hmul_notMem
  have hnum_mem : (d : 𝓞 L) ^ p * (σ • n) - (σ • (d : 𝓞 L)) * n ^ p ∈ Q := by
    have h1 := Q.mul_mem_left ((d : 𝓞 L) ^ p) (hfrob n)
    have h2 := Q.mul_mem_right (n ^ p) (hfrob (d : 𝓞 L))
    have hsub := Q.sub_mem h1 h2
    convert hsub using 1
    ring
  have hnum_val : w.valuation L (algebraMap (𝓞 L) L
      ((d : 𝓞 L) ^ p * (σ • n) - (σ • (d : 𝓞 L)) * n ^ p)) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr hnum_mem
  have heq : algebraMap (𝓞 L) L ((σ • (d : 𝓞 L)) * (d : 𝓞 L) ^ p) * (σ x - x ^ p) =
      algebraMap (𝓞 L) L ((d : 𝓞 L) ^ p * (σ • n) - (σ • (d : 𝓞 L)) * n ^ p) := by
    have hxd : σ x * algebraMap (𝓞 L) L (σ • (d : 𝓞 L)) = algebraMap (𝓞 L) L (σ • n) := by
      have h' := congrArg σ hnd
      simp only [map_mul, algebraMap_smul_eq_apply] at h' ⊢
      exact h'
    have hxdp : x ^ p * (algebraMap (𝓞 L) L (d : 𝓞 L)) ^ p = (algebraMap (𝓞 L) L n) ^ p := by
      have h' := congrArg (· ^ p) hnd
      simp only [mul_pow] at h'
      exact h'
    simp only [map_mul, map_sub, map_pow]
    linear_combination (algebraMap (𝓞 L) L (d : 𝓞 L)) ^ p * hxd -
      algebraMap (𝓞 L) L (σ • (d : 𝓞 L)) * hxdp
  have hval := congrArg (w.valuation L) heq
  rw [map_mul, hden_val, one_mul] at hval
  rwa [hval]

private lemma integralModel_congr {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {W₁ W₂ : WeierstrassCurve K} (h₁ : W₁.IsIntegral R)
    (h₂ : W₂.IsIntegral R) (h : W₁ = W₂) :
    @WeierstrassCurve.integralModel R _ K _ _ W₁ h₁ =
      @WeierstrassCurve.integralModel R _ K _ _ W₂ h₂ := by
  subst h
  exact congrArg _ (Subsingleton.elim _ _)

private lemma cast_baseChange_point_map {K : Type*} [Field K] [DecidableEq K]
    [Algebra ℚ K] {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) (f : K →ₐ[ℚ] K)
    (P : (W₁⁄K).toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
        (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange K) h)
        (WeierstrassCurve.Affine.Point.map f P) =
      WeierstrassCurve.Affine.Point.map f
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
          (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange K) h) P) := by
  subst h
  rfl

private lemma exists_fixed_torsion_congr {L : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    {W₁ W₂ : WeierstrassCurve ℚ}
    (e : (W₁⁄L).toAffine.Point ≃+ (W₂⁄L).toAffine.Point) (ℓ : ℕ) (f : L →ₐ[ℚ] L)
    (hf : ∀ P : (W₁⁄L).toAffine.Point,
      e (WeierstrassCurve.Affine.Point.map f P) = WeierstrassCurve.Affine.Point.map f (e P)) :
    (∃ P : AddSubgroup.torsionBy (W₂⁄L).toAffine.Point (ℓ : ℤ),
      P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map f P.1 = P.1) ↔
    (∃ P : AddSubgroup.torsionBy (W₁⁄L).toAffine.Point (ℓ : ℤ),
      P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map f P.1 = P.1) := by
  constructor <;> rintro ⟨P, hP0, hP⟩
  · refine ⟨⟨e.symm P.1, ?_⟩, fun h0 ↦ hP0 ?_, e.injective (by rw [hf, e.apply_symm_apply, hP])⟩
    · change (ℓ : ℤ) • e.symm P.1 = 0
      rw [← map_zsmul, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]
    · exact Subtype.ext (by simpa using congrArg Subtype.val h0)
  · refine ⟨⟨e P.1, ?_⟩, fun h0 ↦ hP0 ?_, by rw [← hf, hP]⟩
    · change (ℓ : ℤ) • e P.1 = 0
      rw [← map_zsmul, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]
    · apply Subtype.ext
      exact e.injective ((congrArg Subtype.val h0).trans (map_zero e).symm)

private theorem goodRed_exists_fixed_torsion_of_dvd {L : Type*} [Field L] [DecidableEq L]
    [NumberField L] [Algebra ℚ L] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (w : HeightOneSpectrum (𝓞 L)) (hℓ_notMem : (ℓ : 𝓞 L) ∉ w.asIdeal)
    (M : WeierstrassCurve ℚ)
    [WeierstrassCurve.IsIntegral (w.valuation L).valuationSubring (M⁄L)]
    [(WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).IsElliptic]
    (Cp : WeierstrassCurve (ZMod p)) [Cp.IsElliptic] (σ : L →ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ Fintype.card (ZMod p)) < 1)
    [Algebra (ZMod p) (IsLocalRing.ResidueField (w.valuation L).valuationSubring)]
    (hchar : CharP (IsLocalRing.ResidueField (w.valuation L).valuationSubring) p)
    (hC_red : (WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).map
        (IsLocalRing.residue (w.valuation L).valuationSubring) =
      Cp.baseChange (IsLocalRing.ResidueField (w.valuation L).valuationSubring))
    (hcard_M : Nat.card (AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ)) = ℓ ^ 2)
    (hdvd : ℓ ∣ Nat.card Cp.toAffine.Point) :
    ∃ P : AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ),
      P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map σ P.1 = P.1 := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hp : p.Prime := Fact.out
  let k := IsLocalRing.ResidueField (w.valuation L).valuationSubring
  let red := WeierstrassCurve.Affine.Point.reductionHom (w.valuation L) (W := (M⁄L).toAffine)
  let cast_e := AddEquiv.cast (M := fun V : WeierstrassCurve k ↦ V.toAffine.Point) hC_red
  let φ : AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ) →+
      AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ) :=
    { toFun P := ⟨cast_e (red P.1), by
        change (ℓ : ℤ) • cast_e (red P.1) = 0
        rw [← map_zsmul cast_e, ← map_zsmul red, show (ℓ : ℤ) • P.1 = 0 from P.2,
          map_zero, map_zero]⟩
      map_zero' := by ext; simp [red]
      map_add' _ _ := by ext; simp [red] }
  have hφ_inj : Function.Injective φ := fun P Q hPQ ↦ Subtype.ext <|
    WeierstrassCurve.Affine.Point.injOn_reductionHom_torsionBy w hℓ_notMem P.2 Q.2
      (cast_e.injective (congrArg Subtype.val hPQ))
  have hCp_self : Cp.baseChange (ZMod p) = Cp := by
    simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self]
  have hdvd' : ℓ ∣ Nat.card (Cp.baseChange (ZMod p)).toAffine.Point := by
    simpa [hCp_self] using hdvd
  have : Finite
      (WithZero {q : ZMod p × ZMod p // (Cp.baseChange (ZMod p)).toAffine.Nonsingular q.1 q.2}) :=
    inferInstanceAs (Finite
      (Option {q : ZMod p × ZMod p // (Cp.baseChange (ZMod p)).toAffine.Nonsingular q.1 q.2}))
  have : Finite (Cp.baseChange (ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (Cp.baseChange (ZMod p)).toAffine.nonsingularPointEquiv.symm
  let := Fintype.ofFinite (Cp.baseChange (ZMod p)).toAffine.Point
  rw [Nat.card_eq_fintype_card] at hdvd'
  obtain ⟨P₀, hP₀_ord⟩ := exists_prime_addOrderOf_dvd_card ℓ hdvd'
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦
    hℓ.ne_one (by rwa [h0, addOrderOf_zero, eq_comm] at hP₀_ord)
  have hP₀_tor : (ℓ : ℤ) • P₀ = 0 := by
    rw [natCast_zsmul, ← hP₀_ord, addOrderOf_nsmul_eq_zero]
  let bc := WeierstrassCurve.Affine.Point.baseChange (W' := Cp) (ZMod p) k
  let Qk : AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ) :=
    ⟨bc P₀, by
      change (ℓ : ℤ) • bc P₀ = 0
      rw [← map_zsmul bc, hP₀_tor, map_zero]⟩
  have hℓk_ne : ((ℓ : ℤ) : SeparableClosure k) ≠ 0 := by
    intro h0
    have h0' : (ℓ : k) = 0 := (algebraMap k (SeparableClosure k)).injective (by simpa using h0)
    rw [CharP.cast_eq_zero_iff k p ℓ] at h0'
    exact hpℓ ((hℓ.dvd_iff_eq hp.ne_one).mp h0').symm
  have hcard_k :
      Nat.card (AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ)) ≤ ℓ ^ 2 := by
    have hcard_sep := WeierstrassCurve.natCard_torsionBy
      (W := (Cp.baseChange k).baseChange (SeparableClosure k)) (n := (ℓ : ℤ)) hℓk_ne
    rw [Int.natAbs_natCast] at hcard_sep
    have hcard_sep' : Nat.card (AddSubgroup.torsionBy
        ((Cp.baseChange k).baseChange (SeparableClosure k)).toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
      rw [← hcard_sep]
      exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun x ↦
        mem_torsionBy_congr ((Cp.baseChange k)⁄(SeparableClosure k)) _ _ (ℓ : ℤ) x)
    have hfin_sep : Finite (AddSubgroup.torsionBy
        ((Cp.baseChange k).baseChange (SeparableClosure k)).toAffine.Point (ℓ : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_sep']; exact pow_ne_zero 2 hℓ.ne_zero)
    have hCk_self : (Cp.baseChange k).baseChange k = Cp.baseChange k := by
      simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self]
    let cast_k := AddEquiv.cast (M := fun V : WeierstrassCurve k ↦ V.toAffine.Point) hCk_self.symm
    let mp := WeierstrassCurve.Affine.Point.map (W' := Cp.baseChange k)
      (Algebra.ofId k (SeparableClosure k))
    let f_sep : AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ) →
        AddSubgroup.torsionBy
          ((Cp.baseChange k).baseChange (SeparableClosure k)).toAffine.Point (ℓ : ℤ) :=
      fun R ↦ ⟨mp (cast_k R.1), by
        change (ℓ : ℤ) • mp (cast_k R.1) = 0
        rw [← map_zsmul mp, ← map_zsmul cast_k, show (ℓ : ℤ) • R.1 = 0 from R.2,
          map_zero, map_zero]⟩
    have hf_inj : Function.Injective f_sep := fun _ _ hR ↦ Subtype.ext <|
      cast_k.injective <| WeierstrassCurve.Affine.Point.map_injective
        (W' := Cp.baseChange k) (Algebra.ofId k (SeparableClosure k)) (congrArg Subtype.val hR)
    exact (Nat.card_le_card_of_injective f_sep hf_inj).trans_eq hcard_sep'
  have hfin_M : Finite (AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_M]; exact pow_ne_zero 2 hℓ.ne_zero)
  have hfin_k : Finite (AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ)) := by
    have : (Cp.baseChange k).IsElliptic := inferInstance
    exact WeierstrassCurve.finite_torsionBy (Cp.baseChange k) (Int.natCast_ne_zero.mpr hℓ.ne_zero)
  let := Fintype.ofFinite (AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ))
  let := Fintype.ofFinite (AddSubgroup.torsionBy (Cp.baseChange k).toAffine.Point (ℓ : ℤ))
  have hφ_surj : Function.Surjective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, le_antisymm
      (Fintype.card_le_of_injective φ hφ_inj) ?_⟩ |>.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_M]
    exact hcard_k
  obtain ⟨P, hP_eq⟩ := hφ_surj Qk
  refine ⟨P, fun h0 ↦ hP₀_ne ?_, ?_⟩
  · have hQk0 : Qk = 0 := by rw [← hP_eq, h0, map_zero]
    have hbc : bc P₀ = 0 := congrArg Subtype.val hQk0
    exact (WeierstrassCurve.Affine.Point.map_injective (W' := Cp.baseChange (ZMod p))
      (Algebra.ofId (ZMod p) k)) (hbc.trans (map_zero _).symm)
  · have hcast_P : cast_e (red P.1) = Qk.1 := congrArg Subtype.val hP_eq
    have hfixed_Qk : WeierstrassCurve.Affine.Point.map
        (FiniteField.frobeniusAlgHom (ZMod p) k) Qk.1 = Qk.1 :=
      (WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange
        Cp Qk.1).mpr ⟨P₀, rfl⟩
    have hred_σ : red (WeierstrassCurve.Affine.Point.map σ P.1) = red P.1 := by
      apply cast_e.injective
      rw [WeierstrassCurve.Affine.Point.cast_reductionHom_map_eq_map_frobeniusAlgHom
        (w.valuation L) hC_red hτ P.1, hcast_P, hfixed_Qk]
    have hσP_tor : WeierstrassCurve.Affine.Point.map σ P.1 ∈
        AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ) := by
      change (ℓ : ℤ) • WeierstrassCurve.Affine.Point.map σ P.1 = 0
      rw [← map_zsmul, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]
    exact WeierstrassCurve.Affine.Point.injOn_reductionHom_torsionBy w hℓ_notMem hσP_tor P.2 hred_σ

private theorem goodRed_dvd_of_exists_fixed_torsion {L : Type*} [Field L] [DecidableEq L]
    [NumberField L] [Algebra ℚ L] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (w : HeightOneSpectrum (𝓞 L)) (hℓ_notMem : (ℓ : 𝓞 L) ∉ w.asIdeal)
    (M : WeierstrassCurve ℚ)
    [WeierstrassCurve.IsIntegral (w.valuation L).valuationSubring (M⁄L)]
    [(WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).IsElliptic]
    (Cp : WeierstrassCurve (ZMod p)) (σ : L →ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ Fintype.card (ZMod p)) < 1)
    [Algebra (ZMod p) (IsLocalRing.ResidueField (w.valuation L).valuationSubring)]
    (hC_red : (WeierstrassCurve.integralModel (w.valuation L).valuationSubring (M⁄L)).map
        (IsLocalRing.residue (w.valuation L).valuationSubring) =
      Cp.baseChange (IsLocalRing.ResidueField (w.valuation L).valuationSubring))
    (P : AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ)) (hP0 : P ≠ 0)
    (hP : WeierstrassCurve.Affine.Point.map σ P.1 = P.1) :
    ℓ ∣ Nat.card Cp.toAffine.Point := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let k := IsLocalRing.ResidueField (w.valuation L).valuationSubring
  let red := WeierstrassCurve.Affine.Point.reductionHom (w.valuation L) (W := (M⁄L).toAffine)
  let cast_e := AddEquiv.cast (M := fun V : WeierstrassCurve k ↦ V.toAffine.Point) hC_red
  have hred_ne : red P.1 ≠ 0 := fun h0 ↦ hP0 <| Subtype.ext <|
    WeierstrassCurve.Affine.Point.injOn_reductionHom_torsionBy w hℓ_notMem
      P.2 (AddSubgroup.zero_mem _) (by simpa [red] using h0)
  have hcast_fix : WeierstrassCurve.Affine.Point.map (W' := Cp)
      (FiniteField.frobeniusAlgHom (ZMod p) k) (cast_e (red P.1)) = cast_e (red P.1) := by
    have hcomm := WeierstrassCurve.Affine.Point.cast_reductionHom_map_eq_map_frobeniusAlgHom
      (w.valuation L) hC_red hτ P.1
    rw [hP] at hcomm
    exact hcomm.symm
  obtain ⟨P₀, hP₀⟩ :=
    (WeierstrassCurve.Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange
      Cp (cast_e (red P.1))).mp hcast_fix
  let bc := WeierstrassCurve.Affine.Point.baseChange (W' := Cp) (ZMod p) k
  have hP₀' : bc P₀ = cast_e (red P.1) := hP₀
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦
    hred_ne (cast_e.injective (by rw [← hP₀', h0, map_zero, map_zero]))
  have hred_tor : (ℓ : ℤ) • red P.1 = 0 := by
    rw [← map_zsmul red, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]
  have hcast_tor : (ℓ : ℤ) • cast_e (red P.1) = 0 := by
    rw [← map_zsmul cast_e, hred_tor, map_zero]
  have hP₀_tor : ℓ • P₀ = 0 := by
    apply WeierstrassCurve.Affine.Point.map_injective (W' := Cp.baseChange (ZMod p))
      (Algebra.ofId (ZMod p) k)
    change bc (ℓ • P₀) = 0
    rw [map_nsmul bc, hP₀', ← natCast_zsmul, hcast_tor]
  have hord : addOrderOf P₀ = ℓ :=
    ((hℓ.dvd_iff_eq (fun h1 ↦ hP₀_ne (AddMonoid.addOrderOf_eq_one_iff.mp h1))).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP₀_tor)).symm
  have hCp_self : Cp.baseChange (ZMod p) = Cp := by
    simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self]
  rw [← hCp_self, ← hord]
  exact addOrderOf_dvd_natCard P₀

/-- **Proposition 3.2 (`fprop`)**: For a prime `p ≠ ℓ` of good reduction for `E`, `ℓ ∣ #E(𝔽_p)`
if and only if `overline{ρ}_{E,ℓ}(σ_Q)` has `1` as an eigenvalue. -/
theorem ell_dvd_cardModP_iff_eigenvalue_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ p : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpN : ¬ p ∣ conductor E)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 (E.divisionField ℓ))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Gal(E.divisionField ℓ/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    ℓ ∣ cardModP E p ↔
      ∃ u : Fin 2 → ZMod ℓ, u ≠ 0 ∧ Matrix.mulVec (galRepDivisionField E ℓ σ).1 u = u := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact p.Prime := ⟨hp⟩
  let L := E.divisionField ℓ
  let M := minimalModel E
  let Mℤ := minimalIntegralModel E
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let O := (w.valuation L).valuationSubring
  let k := IsLocalRing.ResidueField O
  have hL_liesOver : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [← hv]
    exact Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hchar : CharP k p := by
    rw [charP_iff]
    intro x
    rw [HeightOneSpectrum.natCast_residueField_valuationSubring_eq_zero_iff w x]
    change algebraMap ℤ (𝓞 L) (x : ℤ) ∈ Q ↔ p ∣ x
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q (x : ℤ),
      Int.natCast_dvd_natCast]
  have : Algebra (ZMod p) k := ZMod.algebra' k p dvd_rfl
  let Cp := Mℤ.map (Int.castRingHom (ZMod p))
  have hCp_ell : Cp.IsElliptic := isElliptic_minimalIntegralModel_map_zmod E hp hpN
  have hM_eq : M = Mℤ.baseChange ℚ := (minimalIntegralModel_baseChange E).symm
  have hML_eq : M⁄L = Mℤ.baseChange L := by
    rw [hM_eq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      ← IsScalarTower.algebraMap_eq ℤ ℚ L]
  have ist : @IsScalarTower ℤ O L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : IsScalarTower ℤ O L := ⟨fun n a x ↦ by
    simp only [Algebra.smul_def, map_mul, map_intCast, eq_intCast, mul_assoc]⟩
  have hFaith : FaithfulSMul O L :=
    ⟨fun h ↦ Subtype.ext (by simpa [Algebra.smul_def] using h 1)⟩
  have hInt_ML : WeierstrassCurve.IsIntegral O (M⁄L) := by rw [hML_eq]; infer_instance
  have hIM_eq : WeierstrassCurve.integralModel O (M⁄L) = Mℤ.map (algebraMap ℤ O) :=
    (integralModel_congr hInt_ML inferInstance hML_eq).trans
      (@WeierstrassCurve.integralModel_baseChange_eq_map ℤ O L _ _ _ _ _ _ ist hFaith Mℤ)
  have hIM_ell : (WeierstrassCurve.integralModel O (M⁄L)).IsElliptic := by
    rw [hIM_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
      ← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff,
      ← ValuationSubring.algebraMap_apply O, ← IsScalarTower.algebraMap_apply ℤ O L,
      IsScalarTower.algebraMap_apply ℤ (𝓞 L) L, w.valuation_lt_one_iff_mem]
    change algebraMap ℤ (𝓞 L) Mℤ.Δ ∉ Q
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q Mℤ.Δ]
    exact (not_dvd_conductor_iff_not_dvd_Δ E hp).mp hpN
  have hC_red : (WeierstrassCurve.integralModel O (M⁄L)).map (IsLocalRing.residue O) =
      Cp.baseChange k := by
    rw [hIM_eq, WeierstrassCurve.map_map]
    dsimp only [Cp]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg (Mℤ.map ·) (RingHom.ext_int _ _)
  have hℓ_notMem : (ℓ : 𝓞 L) ∉ w.asIdeal := by
    change algebraMap ℤ (𝓞 L) (ℓ : ℤ) ∉ Q
    rw [Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (p : ℤ)) Q (ℓ : ℤ),
      Int.natCast_dvd_natCast]
    intro hdvd
    exact hpℓ ((hℓ.dvd_iff_eq hp.ne_one).mp hdvd).symm
  have hτ : ∀ x : L, w.valuation L x ≤ 1 →
      w.valuation L (σ.toAlgHom x - x ^ Fintype.card (ZMod p)) < 1 := by
    rw [ZMod.card]; exact isArithFrobAt_valuation_sub_pow_lt_one v hv Q hσ
  have : M.IsElliptic := isElliptic_minimalModel E
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hC' : C • E = M := hC.trans (minimalModel_def E).symm
  let e_ML : (M⁄L).toAffine.Point ≃+ (E⁄L).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
      (congrArg (fun V : WeierstrassCurve ℚ ↦ V.baseChange L) hC'.symm)).trans
      (E.pointEquivVariableChange L C)
  have he_map : ∀ P : (M⁄L).toAffine.Point,
      e_ML (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (e_ML P) := by
    intro P
    simp only [e_ML, AddEquiv.trans_apply]
    rw [cast_baseChange_point_map hC'.symm σ.toAlgHom P,
      WeierstrassCurve.map_pointEquivVariableChange (W := E) (L := L) (C := C) σ.toAlgHom]
  have he_fix :
      (∃ P : AddSubgroup.torsionBy (E⁄L).toAffine.Point (ℓ : ℤ),
        P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map σ.toAlgHom P.1 = P.1) ↔
      (∃ P : AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ),
        P ≠ 0 ∧ WeierstrassCurve.Affine.Point.map σ.toAlgHom P.1 = P.1) :=
    exists_fixed_torsion_congr e_ML ℓ σ.toAlgHom he_map
  rw [← hasEigenvalueOne_def, (hasEigenvalueOne_galRepDivisionField_iff E σ).trans he_fix]
  constructor
  · intro hdvd
    have hcard_M :
        Nat.card (AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
      have hcard_E :
          Nat.card (AddSubgroup.torsionBy (E⁄L).toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
        rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun x ↦
          mem_torsionBy_congr (E⁄L) _ _ (ℓ : ℤ) x)]
        exact E.natCard_torsionBy_of_divisionField_le (m := ℓ)
          (by exact_mod_cast hℓ.ne_zero) (le_rfl : E.divisionField ℓ ≤ L)
      let eq_tor : AddSubgroup.torsionBy (M⁄L).toAffine.Point (ℓ : ℤ) ≃
          AddSubgroup.torsionBy (E⁄L).toAffine.Point (ℓ : ℤ) :=
        { toFun P := ⟨e_ML P.1, by
            change (ℓ : ℤ) • e_ML P.1 = 0
            rw [← map_zsmul, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]⟩
          invFun P := ⟨e_ML.symm P.1, by
            change (ℓ : ℤ) • e_ML.symm P.1 = 0
            rw [← map_zsmul, show (ℓ : ℤ) • P.1 = 0 from P.2, map_zero]⟩
          left_inv P := Subtype.ext (e_ML.symm_apply_apply P.1)
          right_inv P := Subtype.ext (e_ML.apply_symm_apply P.1) }
      rw [Nat.card_congr eq_tor, hcard_E]
    rw [cardModP_def] at hdvd
    exact goodRed_exists_fixed_torsion_of_dvd hpℓ w hℓ_notMem M Cp σ.toAlgHom hτ hchar hC_red
      hcard_M hdvd
  · rintro ⟨P, hP0, hP⟩
    rw [cardModP_def]
    exact goodRed_dvd_of_exists_fixed_torsion w hℓ_notMem M Cp σ.toAlgHom hτ hC_red P hP0 hP

/-- Determinant-of-`(M - 1)` formulation of `Proposition \ref{fprop}`. -/
theorem ell_dvd_cardModP_iff_det_sub_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ p : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpN : ¬ p ∣ conductor E)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 (E.divisionField ℓ))) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Gal(E.divisionField ℓ/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    ℓ ∣ cardModP E p ↔
      ((galRepDivisionField E ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) - 1).det = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [ell_dvd_cardModP_iff_eigenvalue_one E hℓ hp hpℓ hpN v hv Q σ hσ,
    ← hasEigenvalueOne_def, hasEigenvalueOne_iff_det_sub_one_eq_zero]

end FrobeniusEigenvalue

/-! ### 2. Determinant of Frobenius and `Proposition \ref{fprop2}` -/

section FrobeniusDeterminant

/-- General-`N` Frobenius determinant identity: for any `N ≥ 1` and prime `p` coprime to `N`,
`det(overline{ρ}_{E,N}(σ_Q)) = p mod N`. -/
theorem galRepDivisionField_det_arithFrobAt (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p.Coprime N)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 (E.divisionField N))) [Q.LiesOver v.asIdeal]
    {σ : Gal(E.divisionField N/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    ((galRepDivisionField E N σ).det : ZMod N) = (p : ZMod N) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_mem_divisionField E N
  have hN_notMem : (N : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv]
    exact hp.coprime_iff_not_dvd.mp hpN
  have h1 := galRepDivisionField_det_pow E N σ hζ.pow_eq_one
  have h2 := hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one v hN_notMem Q
  rw [hv] at h2
  have hpow : ζ ^ ((galRepDivisionField E N σ).det : ZMod N).val = ζ ^ p := h1.symm.trans h2
  rw [(hζ.isOfFinOrder (NeZero.ne N)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at hpow
  rw [← ZMod.natCast_zmod_val ((galRepDivisionField E N σ).det : ZMod N)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow

/-- **Proposition 3.3 (`fprop2`)**: for `p ≠ ℓ` prime, `ℓ ∣ p - 1` if and only if
`det(overline{ρ}_{E,ℓ}(σ_Q)) = 1`. -/
theorem ell_dvd_sub_one_iff_det_eq_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ p : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = p)
    (Q : Ideal (𝓞 (E.divisionField ℓ))) [Q.LiesOver v.asIdeal]
    (σ : Gal(E.divisionField ℓ/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    ℓ ∣ p - 1 ↔ (galRepDivisionField E ℓ σ).det = 1 := by
  have hcop : p.Coprime ℓ := (Nat.coprime_primes hp hℓ).mpr hpℓ
  have hdet := galRepDivisionField_det_arithFrobAt E hp hcop v hv Q hσ
  rw [Units.ext_iff, Units.val_one, hdet, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_le,
    Nat.cast_one, sub_eq_zero, eq_comm]

end FrobeniusDeterminant

/-! ### 3. General-`N` Chebotarev-to-`GL₂(ℤ/Nℤ)` Density Bridge -/

section ChebotarevGLBridge

/-- A matrix `M ∈ GL₂(ℤ/Nℤ)` is "bad" if `det(M) = 1` and `1` is an eigenvalue of `M`. -/
def IsBadGL2Mod {N : ℕ} (M : GL (Fin 2) (ZMod N)) : Prop :=
  M.det = 1 ∧ hasEigenvalueOne M

theorem isBadGL2Mod_def {N : ℕ} (M : GL (Fin 2) (ZMod N)) :
    IsBadGL2Mod M ↔ M.det = 1 ∧ hasEigenvalueOne M := by
  exact Iff.rfl

@[simp]
theorem isBadGL2Mod_iff {N : ℕ} (M : GL (Fin 2) (ZMod N)) :
    IsBadGL2Mod M ↔
      M.det = 1 ∧ ∃ u : Fin 2 → ZMod N, u ≠ 0 ∧ Matrix.mulVec M.1 u = u := by
  exact Iff.rfl

theorem isBadGL2Mod_conj {N : ℕ} (g M : GL (Fin 2) (ZMod N)) :
    IsBadGL2Mod (g * M * g⁻¹) ↔ IsBadGL2Mod M := by
  simp only [isBadGL2Mod_def, map_mul, map_inv, mul_inv_cancel_comm, hasEigenvalueOne_conj]

/-- `galRepDivisionField E N` maps `Gal(ℚ(E[N])/ℚ)` onto `(galRepMod E N).range`. -/
theorem galRepDivisionField_range_eq_galRepMod_range (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] :
    (galRepDivisionField E N).range = (galRepMod E N).range := by
  ext M
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
    exact ⟨σ, (DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σ).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨AlgEquiv.restrictNormalHom (E.divisionField N) σ,
      DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E N) σ⟩

/-- The canonical group isomorphism `Gal(ℚ(E[N])/ℚ) ≃* (galRepMod E N).range`. -/
def galEquivRange (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] :
    Gal(E.divisionField N/ℚ) ≃* (galRepMod E N).range :=
  (MulEquiv.ofBijective (galRepDivisionField E N).rangeRestrict
    ⟨fun _ _ h ↦ galRepDivisionField_injective E N (congrArg Subtype.val h),
      (galRepDivisionField E N).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (galRepDivisionField_range_eq_galRepMod_range E N))

@[simp]
theorem coe_galEquivRange_apply (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (τ : Gal(E.divisionField N/ℚ)) :
    (galEquivRange E N τ : GL (Fin 2) (ZMod N)) = galRepDivisionField E N τ := by
  rfl

/-- Unramified primes of `ℚ` whose Frobenius image in `GL₂(ℤ/Nℤ)` lies in a conjugation-invariant
predicate `P`. -/
def frobeniusGLSet (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (P : GL (Fin 2) (ZMod N) → Prop) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ⋃ C ∈ {C : ConjClasses Gal(E.divisionField N/ℚ) |
      ∀ τ ∈ C.carrier, P (galRepDivisionField E N τ)},
    NumberField.Chebotarev.frobeniusPrimeSet ℚ (E.divisionField N) C

theorem frobeniusGLSet_def (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (P : GL (Fin 2) (ZMod N) → Prop) :
    frobeniusGLSet E N P =
      ⋃ C ∈ {C : ConjClasses Gal(E.divisionField N/ℚ) |
          ∀ τ ∈ C.carrier, P (galRepDivisionField E N τ)},
        NumberField.Chebotarev.frobeniusPrimeSet ℚ (E.divisionField N) C := by
  rfl

theorem mem_frobeniusGLSet_iff_of_isArithFrobAt (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] {P : GL (Fin 2) (ZMod N) → Prop}
    (hP : ∀ g M, P (g * M * g⁻¹) ↔ P M)
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (hur : ∀ (Q : Ideal (𝓞 (E.divisionField N))) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q)
    (Q : Ideal (𝓞 (E.divisionField N))) [Q.LiesOver v.asIdeal]
    {σ : Gal(E.divisionField N/ℚ)} (hσ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    v ∈ frobeniusGLSet E N P ↔ P (galRepDivisionField E N σ) := by
  have hv_mem : v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ (E.divisionField N)
      (ConjClasses.mk σ) :=
    NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q hσ
  constructor
  · intro h
    rw [frobeniusGLSet_def, Set.mem_iUnion₂] at h
    obtain ⟨C, hC, hvC⟩ := h
    have heq : C = ConjClasses.mk σ := by
      by_contra hne
      exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hvC hv_mem
    rw [heq] at hC
    exact hC σ ConjClasses.mem_carrier_mk
  · intro hσP
    rw [frobeniusGLSet_def, Set.mem_iUnion₂]
    refine ⟨ConjClasses.mk σ, fun τ hτ ↦ ?_, hv_mem⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hτ
    obtain ⟨g, rfl⟩ := hτ
    rw [map_mul, map_mul, map_inv, hP] at hσP
    exact hσP

/-- **General-`N` Chebotarev density bridge** on `Gal(ℚ(E[N])/ℚ)`. -/
theorem hasNaturalDensity_frobeniusGLSet (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] {P : GL (Fin 2) (ZMod N) → Prop}
    (hP : ∀ g M, P (g * M * g⁻¹) ↔ P M) :
    NumberField.Set.HasNaturalDensity (frobeniusGLSet E N P)
      ((Nat.card {τ : Gal(E.divisionField N/ℚ) // P (galRepDivisionField E N τ)} : ℝ) /
        Nat.card (Gal(E.divisionField N/ℚ))) := by
  classical
  let L := E.divisionField N
  let G := Gal(L/ℚ)
  let s : Finset (ConjClasses G) :=
    (Set.toFinite
      {C : ConjClasses G | ∀ τ ∈ C.carrier, P (galRepDivisionField E N τ)}).toFinset
  have hset : frobeniusGLSet E N P =
      ⋃ C ∈ s, NumberField.Chebotarev.frobeniusPrimeSet ℚ L C := by
    ext v
    simp only [frobeniusGLSet_def, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset, s]
    rfl
  rw [hset]
  have hdens := NumberField.Set.hasNaturalDensity_biUnion_finset (s := s)
    (fun C _ ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet ℚ L C)
    (fun C _ D _ hCD ↦ NumberField.Chebotarev.disjoint_frobeniusPrimeSet hCD)
  have hsum :
      (∑ C ∈ s, (Nat.card C.carrier : ℝ) / Nat.card G) =
        (Nat.card {τ : G // P (galRepDivisionField E N τ)} : ℝ) / Nat.card G := by
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hcarrier_disj :
        (s : Set (ConjClasses G)).PairwiseDisjoint (fun C ↦ C.carrier) := by
      intro C _ D _ hCD
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro τ hτC hτD
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hτC hτD
      exact hCD (hτC.symm.trans hτD)
    have hcard_eq : ∑ C ∈ s, Nat.card C.carrier =
        Nat.card ↥(⋃ C ∈ s, C.carrier) := by
      let f : ConjClasses G → Finset G := fun C ↦ C.carrier.toFinset
      have hdisj' : (s : Set (ConjClasses G)).PairwiseDisjoint f := by
        intro C hC D hD hCD
        simpa [Finset.disjoint_coe, f] using hcarrier_disj hC hD hCD
      have hcard_bi : (s.biUnion f).card = ∑ C ∈ s, (f C).card :=
        Finset.card_biUnion hdisj'
      have hset_bi : (s.biUnion f : Set G) = ⋃ C ∈ s, C.carrier := by
        ext τ
        simp [f]
      rw [← hset_bi, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard_bi]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    have hunion : ⋃ C ∈ s, C.carrier = {τ : G | P (galRepDivisionField E N τ)} := by
      ext τ
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, s]
      constructor
      · rintro ⟨C, hC, hτ⟩
        exact hC τ hτ
      · intro hτ
        refine ⟨ConjClasses.mk τ, fun τ' hτ' ↦ ?_, ConjClasses.mem_carrier_mk⟩
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hτ'
        obtain ⟨g, rfl⟩ := hτ'
        rw [map_mul, map_mul, map_inv, hP] at hτ
        exact hτ
    rw [hcard_eq, hunion]
    rfl
  rwa [hsum] at hdens

/-- **General-`N` Chebotarev density bridge** on `(galRepMod E N).range`. -/
theorem hasNaturalDensity_frobeniusGLSet_range (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] {P : GL (Fin 2) (ZMod N) → Prop}
    (hP : ∀ g M, P (g * M * g⁻¹) ↔ P M) :
    NumberField.Set.HasNaturalDensity (frobeniusGLSet E N P)
      ((Nat.card {g : (galRepMod E N).range // P g.1} : ℝ) /
        Nat.card (galRepMod E N).range) := by
  let e := galEquivRange E N
  have h1 : Nat.card (Gal(E.divisionField N/ℚ)) = Nat.card (galRepMod E N).range :=
    Nat.card_congr e.toEquiv
  have h2 : Nat.card {τ : Gal(E.divisionField N/ℚ) // P (galRepDivisionField E N τ)} =
      Nat.card {g : (galRepMod E N).range // P g.1} :=
    Nat.card_congr
      { toFun τ := ⟨e τ.1, by
          dsimp only [e] at *
          simpa only [coe_galEquivRange_apply] using τ.2⟩
        invFun g := ⟨e.symm g.1, by
          have h := g.2
          rw [← e.apply_symm_apply g.1] at h
          dsimp only [e] at h
          simpa only [coe_galEquivRange_apply] using h⟩
        left_inv τ := Subtype.ext (e.symm_apply_apply τ.1)
        right_inv g := Subtype.ext (e.apply_symm_apply g.1) }
  have h := hasNaturalDensity_frobeniusGLSet E N hP
  rwa [h1, h2] at h

/-- **General-`N` Chebotarev density bridge** when `galRepMod E N` is surjective onto
`GL₂(ℤ/Nℤ)`. -/
theorem hasNaturalDensity_frobeniusGLSet_of_surjective (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] {P : GL (Fin 2) (ZMod N) → Prop}
    (hP : ∀ g M, P (g * M * g⁻¹) ↔ P M) (hsurj : Function.Surjective (galRepMod E N)) :
    NumberField.Set.HasNaturalDensity (frobeniusGLSet E N P)
      ((Nat.card {M : GL (Fin 2) (ZMod N) // P M} : ℝ) / Nat.card (GL (Fin 2) (ZMod N))) := by
  have htop : (galRepMod E N).range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  have h1 : Nat.card (galRepMod E N).range = Nat.card (GL (Fin 2) (ZMod N)) := by
    rw [htop]; exact Nat.card_congr (Equiv.Set.univ (GL (Fin 2) (ZMod N)))
  have h2 : Nat.card {g : (galRepMod E N).range // P g.1} =
      Nat.card {M : GL (Fin 2) (ZMod N) // P M} :=
    Nat.card_congr
      { toFun g := ⟨g.1.1, g.2⟩
        invFun M := ⟨⟨M.1, htop ▸ Subgroup.mem_top M.1⟩, M.2⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl)
        right_inv _ := Subtype.ext rfl }
  have h := hasNaturalDensity_frobeniusGLSet_range E N hP
  rwa [h1, h2] at h

/-- For a prime `ℓ`, `localCoprimePrimeSet E ℓ` differs from the Frobenius set avoiding
`IsBadGL2Mod` on at most finitely many primes (ramified in `ℚ(E[ℓ])`, `ℓ` itself, and bad
reduction primes dividing `conductor E`). -/
theorem symmDiff_localCoprimePrimeSet_frobeniusGLSet_finite
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    (symmDiff (localCoprimePrimeSet E ℓ)
      (frobeniusGLSet E ℓ (fun M ↦ ¬ IsBadGL2Mod M))).Finite := by
  classical
  let L := E.divisionField ℓ
  let bad : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    (NumberField.Chebotarev.ramifiedPrimes ℚ L : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {v | Ideal.absNorm v.asIdeal = ℓ} ∪
      {v | Ideal.absNorm v.asIdeal ∣ conductor E}
  have hbad_fin : bad.Finite := by
    refine ((Finset.finite_toSet _).union ?_).union ?_
    · refine Set.Finite.subset (TauCeti.primesLE ℚ ℓ).finite_toSet fun v hv ↦ ?_
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast le_of_eq hv
    · refine Set.Finite.subset (TauCeti.primesLE ℚ (conductor E)).finite_toSet fun v hv ↦ ?_
      rw [Finset.mem_coe, TauCeti.mem_normLE]
      exact_mod_cast Nat.le_of_dvd (conductor_pos E) hv
  refine Set.Finite.subset hbad_fin fun v hv ↦ ?_
  by_contra hv_notBad
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, bad] at hv_notBad
  rcases hv_notBad with ⟨⟨hv_unram, hv_ne_ell⟩, hv_cond⟩
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
    by_contra fun hnot ↦ hv_unram ((NumberField.Chebotarev.mem_ramifiedPrimes_iff v).mpr hnot)
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal
  have hQne : Q.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ Q.1 hQne
  let p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := by
    simpa [p, Rat.HeightOneSpectrum.absNorm_asIdeal] using
      Rat.HeightOneSpectrum.prime_natGenerator v
  have hpℓ : p ≠ ℓ := hv_ne_ell
  have hpN : ¬ p ∣ conductor E := hv_cond
  have hfrob_iff : v ∈ frobeniusGLSet E ℓ (fun M ↦ ¬ IsBadGL2Mod M) ↔
      ¬ IsBadGL2Mod (galRepDivisionField E ℓ σ) :=
    mem_frobeniusGLSet_iff_of_isArithFrobAt E ℓ
      (fun g M ↦ not_congr (isBadGL2Mod_conj g M)) hur Q.1 hσ
  have hdet_iff : ℓ ∣ p - 1 ↔ (galRepDivisionField E ℓ σ).det = 1 :=
    ell_dvd_sub_one_iff_det_eq_one E hℓ hp hpℓ v rfl Q.1 σ hσ
  have heig_iff : ℓ ∣ cardModP E p ↔ hasEigenvalueOne (galRepDivisionField E ℓ σ) :=
    ell_dvd_cardModP_iff_eigenvalue_one E hℓ hp hpℓ hpN v rfl Q.1 σ hσ
  have hequiv : v ∈ localCoprimePrimeSet E ℓ ↔
      v ∈ frobeniusGLSet E ℓ (fun M ↦ ¬ IsBadGL2Mod M) := by
    rw [mem_localCoprimePrimeSet_iff, hfrob_iff, isBadGL2Mod_def]
    exact not_congr (and_congr hdet_iff heig_iff)
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hequiv.mp h1)
  · exact h2 (hequiv.mpr h1)

end ChebotarevGLBridge

/-! ### 4. The Bad-Matrix Count in `GL₂(𝔽_ℓ)` and `Lemma \ref{local}` -/

section LocalCountGL2

/-- The standard unipotent transvection `T = !![1, 1; 0, 1]` in `GL₂(𝔽_ℓ)`. -/
def transvectionGL2 (ℓ : ℕ) [Fact ℓ.Prime] : GL (Fin 2) (ZMod ℓ) :=
  Matrix.GeneralLinearGroup.mk'' !![1, 1; 0, 1] (by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    simp)

@[simp]
theorem transvectionGL2_apply (ℓ : ℕ) [Fact ℓ.Prime] :
    (transvectionGL2 ℓ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![1, 1; 0, 1] := by
  rfl

theorem transvectionGL2_ne_one (ℓ : ℕ) [Fact ℓ.Prime] : transvectionGL2 ℓ ≠ 1 := by
  intro h
  have h01 := congrArg (fun M : GL (Fin 2) (ZMod ℓ) ↦ M 0 1) h
  simp at h01

theorem isConj_transvectionGL2_of_det_eq_one_and_eigenvalue_one {ℓ : ℕ} [Fact ℓ.Prime]
    {M : GL (Fin 2) (ZMod ℓ)} (hdet : M.det = 1) (heig : hasEigenvalueOne M) :
    M = 1 ∨ IsConj (transvectionGL2 ℓ) M := by
  obtain ⟨u, hu0, hu⟩ := heig
  have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu0
    ext i
    fin_cases i <;> simp [h]
  let w : Fin 2 → ZMod ℓ := if u 0 ≠ 0 then ![0, 1] else ![1, 0]
  have hdetP : (!![u 0, w 0; u 1, w 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    dsimp [w]
    rcases hu_nz with h0 | h1
    · simp [h0]
    · by_cases h0 : u 0 ≠ 0 <;> simp [h0, h1]
  let P : GL (Fin 2) (ZMod ℓ) :=
    Matrix.GeneralLinearGroup.mk'' !![u 0, w 0; u 1, w 1] (isUnit_iff_ne_zero.mpr hdetP)
  have hP00 : P.1 0 0 = u 0 := rfl
  have hP10 : P.1 1 0 = u 1 := rfl
  have hMP_col0 : M.1 0 0 * P.1 0 0 + M.1 0 1 * P.1 1 0 = P.1 0 0 ∧
      M.1 1 0 * P.1 0 0 + M.1 1 1 * P.1 1 0 = P.1 1 0 := by
    have hu0' := congrFun hu 0
    have hu1' := congrFun hu 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hu0' hu1'
    rw [hP00, hP10]
    exact ⟨hu0', hu1'⟩
  let N : GL (Fin 2) (ZMod ℓ) := P⁻¹ * M * P
  have hN_col0 : N 0 0 = 1 ∧ N 1 0 = 0 := by
    have hPN : P.1 * N.1 = M.1 * P.1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul]
      change (P * (P⁻¹ * M * P)).1 = (M * P).1
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have h0 : P.1 0 0 * N 0 0 + P.1 0 1 * N 1 0 = P.1 0 0 := by
      have hPN0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod ℓ) ↦ A 0 0) hPN
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hPN0
      exact hPN0.trans hMP_col0.1
    have h1 : P.1 1 0 * N 0 0 + P.1 1 1 * N 1 0 = P.1 1 0 := by
      have hPN1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod ℓ) ↦ A 1 0) hPN
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at hPN1
      exact hPN1.trans hMP_col0.2
    have hinv : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det P.1).mp P.isUnit
    have hdet' : P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 ≠ 0 := by
      rw [← Matrix.det_fin_two P.1]
      exact hinv.ne_zero
    constructor
    · by_contra hne
      have : (P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0) * (N 0 0 - 1) = 0 := by
        linear_combination P.1 1 1 * h0 - P.1 0 1 * h1
      exact hdet' ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne))
    · by_contra hne
      have : (P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0) * N 1 0 = 0 := by
        linear_combination P.1 0 0 * h1 - P.1 1 0 * h0
      exact hdet' ((mul_eq_zero.mp this).resolve_right hne)
  have hN_det : N.det = 1 := by
    simp [N, hdet]
  have hN11 : N 1 1 = 1 := by
    have hdetN := congrArg Units.val hN_det
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hN_col0.1, hN_col0.2] at hdetN
    simpa using hdetN
  by_cases hc : N 0 1 = 0
  · left
    have hN1 : N = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hN_col0.1, hN_col0.2, hN11, hc]
    have hM' : M = P * N * P⁻¹ := by
      simp [N, mul_assoc]
    rw [hM', hN1, mul_one, mul_inv_cancel]
  · right
    let D : GL (Fin 2) (ZMod ℓ) :=
      Matrix.GeneralLinearGroup.mk'' !![1, 0; 0, N 0 1] (by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
        simp [hc])
    have hD_coe : D.1 = !![1, 0; 0, N 0 1] := rfl
    have hDN : D⁻¹ * transvectionGL2 ℓ * D = N := by
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        transvectionGL2_apply, hD_coe]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hN_col0.1, hN_col0.2, hN11]
    rw [isConj_iff]
    refine ⟨P * D⁻¹, ?_⟩
    calc
      (P * D⁻¹) * transvectionGL2 ℓ * (P * D⁻¹)⁻¹
          = P * (D⁻¹ * transvectionGL2 ℓ * D) * P⁻¹ := by simp [mul_assoc]
      _ = P * N * P⁻¹ := by rw [hDN]
      _ = M := by simp [N, mul_assoc]

theorem isBadGL2Mod_iff_eq_one_or_isConj_transvectionGL2 {ℓ : ℕ} [Fact ℓ.Prime]
    (M : GL (Fin 2) (ZMod ℓ)) :
    IsBadGL2Mod M ↔ M = 1 ∨ IsConj (transvectionGL2 ℓ) M := by
  constructor
  · rintro ⟨hdet, heig⟩
    exact isConj_transvectionGL2_of_det_eq_one_and_eigenvalue_one hdet heig
  · rintro (rfl | hconj)
    · refine ⟨map_one _, ![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      simp
    · rw [isConj_iff] at hconj
      obtain ⟨g, rfl⟩ := hconj
      rw [isBadGL2Mod_conj]
      refine ⟨?_, ![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      · apply Units.ext
        rw [Matrix.GeneralLinearGroup.val_det_apply, transvectionGL2_apply,
          Matrix.det_fin_two_of]
        simp
      · ext i
        fin_cases i <;> simp [transvectionGL2_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply]

theorem card_centralizer_transvectionGL2_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card (Subgroup.centralizer ({transvectionGL2 ℓ} : Set (GL (Fin 2) (ZMod ℓ)))) =
      ℓ * (ℓ - 1) := by
  let H := Subgroup.centralizer ({transvectionGL2 ℓ} : Set (GL (Fin 2) (ZMod ℓ)))
  have hmem : ∀ M : GL (Fin 2) (ZMod ℓ),
      M ∈ H ↔ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
    intro M
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h
      have hT := h (transvectionGL2 ℓ) (Set.mem_singleton _)
      have h00 := congrArg (fun A : GL (Fin 2) (ZMod ℓ) ↦ A 0 0) hT
      have h01 := congrArg (fun A : GL (Fin 2) (ZMod ℓ) ↦ A 0 1) hT
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        transvectionGL2_apply] at h00 h01
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul] at h00 h01
      exact ⟨by linear_combination h00, by linear_combination -h01⟩
    · rintro ⟨h10, h00⟩ T' hT'
      rw [Set.mem_singleton_iff] at hT'
      subst hT'
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        transvectionGL2_apply]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h00, add_comm]
  let e : H ≃ (ZMod ℓ)ˣ × ZMod ℓ :=
    { toFun M :=
        ⟨Units.mk0 (M.1 0 0) (fun h0 ↦ by
          have hM := (hmem M.1).mp M.2
          have hdet : M.1.1.det = 0 := by
            rw [Matrix.det_fin_two, h0, hM.1, zero_mul, mul_zero, sub_zero]
          exact ((Matrix.isUnit_iff_isUnit_det M.1.1).mp M.1.isUnit).ne_zero hdet), M.1 0 1⟩
      invFun ac :=
        ⟨Matrix.GeneralLinearGroup.mk'' !![ac.1.1, ac.2; 0, ac.1.1] (by
          rw [Matrix.det_fin_two_of]
          simp), (hmem _).mpr ⟨rfl, rfl⟩⟩
      left_inv M := by
        apply Subtype.ext
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        have hM := (hmem M.1).mp M.2
        fin_cases i <;> fin_cases j <;> simp [hM.1, hM.2, Matrix.of_apply]
      right_inv ac := Prod.ext (Units.ext rfl) rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units, Nat.card_zmod]
  ring

theorem card_conjClass_transvectionGL2_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card {M : GL (Fin 2) (ZMod ℓ) // IsConj (transvectionGL2 ℓ) M} = ℓ ^ 2 - 1 := by
  let G := GL (Fin 2) (ZMod ℓ)
  let T := transvectionGL2 ℓ
  let H := Subgroup.centralizer ({T} : Set G)
  let f : G ⧸ H → {M : G // IsConj T M} :=
    Quotient.lift (fun g ↦ ⟨g * T * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩⟩) fun g₁ g₂ h ↦ by
      have h' : g₁⁻¹ * g₂ ∈ H := QuotientGroup.eq.mp (Quotient.sound h)
      have hc : (g₁⁻¹ * g₂) * T = T * (g₁⁻¹ * g₂) :=
        ((Subgroup.mem_centralizer_iff.mp h') T (Set.mem_singleton T)).symm
      apply Subtype.ext
      have hc' := congrArg (fun X ↦ g₁ * X * g₂⁻¹) hc
      simpa [mul_assoc] using hc'.symm
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
      rw [QuotientGroup.eq]
      apply Subgroup.mem_centralizer_iff.mpr
      intro T' hT'
      rw [Set.mem_singleton_iff] at hT'
      subst hT'
      have h1 : g₁ * T * g₁⁻¹ = g₂ * T * g₂⁻¹ := congrArg Subtype.val hxy
      have h2 := congrArg (fun X ↦ g₁⁻¹ * X * g₂) h1
      simpa [mul_assoc] using h2
    · rintro ⟨M, hM⟩
      rw [isConj_iff] at hM
      obtain ⟨g, rfl⟩ := hM
      exact ⟨QuotientGroup.mk g, rfl⟩
  have hsub := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), card_centralizer_transvectionGL2_eq,
    TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_zmod] at hsub
  have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hpos : 0 < ℓ * (ℓ - 1) := Nat.mul_pos (by omega) (by omega)
  exact Nat.mul_right_cancel hpos hsub.symm

theorem card_badGL2_prime_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card {M : GL (Fin 2) (ZMod ℓ) // IsBadGL2Mod M} = ℓ ^ 2 := by
  classical
  let G := GL (Fin 2) (ZMod ℓ)
  let T := transvectionGL2 ℓ
  let S : Finset G := Finset.univ.filter fun M ↦ IsBadGL2Mod M
  let S₁ : Finset G := {1}
  let S₂ : Finset G := Finset.univ.filter fun M ↦ IsConj T M
  have hS_eq : S = S₁ ∪ S₂ := by
    ext M
    simp only [S, S₁, S₂, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, isBadGL2Mod_iff_eq_one_or_isConj_transvectionGL2]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro M hM1 hM2
    rw [Finset.mem_singleton] at hM1
    subst hM1
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hM2
    exact transvectionGL2_ne_one ℓ (isConj_one_right.mp hM2.symm)
  have hS_card : Nat.card {M : G // IsBadGL2Mod M} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS₂_card : Nat.card {M : G // IsConj T M} = S₂.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hS_card, hS_eq, Finset.card_union_of_disjoint hdisj, ← hS₂_card,
    card_conjClass_transvectionGL2_eq]
  simp only [S₁, Finset.card_singleton]
  have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hsq : 1 ≤ ℓ ^ 2 := by nlinarith
  omega

theorem card_not_badGL2_prime_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card {M : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod M} =
      Nat.card (GL (Fin 2) (ZMod ℓ)) - ℓ ^ 2 := by
  classical
  let G := GL (Fin 2) (ZMod ℓ)
  have hsplit := Fintype.card_subtype_compl (fun M : G ↦ IsBadGL2Mod M)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_badGL2_prime_eq] at hsplit
  exact hsplit

/-- **Lemma 3.1 (`local`)**: If `ρ_{E,ℓ}` is surjective, then `localCoprimePrimeSet E ℓ` has
natural density `1 - ℓ / ((ℓ - 1)² (ℓ + 1))`. -/
theorem hasNaturalDensity_localCoprimePrimeSet (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hsurj : Function.Surjective (galRepMod E ℓ)) :
    NumberField.Set.HasNaturalDensity (localCoprimePrimeSet E ℓ) (localDensity ℓ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hP : ∀ g M : GL (Fin 2) (ZMod ℓ),
      (¬ IsBadGL2Mod (g * M * g⁻¹)) ↔ ¬ IsBadGL2Mod M :=
    fun g M ↦ not_congr (isBadGL2Mod_conj g M)
  have hdens := hasNaturalDensity_frobeniusGLSet_of_surjective E ℓ
    (P := fun M ↦ ¬ IsBadGL2Mod M) hP hsurj
  have hdiff := symmDiff_localCoprimePrimeSet_frobeniusGLSet_finite E hℓ
  have hdens' := hdens.of_finite_symmDiff hdiff
  have hval :
      (Nat.card {M : GL (Fin 2) (ZMod ℓ) // ¬ IsBadGL2Mod M} : ℝ) /
          Nat.card (GL (Fin 2) (ZMod ℓ)) =
        localDensity ℓ := by
    rw [card_not_badGL2_prime_eq, TauCeti.natCard_GL_fin_two, Nat.card_zmod]
    have h2 : 2 ≤ ℓ := hℓ.two_le
    have hle : ℓ ^ 2 ≤ (ℓ - 1) ^ 2 * (ℓ * (ℓ + 1)) := by
      have h1 : 1 ≤ ℓ - 1 := by omega
      have hsq : 1 ≤ (ℓ - 1) ^ 2 := by nlinarith
      have h2' : ℓ ^ 2 ≤ ℓ * (ℓ + 1) := by nlinarith
      nlinarith
    rw [Nat.cast_sub hle]
    have hℓ_r : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hℓ1_r : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
      linarith
    have hℓp_r : (ℓ : ℝ) + 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
      linarith
    have hsub1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [localDensity_def]
    push_cast
    rw [hsub1]
    field_simp [hℓ_r, hℓ1_r, hℓp_r]
  exact hval ▸ hdens'

/-- Version of **Lemma 3.1 (`local`)** phrased in terms of surjectivity of
`galRepDivisionField E ℓ`. -/
theorem hasNaturalDensity_localCoprimePrimeSet_of_surjective_divisionField
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    (hsurj : Function.Surjective (galRepDivisionField E ℓ)) :
    NumberField.Set.HasNaturalDensity (localCoprimePrimeSet E ℓ) (localDensity ℓ) := by
  refine hasNaturalDensity_localCoprimePrimeSet E hℓ ?_
  intro M
  obtain ⟨τ, rfl⟩ := hsurj M
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
  exact ⟨σ, (DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E ℓ) σ).symm⟩

end LocalCountGL2

/-! ### 5. Non-Vacuity Witness at `ℓ = 2` -/

section NonVacuityWitness

/-- The elliptic curve `368b1` (`y² = x³ - x - 1`), a non-vacuity witness for `Lemma \ref{local}`
at `ℓ = 2`. -/
def localWitness368b1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, -1⟩

theorem localWitness368b1_def : localWitness368b1 = ⟨0, 0, 0, -1, -1⟩ := by
  rfl

instance instIsEllipticLocalWitness368b1 : localWitness368b1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, localWitness368b1_def]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- `X³ - X - 1` is irreducible over `ℚ` (from `X³ - X + 1` under `X ↦ -X`). -/
theorem irreducible_X_pow_three_sub_X_sub_one :
    Irreducible (Polynomial.X ^ 3 - Polynomial.X - 1 : Polynomial ℚ) := by
  let φ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (-Polynomial.X)
  let e : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ :=
    AlgEquiv.ofAlgHom φ φ (by ext; simp [φ]) (by ext; simp [φ])
  have hirr : Irreducible (e (Polynomial.X ^ 3 - Polynomial.X + 1)) :=
    TauCeti.NumberField.Cubic23.irreducible_X_pow_three_sub_X_add_one.map e.toMulEquiv
  rw [show e (Polynomial.X ^ 3 - Polynomial.X + 1) = -(Polynomial.X ^ 3 - Polynomial.X - 1) by
    simp only [e, AlgEquiv.ofAlgHom_apply, φ, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_one]; ring] at hirr
  exact Associated.irreducible ⟨-1, by simp⟩ hirr

/-- For a short Weierstrass curve `y² = x³ + a₄ x + a₆` over `ℚ` whose `2`-torsion cubic
`X³ + a₄ X + a₆` is irreducible and whose discriminant `Δ` is not a square in `ℚ`,
`ρ_{E,2} : G_ℚ →* GL₂(𝔽₂)` is surjective. -/
theorem surjective_galRepMod_two_of_irreducible_f (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ha₁ : E.a₁ = 0) (ha₂ : E.a₂ = 0) (ha₃ : E.a₃ = 0)
    (hirr : Irreducible (Polynomial.X ^ 3 + Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆))
    (hΔ : ¬ IsSquare E.Δ) :
    Function.Surjective (galRepMod E 2) := by
  classical
  let L := E.divisionField 2
  let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C E.a₄ * Polynomial.X + Polynomial.C E.a₆
  have htor_card :
      Nat.card (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ)) = 4 := by
    simpa using WeierstrassCurve.natCard_torsionBy (W := E⁄(SeparableClosure ℚ)) (n := (2 : ℤ))
      (by norm_num)
  have hfin_tor : Finite (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [htor_card]; norm_num)
  let := Fintype.ofFinite (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ))
  let Tnz := {P : AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ) // P ≠ 0}
  have hTnz_card : Fintype.card Tnz = 3 := by
    have htot : Fintype.card
        (AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ)) = 4 := by
      rw [← Nat.card_eq_fintype_card, htor_card]
    rw [Fintype.card_subtype_compl, htot, Fintype.card_unique]
  have hTnz_eq : ∀ P : Tnz,
      ∃ x : SeparableClosure ℚ, P.1.1.xCoord = x ∧ x ∈ L ∧
        Polynomial.aeval x f = 0 ∧ P.1.1.yCoord = 0 := by
    intro P
    have hP0 : (P.1 : (E⁄(SeparableClosure ℚ)).toAffine.Point) ≠ 0 :=
      fun h ↦ P.2 (Subtype.ext h)
    have hP2 : (2 : ℤ) • P.1.1 = 0 := P.1.2
    rw [two_zsmul] at hP2
    have hPneg : P.1.1 = -P.1.1 := eq_neg_of_add_eq_zero_left hP2
    rcases hp_cases : P.1.1 with _ | ⟨x, y, hxy⟩
    · exact absurd hp_cases hP0
    · have hneg_some := WeierstrassCurve.Affine.Point.neg_some hxy
      rw [hp_cases] at hPneg
      have hy_neg : y = (E⁄(SeparableClosure ℚ)).toAffine.negY x y := by
        injection hPneg.trans hneg_some with _ hy'
      have hy_eq : y = -y := by
        simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
          WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, ha₁, ha₃] using hy_neg
      have hy0 : y = 0 := by
        have h2y : (2 : SeparableClosure ℚ) * y = 0 := by linear_combination hy_eq
        exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
      have heqn := hxy.left
      simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, ha₁, ha₂, ha₃, map_zero, hy0,
        mul_zero, zero_mul, add_zero] at heqn
      have hroot : Polynomial.aeval x f = 0 := by
        simp only [f, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [zero_pow (by norm_num)] at heqn
        linear_combination -heqn
      have hxL : x ∈ L := by
        have hx' := WeierstrassCurve.xCoord_mem_divisionField (W := E) (m := 2)
          ((mem_torsionBy_congr (E⁄(SeparableClosure ℚ)) _ _ (2 : ℤ) P.1.1).mp P.1.2)
        rwa [hp_cases, WeierstrassCurve.Affine.Point.xCoord_some] at hx'
      exact ⟨x, by simp, hxL, hroot, by simp [hy0]⟩
  let x_L : Tnz → L := fun P ↦ ⟨(hTnz_eq P).choose, (hTnz_eq P).choose_spec.2.1⟩
  have hx_L_eq : ∀ P : Tnz, P.1.1.xCoord = ((x_L P : L) : SeparableClosure ℚ) :=
    fun P ↦ (hTnz_eq P).choose_spec.1
  have hx_L_inj : Function.Injective x_L := by
    intro P₁ P₂ h12
    have h₁ := (hTnz_eq P₁).choose_spec
    have h₂ := (hTnz_eq P₂).choose_spec
    have hx_eq : P₁.1.1.xCoord = P₂.1.1.xCoord :=
      (hx_L_eq P₁).trans
        ((congrArg (algebraMap L (SeparableClosure ℚ)) h12).trans (hx_L_eq P₂).symm)
    have hy_eq : P₁.1.1.yCoord = P₂.1.1.yCoord := h₁.2.2.2.trans h₂.2.2.2.symm
    apply Subtype.ext; apply Subtype.ext
    rcases hp1 : P₁.1.1 with _ | ⟨x₁, y₁, _⟩
    · exact absurd hp1 (fun h ↦ P₁.2 (Subtype.ext h))
    · rcases hp2 : P₂.1.1 with _ | ⟨x₂, y₂, _⟩
      · exact absurd hp2 (fun h ↦ P₂.2 (Subtype.ext h))
      · simp only [hp1, hp2, WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some] at hx_eq hy_eq
        subst hx_eq; subst hy_eq; rfl
  let e_Tnz : Fin 3 ≃ Tnz := (Fintype.equivFinOfCardEq hTnz_card).symm
  let r : Fin 3 → L := fun i ↦ x_L (e_Tnz i)
  have hr_inj : Function.Injective r := hx_L_inj.comp e_Tnz.injective
  have hr_root : ∀ i : Fin 3, Polynomial.aeval (r i) f = 0 := by
    intro i
    have hspec := (hTnz_eq (e_Tnz i)).choose_spec
    apply (algebraMap L (SeparableClosure ℚ)).injective
    rw [map_zero, ← hspec.2.2.1, ← Polynomial.aeval_algebraMap_apply]
    rfl
  have hdvd3 : 3 ∣ Module.finrank ℚ L := by
    have hr0_int : IsIntegral ℚ (r 0) := Algebra.IsIntegral.isIntegral (r 0)
    have hmin_eq : minpoly ℚ (r 0) = f :=
      Polynomial.eq_of_monic_of_associated (minpoly.monic hr0_int) (by simp only [f]; monicity!)
        ((minpoly.irreducible hr0_int).associated_of_dvd hirr (minpoly.dvd ℚ (r 0) (hr_root 0)))
    have hdeg : (minpoly ℚ (r 0)).natDegree = 3 := by
      rw [hmin_eq]; simp only [f]; compute_degree!
    have hfinrank : Module.finrank ℚ (IntermediateField.adjoin ℚ {r 0}) = 3 := by
      rw [IntermediateField.adjoin.finrank hr0_int, hdeg]
    rw [← hfinrank, ← IntermediateField.finrank_top' (F := ℚ) (E := L)]
    exact IntermediateField.finrank_dvd_of_le_right le_top
  let fL : Polynomial L := f.map (algebraMap ℚ L)
  let gL : Polynomial L :=
    (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
      (Polynomial.X - Polynomial.C (r 2))
  have hgL_expand : gL = Polynomial.X ^ 3 - Polynomial.C (r 0 + r 1 + r 2) * Polynomial.X ^ 2 +
      Polynomial.C (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) * Polynomial.X -
      Polynomial.C (r 0 * r 1 * r 2) := by
    dsimp only [gL]; simp only [map_add, map_mul]; ring
  have hfL_eq : fL = gL := by
    by_contra hne
    have hsub_ne : fL - gL ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : (fL - gL).natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [Polynomial.coeff_sub]
      by_cases hn3 : n = 3
      · subst hn3
        have hf3 : fL.coeff 3 = 1 := by simp [fL, f]
        have hg3 : gL.coeff 3 = 1 := by rw [hgL_expand]; compute_degree!
        rw [hf3, hg3, sub_self]
      · have hn_gt : 3 < n := by omega
        have hf_lt : fL.natDegree < n := lt_of_le_of_lt
          (Polynomial.natDegree_map_le.trans (by simp only [f]; compute_degree!)) hn_gt
        have hg_lt : gL.natDegree < n :=
          lt_of_le_of_lt (by simp only [gL]; compute_degree!) hn_gt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hf_lt,
          Polynomial.coeff_eq_zero_of_natDegree_lt hg_lt, sub_self]
    have hroots : ({r 0, r 1, r 2} : Finset L) ⊆ (fL - gL).roots.toFinset := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      have hev : ∀ i : Fin 3, Polynomial.eval (r i) fL = 0 := fun i ↦ by
        rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hr_root i
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [hev 0, gL]
      · rcases Finset.mem_insert.mp ha' with rfl | ha''
        · simp [hev 1, gL]
        · rw [Finset.mem_singleton] at ha''; subst ha''; simp [hev 2, gL]
    have h01 : r 0 ≠ r 1 := fun h ↦ absurd (hr_inj h) (by decide)
    have h02 : r 0 ≠ r 2 := fun h ↦ absurd (hr_inj h) (by decide)
    have h12 : r 1 ≠ r 2 := fun h ↦ absurd (hr_inj h) (by decide)
    have hcard3 : ({r 0, r 1, r 2} : Finset L).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hle := hcard3 ▸ (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le _)
    have hcr := Polynomial.card_roots' (fL - gL)
    omega
  have hcoeff : ∀ n, (fL.coeff n : L) = gL.coeff n := fun n ↦ congrArg (·.coeff n) hfL_eq
  have hc2 : r 0 + r 1 + r 2 = 0 := by
    have h := hcoeff 2
    simp only [fL, f, hgL_expand, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_map] at h
    norm_num at h
    linear_combination h
  have hc1 : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = algebraMap ℚ L E.a₄ := by
    have h := hcoeff 1
    simp only [fL, f, hgL_expand, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_map] at h
    norm_num at h
    exact h.symm
  have hc0 : r 0 * r 1 * r 2 = -algebraMap ℚ L E.a₆ := by
    have h := hcoeff 0
    simp only [fL, f, hgL_expand, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_map] at h
    norm_num at h
    change algebraMap ℚ L E.a₆ = -(r 0 * r 1 * r 2) at h
    linear_combination h
  let δ : L := (r 0 - r 1) * (r 1 - r 2) * (r 0 - r 2)
  have hΔ_eq : E.Δ = -16 * (4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₂, ha₃]; ring
  have hδ_sq : (4 * δ) ^ 2 = algebraMap ℚ L E.Δ := by
    have hdisc : δ ^ 2 = -4 * (algebraMap ℚ L E.a₄) ^ 3 - 27 * (algebraMap ℚ L E.a₆) ^ 2 := by
      have h6 : algebraMap ℚ L E.a₆ = -(r 0 * r 1 * r 2) := by rw [hc0, neg_neg]
      have hr2 : r 2 = -(r 0 + r 1) := eq_neg_of_add_eq_zero_right hc2
      dsimp [δ]; rw [← hc1, h6, hr2]; ring
    rw [hΔ_eq]
    simp only [map_mul, map_neg, map_add, map_pow, map_ofNat]
    linear_combination 16 * hdisc
  have hdvd2 : 2 ∣ Module.finrank ℚ L := by
    let α : L := 4 * δ
    have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have hmin_dvd : minpoly ℚ α ∣ Polynomial.X ^ 2 - Polynomial.C E.Δ :=
      minpoly.dvd ℚ α (by simp [α, hδ_sq])
    have hirr2 : Irreducible (Polynomial.X ^ 2 - Polynomial.C E.Δ : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by simp [Finset.mem_Icc]) fun r hr ↦ ?_
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hr
      exact hΔ ⟨r, by rw [← sq]; exact hr.symm⟩
    have hmin_eq2 : minpoly ℚ α = Polynomial.X ^ 2 - Polynomial.C E.Δ :=
      Polynomial.eq_of_monic_of_associated (minpoly.monic hα_int)
        (Polynomial.monic_X_pow_sub_C E.Δ (by norm_num))
        ((minpoly.irreducible hα_int).associated_of_dvd hirr2 hmin_dvd)
    have hdeg : (minpoly ℚ α).natDegree = 2 := by rw [hmin_eq2, Polynomial.natDegree_X_pow_sub_C]
    have hfinrank : Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 2 := by
      rw [IntermediateField.adjoin.finrank hα_int, hdeg]
    rw [← hfinrank, ← IntermediateField.finrank_top' (F := ℚ) (E := L)]
    exact IntermediateField.finrank_dvd_of_le_right le_top
  have hdvd6 : 6 ∣ Module.finrank ℚ L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hdvd2 hdvd3
  have hgal_eq : Nat.card Gal(L/ℚ) = Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
  have hGL_card : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
    TauCeti.natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)
  have hgal_le : Nat.card Gal(L/ℚ) ≤ 6 :=
    hGL_card ▸ Nat.card_le_card_of_injective _ (galRepDivisionField_injective E 2)
  have hgal_card : Nat.card Gal(L/ℚ) = 6 :=
    le_antisymm hgal_le (Nat.le_of_dvd (hgal_eq ▸ Module.finrank_pos) (hgal_eq ▸ hdvd6))
  let := Fintype.ofFinite Gal(L/ℚ)
  have hdiv_surj : Function.Surjective (galRepDivisionField E 2) :=
    ((Fintype.bijective_iff_injective_and_card (galRepDivisionField E 2)).mpr
      ⟨galRepDivisionField_injective E 2, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hgal_card, hGL_card]⟩).2
  intro M
  obtain ⟨τ, rfl⟩ := hdiv_surj M
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
  exact ⟨σ, (DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E 2) σ).symm⟩

/-- `galRepMod localWitness368b1 2` is surjective onto `GL₂(𝔽₂)`. -/
theorem localWitness368b1_surjective_two :
    Function.Surjective (galRepMod localWitness368b1 2) := by
  refine surjective_galRepMod_two_of_irreducible_f localWitness368b1 rfl rfl rfl ?_ ?_
  · convert irreducible_X_pow_three_sub_X_sub_one using 1
    simp only [localWitness368b1_def, map_neg, map_one]; ring
  · have hΔ : localWitness368b1.Δ = -368 := by
      rw [localWitness368b1_def]
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    rintro ⟨r, hr⟩; linarith [mul_self_nonneg r]

/-- Concrete non-vacuity instance of `Lemma \ref{local}`: for `368b1` (`y² = x³ - x - 1`) at
`ℓ = 2`, the prime set `{p : gcd(2, p - 1, #E(𝔽_p)) = 1}` has natural density `1 / 3`. -/
theorem localWitness368b1_localDensity_two :
    NumberField.Set.HasNaturalDensity (localCoprimePrimeSet localWitness368b1 2) (1 / 3) := by
  have h := hasNaturalDensity_localCoprimePrimeSet localWitness368b1 Nat.prime_two
    localWitness368b1_surjective_two
  rwa [show localDensity 2 = 1 / 3 by rw [localDensity_def]; norm_num] at h

end NonVacuityWitness

end

end

end Papers.arxiv_2111_02562
