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

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2111_02562.Defs

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Algebra.Squarefree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.Data.ZMod.Divisibility
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import TauCeti.FieldTheory.GaloisGroups.Parity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.QuadraticCharacter
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Serre's Signature, Serre's Subgroup Condition, and the `-3n²` Example (`arXiv:2111.02562`)

This file formalizes Section 4 of Nuno Arala,
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`):

1. **Action of `G_ℚ` on `√Δ` via `sgn(ρ_{E,2}(σ))`**: `sqrtΔ_mem_divisionField_two` and
   `sigma_sqrtΔ_eq_sgnGL2F2` (`main.tex:513-517`).
2. **Action of `G_ℚ` on `√Δ` via `χ(det(ρ_{E,D}(σ)))`**: `sigma_sqrtΔ_eq_serreChar` and
   `sgnGL2F2_eq_serreChar_det` (`main.tex:518-532`).
3. **Serre's index-2 condition and prime surjectivity (`Proposition \ref{serreprop}`)**:
   `index_serreSubgroupMod_eq_two`, `serreprop_part_i`, `serreprop_part_ii`, `serreprop_adelic`,
   and `IsSerreCurve.surjective_galRepMod_prime` (`main.tex:480-536`).
4. **The `-3n²` entanglement example (`Example \ref{-3n2}`) and non-vacuity witnesses**:
   `deltaFinset_two_three_eq`, `quadField_le_inf_divisionField_of_Δ_eq_neg_three_mul_sq`,
   `entanglementFactor_neg_three_mul_deltaFinset_eq`, `neg_three_sq_good_pair_ratio`, and
   witnesses `witnessCurve27a1` (`D ≡ 1 (mod 4)`) and `witnessCurve64a1` (`D ≡ 0 (mod 4)`).
-/

namespace Papers.arxiv_2111_02562

open Polynomial TauCeti WeierstrassCurve
open scoped Papers.arxiv_2111_02562

public section

noncomputable section

/-! ### 1. Action of `G_ℚ` on `√Δ` via `sgn(ρ_{E,2}(σ))` -/

section SgnAction

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private abbrev charNeTwoModel : WeierstrassCurve ℚ :=
  E.toCharNeTwoNF • E

omit [E.IsElliptic] in
private theorem charNeTwoModel_Δ : (charNeTwoModel E).Δ = E.Δ := by
  rw [charNeTwoModel, WeierstrassCurve.variableChange_Δ]
  have hu : E.toCharNeTwoNF.u = 1 := rfl
  rw [hu, inv_one, Units.val_one, one_pow, one_mul]

private instance isElliptic_charNeTwoModel : (charNeTwoModel E).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, charNeTwoModel_Δ]
  exact E.isUnit_Δ

private instance isCharNeTwoNF_charNeTwoModel : (charNeTwoModel E).IsCharNeTwoNF :=
  E.toCharNeTwoNF_spec

omit [E.IsElliptic] in
private theorem charNeTwoModel_f_map_eq :
    (charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ)) =
      ((charNeTwoModel E)⁄(SeparableClosure ℚ)).toAffine.f := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  rfl

private theorem charNeTwoModel_f_splits :
    ((charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
  IsSepClosed.splits_codomain _ (charNeTwoModel E).toAffine.separable_f

private theorem torsionAction_torsionBasis (N : ℕ) [NeZero N]
    (σ : AbsoluteGaloisGroup ℚ) (j : Fin 2) :
    torsionActionLinearEquiv E N σ (torsionBasis E N j) =
      ∑ i : Fin 2, (galRepMod E N σ i j) • torsionBasis E N i := by
  calc
    torsionActionLinearEquiv E N σ (torsionBasis E N j)
        = ∑ i : Fin 2,
            ((torsionBasis E N).repr
              (torsionActionLinearEquiv E N σ (torsionBasis E N j)) i) •
              torsionBasis E N i :=
          ((torsionBasis E N).sum_repr _).symm
    _ = ∑ i : Fin 2, (galRepMod E N σ i j) • torsionBasis E N i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [galRepMod_eq_toGL, Module.Basis.coe_toGL, LinearMap.toMatrix_apply]
          rfl

private def twoTorsionPt (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    AddSubgroup.torsionBy (E⁄(SeparableClosure ℚ)).toAffine.Point (2 : ℤ) :=
  v.1 0 • torsionBasis E 2 0 + v.1 1 • torsionBasis E 2 1

private theorem twoTorsionPt_ne_zero (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    (twoTorsionPt E v : (E⁄(SeparableClosure ℚ)).toAffine.Point) ≠ 0 := by
  intro h0
  have hsub : twoTorsionPt E v = 0 := Subtype.ext h0
  have hrep := congrArg (torsionBasis E 2).repr hsub
  simp only [twoTorsionPt, map_add, map_smul, Module.Basis.repr_self, map_zero] at hrep
  apply v.2; ext i
  fin_cases i
  · have h := congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 0) hrep; simpa using h
  · have h := congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 1) hrep; simpa using h

private theorem twoTorsionPt_equiv (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    ∃ (x : (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ))
      (hns : ((charNeTwoModel E)⁄(SeparableClosure ℚ)).toAffine.Nonsingular
        (x : SeparableClosure ℚ) 0),
      (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm
        (twoTorsionPt E v).1 = Affine.Point.some (x : SeparableClosure ℚ) 0 hns := by
  let e := E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF
  let Q := e.symm (twoTorsionPt E v).1
  have hQne : Q ≠ 0 := by
    intro h0
    apply twoTorsionPt_ne_zero E v
    have h1 := congrArg e h0
    simp only [Q, AddEquiv.apply_symm_apply, map_zero] at h1
    exact h1
  have hQ2 : (2 : ℕ) • Q = 0 := by
    have ht : (2 : ℤ) • (twoTorsionPt E v).1 = 0 := (twoTorsionPt E v).2
    have h2 : (2 : ℤ) • Q = 0 := by
      dsimp [Q]
      rw [← map_zsmul, ht, map_zero]
    rwa [← natCast_zsmul Q 2]
  cases hQ : Q with
  | zero => exact absurd hQ hQne
  | some x y hns =>
    have hy : y = 0 := by
      have h2S : (2 : SeparableClosure ℚ) ≠ 0 := by norm_num
      have hQ2' : (2 : ℕ) • Affine.Point.some x y hns = 0 := by simpa [hQ] using hQ2
      exact WeierstrassCurve.y_eq_zero_of_order_two h2S hns hQ2'
    subst hy
    have heval : ((charNeTwoModel E)⁄(SeparableClosure ℚ)).toAffine.f.eval x = 0 := by
      have heq := ((charNeTwoModel E)⁄(SeparableClosure ℚ)).toAffine.equation_iff_eval_f_eq_sq x 0
      rw [heq.mp hns.1]
      ring
    have hmem : x ∈ (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ) := by
      rw [Polynomial.mem_rootSet]
      refine ⟨(charNeTwoModel E).toAffine.f_ne_zero, ?_⟩
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        charNeTwoModel_f_map_eq E] using heval
    exact ⟨⟨x, hmem⟩, hns, hQ⟩

private def rootOfTwoTorsion (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ) :=
  Classical.choose (twoTorsionPt_equiv E v)

private theorem rootOfTwoTorsion_spec (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    ∃ hns : ((charNeTwoModel E)⁄(SeparableClosure ℚ)).toAffine.Nonsingular
      (rootOfTwoTorsion E v : SeparableClosure ℚ) 0,
      (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm
        (twoTorsionPt E v).1 =
        Affine.Point.some (rootOfTwoTorsion E v : SeparableClosure ℚ) 0 hns :=
  Classical.choose_spec (twoTorsionPt_equiv E v)

private theorem rootOfTwoTorsion_injective :
    Function.Injective (rootOfTwoTorsion E) := by
  intro v₁ v₂ hv
  obtain ⟨hns₁, h₁⟩ := rootOfTwoTorsion_spec E v₁
  obtain ⟨hns₂, h₂⟩ := rootOfTwoTorsion_spec E v₂
  have hval : (rootOfTwoTorsion E v₁ : SeparableClosure ℚ) =
      (rootOfTwoTorsion E v₂ : SeparableClosure ℚ) := congrArg Subtype.val hv
  have hpt :
      (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm
        (twoTorsionPt E v₁).1 =
      (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm
        (twoTorsionPt E v₂).1 := by
    simp only [h₁, h₂, hval]
  have hp : (twoTorsionPt E v₁).1 = (twoTorsionPt E v₂).1 :=
    (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm.injective hpt
  have hp' : twoTorsionPt E v₁ = twoTorsionPt E v₂ := Subtype.ext hp
  have hrep := congrArg (torsionBasis E 2).repr hp'
  simp only [twoTorsionPt, map_add, map_smul, Module.Basis.repr_self] at hrep
  apply Subtype.ext; ext i
  fin_cases i
  · have h := congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 0) hrep; simpa using h
  · have h := congrArg (fun f : Fin 2 →₀ ZMod 2 ↦ f 1) hrep; simpa using h

private def rootOfTwoTorsionEquiv :
    {v : Fin 2 → ZMod 2 // v ≠ 0} ≃
      (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ) :=
  have : Fact ((charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    ⟨charNeTwoModel_f_splits E⟩
  have hcard : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} =
      Fintype.card ((charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ)) := by
    rw [Polynomial.card_rootSet_eq_natDegree (charNeTwoModel E).toAffine.separable_f Fact.out,
      (charNeTwoModel E).toAffine.natDegree_f]
    decide
  Equiv.ofBijective (rootOfTwoTorsion E)
    ((Fintype.bijective_iff_injective_and_card (rootOfTwoTorsion E)).mpr
      ⟨rootOfTwoTorsion_injective E, hcard⟩)

private theorem twoTorsionPt_nonzeroVecPerm (σ : AbsoluteGaloisGroup ℚ)
    (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    twoTorsionPt E (nonzeroVecPerm (galRepMod E 2 σ) v) =
      torsionActionLinearEquiv E 2 σ (twoTorsionPt E v) := by
  have h0 : (nonzeroVecPerm (galRepMod E 2 σ) v).1 0 =
      galRepMod E 2 σ 0 0 * v.1 0 + galRepMod E 2 σ 0 1 * v.1 1 := by
    rw [nonzeroVecPerm_apply_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (nonzeroVecPerm (galRepMod E 2 σ) v).1 1 =
      galRepMod E 2 σ 1 0 * v.1 0 + galRepMod E 2 σ 1 1 * v.1 1 := by
    rw [nonzeroVecPerm_apply_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [twoTorsionPt, h0, h1, twoTorsionPt, map_add, map_smul, map_smul,
    torsionAction_torsionBasis E 2 σ 0, torsionAction_torsionBasis E 2 σ 1,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [add_smul, smul_add, mul_smul]
  rw [smul_comm (v.1 0), smul_comm (v.1 0), smul_comm (v.1 1), smul_comm (v.1 1)]
  abel

private theorem rootOfTwoTorsion_nonzeroVecPerm (σ : AbsoluteGaloisGroup ℚ)
    (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    (rootOfTwoTorsion E (nonzeroVecPerm (galRepMod E 2 σ) v) : SeparableClosure ℚ) =
      σ (rootOfTwoTorsion E v : SeparableClosure ℚ) := by
  obtain ⟨hns₁, h₁⟩ := rootOfTwoTorsion_spec E (nonzeroVecPerm (galRepMod E 2 σ) v)
  obtain ⟨hns₀, h₀⟩ := rootOfTwoTorsion_spec E v
  have hact : (twoTorsionPt E (nonzeroVecPerm (galRepMod E 2 σ) v)).1 =
      Affine.Point.map σ.toAlgHom (twoTorsionPt E v).1 := by
    rw [twoTorsionPt_nonzeroVecPerm, torsionActionLinearEquiv_apply_coe]
  have hmap := congrArg
    (E.pointEquivVariableChange (SeparableClosure ℚ) E.toCharNeTwoNF).symm hact
  rw [h₁, ← WeierstrassCurve.map_pointEquivVariableChange_symm, h₀,
    Affine.Point.map_some] at hmap
  exact (Affine.Point.some.injEq _ _ _ _ _ _).mp hmap |>.1

private theorem gal_sign_charNeTwoModel_eq_sgnGL2F2 (σ : AbsoluteGaloisGroup ℚ)
    [Fact ((charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ))).Splits] :
    Polynomial.Gal.sign (charNeTwoModel E).toAffine.f
        (Polynomial.Gal.restrict (charNeTwoModel E).toAffine.f (SeparableClosure ℚ) σ) =
      sgnGL2F2 (galRepMod E 2 σ) := by
  let e := rootOfTwoTorsionEquiv E
  have hcongr : e.permCongr (nonzeroVecPerm (galRepMod E 2 σ)) =
      Polynomial.Gal.galActionHom (charNeTwoModel E).toAffine.f (SeparableClosure ℚ)
        (Polynomial.Gal.restrict (charNeTwoModel E).toAffine.f (SeparableClosure ℚ) σ) := by
    ext1 x
    obtain ⟨v, rfl⟩ := e.surjective x
    apply Subtype.ext
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [Polynomial.Gal.galActionHom_restrict]
    dsimp [e, rootOfTwoTorsionEquiv]
    exact rootOfTwoTorsion_nonzeroVecPerm E σ v
  rw [sgnGL2F2_apply, ← Equiv.Perm.sign_permCongr e, hcongr,
    Polynomial.Gal.sign_galActionHom]

private theorem exists_rat_mul_discrSqrt_eq_sqrtΔ :
    ∃ (e : Fin (charNeTwoModel E).toAffine.f.natDegree ≃
        (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ))
      (c : ℚ), (c = 4 ∨ c = -4) ∧
        sqrtΔ E = algebraMap ℚ (SeparableClosure ℚ) c * TauCeti.discrSqrt e := by
  have : Fact ((charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    ⟨charNeTwoModel_f_splits E⟩
  let e : Fin (charNeTwoModel E).toAffine.f.natDegree ≃
      (charNeTwoModel E).toAffine.f.rootSet (SeparableClosure ℚ) :=
    (Fintype.equivFinOfCardEq (Polynomial.card_rootSet_eq_natDegree
      (charNeTwoModel E).toAffine.separable_f Fact.out)).symm
  have hsq : (4 * TauCeti.discrSqrt e) ^ 2 = (sqrtΔ E) ^ 2 := by
    rw [mul_pow, (charNeTwoModel E).toAffine.monic_f.discrSqrt_sq e, sqrtΔ_sq,
      ← charNeTwoModel_Δ E, (charNeTwoModel E).toAffine.Δ_eq_sixteen_mul_discr_f]
    simp only [map_mul, map_ofNat]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h | h
  · exact ⟨e, 4, Or.inl rfl, by simpa using h⟩
  · exact ⟨e, -4, Or.inr rfl, by simpa using h⟩

/-- `σ ∈ G_ℚ` acts on `√Δ` via multiplication by `sgn(ρ_{E,2}(σ))` (`main.tex:513-517`). -/
theorem sigma_sqrtΔ_eq_sgnGL2F2 (σ : AbsoluteGaloisGroup ℚ) :
    σ (sqrtΔ E) = ((sgnGL2F2 (galRepMod E 2 σ) : ℤ) : ℚ) * sqrtΔ E := by
  have : Fact ((charNeTwoModel E).toAffine.f.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    ⟨charNeTwoModel_f_splits E⟩
  obtain ⟨e, c, _, hsqrt⟩ := exists_rat_mul_discrSqrt_eq_sqrtΔ E
  rw [hsqrt, map_mul, AlgEquiv.commutes, AlgEquiv.map_discrSqrt,
    gal_sign_charNeTwoModel_eq_sgnGL2F2 E σ]
  simp only [Units.smul_def, zsmul_eq_mul, eq_ratCast, Rat.cast_intCast]
  ring

/-- `√Δ` lies in the `2`-division field `ℚ(E[2])` (`main.tex:454`). -/
theorem sqrtΔ_mem_divisionField_two : sqrtΔ E ∈ E.divisionField 2 := by
  rw [← IntermediateField.fixedField_fixingSubgroup (E.divisionField 2)]
  intro σ
  have hker : σ.1 ∈ (galRepMod E 2).ker := by
    rw [ker_galRepMod_eq_fixingSubgroup E 2]
    exact σ.2
  rw [MonoidHom.mem_ker] at hker
  change σ.1 (sqrtΔ E) = sqrtΔ E
  rw [sigma_sqrtΔ_eq_sgnGL2F2 E σ.1, hker, map_one, Units.val_one, Int.cast_one,
    Rat.cast_one, one_mul]

end SgnAction

/-! ### 2. Action of `G_ℚ` on `√Δ` via `χ(det(ρ_{E,D}(σ)))` -/

section SerreCharAction

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `σ ∈ G_ℚ` acts on `√Δ` via multiplication by `χ(det(ρ_{E,D}(σ)))` (`main.tex:518-530`). -/
theorem sigma_sqrtΔ_eq_serreChar (σ : AbsoluteGaloisGroup ℚ) :
    σ (sqrtΔ E) =
      ((serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det :
          ZMod (quadDiscr E).natAbs) : ℤ) : ℚ) * sqrtΔ E := by
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_mem_divisionField E (quadDiscr E).natAbs
  let ζ : SeparableClosure ℚ := ζ₀
  have hζ : IsPrimitiveRoot ζ (quadDiscr E).natAbs :=
    hζ₀.map_of_injective (E.divisionField (quadDiscr E).natAbs).val.injective
  let g := DirichletCharacter.gaussSumOfPrimitiveRoot (serreChar E) hζ
  obtain ⟨q, hq, hqsq⟩ := exists_rat_mul_sqrtΔ_sq_eq_quadDiscr E
  have hgsq : g ^ 2 = ((quadDiscr E : ℚ) : SeparableClosure ℚ) := by
    dsimp [g]
    rw [serreChar_def E,
      TauCeti.Multiquadratic.gaussSumOfPrimitiveRoot_fundamentalDiscriminantChar_sq
        (isFundamentalDiscr_quadDiscr E) hζ]
    simp
  have hsq : (algebraMap ℚ (SeparableClosure ℚ) q * sqrtΔ E) ^ 2 = g ^ 2 :=
    hqsq.trans hgsq.symm
  have haut : (hζ.autToPow ℚ σ : ZMod (quadDiscr E).natAbs) =
      (galRepMod E (quadDiscr E).natAbs σ).det := by
    have h1 : ζ ^ (hζ.autToPow ℚ σ : ZMod (quadDiscr E).natAbs).val =
        ζ ^ ((galRepMod E (quadDiscr E).natAbs σ).det : ZMod (quadDiscr E).natAbs).val := by
      rw [hζ.autToPow_spec ℚ σ, galRepMod_det_pow E (quadDiscr E).natAbs σ hζ.pow_eq_one]
    have hmod := (hζ.isOfFinOrder (NeZero.ne (quadDiscr E).natAbs)).pow_eq_pow_iff_modEq.mp h1
    rw [← hζ.eq_orderOf] at hmod
    rw [← ZMod.natCast_zmod_val ((hζ.autToPow ℚ σ : (ZMod (quadDiscr E).natAbs)ˣ) :
        ZMod (quadDiscr E).natAbs),
      ← ZMod.natCast_zmod_val ((galRepMod E (quadDiscr E).natAbs σ).det :
        ZMod (quadDiscr E).natAbs)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hgmap : σ g =
      ((serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det :
        ZMod (quadDiscr E).natAbs) : ℤ) : SeparableClosure ℚ) * g := by
    rw [DirichletCharacter.map_gaussSumOfPrimitiveRoot, haut,
      MulChar.inv_apply_eq_inv, MulChar.ringHomComp_apply]
    let u := (serreChar E).toUnitHom (galRepMod E (quadDiscr E).natAbs σ).det
    have hu_eq : (serreChar E) ((galRepMod E (quadDiscr E).natAbs σ).det :
        ZMod (quadDiscr E).natAbs) = (u : ℤ) := (MulChar.coe_toUnitHom _ _).symm
    have hinv : Ring.inverse (Int.castRingHom (SeparableClosure ℚ) (u : ℤ)) =
        ((u : ℤ) : SeparableClosure ℚ) := by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [hu_eq, hinv]
  have hq0 : algebraMap ℚ (SeparableClosure ℚ) q ≠ 0 := (_root_.map_ne_zero _).mpr hq
  let χval : SeparableClosure ℚ :=
    ((serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det :
      ZMod (quadDiscr E).natAbs) : ℤ) : ℚ)
  have h_act : σ (algebraMap ℚ (SeparableClosure ℚ) q * sqrtΔ E) =
      χval * (algebraMap ℚ (SeparableClosure ℚ) q * sqrtΔ E) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hrel | hrel
    · rw [hrel, hgmap]; simp [χval]
    · rw [hrel, map_neg, hgmap]; simp [χval]
  have hstep : algebraMap ℚ (SeparableClosure ℚ) q * σ (sqrtΔ E) =
      algebraMap ℚ (SeparableClosure ℚ) q * (χval * sqrtΔ E) := by
    conv_lhs => rw [← AlgEquiv.commutes σ q, ← map_mul]
    rw [h_act]; ring
  exact mul_left_cancel₀ hq0 hstep

/-- For every `σ ∈ G_ℚ`, `χ(det(ρ_{E,D}(σ))) = sgn(ρ_{E,2}(σ))` (`main.tex:531-532`). -/
theorem sgnGL2F2_eq_serreChar_det (σ : AbsoluteGaloisGroup ℚ) :
    serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det : ZMod (quadDiscr E).natAbs) =
      (sgnGL2F2 (galRepMod E 2 σ) : ℤ) := by
  have h1 := sigma_sqrtΔ_eq_serreChar E σ
  have h2 := sigma_sqrtΔ_eq_sgnGL2F2 E σ
  have hmul : (((serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det :
        ZMod (quadDiscr E).natAbs) : ℤ) : ℚ) : SeparableClosure ℚ) * sqrtΔ E =
      (((sgnGL2F2 (galRepMod E 2 σ) : ℤ) : ℚ) : SeparableClosure ℚ) * sqrtΔ E := by
    simpa [eq_ratCast] using h1.symm.trans h2
  have hq : (((serreChar E ((galRepMod E (quadDiscr E).natAbs σ).det :
        ZMod (quadDiscr E).natAbs) : ℤ) : ℚ) : SeparableClosure ℚ) =
      (((sgnGL2F2 (galRepMod E 2 σ) : ℤ) : ℚ) : SeparableClosure ℚ) :=
    mul_right_cancel₀ (sqrtΔ_ne_zero E) hmul
  exact Int.cast_injective (Rat.cast_injective hq)

end SerreCharAction

/-! ### 3. Serre's Index-2 Condition and Surjectivity at Primes (`Proposition \ref{serreprop}`) -/

section SerreProp

private def transvectionGL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (0 : R) else 1
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : R) else if i = j then 1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem det_transvectionGL (R : Type*) [CommRing R] :
    (transvectionGL R).det = 1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [transvectionGL]

private theorem map_transvectionGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (transvectionGL R) = transvectionGL S := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [transvectionGL]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := z.val_lt
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
  · left; exact ZMod.val_injective 2 (h.trans h0.symm)
  · right; exact ZMod.val_injective 2 (h.trans h1.symm)

private lemma zmod2_two : (2 : ZMod 2) = 0 := by decide

private def vecF2_0 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
  ⟨fun i ↦ if i = 0 then 1 else 0, fun h ↦ by simpa using congrFun h 0⟩

private def vecF2_1 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
  ⟨fun i ↦ if i = 1 then 1 else 0, fun h ↦ by simpa using congrFun h 1⟩

private def vecF2_2 : {v : Fin 2 → ZMod 2 // v ≠ 0} :=
  ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩

private theorem vecF2_01 : vecF2_0 ≠ vecF2_1 :=
  fun h ↦ by simpa [vecF2_0, vecF2_1] using congrFun (congrArg Subtype.val h) 0

private theorem vecF2_02 : vecF2_0 ≠ vecF2_2 :=
  fun h ↦ by simpa [vecF2_0, vecF2_2] using congrFun (congrArg Subtype.val h) 1

private theorem vecF2_12 : vecF2_1 ≠ vecF2_2 :=
  fun h ↦ by simpa [vecF2_1, vecF2_2] using congrFun (congrArg Subtype.val h) 0

private theorem vecF2_cases (v : {v : Fin 2 → ZMod 2 // v ≠ 0}) :
    v = vecF2_0 ∨ v = vecF2_1 ∨ v = vecF2_2 := by
  rcases v with ⟨f, hf⟩
  rcases zmod2_eq_zero_or_one (f 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (f 1) with h1 | h1
  · exfalso; apply hf; ext j; fin_cases j <;> assumption
  · right; left; apply Subtype.ext; ext j; fin_cases j <;> simp [vecF2_1, h0, h1]
  · left; apply Subtype.ext; ext j; fin_cases j <;> simp [vecF2_0, h0, h1]
  · right; right; apply Subtype.ext; ext j; fin_cases j <;> simp [vecF2_2, h0, h1]

private theorem sgnGL2F2_transvectionGL : sgnGL2F2 (transvectionGL (ZMod 2)) = -1 := by
  have hperm : nonzeroVecPerm (transvectionGL (ZMod 2)) = Equiv.swap vecF2_1 vecF2_2 := by
    ext v i
    rcases vecF2_cases v with rfl | rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne vecF2_01 vecF2_02]
      fin_cases i <;> simp [transvectionGL, Matrix.mulVec, dotProduct, vecF2_0]
    · rw [Equiv.swap_apply_left]
      fin_cases i <;> simp [transvectionGL, Matrix.mulVec, dotProduct, vecF2_1, vecF2_2]
    · rw [Equiv.swap_apply_right]
      fin_cases i
      · simp [transvectionGL, Matrix.mulVec, dotProduct, vecF2_1, vecF2_2, zmod2_two]
      · simp [transvectionGL, Matrix.mulVec, dotProduct, vecF2_1, vecF2_2]
  rw [sgnGL2F2_apply, hperm, Equiv.Perm.sign_swap vecF2_12]

private theorem index_ker_eq_two_of_exists_neg_one {G : Type*} [Group G] (f : G →* ℤˣ)
    {a : G} (ha : f a = -1) : f.ker.index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨a, ?_, fun b ↦ ?_⟩
  · simp [MonoidHom.mem_ker, ha]
  · rcases Int.units_eq_one_or (f b) with hb | hb
    · right; exact hb
    · left; simp [MonoidHom.mem_ker, map_mul, hb, ha]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- For every `N` divisible by `|D|` and `2`, `serreSubgroupMod E hD h2` has index `2`
in `GL₂(ℤ/Nℤ)` (`main.tex:484-490, 533`). -/
theorem index_serreSubgroupMod_eq_two {N : ℕ} (hD : (quadDiscr E).natAbs ∣ N) (h2 : 2 ∣ N) :
    (serreSubgroupMod E hD h2).index = 2 := by
  rw [serreSubgroupMod_def]
  refine index_ker_eq_two_of_exists_neg_one (serreModChar E hD h2)
    (a := transvectionGL (ZMod N)) ?_
  rw [serreModChar_apply, map_transvectionGL, map_transvectionGL, det_transvectionGL,
    map_one, one_mul, sgnGL2F2_transvectionGL]

theorem two_dvd_quadDiscr_of_mod_four_eq_zero (h : quadDiscr E % 4 = 0) :
    2 ∣ (quadDiscr E).natAbs := by
  have h2 : (2 : ℤ) ∣ quadDiscr E :=
    dvd_trans (by decide : (2 : ℤ) ∣ 4) (Int.dvd_of_emod_eq_zero h)
  exact Int.natCast_dvd.mp h2

private theorem serreprop_mod_general {N : ℕ} [NeZero N] (hD : (quadDiscr E).natAbs ∣ N)
    (h2 : 2 ∣ N) :
    (galRepMod E N).range ≤ serreSubgroupMod E hD h2 ∧ (serreSubgroupMod E hD h2).index = 2 := by
  refine ⟨?_, index_serreSubgroupMod_eq_two E hD h2⟩
  rintro _ ⟨σ, rfl⟩
  rw [mem_serreSubgroupMod_iff]
  have hD' := DFunLike.congr_fun
    (galRepMod_comp_castHom E (M := (quadDiscr E).natAbs) (N := N) hD) σ
  have h2' := DFunLike.congr_fun (galRepMod_comp_castHom E (M := 2) (N := N) h2) σ
  rw [MonoidHom.comp_apply] at hD' h2'
  rw [hD', h2']
  exact sgnGL2F2_eq_serreChar_det E σ

/-- Proposition `serreprop`, part (i): if `D ≡ 0 (mod 4)`, then `ρ_{E,D}(G_ℚ)` is contained in
the index-`2` subgroup `{M ∈ GL₂(ℤ/Dℤ) : χ(det M) = sgn(M mod 2)}` (`main.tex:484-486`). -/
theorem serreprop_part_i (h : quadDiscr E % 4 = 0) :
    (galRepMod E (quadDiscr E).natAbs).range ≤
      serreSubgroupMod E dvd_rfl (two_dvd_quadDiscr_of_mod_four_eq_zero E h) ∧
    (serreSubgroupMod E dvd_rfl (two_dvd_quadDiscr_of_mod_four_eq_zero E h)).index = 2 :=
  serreprop_mod_general E dvd_rfl (two_dvd_quadDiscr_of_mod_four_eq_zero E h)

private instance instNeZeroTwoMulQuadDiscr : NeZero (2 * (quadDiscr E).natAbs) :=
  ⟨mul_ne_zero (by norm_num) (NeZero.ne (quadDiscr E).natAbs)⟩

/-- Proposition `serreprop`, part (ii): if `D ≡ 1 (mod 4)`, then `ρ_{E,2D}(G_ℚ)` is contained
in the index-`2` subgroup `{M ∈ GL₂(ℤ/2Dℤ) : χ(det M) = sgn(M mod 2)}` (`main.tex:487-489`). -/
theorem serreprop_part_ii (_h : quadDiscr E % 4 = 1) :
    (galRepMod E (2 * (quadDiscr E).natAbs)).range ≤
      serreSubgroupMod E (dvd_mul_left _ _) (dvd_mul_right _ _) ∧
    (serreSubgroupMod E (dvd_mul_left _ _) (dvd_mul_right _ _)).index = 2 :=
  serreprop_mod_general E (dvd_mul_left _ _) (dvd_mul_right _ _)

/-- The Serre subgroup `serreSubgroup E` has index `2` in `GL₂(ℤ̂)` (`main.tex:496-498`). -/
theorem index_serreSubgroup_eq_two : (serreSubgroup E).index = 2 := by
  rw [serreSubgroup_def]
  refine index_ker_eq_two_of_exists_neg_one (serreAdelicChar E)
    (a := transvectionGL (Additive zHat.{0})) ?_
  rw [serreAdelicChar_apply, map_transvectionGL, map_transvectionGL, det_transvectionGL,
    map_one, one_mul, sgnGL2F2_transvectionGL]

/-- Adelic form of Proposition `serreprop`: `ρ_E(G_ℚ) ≤ G_E` and `[GL₂(ℤ̂) : G_E] = 2`
(`main.tex:491-498`, equation `serrecond`). -/
theorem serreprop_adelic :
    (galRepAdelic E).range ≤ serreSubgroup E ∧ (serreSubgroup E).index = 2 := by
  refine ⟨?_, index_serreSubgroup_eq_two E⟩
  rintro _ ⟨σ, rfl⟩
  have hD : Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) (galRepAdelic E σ) =
      galRepMod E (quadDiscr E).natAbs σ :=
    (DFunLike.congr_fun (galRepMod_eq_map_galRepAdelic E (quadDiscr E).natAbs) σ).symm
  have h2 : Matrix.GeneralLinearGroup.map (zHatToZMod 2) (galRepAdelic E σ) =
      galRepMod E 2 σ :=
    (DFunLike.congr_fun (galRepMod_eq_map_galRepAdelic E 2) σ).symm
  rw [mem_serreSubgroup_iff, hD, h2]
  exact sgnGL2F2_eq_serreChar_det E σ

private lemma map_zHatToZMod_galRepAdelic (N : ℕ) [NeZero N] (σ : AbsoluteGaloisGroup ℚ) :
    Matrix.GeneralLinearGroup.map (zHatToZMod N) (galRepAdelic E σ) = galRepMod E N σ :=
  (DFunLike.congr_fun (galRepMod_eq_map_galRepAdelic E N) σ).symm

private lemma gl_castHom_det_coe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : GL (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.map f M).det : S) = f (M.det : R) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
  exact (RingHom.map_det f (M : Matrix (Fin 2) (Fin 2) R)).symm

private lemma gl_map_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : GL (Fin 2) R) :
    (Matrix.GeneralLinearGroup.map φ M).det = Units.map φ.toMonoidHom M.det :=
  Units.ext (gl_castHom_det_coe φ M)

private def glOfPadicPi (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]) :
    GL (Fin 2) (Additive zHat.{0}) :=
  Matrix.GeneralLinearGroup.mapEquiv (Fin 2) zHat.ringEquivPiPadicInt.{0}.symm
    ((Matrix.GeneralLinearGroup.piEquiv (n := Fin 2)
      (R := fun ℓ : Nat.Primes ↦ ℤ_[ℓ])).symm f)

private theorem component_glOfPadicPi (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {p : ℕ} [Fact p.Prime] :
    Matrix.GeneralLinearGroup.map (zHat.component.{0} p) (glOfPadicPi f) = f ⟨p, Fact.out⟩ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [glOfPadicPi, Matrix.GeneralLinearGroup.map_apply,
    Matrix.GeneralLinearGroup.coe_mapEquiv_apply, RingEquiv.mapMatrix_apply, Matrix.map_apply]
  have hpi :
      ((Matrix.GeneralLinearGroup.piEquiv (n := Fin 2)
        (R := fun q : Nat.Primes ↦ ℤ_[q])).symm f) i j =
        fun q : Nat.Primes ↦ (f q) i j := rfl
  rw [hpi]
  exact zHat.component_ringEquivPiPadicInt_symm.{0}
    (fun q : Nat.Primes ↦ (f q) i j) ⟨p, Fact.out⟩

private theorem castHom_map_glOfPadicPi_primePow (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {N p k : ℕ} [NeZero N] [Fact p.Prime] (hpk : p ^ k ∣ N) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hpk (ZMod (p ^ k)))
        (Matrix.GeneralLinearGroup.map (zHatToZMod N) (glOfPadicPi f)) =
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) (f ⟨p, Fact.out⟩) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.map_apply, ZMod.castHom_apply]
  rw [zHatToZMod_def]
  change ZMod.cast (zHat.toZMod.{0} ⟨N, NeZero.pos N⟩ ((glOfPadicPi f) i j)) =
    PadicInt.toZModPow k ((f ⟨p, Fact.out⟩) i j)
  rw [zHat.cast_toZMod_eq_toZModPow_component ⟨N, NeZero.pos N⟩ hpk, ← component_glOfPadicPi f]
  simp

private theorem map_zHatToZMod_prime_glOfPadicPi (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    {p : ℕ} [Fact p.Prime] [NeZero p] :
    Matrix.GeneralLinearGroup.map (zHatToZMod p) (glOfPadicPi f) =
      Matrix.GeneralLinearGroup.map PadicInt.toZMod (f ⟨p, Fact.out⟩) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  have hcomp : zHat.component.{0} p ((glOfPadicPi f) i j) = (f ⟨p, Fact.out⟩) i j :=
    congrArg (fun M : GL (Fin 2) ℤ_[p] ↦ M i j) (component_glOfPadicPi f)
  have hcast :
      (ZMod.cast (zHat.toZMod.{0} ⟨p ^ 1, pow_pos (Fact.out : p.Prime).pos 1⟩
        ((glOfPadicPi f) i j)) : ZMod p) =
      zHat.toZMod.{0} ⟨p, NeZero.pos p⟩ ((glOfPadicPi f) i j) := by
    let m : ℕ+ := ⟨p, NeZero.pos p⟩
    let n : ℕ+ := ⟨p ^ 1, pow_pos (Fact.out : p.Prime).pos 1⟩
    exact zHat.cast_toZMod (m := m) (n := n) (by simp [m, n]) _
  rw [zHatToZMod_def, ← PadicInt.cast_toZModPow_eq_toZMod (p := p) one_ne_zero,
    ← hcomp, zHat.toZModPow_component p 1]
  exact hcast.symm

private def cycleGL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (0 : R) else if i = 1 ∧ j = 0 then 1 else -1
  inv := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (-1 : R)
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1
    else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem det_cycleGL (R : Type*) [CommRing R] : (cycleGL R).det = 1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [cycleGL]

private theorem map_cycleGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (cycleGL R) = cycleGL S := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [cycleGL]

private theorem cycleGL_zmod_two_ne_one : cycleGL (ZMod 2) ≠ 1 := by
  intro h; have h00 := congrArg (fun M : GL (Fin 2) (ZMod 2) ↦ M 0 0) h; simp [cycleGL] at h00

private lemma cycleGL_sq_entries :
    ((cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 0 0 = 1) ∧
    ((cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 0 1 = 1) ∧
    ((cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 1 0 = 1) ∧
    ((cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 1 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, cycleGL]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, cycleGL]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, cycleGL]
  · simp [Matrix.mul_apply, cycleGL, zmod2_two]

private theorem sgnGL2F2_cycleGL : sgnGL2F2 (cycleGL (ZMod 2)) = 1 := by
  have hperm : nonzeroVecPerm (cycleGL (ZMod 2)) =
      Equiv.swap vecF2_0 vecF2_2 * Equiv.swap vecF2_0 vecF2_1 := by
    ext v i
    rcases vecF2_cases v with rfl | rfl | rfl
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne vecF2_01.symm vecF2_12]
      fin_cases i <;> simp [cycleGL, Matrix.mulVec, dotProduct, vecF2_0, vecF2_1]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      fin_cases i <;> simp [cycleGL, Matrix.mulVec, dotProduct, vecF2_1, vecF2_2]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne vecF2_02.symm vecF2_12.symm,
        Equiv.swap_apply_right]
      fin_cases i
      · simp [cycleGL, Matrix.mulVec, dotProduct, vecF2_0, vecF2_2]
      · simp [cycleGL, Matrix.mulVec, dotProduct, vecF2_0, vecF2_2, zmod2_two]
  rw [sgnGL2F2_apply, hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap vecF2_02,
    Equiv.Perm.sign_swap vecF2_01]
  decide

/-- For a Serre curve `E/ℚ`, the discriminant `D` of `ℚ(√Δ)` cannot be `1` (otherwise
`ℚ(E[2])` would be cyclic of order dividing `3`, contradicting Kronecker–Weber and
surjectivity of `ρ_E` onto `G_E`). -/
theorem IsSerreCurve.quadDiscr_ne_one (hserre : IsSerreCurve E) : quadDiscr E ≠ 1 := by
  classical
  intro hd1
  have hsgn1 : ∀ σ : AbsoluteGaloisGroup ℚ, sgnGL2F2 (galRepMod E 2 σ) = 1 := by
    intro σ
    have h := sgnGL2F2_eq_serreChar_det E σ
    have hdet1 : ((galRepMod E (quadDiscr E).natAbs σ).det : ZMod (quadDiscr E).natAbs) = 1 := by
      apply ZMod.val_injective
      have h1 := ((galRepMod E (quadDiscr E).natAbs σ).det : ZMod (quadDiscr E).natAbs).val_lt
      have h2 := (1 : ZMod (quadDiscr E).natAbs).val_lt
      have hnat : (quadDiscr E).natAbs = 1 := by omega
      omega
    rw [hdet1, map_one] at h
    exact Units.ext h.symm
  let f : Gal(E.divisionField 2 / ℚ) →* sgnGL2F2.ker :=
    { toFun τ := ⟨galRepDivisionField E 2 τ, by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ) τ
        rw [MonoidHom.mem_ker,
          show galRepDivisionField E 2 (AlgEquiv.restrictNormalHom (E.divisionField 2) σ) =
            galRepMod E 2 σ from
            DFunLike.congr_fun (galRepDivisionField_comp_restrictNormalHom E 2) σ]
        exact hsgn1 σ⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' τ₁ τ₂ := Subtype.ext (map_mul _ _ _) }
  have hker_card : Nat.card sgnGL2F2.ker = 3 := by
    have hidx : sgnGL2F2.ker.index = 2 :=
      index_ker_eq_two_of_exists_neg_one sgnGL2F2 sgnGL2F2_transvectionGL
    have htot : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
      TauCeti.natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup sgnGL2F2.ker
    change Nat.card (GL (Fin 2) (ZMod 2)) = sgnGL2F2.ker.index * Nat.card sgnGL2F2.ker at hmul
    rw [htot, hidx] at hmul
    omega
  have hdvd : Nat.card Gal(E.divisionField 2 / ℚ) ∣ 3 := by
    rw [← hker_card]
    exact Subgroup.card_dvd_of_injective f fun τ₁ τ₂ h ↦
      galRepDivisionField_injective E 2 (congrArg Subtype.val h)
  have hcomm : ∀ a b : Gal(E.divisionField 2 / ℚ), a * b = b * a := by
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · have : Subsingleton Gal(E.divisionField 2 / ℚ) :=
        (Nat.card_eq_one_iff_unique.mp h1).1
      intro a b; rw [Subsingleton.elim a b]
    · have hcyc : IsCyclic Gal(E.divisionField 2 / ℚ) :=
        isCyclic_of_prime_card (hp := ⟨by decide⟩) h3
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b; exact zpow_mul_comm g m n
  have habel : IsAbelianGalois ℚ (E.divisionField 2) :=
    { is_comm.comm := hcomm }
  have hnf : NumberField (E.divisionField 2) := NumberField.of_module_finite ℚ (E.divisionField 2)
  obtain ⟨n, hn0, ⟨φ⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber (E.divisionField 2)
  have hnz_n : NeZero n := ⟨hn0⟩
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_mem_divisionField E n
  let ζ : SeparableClosure ℚ := ζ₀
  have hζ : IsPrimitiveRoot ζ n := hζ₀.map_of_injective (E.divisionField n).val.injective
  let L' : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {n} ℚ L' :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let e_cyc : CyclotomicField n ℚ ≃ₐ[ℚ] L' :=
    IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) L'
  let ι : E.divisionField 2 →ₐ[ℚ] SeparableClosure ℚ := (L'.val.comp e_cyc.toAlgHom).comp φ
  let M₀ : GL (Fin 2) (Additive zHat.{0}) :=
    glOfPadicPi fun ℓ ↦ if ℓ.1 = 2 then cycleGL ℤ_[ℓ] else 1
  have hM₂ : Matrix.GeneralLinearGroup.map (zHatToZMod 2) M₀ = cycleGL (ZMod 2) := by
    rw [map_zHatToZMod_prime_glOfPadicPi _ (p := 2)]
    exact map_cycleGL PadicInt.toZMod
  have hM₀_mem : M₀ ∈ serreSubgroup E := by
    rw [mem_serreSubgroup_iff]
    have hdet1 : ((Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀).det :
        ZMod (quadDiscr E).natAbs) = 1 := by
      apply ZMod.val_injective
      have h1 := ((Matrix.GeneralLinearGroup.map
        (zHatToZMod (quadDiscr E).natAbs) M₀).det : ZMod (quadDiscr E).natAbs).val_lt
      have h2 := (1 : ZMod (quadDiscr E).natAbs).val_lt
      have hnat : (quadDiscr E).natAbs = 1 := by omega
      omega
    rw [hdet1, map_one, hM₂, sgnGL2F2_cycleGL]
    rfl
  rw [isSerreCurve_def] at hserre
  obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM₀_mem
  have hσ_det : (galRepMod E n σ).det = 1 := by
    apply Units.ext
    apply ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd
    intro p k hp _ hpk
    have : Fact p.Prime := ⟨hp⟩
    have hpi := castHom_map_glOfPadicPi_primePow
      (fun ℓ ↦ if ℓ.1 = 2 then cycleGL ℤ_[ℓ] else 1) hpk
    change ZMod.castHom hpk (ZMod (p ^ k)) ((galRepMod E n σ).det : ZMod n) =
      ZMod.castHom hpk (ZMod (p ^ k)) (1 : ZMod n)
    rw [map_one, ← gl_castHom_det_coe, ← map_zHatToZMod_galRepAdelic, hσ, hpi, gl_castHom_det_coe]
    by_cases hp2 : p = 2
    · subst hp2
      change PadicInt.toZModPow k ((cycleGL ℤ_[2]).det : ℤ_[2]) = 1
      rw [det_cycleGL, Units.val_one, map_one]
    · simp [hp2]
  have hσ_zeta : σ ζ = ζ := by
    by_cases hn1 : n = 1
    · subst hn1; have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
      rw [hζ1, map_one]
    · have : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hn0) (Ne.symm hn1)⟩
      rw [galRepMod_det_pow E n σ hζ.pow_eq_one, hσ_det, Units.val_one, ZMod.val_one, pow_one]
  have hσ_L' : ∀ y ∈ L', σ y = y := by
    let fixF : IntermediateField ℚ (SeparableClosure ℚ) :=
      { carrier := {y : SeparableClosure ℚ | σ y = y}
        mul_mem' {a b} ha hb := by change σ _ = _ at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := map_one σ
        add_mem' {a b} ha hb := by change σ _ = _ at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := map_zero σ
        inv_mem' {a} ha := by change σ _ = _ at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' r := AlgEquiv.commutes σ r }
    have hle : L' ≤ fixF := IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; exact hσ_zeta
    exact fun y hy ↦ hle hy
  have hσ_fix : σ ∈ (E.divisionField 2).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hrange : ι.fieldRange = E.divisionField 2 :=
      (IntermediateField.normal_iff_forall_fieldRange_eq.mp inferInstance) ι
    have hx' : x ∈ ι.fieldRange := by rw [hrange]; exact hx
    obtain ⟨y, hy⟩ := hx'
    rw [← hy]
    exact hσ_L' (ι y) (e_cyc (φ y)).2
  rw [← ker_galRepMod_eq_fixingSubgroup E 2, MonoidHom.mem_ker] at hσ_fix
  have h2_eq : galRepMod E 2 σ = cycleGL (ZMod 2) := by
    rw [← map_zHatToZMod_galRepAdelic, hσ, hM₂]
  exact cycleGL_zmod_two_ne_one (h2_eq.symm.trans hσ_fix)

private theorem liftGL_ZMod_prime (p : ℕ) [Fact p.Prime] (M : GL (Fin 2) (ZMod p)) :
    ∃ B : GL (Fin 2) ℤ_[p], Matrix.GeneralLinearGroup.map PadicInt.toZMod B = M := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of fun i j ↦ ((M.1 i j).val : ℤ_[p])
  have hAmap : A.map PadicInt.toZMod = M.1 := by ext i j; simp [A]
  have hdet_ne : PadicInt.toZMod A.det ≠ 0 := by
    rw [RingHom.map_det]
    change (A.map PadicInt.toZMod).det ≠ 0
    rw [hAmap]; exact M.det_ne_zero
  have hndvd : ¬ (p : ℤ_[p]) ∣ A.det := by rwa [← PadicInt.toZMod_eq_zero_iff_dvd]
  have hnorm_ge : 1 ≤ ‖A.det‖ := by
    by_contra hlt; rw [not_le] at hlt; exact hndvd ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
  have hunit : IsUnit A.det :=
    PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) hnorm_ge)
  refine ⟨Matrix.GeneralLinearGroup.mk'' A hunit, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j; simp [Matrix.GeneralLinearGroup.map_apply, A]

private def diagGL {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u : R) else 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (u⁻¹ : Rˣ) else 1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem det_diagGL {R : Type*} [CommRing R] (u : Rˣ) : (diagGL u).det = u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGL]

private theorem map_diagGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagGL u) = diagGL (Units.map f.toMonoidHom u) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> simp [diagGL]

/-- For a Serre curve `E/ℚ` and every prime `ℓ`, `ρ_{E,ℓ} : G_ℚ →* GL₂(𝔽_ℓ)` is surjective
(`main.tex:536`). -/
theorem IsSerreCurve.surjective_galRepMod_prime (hserre : IsSerreCurve E) {ℓ : ℕ}
    [NeZero ℓ] (hℓ : ℓ.Prime) : Function.Surjective (galRepMod E ℓ) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  intro M
  by_cases h2 : ℓ = 2
  · subst h2
    have hD_ne1 : quadDiscr E ≠ 1 := IsSerreCurve.quadDiscr_ne_one E hserre
    have hD_ne_neg1 : quadDiscr E ≠ -1 := by
      intro h; rcases quadDiscr_mod_four E with hm | hm <;> omega
    have hD_abs_ne1 : (quadDiscr E).natAbs ≠ 1 := by omega
    have hchi_ne1 : serreChar E ≠ 1 := by
      rw [ne_eq, (isPrimitive_serreChar E).eq_one_iff]
      exact hD_abs_ne1
    have hex_neg : ∃ u : (ZMod (quadDiscr E).natAbs)ˣ, (serreChar E).toUnitHom u = -1 := by
      have hne : ∃ x : ZMod (quadDiscr E).natAbs,
          serreChar E x ≠ (1 : DirichletCharacter ℤ (quadDiscr E).natAbs) x := by
        by_contra hall; push Not at hall; exact hchi_ne1 (DFunLike.ext _ _ hall)
      obtain ⟨x, hx⟩ := hne
      have hux : IsUnit x := by
        by_contra hnu; rw [MulChar.map_nonunit _ hnu, MulChar.map_nonunit _ hnu] at hx; exact hx rfl
      obtain ⟨u, rfl⟩ := hux
      refine ⟨u, ?_⟩
      rcases Int.units_eq_one_or ((serreChar E).toUnitHom u) with hu1 | hu1
      · exfalso; apply hx
        have h1 := congrArg (fun z : ℤˣ ↦ (z : ℤ)) hu1
        rw [MulChar.coe_toUnitHom] at h1
        simp [h1]
      · exact hu1
    obtain ⟨u_neg, hu_neg⟩ := hex_neg
    let u : (ZMod (quadDiscr E).natAbs)ˣ := if sgnGL2F2 M = 1 then 1 else u_neg
    have hu_sgn : (serreChar E).toUnitHom u = sgnGL2F2 M := by
      dsimp [u]
      rcases Int.units_eq_one_or (sgnGL2F2 M) with h | h
      · simp [h]
      · rw [h, ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by decide))]
        exact hu_neg
    obtain ⟨B₂, hB₂⟩ := liftGL_ZMod_prime 2 M
    let k2 := (quadDiscr E).natAbs.factorization 2
    let u2 : (ZMod (2 ^ k2))ˣ := ZMod.unitsMap (Nat.ordProj_dvd (quadDiscr E).natAbs 2) u
    obtain ⟨v2, hv2⟩ := PadicInt.unitsToZModPow_surjective (p := 2) k2
      (u2 * (PadicInt.unitsToZModPow k2 B₂.det)⁻¹)
    have hq_surj (q : Nat.Primes) : ∃ v : (ℤ_[q])ˣ,
        PadicInt.unitsToZModPow ((quadDiscr E).natAbs.factorization q.1) v =
          ZMod.unitsMap (Nat.ordProj_dvd (quadDiscr E).natAbs q.1) u :=
      PadicInt.unitsToZModPow_surjective _ _
    let v_fn (q : Nat.Primes) : (ℤ_[q])ˣ := Classical.choose (hq_surj q)
    have hv_spec (q : Nat.Primes) :
        PadicInt.unitsToZModPow ((quadDiscr E).natAbs.factorization q.1) (v_fn q) =
          ZMod.unitsMap (Nat.ordProj_dvd (quadDiscr E).natAbs q.1) u :=
      Classical.choose_spec (hq_surj q)
    let q2 : Nat.Primes := ⟨2, by decide⟩
    let f : ∀ q : Nat.Primes, GL (Fin 2) ℤ_[q] :=
      fun q ↦ if hq : q = q2 then hq ▸ (diagGL v2 * B₂) else diagGL (v_fn q)
    let M_hat := glOfPadicPi f
    have hM_hat_2 : Matrix.GeneralLinearGroup.map (zHatToZMod 2) M_hat = M := by
      rw [map_zHatToZMod_prime_glOfPadicPi _ (p := 2)]
      change Matrix.GeneralLinearGroup.map PadicInt.toZMod (f q2) = M
      have hf2 : f q2 = diagGL v2 * B₂ := dite_eq_left (rfl : q2 = q2)
      rw [hf2, map_mul, map_diagGL, hB₂]
      have hsub : Units.map PadicInt.toZMod.toMonoidHom v2 = 1 := by
        apply Units.ext
        have hne := (Units.map PadicInt.toZMod.toMonoidHom v2).ne_zero
        rcases zmod2_eq_zero_or_one
            ((Units.map PadicInt.toZMod.toMonoidHom v2 : (ZMod 2)ˣ) : ZMod 2) with hz | hz
        · exact absurd hz hne
        · exact hz
      rw [hsub]
      have hd1 : diagGL (1 : (ZMod 2)ˣ) = 1 := by
        apply Matrix.GeneralLinearGroup.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [diagGL]
      rw [hd1, one_mul]
    have hM_hat_det :
        (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M_hat).det = u := by
      apply Units.ext
      apply ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd
      intro p k hp _ hpk
      have : Fact p.Prime := ⟨hp⟩
      have hk_le : k ≤ (quadDiscr E).natAbs.factorization p :=
        (hp.pow_dvd_iff_le_factorization (NeZero.ne (quadDiscr E).natAbs)).mp hpk
      have hpk_fac : p ^ k ∣ p ^ ((quadDiscr E).natAbs.factorization p) := Nat.pow_dvd_pow p hk_le
      have hfac_dvd : p ^ ((quadDiscr E).natAbs.factorization p) ∣ (quadDiscr E).natAbs :=
        Nat.ordProj_dvd _ _
      have hdet_fq :
          PadicInt.unitsToZModPow ((quadDiscr E).natAbs.factorization p)
              (f ⟨p, Fact.out⟩).det =
            ZMod.unitsMap hfac_dvd u := by
        by_cases hp2 : p = 2
        · subst hp2
          have hf2 : f ⟨2, Fact.out⟩ = diagGL v2 * B₂ :=
            dite_eq_left (rfl : (⟨2, Fact.out⟩ : Nat.Primes) = q2)
          rw [hf2, map_mul, det_diagGL, map_mul]
          have hv2' : PadicInt.unitsToZModPow ((quadDiscr E).natAbs.factorization 2) v2 =
              ZMod.unitsMap hfac_dvd u * (PadicInt.unitsToZModPow
                ((quadDiscr E).natAbs.factorization 2) B₂.det)⁻¹ := hv2
          rw [hv2', inv_mul_cancel_right]
        · have hne : (⟨p, Fact.out⟩ : Nat.Primes) ≠ q2 := fun h ↦ hp2 (congrArg Subtype.val h)
          have hfq : f ⟨p, Fact.out⟩ = diagGL (v_fn ⟨p, Fact.out⟩) := dite_eq_right hne
          rw [hfq, det_diagGL]
          exact hv_spec ⟨p, Fact.out⟩
      have hcast_fac := castHom_map_glOfPadicPi_primePow f hfac_dvd
      have hdet_fac :
          ZMod.castHom hfac_dvd (ZMod (p ^ (quadDiscr E).natAbs.factorization p))
            ((Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M_hat).det :
              ZMod (quadDiscr E).natAbs) =
          ZMod.castHom hfac_dvd (ZMod (p ^ (quadDiscr E).natAbs.factorization p))
            (u : ZMod (quadDiscr E).natAbs) := by
        rw [← gl_castHom_det_coe, hcast_fac, gl_castHom_det_coe, ZMod.castHom_apply]
        have hspec := congrArg (fun w : (ZMod (p ^ (quadDiscr E).natAbs.factorization p))ˣ ↦
            (w : ZMod (p ^ (quadDiscr E).natAbs.factorization p))) hdet_fq
        rw [PadicInt.coe_unitsToZModPow_apply, ZMod.unitsMap_val] at hspec
        exact hspec
      have hcomp := RingHom.congr_fun (ZMod.castHom_comp hpk_fac hfac_dvd)
        ((Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M_hat).det :
          ZMod (quadDiscr E).natAbs)
      have hcomp_u := RingHom.congr_fun (ZMod.castHom_comp hpk_fac hfac_dvd)
        (u : ZMod (quadDiscr E).natAbs)
      simpa [ZMod.castHom_apply] using
        hcomp.symm.trans ((congrArg (ZMod.castHom hpk_fac _) hdet_fac).trans hcomp_u)
    have hM_hat_mem : M_hat ∈ serreSubgroup E := by
      rw [mem_serreSubgroup_iff, hM_hat_det, hM_hat_2, ← MulChar.coe_toUnitHom, hu_sgn]
    rw [isSerreCurve_def] at hserre
    obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM_hat_mem
    refine ⟨σ, ?_⟩
    rw [← map_zHatToZMod_galRepAdelic, hσ, hM_hat_2]
  · obtain ⟨B, hB⟩ := liftGL_ZMod_prime ℓ M
    let qℓ : Nat.Primes := ⟨ℓ, hℓ⟩
    let q2 : Nat.Primes := ⟨2, by decide⟩
    have hq2ne : q2 ≠ qℓ := fun h ↦ h2 (congrArg Subtype.val h).symm
    let f₀ : ∀ q : Nat.Primes, GL (Fin 2) ℤ_[q] := fun q ↦ if hq : q = qℓ then hq ▸ B else 1
    let M₀ := glOfPadicPi f₀
    let c : ℤˣ := (serreChar E).toUnitHom
      (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀).det
    let A₂ : GL (Fin 2) ℤ_[2] := if c = 1 then 1 else transvectionGL ℤ_[2]
    let f : ∀ q : Nat.Primes, GL (Fin 2) ℤ_[q] :=
      fun q ↦ if hq : q = qℓ then hq ▸ B else if hq2 : q = q2 then hq2 ▸ A₂ else 1
    let M_hat := glOfPadicPi f
    have hM_hat_ell : Matrix.GeneralLinearGroup.map (zHatToZMod ℓ) M_hat = M := by
      rw [map_zHatToZMod_prime_glOfPadicPi _ (p := ℓ)]
      have hfℓ : f qℓ = B := dite_eq_left (rfl : qℓ = qℓ)
      change Matrix.GeneralLinearGroup.map PadicInt.toZMod (f qℓ) = M
      rw [hfℓ, hB]
    have hM_hat_det :
        (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M_hat).det =
        (Matrix.GeneralLinearGroup.map (zHatToZMod (quadDiscr E).natAbs) M₀).det := by
      apply Units.ext
      apply ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd
      intro p k hp _ hpk
      have : Fact p.Prime := ⟨hp⟩
      have h1 := castHom_map_glOfPadicPi_primePow f hpk
      have h0 := castHom_map_glOfPadicPi_primePow f₀ hpk
      have hdet_eq :
          (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) (f ⟨p, Fact.out⟩)).det =
          (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) (f₀ ⟨p, Fact.out⟩)).det := by
        by_cases hpl : p = ℓ
        · have hq : (⟨p, Fact.out⟩ : Nat.Primes) = qℓ := Subtype.ext hpl
          have hf1 : f ⟨p, Fact.out⟩ = hq ▸ B := dite_eq_left hq
          have hf0 : f₀ ⟨p, Fact.out⟩ = hq ▸ B := dite_eq_left hq
          rw [hf1, hf0]
        · have hne_l : (⟨p, Fact.out⟩ : Nat.Primes) ≠ qℓ := fun h ↦ hpl (congrArg Subtype.val h)
          by_cases hp2 : p = 2
          · subst hp2
            have hf1 : f ⟨2, Fact.out⟩ = A₂ :=
              (dite_eq_right hne_l).trans
                (dite_eq_left (rfl : (⟨2, Fact.out⟩ : Nat.Primes) = q2))
            have hf0 : f₀ ⟨2, Fact.out⟩ = 1 := dite_eq_right hne_l
            rw [hf1, hf0, map_one, map_one, gl_map_det]
            have hA2 : A₂.det = 1 := by dsimp [A₂]; split_ifs <;> simp [det_transvectionGL]
            rw [hA2, map_one]
          · have hne_2 : (⟨p, Fact.out⟩ : Nat.Primes) ≠ q2 :=
              fun h ↦ hp2 (congrArg Subtype.val h)
            have hf1 : f ⟨p, Fact.out⟩ = 1 := (dite_eq_right hne_l).trans (dite_eq_right hne_2)
            have hf0 : f₀ ⟨p, Fact.out⟩ = 1 := dite_eq_right hne_l
            rw [hf1, hf0]
      have hdet1 := congrArg (fun g : GL (Fin 2) (ZMod (p ^ k)) ↦ (g.det : ZMod (p ^ k))) h1
      have hdet0 := congrArg (fun g : GL (Fin 2) (ZMod (p ^ k)) ↦ (g.det : ZMod (p ^ k))) h0
      rw [gl_castHom_det_coe, ZMod.castHom_apply] at hdet1 hdet0
      have hdet_val := congrArg (fun u : (ZMod (p ^ k))ˣ ↦ (u : ZMod (p ^ k))) hdet_eq
      exact hdet1.trans (hdet_val.trans hdet0.symm)
    have hM_hat_2 : sgnGL2F2 (Matrix.GeneralLinearGroup.map (zHatToZMod 2) M_hat) = c := by
      rw [map_zHatToZMod_prime_glOfPadicPi _ (p := 2)]
      have hf2 : f q2 = A₂ := (dite_eq_right hq2ne).trans (dite_eq_left (rfl : q2 = q2))
      change sgnGL2F2 (Matrix.GeneralLinearGroup.map PadicInt.toZMod (f q2)) = c
      rw [hf2]
      dsimp [A₂]
      rcases Int.units_eq_one_or c with hc | hc
      · simp [hc]
      · rw [hc, ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by decide)),
          map_transvectionGL, sgnGL2F2_transvectionGL]
    have hM_hat_mem : M_hat ∈ serreSubgroup E := by
      rw [mem_serreSubgroup_iff, hM_hat_det, hM_hat_2, ← MulChar.coe_toUnitHom]
    rw [isSerreCurve_def] at hserre
    obtain ⟨σ, hσ⟩ := hserre.symm ▸ hM_hat_mem
    refine ⟨σ, ?_⟩
    rw [← map_zHatToZMod_galRepAdelic, hσ, hM_hat_ell]

/-- For a Serre curve `E/ℚ` and every prime `ℓ`, `overline{ρ}_{E,ℓ} : Gal(ℚ(E[ℓ])/ℚ) →*
GL₂(𝔽_ℓ)` is surjective (`main.tex:536`). -/
theorem IsSerreCurve.surjective_galRepDivisionField_prime (hserre : IsSerreCurve E) {ℓ : ℕ}
    [NeZero ℓ] (hℓ : ℓ.Prime) : Function.Surjective (galRepDivisionField E ℓ) := by
  intro M
  obtain ⟨σ, hσ⟩ := IsSerreCurve.surjective_galRepMod_prime E hserre hℓ M
  refine ⟨AlgEquiv.restrictNormalHom (E.divisionField ℓ) σ, ?_⟩
  rw [← MonoidHom.comp_apply, galRepDivisionField_comp_restrictNormalHom]
  exact hσ

end SerreProp

/-! ### 4. The `-3n²` Entanglement Example (`Example \ref{-3n2}`) and Non-Vacuity Witnesses -/

section ExampleNegThreeN2

/-- The naive density product `δ_{2,3} = 13 / 48` (`main.tex:452`, equation `1348`). -/
theorem deltaFinset_two_three_eq : deltaFinset {2, 3} = 13 / 48 := by
  rw [deltaFinset_def]
  have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [Finset.prod_insert h23, Finset.prod_singleton, localDensity_def, localDensity_def]
  norm_num

/-- If `E.Δ = -3 * n^2` (`n ≠ 0`), then `quadDiscr E = -3` and `ℚ(√Δ) ≤ ℚ(E[2]) ⊓ ℚ(E[3])`
(`main.tex:448-462`). -/
theorem quadField_le_inf_divisionField_of_Δ_eq_neg_three_mul_sq (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {n : ℤ} (hn : n ≠ 0) (hΔ : E.Δ = -3 * (n : ℚ) ^ 2) :
    quadDiscr E = -3 ∧ quadField E ≤ E.divisionField 2 ⊓ E.divisionField 3 := by
  have hsf3 : Squarefree (-3 : ℤ) :=
    (Int.squarefree_natCast.mpr (Nat.prime_iff.mp Nat.prime_three).squarefree).neg
  have hΔ' : E.Δ = ((-3 : ℤ) : ℚ) * (n : ℚ) ^ 2 := by simpa using hΔ
  have hD : quadDiscr E = -3 := by
    rw [quadDiscr_eq_fundamentalDiscriminant_of_Δ_eq E hsf3 (Int.cast_ne_zero.mpr hn) hΔ',
      Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one (by decide)]
  refine ⟨hD, le_inf_iff.mpr ⟨?_, ?_⟩⟩
  · rw [quadField_def, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact sqrtΔ_mem_divisionField_two E
  · rw [quadField_def, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_mem_divisionField E 3
    let ζ : SeparableClosure ℚ := ζ₀
    have hζ : IsPrimitiveRoot ζ 3 :=
      hζ₀.map_of_injective (E.divisionField 3).val.injective
    have hζ_mem : ζ ∈ E.divisionField 3 := ζ₀.2
    have hcycl : ζ ^ 2 + ζ + 1 = 0 := by
      have h3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
        calc
          (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
          _ = 0 := by rw [hζ.pow_eq_one, sub_self]
      rcases mul_eq_zero.mp h3 with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) (hζ.ne_one (by norm_num))
      · exact h2
    have hw_sq : (algebraMap ℚ (SeparableClosure ℚ) (n : ℚ) * (2 * ζ + 1)) ^ 2 =
        (sqrtΔ E) ^ 2 := by
      rw [mul_pow, sqrtΔ_sq, hΔ]
      have hzsq : (2 * ζ + 1) ^ 2 = -3 := by linear_combination 4 * hcycl
      rw [hzsq]
      simp only [map_mul, map_neg, map_ofNat, map_pow]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw | hw
    · rw [← hw]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ 2) hζ_mem) (one_mem _))
    · have hsqrt :
          sqrtΔ E = -(algebraMap ℚ (SeparableClosure ℚ) (n : ℚ) * (2 * ζ + 1)) := by
        linear_combination hw
      rw [hsqrt]
      exact neg_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ 2) hζ_mem) (one_mem _)))

/-- The corrected product `entanglementFactor (-3) * deltaFinset {2, 3} = 5 / 24`
(`main.tex:463-464`). -/
theorem entanglementFactor_neg_three_mul_deltaFinset_eq :
    entanglementFactor (-3) * deltaFinset {2, 3} = 5 / 24 := by
  rw [entanglementFactor_def, deltaFinset_two_three_eq]
  have hmod : (-3 : ℤ) % 4 ≠ 0 := by decide
  have hpf : ((-3 : ℤ).natAbs).primeFactors = {3} := by
    have : (-3 : ℤ).natAbs = 3 := rfl
    rw [this, Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
  simp only [hmod, ↓reduceIte, hpf, Finset.prod_singleton]
  norm_num

private lemma legendreSym_three_zmod_unit (u : (ZMod 3)ˣ) :
    legendreSym 3 (u : ZMod 3).val = if u = 1 then 1 else -1 := by
  have hlt : (u : ZMod 3).val < 3 := (u : ZMod 3).val_lt
  have hnz : (u : ZMod 3).val ≠ 0 := fun h0 ↦ u.ne_zero (ZMod.val_injective 3 h0)
  have hu : (u : ZMod 3).val = 1 ∨ (u : ZMod 3).val = 2 := by omega
  rcases hu with h | h
  · have hu1 : u = 1 := Units.ext (ZMod.val_injective 3 h)
    subst hu1
    have hv : ((1 : (ZMod 3)ˣ) : ZMod 3).val = 1 := rfl
    rw [hv]
    norm_num
  · have hu2 : u ≠ 1 := fun heq ↦ by rw [heq, Units.val_one] at h; revert h; decide
    simp only [h, hu2, ↓reduceIte]
    norm_num

private lemma zmod3_unit_eq_one_or_neg_one (w : (ZMod 3)ˣ) : w = 1 ∨ w = -1 := by
  have hlt := (w : ZMod 3).val_lt
  have hnz : (w : ZMod 3).val ≠ 0 := fun h0 ↦ w.ne_zero (ZMod.val_injective 3 h0)
  have hw : (w : ZMod 3).val = 1 ∨ (w : ZMod 3).val = 2 := by omega
  rcases hw with h | h
  · left; exact Units.ext (ZMod.val_injective 3 h)
  · right; apply Units.ext; exact ZMod.val_injective 3 (by rw [h]; rfl)

private def char23 : GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3) →* ℤˣ where
  toFun p := sgnGL2F2 p.1 * if p.2.det = 1 then 1 else -1
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_mul_mul_comm]
    congr 1
    have hne : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
    rcases zmod3_unit_eq_one_or_neg_one p.2.det with hp | hp <;>
      rcases zmod3_unit_eq_one_or_neg_one q.2.det with hq | hq <;>
      simp [hp, hq, hne]

/-- The entanglement subgroup `{(M₂, M₃) ∈ GL₂(𝔽₂) × GL₂(𝔽₃) : sgn(M₂) = (det M₃ / 3)}`. -/
def entanglementSubgroup23 : Subgroup (GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3)) :=
  char23.ker

@[simp]
theorem mem_entanglementSubgroup23_iff (p : GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3)) :
    p ∈ entanglementSubgroup23 ↔
      (sgnGL2F2 p.1 : ℤ) = legendreSym 3 (p.2.det : ZMod 3).val := by
  rw [entanglementSubgroup23, MonoidHom.mem_ker, char23, MonoidHom.coe_mk, OneHom.coe_mk,
    legendreSym_three_zmod_unit p.2.det]
  rcases Int.units_eq_one_or (sgnGL2F2 p.1) with h | h <;>
    by_cases hd : p.2.det = 1 <;> simp [h, hd]

/-- A matrix in `GL₂(ℤ/ℓℤ)` avoids the bad Frobenius condition iff it does not simultaneously
have `det = 1` and eigenvalue `1`. -/
def isGoodFrobMat {ℓ : ℕ} (M : GL (Fin 2) (ZMod ℓ)) : Prop :=
  ¬ (M.det = 1 ∧ ∃ v : Fin 2 → ZMod ℓ, v ≠ 0 ∧ Matrix.mulVec M.1 v = v)

theorem isGoodFrobMat_iff {ℓ : ℕ} (M : GL (Fin 2) (ZMod ℓ)) :
    isGoodFrobMat M ↔ ¬ (M.det = 1 ∧ ∃ v : Fin 2 → ZMod ℓ, v ≠ 0 ∧ Matrix.mulVec M.1 v = v) := by
  exact Iff.rfl

private theorem card_GL_fin_two_zmod_three : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  rw [TauCeti.natCard_GL_fin_two, Nat.card_zmod]
  norm_num

/-- The entanglement subgroup in `GL₂(𝔽₂) × GL₂(𝔽₃)` has cardinality `144` (index `2` out of
`6 * 48 = 288`). -/
theorem card_entanglementSubgroup23 : Nat.card entanglementSubgroup23 = 144 := by
  have hidx : entanglementSubgroup23.index = 2 := by
    rw [entanglementSubgroup23]
    refine index_ker_eq_two_of_exists_neg_one char23 (a := (transvectionGL (ZMod 2), 1)) ?_
    simp [char23, sgnGL2F2_transvectionGL]
  have htot : Nat.card (GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3)) = 288 := by
    rw [Nat.card_prod, TauCeti.natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2),
      card_GL_fin_two_zmod_three]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup entanglementSubgroup23
  change Nat.card (GL (Fin 2) (ZMod 2) × GL (Fin 2) (ZMod 3)) =
    entanglementSubgroup23.index * Nat.card entanglementSubgroup23 at hmul
  rw [htot, hidx] at hmul
  omega

private theorem isGoodFrobMat_zmod_two_iff (M : GL (Fin 2) (ZMod 2)) :
    isGoodFrobMat M ↔
      ((M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1) = (0, 1, 1, 1) ∨
       (M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1) = (1, 1, 1, 0)) := by
  have hdet1 : M.det = 1 := by
    apply Units.ext
    rcases zmod2_eq_zero_or_one (M.det : ZMod 2) with hz | hz
    · exact absurd hz M.det.ne_zero
    · exact hz
  rw [isGoodFrobMat_iff]
  simp only [hdet1, true_and]
  have hv_iff : (∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ Matrix.mulVec M.1 v = v) ↔
      (M.1 - 1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff (M := M.1 - 1)]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [hv_iff, Matrix.det_fin_two]
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet1, Units.val_one]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hcalc : (M.1 0 0 - 1) * (M.1 1 1 - 1) - M.1 0 1 * M.1 1 0 = M.1 0 0 + M.1 1 1 := by
    calc
      (M.1 0 0 - 1) * (M.1 1 1 - 1) - M.1 0 1 * M.1 1 0
          = (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) - (M.1 0 0 + M.1 1 1) + 1 := by ring
      _ = 2 - (M.1 0 0 + M.1 1 1) := by rw [hdetM]; ring
      _ = -(M.1 0 0 + M.1 1 1) := by rw [h2z, zero_sub]
      _ = M.1 0 0 + M.1 1 1 := by
        have hsum : -(M.1 0 0 + M.1 1 1) + (M.1 0 0 + M.1 1 1) = 0 := neg_add_cancel _
        have htwo : (M.1 0 0 + M.1 1 1) + (M.1 0 0 + M.1 1 1) = 0 := by
          calc
            (M.1 0 0 + M.1 1 1) + (M.1 0 0 + M.1 1 1) = 2 * (M.1 0 0 + M.1 1 1) := by ring
            _ = 0 := by rw [h2z, zero_mul]
        linear_combination hsum - htwo
  rw [hcalc]
  rcases zmod2_eq_zero_or_one (M.1 0 0) with h00 | h00 <;>
    rcases zmod2_eq_zero_or_one (M.1 1 1) with h11 | h11 <;>
    rcases zmod2_eq_zero_or_one (M.1 0 1) with h01 | h01 <;>
    rcases zmod2_eq_zero_or_one (M.1 1 0) with h10 | h10
  all_goals
    simp only [h00, h01, h10, h11] at hdetM ⊢
    first | (exfalso; revert hdetM; decide) | decide

private theorem sgnGL2F2_eq_one_of_isGoodFrobMat {M : GL (Fin 2) (ZMod 2)}
    (h : isGoodFrobMat M) : sgnGL2F2 M = 1 := by
  rcases (isGoodFrobMat_zmod_two_iff M).mp h with hc | hc
  · have hM : M = cycleGL (ZMod 2) := by
      apply Matrix.GeneralLinearGroup.ext; intro i j
      simp only [Prod.mk.injEq] at hc; rcases hc with ⟨h00, h01, h10, h11⟩
      fin_cases i <;> fin_cases j <;> simp [cycleGL, h00, h01, h10, h11]
    rw [hM, sgnGL2F2_cycleGL]
  · have hM : M = cycleGL (ZMod 2) * cycleGL (ZMod 2) := by
      apply Matrix.GeneralLinearGroup.ext; intro i j
      simp only [Prod.mk.injEq] at hc; rcases hc with ⟨h00, h01, h10, h11⟩
      fin_cases i <;> fin_cases j <;> simp [cycleGL_sq_entries, h00, h01, h10, h11]
    rw [hM, map_mul, sgnGL2F2_cycleGL, one_mul]

private theorem isGoodFrobMat_zmod_three_det_one_iff (M : GL (Fin 2) (ZMod 3))
    (hdet : M.det = 1) : isGoodFrobMat M ↔ M.1 0 0 + M.1 1 1 ≠ 2 := by
  rw [isGoodFrobMat_iff]
  simp only [hdet, true_and]
  have hv_iff : (∃ v : Fin 2 → ZMod 3, v ≠ 0 ∧ Matrix.mulVec M.1 v = v) ↔
      (M.1 - 1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff (M := M.1 - 1)]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [hv_iff, Matrix.det_fin_two]
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  have hcalc : (M.1 0 0 - 1) * (M.1 1 1 - 1) - M.1 0 1 * M.1 1 0 = 2 - (M.1 0 0 + M.1 1 1) := by
    linear_combination hdetM
  rw [hcalc, sub_eq_zero, eq_comm]

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  have hlt : z.val < 3 := z.val_lt
  have h0 : (0 : ZMod 3).val = 0 := rfl
  have h1 : (1 : ZMod 3).val = 1 := rfl
  have h2 : (2 : ZMod 3).val = 2 := rfl
  rcases (by omega : z.val = 0 ∨ z.val = 1 ∨ z.val = 2) with h | h | h
  · left; exact ZMod.val_injective 3 (h.trans h0.symm)
  · right; left; exact ZMod.val_injective 3 (h.trans h1.symm)
  · right; right; exact ZMod.val_injective 3 (h.trans h2.symm)

private lemma card_zmod3_prod_eq (k : ZMod 3) :
    Fintype.card {q : ZMod 3 × ZMod 3 // q.1 * q.2 = k} = if k = 0 then 5 else 2 := by
  have h0 : Fintype.card {q : ZMod 3 × ZMod 3 // q.1 * q.2 = 0} = 5 := by decide
  have h1 : Fintype.card {q : ZMod 3 × ZMod 3 // q.1 * q.2 = 1} = 2 := by decide
  have h2 : Fintype.card {q : ZMod 3 × ZMod 3 // q.1 * q.2 = 2} = 2 := by decide
  rcases zmod3_cases k with rfl | rfl | rfl
  · exact h0
  · simpa using h1
  · have h2ne : (2 : ZMod 3) ≠ 0 := by decide
    simpa [h2ne] using h2

private theorem card_zmod3_sum_good :
    ∑ p : ZMod 3 × ZMod 3,
      (if p.1 + p.2 ≠ 2 then if p.1 * p.2 - 1 = 0 then 5 else 2 else 0) = 15 := by
  decide

/-- Exactly `30` pairs in `entanglementSubgroup23` avoid bad Frobenius conditions at `2` and `3`
(`main.tex:463-464`). -/
theorem card_good_entanglementSubgroup23 :
    Nat.card {p : entanglementSubgroup23 // isGoodFrobMat p.1.1 ∧ isGoodFrobMat p.1.2} = 30 := by
  have heq : {p : entanglementSubgroup23 // isGoodFrobMat p.1.1 ∧ isGoodFrobMat p.1.2} ≃
      {M₂ : GL (Fin 2) (ZMod 2) // isGoodFrobMat M₂} ×
      {M₃ : GL (Fin 2) (ZMod 3) // M₃.det = 1 ∧ isGoodFrobMat M₃} :=
    { toFun p :=
        (⟨p.1.1.1, p.2.1⟩, ⟨p.1.1.2, by
          have hmem := (mem_entanglementSubgroup23_iff p.1.1).mp p.1.2
          rw [sgnGL2F2_eq_one_of_isGoodFrobMat p.2.1, Units.val_one,
            legendreSym_three_zmod_unit p.1.1.2.det] at hmem
          by_cases hd : p.1.1.2.det = 1
          · exact ⟨hd, p.2.2⟩
          · simp [hd] at hmem⟩)
      invFun q :=
        ⟨⟨(q.1.1, q.2.1), (mem_entanglementSubgroup23_iff _).mpr (by
          rw [sgnGL2F2_eq_one_of_isGoodFrobMat q.1.2, Units.val_one,
            legendreSym_three_zmod_unit q.2.1.det, q.2.2.1]
          norm_num)⟩,
          q.1.2, q.2.2.2⟩
      left_inv p := rfl
      right_inv q := rfl }
  have hcard2 : Nat.card {M₂ : GL (Fin 2) (ZMod 2) // isGoodFrobMat M₂} = 2 := by
    have e2 : {M₂ : GL (Fin 2) (ZMod 2) // isGoodFrobMat M₂} ≃ Fin 2 :=
      { toFun M := if (M.1.1 0 0 = 0) then 0 else 1
        invFun i := match i with
          | 0 => ⟨cycleGL (ZMod 2), (isGoodFrobMat_zmod_two_iff _).mpr (Or.inl (by
              simp [cycleGL]))⟩
          | 1 => ⟨cycleGL (ZMod 2) * cycleGL (ZMod 2),
              (isGoodFrobMat_zmod_two_iff _).mpr (Or.inr (by simp [cycleGL_sq_entries]))⟩
        left_inv M := by
          rcases (isGoodFrobMat_zmod_two_iff M.1).mp M.2 with h | h
          · simp only [Prod.mk.injEq] at h; rcases h with ⟨h00, h01, h10, h11⟩
            apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
            simp only [h00, ↓reduceIte]
            fin_cases i <;> fin_cases j <;> simp [cycleGL, h00, h01, h10, h11]
          · simp only [Prod.mk.injEq] at h; rcases h with ⟨h00, h01, h10, h11⟩
            have hne : M.1 0 0 ≠ 0 := by rw [h00]; decide
            apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
            simp only [hne, ↓reduceIte]
            fin_cases i <;> fin_cases j <;> simp [cycleGL_sq_entries, h00, h01, h10, h11]
        right_inv i := by
          fin_cases i
          · simp [cycleGL]
          · have hne : (cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 0 0 ≠ 0 := by
              rw [cycleGL_sq_entries.1]; decide
            change (if (cycleGL (ZMod 2) * cycleGL (ZMod 2)).1 0 0 = 0
              then (0 : Fin 2) else 1) = 1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] }
    rw [Nat.card_congr e2, Nat.card_fin]
  have hcard3 : Nat.card {M₃ : GL (Fin 2) (ZMod 3) // M₃.det = 1 ∧ isGoodFrobMat M₃} = 15 := by
    let S3 := Σ ad : {p : ZMod 3 × ZMod 3 // p.1 + p.2 ≠ 2},
      {q : ZMod 3 × ZMod 3 // ad.1.1 * ad.1.2 - q.1 * q.2 = 1}
    have e3 : {M₃ : GL (Fin 2) (ZMod 3) // M₃.det = 1 ∧ isGoodFrobMat M₃} ≃ S3 :=
      { toFun M := ⟨⟨(M.1.1 0 0, M.1.1 1 1),
            (isGoodFrobMat_zmod_three_det_one_iff M.1 M.2.1).mp M.2.2⟩,
          ⟨(M.1.1 0 1, M.1.1 1 0), by
            rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, M.2.1,
              Units.val_one]⟩⟩
        invFun s :=
          let A : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
            Matrix.of fun i j ↦ match i, j with
              | 0, 0 => s.1.1.1 | 0, 1 => s.2.1.1 | 1, 0 => s.2.1.2 | 1, 1 => s.1.1.2
          have hdetA : A.det = 1 := by rw [Matrix.det_fin_two]; exact s.2.2
          let M := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hdetA]; exact one_ne_zero)
          have hdetM : M.det = 1 := Units.ext (by
            rw [Matrix.GeneralLinearGroup.val_det_apply]; exact hdetA)
          ⟨M, hdetM, (isGoodFrobMat_zmod_three_det_one_iff M hdetM).mpr s.1.2⟩
        left_inv M := by
          apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
          fin_cases i <;> fin_cases j <;> rfl
        right_inv s := by
          rcases s with ⟨⟨⟨a, d⟩, had⟩, ⟨⟨b, c⟩, hdet⟩⟩; rfl }
    rw [Nat.card_congr e3, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ ad : {p : ZMod 3 × ZMod 3 // p.1 + p.2 ≠ 2},
        Fintype.card {q : ZMod 3 × ZMod 3 // ad.1.1 * ad.1.2 - q.1 * q.2 = 1} =
          if ad.1.1 * ad.1.2 - 1 = 0 then 5 else 2 := by
      intro ad
      have heq' : {q : ZMod 3 × ZMod 3 // ad.1.1 * ad.1.2 - q.1 * q.2 = 1} ≃
          {q : ZMod 3 × ZMod 3 // q.1 * q.2 = ad.1.1 * ad.1.2 - 1} :=
        Equiv.subtypeEquivRight fun q ↦
          ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      rw [Fintype.card_congr heq', card_zmod3_prod_eq]
    simp_rw [hfib]
    let s := Finset.univ.filter (fun p : ZMod 3 × ZMod 3 ↦ p.1 + p.2 ≠ 2)
    let hs : {p : ZMod 3 × ZMod 3 // p.1 + p.2 ≠ 2} ≃ s :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [s]
    rw [← hs.symm.sum_comp (fun p : {q : ZMod 3 × ZMod 3 // q.1 + q.2 ≠ 2} ↦
        if p.1.1 * p.1.2 - 1 = 0 then 5 else 2)]
    change (∑ p : s, if p.1.1 * p.1.2 - 1 = 0 then 5 else 2) = 15
    rw [Finset.sum_coe_sort s (fun p ↦ if p.1 * p.2 - 1 = 0 then 5 else 2), Finset.sum_filter]
    exact card_zmod3_sum_good
  rw [Nat.card_congr heq, Nat.card_prod, hcard2, hcard3]

/-- In `Example \ref{-3n2}`, the ratio of good pairs to total pairs in `entanglementSubgroup23`
equals `30 / 144 = 5 / 24` (`main.tex:463-464`). -/
theorem neg_three_sq_good_pair_ratio :
    (Nat.card {p : entanglementSubgroup23 // isGoodFrobMat p.1.1 ∧ isGoodFrobMat p.1.2} : ℝ) /
      (Nat.card entanglementSubgroup23 : ℝ) = 5 / 24 := by
  rw [card_good_entanglementSubgroup23, card_entanglementSubgroup23]; norm_num

/-- Non-vacuity witness `27a1` (`y^2 + y = x^3`, `Δ = -27 = -3 * 3^2`, `D = -3 ≡ 1 (mod 4)`). -/
def witnessCurve27a1 : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, 0⟩

theorem witnessCurve27a1_Δ : witnessCurve27a1.Δ = -27 := by
  rw [witnessCurve27a1, WeierstrassCurve.Δ]
  simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance isElliptic_witnessCurve27a1 : witnessCurve27a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, witnessCurve27a1_Δ, isUnit_iff_ne_zero]; norm_num

theorem witnessCurve27a1_quadDiscr : quadDiscr witnessCurve27a1 = -3 :=
  (quadField_le_inf_divisionField_of_Δ_eq_neg_three_mul_sq witnessCurve27a1 (n := 3)
    (by decide) (by rw [witnessCurve27a1_Δ]; norm_num)).1

theorem witnessCurve27a1_quadDiscr_mod_four : quadDiscr witnessCurve27a1 % 4 = 1 := by
  rw [witnessCurve27a1_quadDiscr]; decide

theorem witnessCurve27a1_serreprop :
    (galRepMod witnessCurve27a1 (2 * (quadDiscr witnessCurve27a1).natAbs)).range ≤
      serreSubgroupMod witnessCurve27a1 (dvd_mul_left _ _) (dvd_mul_right _ _) ∧
    (serreSubgroupMod witnessCurve27a1 (dvd_mul_left _ _) (dvd_mul_right _ _)).index = 2 :=
  serreprop_part_ii witnessCurve27a1 witnessCurve27a1_quadDiscr_mod_four

theorem witnessCurve27a1_quadField_le :
    quadField witnessCurve27a1 ≤
      witnessCurve27a1.divisionField 2 ⊓ witnessCurve27a1.divisionField 3 :=
  (quadField_le_inf_divisionField_of_Δ_eq_neg_three_mul_sq witnessCurve27a1 (n := 3)
    (by decide) (by rw [witnessCurve27a1_Δ]; norm_num)).2

/-- Non-vacuity witness `64a1` (`y^2 = x^3 + x`, `Δ = -64 = -1 * 8^2`, `D = -4 ≡ 0 (mod 4)`). -/
def witnessCurve64a1 : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩

theorem witnessCurve64a1_Δ : witnessCurve64a1.Δ = -64 := by
  rw [witnessCurve64a1, WeierstrassCurve.Δ]
  simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance isElliptic_witnessCurve64a1 : witnessCurve64a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, witnessCurve64a1_Δ, isUnit_iff_ne_zero]; norm_num

theorem witnessCurve64a1_quadDiscr : quadDiscr witnessCurve64a1 = -4 := by
  have hsf : Squarefree (-1 : ℤ) := squarefree_one.neg
  rw [quadDiscr_eq_fundamentalDiscriminant_of_Δ_eq witnessCurve64a1 hsf (c := 8)
    (by norm_num) (by rw [witnessCurve64a1_Δ]; norm_num),
    Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
  norm_num

theorem witnessCurve64a1_quadDiscr_mod_four : quadDiscr witnessCurve64a1 % 4 = 0 := by
  rw [witnessCurve64a1_quadDiscr]; decide

theorem witnessCurve64a1_serreprop :
    (galRepMod witnessCurve64a1 (quadDiscr witnessCurve64a1).natAbs).range ≤
      serreSubgroupMod witnessCurve64a1 dvd_rfl
        (two_dvd_quadDiscr_of_mod_four_eq_zero witnessCurve64a1
          witnessCurve64a1_quadDiscr_mod_four) ∧
    (serreSubgroupMod witnessCurve64a1 dvd_rfl
      (two_dvd_quadDiscr_of_mod_four_eq_zero witnessCurve64a1
        witnessCurve64a1_quadDiscr_mod_four)).index = 2 :=
  serreprop_part_i witnessCurve64a1 witnessCurve64a1_quadDiscr_mod_four

end ExampleNegThreeN2
end
end
end Papers.arxiv_2111_02562
