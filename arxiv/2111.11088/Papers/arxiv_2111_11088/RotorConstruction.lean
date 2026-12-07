module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaroslav Hrdina, Ales Navrat, Petr Vasik,
   Lenka Zalabova, "Note on geometric algebras and control problems with SO(3)-symmetries",
   arXiv:2111.11088, https://arxiv.org/abs/2111.11088. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2111_11088.GeometricAlgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Rotor Construction for Oriented Basis Pairs (Section 3.4)

Formalizes Section 3.4 (Rotor construction) of Hrdina, Návrat, Vašík, and Zalabová,
*A note on geometric algebras and control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`):
- Spin conjugation `spinConj`, `spinConj_pseudoscalar`, and `spinToMatrixSO`.
- `wedgeVecs`, `wedgePrefix`, `extMul`, and `opns_wedgeVecs_eq_span`.
- Lemma `\label{l2}` (`eq_of_dotProduct_eq_of_wedgePrefix_eq`), Lemma `\label{l2b}`
  (`wedgeVecs_eq_of_opns_eq`, `wedgePrefix_eq_of_opns_eq`), and Lemma `\label{l3}`
  (`flag_step_rotor`, `flag_step_rotor_antipodal` via `spinPiRotation`).
- Algorithm `\label{algor}` (`algorRotor`) and Theorem `\label{thm}`
  (`spinVectorAction_algorRotor_eq`, `exists_spinRotor_eq`, `exists_specialOrthogonal_mulVec_eq`).
-/

public section

namespace Papers.arxiv_2111_11088

open CliffordAlgebra
open scoped Matrix

variable {m : ℕ}
private abbrev ιE (m : ℕ) := ι (euclideanForm m)
private noncomputable abbrev actE (m : ℕ) := spinVectorAction (euclideanForm m)
private noncomputable abbrev extE (m : ℕ) := equivExterior (euclideanForm m)

/-! ### 1. Spin Conjugation and Matrix `SO(m)` Bridge -/

/-- Clifford conjugation `s * A * star s` by `s : spinGroup (euclideanForm m)`. -/
def spinConj (s : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) : GeometricAlgebra m :=
  (s : GeometricAlgebra m) * A * star (s : GeometricAlgebra m)
/-- Definitional unfolding of `spinConj`. -/
theorem spinConj_def (s : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) :
    spinConj s A = (s : GeometricAlgebra m) * A * star (s : GeometricAlgebra m) := by rfl
/-- The identity Spin element acts trivially under `spinConj`. -/
@[simp] theorem spinConj_one (A : GeometricAlgebra m) :
    spinConj (1 : spinGroup (euclideanForm m)) A = A := by simp [spinConj_def]
/-- `spinConj` is a left group action of `spinGroup (euclideanForm m)`. -/
theorem spinConj_mul (s t : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) :
    spinConj (s * t) A = spinConj s (spinConj t A) := by
  simp only [spinConj_def, MulMemClass.coe_mul, star_mul, mul_assoc]
/-- `spinConj` preserves multiplication in `GeometricAlgebra m`. -/
@[simp] theorem spinConj_mul_alg (s : spinGroup (euclideanForm m)) (A B : GeometricAlgebra m) :
    spinConj s (A * B) = spinConj s A * spinConj s B := by
  simp only [spinConj_def, mul_assoc]
  rw [← mul_assoc (star (s : GeometricAlgebra m)), spinGroup.star_mul_self_of_mem s.2, one_mul]
/-- `spinConj` preserves addition. -/
@[simp] theorem spinConj_add (s : spinGroup (euclideanForm m)) (A B : GeometricAlgebra m) :
    spinConj s (A + B) = spinConj s A + spinConj s B := by
  simp only [spinConj_def, mul_add, add_mul]
/-- `spinConj` commutes with scalar multiplication. -/
@[simp] theorem spinConj_smul (s : spinGroup (euclideanForm m)) (c : ℝ) (A : GeometricAlgebra m) :
    spinConj s (c • A) = c • spinConj s A := by
  simp only [spinConj_def, mul_smul_comm, smul_mul_assoc]
/-- `spinConj` fixes scalars. -/
@[simp] theorem spinConj_algebraMap (s : spinGroup (euclideanForm m)) (r : ℝ) :
    spinConj s (algebraMap ℝ (GeometricAlgebra m) r) = algebraMap ℝ (GeometricAlgebra m) r := by
  rw [spinConj_def, ← Algebra.commutes, mul_assoc, spinGroup.mul_star_self_of_mem s.2, mul_one]
/-- `spinConj` on vectors agrees with `spinVectorAction`. -/
@[simp] theorem spinConj_ι (s : spinGroup (euclideanForm m)) (v : Fin m → ℝ) :
    spinConj s (ι (euclideanForm m) v) =
      ι (euclideanForm m) (spinVectorAction (euclideanForm m) s v) := by
  rw [spinConj_def, ι_spinVectorAction_apply]
/-- `spinConj s` equals `CliffordAlgebra.map` of `spinToOrthogonal (euclideanForm m) s`. -/
theorem spinConj_eq_map (s : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) :
    spinConj s A = CliffordAlgebra.map (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv
      (euclideanForm m) (spinToOrthogonal (euclideanForm m) s)).toIsometry A := by
  rw [spinConj_def, spinGroup.map_vectorAction]
/-- `spinVectorAction` preserves Euclidean dot products. -/
@[simp] theorem spinVectorAction_dotProduct (s : spinGroup (euclideanForm m))
    (u v : Fin m → ℝ) :
    spinVectorAction (euclideanForm m) s u ⬝ᵥ spinVectorAction (euclideanForm m) s v =
      u ⬝ᵥ v := by
  have hp : QuadraticMap.polar (euclideanForm m) (actE m s u) (actE m s v) =
      QuadraticMap.polar (euclideanForm m) u v := by
    simp only [QuadraticMap.polar, ← map_add, spinVectorAction_map_app]
  rw [euclideanForm_polar, euclideanForm_polar] at hp; linarith
/-- Under `equivExterior`, `spinConj s` acts by `ExteriorAlgebra.map` of `spinVectorAction`. -/
theorem equivExterior_spinConj (s : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) :
    equivExterior (euclideanForm m) (spinConj s A) = ExteriorAlgebra.map
      (spinVectorAction (euclideanForm m) s).toLinearMap (equivExterior (euclideanForm m) A) := by
  rw [spinConj_eq_map, CliffordAlgebra.equivExterior_map]; congr 1; ext v
  simp [QuadraticMap.IsometryEquiv.toIsometry_apply]

private theorem equivExterior_pseudoscalar (m : ℕ) :
    extE m (pseudoscalar m) = ExteriorAlgebra.ιMulti ℝ m (stdVec m) := by
  have hmap : pseudoscalar m = (((List.finRange m).map (stdVec m)).map (ιE m)).prod := by
    rw [pseudoscalar_def, List.map_map]; exact congrArg List.prod (by simp [eVec_def])
  rw [hmap, equivExterior_prod_map_ι_of_pairwise_isOrtho (euclideanForm m) (List.pairwise_map.mpr
    ((List.nodup_finRange m).imp fun {i j} hij ↦ isOrtho_stdVec hij)),
    ExteriorAlgebra.ιMulti_apply, List.map_map]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i hi _ ↦ by simp)
private theorem coe_spinToSO (s : spinGroup (euclideanForm m)) :
    ((spinToSpecialOrthogonal (euclideanForm m) s :
      TauCeti.QuadraticMap.specialOrthogonalGroup (euclideanForm m)) :
      (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) = actE m s :=
  LinearEquiv.ext fun v ↦ coe_spinToSpecialOrthogonal_apply _ s v
/-- Conjugation by any Spin element fixes the pseudoscalar `I_m`. -/
@[simp] theorem spinConj_pseudoscalar (s : spinGroup (euclideanForm m)) :
    spinConj s (pseudoscalar m) = pseudoscalar m := by
  apply (extE m).injective
  rw [equivExterior_spinConj, equivExterior_pseudoscalar, ExteriorAlgebra.map_apply_ιMulti]
  let b := Pi.basisFun ℝ (Fin m)
  have hb : (b : Fin m → Fin m → ℝ) = stdVec m :=
    funext fun i ↦ (Pi.basisFun_apply ℝ (Fin m) i).trans (stdVec_def m i).symm
  have hdet := congrArg (fun x : ⋀[ℝ]^m (Fin m → ℝ) ↦ (x : ExteriorAlgebra ℝ (Fin m → ℝ)))
    (b.exteriorPower_ιMulti_eq_det_smul (actE m s ∘ b))
  have hg := TauCeti.QuadraticMap.det_coe_specialOrthogonalGroup
    (spinToSpecialOrthogonal (euclideanForm m) s); rw [coe_spinToSO s] at hg
  have hcomp : b.det (actE m s ∘ b) = 1 := by
    change b.det ((actE m s).toLinearMap ∘ b) = 1; rw [b.det_comp, b.det_self, mul_one]
    simpa [LinearEquiv.coe_det] using congrArg Units.val hg
  simp only [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe] at hdet
  rw [show (actE m s).toLinearMap ∘ stdVec m = actE m s ∘ b from by rw [hb]; rfl,
    hdet, hcomp, one_smul, hb]
/-- `spinConj` commutes with `pseudoscalarDual`. -/
@[simp] theorem spinConj_pseudoscalarDual (s : spinGroup (euclideanForm m))
    (A : GeometricAlgebra m) :
    spinConj s (pseudoscalarDual A) = pseudoscalarDual (spinConj s A) := by
  rw [pseudoscalarDual_def, pseudoscalarDual_def, spinConj_mul_alg, spinConj_pseudoscalar]
/-- `spinConj` commutes equivariantly with left contraction. -/
theorem spinConj_leftContract (s : spinGroup (euclideanForm m)) (v : Fin m → ℝ)
    (A : GeometricAlgebra m) : spinConj s (leftContract v A) =
      leftContract (spinVectorAction (euclideanForm m) s v) (spinConj s A) := by
  rw [spinConj_eq_map, spinConj_eq_map, leftContract_def, leftContract_def,
    CliffordAlgebra.contractLeft_map]; refine congrArg (CliffordAlgebra.map _)
    (congrArg (fun d ↦ CliffordAlgebra.contractLeft d A) (LinearMap.ext fun u ↦ ?_))
  rw [LinearMap.comp_apply, euclidCovector_apply, euclidCovector_apply]
  change v ⬝ᵥ u = actE m s v ⬝ᵥ ((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv
    (euclideanForm m) (spinToOrthogonal (euclideanForm m) s)).toIsometry u)
  rw [QuadraticMap.IsometryEquiv.toIsometry_apply, congrFun
    (TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv _ _) u,
    coe_spinToOrthogonal_apply, spinVectorAction_dotProduct]

/-- Group homomorphism sending `s : spinGroup (euclideanForm m)` to `SO(m, ℝ)`. -/
noncomputable def spinToMatrixSO (m : ℕ) :
    spinGroup (euclideanForm m) →* Matrix.specialOrthogonalGroup (Fin m) ℝ where
  toFun s := ⟨LinearMap.toMatrix' (actE m s).toLinearMap, by
    have hq : euclideanForm m = Matrix.toQuadraticForm' (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext v; rw [← dotProduct_self_eq_euclideanForm, TauCeti.toQuadraticForm'_one_apply]
    rw [TauCeti.toMatrix_mem_specialOrthogonalGroup_iff ℝ (Fin m)
      ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ), ← hq, ← coe_spinToSO s]
    exact (spinToSpecialOrthogonal (euclideanForm m) s).2⟩
  map_one' := Subtype.ext <| by
    change LinearMap.toMatrix' (actE m 1).toLinearMap = 1
    rw [actE, spinVectorAction_one]; exact LinearMap.toMatrix'_one
  map_mul' s t := Subtype.ext <| by
    change LinearMap.toMatrix' (actE m (s * t)).toLinearMap = _
    rw [Submonoid.coe_mul, ← LinearMap.toMatrix'_comp]; congr 1; ext v; simp
/-- Definitional matrix of `spinToMatrixSO m s`. -/
theorem spinToMatrixSO_def (m : ℕ) (s : spinGroup (euclideanForm m)) :
    (spinToMatrixSO m s : Matrix (Fin m) (Fin m) ℝ) =
      LinearMap.toMatrix' (spinVectorAction (euclideanForm m) s).toLinearMap := by rfl
/-- Coordinate matrix evaluation of `spinToMatrixSO`. -/
theorem coe_spinToMatrixSO (m : ℕ) (s : spinGroup (euclideanForm m)) :
    (spinToMatrixSO m s : Matrix (Fin m) (Fin m) ℝ) =
      LinearMap.toMatrix' (spinVectorAction (euclideanForm m) s).toLinearMap := by rfl
/-- `spinToMatrixSO m s` acts on column vectors by `spinVectorAction (euclideanForm m) s`. -/
@[simp] theorem spinToMatrixSO_mulVec (m : ℕ) (s : spinGroup (euclideanForm m))
    (v : Fin m → ℝ) :
    (spinToMatrixSO m s : Matrix (Fin m) (Fin m) ℝ) *ᵥ v =
      spinVectorAction (euclideanForm m) s v := by
  rw [coe_spinToMatrixSO, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

/-! ### 2. Blades, Exterior Multiplication, and OPNS Span -/

/-- The `k`-blade $v_0 \wedge \cdots \wedge v_{k-1} \in \mathbb{G}_m$. -/
noncomputable def wedgeVecs {k : ℕ} (v : Fin k → Fin m → ℝ) : GeometricAlgebra m :=
  (extE m).symm (ExteriorAlgebra.ιMulti ℝ k v)
/-- Definitional unfolding of `wedgeVecs`. -/
theorem wedgeVecs_def {k : ℕ} (v : Fin k → Fin m → ℝ) :
    wedgeVecs v = (equivExterior (euclideanForm m)).symm (ExteriorAlgebra.ιMulti ℝ k v) := by rfl
/-- Image of `wedgeVecs v` in the exterior algebra is `ExteriorAlgebra.ιMulti ℝ k v`. -/
theorem equivExterior_wedgeVecs {k : ℕ} (v : Fin k → Fin m → ℝ) :
    equivExterior (euclideanForm m) (wedgeVecs v) = ExteriorAlgebra.ιMulti ℝ k v :=
  (extE m).apply_symm_apply _
/-- The empty wedge product is `1`. -/
@[simp] theorem wedgeVecs_zero (v : Fin 0 → Fin m → ℝ) : wedgeVecs v = 1 := by
  apply (extE m).injective; rw [equivExterior_wedgeVecs, ExteriorAlgebra.ιMulti_zero_apply]; simp
/-- The 1-blade `wedgeVecs ![u]` equals `ι (euclideanForm m) u`. -/
@[simp] theorem wedgeVecs_fin_one (u : Fin m → ℝ) : wedgeVecs ![u] = ι (euclideanForm m) u := by
  apply (extE m).injective
  rw [equivExterior_wedgeVecs, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, equivExterior_ι]; rfl
/-- The 2-blade `wedgeVecs ![u, w]` equals the bivector `wedge2 u w`. -/
theorem wedgeVecs_fin_two (u w : Fin m → ℝ) : wedgeVecs ![u, w] = wedge2 u w := by
  apply (extE m).injective
  rw [equivExterior_wedgeVecs, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    show ![u, w] 0 = u from rfl, show Matrix.vecTail ![u, w] 0 = w from rfl,
    eq_sub_of_add_eq' (ι_mul_ι_eq_dot_add_wedge2 u w).symm, map_sub,
    CliffordAlgebra.equivExterior_ι_mul, equivExterior_ι, equivExterior_algebraMap,
    CliffordAlgebra.contractLeft_ι, show QuadraticMap.associated (-euclideanForm m) u w =
      -(u ⬝ᵥ w) from by
        simp only [map_neg, LinearMap.neg_apply, QuadraticMap.associated_apply]
        change -(⅟(2 : ℝ) * QuadraticMap.polar (euclideanForm m) u w) = -(u ⬝ᵥ w)
        rw [euclideanForm_polar, ← mul_assoc, invOf_mul_self, one_mul], map_neg, sub_neg_eq_add]
  exact (add_sub_cancel_right _ _).symm

/-- Exterior wedge multiplication `A ∧ B` inside `GeometricAlgebra m`. -/
noncomputable def extMul (A B : GeometricAlgebra m) : GeometricAlgebra m :=
  (extE m).symm (extE m A * extE m B)
/-- Definitional unfolding of `extMul`. -/
theorem extMul_def (A B : GeometricAlgebra m) :
    extMul A B = (equivExterior (euclideanForm m)).symm
      (equivExterior (euclideanForm m) A * equivExterior (euclideanForm m) B) := by rfl
/-- `equivExterior` sends `extMul A B` to the exterior product. -/
theorem equivExterior_extMul (A B : GeometricAlgebra m) :
    equivExterior (euclideanForm m) (extMul A B) =
      equivExterior (euclideanForm m) A * equivExterior (euclideanForm m) B :=
  (extE m).apply_symm_apply _
/-- `spinConj` preserves `extMul`. -/
@[simp] theorem spinConj_extMul (s : spinGroup (euclideanForm m)) (A B : GeometricAlgebra m) :
    spinConj s (extMul A B) = extMul (spinConj s A) (spinConj s B) := by
  apply (extE m).injective; simp only [equivExterior_spinConj, equivExterior_extMul, map_mul]
/-- Scalar multiplication pulls out of `extMul` on the left. -/
@[simp] theorem smul_extMul (c : ℝ) (A B : GeometricAlgebra m) :
    extMul (c • A) B = c • extMul A B := by
  apply (extE m).injective; simp only [equivExterior_extMul, map_smul, smul_mul_assoc]
/-- Scalar multiplication pulls out of `extMul` on the right. -/
@[simp] theorem extMul_smul (A : GeometricAlgebra m) (c : ℝ) (B : GeometricAlgebra m) :
    extMul A (c • B) = c • extMul A B := by
  apply (extE m).injective; simp only [equivExterior_extMul, map_smul, mul_smul_comm]
/-- `extMul` of two vector tuples is `wedgeVecs` of their concatenation. -/
theorem extMul_wedgeVecs {k l : ℕ} (u : Fin k → Fin m → ℝ) (w : Fin l → Fin m → ℝ) :
    extMul (wedgeVecs u) (wedgeVecs w) = wedgeVecs (Fin.append u w) := by
  apply (extE m).injective
  simp only [equivExterior_extMul, equivExterior_wedgeVecs, ExteriorAlgebra.ιMulti_mul_ιMulti]
/-- `extMul` with a vector on the right appends it via `Fin.snoc`. -/
theorem extMul_wedgeVecs_ι {k : ℕ} (u : Fin k → Fin m → ℝ) (z : Fin m → ℝ) :
    extMul (wedgeVecs u) (ι (euclideanForm m) z) = wedgeVecs (Fin.snoc u z) := by
  apply (extE m).injective
  rw [equivExterior_extMul, equivExterior_wedgeVecs, equivExterior_wedgeVecs, equivExterior_ι,
    show ExteriorAlgebra.ι ℝ z = ExteriorAlgebra.ιMulti ℝ 1 ![z] from by
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl,
    ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1; ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd 1 j = j.castSucc from rfl, Fin.snoc_castSucc]
  · rw [Fin.append_right, Fin.fin_one_eq_zero j, Matrix.cons_val_zero,
      show Fin.natAdd k 0 = Fin.last k from Fin.ext rfl, Fin.snoc_last]
/-- Membership in `opns A` expressed via `extMul` on the right. -/
theorem mem_opns_iff_extMul_right {k : ℕ} (u : Fin k → Fin m → ℝ) (z : Fin m → ℝ) :
    z ∈ opns (wedgeVecs u) ↔ extMul (wedgeVecs u) (ι (euclideanForm m) z) = 0 := by
  rw [mem_opns_iff, equivExterior_wedgeVecs, ← (extE m).injective.eq_iff, equivExterior_extMul,
    equivExterior_wedgeVecs, equivExterior_ι, map_zero, ExteriorAlgebra.ι_mul_ιMulti_anticomm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have h' := congrArg ((((-1 : ℤˣ) ^ k)⁻¹ : ℤˣ) • ·) h
  simpa only [inv_smul_smul, smul_zero] using h'
/-- `spinConj` acts on `wedgeVecs` by transforming each factor vector. -/
theorem spinConj_wedgeVecs {k : ℕ} (s : spinGroup (euclideanForm m)) (v : Fin k → Fin m → ℝ) :
    spinConj s (wedgeVecs v) =
      wedgeVecs (fun i ↦ spinVectorAction (euclideanForm m) s (v i)) := by
  apply (extE m).injective
  rw [equivExterior_spinConj, equivExterior_wedgeVecs, equivExterior_wedgeVecs,
    ExteriorAlgebra.map_apply_ιMulti]; rfl
/-- Conjugating a multivector by `s` transforms its outer product null space. -/
theorem opns_spinConj (s : spinGroup (euclideanForm m)) (A : GeometricAlgebra m) :
    opns (spinConj s A) = (opns A).map (spinVectorAction (euclideanForm m) s).toLinearMap := by
  let e := actE m s
  ext y; simp only [Submodule.mem_map, mem_opns_iff, equivExterior_spinConj, LinearEquiv.coe_coe]
  refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩, fun ⟨x, hx, hx_eq⟩ ↦ ?_⟩
  · have hmap : ExteriorAlgebra.map e.toLinearMap
        (ExteriorAlgebra.ι ℝ (e.symm y) * extE m A) = 0 := by
      simpa [map_mul, ExteriorAlgebra.map_apply_ι] using hy
    exact (ExteriorAlgebra.map_injective ⟨e.symm.toLinearMap, by ext v; simp⟩)
      (hmap.trans (map_zero _).symm)
  · subst hx_eq; change ExteriorAlgebra.ι ℝ (e.toLinearMap x) * _ = 0
    rw [← ExteriorAlgebra.map_apply_ι, ← map_mul, hx, map_zero]

private theorem exists_basis_exteriorAlgebra_wedgeVecs {k : ℕ} (v : Fin k → Fin m → ℝ)
    (hv : LinearIndependent ℝ v) :
    ∃ (r : ℕ) (b : Module.Basis (Fin (k + r)) ℝ (Fin m → ℝ)) (s : Finset (Fin (k + r))),
      b.ExteriorAlgebra s = ExteriorAlgebra.ιMulti ℝ k v ∧
        b '' (s : Set (Fin (k + r))) = Set.range v := by
  classical
  let W := Submodule.span ℝ (Set.range v); let W' := W.exists_isCompl.choose
  let b : Module.Basis (Fin (k + Module.finrank ℝ W')) ℝ (Fin m → ℝ) :=
    (((Module.Basis.span hv).prod (Module.finBasis ℝ W')).map
      (W.prodEquivOfIsCompl W' W.exists_isCompl.choose_spec)).reindex finSumFinEquiv
  let s : Finset (Fin (k + Module.finrank ℝ W')) :=
    Finset.univ.map ⟨Fin.castAdd _, Fin.castAdd_injective k _⟩
  have hb_apply (i : Fin k) : b (Fin.castAdd _ i) = v i := by
    dsimp only [b]; rw [Module.Basis.coe_reindex, Function.comp_apply,
      finSumFinEquiv_symm_apply_castAdd]; simp [Module.Basis.prod_apply]
  have hs_sort : s.sort = (List.finRange k).map (Fin.castAdd _) := by
    refine List.Perm.eq_of_sortedLE s.sortedLT_sort.sortedLE
      (((List.sortedLT_finRange k).pairwise.map (Fin.castAdd _) fun _ _ h ↦
        Fin.lt_def.mpr (Fin.lt_def.mp h)).sortedLT).sortedLE ?_
    rw [List.perm_iff_count]; intro x; rw [(s.sort_nodup _).count,
      ((List.nodup_finRange k).map (Fin.castAdd_injective k _)).count]; congr 1; simp [s]
  refine ⟨_, b, s, ?_, by ext x; simp [s, hb_apply]⟩
  rw [b.exteriorAlgebra_eq_prod_map_sort s, hs_sort, ExteriorAlgebra.ιMulti_apply, List.map_map]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_apply]
    congr 1; convert hb_apply ⟨i, by simpa using hi⟩; simp)

/-- A wedge product of linearly independent vectors is nonzero. -/
theorem wedgeVecs_ne_zero_of_linearIndependent {k : ℕ} {v : Fin k → Fin m → ℝ}
    (hv : LinearIndependent ℝ v) : wedgeVecs v ≠ 0 := by
  obtain ⟨_, b, s, h1, _⟩ := exists_basis_exteriorAlgebra_wedgeVecs v hv
  intro hz; have hz' := congrArg (extE m) hz
  rw [equivExterior_wedgeVecs, map_zero, ← h1] at hz'; exact b.ExteriorAlgebra.ne_zero s hz'
/-- For linearly independent `v`, `opns (wedgeVecs v) = Submodule.span ℝ (Set.range v)`. -/
theorem opns_wedgeVecs_eq_span {k : ℕ} {v : Fin k → Fin m → ℝ} (hv : LinearIndependent ℝ v) :
    opns (wedgeVecs v) = Submodule.span ℝ (Set.range v) := by
  obtain ⟨_, b, s, h1, h2⟩ := exists_basis_exteriorAlgebra_wedgeVecs v hv
  ext x; rw [mem_opns_iff, equivExterior_wedgeVecs, ← h1, b.ι_mul_exteriorAlgebra_eq_zero_iff, h2]

/-- The prefix blade `x 0 ∧ ⋯ ∧ x (k - 1)` for `k ≤ m`. -/
noncomputable def wedgePrefix (x : Fin m → Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    GeometricAlgebra m := wedgeVecs (fun i : Fin k ↦ x (Fin.castLE hk i))
/-- Definitional unfolding of `wedgePrefix`. -/
theorem wedgePrefix_def (x : Fin m → Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    wedgePrefix x k hk = wedgeVecs (fun i : Fin k ↦ x (Fin.castLE hk i)) := by rfl
/-- The `0`-prefix blade is `1`. -/
@[simp] theorem wedgePrefix_zero (x : Fin m → Fin m → ℝ) (hk : 0 ≤ m) :
    wedgePrefix x 0 hk = 1 := wedgeVecs_zero _
/-- The full-length prefix blade `wedgePrefix x m le_rfl` equals `wedgeVecs x`. -/
@[simp] theorem wedgePrefix_self (x : Fin m → Fin m → ℝ) :
    wedgePrefix x m le_rfl = wedgeVecs x := by simp [wedgePrefix_def]
/-- Inductive step for `wedgePrefix`. -/
theorem wedgePrefix_succ (x : Fin m → Fin m → ℝ) {k : ℕ} (hk : k + 1 ≤ m) :
    wedgePrefix x (k + 1) hk =
      extMul (wedgePrefix x k (Nat.le_of_succ_le hk)) (ι (euclideanForm m) (x ⟨k, hk⟩)) := by
  rw [wedgePrefix_def, wedgePrefix_def, extMul_wedgeVecs_ι]
  congr 1; ext i; refine Fin.lastCases (by rw [Fin.snoc_last]; rfl) (fun j ↦ by simp) i
/-- Prefix blades of a linearly independent tuple are nonzero. -/
theorem wedgePrefix_ne_zero_of_linearIndependent {x : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) {k : ℕ} (hk : k ≤ m) : wedgePrefix x k hk ≠ 0 :=
  wedgeVecs_ne_zero_of_linearIndependent (hx.comp _ (Fin.castLE_injective hk))
/-- OPNS of a prefix blade equals the span of the first `k` vectors. -/
theorem opns_wedgePrefix_eq_span {x : Fin m → Fin m → ℝ} (hx : LinearIndependent ℝ x) {k : ℕ}
    (hk : k ≤ m) : opns (wedgePrefix x k hk) =
      Submodule.span ℝ (Set.range (fun i : Fin k ↦ x (Fin.castLE hk i))) :=
  opns_wedgeVecs_eq_span (hx.comp _ (Fin.castLE_injective hk))
/-- `spinConj` commutes with `wedgePrefix`. -/
theorem spinConj_wedgePrefix (s : spinGroup (euclideanForm m)) (x : Fin m → Fin m → ℝ) {k : ℕ}
    (hk : k ≤ m) : spinConj s (wedgePrefix x k hk) =
      wedgePrefix (fun i ↦ spinVectorAction (euclideanForm m) s (x i)) k hk :=
  spinConj_wedgeVecs s _

/-! ### 3. Orthogonal Complements and Lemmas `\label{l2}`, `\label{l2b}`, `\label{l3}` -/

/-- Orthogonal complement with respect to the Euclidean dot product on `Fin m → ℝ`. -/
def dotOrtho (S : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∀ w ∈ S, v ⬝ᵥ w = 0}
  zero_mem' w _ := zero_dotProduct w
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  smul_mem' c {v} hv w hw := by simp [smul_dotProduct, hv w hw]
/-- Membership criterion for `dotOrtho`. -/
@[simp] theorem mem_dotOrtho_iff {S : Submodule ℝ (Fin m → ℝ)} {v : Fin m → ℝ} :
    v ∈ dotOrtho S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := Iff.rfl

private noncomputable def toEuclid (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
private theorem inner_toEuclid {m : ℕ} (u v : Fin m → ℝ) :
    inner ℝ (toEuclid m u) (toEuclid m v) = u ⬝ᵥ v := by
  change inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
private theorem dotOrtho_eq_orthogonal {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) :
    dotOrtho S = ((S.map (toEuclid m).toLinearMap)ᗮ).map (toEuclid m).symm.toLinearMap := by
  ext v; simp only [mem_dotOrtho_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    Submodule.mem_orthogonal]; constructor
  · intro hv; refine ⟨toEuclid m v, ?_, (toEuclid m).symm_apply_apply v⟩
    rintro _ ⟨w, hw, rfl⟩; rw [inner_toEuclid, dotProduct_comm, hv w hw]
  · rintro ⟨z, hz, rfl⟩ w hw
    have hzw := hz (toEuclid m w) ⟨w, hw, rfl⟩
    rwa [← (toEuclid m).apply_symm_apply z, inner_toEuclid, dotProduct_comm] at hzw
/-- Double orthogonal complement under `dotOrtho` is the identity on subspaces. -/
@[simp] theorem dotOrtho_dotOrtho (S : Submodule ℝ (Fin m → ℝ)) : dotOrtho (dotOrtho S) = S := by
  rw [dotOrtho_eq_orthogonal, dotOrtho_eq_orthogonal, show
    (((S.map (toEuclid m).toLinearMap)ᗮ).map (toEuclid m).symm.toLinearMap).map
      (toEuclid m).toLinearMap = (S.map (toEuclid m).toLinearMap)ᗮ from by ext x; simp,
    Submodule.orthogonal_orthogonal]; ext x; simp
/-- Dimension formula `dim S + dim (dotOrtho S) = m`. -/
theorem finrank_add_finrank_dotOrtho (S : Submodule ℝ (Fin m → ℝ)) :
    Module.finrank ℝ S + Module.finrank ℝ (dotOrtho S) = m := by
  rw [dotOrtho_eq_orthogonal, LinearEquiv.finrank_map_eq (toEuclid m).symm _,
    ← LinearEquiv.finrank_map_eq (toEuclid m) S,
    Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
/-- Any vector in `S ⊓ dotOrtho S` is zero. -/
theorem eq_zero_of_mem_of_mem_dotOrtho {S : Submodule ℝ (Fin m → ℝ)} {v : Fin m → ℝ}
    (hvS : v ∈ S) (hvO : v ∈ dotOrtho S) : v = 0 := by
  rw [← euclideanForm_eq_zero_iff, ← dotProduct_self_eq_euclideanForm]; exact hvO v hvS
/-- `S ⊓ dotOrtho S = ⊥`. -/
@[simp] theorem inf_dotOrtho_eq_bot (S : Submodule ℝ (Fin m → ℝ)) : S ⊓ dotOrtho S = ⊥ :=
  eq_bot_iff.mpr fun _ h ↦ eq_zero_of_mem_of_mem_dotOrtho h.1 h.2
/-- Antitonicity of `dotOrtho`. -/
theorem dotOrtho_anti {S T : Submodule ℝ (Fin m → ℝ)} (h : S ≤ T) :
    dotOrtho T ≤ dotOrtho S := fun _ hv w hw ↦ hv w (h hw)
/-- Membership in `dotOrtho` of a span reduces to orthogonality on generators. -/
theorem mem_dotOrtho_span_range_iff {ι : Type*} (f : ι → Fin m → ℝ) (v : Fin m → ℝ) :
    v ∈ dotOrtho (Submodule.span ℝ (Set.range f)) ↔ ∀ i, v ⬝ᵥ f i = 0 := by
  refine ⟨fun hv i ↦ hv (f i) (Submodule.subset_span ⟨i, rfl⟩), fun hv w hw ↦ ?_⟩
  induction hw using Submodule.span_induction with
  | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact hv i
  | zero => simp
  | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul _ _ _ ha => simp [dotProduct_smul, ha]

/-- **Lemma `\label{l2}`**: if `x` is linearly independent and `x`, `y` have identical pairwise dot
products and identical prefix blades `x 0 ∧ ⋯ ∧ x (k-1) = y 0 ∧ ⋯ ∧ y (k-1)` for all `k ≤ m`
(which automatically implies linear independence of `y` and equality of the outer-product-null-space
flags `NO(x_1 ∧ ⋯ ∧ x_k) = NO(y_1 ∧ ⋯ ∧ y_k)`), then `x = y`. -/
theorem eq_of_dotProduct_eq_of_wedgePrefix_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j)
    (hwedge : ∀ k (hk : k ≤ m), wedgePrefix x k hk = wedgePrefix y k hk) : x = y := by
  have hprefix : ∀ i : ℕ, ∀ hi : i < m, x ⟨i, hi⟩ = y ⟨i, hi⟩ := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; let f : Fin i → Fin m → ℝ := fun t ↦ x (Fin.castLE hi.le t)
      have hfeq : (fun t : Fin i ↦ y (Fin.castLE hi.le t)) = f :=
        funext fun t ↦ (ih t.1 t.2 (lt_trans t.2 hi)).symm
      have hsucc := hwedge (i + 1) hi
      rw [wedgePrefix_succ x hi, wedgePrefix_succ y hi, wedgePrefix_def y i hi.le, hfeq,
        ← wedgePrefix_def x i hi.le] at hsucc
      have hspan : y ⟨i, hi⟩ - x ⟨i, hi⟩ ∈ Submodule.span ℝ (Set.range f) := by
        rw [← opns_wedgePrefix_eq_span hx hi.le, wedgePrefix_def, mem_opns_iff_extMul_right,
          ← wedgePrefix_def]
        apply (extE m).injective; have hs := congrArg (extE m) hsucc.symm
        simp only [equivExterior_extMul, map_sub, equivExterior_ι, mul_sub, map_zero,
          sub_eq_zero] at hs ⊢; exact hs
      have hortho : y ⟨i, hi⟩ - x ⟨i, hi⟩ ∈ dotOrtho (Submodule.span ℝ (Set.range f)) := by
        rw [mem_dotOrtho_span_range_iff]; intro t; rw [sub_dotProduct, sub_eq_zero]
        conv_lhs => rw [← congrFun hfeq t, ← hdot ⟨i, hi⟩ (Fin.castLE hi.le t)]
      exact (sub_eq_zero.mp (eq_zero_of_mem_of_mem_dotOrtho hspan hortho)).symm
  ext i j; exact congrFun (hprefix i.1 i.2) j

/-- **Lemma `\label{l2b}`** (repaired from compiled typo `NO(x)=NO(x)`):
cancellation of a common right wedge factor `z` when outer product null spaces match. -/
theorem wedgeVecs_eq_of_opns_eq {k : ℕ} {x y : Fin k → Fin m → ℝ} {z : Fin m → ℝ}
    (hx : LinearIndependent ℝ (Fin.snoc x z)) (hy : LinearIndependent ℝ (Fin.snoc y z))
    (hw : wedgeVecs (Fin.snoc x z) = wedgeVecs (Fin.snoc y z))
    (hno : opns (wedgeVecs x) = opns (wedgeVecs y)) : wedgeVecs x = wedgeVecs y := by
  have hx0 : LinearIndependent ℝ x :=
    (show x = Fin.snoc x z ∘ Fin.castSucc by ext i j; simp) ▸ hx.comp _ (Fin.castSucc_injective k)
  have hy0 : LinearIndependent ℝ y :=
    (show y = Fin.snoc y z ∘ Fin.castSucc by ext i j; simp) ▸ hy.comp _ (Fin.castSucc_injective k)
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp
    (ExteriorAlgebra.ιMulti_mem_span_of_mem_span x y fun i ↦ by
      rw [← opns_wedgeVecs_eq_span hx0, hno, opns_wedgeVecs_eq_span hy0]
      exact Submodule.subset_span ⟨i, rfl⟩)
  have hwy : wedgeVecs y = β • wedgeVecs x := by
    apply (extE m).injective; rw [equivExterior_wedgeVecs, map_smul, equivExterior_wedgeVecs]
    exact hβ.symm
  have hsnoc : wedgeVecs (Fin.snoc y z) = β • wedgeVecs (Fin.snoc x z) := by
    rw [← extMul_wedgeVecs_ι, ← extMul_wedgeVecs_ι, hwy, smul_extMul]
  have hzero : (1 - β) • wedgeVecs (Fin.snoc x z) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero, ← hsnoc, hw]
  rw [hwy, (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right
    (wedgeVecs_ne_zero_of_linearIndependent hx))).symm, one_smul]
/-- Prefix-indexed corollary of Lemma `\label{l2b}` (`wedgeVecs_eq_of_opns_eq`). -/
theorem wedgePrefix_eq_of_opns_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y) {k : ℕ} (hk : k + 1 ≤ m)
    (hlast : x ⟨k, hk⟩ = y ⟨k, hk⟩)
    (hw : wedgePrefix x (k + 1) hk = wedgePrefix y (k + 1) hk)
    (hno : opns (wedgePrefix x k (Nat.le_of_succ_le hk)) =
      opns (wedgePrefix y k (Nat.le_of_succ_le hk))) :
    wedgePrefix x k (Nat.le_of_succ_le hk) = wedgePrefix y k (Nat.le_of_succ_le hk) := by
  have hxs : Fin.snoc (fun i : Fin k ↦ x (Fin.castLE (Nat.le_of_succ_le hk) i)) (y ⟨k, hk⟩) =
      fun i : Fin (k + 1) ↦ x (Fin.castLE hk i) := by
    ext i j; refine Fin.lastCases (by rw [Fin.snoc_last,
      show Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ from Fin.ext rfl]; exact congrFun hlast.symm j)
      (fun _ ↦ by simp) i
  have hys : Fin.snoc (fun i : Fin k ↦ y (Fin.castLE (Nat.le_of_succ_le hk) i)) (y ⟨k, hk⟩) =
      fun i : Fin (k + 1) ↦ y (Fin.castLE hk i) := by
    ext i j; refine Fin.lastCases (by rw [Fin.snoc_last,
      show Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ from Fin.ext rfl]) (fun _ ↦ by simp) i
  exact wedgeVecs_eq_of_opns_eq (z := y ⟨k, hk⟩) (hxs ▸ hx.comp _ (Fin.castLE_injective hk))
    (hys ▸ hy.comp _ (Fin.castLE_injective hk)) (by rw [hxs, hys]; exact hw) hno

private theorem ι_sq_one {v : Fin m → ℝ} (hv : euclideanForm m v = 1) :
    ιE m v * ιE m v = 1 := by rw [ι_sq_scalar, hv, map_one]
/-- Antipodal $\pi$-rotation `ι nW * ι u` in the plane spanned by unit vectors `nW`, `u`. -/
noncomputable def spinPiRotation {nW u : Fin m → ℝ}
    (hnW : euclideanForm m nW = 1) (hu : euclideanForm m u = 1) : spinGroup (euclideanForm m) :=
  ⟨ιE m nW * ιE m u,
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one nW u (by rw [hnW, hu, mul_one])⟩
/-- Underlying Clifford element of `spinPiRotation`. -/
@[simp] theorem coe_spinPiRotation {nW u : Fin m → ℝ}
    (hnW : euclideanForm m nW = 1) (hu : euclideanForm m u = 1) :
    (spinPiRotation hnW hu : GeometricAlgebra m) =
      ι (euclideanForm m) nW * ι (euclideanForm m) u := by rfl
/-- When `u ⬝ᵥ nW = 0` and `nV + nW = 0`, `spinPiRotation hnW hu` sends `nV` to `nW`. -/
theorem spinVectorAction_spinPiRotation_of_neg {nV nW u : Fin m → ℝ}
    (hnW : euclideanForm m nW = 1) (hu : euclideanForm m u = 1)
    (hanti : nV + nW = 0) (hunW : u ⬝ᵥ nW = 0) :
    spinVectorAction (euclideanForm m) (spinPiRotation hnW hu) nV = nW := by
  apply ι_injective (euclideanForm m)
  have hc := ι_mul_ι_comm_of_isOrtho (euclideanForm_isOrtho_iff.mpr hunW)
  rw [ι_spinVectorAction_apply, coe_spinPiRotation, star_mul, star_ι, star_ι, neg_mul_neg,
    eq_neg_of_add_eq_zero_left hanti, map_neg]
  simp only [mul_assoc, mul_neg, neg_mul]
  rw [hc, mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc (ιE m nW) (ιE m nW),
    ι_sq_one hnW, one_mul, ι_sq_one hu, mul_one]
/-- `spinPiRotation hnW hu` fixes every vector orthogonal to both `nW` and `u`. -/
theorem spinVectorAction_spinPiRotation_of_ortho {nW u x : Fin m → ℝ}
    (hnW : euclideanForm m nW = 1) (hu : euclideanForm m u = 1)
    (hxW : x ⬝ᵥ nW = 0) (hxu : x ⬝ᵥ u = 0) :
    spinVectorAction (euclideanForm m) (spinPiRotation hnW hu) x = x := by
  apply ι_injective (euclideanForm m)
  have h1 := ι_mul_ι_comm_of_isOrtho (euclideanForm_isOrtho_iff.mpr hxu)
  have h2 := ι_mul_ι_comm_of_isOrtho (euclideanForm_isOrtho_iff.mpr hxW)
  rw [ι_spinVectorAction_apply, coe_spinPiRotation, star_mul, star_ι, star_ι, neg_mul_neg]
  simp only [mul_assoc]; rw [← mul_assoc (ιE m x) (ιE m u), h1]
  simp only [neg_mul, mul_neg, mul_assoc]
  rw [h2, mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc (ιE m u), ι_sq_one hu, one_mul,
    ← mul_assoc (ιE m nW), ι_sq_one hnW, one_mul]

private theorem hyperplane_eq_dotOrtho_normal
    (V Vnext : Submodule ℝ (Fin m → ℝ)) (hVV : V ≤ Vnext)
    (hdim : Module.finrank ℝ V + 1 = Module.finrank ℝ Vnext)
    {nV : Fin m → ℝ} (hnV_mem : nV ∈ Vnext ⊓ dotOrtho V) (hnV : euclideanForm m nV = 1) :
    V ⊔ dotOrtho Vnext = dotOrtho (Submodule.span ℝ {nV}) ∧
      (V ⊔ dotOrtho Vnext) ⊓ Vnext = V := by
  have hnV0 : nV ≠ 0 := fun h ↦ by simp [h] at hnV
  have hle : V ⊔ dotOrtho Vnext ≤ dotOrtho (Submodule.span ℝ {nV}) := by
    refine sup_le ?_ ?_ <;> intro x hx w hw <;> rw [Submodule.mem_span_singleton] at hw <;>
      obtain ⟨c, rfl⟩ := hw
    · simp [dotProduct_smul, dotProduct_comm, hnV_mem.2 x hx]
    · simp [dotProduct_smul, hx nV hnV_mem.1]
  have hdisj_next : Disjoint V (dotOrtho Vnext) := disjoint_iff.mpr (eq_bot_iff.mpr fun _ h ↦
    eq_zero_of_mem_of_mem_dotOrtho (hVV h.1) h.2)
  have hsum_sup := Submodule.finrank_sup_add_finrank_inf_eq V (dotOrtho Vnext)
  rw [hdisj_next.eq_bot, finrank_bot, add_zero] at hsum_sup
  have hd1 := finrank_add_finrank_dotOrtho Vnext
  have hd2 := finrank_add_finrank_dotOrtho (Submodule.span ℝ {nV})
  have h1 := finrank_span_singleton (K := ℝ) hnV0
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨heq, le_antisymm (fun x ⟨hxH, hxVn⟩ ↦ ?_) (le_inf le_sup_left hVV)⟩
  have hdisj : Disjoint V (Vnext ⊓ dotOrtho V) := disjoint_iff.mpr (eq_bot_iff.mpr fun _ h ↦
    eq_zero_of_mem_of_mem_dotOrtho h.1 h.2.2)
  have hsf := Submodule.finrank_sup_add_finrank_inf_eq V (Vnext ⊓ dotOrtho V)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsf
  have hle_sum : Module.finrank ℝ V + Module.finrank ℝ ↥(Vnext ⊓ dotOrtho V) ≤
      Module.finrank ℝ Vnext :=
    hsf.symm.trans_le (Submodule.finrank_mono (sup_le hVV inf_le_left))
  have hpos : 0 < Module.finrank ℝ ↥(Vnext ⊓ dotOrtho V) := Nat.pos_of_ne_zero fun hz ↦ by
    rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hnV_mem; exact hnV0 hnV_mem
  have hspan_nV : Submodule.span ℝ {nV} = Vnext ⊓ dotOrtho V := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hnV_mem)) (by rw [h1]; omega)
  have hcomp : V ⊔ (Vnext ⊓ dotOrtho V) = Vnext :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hVV inf_le_left) (by omega)
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (hcomp ▸ hxVn)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_nV ▸ hw)
  have hdot0 : (v + c • nV) ⬝ᵥ nV = 0 := (heq ▸ hxH) nV (Submodule.subset_span rfl)
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm v nV, hnV_mem.2 v hv,
    zero_add, dotProduct_self_eq_euclideanForm, hnV, mul_one] at hdot0
  simpa [hdot0] using hv

/-- General form of **Lemma `\label{l3}`**: any rotor sending unit normal `nV` to `nW` while
fixing `dotOrtho Vnext` pointwise maps `V` to `W`. -/
theorem flag_step_rotor_of_action {V Vnext W Wnext : Submodule ℝ (Fin m → ℝ)}
    (hVV : V ≤ Vnext) (hWW : W ≤ Wnext) (hVW : Vnext = Wnext)
    (hdimV : Module.finrank ℝ V + 1 = Module.finrank ℝ Vnext)
    (hdimW : Module.finrank ℝ W + 1 = Module.finrank ℝ Wnext)
    {nV nW : Fin m → ℝ}
    (hnV_mem : nV ∈ Vnext ⊓ dotOrtho V) (hnV : euclideanForm m nV = 1)
    (hnW_mem : nW ∈ Wnext ⊓ dotOrtho W) (hnW : euclideanForm m nW = 1)
    (R : spinGroup (euclideanForm m)) (hRn : spinVectorAction (euclideanForm m) R nV = nW)
    (hRfix : ∀ x ∈ dotOrtho Vnext, spinVectorAction (euclideanForm m) R x = x) :
    V.map (spinVectorAction (euclideanForm m) R).toLinearMap = W := by
  have ⟨hHV, _⟩ := hyperplane_eq_dotOrtho_normal V Vnext hVV hdimV hnV_mem hnV
  have ⟨hHW, hWint⟩ := hyperplane_eq_dotOrtho_normal W Wnext hWW hdimW hnW_mem hnW
  have hmap_next : Vnext.map (actE m R).toLinearMap ≤ Wnext := by
    rintro _ ⟨v, hv, rfl⟩; rw [← hVW, ← dotOrtho_dotOrtho Vnext, mem_dotOrtho_iff]
    intro x hx; rw [← hRfix x hx, LinearEquiv.coe_coe, spinVectorAction_dotProduct,
      dotProduct_comm]; exact hx v hv
  have hmap_H : (V ⊔ dotOrtho Vnext).map (actE m R).toLinearMap ≤ W ⊔ dotOrtho Wnext := by
    rintro _ ⟨v, hv, rfl⟩; rw [hHW, mem_dotOrtho_iff]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [LinearEquiv.coe_coe, dotProduct_smul, ← hRn, spinVectorAction_dotProduct, dotProduct_comm,
      dotProduct_comm, (mem_dotOrtho_iff.mp (hHV ▸ hv)) nV (Submodule.subset_span rfl), smul_zero]
  refine Submodule.eq_of_le_of_finrank_eq (fun _ ⟨v, hv, he⟩ ↦ he ▸ hWint ▸
    ⟨hmap_H ⟨v, Submodule.mem_sup_left hv, rfl⟩, hmap_next ⟨v, hVV hv, rfl⟩⟩) ?_
  have hfin := congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S) hVW
  rw [LinearEquiv.finrank_map_eq (actE m R) V]; omega
/-- **Lemma `\label{l3}`**: `spinRotorBetweenUnits` between the hyperplanes maps `V` onto `W`
and fixes `dotOrtho Vnext` pointwise. -/
theorem flag_step_rotor {V Vnext W Wnext : Submodule ℝ (Fin m → ℝ)}
    (hVV : V ≤ Vnext) (hWW : W ≤ Wnext) (hVW : Vnext = Wnext)
    (hdimV : Module.finrank ℝ V + 1 = Module.finrank ℝ Vnext)
    (hdimW : Module.finrank ℝ W + 1 = Module.finrank ℝ Wnext)
    {nV nW : Fin m → ℝ}
    (hnV_mem : nV ∈ Vnext ⊓ dotOrtho V) (hnV : euclideanForm m nV = 1)
    (hnW_mem : nW ∈ Wnext ⊓ dotOrtho W) (hnW : euclideanForm m nW = 1) (hne : nV + nW ≠ 0) :
    V.map (spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hnV hnW hne)).toLinearMap =
        W ∧ ∀ x ∈ dotOrtho Vnext,
        spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hnV hnW hne) x = x := by
  have hfix : ∀ x ∈ dotOrtho Vnext, actE m (spinRotorBetweenUnits hnV hnW hne) x = x :=
    fun x hx ↦ spinVectorAction_spinRotorBetweenUnits_of_ortho hnV hnW hne
      (hx nV hnV_mem.1) (hx nW (hVW ▸ hnW_mem.1))
  exact ⟨flag_step_rotor_of_action hVV hWW hVW hdimV hdimW hnV_mem hnV hnW_mem hnW
    (spinRotorBetweenUnits hnV hnW hne)
    (spinVectorAction_spinRotorBetweenUnits_left hnV hnW hne) hfix, hfix⟩
/-- **Lemma `\label{l3}` (antipodal $\pi$-rotation case)**: when `nV + nW = 0`, any unit vector
`u ∈ V` gives `spinPiRotation hnW hu` mapping `V` to `W` and fixing `dotOrtho Vnext`. -/
theorem flag_step_rotor_antipodal {V Vnext W Wnext : Submodule ℝ (Fin m → ℝ)}
    (hVV : V ≤ Vnext) (hWW : W ≤ Wnext) (hVW : Vnext = Wnext)
    (hdimV : Module.finrank ℝ V + 1 = Module.finrank ℝ Vnext)
    (hdimW : Module.finrank ℝ W + 1 = Module.finrank ℝ Wnext)
    {nV nW u : Fin m → ℝ}
    (hnV_mem : nV ∈ Vnext ⊓ dotOrtho V) (hnV : euclideanForm m nV = 1)
    (hnW_mem : nW ∈ Wnext ⊓ dotOrtho W) (hnW : euclideanForm m nW = 1)
    (hanti : nV + nW = 0) (hu_mem : u ∈ V) (hu : euclideanForm m u = 1) :
    V.map (spinVectorAction (euclideanForm m) (spinPiRotation hnW hu)).toLinearMap = W ∧
      ∀ x ∈ dotOrtho Vnext,
        spinVectorAction (euclideanForm m) (spinPiRotation hnW hu) x = x := by
  have hunW : u ⬝ᵥ nW = 0 := by
    have hunV : u ⬝ᵥ nV = 0 := dotProduct_comm u nV ▸ hnV_mem.2 u hu_mem
    rwa [eq_neg_of_add_eq_zero_left hanti, dotProduct_neg, neg_eq_zero] at hunV
  have hfix : ∀ x ∈ dotOrtho Vnext, actE m (spinPiRotation hnW hu) x = x :=
    fun x hx ↦ spinVectorAction_spinPiRotation_of_ortho hnW hu
      (hx nW (hVW ▸ hnW_mem.1)) (hx u (hVV hu_mem))
  exact ⟨flag_step_rotor_of_action hVV hWW hVW hdimV hdimW hnV_mem hnV hnW_mem hnW
    (spinPiRotation hnW hu)
    (spinVectorAction_spinPiRotation_of_neg hnW hu hanti hunW) hfix, hfix⟩

/-! ### 4. Constructive Algorithm `\label{algor}` and Theorem `\label{thm}` -/

/-- Unit normalization `v / √(Q_m v)` in `Fin m → ℝ`. -/
noncomputable def unitize (v : Fin m → ℝ) : Fin m → ℝ := (Real.sqrt (euclideanForm m v))⁻¹ • v
/-- Definitional unfolding of `unitize`. -/
theorem unitize_def (v : Fin m → ℝ) : unitize v = (Real.sqrt (euclideanForm m v))⁻¹ • v := by rfl
/-- Unit normalization of a nonzero vector has Euclidean form `1`. -/
theorem euclideanForm_unitize {v : Fin m → ℝ} (hv : v ≠ 0) : euclideanForm m (unitize v) = 1 := by
  have hpos : 0 < euclideanForm m v :=
    lt_of_le_of_ne (euclideanForm_nonneg m v) (Ne.symm (mt euclideanForm_eq_zero_iff.mp hv))
  rw [unitize_def, QuadraticMap.map_smul, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
/-- Scaling by a positive scalar leaves `unitize` invariant. -/
theorem unitize_smul_pos {c : ℝ} (hc : 0 < c) (v : Fin m → ℝ) : unitize (c • v) = unitize v := by
  rw [unitize_def, unitize_def, QuadraticMap.map_smul, smul_eq_mul,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
/-- Unit normal vector `(V_i ∧ W_{i+1}^*)^*` extracted from blades `V_i` and `W_{i+1}`. -/
noncomputable def hyperplaneNormal (Vi Wnext : GeometricAlgebra m) : Fin m → ℝ :=
  unitize (ιInv (euclideanForm m) (pseudoscalarDual (extMul Vi (pseudoscalarDual Wnext))))
/-- Definitional unfolding of `hyperplaneNormal`. -/
theorem hyperplaneNormal_def (Vi Wnext : GeometricAlgebra m) : hyperplaneNormal Vi Wnext =
    unitize (ιInv (euclideanForm m) (pseudoscalarDual (extMul Vi (pseudoscalarDual Wnext)))) := by
  rfl
private theorem hyperplaneNormal_smul_left {c : ℝ} (hc : 0 < c) (A B : GeometricAlgebra m) :
    hyperplaneNormal (c • A) B = hyperplaneNormal A B := by
  simp only [hyperplaneNormal_def, smul_extMul, pseudoscalarDual_smul, map_smul,
    unitize_smul_pos hc]
private theorem hyperplaneNormal_smul_right {c : ℝ} (hc : 0 < c) (A B : GeometricAlgebra m) :
    hyperplaneNormal A (c • B) = hyperplaneNormal A B := by
  simp only [hyperplaneNormal_def, pseudoscalarDual_smul, extMul_smul, map_smul,
    unitize_smul_pos hc]

/-- Totalized step rotor from unit vectors `nV`, `nW` and antipodal fallback `u`. -/
noncomputable def stepRotor (nV nW u : Fin m → ℝ) : spinGroup (euclideanForm m) := by
  classical
  exact if hV : euclideanForm m nV = 1 then
    if hW : euclideanForm m nW = 1 then
      if hne : nV + nW ≠ 0 then spinRotorBetweenUnits hV hW hne
      else if hu : euclideanForm m u = 1 then spinPiRotation hW hu else 1
    else 1
  else 1
private theorem stepRotor_of_ne {nV nW u : Fin m → ℝ}
    (hV : euclideanForm m nV = 1) (hW : euclideanForm m nW = 1) (hne : nV + nW ≠ 0) :
    stepRotor nV nW u = spinRotorBetweenUnits hV hW hne := by
  classical
  dsimp only [stepRotor]; split_ifs; rfl
private theorem stepRotor_of_anti {nV nW u : Fin m → ℝ}
    (hV : euclideanForm m nV = 1) (hW : euclideanForm m nW = 1)
    (hanti : nV + nW = 0) (hu : euclideanForm m u = 1) :
    stepRotor nV nW u = spinPiRotation hW hu := by
  classical
  dsimp only [stepRotor]; split_ifs <;> first | rfl | contradiction
/-- Single step of Algorithm `\label{algor}` at index `k`. -/
noncomputable def algorStep (x y : Fin m → Fin m → ℝ) (k : ℕ)
    (R : spinGroup (euclideanForm m)) : spinGroup (euclideanForm m) := if hkm : k + 1 ≤ m then
    if _hk0 : 0 < k then
      stepRotor (hyperplaneNormal (spinConj R (wedgePrefix x k (Nat.le_of_succ_le hkm)))
          (wedgePrefix y (k + 1) hkm))
        (hyperplaneNormal (wedgePrefix y k (Nat.le_of_succ_le hkm)) (wedgePrefix y (k + 1) hkm))
        (unitize (y ⟨0, by omega⟩))
    else 1
  else 1
/-- Descending recursive loop of Algorithm `\label{algor}` executing `d` steps from `m - 1`. -/
noncomputable def algorPrefix (x y : Fin m → Fin m → ℝ) : ℕ → spinGroup (euclideanForm m)
  | 0 => 1
  | d + 1 => let R := algorPrefix x y d; algorStep x y (m - (d + 1)) R * R
/-- Explicit rotor `R = R_1 * ⋯ * R_{m-1}` constructed by Algorithm `\label{algor}`. -/
noncomputable def algorRotor (x y : Fin m → Fin m → ℝ) : spinGroup (euclideanForm m) :=
  algorPrefix x y (m - 1)
/-- Definitional unfolding of `algorRotor`. -/
theorem algorRotor_def (x y : Fin m → Fin m → ℝ) : algorRotor x y = algorPrefix x y (m - 1) := by
  rfl

private noncomputable def gsVec (x : Fin m → Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  (toEuclid m).symm (InnerProductSpace.gramSchmidtNormed ℝ (toEuclid m ∘ x) i)
private theorem gsVec_dotProduct {x : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (i j : Fin m) :
    gsVec x i ⬝ᵥ gsVec x j = if i = j then 1 else 0 := by
  rw [← inner_toEuclid, gsVec, gsVec, (toEuclid m).apply_symm_apply,
    (toEuclid m).apply_symm_apply]
  exact orthonormal_iff_ite.mp (InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℝ)
    (hx.map' (toEuclid m).toLinearMap (LinearEquiv.ker _))) i j
private theorem linearIndependent_gsVec {x : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) : LinearIndependent ℝ (gsVec x) :=
  (InnerProductSpace.gramSchmidtNormed_linearIndependent (𝕜 := ℝ)
    (hx.map' (toEuclid m).toLinearMap (LinearEquiv.ker _))).map'
    (toEuclid m).symm.toLinearMap (LinearEquiv.ker _)
private theorem gsVec_zero {x : Fin m → Fin m → ℝ} (hm : 0 < m) :
    gsVec x ⟨0, hm⟩ = unitize (x ⟨0, hm⟩) := by
  have hgs : InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) ⟨0, hm⟩ =
      toEuclid m (x ⟨0, hm⟩) := by
    rw [InnerProductSpace.gramSchmidt_def, show Finset.Iio (⟨0, hm⟩ : Fin m) = ∅ from by
      ext t; simp [Fin.lt_def], Finset.sum_empty, sub_zero]; rfl
  have hnorm : ‖toEuclid m (x ⟨0, hm⟩)‖ = Real.sqrt (euclideanForm m (x ⟨0, hm⟩)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_toEuclid,
      dotProduct_self_eq_euclideanForm]
  rw [gsVec, InnerProductSpace.gramSchmidtNormed, hgs, map_smul, (toEuclid m).symm_apply_apply,
    hnorm]; exact (unitize_def _).symm
private theorem gsVec_dot_eq (x : Fin m → Fin m → ℝ) (v : Fin m → ℝ) (i : Fin m) :
    v ⬝ᵥ gsVec x i = ‖InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) i‖⁻¹ *
      inner ℝ (toEuclid m v) (InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) i) := by
  rw [← inner_toEuclid, gsVec, (toEuclid m).apply_symm_apply,
    InnerProductSpace.gramSchmidtNormed, real_inner_smul_right]; rfl
private theorem dotProduct_gsVec_self {x : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (i : Fin m) : 0 < x i ⬝ᵥ gsVec x i := by
  have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) i‖ := norm_pos_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero _
      (hx.map' (toEuclid m).toLinearMap (LinearEquiv.ker _)))
  rw [gsVec_dot_eq]; change 0 < _ * inner ℝ ((toEuclid m ∘ x) i) _
  rw [InnerProductSpace.gramSchmidt_def'' ℝ (toEuclid m ∘ x)]
  simp only [inner_add_left, sum_inner, real_inner_smul_left]
  rw [Finset.sum_eq_zero fun t ht ↦ by
    rw [InnerProductSpace.gramSchmidt_orthogonal ℝ (toEuclid m ∘ x) (Finset.mem_Iio.mp ht).ne,
      mul_zero], add_zero, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  exact div_pos (sq_pos_of_pos hpos) hpos
private theorem eq_sum_dotProduct_smul_orthonormal {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) (w : Fin m → ℝ) :
    w = ∑ i : Fin m, (w ⬝ᵥ b i) • b i := by
  have hli : LinearIndependent ℝ b := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hd := congrArg (· ⬝ᵥ b j) hc
    rw [sum_dotProduct, zero_dotProduct] at hd; simpa [smul_dotProduct, hb] using hd
  let B := basisOfLinearIndependentOfCardEqFinrank' b hli (by simp)
  have hrepr : w = ∑ i : Fin m, B.repr w i • b i := by
    conv_lhs => rw [← B.sum_repr w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  conv_lhs => rw [hrepr]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • b j) ?_
  simpa [sum_dotProduct, smul_dotProduct, hb] using (congrArg (· ⬝ᵥ b j) hrepr).symm

private theorem wedgePrefix_eq_pos_smul_gsVec {x : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (k : ℕ) (hk : k ≤ m) :
    ∃ c : ℝ, 0 < c ∧ wedgePrefix x k hk = c • wedgePrefix (gsVec x) k hk := by
  let u_pref : Fin k → Fin m → ℝ := fun i ↦ gsVec x (Fin.castLE hk i)
  let c : Fin k → Fin k → ℝ := fun j i ↦ x (Fin.castLE hk j) ⬝ᵥ u_pref i
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j ↦ c j i
  have hgt (j : Fin k) {t : Fin m} (hlt : Fin.castLE hk j < t) :
      x (Fin.castLE hk j) ⬝ᵥ gsVec x t = 0 := by
    rw [gsVec_dot_eq, real_inner_comm]
    change _ * inner ℝ (InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) t)
      ((toEuclid m ∘ x) (Fin.castLE hk j)) = 0
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ (toEuclid m ∘ x) hlt, mul_zero]
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (Pi.basisFun ℝ (Fin k)).constr ℝ u_pref
  have hTc (j : Fin k) : T (c j) = x (Fin.castLE hk j) := by
    rw [show T (c j) = ∑ i : Fin k, c j i • u_pref i by
      simp [T, Module.Basis.constr_apply_fintype]]; symm
    conv_lhs =>
      rw [eq_sum_dotProduct_smul_orthonormal (gsVec_dotProduct hx) (x (Fin.castLE hk j))]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
    · exact Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    · intro t _ ht
      have hlt : Fin.castLE hk j < t := by
        rw [Fin.lt_def]; by_contra hle; apply ht; have hj := j.isLt
        simp only [Fin.val_castLE] at hle
        exact Finset.mem_image.mpr ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hgt j hlt, zero_smul]
  refine ⟨M.det, ?_, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular fun _ _ hij ↦ hgt _ (Fin.lt_def.mpr hij)]
    exact Finset.prod_pos fun i _ ↦ dotProduct_gsVec_self hx (Fin.castLE hk i)
  · apply (extE m).injective
    rw [wedgePrefix_def, wedgePrefix_def, equivExterior_wedgeVecs, map_smul,
      equivExterior_wedgeVecs]
    have h1 := congrArg (fun a : ⋀[ℝ]^k (Fin k → ℝ) ↦
      ExteriorAlgebra.map T (a : ExteriorAlgebra ℝ (Fin k → ℝ)))
      ((Pi.basisFun ℝ (Fin k)).exteriorPower_ιMulti_eq_det_smul c)
    simp only [Submodule.coe_smul, map_smul, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti, show (Pi.basisFun ℝ (Fin k)).det c = M.det from rfl] at h1
    rwa [show T ∘ c = fun j ↦ x (Fin.castLE hk j) from funext hTc,
      show T ∘ ⇑(Pi.basisFun ℝ (Fin k)) = u_pref from funext fun i ↦ by simp [T]] at h1

private theorem gsVec_isometry_comm {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) :
    let Φ := (basisOfLinearIndependentOfCardEqFinrank' x hx (by simp)).equiv
      (basisOfLinearIndependentOfCardEqFinrank' y hy (by simp)) (Equiv.refl (Fin m))
    (∀ u v, Φ u ⬝ᵥ Φ v = u ⬝ᵥ v) ∧ (∀ i, Φ (x i) = y i) ∧ ∀ i, Φ (gsVec x i) = gsVec y i := by
  let bx := basisOfLinearIndependentOfCardEqFinrank' x hx (by simp)
  let Φ := bx.equiv (basisOfLinearIndependentOfCardEqFinrank' y hy (by simp)) (Equiv.refl (Fin m))
  have hΦx (i : Fin m) : Φ (x i) = y i := by
    have hxi : x i = bx i :=
      (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' x hx (by simp)) i).symm
    rw [hxi]; simp [Φ]
  have hΦdot (u v : Fin m → ℝ) : Φ u ⬝ᵥ Φ v = u ⬝ᵥ v := by
    have hrep (w : Fin m → ℝ) : w = ∑ i, bx.repr w i • x i := by
      conv_lhs => rw [← bx.sum_repr w]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    conv_lhs => rw [hrep u, hrep v]
    conv_rhs => rw [hrep u, hrep v]
    simp only [map_sum, map_smul, hΦx, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hdot]
  refine ⟨hΦdot, hΦx, ?_⟩
  let ΦE : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.isometryOfInner (((toEuclid m).symm.trans Φ).trans (toEuclid m)) fun a b ↦ by
      simp only [LinearEquiv.trans_apply]; rw [inner_toEuclid, hΦdot, ← inner_toEuclid,
        (toEuclid m).apply_symm_apply, (toEuclid m).apply_symm_apply]
  have hgs : ∀ n : ℕ, ∀ hn : n < m, InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ y) ⟨n, hn⟩ =
      ΦE (InnerProductSpace.gramSchmidt ℝ (toEuclid m ∘ x) ⟨n, hn⟩) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rw [InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def]
      have hΦxE (j : Fin m) : ΦE ((toEuclid m ∘ x) j) = (toEuclid m ∘ y) j := by simp [ΦE, hΦx]
      rw [map_sub, hΦxE, map_sum]; refine congrArg (_ - ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
      have htm : t.1 < n := Fin.lt_def.mp (Finset.mem_Iio.mp ht)
      rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, map_smul,
        show t = ⟨t.1, htm.trans hn⟩ from Fin.ext rfl, ih t.1 htm (htm.trans hn),
        ← hΦxE ⟨n, hn⟩, ΦE.inner_map_map, ΦE.norm_map]
  intro i; have hgnormed : InnerProductSpace.gramSchmidtNormed ℝ (toEuclid m ∘ y) i =
      ΦE (InnerProductSpace.gramSchmidtNormed ℝ (toEuclid m ∘ x) i) := by
    rw [InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidtNormed, map_smul,
      show i = ⟨i.1, i.2⟩ from Fin.ext rfl, hgs i.1 i.2, ΦE.norm_map]
  simpa [gsVec, ΦE] using (congrArg (toEuclid m).symm hgnormed).symm

private theorem wedgeVecs_gsVec_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (hw : wedgeVecs x = wedgeVecs y) :
    wedgeVecs (gsVec x) = wedgeVecs (gsVec y) := by
  obtain ⟨cx, hcx, hux⟩ := wedgePrefix_eq_pos_smul_gsVec hx m le_rfl
  simp only [wedgePrefix_self] at hux
  obtain ⟨_, hΦx, hΦu⟩ := gsVec_isometry_comm hx hy hdot
  let Φ := (basisOfLinearIndependentOfCardEqFinrank' x hx (by simp)).equiv
    (basisOfLinearIndependentOfCardEqFinrank' y hy (by simp)) (Equiv.refl (Fin m))
  have hmx := congrArg (ExteriorAlgebra.map Φ.toLinearMap ∘ extE m) hux
  simp only [Function.comp_apply, equivExterior_wedgeVecs, map_smul,
    ExteriorAlgebra.map_apply_ιMulti, LinearEquiv.coe_coe] at hmx
  rw [show Φ ∘ x = y from funext hΦx, show Φ ∘ gsVec x = gsVec y from funext hΦu,
    ← equivExterior_wedgeVecs y, ← hw, hux, map_smul, equivExterior_wedgeVecs] at hmx
  have hdx : cx • (wedgeVecs (gsVec x) - wedgeVecs (gsVec y)) = 0 := by
    apply (extE m).injective
    simp only [map_smul, map_sub, equivExterior_wedgeVecs, smul_sub, hmx, sub_self, map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdx).resolve_left hcx.ne')

private theorem wedgeVecs_eq_det_smul_pseudoscalar (b : Fin m → Fin m → ℝ) :
    wedgeVecs b = (Pi.basisFun ℝ (Fin m)).det b • pseudoscalar m := by
  apply (extE m).injective; rw [equivExterior_wedgeVecs, map_smul, equivExterior_pseudoscalar]
  have hstd : ⇑(Pi.basisFun ℝ (Fin m)) = stdVec m :=
    funext fun i ↦ (Pi.basisFun_apply ℝ (Fin m) i).trans (stdVec_def m i).symm
  simpa [hstd] using congrArg (fun x : ⋀[ℝ]^m (Fin m → ℝ) ↦ (x : ExteriorAlgebra ℝ (Fin m → ℝ)))
    ((Pi.basisFun ℝ (Fin m)).exteriorPower_ιMulti_eq_det_smul b)

private theorem prod_map_ι_comm_prod_map_ι (l₁ l₂ : List (Fin m → ℝ))
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, (euclideanForm m).IsOrtho a b) :
    (l₁.map (ιE m)).prod * (l₂.map (ιE m)).prod =
      ((-1 : ℝ) ^ (l₁.length * l₂.length)) • ((l₂.map (ιE m)).prod * (l₁.map (ιE m)).prod) := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ha := CliffordAlgebra.prod_map_ι_mul_ι_of_forall_isOrtho (Q := euclideanForm m)
      (l := l₂) (m := a) fun b hb ↦ (h a List.mem_cons_self b hb).symm
    have ha' : ιE m a * (l₂.map (ιE m)).prod =
        ((-1 : ℝ) ^ l₂.length) • ((l₂.map (ιE m)).prod * ιE m a) :=
      by simpa [smul_smul, ← mul_pow] using (congrArg (((-1 : ℝ) ^ l₂.length) • ·) ha).symm
    rw [mul_assoc, ih fun x hx b hb ↦ h x (List.mem_cons_of_mem a hx) b hb, mul_smul_comm,
      ← mul_assoc, ha', smul_mul_assoc, smul_smul, mul_assoc, ← pow_add, add_mul, one_mul,
      add_comm]

private noncomputable def prodVec (b : Fin m → Fin m → ℝ) (l : List (Fin m)) :
    GeometricAlgebra m := ((l.map b).map (ιE m)).prod
private theorem prodVec_pairwise_isOrtho {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) {l : List (Fin m)} (hl : l.Nodup) :
    (l.map b).Pairwise (euclideanForm m).IsOrtho :=
  List.pairwise_map.mpr (hl.imp fun {i j} hij ↦ euclideanForm_isOrtho_iff.mpr
    (by rw [hb, ite_eq_right_iff]; exact fun h ↦ absurd h hij))
private theorem prodVec_mul_self {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) {l : List (Fin m)} (hl : l.Nodup) :
    prodVec b l * prodVec b l = ((-1 : ℝ) ^ l.length.choose 2) • (1 : GeometricAlgebra m) := by
  have hp : ((l.map b).map (euclideanForm m)).prod = 1 := List.prod_eq_one fun r hr ↦ by
    obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
    rw [← dotProduct_self_eq_euclideanForm, hb, ite_eq_left_iff]; exact fun h ↦ absurd rfl h
  rw [prodVec, CliffordAlgebra.prod_map_ι_sq_scalar (Q := euclideanForm m)
    (prodVec_pairwise_isOrtho hb hl), hp, mul_one, List.length_map,
    Algebra.algebraMap_eq_smul_one]
private theorem wedgePrefix_eq_prodVec {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) {r : ℕ} (hr : r ≤ m) :
    wedgePrefix b r hr = prodVec b ((List.finRange r).map (Fin.castLE hr)) := by
  apply (extE m).injective
  have hl := prodVec_pairwise_isOrtho hb ((List.nodup_finRange r).map (Fin.castLE_injective hr))
  rw [wedgePrefix_def, equivExterior_wedgeVecs, ExteriorAlgebra.ιMulti_apply, prodVec,
    equivExterior_prod_map_ι_of_pairwise_isOrtho (euclideanForm m) hl, List.map_map, List.map_map]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i hi _ ↦ by simp)

private def stdNormalSign (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((k + 1).choose 2 + (m - (k + 1)) * (k + 1) + k.choose 2 + (m - (k + 1)).choose 2)
private theorem stdNormalSign_sq (m k : ℕ) : stdNormalSign m k * stdNormalSign m k = 1 := by
  rw [stdNormalSign, ← sq, ← pow_mul, mul_comm _ 2, pow_mul]; simp

private theorem finRange_split {m r : ℕ} (hr : r ≤ m) :
    List.finRange m = (List.finRange r).map (Fin.castLE hr) ++
      (List.finRange (m - r)).map (fun j ↦ (⟨r + j.1, by omega⟩ : Fin m)) :=
  List.ext_getElem (by simp; omega) fun i hi _ ↦ by
    rw [List.getElem_append]; split_ifs with hc
    · simp
    · simp only [List.length_map, List.length_finRange] at hc hi; ext; simp; omega
private theorem nodup_tail_finRange (m r : ℕ) :
    ((List.finRange (m - r)).map (fun j ↦ (⟨r + j.1, by omega⟩ : Fin m))).Nodup :=
  (List.nodup_finRange _).map fun _ _ hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
private theorem prodVec_finRange {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) :
    prodVec b (List.finRange m) = (Pi.basisFun ℝ (Fin m)).det b • pseudoscalar m := by
  rw [← wedgeVecs_eq_det_smul_pseudoscalar b, ← wedgePrefix_self b, wedgePrefix_eq_prodVec hb]
  simp

private theorem hyperplaneNormal_orthonormal_eq {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) {k : ℕ} (hk : k + 1 ≤ m) :
    hyperplaneNormal (wedgePrefix b k (Nat.le_of_succ_le hk)) (wedgePrefix b (k + 1) hk) =
      stdNormalSign m k • b ⟨k, hk⟩ := by
  let l₁ := (List.finRange k).map (Fin.castLE (Nat.le_of_succ_le hk))
  let l₂ := (List.finRange (k + 1)).map (Fin.castLE hk)
  let l₃ := (List.finRange (m - (k + 1))).map (fun j ↦ (⟨k + 1 + j.1, by omega⟩ : Fin m))
  have hl₂_eq : l₂ = l₁ ++ [⟨k, hk⟩] := List.ext_getElem (by simp [l₁, l₂]) fun i hi _ ↦ by
    dsimp [l₁, l₂] at hi ⊢; rw [List.getElem_append]; split_ifs with hc
    · simp
    · simp only [List.length_map, List.length_finRange] at hc hi
      have hik : i = k := by omega
      subst hik; simp
  have hnd₃ : l₃.Nodup := nodup_tail_finRange m (k + 1)
  have hnd₁₃ : (l₁ ++ l₃).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange k).map (Fin.castLE_injective _), hnd₃, fun a ha₁ b hb₃ hab ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha₁; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb₃
      have := congrArg Fin.val hab; dsimp at this; omega⟩
  have hI_eq := prodVec_finRange hb
  have hd : (Pi.basisFun ℝ (Fin m)).det b * (Pi.basisFun ℝ (Fin m)).det b = 1 := by
    have hsqb := prodVec_mul_self hb (List.nodup_finRange m)
    rw [hI_eq, smul_mul_assoc, mul_smul_comm, pseudoscalar_mul_self,
      Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul, List.length_finRange, ← sub_eq_zero,
      ← sub_smul, ← Algebra.algebraMap_eq_smul_one] at hsqb
    have hm : ((Pi.basisFun ℝ (Fin m)).det b * (Pi.basisFun ℝ (Fin m)).det b - 1) *
        (-1 : ℝ) ^ m.choose 2 = 0 := by
      linear_combination ((ι_eq_algebraMap_iff (Q := euclideanForm m) 0 _).mp
        (by rw [map_zero]; exact hsqb.symm)).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ (by norm_num)))
  have hI_split : prodVec b (List.finRange m) = prodVec b l₂ * prodVec b l₃ := by
    simp only [prodVec, finRange_split hk, List.map_append, List.prod_append]; rfl
  have hP₂_split : prodVec b l₂ = prodVec b l₁ * ιE m (b ⟨k, hk⟩) := by
    simp only [prodVec, hl₂_eq, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  have hdual₂ : prodVec b l₂ * prodVec b (List.finRange m) =
      ((-1 : ℝ) ^ (k + 1).choose 2) • prodVec b l₃ := by
    rw [hI_split, ← mul_assoc, prodVec_mul_self hb
      ((List.nodup_finRange (k + 1)).map (Fin.castLE_injective hk)), smul_mul_assoc, one_mul]
    simp only [List.length_map, List.length_finRange]
  have hext : extMul (prodVec b l₁) (prodVec b l₃) = prodVec b l₁ * prodVec b l₃ := by
    apply (extE m).injective
    rw [equivExterior_extMul, prodVec, prodVec,
      equivExterior_prod_map_ι_of_pairwise_isOrtho (euclideanForm m) (prodVec_pairwise_isOrtho hb
        ((List.nodup_finRange k).map (Fin.castLE_injective (Nat.le_of_succ_le hk)))),
      equivExterior_prod_map_ι_of_pairwise_isOrtho (euclideanForm m)
        (prodVec_pairwise_isOrtho hb hnd₃),
      ← List.prod_append, ← List.map_append, ← List.map_append,
      ← equivExterior_prod_map_ι_of_pairwise_isOrtho (euclideanForm m)
        (prodVec_pairwise_isOrtho hb hnd₁₃)]
    simp only [List.map_append, List.prod_append]
  have hcomm : prodVec b l₃ * prodVec b l₂ =
      ((-1 : ℝ) ^ ((m - (k + 1)) * (k + 1))) • (prodVec b l₂ * prodVec b l₃) := by
    have hT2 := prod_map_ι_comm_prod_map_ι (m := m) (l₃.map b) (l₂.map b) fun x hx y hy ↦ by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      exact euclideanForm_isOrtho_iff.mpr (by
        rw [hb, ite_eq_right_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
    dsimp only [prodVec]; dsimp only [l₂, l₃] at hT2
    simpa only [List.length_map, List.length_finRange] using hT2
  have hcalc : pseudoscalarDual (extMul (wedgePrefix b k (Nat.le_of_succ_le hk))
      (pseudoscalarDual (wedgePrefix b (k + 1) hk))) = stdNormalSign m k • ιE m (b ⟨k, hk⟩) := by
    rw [wedgePrefix_eq_prodVec hb, wedgePrefix_eq_prodVec hb, pseudoscalarDual_def,
      pseudoscalarDual_def, show pseudoscalar m = (Pi.basisFun ℝ (Fin m)).det b •
        prodVec b (List.finRange m) by rw [hI_eq, smul_smul, hd, one_smul],
      mul_smul_comm, mul_smul_comm, extMul_smul, smul_mul_assoc, smul_smul, hd, one_smul]
    change extMul (prodVec b l₁) (prodVec b l₂ * prodVec b (List.finRange m)) *
      prodVec b (List.finRange m) = _
    rw [hdual₂, extMul_smul, hext, smul_mul_assoc, hI_split, mul_assoc (prodVec b l₁),
      ← mul_assoc (prodVec b l₃), hcomm, smul_mul_assoc, hP₂_split,
      mul_assoc (prodVec b l₁ * _), prodVec_mul_self hb hnd₃, mul_smul_comm, mul_smul_comm,
      mul_one, mul_smul_comm, ← mul_assoc (prodVec b l₁),
      prodVec_mul_self hb ((List.nodup_finRange k).map (Fin.castLE_injective _)),
      smul_mul_assoc, one_mul, smul_smul, smul_smul, smul_smul]
    simp only [l₃, List.length_map, List.length_finRange, ← pow_add, stdNormalSign]; congr 2; ring
  rw [hyperplaneNormal_def, hcalc, map_smul, ιInv_ι, unitize_def, QuadraticMap.map_smul,
    smul_eq_mul, stdNormalSign_sq, one_mul, ← dotProduct_self_eq_euclideanForm, hb,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.sqrt_one, inv_one, one_smul]

private theorem spinConj_wedgePrefix_eq_of_fixes_tail
    (s : spinGroup (euclideanForm m)) {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0)
    {r : ℕ} (hr : r ≤ m)
    (hfix : ∀ j : Fin m, r ≤ j.1 → actE m s (b j) = b j) :
    spinConj s (wedgePrefix b r hr) = wedgePrefix b r hr := by
  let lp := (List.finRange r).map (Fin.castLE hr)
  let lt := (List.finRange (m - r)).map (fun j ↦ (⟨r + j.1, by omega⟩ : Fin m))
  have hnd_t : lt.Nodup := nodup_tail_finRange m r
  have hsplit : prodVec b (List.finRange m) = prodVec b lp * prodVec b lt := by
    simp only [prodVec, finRange_split hr, List.map_append, List.prod_append]; rfl
  have hfull : spinConj s (prodVec b (List.finRange m)) = prodVec b (List.finRange m) := by
    rw [prodVec_finRange hb, spinConj_smul, spinConj_pseudoscalar]
  have hlist : ∀ l : List (Fin m), (∀ j ∈ l, r ≤ j.1) →
      spinConj s (prodVec b l) = prodVec b l := fun l hl ↦ by
    induction l with
    | nil => simp [prodVec, spinConj_def, spinGroup.mul_star_self_of_mem s.2]
    | cons a t ih =>
      simp only [prodVec, List.map_cons, List.prod_cons, spinConj_mul_alg, spinConj_ι,
        hfix a (hl a List.mem_cons_self)]
      exact congrArg _ (ih fun j hj ↦ hl j (List.mem_cons_of_mem a hj))
  have htail : spinConj s (prodVec b lt) = prodVec b lt := hlist lt fun j hj ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hj; dsimp; omega
  have heq : spinConj s (prodVec b lp) * prodVec b lt = prodVec b lp * prodVec b lt := by
    calc spinConj s (prodVec b lp) * prodVec b lt
        = spinConj s (prodVec b lp * prodVec b lt) := by rw [spinConj_mul_alg, htail]
      _ = prodVec b lp * prodVec b lt := by rw [← hsplit, hfull, hsplit]
  have h3 := congrArg (((-1 : ℝ) ^ lt.length.choose 2) • ·) (congrArg (· * prodVec b lt) heq)
  simp only [mul_assoc, prodVec_mul_self hb hnd_t, mul_smul_comm, mul_one, smul_smul, ← mul_pow,
    neg_mul_neg, one_pow, one_smul] at h3
  rwa [← wedgePrefix_eq_prodVec hb hr] at h3

private theorem orthonormal_flag_hypotheses {b : Fin m → Fin m → ℝ}
    (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) (hli : LinearIndependent ℝ b)
    {k : ℕ} (hk1 : k + 1 ≤ m) :
    opns (wedgePrefix b k (Nat.le_of_succ_le hk1)) ≤ opns (wedgePrefix b (k + 1) hk1) ∧
      Module.finrank ℝ (opns (wedgePrefix b k (Nat.le_of_succ_le hk1))) + 1 =
        Module.finrank ℝ (opns (wedgePrefix b (k + 1) hk1)) ∧
      ∀ s : ℝ, s • b ⟨k, hk1⟩ ∈ opns (wedgePrefix b (k + 1) hk1) ⊓
        dotOrtho (opns (wedgePrefix b k (Nat.le_of_succ_le hk1))) := by
  rw [opns_wedgePrefix_eq_span hli, opns_wedgePrefix_eq_span hli]
  refine ⟨Submodule.span_le.mpr ?_, ?_, fun s ↦ ⟨Submodule.smul_mem _ _
    (Submodule.subset_span ⟨Fin.last k, rfl⟩), (mem_dotOrtho_span_range_iff _ _).mpr fun t ↦ by
      rw [smul_dotProduct, smul_eq_mul, hb, ite_eq_right_iff.mpr
        (fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)), mul_zero]⟩⟩
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨Fin.castSucc i, rfl⟩
  · rw [finrank_span_eq_card (show LinearIndependent ℝ (fun i : Fin k ↦ b (Fin.castLE _ i))
        from hli.comp _ (Fin.castLE_injective _)),
      finrank_span_eq_card (show LinearIndependent ℝ (fun i : Fin (k + 1) ↦ b (Fin.castLE hk1 i))
        from hli.comp _ (Fin.castLE_injective hk1)), Fintype.card_fin, Fintype.card_fin]

private theorem algorPrefix_invariant {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (hw : wedgeVecs x = wedgeVecs y) :
    ∀ d : ℕ, d ≤ m - 1 →
      (∀ j : Fin m, m - d ≤ j.1 → actE m (algorPrefix x y d) (gsVec x j) = gsVec y j) ∧
      spinConj (algorPrefix x y d) (wedgePrefix (gsVec x) (m - d) (Nat.sub_le m d)) =
        wedgePrefix (gsVec y) (m - d) (Nat.sub_le m d) := by
  let u := gsVec x; let v := gsVec y
  have hu_dot := gsVec_dotProduct hx; have hv_dot := gsVec_dotProduct hy
  have hli_u := linearIndependent_gsVec hx; have hli_v := linearIndependent_gsVec hy
  intro d; induction d with
  | zero =>
    intro _; refine ⟨fun j hj ↦ absurd hj (not_le_of_gt j.isLt), ?_⟩
    simpa [algorPrefix] using wedgeVecs_gsVec_eq hx hy hdot hw
  | succ d ih =>
    intro hd; obtain ⟨ih_fix, ih_w⟩ := ih (Nat.le_of_succ_le hd)
    let k := m - (d + 1); have hk0 : 0 < k := by dsimp only [k]; omega
    have hk1 : k + 1 ≤ m := by dsimp only [k]; omega
    have hk := Nat.le_of_succ_le hk1; have hmk : m - d = k + 1 := by dsimp only [k]; omega
    let R := algorPrefix x y d; let Rk := algorStep x y k R
    let u' : Fin m → Fin m → ℝ := fun i ↦ actE m R (u i)
    have hu'_dot (i j : Fin m) : u' i ⬝ᵥ u' j = if i = j then 1 else 0 := by
      dsimp only [u']; rw [spinVectorAction_dotProduct]; exact hu_dot i j
    have hli_u' : LinearIndependent ℝ u' := hli_u.map' (actE m R).toLinearMap (LinearEquiv.ker _)
    have hw_next : wedgePrefix u' (k + 1) hk1 = wedgePrefix v (k + 1) hk1 := by
      simpa [u', spinConj_wedgePrefix, hmk] using ih_w
    obtain ⟨cxk, hcxk, hcxk_eq⟩ := wedgePrefix_eq_pos_smul_gsVec hx k hk
    obtain ⟨cyk, hcyk, hcyk_eq⟩ := wedgePrefix_eq_pos_smul_gsVec hy k hk
    obtain ⟨cy1, hcy1, hcy1_eq⟩ := wedgePrefix_eq_pos_smul_gsVec hy (k + 1) hk1
    let Vk := spinConj R (wedgePrefix x k hk)
    let Wk := wedgePrefix y k hk; let Wnext := wedgePrefix y (k + 1) hk1
    have hnV_eq : hyperplaneNormal Vk Wnext = stdNormalSign m k • u' ⟨k, hk1⟩ := by
      dsimp only [Vk, Wnext]
      rw [hcxk_eq, hcy1_eq, spinConj_smul, hyperplaneNormal_smul_left hcxk,
        hyperplaneNormal_smul_right hcy1, spinConj_wedgePrefix,
        show (fun i ↦ actE m R (gsVec x i)) = u' from rfl,
        show wedgePrefix (gsVec y) (k + 1) hk1 = wedgePrefix u' (k + 1) hk1 from hw_next.symm]
      exact hyperplaneNormal_orthonormal_eq hu'_dot hk1
    have hnW_eq : hyperplaneNormal Wk Wnext = stdNormalSign m k • v ⟨k, hk1⟩ := by
      dsimp only [Wk, Wnext]
      rw [hcyk_eq, hcy1_eq, hyperplaneNormal_smul_left hcyk, hyperplaneNormal_smul_right hcy1]
      exact hyperplaneNormal_orthonormal_eq hv_dot hk1
    have hn_norm (z : Fin m → ℝ) (hz : z ⬝ᵥ z = 1) :
        euclideanForm m (stdNormalSign m k • z) = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, stdNormalSign_sq, one_mul,
        ← dotProduct_self_eq_euclideanForm, hz]
    have hnV : euclideanForm m (hyperplaneNormal Vk Wnext) = 1 :=
      hnV_eq ▸ hn_norm _ ((hu'_dot _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))
    have hnW : euclideanForm m (hyperplaneNormal Wk Wnext) = 1 :=
      hnW_eq ▸ hn_norm _ ((hv_dot _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))
    have ⟨hVV, hdimV, hmemV⟩ := orthonormal_flag_hypotheses hu'_dot hli_u' hk1
    have ⟨hWW, hdimW, hmemW⟩ := orthonormal_flag_hypotheses hv_dot hli_v hk1
    have hVW := congrArg opns hw_next
    have hnV_mem := hnV_eq ▸ hmemV (stdNormalSign m k)
    have hnW_mem := hnW_eq ▸ hmemW (stdNormalSign m k)
    let u0 := unitize (y ⟨0, by omega⟩)
    have hu0 : euclideanForm m u0 = 1 := by
      dsimp only [u0]; rw [← gsVec_zero (by omega), ← dotProduct_self_eq_euclideanForm,
        hv_dot, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hRk_def : Rk = stepRotor (hyperplaneNormal Vk Wnext) (hyperplaneNormal Wk Wnext) u0 := by
      simp only [Rk, algorStep]; split_ifs; rfl
    have hRk_act : actE m Rk (hyperplaneNormal Vk Wnext) = hyperplaneNormal Wk Wnext ∧
        (opns (wedgePrefix u' k hk)).map (actE m Rk).toLinearMap = opns (wedgePrefix v k hk) ∧
        ∀ z ∈ dotOrtho (opns (wedgePrefix u' (k + 1) hk1)), actE m Rk z = z := by
      rw [hRk_def]; by_cases hne : hyperplaneNormal Vk Wnext + hyperplaneNormal Wk Wnext ≠ 0
      · rw [stepRotor_of_ne hnV hnW hne]
        have h3 := flag_step_rotor hVV hWW hVW hdimV hdimW hnV_mem hnV hnW_mem hnW hne
        exact ⟨spinVectorAction_spinRotorBetweenUnits_left hnV hnW hne, h3.1, h3.2⟩
      · have hanti : hyperplaneNormal Vk Wnext + hyperplaneNormal Wk Wnext = 0 := by
          push Not at hne; exact hne
        rw [stepRotor_of_anti hnV hnW hanti hu0]
        have hVW_sub : opns (wedgePrefix u' k hk) = opns (wedgePrefix v k hk) := by
          have ⟨hHV, hVi⟩ := hyperplane_eq_dotOrtho_normal _ _ hVV hdimV hnV_mem hnV
          have ⟨hHW, hWi⟩ := hyperplane_eq_dotOrtho_normal _ _ hWW hdimW hnW_mem hnW
          have hsp : Submodule.span ℝ {hyperplaneNormal Vk Wnext} =
              Submodule.span ℝ {hyperplaneNormal Wk Wnext} := by
            ext z; simp only [Submodule.mem_span_singleton, eq_neg_of_add_eq_zero_left hanti]
            exact ⟨fun ⟨a, h⟩ ↦ ⟨-a, by simpa using h⟩, fun ⟨a, h⟩ ↦ ⟨-a, by simpa using h⟩⟩
          rw [← hVi, ← hWi, hHV, hHW, hVW, hsp]
        have hu0_mem : u0 ∈ opns (wedgePrefix u' k hk) := by
          dsimp only [u0]; rw [← gsVec_zero (by omega), hVW_sub, opns_wedgePrefix_eq_span hli_v]
          exact Submodule.subset_span ⟨⟨0, hk0⟩, rfl⟩
        have hunW : u0 ⬝ᵥ hyperplaneNormal Wk Wnext = 0 := by
          have h0 := dotProduct_comm u0 (hyperplaneNormal Vk Wnext) ▸ hnV_mem.2 _ hu0_mem
          rwa [eq_neg_of_add_eq_zero_left hanti, dotProduct_neg, neg_eq_zero] at h0
        have h3 := flag_step_rotor_antipodal hVV hWW hVW hdimV hdimW hnV_mem hnV hnW_mem hnW
          hanti hu0_mem hu0
        exact ⟨spinVectorAction_spinPiRotation_of_neg hnW hu0 hanti hunW, h3.1, h3.2⟩
    obtain ⟨hRk_n, hRk_map, hRk_fix⟩ := hRk_act
    have hRk_k : actE m Rk (u' ⟨k, hk1⟩) = v ⟨k, hk1⟩ := by
      rw [hnV_eq, hnW_eq, map_smul] at hRk_n
      simpa [smul_smul, stdNormalSign_sq] using congrArg (stdNormalSign m k • ·) hRk_n
    have hfix_new : ∀ j : Fin m, k ≤ j.1 → actE m (Rk * R) (u j) = v j := fun j hj ↦ by
      rw [actE, spinVectorAction_mul, mul_apply_eq_comp]; change actE m Rk (u' j) = v j
      rcases eq_or_lt_of_le hj with hjk | hjk
      · have : j = ⟨k, hk1⟩ := Fin.ext hjk.symm; rw [this]; exact hRk_k
      · rw [show u' j = v j from ih_fix j (by omega)]; apply hRk_fix
        rw [hVW, opns_wedgePrefix_eq_span hli_v, mem_dotOrtho_span_range_iff]; intro t
        rw [hv_dot, ite_eq_right_iff]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨hfix_new, ?_⟩
    have hRk_next : spinConj Rk (wedgePrefix v (k + 1) hk1) = wedgePrefix v (k + 1) hk1 :=
      spinConj_wedgePrefix_eq_of_fixes_tail Rk hv_dot hk1 fun j hj ↦ by
        have hju : actE m R (u j) = v j := ih_fix j (by omega); have hj2 := hfix_new j (by omega)
        rw [actE, spinVectorAction_mul, mul_apply_eq_comp] at hj2
        change actE m Rk (v j) = v j; rw [← hju]; exact hj2.trans hju.symm
    have hnext_R' :
        spinConj (Rk * R) (wedgePrefix u (k + 1) hk1) = wedgePrefix v (k + 1) hk1 := by
      rw [spinConj_mul, show spinConj R (wedgePrefix u (k + 1) hk1) =
        wedgePrefix u' (k + 1) hk1 from spinConj_wedgePrefix R u hk1, hw_next, hRk_next]
    let u'' := fun i ↦ actE m (Rk * R) (u i)
    have hli_u'' : LinearIndependent ℝ u'' :=
      hli_u.map' (actE m (Rk * R)).toLinearMap (LinearEquiv.ker _)
    have hopns_k : opns (wedgePrefix u'' k hk) = opns (wedgePrefix v k hk) := by
      rw [← spinConj_wedgePrefix (Rk * R) u hk, spinConj_mul, opns_spinConj,
        spinConj_wedgePrefix R u hk]; exact hRk_map
    change spinConj (algorPrefix x y (d + 1)) (wedgePrefix u k hk) = wedgePrefix v k hk
    rw [algorPrefix, spinConj_wedgePrefix]; rw [spinConj_wedgePrefix] at hnext_R'
    exact wedgePrefix_eq_of_opns_eq hli_u'' hli_v hk1 (hfix_new ⟨k, hk1⟩ le_rfl) hnext_R' hopns_k

/-- **Theorem `\label{thm}`**: the constructive rotor `algorRotor x y` maps every vector `x i`
to `y i` under `spinVectorAction (euclideanForm m)`. -/
theorem spinVectorAction_algorRotor_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (hw : wedgeVecs x = wedgeVecs y)
    (i : Fin m) : spinVectorAction (euclideanForm m) (algorRotor x y) (x i) = y i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 i
  · obtain ⟨hfix, h1⟩ := algorPrefix_invariant hx hy hdot hw (m - 1) le_rfl
    have h1' : spinConj (algorRotor x y) (wedgePrefix (gsVec x) 1 hm) =
        wedgePrefix (gsVec y) 1 hm := by simpa [algorRotor_def, Nat.sub_sub_self hm] using h1
    have h0 : actE m (algorRotor x y) (gsVec x ⟨0, hm⟩) = gsVec y ⟨0, hm⟩ := by
      apply ι_injective (euclideanForm m)
      have hvec (z : Fin m → Fin m → ℝ) : wedgePrefix z 1 hm = ιE m (z ⟨0, hm⟩) := by
        rw [wedgePrefix_def, ← wedgeVecs_fin_one (z ⟨0, hm⟩)]; congr 1; ext t; fin_cases t; rfl
      rwa [hvec (gsVec x), hvec (gsVec y), spinConj_ι] at h1'
    have hgs_all (j : Fin m) : actE m (algorRotor x y) (gsVec x j) = gsVec y j := by
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | _
      · have : j = ⟨0, hm⟩ := Fin.ext hj0.symm; subst this; exact h0
      · exact hfix j (by omega)
    obtain ⟨hΦdot, hΦx, hΦu⟩ := gsVec_isometry_comm hx hy hdot
    conv_lhs => rw [eq_sum_dotProduct_smul_orthonormal (gsVec_dotProduct hx) (x i)]
    simp only [map_sum, map_smul, hgs_all]
    conv_rhs => rw [eq_sum_dotProduct_smul_orthonormal (gsVec_dotProduct hy) (y i)]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (· • gsVec y j) (by rw [← hΦx i, ← hΦu j, hΦdot])
/-- Existence form of **Theorem `\label{thm}`**: there exists a rotor `R` mapping `x i` to
`y i` for all `i : Fin m`. -/
theorem exists_spinRotor_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (hw : wedgeVecs x = wedgeVecs y) :
    ∃ R : spinGroup (euclideanForm m),
      ∀ i : Fin m, spinVectorAction (euclideanForm m) R (x i) = y i :=
  ⟨algorRotor x y, spinVectorAction_algorRotor_eq hx hy hdot hw⟩
/-- Matrix `SO(m, ℝ)` corollary of **Theorem `\label{thm}`** via `spinToMatrixSO`. -/
theorem exists_specialOrthogonal_mulVec_eq {x y : Fin m → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) (hy : LinearIndependent ℝ y)
    (hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (hw : wedgeVecs x = wedgeVecs y) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin m) ℝ,
      ∀ i : Fin m, (A : Matrix _ _ ℝ) *ᵥ x i = y i :=
  ⟨spinToMatrixSO m (algorRotor x y), fun i ↦ by
    rw [spinToMatrixSO_mulVec, spinVectorAction_algorRotor_eq hx hy hdot hw i]⟩

end Papers.arxiv_2111_11088
