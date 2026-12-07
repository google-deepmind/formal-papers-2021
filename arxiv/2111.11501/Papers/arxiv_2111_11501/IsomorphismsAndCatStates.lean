module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11501.QuantumAnglesDefs
public import Papers.arxiv_2111_11501.BellInequality
public import TauCeti.Analysis.Complex.Euclidean.Prod
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hilbert-Space Isomorphisms and Beam-Splitter Cat Operators

Formalization of the Section 4 isomorphism chain `ℝ² ⊗ ℝ² ≃ ℝ² × ℝ² ≃ ℝ² ⊕ ℝ² ≃ ℂ²`, the
Bell-basis change of coordinates, and the flip and cat operators `F` and `C_@` from Beneduci,
Frion, and Gazeau, *Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`), under
standard Lean axioms.

## Main declarations

- Isomorphism chain (`\eqref{seqiso}`, `\eqref{e1e2i}`, `\eqref{R2C}`, `\eqref{Bellmatcomp}`):
  `ketUp`, `ketDown`, `c2RealBasisVec`, `c2RealBasis`, `planeToComplex`, `tensorToProdL2`,
  `tensorToProd`, `tensorToDirectSum`, `tensorToC2`, `bellTransformMatrix`,
  `bellTransformMatrix_mem_orthogonalGroup`, `tensorToC2_bellState`,
  `bellTransformMatrix_mulVec_bellCoeffs`.
- Flip and cat operators (`\eqref{BellC2}`, `\eqref{catSU2}`, `\eqref{Scats}`): `flipOp`,
  `flipOp_flipOp`, `flipOp_eq_conj_tau2`, `catOp`, `catOp_apply`, `norm_catOp`,
  `catOp_tensorToC2`, `flipOp_ketUp`, `flipOp_ketDown`, `catOp_ketUp`, `catOp_ketDown`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 4:
- Line 782 & `\eqref{e1e2i}`, `\eqref{R2C}`: `planeToComplex`, `tensorToC2_pureKet_*`.
- `\eqref{seqiso}`: `tensorToProdL2`, `tensorToProd`, `tensorToDirectSum`, `tensorToC2`.
- Lines 799–809 & `\eqref{Bellmatcomp}`: `bellTransformMatrix`, `tensorToC2_bellState`,
  `bellTransformMatrix_mulVec_bellCoeffs`.
- `\eqref{BellC2}`, `\eqref{catSU2}`, `\eqref{Scats}`: `flipOp`, `catOp`, `catOp_tensorToC2`,
  `catOp_ketUp`, `catOp_ketDown`.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix RealInnerProductSpace
  TensorProduct

namespace Papers.arxiv_2111_11501

section IsomorphismChain

/-- Spin-up basis vector `|↑⟩ = (1, 0)ᵀ` in `ℂ²`. -/
def ketUp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Spin-down basis vector `|↓⟩ = (0, 1)ᵀ` in `ℂ²`. -/
def ketDown : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]

lemma ketUp_def : ketUp = WithLp.toLp 2 ![1, 0] := by rfl
lemma ketDown_def : ketDown = WithLp.toLp 2 ![0, 1] := by rfl
@[simp] lemma ketUp_zero : ketUp 0 = 1 := by rfl
@[simp] lemma ketUp_one : ketUp 1 = 0 := by rfl
@[simp] lemma ketDown_zero : ketDown 0 = 0 := by rfl
@[simp] lemma ketDown_one : ketDown 1 = 1 := by rfl
@[simp] lemma norm_ketUp : ‖ketUp‖ = 1 := by
  have h : ‖ketUp‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg ketUp]
@[simp] lemma norm_ketDown : ‖ketDown‖ = 1 := by
  have h : ‖ketDown‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg ketDown]
@[simp] lemma inner_ketUp_ketDown : ⟪ketUp, ketDown⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
@[simp] lemma inner_ketDown_ketUp : ⟪ketDown, ketUp⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- The four-element real basis `{e₁, e₂, i e₁, i e₂}` of `ℂ²` (Eq. `e1e2i`). -/
def c2RealBasisVec : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => ketUp | 1 => ketDown | 2 => Complex.I • ketUp | 3 => Complex.I • ketDown

@[simp] lemma c2RealBasisVec_zero : c2RealBasisVec 0 = ketUp := by rfl
@[simp] lemma c2RealBasisVec_one : c2RealBasisVec 1 = ketDown := by rfl
@[simp] lemma c2RealBasisVec_two : c2RealBasisVec 2 = Complex.I • ketUp := by rfl
@[simp] lemma c2RealBasisVec_three : c2RealBasisVec 3 = Complex.I • ketDown := by rfl

lemma eq_sum_c2RealBasisVec (z : EuclideanSpace ℂ (Fin 2)) :
    z = (z 0).re • ketUp + (z 1).re • ketDown +
      (z 0).im • (Complex.I • ketUp) + (z 1).im • (Complex.I • ketDown) := by
  ext i; fin_cases i <;> simp

lemma c2RealBasisVec_linearIndependent : LinearIndependent ℝ c2RealBasisVec := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hg
  simp only [Fin.sum_univ_four, c2RealBasisVec_zero, c2RealBasisVec_one, c2RealBasisVec_two,
    c2RealBasisVec_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ketUp_zero, ketUp_one,
    ketDown_zero, ketDown_one, mul_one, mul_zero, add_zero, zero_add, Complex.real_smul,
    PiLp.zero_apply] at h0 h1
  have h0re := congrArg Complex.re h0; have h0im := congrArg Complex.im h0
  have h1re := congrArg Complex.re h1; have h1im := congrArg Complex.im h1
  simp at h0re h0im h1re h1im; fin_cases i <;> assumption

/-- Real `Basis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2))` formed by `{e₁, e₂, i e₁, i e₂}`. -/
noncomputable def c2RealBasis : Module.Basis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2)) :=
  Module.Basis.mk c2RealBasisVec_linearIndependent (by
    intro z _; rw [eq_sum_c2RealBasisVec z]
    have hmem (k : Fin 4) : c2RealBasisVec k ∈ Submodule.span ℝ (Set.range c2RealBasisVec) :=
      Submodule.subset_span ⟨k, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
      (Submodule.smul_mem _ _ (hmem 2))) (Submodule.smul_mem _ _ (hmem 3)))

@[simp] lemma c2RealBasis_apply (i : Fin 4) : c2RealBasis i = c2RealBasisVec i := by
  simp [c2RealBasis]

private noncomputable def finTwoEquivProdLp :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun v := WithLp.toLp 2 (v 0, v 1)
  invFun p := WithLp.toLp 2 ![p.fst, p.snd]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by apply WithLp.ofLp_injective; ext <;> rfl
  map_add' u v := by apply WithLp.ofLp_injective; ext <;> rfl
  map_smul' r v := by apply WithLp.ofLp_injective; ext <;> rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; rfl

/-- Isometric isomorphism `ℝ² ≃ₗᵢ[ℝ] ℂ` sending `|0⟩ ↦ 1` and `|π/2⟩ ↦ i` (Eq. `R2C`). -/
noncomputable def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  finTwoEquivProdLp.trans Complex.equivRealProdLp.symm

lemma planeToComplex_eq_equivRealProdLp_symm (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex v = Complex.equivRealProdLp.symm (WithLp.toLp 2 (v 0, v 1)) := by rfl
@[simp] lemma planeToComplex_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  simp [planeToComplex, finTwoEquivProdLp]
@[simp] lemma planeToComplex_symm_apply (z : ℂ) :
    planeToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := by
  apply planeToComplex.injective; simp [Complex.re_add_im]
theorem planeToComplex_pureKet_zero : planeToComplex (pureKet 0) = 1 := by simp
theorem planeToComplex_pureKet_pi_div_two :
    planeToComplex (pureKet (Real.pi / 2)) = Complex.I := by simp
theorem planeToComplex_pureKet (φ : ℝ) :
    planeToComplex (pureKet φ) = Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [planeToComplex_apply, Complex.exp_ofReal_mul_I]; simp

private noncomputable def tensorToProdLinearMap :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (u 0 • v, u 1 • v)
          map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext1 <;> simp [smul_add]
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective; ext1 <;> simp [smul_comm (u _)] }
      map_add' := fun _ _ ↦ by ext1; apply WithLp.ofLp_injective; ext1 <;> simp [add_smul]
      map_smul' := fun _ _ ↦ by ext1; apply WithLp.ofLp_injective; ext1 <;> simp [smul_smul] }

private noncomputable def prodToTensorLinearMap :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun p := pureKet 0 ⊗ₜ[ℝ] p.ofLp.1 + pureKet (Real.pi / 2) ⊗ₜ[ℝ] p.ofLp.2
  map_add' p q := by simp [TensorProduct.tmul_add]; abel
  map_smul' r p := by simp [TensorProduct.tmul_smul, smul_add]

private lemma tensorToProd_left_inv (x : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    prodToTensorLinearMap (tensorToProdLinearMap x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    have hu : u 0 • pureKet 0 + u 1 • pureKet (Real.pi / 2) = u := by ext i; fin_cases i <;> simp
    dsimp only [prodToTensorLinearMap, tensorToProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, hu]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private lemma tensorToProd_right_inv
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    tensorToProdLinearMap (prodToTensorLinearMap p) = p := by
  dsimp only [prodToTensorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, tensorToProdLinearMap]
  rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  apply WithLp.ofLp_injective; ext1 <;> simp

private lemma tensorToProd_inner (x y : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ⟪tensorToProdLinearMap x, tensorToProdLinearMap y⟫_ℝ = ⟪x, y⟫_ℝ := by
  induction x using TensorProduct.inductionOn generalizing y with
  | tmul u₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [tensorToProdLinearMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right,
        TensorProduct.inner_tmul]
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    | add _ _ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]

/-- Isometric isomorphism `ℝ² ⊗ ℝ² ≃ₗᵢ[ℝ] WithLp 2 (ℝ² × ℝ²)` (Eq. `seqiso`). -/
noncomputable def tensorToProdL2 :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (LinearEquiv.ofLinearMap tensorToProdLinearMap prodToTensorLinearMap
    (LinearMap.ext tensorToProd_right_inv) (LinearMap.ext tensorToProd_left_inv)).isometryOfInner
    tensorToProd_inner

@[simp] lemma tensorToProdL2_tmul (u v : EuclideanSpace ℝ (Fin 2)) :
    tensorToProdL2 (u ⊗ₜ[ℝ] v) = WithLp.toLp 2 (u 0 • v, u 1 • v) := by
  simp [tensorToProdL2, tensorToProdLinearMap]

@[simp] lemma tensorToProdL2_symm_toLp (a b : EuclideanSpace ℝ (Fin 2)) :
    tensorToProdL2.symm (WithLp.toLp 2 (a, b)) =
      pureKet 0 ⊗ₜ[ℝ] a + pureKet (Real.pi / 2) ⊗ₜ[ℝ] b := by rfl

/-- Linear isomorphism `ℝ² ⊗ ℝ² ≃ₗ[ℝ] ℝ² × ℝ²` (Eq. `seqiso`). -/
noncomputable def tensorToProd :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  tensorToProdL2.toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))

@[simp] lemma tensorToProd_tmul (u v : EuclideanSpace ℝ (Fin 2)) :
    tensorToProd (u ⊗ₜ[ℝ] v) = (u 0 • v, u 1 • v) := by simp [tensorToProd]

@[simp] lemma tensorToProd_symm_apply (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    tensorToProd.symm p = pureKet 0 ⊗ₜ[ℝ] p.1 + pureKet (Real.pi / 2) ⊗ₜ[ℝ] p.2 := by rfl

private def prodEquivFinTwoFun :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      (Fin 2 → EuclideanSpace ℝ (Fin 2)) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

/-- Linear isomorphism `ℝ² ⊗ ℝ² ≃ₗ[ℝ] ⨁ (_ : Fin 2), ℝ²` (`ℝ² ⊕ ℝ²`) in Eq. `seqiso`. -/
noncomputable def tensorToDirectSum :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      DirectSum (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) :=
  (tensorToProd.trans prodEquivFinTwoFun).trans
    (DirectSum.linearEquivFunOnFintype ℝ (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2))).symm

@[simp] lemma tensorToDirectSum_symm_lof_zero (v : EuclideanSpace ℝ (Fin 2)) :
    tensorToDirectSum.symm
        (DirectSum.lof ℝ (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) 0 v) =
      pureKet 0 ⊗ₜ[ℝ] v := by
  simp [tensorToDirectSum, prodEquivFinTwoFun]

@[simp] lemma tensorToDirectSum_symm_lof_one (v : EuclideanSpace ℝ (Fin 2)) :
    tensorToDirectSum.symm
        (DirectSum.lof ℝ (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) 1 v) =
      pureKet (Real.pi / 2) ⊗ₜ[ℝ] v := by
  simp [tensorToDirectSum, prodEquivFinTwoFun]

@[simp] lemma tensorToDirectSum_tmul (u v : EuclideanSpace ℝ (Fin 2)) :
    tensorToDirectSum (u ⊗ₜ[ℝ] v) =
      DirectSum.lof ℝ (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) 0 (u 0 • v) +
        DirectSum.lof ℝ (Fin 2) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) 1 (u 1 • v) := by
  apply tensorToDirectSum.symm.injective
  rw [tensorToDirectSum.symm_apply_apply, map_add, tensorToDirectSum_symm_lof_zero,
    tensorToDirectSum_symm_lof_one, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    ← TensorProduct.add_tmul, show u 0 • pureKet 0 + u 1 • pureKet (Real.pi / 2) = u by
      ext i; fin_cases i <;> simp]

private noncomputable def prodL2ToC2 :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℂ (Fin 2) where
  toFun p := WithLp.toLp 2 ![planeToComplex p.ofLp.1, Complex.I * planeToComplex p.ofLp.2]
  invFun z := WithLp.toLp 2 (planeToComplex.symm (z 0), planeToComplex.symm (-Complex.I * z 1))
  left_inv p := by
    apply WithLp.ofLp_injective; ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp [← mul_assoc]
  right_inv z := by ext i; fin_cases i <;> simp [Complex.ext_iff]
  map_add' p q := by ext i; fin_cases i <;> simp [Complex.ext_iff]; ring
  map_smul' r p := by ext i; fin_cases i <;> simp [Complex.real_smul, Complex.ext_iff]
  norm_map' p := by
    change ‖WithLp.toLp 2 ![planeToComplex p.ofLp.1, Complex.I * planeToComplex p.ofLp.2]‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_I, one_mul,
      planeToComplex.norm_map]; rfl

/-- Real-linear isometric isomorphism `ℝ² ⊗ ℝ² ≃ₗᵢ[ℝ] ℂ²` realizing line 782 and Eq. `e1e2i`. -/
noncomputable def tensorToC2 :
    (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  tensorToProdL2.trans prodL2ToC2

@[simp] lemma tensorToC2_tmul (u v : EuclideanSpace ℝ (Fin 2)) :
    tensorToC2 (u ⊗ₜ[ℝ] v) =
      WithLp.toLp 2 ![u 0 • planeToComplex v, u 1 • (Complex.I * planeToComplex v)] := by
  ext i; fin_cases i <;> simp [tensorToC2, prodL2ToC2, Complex.real_smul] <;> ring

theorem tensorToC2_pureKet_zero_zero :
    tensorToC2 (pureKet 0 ⊗ₜ[ℝ] pureKet 0) = ketUp := by ext i; fin_cases i <;> simp
theorem tensorToC2_pureKet_pi_pi :
    tensorToC2 (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) = -ketDown := by
  ext i; fin_cases i <;> simp
theorem tensorToC2_pureKet_zero_pi :
    tensorToC2 (pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2)) = Complex.I • ketUp := by
  ext i; fin_cases i <;> simp
theorem tensorToC2_pureKet_pi_zero :
    tensorToC2 (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0) = Complex.I • ketDown := by
  ext i; fin_cases i <;> simp

lemma tensorToC2_symm_apply (z : EuclideanSpace ℂ (Fin 2)) :
    tensorToC2.symm z =
      (z 0).re • (pureKet 0 ⊗ₜ[ℝ] pureKet 0) +
        (-(z 1).re) • (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) +
        (z 0).im • (pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2)) +
        (z 1).im • (pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0) := by
  apply tensorToC2.injective; rw [tensorToC2.apply_symm_apply]
  conv_lhs => rw [eq_sum_c2RealBasisVec z]
  simp only [map_add, neg_smul, map_neg, map_smul, tensorToC2_pureKet_zero_zero,
    tensorToC2_pureKet_pi_pi, tensorToC2_pureKet_zero_pi, tensorToC2_pureKet_pi_zero, smul_neg,
    neg_neg]

@[simp] lemma tensorToC2_symm_ketUp :
    tensorToC2.symm ketUp = pureKet 0 ⊗ₜ[ℝ] pureKet 0 := by simp [tensorToC2_symm_apply]
@[simp] lemma tensorToC2_symm_ketDown :
    tensorToC2.symm ketDown = -(pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet (Real.pi / 2)) := by
  simp [tensorToC2_symm_apply]
@[simp] lemma tensorToC2_symm_I_ketUp :
    tensorToC2.symm (Complex.I • ketUp) = pureKet 0 ⊗ₜ[ℝ] pureKet (Real.pi / 2) := by
  simp [tensorToC2_symm_apply]
@[simp] lemma tensorToC2_symm_I_ketDown :
    tensorToC2.symm (Complex.I • ketDown) = pureKet (Real.pi / 2) ⊗ₜ[ℝ] pureKet 0 := by
  simp [tensorToC2_symm_apply]

/-- Orthogonal `4 × 4` change-of-basis matrix from the Bell basis to `(e₁, e₂, i e₁, i e₂)`. -/
noncomputable def bellTransformMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 1, 1]

lemma bellTransformMatrix_def :
    bellTransformMatrix =
      (1 / Real.sqrt 2) • !![1, 1, 0, 0; -1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 1, 1] := by rfl

private lemma inv_sqrt_two_sq_real : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem bellTransformMatrix_mem_orthogonalGroup :
    bellTransformMatrix ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [bellTransformMatrix_def, ← sq] <;> norm_num

theorem bellTransformMatrix_det : bellTransformMatrix.det = 1 := by
  have h : bellTransformMatrix.det = (1 / Real.sqrt 2) ^ 4 * 4 := by
    simp only [bellTransformMatrix_def, Matrix.det_smul, Fintype.card_fin]; congr 1
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]; norm_num
  rw [h, show (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 by ring, inv_sqrt_two_sq_real]
  norm_num

/-- Matrix expansion of the four Bell states in `{e₁, e₂, i e₁, i e₂}` (lines 799–809). -/
theorem tensorToC2_bellState (j : Fin 4) :
    tensorToC2 (bellState j) = ∑ i : Fin 4, bellTransformMatrix i j • c2RealBasisVec i := by
  fin_cases j <;> (ext k; fin_cases k <;> simp [bellPhiPlus_def, bellPhiMinus_def,
    bellPsiPlus_def, bellPsiMinus_def, bellTransformMatrix_def, Fin.sum_univ_four,
    Complex.real_smul])

/-- Coordinate change Eq. `Bellmatcomp` relating Bell-basis coefficients and `(x₁, x₂, y₁, y₂)`. -/
theorem bellTransformMatrix_mulVec_bellCoeffs
    (v : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    bellTransformMatrix *ᵥ (fun j ↦ ⟪bellState j, v⟫_ℝ) =
      ![(tensorToC2 v 0).re, (tensorToC2 v 1).re, (tensorToC2 v 0).im, (tensorToC2 v 1).im] := by
  have hsum : ∑ j : Fin 4, ⟪bellState j, v⟫_ℝ • bellState j = v := by
    simpa [bellBasis_apply] using bellBasis.sum_repr' v
  have h1 : tensorToC2 v =
      ∑ i : Fin 4, (bellTransformMatrix *ᵥ (fun j ↦ ⟪bellState j, v⟫_ℝ)) i • c2RealBasisVec i := by
    conv_lhs => rw [← hsum]
    simp only [map_sum, map_smul, tensorToC2_bellState, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, mul_comm (bellTransformMatrix i _), Finset.sum_smul]
  have h2 : tensorToC2 v =
      ∑ i : Fin 4, ![(tensorToC2 v 0).re, (tensorToC2 v 1).re, (tensorToC2 v 0).im,
        (tensorToC2 v 1).im] i • c2RealBasisVec i := by
    rw [Fin.sum_univ_four]; exact eq_sum_c2RealBasisVec (tensorToC2 v)
  have hcoeff := (Fintype.linearIndependent_iff.mp c2RealBasisVec_linearIndependent)
    (fun i ↦ (bellTransformMatrix *ᵥ (fun j ↦ ⟪bellState j, v⟫_ℝ)) i -
      ![(tensorToC2 v 0).re, (tensorToC2 v 1).re, (tensorToC2 v 0).im, (tensorToC2 v 1).im] i)
    (by simp [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2])
  ext i; exact sub_eq_zero.mp (hcoeff i)

end IsomorphismChain

section FlipAndCatOperators

/-- Flip operator `F(z₁, z₂) = (-conj z₂, conj z₁)` on `ℂ²` (Eq. `catSU2`). -/
noncomputable def flipOp : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 ![-star (z 1), star (z 0)]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r z := by ext i; fin_cases i <;> simp [Complex.real_smul]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm]

@[simp] lemma flipOp_zero_idx (z : EuclideanSpace ℂ (Fin 2)) : flipOp z 0 = -star (z 1) := by rfl
@[simp] lemma flipOp_one_idx (z : EuclideanSpace ℂ (Fin 2)) : flipOp z 1 = star (z 0) := by rfl
lemma flipOp_apply (z : EuclideanSpace ℂ (Fin 2)) :
    flipOp z = WithLp.toLp 2 ![-star (z 1), star (z 0)] := by rfl

theorem flipOp_eq_conj_tau2 (z : EuclideanSpace ℂ (Fin 2)) :
    flipOp z = WithLp.toLp 2 (star ∘ (tau2.map Complex.ofReal *ᵥ z.ofLp)) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem flipOp_flipOp (z : EuclideanSpace ℂ (Fin 2)) : flipOp (flipOp z) = -z := by
  ext i; fin_cases i <;> simp

lemma inner_self_flipOp (z : EuclideanSpace ℂ (Fin 2)) : ⟪z, flipOp z⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp] theorem flipOp_ketUp : flipOp ketUp = ketDown := by ext i; fin_cases i <;> simp
@[simp] theorem flipOp_ketDown : flipOp ketDown = -ketUp := by ext i; fin_cases i <;> simp

/-- Beam-splitter / cat operator `C_@ = (1 / √2) (I + F)` on `ℂ²` (Eqs. `BellC2`, `catSU2`). -/
noncomputable def catOp : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun z := (1 / Real.sqrt 2 : ℝ) • (z + flipOp z)
  map_add' x y := by simp [map_add, smul_add]; abel
  map_smul' r z := by simp [map_smul, smul_add, smul_comm r]
  norm_map' z := by
    change ‖(1 / Real.sqrt 2 : ℝ) • (z + flipOp z)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, inv_sqrt_two_sq_real, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.add_apply, flipOp_zero_idx, flipOp_one_idx, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re,
      Complex.add_im, Complex.neg_im, Complex.conj_im]; ring

lemma catOp_def (z : EuclideanSpace ℂ (Fin 2)) :
    catOp z = (1 / Real.sqrt 2 : ℝ) • (z + flipOp z) := by rfl

@[simp] lemma catOp_zero_idx (z : EuclideanSpace ℂ (Fin 2)) :
    catOp z 0 = (1 / Real.sqrt 2 : ℂ) * (z 0 - star (z 1)) := by
  simp [catOp_def, Complex.real_smul, sub_eq_add_neg]; ring

@[simp] lemma catOp_one_idx (z : EuclideanSpace ℂ (Fin 2)) :
    catOp z 1 = (1 / Real.sqrt 2 : ℂ) * (star (z 0) + z 1) := by
  simp [catOp_def, Complex.real_smul]; ring

lemma catOp_apply (z : EuclideanSpace ℂ (Fin 2)) :
    catOp z = WithLp.toLp 2
      ![(1 / Real.sqrt 2 : ℂ) * (z 0 - star (z 1)),
        (1 / Real.sqrt 2 : ℂ) * (star (z 0) + z 1)] := by ext i; fin_cases i <;> simp

theorem norm_catOp (z : EuclideanSpace ℂ (Fin 2)) : ‖catOp z‖ = ‖z‖ := catOp.norm_map z

/-- Action of `C_@` on `tensorToC2 v` recovers the Bell-basis complex amplitudes (Eq. `BellC2`). -/
theorem catOp_tensorToC2 (v : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    catOp (tensorToC2 v) = WithLp.toLp 2
      ![(⟪bellPhiPlus, v⟫_ℝ : ℂ) + (⟪bellPsiPlus, v⟫_ℝ : ℂ) * Complex.I,
        (⟪bellPhiMinus, v⟫_ℝ : ℂ) + (⟪bellPsiMinus, v⟫_ℝ : ℂ) * Complex.I] := by
  have hmat := bellTransformMatrix_mulVec_bellCoeffs v
  have h0 : (Real.sqrt 2)⁻¹ * ⟪bellPhiPlus, v⟫_ℝ + (Real.sqrt 2)⁻¹ * ⟪bellPhiMinus, v⟫_ℝ =
      (tensorToC2 v 0).re := by
    simpa [bellTransformMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hmat 0
  have h1 : -((Real.sqrt 2)⁻¹ * ⟪bellPhiPlus, v⟫_ℝ) + (Real.sqrt 2)⁻¹ * ⟪bellPhiMinus, v⟫_ℝ =
      (tensorToC2 v 1).re := by
    simpa [bellTransformMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hmat 1
  have h2 : (Real.sqrt 2)⁻¹ * ⟪bellPsiPlus, v⟫_ℝ + -((Real.sqrt 2)⁻¹ * ⟪bellPsiMinus, v⟫_ℝ) =
      (tensorToC2 v 0).im := by
    simpa [bellTransformMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hmat 2
  have h3 : (Real.sqrt 2)⁻¹ * ⟪bellPsiPlus, v⟫_ℝ + (Real.sqrt 2)⁻¹ * ⟪bellPsiMinus, v⟫_ℝ =
      (tensorToC2 v 1).im := by
    simpa [bellTransformMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hmat 3
  have hcast : (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
  have hre0 : (Real.sqrt 2 / 2) * ((tensorToC2 v 0).re - (tensorToC2 v 1).re) =
      ⟪bellPhiPlus, v⟫_ℝ := by rw [← h0, ← h1]; field_simp; ring
  have him0 : (Real.sqrt 2 / 2) * ((tensorToC2 v 0).im + (tensorToC2 v 1).im) =
      ⟪bellPsiPlus, v⟫_ℝ := by rw [← h2, ← h3]; field_simp; ring
  have hre1 : (Real.sqrt 2 / 2) * ((tensorToC2 v 0).re + (tensorToC2 v 1).re) =
      ⟪bellPhiMinus, v⟫_ℝ := by rw [← h0, ← h1]; field_simp; ring
  have him1 : (Real.sqrt 2 / 2) * ((tensorToC2 v 1).im - (tensorToC2 v 0).im) =
      ⟪bellPsiMinus, v⟫_ℝ := by rw [← h2, ← h3]; field_simp; ring
  ext k; fin_cases k <;> apply Complex.ext
  · simpa [catOp_zero_idx, hcast, mul_sub] using hre0
  · simpa [catOp_zero_idx, hcast, mul_add] using him0
  · simpa [catOp_one_idx, hcast, mul_add] using hre1
  · simpa [catOp_one_idx, hcast, mul_sub, sub_eq_add_neg, add_comm] using him1

/-- Action of `C_@` on `|↑⟩` (Eq. `Scats`). -/
theorem catOp_ketUp : catOp ketUp = (1 / Real.sqrt 2 : ℂ) • (ketUp + ketDown) := by
  ext i; fin_cases i <;> simp
/-- Action of `C_@` on `|↓⟩` (Eq. `Scats`). -/
theorem catOp_ketDown : catOp ketDown = (1 / Real.sqrt 2 : ℂ) • (-ketUp + ketDown) := by
  ext i; fin_cases i <;> simp

end FlipAndCatOperators

end Papers.arxiv_2111_11501

end
