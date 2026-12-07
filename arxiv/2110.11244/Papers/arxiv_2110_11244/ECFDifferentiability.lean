module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11244.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Three-Phase Infeasibility Analysis: ECF Diagonal Jacobians and Differentiability

Diagonal partial derivatives, Jacobian matrices, $C^n$ smoothness, and Fréchet derivatives of the
Equivalent Circuit Formulation (ECF) nonlinear load/generator currents and Kirchhoff's Current Law
(KCL) residuals on unbalanced three-phase AC distribution networks.

## Main declarations

- `Papers.arxiv_2110_11244.nonlinearCurrentRealDerivQ`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagDerivQ`,
  `Papers.arxiv_2110_11244.nonlinearCurrentRealDerivVR`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagDerivVR`,
  `Papers.arxiv_2110_11244.nonlinearCurrentRealDerivVI`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagDerivVI`
- `Papers.arxiv_2110_11244.nonlinearCurrentRealJacQ`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagJacQ`,
  `Papers.arxiv_2110_11244.nonlinearCurrentRealJacVR`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagJacVR`,
  `Papers.arxiv_2110_11244.nonlinearCurrentRealJacVI`,
  `Papers.arxiv_2110_11244.nonlinearCurrentImagJacVI`
- `Papers.arxiv_2110_11244.contDiffAt_nonlinearCurrentReal`,
  `Papers.arxiv_2110_11244.contDiffAt_nonlinearCurrentImag`,
  `Papers.arxiv_2110_11244.hasFDerivAt_nonlinearCurrentReal`,
  `Papers.arxiv_2110_11244.hasFDerivAt_nonlinearCurrentImag`
- `Papers.arxiv_2110_11244.contDiffAt_kclResidualReal`,
  `Papers.arxiv_2110_11244.contDiffAt_kclResidualImag`,
  `Papers.arxiv_2110_11244.hasFDerivAt_kclResidualReal`,
  `Papers.arxiv_2110_11244.hasFDerivAt_kclResidualImag`,
  `Papers.arxiv_2110_11244.fderiv_kclResidualReal_apply`,
  `Papers.arxiv_2110_11244.fderiv_kclResidualImag_apply`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Background.tex` (line 19) and `Methodology.tex`: diagonal Jacobians and $C^\infty$ /
  Fréchet derivatives of `nonlinearCurrentReal`, `nonlinearCurrentImag`, `kclResidualReal`, and
  `kclResidualImag`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Diagonal Jacobians of ECF Nonlinear Currents -/

section DiagonalJacobians

/-- Componentwise partial derivative `∂I_R^NL / ∂Q = vI / (vR^2 + vI^2)`. -/
@[expose] noncomputable def nonlinearCurrentRealDerivQ {ι : Type*} (vR vI : ι → ℝ) : ι → ℝ :=
  fun i ↦ vI i / voltageMagSq vR vI i

/-- Definitional unfolding of `nonlinearCurrentRealDerivQ`. -/
theorem nonlinearCurrentRealDerivQ_def {ι : Type*} (vR vI : ι → ℝ) :
    nonlinearCurrentRealDerivQ vR vI = fun i ↦ vI i / voltageMagSq vR vI i := rfl

@[simp, grind =] theorem nonlinearCurrentRealDerivQ_apply {ι : Type*} (vR vI : ι → ℝ) (i : ι) :
    nonlinearCurrentRealDerivQ vR vI i = vI i / voltageMagSq vR vI i := rfl

/-- Componentwise partial derivative `∂I_I^NL / ∂Q = -vR / (vR^2 + vI^2)`. -/
@[expose] noncomputable def nonlinearCurrentImagDerivQ {ι : Type*} (vR vI : ι → ℝ) : ι → ℝ :=
  fun i ↦ -vR i / voltageMagSq vR vI i

/-- Definitional unfolding of `nonlinearCurrentImagDerivQ`. -/
theorem nonlinearCurrentImagDerivQ_def {ι : Type*} (vR vI : ι → ℝ) :
    nonlinearCurrentImagDerivQ vR vI = fun i ↦ -vR i / voltageMagSq vR vI i := rfl

@[simp, grind =] theorem nonlinearCurrentImagDerivQ_apply {ι : Type*} (vR vI : ι → ℝ) (i : ι) :
    nonlinearCurrentImagDerivQ vR vI i = -vR i / voltageMagSq vR vI i := rfl

/-- Componentwise partial derivative `∂I_R^NL / ∂V_R`. -/
@[expose] noncomputable def nonlinearCurrentRealDerivVR {ι : Type*} (p vR vI q : ι → ℝ) :
    ι → ℝ :=
  fun i ↦ (p i * ((vI i) ^ 2 - (vR i) ^ 2) - 2 * q i * vR i * vI i) /
    (voltageMagSq vR vI i) ^ 2

/-- Definitional unfolding of `nonlinearCurrentRealDerivVR`. -/
theorem nonlinearCurrentRealDerivVR_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentRealDerivVR p vR vI q = fun i ↦ (p i * ((vI i) ^ 2 - (vR i) ^ 2) -
      2 * q i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 := rfl

@[simp, grind =] theorem nonlinearCurrentRealDerivVR_apply {ι : Type*} (p vR vI q : ι → ℝ)
    (i : ι) : nonlinearCurrentRealDerivVR p vR vI q i =
      (p i * ((vI i) ^ 2 - (vR i) ^ 2) - 2 * q i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 :=
  rfl

/-- Componentwise partial derivative `∂I_I^NL / ∂V_R`. -/
@[expose] noncomputable def nonlinearCurrentImagDerivVR {ι : Type*} (p vR vI q : ι → ℝ) :
    ι → ℝ :=
  fun i ↦ (q i * ((vR i) ^ 2 - (vI i) ^ 2) - 2 * p i * vR i * vI i) /
    (voltageMagSq vR vI i) ^ 2

/-- Definitional unfolding of `nonlinearCurrentImagDerivVR`. -/
theorem nonlinearCurrentImagDerivVR_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentImagDerivVR p vR vI q = fun i ↦ (q i * ((vR i) ^ 2 - (vI i) ^ 2) -
      2 * p i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 := rfl

@[simp, grind =] theorem nonlinearCurrentImagDerivVR_apply {ι : Type*} (p vR vI q : ι → ℝ)
    (i : ι) : nonlinearCurrentImagDerivVR p vR vI q i =
      (q i * ((vR i) ^ 2 - (vI i) ^ 2) - 2 * p i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 :=
  rfl

/-- Componentwise partial derivative `∂I_R^NL / ∂V_I`. -/
@[expose] noncomputable def nonlinearCurrentRealDerivVI {ι : Type*} (p vR vI q : ι → ℝ) :
    ι → ℝ :=
  fun i ↦ (q i * ((vR i) ^ 2 - (vI i) ^ 2) - 2 * p i * vR i * vI i) /
    (voltageMagSq vR vI i) ^ 2

/-- Definitional unfolding of `nonlinearCurrentRealDerivVI`. -/
theorem nonlinearCurrentRealDerivVI_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentRealDerivVI p vR vI q = fun i ↦ (q i * ((vR i) ^ 2 - (vI i) ^ 2) -
      2 * p i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 := rfl

@[simp, grind =] theorem nonlinearCurrentRealDerivVI_apply {ι : Type*} (p vR vI q : ι → ℝ)
    (i : ι) : nonlinearCurrentRealDerivVI p vR vI q i =
      (q i * ((vR i) ^ 2 - (vI i) ^ 2) - 2 * p i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 :=
  rfl

/-- Componentwise partial derivative `∂I_I^NL / ∂V_I`. -/
@[expose] noncomputable def nonlinearCurrentImagDerivVI {ι : Type*} (p vR vI q : ι → ℝ) :
    ι → ℝ :=
  fun i ↦ (p i * ((vR i) ^ 2 - (vI i) ^ 2) + 2 * q i * vR i * vI i) /
    (voltageMagSq vR vI i) ^ 2

/-- Definitional unfolding of `nonlinearCurrentImagDerivVI`. -/
theorem nonlinearCurrentImagDerivVI_def {ι : Type*} (p vR vI q : ι → ℝ) :
    nonlinearCurrentImagDerivVI p vR vI q = fun i ↦ (p i * ((vR i) ^ 2 - (vI i) ^ 2) +
      2 * q i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 := rfl

@[simp, grind =] theorem nonlinearCurrentImagDerivVI_apply {ι : Type*} (p vR vI q : ι → ℝ)
    (i : ι) : nonlinearCurrentImagDerivVI p vR vI q i =
      (p i * ((vR i) ^ 2 - (vI i) ^ 2) + 2 * q i * vR i * vI i) / (voltageMagSq vR vI i) ^ 2 :=
  rfl

section DiagonalMatrices
variable {ι : Type*} [DecidableEq ι]

private lemma diag_mulVec_eq [Fintype ι] (d x : ι → ℝ) : Matrix.diagonal d *ᵥ x = d * x := by
  ext i; exact Matrix.mulVec_diagonal d x i

/-- Diagonal Jacobian matrix `∂I_R^NL / ∂Q`. -/
@[expose] noncomputable def nonlinearCurrentRealJacQ (vR vI : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentRealDerivQ vR vI)
/-- Definitional unfolding of `nonlinearCurrentRealJacQ`. -/
theorem nonlinearCurrentRealJacQ_def (vR vI : ι → ℝ) :
    nonlinearCurrentRealJacQ vR vI = Matrix.diagonal (nonlinearCurrentRealDerivQ vR vI) := rfl
@[simp, grind =] theorem nonlinearCurrentRealJacQ_apply (vR vI : ι → ℝ) (i j : ι) :
    nonlinearCurrentRealJacQ vR vI i j = if i = j then nonlinearCurrentRealDerivQ vR vI i else 0 :=
  by rw [nonlinearCurrentRealJacQ_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentRealJacQ` under transpose. -/
@[simp] theorem nonlinearCurrentRealJacQ_transpose (vR vI : ι → ℝ) :
    (nonlinearCurrentRealJacQ vR vI)ᵀ = nonlinearCurrentRealJacQ vR vI :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentRealJacQ` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentRealJacQ_mulVec [Fintype ι] (vR vI x : ι → ℝ) :
    nonlinearCurrentRealJacQ vR vI *ᵥ x = nonlinearCurrentRealDerivQ vR vI * x :=
  diag_mulVec_eq _ x

/-- Diagonal Jacobian matrix `∂I_I^NL / ∂Q`. -/
@[expose] noncomputable def nonlinearCurrentImagJacQ (vR vI : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentImagDerivQ vR vI)
/-- Definitional unfolding of `nonlinearCurrentImagJacQ`. -/
theorem nonlinearCurrentImagJacQ_def (vR vI : ι → ℝ) :
    nonlinearCurrentImagJacQ vR vI = Matrix.diagonal (nonlinearCurrentImagDerivQ vR vI) := rfl
@[simp, grind =] theorem nonlinearCurrentImagJacQ_apply (vR vI : ι → ℝ) (i j : ι) :
    nonlinearCurrentImagJacQ vR vI i j = if i = j then nonlinearCurrentImagDerivQ vR vI i else 0 :=
  by rw [nonlinearCurrentImagJacQ_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentImagJacQ` under transpose. -/
@[simp] theorem nonlinearCurrentImagJacQ_transpose (vR vI : ι → ℝ) :
    (nonlinearCurrentImagJacQ vR vI)ᵀ = nonlinearCurrentImagJacQ vR vI :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentImagJacQ` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentImagJacQ_mulVec [Fintype ι] (vR vI x : ι → ℝ) :
    nonlinearCurrentImagJacQ vR vI *ᵥ x = nonlinearCurrentImagDerivQ vR vI * x :=
  diag_mulVec_eq _ x

/-- Diagonal Jacobian matrix `∂I_R^NL / ∂V_R`. -/
@[expose] noncomputable def nonlinearCurrentRealJacVR (p vR vI q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentRealDerivVR p vR vI q)
/-- Definitional unfolding of `nonlinearCurrentRealJacVR`. -/
theorem nonlinearCurrentRealJacVR_def (p vR vI q : ι → ℝ) :
    nonlinearCurrentRealJacVR p vR vI q = Matrix.diagonal (nonlinearCurrentRealDerivVR p vR vI q) :=
  rfl
@[simp, grind =] theorem nonlinearCurrentRealJacVR_apply (p vR vI q : ι → ℝ) (i j : ι) :
    nonlinearCurrentRealJacVR p vR vI q i j =
      if i = j then nonlinearCurrentRealDerivVR p vR vI q i else 0 := by
  rw [nonlinearCurrentRealJacVR_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentRealJacVR` under transpose. -/
@[simp] theorem nonlinearCurrentRealJacVR_transpose (p vR vI q : ι → ℝ) :
    (nonlinearCurrentRealJacVR p vR vI q)ᵀ = nonlinearCurrentRealJacVR p vR vI q :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentRealJacVR` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentRealJacVR_mulVec [Fintype ι] (p vR vI q x : ι → ℝ) :
    nonlinearCurrentRealJacVR p vR vI q *ᵥ x = nonlinearCurrentRealDerivVR p vR vI q * x :=
  diag_mulVec_eq _ x

/-- Diagonal Jacobian matrix `∂I_I^NL / ∂V_R`. -/
@[expose] noncomputable def nonlinearCurrentImagJacVR (p vR vI q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentImagDerivVR p vR vI q)
/-- Definitional unfolding of `nonlinearCurrentImagJacVR`. -/
theorem nonlinearCurrentImagJacVR_def (p vR vI q : ι → ℝ) :
    nonlinearCurrentImagJacVR p vR vI q = Matrix.diagonal (nonlinearCurrentImagDerivVR p vR vI q) :=
  rfl
@[simp, grind =] theorem nonlinearCurrentImagJacVR_apply (p vR vI q : ι → ℝ) (i j : ι) :
    nonlinearCurrentImagJacVR p vR vI q i j =
      if i = j then nonlinearCurrentImagDerivVR p vR vI q i else 0 := by
  rw [nonlinearCurrentImagJacVR_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentImagJacVR` under transpose. -/
@[simp] theorem nonlinearCurrentImagJacVR_transpose (p vR vI q : ι → ℝ) :
    (nonlinearCurrentImagJacVR p vR vI q)ᵀ = nonlinearCurrentImagJacVR p vR vI q :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentImagJacVR` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentImagJacVR_mulVec [Fintype ι] (p vR vI q x : ι → ℝ) :
    nonlinearCurrentImagJacVR p vR vI q *ᵥ x = nonlinearCurrentImagDerivVR p vR vI q * x :=
  diag_mulVec_eq _ x

/-- Diagonal Jacobian matrix `∂I_R^NL / ∂V_I`. -/
@[expose] noncomputable def nonlinearCurrentRealJacVI (p vR vI q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentRealDerivVI p vR vI q)
/-- Definitional unfolding of `nonlinearCurrentRealJacVI`. -/
theorem nonlinearCurrentRealJacVI_def (p vR vI q : ι → ℝ) :
    nonlinearCurrentRealJacVI p vR vI q = Matrix.diagonal (nonlinearCurrentRealDerivVI p vR vI q) :=
  rfl
@[simp, grind =] theorem nonlinearCurrentRealJacVI_apply (p vR vI q : ι → ℝ) (i j : ι) :
    nonlinearCurrentRealJacVI p vR vI q i j =
      if i = j then nonlinearCurrentRealDerivVI p vR vI q i else 0 := by
  rw [nonlinearCurrentRealJacVI_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentRealJacVI` under transpose. -/
@[simp] theorem nonlinearCurrentRealJacVI_transpose (p vR vI q : ι → ℝ) :
    (nonlinearCurrentRealJacVI p vR vI q)ᵀ = nonlinearCurrentRealJacVI p vR vI q :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentRealJacVI` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentRealJacVI_mulVec [Fintype ι] (p vR vI q x : ι → ℝ) :
    nonlinearCurrentRealJacVI p vR vI q *ᵥ x = nonlinearCurrentRealDerivVI p vR vI q * x :=
  diag_mulVec_eq _ x

/-- Diagonal Jacobian matrix `∂I_I^NL / ∂V_I`. -/
@[expose] noncomputable def nonlinearCurrentImagJacVI (p vR vI q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nonlinearCurrentImagDerivVI p vR vI q)
/-- Definitional unfolding of `nonlinearCurrentImagJacVI`. -/
theorem nonlinearCurrentImagJacVI_def (p vR vI q : ι → ℝ) :
    nonlinearCurrentImagJacVI p vR vI q = Matrix.diagonal (nonlinearCurrentImagDerivVI p vR vI q) :=
  rfl
@[simp, grind =] theorem nonlinearCurrentImagJacVI_apply (p vR vI q : ι → ℝ) (i j : ι) :
    nonlinearCurrentImagJacVI p vR vI q i j =
      if i = j then nonlinearCurrentImagDerivVI p vR vI q i else 0 := by
  rw [nonlinearCurrentImagJacVI_def, Matrix.diagonal_apply]
/-- Symmetry of `nonlinearCurrentImagJacVI` under transpose. -/
@[simp] theorem nonlinearCurrentImagJacVI_transpose (p vR vI q : ι → ℝ) :
    (nonlinearCurrentImagJacVI p vR vI q)ᵀ = nonlinearCurrentImagJacVI p vR vI q :=
  Matrix.diagonal_transpose _
/-- Matrix-vector product with `nonlinearCurrentImagJacVI` reduces to Hadamard product. -/
@[simp] theorem nonlinearCurrentImagJacVI_mulVec [Fintype ι] (p vR vI q x : ι → ℝ) :
    nonlinearCurrentImagJacVI p vR vI q *ᵥ x = nonlinearCurrentImagDerivVI p vR vI q * x :=
  diag_mulVec_eq _ x

end DiagonalMatrices

end DiagonalJacobians

/-! ### 2. Smoothness and Fréchet Derivatives of ECF Currents and KCL Residuals -/

section Calculus

private def coordVR {ι : Type*} (i : ι) : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)
private def coordVI {ι : Type*} (i : ι) : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))
private def coordQ {ι : Type*} (i : ι) : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

@[simp] private lemma coordVR_apply {ι : Type*} (i : ι) (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    coordVR i z = z.1 i := rfl
@[simp] private lemma coordVI_apply {ι : Type*} (i : ι) (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    coordVI i z = z.2.1 i := rfl
@[simp] private lemma coordQ_apply {ι : Type*} (i : ι) (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :
    coordQ i z = z.2.2 i := rfl

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' h' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0)
    (hh' : ∀ d, h' d = (f' d * g x - f x * g' d) / (g x) ^ 2) :
    HasFDerivAt (fun y ↦ f y / g y) h' x := by
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹) (f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x :=
    hf.fun_mul ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg)
  have heq : (fun y ↦ f y / g y) = (fun y ↦ f y * (g y)⁻¹) := funext fun y ↦ div_eq_mul_inv _ _
  have hderiv : f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f' = h' := by
    ext d; simp only [add_apply, smul_apply, smul_eq_mul]; rw [hh' d]; field_simp [hgx]; ring
  rw [heq]; exact hmul.congr_fderiv hderiv

private lemma hasFDerivAt_voltageMagSq_coord {ι : Type*} [Finite ι] {vR vI q : ι → ℝ} (i : ι) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ voltageMagSq z.1 z.2.1 i)
      (((2 * vR i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        ((((2 * vI i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod 0)))
      (vR, vI, q) := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ voltageMagSq z.1 z.2.1 i) =
      fun z ↦ (coordVR i z) ^ 2 + (coordVI i z) ^ 2 :=
    funext fun z ↦ voltageMagSq_apply z.1 z.2.1 i
  rw [heq]
  refine (((coordVR i).hasFDerivAt.pow 2).add ((coordVI i).hasFDerivAt.pow 2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dvR, dvI, dq⟩ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul, add_zero, coordVR_apply,
    coordVI_apply]
  norm_num

section NonlinearCurrentContDiff
variable {ι : Type*} [Fintype ι]

/-- `C^n` (including `C^∞` and `C^1`) regularity of `(vR, vI, q) ↦ nonlinearCurrentReal p vR vI q i`
under `IsNonvanishingVoltage vR vI`. -/
theorem contDiffAt_nonlinearCurrentReal {n : WithTop ℕ∞} (p : ι → ℝ) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2.1 z.2.2 i)
      (vR, vI, q) := by
  have heq : (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2.1 z.2.2 i) =
      fun z ↦ (p i * coordVR i z + coordQ i z * coordVI i z) /
        ((coordVR i z) ^ 2 + (coordVI i z) ^ 2) := by
    funext z; rw [nonlinearCurrentReal_apply, voltageMagSq_apply]; rfl
  rw [heq]
  exact ((contDiffAt_const.mul (coordVR i).contDiff.contDiffAt).add
      ((coordQ i).contDiff.contDiffAt.mul (coordVI i).contDiff.contDiffAt)).div
    (((coordVR i).contDiff.contDiffAt.pow 2).add ((coordVI i).contDiff.contDiffAt.pow 2))
    (by simpa [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i)

/-- `C^n` (including `C^∞` and `C^1`) regularity of `(vR, vI, q) ↦ nonlinearCurrentImag p vR vI q i`
under `IsNonvanishingVoltage vR vI`. -/
theorem contDiffAt_nonlinearCurrentImag {n : WithTop ℕ∞} (p : ι → ℝ) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2.1 z.2.2 i)
      (vR, vI, q) := by
  have heq : (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2.1 z.2.2 i) =
      fun z ↦ (p i * coordVI i z - coordQ i z * coordVR i z) /
        ((coordVR i z) ^ 2 + (coordVI i z) ^ 2) := by
    funext z; rw [nonlinearCurrentImag_apply, voltageMagSq_apply]; rfl
  rw [heq]
  exact ((contDiffAt_const.mul (coordVI i).contDiff.contDiffAt).sub
      ((coordQ i).contDiff.contDiffAt.mul (coordVR i).contDiff.contDiffAt)).div
    (((coordVR i).contDiff.contDiffAt.pow 2).add ((coordVI i).contDiff.contDiffAt.pow 2))
    (by simpa [voltageMagSq_apply] using hV.voltageMagSq_ne_zero i)

end NonlinearCurrentContDiff

section NonlinearCurrentFDeriv
variable {ι : Type*} [Finite ι]

/-- Explicit Fréchet derivative of `(vR, vI, q) ↦ nonlinearCurrentReal p vR vI q i`. -/
theorem hasFDerivAt_nonlinearCurrentReal (p : ι → ℝ) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2.1 z.2.2 i)
      ((nonlinearCurrentRealDerivVR p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        ((nonlinearCurrentRealDerivVI p vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
          (nonlinearCurrentRealDerivQ vR vI i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))))
      (vR, vI, q) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [show (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2.1 z.2.2 i) =
      fun z ↦ (p i * coordVR i z + coordQ i z * coordVI i z) / voltageMagSq z.1 z.2.1 i from
    funext fun z ↦ nonlinearCurrentReal_apply p z.1 z.2.1 z.2.2 i]
  have hnum : HasFDerivAt (fun z ↦ p i * coordVR i z + coordQ i z * coordVI i z)
      (p i • coordVR i + (coordQ i (vR, vI, q) • coordVI i + coordVI i (vR, vI, q) • coordQ i))
      (vR, vI, q) :=
    ((coordVR i).hasFDerivAt.const_mul (p i)).add
      ((coordQ i).hasFDerivAt.mul (coordVI i).hasFDerivAt)
  refine hasFDerivAt_div_real hnum (hasFDerivAt_voltageMagSq_coord i)
    (hV.voltageMagSq_ne_zero i) fun ⟨dvR, dvI, dq⟩ ↦ ?_
  have hne := hV.voltageMagSq_ne_zero i
  simp [voltageMagSq_apply] at hne ⊢; field_simp [hne]; ring

/-- Explicit Fréchet derivative of `(vR, vI, q) ↦ nonlinearCurrentImag p vR vI q i`. -/
theorem hasFDerivAt_nonlinearCurrentImag (p : ι → ℝ) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2.1 z.2.2 i)
      ((nonlinearCurrentImagDerivVR p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        ((nonlinearCurrentImagDerivVI p vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
          (nonlinearCurrentImagDerivQ vR vI i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))))
      (vR, vI, q) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [show (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2.1 z.2.2 i) =
      fun z ↦ (p i * coordVI i z - coordQ i z * coordVR i z) / voltageMagSq z.1 z.2.1 i from
    funext fun z ↦ nonlinearCurrentImag_apply p z.1 z.2.1 z.2.2 i]
  have hnum : HasFDerivAt (fun z ↦ p i * coordVI i z - coordQ i z * coordVR i z)
      (p i • coordVI i - (coordQ i (vR, vI, q) • coordVR i + coordVR i (vR, vI, q) • coordQ i))
      (vR, vI, q) :=
    ((coordVI i).hasFDerivAt.const_mul (p i)).sub
      ((coordQ i).hasFDerivAt.mul (coordVR i).hasFDerivAt)
  refine hasFDerivAt_div_real hnum (hasFDerivAt_voltageMagSq_coord i)
    (hV.voltageMagSq_ne_zero i) fun ⟨dvR, dvI, dq⟩ ↦ ?_
  have hne := hV.voltageMagSq_ne_zero i
  simp [voltageMagSq_apply] at hne ⊢; field_simp [hne]; ring

private lemma hasFDerivAt_fixedQ_map (q vR vI : ι → ℝ) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ (z.1, z.2, q))
      ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).prod
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).prod 0)) (vR, vI) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.prodMk
      (hasFDerivAt_const q (vR, vI)))

/-- Explicit Fréchet derivative of `(vR, vI) ↦ nonlinearCurrentReal p vR vI q i` for fixed `q`. -/
theorem hasFDerivAt_nonlinearCurrentReal_fixedQ (p q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2 q i)
      ((nonlinearCurrentRealDerivVR p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        (nonlinearCurrentRealDerivVI p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
      (vR, vI) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ((hasFDerivAt_nonlinearCurrentReal p hV i).comp (vR, vI)
    (hasFDerivAt_fixedQ_map q vR vI)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ⟨dvR, dvI⟩ ↦ by simp

/-- Explicit Fréchet derivative of `(vR, vI) ↦ nonlinearCurrentImag p vR vI q i` for fixed `q`. -/
theorem hasFDerivAt_nonlinearCurrentImag_fixedQ (p q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2 q i)
      ((nonlinearCurrentImagDerivVR p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        (nonlinearCurrentImagDerivVI p vR vI q i •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
      (vR, vI) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ((hasFDerivAt_nonlinearCurrentImag p hV i).comp (vR, vI)
    (hasFDerivAt_fixedQ_map q vR vI)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ⟨dvR, dvI⟩ ↦ by simp

end NonlinearCurrentFDeriv

section KCLCalculus
variable {ι : Type*} [Fintype ι]

private lemma contDiffAt_fixedQ_map {n : WithTop ℕ∞} (q vR vI : ι → ℝ) :
    ContDiffAt ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ (z.1, z.2, q)) (vR, vI) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).contDiff.contDiffAt.prodMk
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).contDiff.contDiffAt.prodMk contDiffAt_const)

/-- `C^n` regularity of `(vR, vI) ↦ nonlinearCurrentReal p vR vI q i` for fixed `q`. -/
theorem contDiffAt_nonlinearCurrentReal_fixedQ {n : WithTop ℕ∞} (p q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentReal p z.1 z.2 q i) (vR, vI) :=
  (contDiffAt_nonlinearCurrentReal p hV i).comp (vR, vI) (contDiffAt_fixedQ_map q vR vI)

/-- `C^n` regularity of `(vR, vI) ↦ nonlinearCurrentImag p vR vI q i` for fixed `q`. -/
theorem contDiffAt_nonlinearCurrentImag_fixedQ {n : WithTop ℕ∞} (p q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ nonlinearCurrentImag p z.1 z.2 q i) (vR, vI) :=
  (contDiffAt_nonlinearCurrentImag p hV i).comp (vR, vI) (contDiffAt_fixedQ_map q vR vI)

private def rowDotCLM (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j : ι, w j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)

@[simp] private lemma rowDotCLM_apply (w v : ι → ℝ) : rowDotCLM w v = w ⬝ᵥ v := by
  simp [rowDotCLM, dotProduct]

private lemma mulVec_eq_rowDotCLM (M : Matrix ι ι ℝ) (i : ι) (v : ι → ℝ) :
    (M *ᵥ v) i = rowDotCLM (M i) v := by rw [rowDotCLM_apply]; rfl

private lemma kclReal_eq_rowDot (net : ACNetwork ι) (i : ι) :
    (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i) =
      fun z ↦ rowDotCLM (net.conductance i) z.1 - rowDotCLM (net.susceptance i) z.2.1 +
        nonlinearCurrentReal net.activePower z.1 z.2.1 z.2.2 i :=
  funext fun z ↦ by rw [kclResidualReal_apply, mulVec_eq_rowDotCLM, mulVec_eq_rowDotCLM]

private lemma kclImag_eq_rowDot (net : ACNetwork ι) (i : ι) :
    (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i) =
      fun z ↦ rowDotCLM (net.susceptance i) z.1 + rowDotCLM (net.conductance i) z.2.1 +
        nonlinearCurrentImag net.activePower z.1 z.2.1 z.2.2 i :=
  funext fun z ↦ by rw [kclResidualImag_apply, mulVec_eq_rowDotCLM, mulVec_eq_rowDotCLM]

private def netFstCLM (M : Matrix ι ι ℝ) (i : ι) : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (rowDotCLM (M i)).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)
private def netSndCLM (M : Matrix ι ι ℝ) (i : ι) : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (rowDotCLM (M i)).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

@[simp] private lemma netFstCLM_apply (M : Matrix ι ι ℝ) (i : ι)
    (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : netFstCLM M i z = (M i) ⬝ᵥ z.1 := by simp [netFstCLM]
@[simp] private lemma netSndCLM_apply (M : Matrix ι ι ℝ) (i : ι)
    (z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) : netSndCLM M i z = (M i) ⬝ᵥ z.2.1 := by simp [netSndCLM]

/-- `C^n` (including `C^∞` and `C^1`) regularity of `(vR, vI, q) ↦ kclResidualReal net vR vI q i`
under `IsNonvanishingVoltage vR vI`. -/
theorem contDiffAt_kclResidualReal {n : WithTop ℕ∞} (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) := by
  rw [kclReal_eq_rowDot]
  exact ((netFstCLM net.conductance i).contDiff.contDiffAt.sub
    (netSndCLM net.susceptance i).contDiff.contDiffAt).add
      (contDiffAt_nonlinearCurrentReal net.activePower hV i)

/-- `C^n` (including `C^∞` and `C^1`) regularity of `(vR, vI, q) ↦ kclResidualImag net vR vI q i`
under `IsNonvanishingVoltage vR vI`. -/
theorem contDiffAt_kclResidualImag {n : WithTop ℕ∞} (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) := by
  rw [kclImag_eq_rowDot]
  exact ((netFstCLM net.susceptance i).contDiff.contDiffAt.add
    (netSndCLM net.conductance i).contDiff.contDiffAt).add
      (contDiffAt_nonlinearCurrentImag net.activePower hV i)

/-- Explicit Fréchet derivative of `(vR, vI, q) ↦ kclResidualReal net vR vI q i`. -/
theorem hasFDerivAt_kclResidualReal (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
      (((∑ j, net.conductance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
          nonlinearCurrentRealDerivVR net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        (((-(∑ j, net.susceptance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ))) +
            nonlinearCurrentRealDerivVI net.activePower vR vI q i •
              (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
          (nonlinearCurrentRealDerivQ vR vI i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))))
      (vR, vI, q) := by
  rw [kclReal_eq_rowDot]
  refine (((netFstCLM net.conductance i).hasFDerivAt.sub
    (netSndCLM net.susceptance i).hasFDerivAt).add
      (hasFDerivAt_nonlinearCurrentReal net.activePower hV i)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dvR, dvI, dq⟩ ↦ ?_; simp [dotProduct]; ring

/-- Explicit Fréchet derivative of `(vR, vI, q) ↦ kclResidualImag net vR vI q i`. -/
theorem hasFDerivAt_kclResidualImag (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt
      (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
      (((∑ j, net.susceptance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
          nonlinearCurrentImagDerivVR net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        (((∑ j, net.conductance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
            nonlinearCurrentImagDerivVI net.activePower vR vI q i •
              (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
          (nonlinearCurrentImagDerivQ vR vI i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))))
      (vR, vI, q) := by
  rw [kclImag_eq_rowDot]
  refine (((netFstCLM net.susceptance i).hasFDerivAt.add
    (netSndCLM net.conductance i).hasFDerivAt).add
      (hasFDerivAt_nonlinearCurrentImag net.activePower hV i)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dvR, dvI, dq⟩ ↦ ?_; simp [dotProduct]; ring

/-- `C^n` regularity of `(vR, vI) ↦ kclResidualReal net vR vI q i` for fixed `q`. -/
theorem contDiffAt_kclResidualReal_fixedQ {n : WithTop ℕ∞} (net : ACNetwork ι) (q : ι → ℝ)
    {vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 q i) (vR, vI) :=
  (contDiffAt_kclResidualReal net hV i).comp (vR, vI) (contDiffAt_fixedQ_map q vR vI)

/-- `C^n` regularity of `(vR, vI) ↦ kclResidualImag net vR vI q i` for fixed `q`. -/
theorem contDiffAt_kclResidualImag_fixedQ {n : WithTop ℕ∞} (net : ACNetwork ι) (q : ι → ℝ)
    {vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    ContDiffAt ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 q i) (vR, vI) :=
  (contDiffAt_kclResidualImag net hV i).comp (vR, vI) (contDiffAt_fixedQ_map q vR vI)

/-- Explicit Fréchet derivative of `(vR, vI) ↦ kclResidualReal net vR vI q i` for fixed `q`. -/
theorem hasFDerivAt_kclResidualReal_fixedQ (net : ACNetwork ι) (q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 q i)
      (((∑ j, net.conductance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
          nonlinearCurrentRealDerivVR net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        ((-(∑ j, net.susceptance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ))) +
          nonlinearCurrentRealDerivVI net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
      (vR, vI) := by
  refine ((hasFDerivAt_kclResidualReal net hV i).comp (vR, vI)
    (hasFDerivAt_fixedQ_map q vR vI)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ⟨dvR, dvI⟩ ↦ by simp; ring

/-- Explicit Fréchet derivative of `(vR, vI) ↦ kclResidualImag net vR vI q i` for fixed `q`. -/
theorem hasFDerivAt_kclResidualImag_fixedQ (net : ACNetwork ι) (q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 q i)
      (((∑ j, net.susceptance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
          nonlinearCurrentImagDerivVR net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        ((∑ j, net.conductance i j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) +
          nonlinearCurrentImagDerivVI net.activePower vR vI q i •
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
      (vR, vI) := by
  refine ((hasFDerivAt_kclResidualImag net hV i).comp (vR, vI)
    (hasFDerivAt_fixedQ_map q vR vI)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ⟨dvR, dvI⟩ ↦ by simp; ring

/-- Directional evaluation of `fderiv ℝ (fun z ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)`. -/
theorem fderiv_kclResidualReal_apply (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) (dvR dvI dq : ι → ℝ) :
    fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (dvR, dvI, dq) =
      (net.conductance *ᵥ dvR) i - (net.susceptance *ᵥ dvI) i +
        nonlinearCurrentRealDerivVR net.activePower vR vI q i * dvR i +
        nonlinearCurrentRealDerivVI net.activePower vR vI q i * dvI i +
        nonlinearCurrentRealDerivQ vR vI i * dq i := by
  rw [(hasFDerivAt_kclResidualReal net hV i).fderiv]; simp [mulVec_eq_rowDotCLM, dotProduct]; ring

/-- Directional evaluation of `fderiv ℝ (fun z ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)`. -/
theorem fderiv_kclResidualImag_apply (net : ACNetwork ι) {vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) (dvR dvI dq : ι → ℝ) :
    fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (dvR, dvI, dq) =
      (net.susceptance *ᵥ dvR) i + (net.conductance *ᵥ dvI) i +
        nonlinearCurrentImagDerivVR net.activePower vR vI q i * dvR i +
        nonlinearCurrentImagDerivVI net.activePower vR vI q i * dvI i +
        nonlinearCurrentImagDerivQ vR vI i * dq i := by
  rw [(hasFDerivAt_kclResidualImag net hV i).fderiv]; simp [mulVec_eq_rowDotCLM, dotProduct]; ring

/-- Directional evaluation of `fderiv ℝ (fun z ↦ kclResidualReal net z.1 z.2 q i)` for fixed `q`. -/
theorem fderiv_kclResidualReal_fixedQ_apply (net : ACNetwork ι) (q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) (dvR dvI : ι → ℝ) :
    fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 q i)
        (vR, vI) (dvR, dvI) =
      (net.conductance *ᵥ dvR) i - (net.susceptance *ᵥ dvI) i +
        nonlinearCurrentRealDerivVR net.activePower vR vI q i * dvR i +
        nonlinearCurrentRealDerivVI net.activePower vR vI q i * dvI i := by
  rw [(hasFDerivAt_kclResidualReal_fixedQ net q hV i).fderiv]
  simp [mulVec_eq_rowDotCLM, dotProduct]; ring

/-- Directional evaluation of `fderiv ℝ (fun z ↦ kclResidualImag net z.1 z.2 q i)` for fixed `q`. -/
theorem fderiv_kclResidualImag_fixedQ_apply (net : ACNetwork ι) (q : ι → ℝ) {vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (i : ι) (dvR dvI : ι → ℝ) :
    fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 q i)
        (vR, vI) (dvR, dvI) =
      (net.susceptance *ᵥ dvR) i + (net.conductance *ᵥ dvI) i +
        nonlinearCurrentImagDerivVR net.activePower vR vI q i * dvR i +
        nonlinearCurrentImagDerivVI net.activePower vR vI q i * dvI i := by
  rw [(hasFDerivAt_kclResidualImag_fixedQ net q hV i).fderiv]
  simp [mulVec_eq_rowDotCLM, dotProduct]; ring

end KCLCalculus

end Calculus

end Papers.arxiv_2110_11244
