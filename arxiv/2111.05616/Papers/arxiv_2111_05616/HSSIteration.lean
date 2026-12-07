module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Hermitian and Skew-Hermitian Splitting (HSS) Iteration and Bai--Golub--Ng Convergence

Formalizes the Hermitian/skew-Hermitian splitting (HSS) iteration and unconditional convergence
theory in Section 5 of Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld,
*On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative
Hamiltonian DAEs* (`arXiv:2111.05616v3`): nonsingularity of $\alpha I + H$, $\alpha I + S$, and
$H + S$ for $H > 0$, $S = -S^*$, and $\alpha > 0$; `hssHalfStep`, `hssStep`, `hssIterMatrix`, and
`hssSimMatrix`; exact two-step linear equations, fixed-point consistency, multi-step error
recurrence, unitarity of the skew-Hermitian Cayley factor, contraction
$\|(\alpha I - H)(\alpha I + H)^{-1}\|_2 < 1$, spectral-radius bound $\rho(M_\alpha) < 1$,
and unconditional iterate convergence for every finite index type.

## Main declarations

- `posDef_smul_one_add`, `isUnit_smul_one_add_of_posDef`,
  `isUnit_smul_one_add_of_eq_neg_conjTranspose`, `isUnit_add_of_posDef_of_eq_neg_conjTranspose`.
- `hssHalfStep`, `hssStep`, `hssIterMatrix`, `hssSimMatrix`, `toEuclideanLin_hssHalfStep`,
  `toEuclideanLin_hssStep`, `hssStep_inv_add_toEuclideanLin`, `hssStep_sub_inv_add_toEuclideanLin`,
  `hssStep_iterate_sub_inv_add_toEuclideanLin`, `mul_hssIterMatrix_mul_inv`.
- `sub_mul_inv_add_mem_unitaryGroup`, `l2_opNorm_sub_mul_inv_add_eq_sSup`,
  `sSup_abs_sub_div_add_eigenvalues_lt_one`, `l2_opNorm_sub_mul_inv_add_lt_one`,
  `l2_opNorm_hssSimMatrix_eq`, `l2_opNorm_hssSimMatrix_lt_one`,
  `spectralRadius_hssIterMatrix_lt_one`, `tendsto_hssStep_iterate`.

## Source correspondence

- `glms.tex`, Section 5,
  lines 688--699 (HSS two-step iteration and Bai--Golub--Ng Theorem 2.2 convergence).

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

section Helpers
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hd : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma conjTranspose_eq_neg_of_eq_neg {J R : Type*} [AddGroup R] [StarAddMonoid R]
    {S : Matrix J J R} (hS : S = -Sᴴ) : Sᴴ = -S := by
  conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
private lemma toEuclideanLin_mul_apply (A C : Matrix I I 𝕜) (w : EuclideanSpace 𝕜 I) :
    (A * C).toEuclideanLin w = A.toEuclideanLin (C.toEuclideanLin w) := by
  rw [toEuclideanLin, toLpLin_mul_same]; rfl
private lemma conj_pow_toEuclideanLin_norm_le {P T B : Matrix I I 𝕜} (hP : IsUnit P)
    (hPT : P * T * P⁻¹ = B) (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    ‖(T ^ k).toEuclideanLin v‖ ≤ (‖P⁻¹‖ * ‖P.toEuclideanLin v‖) * ‖B‖ ^ k := by
  have hdetP : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hBP : B * P = P * T := by
    rw [← hPT, Matrix.mul_assoc, nonsing_inv_mul P hdetP, Matrix.mul_one]
  have hT_pow : T ^ k = P⁻¹ * B ^ k * P := by
    induction k with
    | zero => simp [nonsing_inv_mul P hdetP]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Matrix.mul_assoc (P⁻¹ * B ^ k) P T, ← hBP]
      simp only [Matrix.mul_assoc]
  have hB_pow : ∀ (m : ℕ) (w : EuclideanSpace 𝕜 I),
      ‖(B ^ m).toEuclideanLin w‖ ≤ ‖B‖ ^ m * ‖w‖ := fun m w ↦ by
    induction m with
    | zero => simp [toEuclideanLin]
    | succ m ih =>
      rw [pow_succ', toEuclideanLin_mul_apply, pow_succ', mul_assoc]
      exact (B.l2_opNorm_mulVec ((B ^ m).toEuclideanLin w)).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg B))
  rw [hT_pow, Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  calc ‖P⁻¹.toEuclideanLin ((B ^ k).toEuclideanLin (P.toEuclideanLin v))‖
      ≤ ‖P⁻¹‖ * ‖(B ^ k).toEuclideanLin (P.toEuclideanLin v)‖ :=
        P⁻¹.l2_opNorm_mulVec ((B ^ k).toEuclideanLin (P.toEuclideanLin v))
    _ ≤ ‖P⁻¹‖ * (‖B‖ ^ k * ‖P.toEuclideanLin v‖) :=
        mul_le_mul_of_nonneg_left (hB_pow k (P.toEuclideanLin v)) (norm_nonneg _)
    _ = (‖P⁻¹‖ * ‖P.toEuclideanLin v‖) * ‖B‖ ^ k := by ring
end Helpers

section HSS
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

omit [Fintype I] in
/-- For a positive definite matrix `H` and shift `α > 0`, `(α : 𝕜) • 1 + H` is positive definite. -/
theorem posDef_smul_one_add {H : Matrix I I 𝕜} (hH : H.PosDef) {α : ℝ} (hα : 0 < α) :
    ((α : 𝕜) • (1 : Matrix I I 𝕜) + H).PosDef := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact (Matrix.PosDef.one.smul hα).add hH

/-- For a positive definite matrix `H` and shift `α > 0`, `(α : 𝕜) • 1 + H` is nonsingular. -/
theorem isUnit_smul_one_add_of_posDef {H : Matrix I I 𝕜} (hH : H.PosDef) {α : ℝ} (hα : 0 < α) :
    IsUnit ((α : 𝕜) • (1 : Matrix I I 𝕜) + H) :=
  (posDef_smul_one_add hH hα).isUnit

/-- For a skew-Hermitian matrix `S = -Sᴴ` and shift `α > 0`, `(α : 𝕜) • 1 + S` is nonsingular. -/
theorem isUnit_smul_one_add_of_eq_neg_conjTranspose {S : Matrix I I 𝕜} (hS : S = -Sᴴ) {α : ℝ}
    (hα : 0 < α) : IsUnit ((α : 𝕜) • (1 : Matrix I I 𝕜) + S) := by
  have hsum : (((α : 𝕜) • (1 : Matrix I I 𝕜) + S) +
      ((α : 𝕜) • (1 : Matrix I I 𝕜) + S)ᴴ) = (2 * α : ℝ) • (1 : Matrix I I 𝕜) := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, RCLike.star_def,
      RCLike.conj_ofReal, conjTranspose_eq_neg_of_eq_neg hS, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, RCLike.ofReal_mul,
      RCLike.ofReal_ofNat, smul_eq_mul]; ring
  exact (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mpr
    (hsum ▸ Matrix.PosDef.one.smul (mul_pos zero_lt_two hα))).isUnit

/-- When `H` is positive definite and `S = -Sᴴ`, the sum `H + S` is nonsingular. -/
theorem isUnit_add_of_posDef_of_eq_neg_conjTranspose {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) : IsUnit (H + S) := by
  have hsum : (H + S) + (H + S)ᴴ = (2 : ℝ) • H := by
    rw [conjTranspose_add, hH.isHermitian.eq, conjTranspose_eq_neg_of_eq_neg hS,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, RCLike.ofReal_ofNat,
      smul_eq_mul]; ring
  exact (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mpr
    (hsum ▸ hH.smul zero_lt_two)).isUnit

/-- First half-step $x^{(k + 1/2)} = (\alpha I + H)^{-1}((\alpha I - S) x + b)$ of HSS. -/
noncomputable def hssHalfStep (H S : Matrix I I 𝕜) (α : ℝ)
    (b x : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  (((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹).toEuclideanLin
    ((((α : 𝕜) • (1 : Matrix I I 𝕜) - S)).toEuclideanLin x + b)
/-- Definitional formula for `hssHalfStep`. -/
theorem hssHalfStep_def (H S : Matrix I I 𝕜) (α : ℝ) (b x : EuclideanSpace 𝕜 I) :
    hssHalfStep H S α b x = (((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹).toEuclideanLin
      ((((α : 𝕜) • (1 : Matrix I I 𝕜) - S)).toEuclideanLin x + b) := by rfl
/-- At zero right-hand side and zero iterate, `hssHalfStep` evaluates to `0`. -/
@[simp, grind =] theorem hssHalfStep_zero (H S : Matrix I I 𝕜) (α : ℝ) :
    hssHalfStep H S α 0 0 = 0 := by simp [hssHalfStep_def]

/-- Full step $x^{(k + 1)} = (\alpha I + S)^{-1}((\alpha I - H) x^{(k + 1/2)} + b)$ of HSS. -/
noncomputable def hssStep (H S : Matrix I I 𝕜) (α : ℝ)
    (b x : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  (((α : 𝕜) • (1 : Matrix I I 𝕜) + S)⁻¹).toEuclideanLin
    ((((α : 𝕜) • (1 : Matrix I I 𝕜) - H)).toEuclideanLin (hssHalfStep H S α b x) + b)
/-- Definitional formula for `hssStep`. -/
theorem hssStep_def (H S : Matrix I I 𝕜) (α : ℝ) (b x : EuclideanSpace 𝕜 I) :
    hssStep H S α b x = (((α : 𝕜) • (1 : Matrix I I 𝕜) + S)⁻¹).toEuclideanLin
      ((((α : 𝕜) • (1 : Matrix I I 𝕜) - H)).toEuclideanLin (hssHalfStep H S α b x) + b) := by rfl
/-- At zero right-hand side and zero iterate, `hssStep` evaluates to `0`. -/
@[simp, grind =] theorem hssStep_zero (H S : Matrix I I 𝕜) (α : ℝ) :
    hssStep H S α 0 0 = 0 := by simp [hssStep_def]

/-- HSS iteration matrix
$M_\alpha = (\alpha I + S)^{-1}(\alpha I - H)(\alpha I + H)^{-1}(\alpha I - S)$. -/
noncomputable def hssIterMatrix (H S : Matrix I I 𝕜) (α : ℝ) : Matrix I I 𝕜 :=
  ((α : 𝕜) • 1 + S)⁻¹ * ((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹ * ((α : 𝕜) • 1 - S)
/-- Definitional formula for `hssIterMatrix`. -/
theorem hssIterMatrix_def (H S : Matrix I I 𝕜) (α : ℝ) :
    hssIterMatrix H S α =
      ((α : 𝕜) • 1 + S)⁻¹ * ((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹ * ((α : 𝕜) • 1 - S) := by rfl

/-- Exact first half-step linear equation $(\alpha I + H) x^{(k + 1/2)} = (\alpha I - S) x + b$. -/
theorem toEuclideanLin_hssHalfStep {H : Matrix I I 𝕜} (hH : H.PosDef) (S : Matrix I I 𝕜)
    {α : ℝ} (hα : 0 < α) (b x : EuclideanSpace 𝕜 I) :
    ((α : 𝕜) • (1 : Matrix I I 𝕜) + H).toEuclideanLin (hssHalfStep H S α b x) =
      ((α : 𝕜) • (1 : Matrix I I 𝕜) - S).toEuclideanLin x + b :=
  (inv_toEuclideanLin_cancel (isUnit_smul_one_add_of_posDef hH hα) _).2
/-- Exact second half-step equation
$(\alpha I + S) x^{(k + 1)} = (\alpha I - H) x^{(k + 1/2)} + b$. -/
theorem toEuclideanLin_hssStep (H : Matrix I I 𝕜) {S : Matrix I I 𝕜} (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) (b x : EuclideanSpace 𝕜 I) :
    ((α : 𝕜) • (1 : Matrix I I 𝕜) + S).toEuclideanLin (hssStep H S α b x) =
      ((α : 𝕜) • (1 : Matrix I I 𝕜) - H).toEuclideanLin (hssHalfStep H S α b x) + b :=
  (inv_toEuclideanLin_cancel (isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα) _).2
/-- Difference of two HSS half-steps eliminates `b`. -/
theorem hssHalfStep_sub_hssHalfStep (H S : Matrix I I 𝕜) (α : ℝ) (b x y : EuclideanSpace 𝕜 I) :
    hssHalfStep H S α b x - hssHalfStep H S α b y =
      (((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹ *
        ((α : 𝕜) • (1 : Matrix I I 𝕜) - S)).toEuclideanLin (x - y) := by
  rw [hssHalfStep_def, hssHalfStep_def, ← map_sub, add_sub_add_right_eq_sub, ← map_sub]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- Difference of two HSS steps is governed by `hssIterMatrix H S α`. -/
theorem hssStep_sub_hssStep (H S : Matrix I I 𝕜) (α : ℝ) (b x y : EuclideanSpace 𝕜 I) :
    hssStep H S α b x - hssStep H S α b y = (hssIterMatrix H S α).toEuclideanLin (x - y) := by
  rw [hssStep_def, hssStep_def, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    hssHalfStep_sub_hssHalfStep, hssIterMatrix_def]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
/-- The exact solution $(H + S)^{-1} b$ is a fixed point of `hssHalfStep H S α b`. -/
theorem hssHalfStep_inv_add_toEuclideanLin {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) (b : EuclideanSpace 𝕜 I) :
    hssHalfStep H S α b ((H + S)⁻¹.toEuclideanLin b) = (H + S)⁻¹.toEuclideanLin b := by
  set x_star := (H + S)⁻¹.toEuclideanLin b
  have hAx : (H + S).toEuclideanLin x_star = b :=
    (inv_toEuclideanLin_cancel (isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS) b).2
  have hrhs : ((α : 𝕜) • (1 : Matrix I I 𝕜) - S).toEuclideanLin x_star + b =
      ((α : 𝕜) • (1 : Matrix I I 𝕜) + H).toEuclideanLin x_star := by
    simp only [← hAx, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel
  rw [hssHalfStep_def, hrhs]
  exact (inv_toEuclideanLin_cancel (isUnit_smul_one_add_of_posDef hH hα) x_star).1
/-- Fixed-point consistency of `hssStep` at the exact solution $(H + S)^{-1} b$. -/
theorem hssStep_inv_add_toEuclideanLin {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) (b : EuclideanSpace 𝕜 I) :
    hssStep H S α b ((H + S)⁻¹.toEuclideanLin b) = (H + S)⁻¹.toEuclideanLin b := by
  set x_star := (H + S)⁻¹.toEuclideanLin b
  have hAx : (H + S).toEuclideanLin x_star = b :=
    (inv_toEuclideanLin_cancel (isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS) b).2
  rw [hssStep_def, hssHalfStep_inv_add_toEuclideanLin hH hS hα b]
  have hrhs : ((α : 𝕜) • (1 : Matrix I I 𝕜) - H).toEuclideanLin x_star + b =
      ((α : 𝕜) • (1 : Matrix I I 𝕜) + S).toEuclideanLin x_star := by
    simp only [← hAx, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel
  rw [hrhs]
  exact (inv_toEuclideanLin_cancel (isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα) x_star).1
/-- Single-step HSS error propagation $x^{(1)} - x_* = M_\alpha (x - x_*)$. -/
theorem hssStep_sub_inv_add_toEuclideanLin {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) (b x : EuclideanSpace 𝕜 I) :
    hssStep H S α b x - (H + S)⁻¹.toEuclideanLin b =
      (hssIterMatrix H S α).toEuclideanLin (x - (H + S)⁻¹.toEuclideanLin b) := by
  conv_lhs => rw [← hssStep_inv_add_toEuclideanLin hH hS hα b]
  exact hssStep_sub_hssStep H S α b x ((H + S)⁻¹.toEuclideanLin b)
/-- Multi-step HSS error recurrence $x^{(k)} - x_* = M_\alpha^k (x_0 - x_*)$. -/
theorem hssStep_iterate_sub_inv_add_toEuclideanLin {H S : Matrix I I 𝕜} (hH : H.PosDef)
    (hS : S = -Sᴴ) {α : ℝ} (hα : 0 < α) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (hssStep H S α b)^[k] x₀ - (H + S)⁻¹.toEuclideanLin b =
      ((hssIterMatrix H S α) ^ k).toEuclideanLin (x₀ - (H + S)⁻¹.toEuclideanLin b) := by
  induction k with
  | zero => simp [toEuclideanLin]
  | succ k ih =>
    rw [Function.iterate_succ_apply', hssStep_sub_inv_add_toEuclideanLin hH hS hα b, ih,
      pow_succ', toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- Similarity-transformed HSS matrix
$\hat{M}_\alpha = (\alpha I - H)(\alpha I + H)^{-1}(\alpha I - S)(\alpha I + S)^{-1}$. -/
noncomputable def hssSimMatrix (H S : Matrix I I 𝕜) (α : ℝ) : Matrix I I 𝕜 :=
  (((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹) * (((α : 𝕜) • 1 - S) * ((α : 𝕜) • 1 + S)⁻¹)
/-- Definitional formula for `hssSimMatrix`. -/
theorem hssSimMatrix_def (H S : Matrix I I 𝕜) (α : ℝ) :
    hssSimMatrix H S α = (((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹) *
      (((α : 𝕜) • 1 - S) * ((α : 𝕜) • 1 + S)⁻¹) := by rfl

/-- Similarity conjugation $(\alpha I + S) M_\alpha (\alpha I + S)^{-1} = \hat{M}_\alpha$. -/
theorem mul_hssIterMatrix_mul_inv (H : Matrix I I 𝕜) {S : Matrix I I 𝕜} (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) :
    ((α : 𝕜) • 1 + S) * hssIterMatrix H S α * ((α : 𝕜) • 1 + S)⁻¹ = hssSimMatrix H S α := by
  have hdet : IsUnit (((α : 𝕜) • (1 : Matrix I I 𝕜) + S).det) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα)
  rw [hssIterMatrix_def, hssSimMatrix_def]
  calc ((α : 𝕜) • 1 + S) * (((α : 𝕜) • 1 + S)⁻¹ * ((α : 𝕜) • 1 - H) *
        ((α : 𝕜) • 1 + H)⁻¹ * ((α : 𝕜) • 1 - S)) * ((α : 𝕜) • 1 + S)⁻¹
      = (((α : 𝕜) • 1 + S) * ((α : 𝕜) • 1 + S)⁻¹) * (((α : 𝕜) • 1 - H) *
          ((α : 𝕜) • 1 + H)⁻¹) * (((α : 𝕜) • 1 - S) * ((α : 𝕜) • 1 + S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹) *
          (((α : 𝕜) • 1 - S) * ((α : 𝕜) • 1 + S)⁻¹) := by
        rw [mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- The Cayley factor $(\alpha I - S)(\alpha I + S)^{-1}$ of $S = -S^*$ ($\alpha > 0$) is
unitary. -/
theorem sub_mul_inv_add_mem_unitaryGroup {S : Matrix I I 𝕜} (hS : S = -Sᴴ) {α : ℝ}
    (hα : 0 < α) : ((α : 𝕜) • 1 - S) * ((α : 𝕜) • 1 + S)⁻¹ ∈ unitaryGroup I 𝕜 := by
  set P : Matrix I I 𝕜 := (α : 𝕜) • 1 + S
  set Q : Matrix I I 𝕜 := (α : 𝕜) • 1 - S
  have hPh : Pᴴ = Q := by
    simp only [P, Q, conjTranspose_add, conjTranspose_smul, conjTranspose_one, RCLike.star_def,
      RCLike.conj_ofReal, conjTranspose_eq_neg_of_eq_neg hS, sub_eq_add_neg]
  have hQh : Qᴴ = P := by rw [← hPh, conjTranspose_conjTranspose]
  have hdetP : IsUnit P.det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα)
  have hdetQ : IsUnit Q.det := by rw [← hPh, det_conjTranspose]; exact hdetP.star
  have hPinv_h : (P⁻¹)ᴴ = Q⁻¹ := by rw [conjTranspose_nonsing_inv, hPh]
  have hPQ : P * Q = Q * P := by
    simp only [P, Q, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, smul_add,
      smul_neg]
    abel
  have hQP_comm : Q * P⁻¹ = P⁻¹ * Q := by
    calc Q * P⁻¹ = (P⁻¹ * P) * Q * P⁻¹ := by rw [nonsing_inv_mul P hdetP, Matrix.one_mul]
      _ = P⁻¹ * (P * Q) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * Q * (P * P⁻¹) := by rw [hPQ]; simp only [Matrix.mul_assoc]
      _ = P⁻¹ * Q := by rw [mul_nonsing_inv P hdetP, Matrix.mul_one]
  rw [mem_unitaryGroup_iff']
  calc star (Q * P⁻¹) * (Q * P⁻¹) = star (P⁻¹ * Q) * (Q * P⁻¹) := by rw [hQP_comm]
    _ = (Qᴴ * (P⁻¹)ᴴ) * (Q * P⁻¹) := by rw [star_eq_conjTranspose, conjTranspose_mul]
    _ = P * (Q⁻¹ * Q) * P⁻¹ := by rw [hQh, hPinv_h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul Q hdetQ, Matrix.mul_one, mul_nonsing_inv P hdetP]

private lemma herm_cayley_eq_conj_diagonal {H : Matrix I I 𝕜} (hH : H.PosDef) {α : ℝ}
    (hα : 0 < α) :
    let U := hH.isHermitian.eigenvectorUnitary
    let lam := hH.isHermitian.eigenvalues
    ((α : 𝕜) • (1 : Matrix I I 𝕜) - H) * ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹ =
      (U : Matrix I I 𝕜) * diagonal (fun i ↦ (((α - lam i) / (α + lam i) : ℝ) : 𝕜)) *
        ((star U : unitaryGroup I 𝕜) : Matrix I I 𝕜) := by
  intro U lam
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix I I 𝕜) U
  have hH_eq : H = Φ (diagonal fun i ↦ (lam i : 𝕜)) := hH.isHermitian.spectral_theorem
  have hsub : (α : 𝕜) • (1 : Matrix I I 𝕜) - H =
      Φ (diagonal fun i ↦ (((α - lam i) : ℝ) : 𝕜)) := by
    rw [hH_eq, ← map_one Φ, ← map_smul Φ (α : 𝕜), ← map_sub Φ]
    refine congr_arg Φ (by ext i j; by_cases h : i = j <;>
      simp [h, Algebra.algebraMap_eq_smul_one, sub_smul])
  have hadd : (α : 𝕜) • (1 : Matrix I I 𝕜) + H =
      Φ (diagonal fun i ↦ (((α + lam i) : ℝ) : 𝕜)) := by
    rw [hH_eq, ← map_one Φ, ← map_smul Φ (α : 𝕜), ← map_add Φ]
    refine congr_arg Φ (by ext i j; by_cases h : i = j <;>
      simp [h, Algebra.algebraMap_eq_smul_one, add_smul])
  have hinv : ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹ =
      Φ (diagonal fun i ↦ (((α + lam i)⁻¹ : ℝ) : 𝕜)) := by
    apply Matrix.inv_eq_right_inv
    rw [hadd, ← map_mul Φ, diagonal_mul_diagonal]
    have hd1 : (diagonal fun i ↦ (((α + lam i) : ℝ) : 𝕜) * (((α + lam i)⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      exact_mod_cast mul_inv_cancel₀ (add_pos hα (hH.eigenvalues_pos i)).ne'
    rw [hd1, map_one]
  rw [hsub, hinv, ← map_mul Φ, diagonal_mul_diagonal]
  have hd : (diagonal fun i ↦ (((α - lam i) : ℝ) : 𝕜) * (((α + lam i)⁻¹ : ℝ) : 𝕜)) =
      diagonal fun i ↦ (((α - lam i) / (α + lam i) : ℝ) : 𝕜) :=
    congr_arg diagonal (funext fun i ↦ by push_cast; rw [div_eq_mul_inv])
  rw [hd]; rfl

/-- Spectral norm formula
$\|(\alpha I - H)(\alpha I + H)^{-1}\|_2 = \sup_i |\alpha - \lambda_i| / (\alpha + \lambda_i)$. -/
theorem l2_opNorm_sub_mul_inv_add_eq_sSup [Nonempty I] {H : Matrix I I 𝕜} (hH : H.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ‖((α : 𝕜) • (1 : Matrix I I 𝕜) - H) * ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹‖ =
      sSup (Set.range fun i ↦ |α - hH.isHermitian.eigenvalues i| /
        (α + hH.isHermitian.eigenvalues i)) := by
  let U := hH.isHermitian.eigenvectorUnitary
  let lam := hH.isHermitian.eigenvalues
  let r : I → ℝ := fun i ↦ |α - lam i| / (α + lam i)
  have hr_nn : ∀ i : I, 0 ≤ r i := fun i ↦
    div_nonneg (abs_nonneg _) (add_pos hα (hH.eigenvalues_pos i)).le
  have hfin : (Set.range r).Finite := Set.finite_range r
  obtain ⟨j, hj_sup⟩ := hfin.isCompact.sSup_mem (Set.range_nonempty r)
  rw [herm_cayley_eq_conj_diagonal hH hα, CStarRing.norm_mul_coe_unitary _ (star U),
    CStarRing.norm_coe_unitary_mul U, l2_opNorm_diagonal]
  have hnorm_entry : ∀ i : I, ‖(((α - lam i) / (α + lam i) : ℝ) : 𝕜)‖ = r i := fun i ↦ by
    rw [RCLike.norm_ofReal, abs_div, abs_of_pos (add_pos hα (hH.eigenvalues_pos i))]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (hj_sup ▸ hr_nn j)).mpr fun i ↦ ?_) ?_
  · rw [hnorm_entry i]; exact le_csSup hfin.bddAbove ⟨i, rfl⟩
  · rw [← hj_sup, ← hnorm_entry j]
    exact norm_le_pi_norm (fun i : I ↦ (((α - lam i) / (α + lam i) : ℝ) : 𝕜)) j

/-- On a nonempty index type, $\sup_i |\alpha - \lambda_i(H)| / (\alpha + \lambda_i(H)) < 1$. -/
theorem sSup_abs_sub_div_add_eigenvalues_lt_one [Nonempty I] {H : Matrix I I 𝕜} (hH : H.PosDef)
    {α : ℝ} (hα : 0 < α) :
    sSup (Set.range fun i ↦ |α - hH.isHermitian.eigenvalues i| /
      (α + hH.isHermitian.eigenvalues i)) < 1 := by
  let r : I → ℝ := fun i ↦ |α - hH.isHermitian.eigenvalues i| / (α + hH.isHermitian.eigenvalues i)
  obtain ⟨i, hi_eq⟩ := (Set.finite_range r).isCompact.sSup_mem (Set.range_nonempty r)
  rw [← hi_eq]
  have hlam : 0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i
  exact (div_lt_one (add_pos hα hlam)).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- For every finite `I`, `H > 0`, and `α > 0`, `‖((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹‖ < 1`. -/
theorem l2_opNorm_sub_mul_inv_add_lt_one {H : Matrix I I 𝕜} (hH : H.PosDef) {α : ℝ}
    (hα : 0 < α) :
    ‖((α : 𝕜) • (1 : Matrix I I 𝕜) - H) * ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹‖ < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · rw [Subsingleton.elim (((α : 𝕜) • (1 : Matrix I I 𝕜) - H) *
      ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹) 0, norm_zero]; exact zero_lt_one
  · rw [l2_opNorm_sub_mul_inv_add_eq_sSup hH hα]
    exact sSup_abs_sub_div_add_eigenvalues_lt_one hH hα

/-- Unitary invariance gives `‖hssSimMatrix H S α‖ = ‖((α : 𝕜) • 1 - H) * ((α : 𝕜) • 1 + H)⁻¹‖`. -/
theorem l2_opNorm_hssSimMatrix_eq (H : Matrix I I 𝕜) {S : Matrix I I 𝕜} (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) :
    ‖hssSimMatrix H S α‖ =
      ‖((α : 𝕜) • (1 : Matrix I I 𝕜) - H) * ((α : 𝕜) • (1 : Matrix I I 𝕜) + H)⁻¹‖ := by
  rw [hssSimMatrix_def]
  exact CStarRing.norm_mul_coe_unitary _ ⟨_, sub_mul_inv_add_mem_unitaryGroup hS hα⟩

/-- **Bai--Golub--Ng contraction bound**: `‖hssSimMatrix H S α‖ < 1` for `H > 0`, `S = -Sᴴ`,
and `α > 0`. -/
theorem l2_opNorm_hssSimMatrix_lt_one {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) : ‖hssSimMatrix H S α‖ < 1 := by
  rw [l2_opNorm_hssSimMatrix_eq H hS hα]; exact l2_opNorm_sub_mul_inv_add_lt_one hH hα

/-- **Bai--Golub--Ng spectral-radius bound**: `spectralRadius ℂ (hssIterMatrix H S α) < 1`. -/
theorem spectralRadius_hssIterMatrix_lt_one {H S : Matrix I I ℂ} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) : spectralRadius ℂ (hssIterMatrix H S α) < 1 := by
  rw [← Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one,
    Matrix.tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one]
  refine ⟨RCLike.ofReal α • (1 : Matrix I I ℂ) + S,
    isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα, ?_⟩
  rw [mul_hssIterMatrix_mul_inv H hS hα]
  exact l2_opNorm_hssSimMatrix_lt_one hH hS hα

/-- **Bai--Golub--Ng unconditional HSS convergence theorem**: for every finite index type `I`,
`H > 0`, `S = -Sᴴ`, `α > 0`, `b`, and `x₀`, `(hssStep H S α b)^[k] x₀ → (H + S)⁻¹ b`. -/
theorem tendsto_hssStep_iterate {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    {α : ℝ} (hα : 0 < α) (b x₀ : EuclideanSpace 𝕜 I) :
    Tendsto (fun k : ℕ ↦ (hssStep H S α b)^[k] x₀) atTop
      (nhds ((H + S)⁻¹.toEuclideanLin b)) := by
  let P : Matrix I I 𝕜 := (α : 𝕜) • 1 + S
  let e₀ : EuclideanSpace 𝕜 I := x₀ - (H + S)⁻¹.toEuclideanLin b
  have hP : IsUnit P := isUnit_smul_one_add_of_eq_neg_conjTranspose hS hα
  have hPT : P * hssIterMatrix H S α * P⁻¹ = hssSimMatrix H S α :=
    mul_hssIterMatrix_mul_inv H hS hα
  have hbound : ∀ k : ℕ, ‖(hssStep H S α b)^[k] x₀ - (H + S)⁻¹.toEuclideanLin b‖ ≤
      (‖P⁻¹‖ * ‖P.toEuclideanLin e₀‖) * ‖hssSimMatrix H S α‖ ^ k := fun k ↦ by
    rw [hssStep_iterate_sub_inv_add_toEuclideanLin hH hS hα b x₀ k]
    exact conj_pow_toEuclideanLin_norm_le hP hPT e₀ k
  have hrhs : Tendsto (fun k : ℕ ↦ (‖P⁻¹‖ * ‖P.toEuclideanLin e₀‖) *
      ‖hssSimMatrix H S α‖ ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (l2_opNorm_hssSimMatrix_lt_one hH hS hα)).const_mul (‖P⁻¹‖ * ‖P.toEuclideanLin e₀‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ norm_nonneg _) hbound
end HSS
end Papers.arxiv_2111_05616
