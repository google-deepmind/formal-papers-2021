module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Repaired Nakao Operator Inverse-Norm Bounds and $2 \times 2$ Majorant Matrix Calculus

Formalization in Lean under standard Lean axioms of Section 2.1 (equations (4)–(7), Theorem 3,
lines 243–288) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi,
*Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over
3D domains* (`arXiv:2101.03727v2`), establishing the $2 \times 2$ Nakao majorant matrix spectral
norm calculus and the sharp repaired Nakao Schur-complement inverse-norm theorem in block-operator,
$X$-factorized, and viscosity-scaled forms, together with an infinite-dimensional
$\ell^2(\mathbb{N})$ witness and compiling counterexamples for the two statement discrepancies
in Theorem 3.

## Main declarations

* **Nakao $2 \times 2$ majorant matrix & spectral norm**:
  `Papers.arxiv_2101_03727.nakaoKappa`,
  `Papers.arxiv_2101_03727.nakaoMatrix`,
  `Papers.arxiv_2101_03727.matrixSpectralNorm2`,
  `Papers.arxiv_2101_03727.matrixSpectralNorm2_nonneg`,
  `Papers.arxiv_2101_03727.matrixSpectralNorm2_one`,
  `Papers.arxiv_2101_03727.nakaoMatrix_zero_perturbation`,
  `Papers.arxiv_2101_03727.euclidNorm2_le_matrixSpectralNorm2_of_entrywise_le`,
  `Papers.arxiv_2101_03727.matrixSpectralNorm2_eq_sqrt_half_trace_add`,
  `Papers.arxiv_2101_03727.one_le_matrixSpectralNorm2_nakaoMatrix`.
* **Sharp repaired Nakao operator inverse-norm theorems**:
  `Papers.arxiv_2101_03727.nakaoGalerkinOp`,
  `Papers.arxiv_2101_03727.innerDualEmbed`,
  `Papers.arxiv_2101_03727.viscosityDualEquiv`,
  `Papers.arxiv_2101_03727.nakao_block_inverse_norm_bound`,
  `Papers.arxiv_2101_03727.nakao_inverse_norm_of_x_factorization`,
  `Papers.arxiv_2101_03727.nakao_inverse_norm_of_viscosity`.
* **Hilbert witnesses & source-errata counterexamples**:
  `Papers.arxiv_2101_03727.exists_repaired_nakao_viscosity_witness`,
  `Papers.arxiv_2101_03727.exists_nakao_unscaled_viscosity_counterexample`,
  `Papers.arxiv_2101_03727.exists_nakao_dual_norm_hypothesis_counterexample`.

## Source correspondence

Read against `manuscript.tex` (`arXiv:2101.03727v2`), Section 2.1
(lines 243–288):
* Equation (4) (lines 252–255) and Theorem 3
  (lines 261–288): `nakaoKappa`, `nakaoMatrix`, `matrixSpectralNorm2`,
  `matrixSpectralNorm2_eq_sqrt_half_trace_add`, `nakao_block_inverse_norm_bound`,
  `nakao_inverse_norm_of_x_factorization`, `nakao_inverse_norm_of_viscosity`.

## Formalization Notes

In `arXiv:2101.03727v2`, Section 2.1, Theorem 3 (lines 261–288) contains two
statement discrepancies relative to the cited formulation of Nakao, Hashimoto, and Watanabe (2005)
and Takayasu, Liu, and Oishi (2013):

1. **Missing $\|\mathcal{A}^{-1}\|_{V^\ast, V}$ factor on line 276**: The $2 \times 2$ spectral
   norm $\|R\|_2$ bounds $\|(I - \mathcal{A}^{-1} \mathcal{N}'[\hat{u}])^{-1}\|_{L(V, V)}$, whereas
   $\mathcal{F}'[\hat{u}] = \mathcal{A}(I - \mathcal{A}^{-1} \mathcal{N}'[\hat{u}])$ satisfies
   $\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} \le \|R\|_2 \|\mathcal{A}^{-1}\|_{V^\ast, V}$
   (equal to $\|R\|_2 / \varepsilon$ when $\langle \mathcal{A} u, v \rangle =
   \varepsilon \langle u, v \rangle_V$; Section 5, line 1013, likewise reports $K = 2.2090$ at
   $\varepsilon = 0.25$ without the $1 / \varepsilon = 4$ factor). For $0 < \varepsilon < 1$ and
   $\mathcal{N}' = 0$, the unscaled inequality $\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} \le
   \|R\|_2$ fails because $\|R\|_2 = 1 < 1 / \varepsilon = \|\mathcal{A}^{-1}\|_{V^\ast, V}$
   (`exists_nakao_unscaled_viscosity_counterexample`).
2. **Pivot $X$-norm vs. dual $V^\ast$-norm in equations (6)–(7) (lines 266–267)**: To compose the
   a priori projection estimate $\|(I - P_h)(\mathcal{A}^{-1} f)\|_V \le C_{h,\mathcal{A}}
   \|f\|_X$ (eq. (4), line 254) with $\mathcal{N}'[\hat{u}]$, the linearized nonlinearity must map
   through $L_X : V \to X$ with $X$-norm bounds $\|L_X u\|_X \le \nu_2 \|u\|_V$ and
   $\|L_X u_c\|_X \le \nu_3 \|u_c\|_V$ (as in Nakao–Hashimoto–Watanabe 2005 and
   Takayasu–Liu–Oishi 2013; whereas Section 4.2, lines 745–793, instead estimated $V^\ast$-norm
   bounds for $\nu_2$ and $\nu_3$). Assuming only the weaker $V^\ast$-norm bounds
   $\|\mathcal{N}'[\hat{u}] u\|_{V^\ast} \le \nu_2 \|u\|_V$ and
   $\|\mathcal{N}'[\hat{u}] u_c\|_{V^\ast} \le \nu_3 \|u_c\|_V$ allows $\kappa < 1$ even when
   $\mathcal{A} - \mathcal{N}'[\hat{u}]$ is non-invertible
   (`exists_nakao_dual_norm_hypothesis_counterexample`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2101_03727

/-! ### Section 1: Nakao $2 \times 2$ Matrix $R$ & Euclidean Spectral Norm $\|R\|_2$ -/

section NakaoMatrix

/-- The Nakao Schur-complement contraction scalar
$\kappa = (\tau \nu_1 \nu_2 + \nu_3) C_{h,\mathcal{A}}$. -/
def nakaoKappa (τ ν₁ ν₂ ν₃ ChA : ℝ) : ℝ :=
  (τ * ν₁ * ν₂ + ν₃) * ChA

/-- Defining formula for `nakaoKappa`. -/
theorem nakaoKappa_def (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoKappa τ ν₁ ν₂ ν₃ ChA = (τ * ν₁ * ν₂ + ν₃) * ChA := by
  unfold nakaoKappa; rfl

@[simp, grind =]
theorem nakaoKappa_zero_right (τ ν₁ ν₂ ν₃ : ℝ) :
    nakaoKappa τ ν₁ ν₂ ν₃ 0 = 0 := by
  simp [nakaoKappa_def]

@[simp, grind =]
theorem nakaoKappa_zero_perturbation (τ ChA : ℝ) :
    nakaoKappa τ 0 0 0 ChA = 0 := by
  simp [nakaoKappa_def]

/-- Nonnegativity of `nakaoKappa` for nonnegative parameters. -/
theorem nakaoKappa_nonneg {τ ν₁ ν₂ ν₃ ChA : ℝ} (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hν₃ : 0 ≤ ν₃) (hChA : 0 ≤ ChA) :
    0 ≤ nakaoKappa τ ν₁ ν₂ ν₃ ChA := by
  rw [nakaoKappa_def]
  positivity

/-- The $2 \times 2$ Nakao block majorant matrix
$R = (1 - \kappa)^{-1} \begin{pmatrix} \tau(1 - \kappa + \tau \nu_1 \nu_2 C_{h,\mathcal{A}}) &
\tau \nu_1 \\ \tau \nu_2 C_{h,\mathcal{A}} & 1 \end{pmatrix}$ with
$\kappa = \mathrm{nakaoKappa}\ \tau\ \nu_1\ \nu_2\ \nu_3\ C_{h,\mathcal{A}}$. -/
noncomputable def nakaoMatrix (τ ν₁ ν₂ ν₃ ChA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let κ := nakaoKappa τ ν₁ ν₂ ν₃ ChA
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (1 - κ)⁻¹ * (τ * (1 - κ + τ * ν₁ * ν₂ * ChA))
      else (1 - κ)⁻¹ * (τ * ν₁)
    else
      if j = 0 then (1 - κ)⁻¹ * (τ * ν₂ * ChA)
      else (1 - κ)⁻¹

/-- Defining formula for `nakaoMatrix`. -/
theorem nakaoMatrix_def (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoMatrix τ ν₁ ν₂ ν₃ ChA =
      let κ := nakaoKappa τ ν₁ ν₂ ν₃ ChA
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (1 - κ)⁻¹ * (τ * (1 - κ + τ * ν₁ * ν₂ * ChA))
          else (1 - κ)⁻¹ * (τ * ν₁)
        else
          if j = 0 then (1 - κ)⁻¹ * (τ * ν₂ * ChA)
          else (1 - κ)⁻¹ := by
  unfold nakaoMatrix; rfl

@[simp, grind =]
theorem nakaoMatrix_apply_zero_zero (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoMatrix τ ν₁ ν₂ ν₃ ChA 0 0 =
      (1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA)⁻¹ *
        (τ * (1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA + τ * ν₁ * ν₂ * ChA)) := by
  unfold nakaoMatrix; rfl

@[simp, grind =]
theorem nakaoMatrix_apply_zero_one (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoMatrix τ ν₁ ν₂ ν₃ ChA 0 1 =
      (1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA)⁻¹ * (τ * ν₁) := by
  unfold nakaoMatrix; rfl

@[simp, grind =]
theorem nakaoMatrix_apply_one_zero (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoMatrix τ ν₁ ν₂ ν₃ ChA 1 0 =
      (1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA)⁻¹ * (τ * ν₂ * ChA) := by
  unfold nakaoMatrix; rfl

@[simp, grind =]
theorem nakaoMatrix_apply_one_one (τ ν₁ ν₂ ν₃ ChA : ℝ) :
    nakaoMatrix τ ν₁ ν₂ ν₃ ChA 1 1 =
      (1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA)⁻¹ := by
  unfold nakaoMatrix; rfl

/-- At unit Galerkin inverse bound $\tau = 1$ and zero coupling $\nu_1 = \nu_2 = \nu_3 = 0$, the
Nakao matrix reduces to the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem nakaoMatrix_zero_perturbation (ChA : ℝ) :
    nakaoMatrix 1 0 0 0 ChA = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `nakaoMatrix τ ν₁ ν₂ ν₃ ChA` is nonnegative when
$\tau, \nu_1, \nu_2, C_{h,\mathcal{A}} \ge 0$ and $\kappa < 1$. -/
theorem nakaoMatrix_entry_nonneg {τ ν₁ ν₂ ν₃ ChA : ℝ} (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁)
    (hν₂ : 0 ≤ ν₂) (hChA : 0 ≤ ChA) (hκ : nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1)
    (i j : Fin 2) :
    0 ≤ nakaoMatrix τ ν₁ ν₂ ν₃ ChA i j := by
  have hpos : 0 < 1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA := sub_pos.mpr hκ
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    nakaoMatrix_apply_zero_zero, nakaoMatrix_apply_zero_one, nakaoMatrix_apply_one_zero,
    nakaoMatrix_apply_one_one] <;> positivity

/-- The Euclidean spectral norm $\|M\|_2$ of a $2 \times 2$ real matrix, defined as the operator
norm of its induced continuous linear map on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def matrixSpectralNorm2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- Defining formula for `matrixSpectralNorm2`. -/
theorem matrixSpectralNorm2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixSpectralNorm2 M = ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ := by
  unfold matrixSpectralNorm2; rfl

/-- Nonnegativity $0 \le \|M\|_2$ of the $2 \times 2$ spectral norm. -/
theorem matrixSpectralNorm2_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ matrixSpectralNorm2 M :=
  norm_nonneg _

@[simp, grind =]
theorem matrixSpectralNorm2_zero :
    matrixSpectralNorm2 0 = 0 := by
  simp [matrixSpectralNorm2_def]

/-- The spectral norm of the $2 \times 2$ identity matrix equals $1$. -/
@[simp, grind =]
theorem matrixSpectralNorm2_one :
    matrixSpectralNorm2 1 = 1 := by
  have hid : (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    simp [Matrix.toEuclideanLin]
  rw [matrixSpectralNorm2_def, hid]
  exact ContinuousLinearMap.norm_id

private lemma euclideanSpace_fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclideanSpace_fin2_norm_eq_sqrt (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), euclideanSpace_fin2_norm_sq]

private lemma toEuclideanLin_fin2_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((Matrix.toEuclideanLin M).toContinuousLinearMap v).ofLp 0 =
      M 0 0 * v.ofLp 0 + M 0 1 * v.ofLp 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_fin2_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ((Matrix.toEuclideanLin M).toContinuousLinearMap v).ofLp 1 =
      M 1 0 * v.ofLp 0 + M 1 1 * v.ofLp 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Monotone entrywise Euclidean norm bound**: if $M$ has nonnegative entries and
$0 \le y_i \le (M x)_i$ for $i \in \{0, 1\}$ with $x_0, x_1 \ge 0$, then
$\sqrt{y_0^2 + y_1^2} \le \|M\|_2 \sqrt{x_0^2 + x_1^2}$. -/
theorem euclidNorm2_le_matrixSpectralNorm2_of_entrywise_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ x₁ y₀ y₁ : ℝ} (hM : ∀ i j, 0 ≤ M i j) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (h₀ : y₀ ≤ M 0 0 * x₀ + M 0 1 * x₁)
    (h₁ : y₁ ≤ M 1 0 * x₀ + M 1 1 * x₁) :
    Real.sqrt (y₀ ^ 2 + y₁ ^ 2) ≤ matrixSpectralNorm2 M * Real.sqrt (x₀ ^ 2 + x₁ ^ 2) := by
  let L := (Matrix.toEuclideanLin M).toContinuousLinearMap
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
  have hx_norm : ‖x‖ = Real.sqrt (x₀ ^ 2 + x₁ ^ 2) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [x, Real.norm_of_nonneg hx₀, Real.norm_of_nonneg hx₁]
  have hz₀_nonneg : 0 ≤ M 0 0 * x₀ + M 0 1 * x₁ :=
    add_nonneg (mul_nonneg (hM 0 0) hx₀) (mul_nonneg (hM 0 1) hx₁)
  have hz₁_nonneg : 0 ≤ M 1 0 * x₀ + M 1 1 * x₁ :=
    add_nonneg (mul_nonneg (hM 1 0) hx₀) (mul_nonneg (hM 1 1) hx₁)
  have hsq₀ : y₀ ^ 2 ≤ ‖(L x).ofLp 0‖ ^ 2 := by
    rw [toEuclideanLin_fin2_apply_zero]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_of_nonneg hz₀_nonneg]
    exact pow_le_pow_left₀ hy₀ h₀ 2
  have hsq₁ : y₁ ^ 2 ≤ ‖(L x).ofLp 1‖ ^ 2 := by
    rw [toEuclideanLin_fin2_apply_one]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_of_nonneg hz₁_nonneg]
    exact pow_le_pow_left₀ hy₁ h₁ 2
  calc Real.sqrt (y₀ ^ 2 + y₁ ^ 2)
      ≤ Real.sqrt (‖(L x).ofLp 0‖ ^ 2 + ‖(L x).ofLp 1‖ ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add hsq₀ hsq₁)
    _ = ‖L x‖ := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ = matrixSpectralNorm2 M * Real.sqrt (x₀ ^ 2 + x₁ ^ 2) := by
        rw [matrixSpectralNorm2_def, hx_norm]

/-- **Closed-form $2 \times 2$ spectral norm formula**: for every $M \in \mathbb{R}^{2 \times 2}$,
$\|M\|_2 = \sqrt{\frac{\|M\|_F^2 + \sqrt{\|M\|_F^4 - 4 \det(M)^2}}{2}}$, where
$\|M\|_F^2 = M_{00}^2 + M_{01}^2 + M_{10}^2 + M_{11}^2$ and
$\det(M) = M_{00} M_{11} - M_{01} M_{10}$. -/
theorem matrixSpectralNorm2_eq_sqrt_half_trace_add (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixSpectralNorm2 M =
      Real.sqrt (((M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) +
        Real.sqrt ((M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) ^ 2 -
          4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2)) / 2) := by
  let L := (Matrix.toEuclideanLin M).toContinuousLinearMap
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  set p := a ^ 2 + c ^ 2
  set q := a * b + c * d
  set r := b ^ 2 + d ^ 2
  set disc := (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 - 4 * (a * d - b * c) ^ 2
  have hdisc_eq : disc = (p - r) ^ 2 + 4 * q ^ 2 := by
    dsimp [disc, p, q, r]
    ring
  have hdisc_nonneg : 0 ≤ disc := by
    rw [hdisc_eq]
    positivity
  set s := Real.sqrt disc
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg disc
  have hs_sq : s ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc_nonneg, hdisc_eq]
  set lam := ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + s) / 2
  have hlam_eq : lam = (p + r + s) / 2 := by
    dsimp [lam, p, r]
    ring
  have hlam_nonneg : 0 ≤ lam := by
    dsimp [lam]
    positivity
  set u := s - (p - r)
  set w := s + (p - r)
  have hpr_le_s : |p - r| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    dsimp [s]
    rw [hdisc_eq]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    linarith [(abs_le.mp hpr_le_s).2]
  have hw_nonneg : 0 ≤ w := by
    dsimp [w]
    linarith [(abs_le.mp hpr_le_s).1]
  have huw : u * w = 4 * q ^ 2 := by
    have hmul : u * w = s ^ 2 - (p - r) ^ 2 := by dsimp [u, w]; ring
    linarith [hmul, hs_sq]
  have hLx_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖L x‖ ^ 2 = p * (x.ofLp 0) ^ 2 + 2 * q * (x.ofLp 0) * (x.ofLp 1) + r * (x.ofLp 1) ^ 2 := by
    intro x
    rw [euclideanSpace_fin2_norm_sq, toEuclideanLin_fin2_apply_zero, toEuclideanLin_fin2_apply_one]
    dsimp [p, q, r, a, b, c, d]
    ring
  have hdiff : ∀ x₀ x₁ : ℝ,
      2 * (lam * (x₀ ^ 2 + x₁ ^ 2) - (p * x₀ ^ 2 + 2 * q * x₀ * x₁ + r * x₁ ^ 2)) =
        u * x₀ ^ 2 - 4 * q * x₀ * x₁ + w * x₁ ^ 2 := by
    intro x₀ x₁
    rw [hlam_eq]
    dsimp [u, w]
    ring
  rw [matrixSpectralNorm2_def]
  refine le_antisymm ?_ ?_
  · refine L.opNorm_le_bound (Real.sqrt_nonneg lam) fun x ↦ ?_
    have hquad_nonneg :
        0 ≤ u * (x.ofLp 0) ^ 2 - 4 * q * (x.ofLp 0) * (x.ofLp 1) + w * (x.ofLp 1) ^ 2 := by
      rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
      · have hq0 : q = 0 := by nlinarith [huw, hu0]
        rw [← hu0, hq0]
        nlinarith [hw_nonneg, sq_nonneg (x.ofLp 1)]
      · have hsq : u * (u * (x.ofLp 0) ^ 2 - 4 * q * (x.ofLp 0) * (x.ofLp 1) +
            w * (x.ofLp 1) ^ 2) =
            (u * (x.ofLp 0) - 2 * q * (x.ofLp 1)) ^ 2 + (u * w - 4 * q ^ 2) * (x.ofLp 1) ^ 2 := by
          ring
        have hmul_nonneg : 0 ≤ u * (u * (x.ofLp 0) ^ 2 - 4 * q * (x.ofLp 0) * (x.ofLp 1) +
            w * (x.ofLp 1) ^ 2) := by
          rw [hsq, huw, sub_self, zero_mul, add_zero]
          exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hmul_nonneg hu_pos
    have hle_sq : ‖L x‖ ^ 2 ≤ (Real.sqrt lam * ‖x‖) ^ 2 := by
      rw [hLx_sq, mul_pow, Real.sq_sqrt hlam_nonneg, euclideanSpace_fin2_norm_sq]
      linarith [hdiff (x.ofLp 0) (x.ofLp 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle_sq
  · suffices hex : ∃ x₀ x₁ : ℝ, 0 < x₀ ^ 2 + x₁ ^ 2 ∧
        u * x₀ ^ 2 - 4 * q * x₀ * x₁ + w * x₁ ^ 2 = 0 by
      rcases hex with ⟨x₀, x₁, hpos, hzero⟩
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
      have hx_sq : ‖x‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
        rw [euclideanSpace_fin2_norm_sq]
        simp [x]
      have hx_pos : 0 < ‖x‖ := by
        by_contra! hc
        have h0 : ‖x‖ = 0 := le_antisymm hc (norm_nonneg x)
        linarith [hx_sq, show ‖x‖ ^ 2 = 0 by simp [h0]]
      have hLx_eq : ‖L x‖ ^ 2 = (Real.sqrt lam * ‖x‖) ^ 2 := by
        rw [hLx_sq, mul_pow, Real.sq_sqrt hlam_nonneg, hx_sq]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [hdiff x₀ x₁, hzero]
      have hnorm_eq : Real.sqrt lam * ‖x‖ = ‖L x‖ :=
        ((sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hLx_eq.symm)
      exact le_of_mul_le_mul_right (hnorm_eq.trans_le (L.le_opNorm x)) hx_pos
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · have hpr0 : p - r = 0 := by nlinarith [hs_sq, hs0, sq_nonneg q]
      have hq0 : q = 0 := by nlinarith [hs_sq, hs0, sq_nonneg (p - r)]
      have hu0 : u = 0 := by dsimp [u]; linarith
      refine ⟨1, 0, by positivity, ?_⟩
      rw [hu0, hq0]
      ring
    · have huw_sum : u + w = 2 * s := by dsimp [u, w]; ring
      rcases lt_or_eq_of_le hu_nonneg with hu_pos | hu0
      · refine ⟨2 * q, u, by nlinarith [sq_nonneg q], ?_⟩
        calc u * (2 * q) ^ 2 - 4 * q * (2 * q) * u + w * u ^ 2
            = u * (u * w - 4 * q ^ 2) := by ring
          _ = 0 := by rw [huw, sub_self, mul_zero]
      · have hw_pos : 0 < w := by linarith
        refine ⟨w, 2 * q, by nlinarith [sq_nonneg q], ?_⟩
        calc u * w ^ 2 - 4 * q * w * (2 * q) + w * (2 * q) ^ 2
            = w * (u * w - 4 * q ^ 2) := by ring
          _ = 0 := by rw [huw, sub_self, mul_zero]

end NakaoMatrix

/-- Whenever $\tau, \nu_1, \nu_2, \nu_3, C_{h,\mathcal{A}} \ge 0$ and $\kappa < 1$, the Nakao
majorant matrix spectral norm satisfies $1 \le \|R\|_2$ (since $(R e_1)_1 = (1 - \kappa)^{-1}
\ge 1$). -/
theorem one_le_matrixSpectralNorm2_nakaoMatrix {τ ν₁ ν₂ ν₃ ChA : ℝ}
    (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) (hChA : 0 ≤ ChA)
    (hκ : nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1) :
    1 ≤ matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) := by
  let R := nakaoMatrix τ ν₁ ν₂ ν₃ ChA
  have hR11 : 1 ≤ R 1 1 := by
    dsimp only [R]
    rw [nakaoMatrix_apply_one_one]
    have hκ_nonneg : 0 ≤ nakaoKappa τ ν₁ ν₂ ν₃ ChA :=
      nakaoKappa_nonneg hτ hν₁ hν₂ hν₃ hChA
    have h1sub_pos : 0 < 1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA := sub_pos.mpr hκ
    have h1sub_le : 1 - nakaoKappa τ ν₁ ν₂ ν₃ ChA ≤ 1 := by linarith
    exact (one_le_inv₀ h1sub_pos).mpr h1sub_le
  have h01 := euclidNorm2_le_matrixSpectralNorm2_of_entrywise_le
    (nakaoMatrix_entry_nonneg hτ hν₁ hν₂ hChA hκ)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    (by
      have hR01 := nakaoMatrix_entry_nonneg hτ hν₁ hν₂ hChA hκ 0 1
      linarith)
    (by
      have hR11_nonneg : 0 ≤ R 1 1 := le_trans (by norm_num) hR11
      linarith)
  simpa using h01

/-! ### Section 2: Sharp Repaired Nakao Operator Inverse-Norm Theorems -/

section NakaoOperators

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The finite-dimensional / subspace Galerkin operator
$T = P_h (I - K_{\mathrm{Op}})|_{V_h} : V_h \to_L V_h$ associated with $V_h \subseteq V$ and
$K_{\mathrm{Op}} : V \to_L V$. -/
noncomputable def nakaoGalerkinOp (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (KOp : V →L[ℝ] V) : Vh →L[ℝ] Vh :=
  Vh.orthogonalProjectionOnto.comp ((ContinuousLinearMap.id ℝ V - KOp).comp Vh.subtypeL)

/-- Defining formula for `nakaoGalerkinOp`. -/
theorem nakaoGalerkinOp_def (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (KOp : V →L[ℝ] V) :
    nakaoGalerkinOp Vh KOp =
      Vh.orthogonalProjectionOnto.comp ((ContinuousLinearMap.id ℝ V - KOp).comp Vh.subtypeL) := by
  unfold nakaoGalerkinOp; rfl

@[simp, grind =]
theorem nakaoGalerkinOp_apply (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (KOp : V →L[ℝ] V) (u_h : Vh) :
    nakaoGalerkinOp Vh KOp u_h = u_h - Vh.orthogonalProjectionOnto (KOp u_h.1) := by
  rw [nakaoGalerkinOp_def]
  simp

/-- The pivot inner-product dual embedding $\iota^\ast : X \to_L V^\ast$ sending $f \in X$ and
$v \in V$ to $\langle f, \iota v \rangle_X$. -/
noncomputable def innerDualEmbed (ι : V →L[ℝ] X) : X →L[ℝ] StrongDual ℝ V :=
  ((ContinuousLinearMap.compL ℝ V X ℝ).flip ι).comp (innerSL ℝ)

/-- Defining formula for `innerDualEmbed`. -/
theorem innerDualEmbed_def (ι : V →L[ℝ] X) :
    innerDualEmbed ι = ((ContinuousLinearMap.compL ℝ V X ℝ).flip ι).comp (innerSL ℝ) := by
  unfold innerDualEmbed; rfl

@[simp, grind =]
theorem innerDualEmbed_apply (ι : V →L[ℝ] X) (f : X) (v : V) :
    innerDualEmbed ι f v = ⟪f, ι v⟫_ℝ := by
  unfold innerDualEmbed; rfl

/-- The viscosity Riesz isomorphism $\mathcal{A}_\varepsilon : V \simeq_L V^\ast$ on a real Hilbert
space $V$ for $\varepsilon > 0$, satisfying $\langle \mathcal{A}_\varepsilon u, v \rangle =
\varepsilon \langle u, v \rangle_V$. -/
noncomputable def viscosityDualEquiv [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) :
    V ≃L[ℝ] StrongDual ℝ V :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne')).trans
    (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv

/-- Defining formula for `viscosityDualEquiv`. -/
theorem viscosityDualEquiv_def [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) :
    viscosityDualEquiv (V := V) hε =
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne')).trans
        (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv := by
  unfold viscosityDualEquiv; rfl

@[simp, grind =]
theorem viscosityDualEquiv_apply [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) (u v : V) :
    viscosityDualEquiv hε u v = ε * ⟪u, v⟫_ℝ := by
  rw [viscosityDualEquiv_def]
  simp [ContinuousLinearEquiv.smulLeft]

/-- Inverse-norm bound $\|\mathcal{A}_\varepsilon^{-1}\|_{V^\ast, V} \le 1 / \varepsilon$ for any
continuous linear equivalence $\mathcal{A} : V \simeq_L V^\ast$ satisfying
$\langle \mathcal{A} u, v \rangle = \varepsilon \langle u, v \rangle_V$ with $\varepsilon > 0$. -/
theorem norm_symm_le_one_div_of_apply_eq_mul_inner {ε : ℝ} (hε : 0 < ε)
    (𝒜 : V ≃L[ℝ] StrongDual ℝ V) (h𝒜 : ∀ u v : V, 𝒜 u v = ε * ⟪u, v⟫_ℝ) :
    ‖(𝒜.symm : StrongDual ℝ V →L[ℝ] V)‖ ≤ 1 / ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  set u := 𝒜.symm φ
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · change ‖u‖ ≤ 1 / ε * ‖φ‖
    rw [← hu0]
    positivity
  · have hpair : ε * ‖u‖ ^ 2 ≤ ‖φ‖ * ‖u‖ := by
      calc ε * ‖u‖ ^ 2 = ε * ⟪u, u⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
        _ = 𝒜 u u := (h𝒜 u u).symm
        _ = φ u := by simp [u]
        _ ≤ ‖φ u‖ := le_abs_self (φ u)
        _ ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
    have hmul : ε * ‖u‖ ≤ ‖φ‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hpair) hu_pos
    rw [one_div_mul_eq_div, le_div_iff₀ hε, mul_comm]
    exact hmul

/-- Specialization of `norm_symm_le_one_div_of_apply_eq_mul_inner` to `viscosityDualEquiv`. -/
theorem norm_viscosityDualEquiv_symm_le [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) :
    ‖((viscosityDualEquiv (V := V) hε).symm : StrongDual ℝ V →L[ℝ] V)‖ ≤ 1 / ε :=
  norm_symm_le_one_div_of_apply_eq_mul_inner hε (viscosityDualEquiv (V := V) hε)
    (viscosityDualEquiv_apply (V := V) hε)

end NakaoOperators

section OrthogonalHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma orthogonal_decomp_add (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection] (u : V) :
    (Vh.orthogonalProjectionOnto u : V) + (Vhᗮ.orthogonalProjectionOnto u : V) = u := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonal_val]
  abel

private lemma orthogonal_eq_zero_iff (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection] (u : V) :
    u = 0 ↔ Vh.orthogonalProjectionOnto u = 0 ∧ Vhᗮ.orthogonalProjectionOnto u = 0 := by
  refine ⟨fun hu ↦ by simp [hu], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← orthogonal_decomp_add Vh u, h₁, h₂]
  simp

private lemma orthogonal_pythagoras_sqrt (Vh : Submodule ℝ V)
    (u_h : Vh) (u_c : Vhᗮ) :
    ‖(u_h : V) + (u_c : V)‖ = Real.sqrt (‖u_h‖ ^ 2 + ‖u_c‖ ^ 2) := by
  have horth : ⟪(u_h : V), (u_c : V)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal u_h.2 u_c.2
  have hsq : ‖(u_h : V) + (u_c : V)‖ ^ 2 = ‖u_h‖ ^ 2 + ‖u_c‖ ^ 2 := by
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    rfl
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma orthogonal_norm_eq_sqrt (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection] (g : V) :
    ‖g‖ = Real.sqrt (‖Vh.orthogonalProjectionOnto g‖ ^ 2 +
      ‖Vhᗮ.orthogonalProjectionOnto g‖ ^ 2) := by
  conv_lhs => rw [← orthogonal_decomp_add Vh g]
  exact orthogonal_pythagoras_sqrt Vh (Vh.orthogonalProjectionOnto g)
    (Vhᗮ.orthogonalProjectionOnto g)

private lemma orthogonalProjectionOnto_orthogonal_coe (Vh : Submodule ℝ V)
    [Vh.HasOrthogonalProjection] (u_h : Vh) :
    Vhᗮ.orthogonalProjectionOnto (u_h : V) = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (Vh.le_orthogonal_orthogonal u_h.2)

private lemma starProjection_inner_symm (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (x y : V) :
    ⟪x, Vh.starProjection y⟫_ℝ = ⟪Vh.starProjection x, y⟫_ℝ := by
  have h1 := Vh.starProjection_inner_eq_zero x (Vh.starProjection y)
    (Vh.starProjection_apply_mem y)
  have h2 := Vh.starProjection_inner_eq_zero y (Vh.starProjection x)
    (Vh.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  calc ⟪x, Vh.starProjection y⟫_ℝ
      = ⟪Vh.starProjection x, Vh.starProjection y⟫_ℝ := h1
    _ = ⟪Vh.starProjection y, Vh.starProjection x⟫_ℝ := real_inner_comm _ _
    _ = ⟪y, Vh.starProjection x⟫_ℝ := h2.symm
    _ = ⟪Vh.starProjection x, y⟫_ℝ := real_inner_comm _ _

end OrthogonalHelpers

section NakaoMainTheorems

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Nakao Block Operator Inverse-Norm Theorem (Form A)**: for $K_{\mathrm{Op}} : V \to_L V$ on a
real Hilbert space $V$ and a subspace $V_h \subseteq V$ admitting an orthogonal projection, suppose
$T = P_h (I - K_{\mathrm{Op}})|_{V_h}$ is invertible with $\|T^{-1}\| \le \tau$, the off-diagonal
and orthogonal block bounds $\|P_h K_{\mathrm{Op}} u_c\| \le \nu_1 \|u_c\|$,
$\|P_\perp K_{\mathrm{Op}} u_h\| \le \nu_2 C_{h,\mathcal{A}} \|u_h\|$, and
$\|P_\perp K_{\mathrm{Op}} u_c\| \le \nu_3 C_{h,\mathcal{A}} \|u_c\|$ hold on $V_h \oplus
V_h^\perp$, and $\kappa = (\tau \nu_1 \nu_2 + \nu_3) C_{h,\mathcal{A}} < 1$. Then
$I - K_{\mathrm{Op}}$ is invertible on $V$ (via Banach contraction of the Schur-complement affine
map on $V_h^\perp$) and $\|(I - K_{\mathrm{Op}})^{-1}\|_{L(V, V)} \le \|R\|_2$. -/
theorem nakao_block_inverse_norm_bound (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (KOp : V →L[ℝ] V) {τ ν₁ ν₂ ν₃ ChA : ℝ}
    (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) (hChA : 0 ≤ ChA)
    (hTInv : (nakaoGalerkinOp Vh KOp).IsInvertible)
    (hTNorm : ‖(nakaoGalerkinOp Vh KOp).inverse‖ ≤ τ)
    (hBnd₁ : ∀ u_c : Vhᗮ, ‖Vh.orthogonalProjectionOnto (KOp u_c.1)‖ ≤ ν₁ * ‖u_c‖)
    (hBnd₂ : ∀ u_h : Vh, ‖Vhᗮ.orthogonalProjectionOnto (KOp u_h.1)‖ ≤ ν₂ * ChA * ‖u_h‖)
    (hBnd₃ : ∀ u_c : Vhᗮ, ‖Vhᗮ.orthogonalProjectionOnto (KOp u_c.1)‖ ≤ ν₃ * ChA * ‖u_c‖)
    (hκ : nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1) :
    (ContinuousLinearMap.id ℝ V - KOp).IsInvertible ∧
      ‖(ContinuousLinearMap.id ℝ V - KOp).inverse‖ ≤
        matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) := by
  let Ph : V →L[ℝ] Vh := Vh.orthogonalProjectionOnto
  let Pc : V →L[ℝ] Vhᗮ := Vhᗮ.orthogonalProjectionOnto
  let A : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - KOp
  let T : Vh →L[ℝ] Vh := nakaoGalerkinOp Vh KOp
  let κ := nakaoKappa τ ν₁ ν₂ ν₃ ChA
  have hκ_nonneg : 0 ≤ κ := nakaoKappa_nonneg hτ hν₁ hν₂ hν₃ hChA
  let κNN : ℝ≥0 := ⟨κ, hκ_nonneg⟩
  have hκNN_lt : κNN < 1 := by exact_mod_cast hκ
  let S : Vhᗮ →L[ℝ] Vhᗮ :=
    Pc.comp (KOp.comp (Vh.subtypeL.comp (T.inverse.comp (Ph.comp (KOp.comp Vhᗮ.subtypeL))))) +
      Pc.comp (KOp.comp Vhᗮ.subtypeL)
  have hS_bound : ∀ w_c : Vhᗮ, ‖S w_c‖ ≤ κ * ‖w_c‖ := fun w_c ↦ by
    have hPhK : ‖Ph (KOp w_c.1)‖ ≤ ν₁ * ‖w_c‖ := hBnd₁ w_c
    have hTinv : ‖T.inverse (Ph (KOp w_c.1))‖ ≤ τ * (ν₁ * ‖w_c‖) :=
      (T.inverse.le_opNorm _).trans (mul_le_mul hTNorm hPhK (norm_nonneg _) hτ)
    have hTerm1 : ‖Pc (KOp (T.inverse (Ph (KOp w_c.1))).1)‖ ≤
        ν₂ * ChA * (τ * (ν₁ * ‖w_c‖)) :=
      (hBnd₂ (T.inverse (Ph (KOp w_c.1)))).trans
        (mul_le_mul_of_nonneg_left hTinv (mul_nonneg hν₂ hChA))
    have hTerm2 : ‖Pc (KOp w_c.1)‖ ≤ ν₃ * ChA * ‖w_c‖ := hBnd₃ w_c
    calc ‖S w_c‖
        ≤ ‖Pc (KOp (T.inverse (Ph (KOp w_c.1))).1)‖ + ‖Pc (KOp w_c.1)‖ := norm_add_le _ _
      _ ≤ ν₂ * ChA * (τ * (ν₁ * ‖w_c‖)) + ν₃ * ChA * ‖w_c‖ := add_le_add hTerm1 hTerm2
      _ = κ * ‖w_c‖ := by dsimp [κ]; rw [nakaoKappa_def]; ring
  let Φ : V → Vhᗮ → Vhᗮ := fun g w_c ↦
    Pc g + Pc (KOp (T.inverse (Ph g)).1) + S w_c
  have hContract : ∀ g : V, ContractingWith κNN (Φ g) := fun g ↦ by
    refine ⟨hκNN_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    have hsub : Φ g w₁ - Φ g w₂ = S (w₁ - w₂) := by
      calc Φ g w₁ - Φ g w₂ = S w₁ - S w₂ := by dsimp [Φ]; abel
        _ = S (w₁ - w₂) := (map_sub S w₁ w₂).symm
    rw [dist_eq_norm, dist_eq_norm, hsub]
    exact hS_bound (w₁ - w₂)
  let uc : V → Vhᗮ := fun g ↦ (hContract g).fixedPoint (Φ g)
  have huc_fix : ∀ g : V, Φ g (uc g) = uc g := fun g ↦ (hContract g).fixedPoint_isFixedPt
  let uh : V → Vh := fun g ↦ T.inverse (Ph g + Ph (KOp (uc g).1))
  have huh_split : ∀ g : V, uh g = T.inverse (Ph g) + T.inverse (Ph (KOp (uc g).1)) :=
    fun g ↦ map_add T.inverse _ _
  have huc_eq : ∀ g : V, uc g = Pc g + Pc (KOp (uh g).1) + Pc (KOp (uc g).1) := fun g ↦ by
    have hfix := (huc_fix g).symm
    simp only [Φ, S, add_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] at hfix
    rw [huh_split g, Submodule.coe_add, map_add KOp, map_add Pc]
    exact hfix.trans (by abel)
  have huc_add : ∀ g₁ g₂ : V, uc (g₁ + g₂) = uc g₁ + uc g₂ := fun g₁ g₂ ↦ by
    symm
    refine (hContract (g₁ + g₂)).fixedPoint_unique ?_
    change Φ (g₁ + g₂) (uc g₁ + uc g₂) = uc g₁ + uc g₂
    have h1 := huc_fix g₁
    have h2 := huc_fix g₂
    dsimp [Φ] at h1 h2 ⊢
    rw [map_add Ph, map_add T.inverse, Submodule.coe_add, map_add KOp, map_add Pc, map_add Pc,
      map_add S]
    calc Pc g₁ + Pc g₂ + (Pc (KOp ↑(T.inverse (Ph g₁))) + Pc (KOp ↑(T.inverse (Ph g₂)))) +
            (S (uc g₁) + S (uc g₂))
        = (Pc g₁ + Pc (KOp ↑(T.inverse (Ph g₁))) + S (uc g₁)) +
            (Pc g₂ + Pc (KOp ↑(T.inverse (Ph g₂))) + S (uc g₂)) := by abel
      _ = uc g₁ + uc g₂ := congrArg₂ (· + ·) h1 h2
  have huc_smul : ∀ (c : ℝ) (g : V), uc (c • g) = c • uc g := fun c g ↦ by
    symm
    refine (hContract (c • g)).fixedPoint_unique ?_
    change Φ (c • g) (c • uc g) = c • uc g
    have h1 := huc_fix g
    dsimp [Φ] at h1 ⊢
    rw [map_smul Ph, map_smul T.inverse, SetLike.val_smul, map_smul KOp, map_smul Pc, map_smul Pc,
      map_smul S, ← smul_add, ← smul_add, h1]
  let B_lin : V →ₗ[ℝ] V :=
    { toFun := fun g ↦ (uh g : V) + (uc g : V)
      map_add' := fun g₁ g₂ ↦ by
        have huh_add : uh (g₁ + g₂) = uh g₁ + uh g₂ := by
          dsimp [uh]
          rw [huc_add, Submodule.coe_add, map_add KOp, map_add Ph, map_add Ph,
            show Ph g₁ + Ph g₂ + (Ph (KOp (uc g₁).1) + Ph (KOp (uc g₂).1)) =
              (Ph g₁ + Ph (KOp (uc g₁).1)) + (Ph g₂ + Ph (KOp (uc g₂).1)) by abel,
            map_add T.inverse]
        rw [huh_add, huc_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun c g ↦ by
        have huh_smul : uh (c • g) = c • uh g := by
          dsimp [uh]
          rw [huc_smul, SetLike.val_smul, map_smul, map_smul, map_smul, ← smul_add,
            map_smul T.inverse]
        simp only [RingHom.id_apply, huh_smul, huc_smul, SetLike.val_smul, smul_add] }
  let R := nakaoMatrix τ ν₁ ν₂ ν₃ ChA
  have hB_bound : ∀ g : V, ‖B_lin g‖ ≤ matrixSpectralNorm2 R * ‖g‖ := fun g ↦ by
    set x₀ := ‖Ph g‖
    set x₁ := ‖Pc g‖
    set y₀ := ‖uh g‖
    set y₁ := ‖uc g‖
    have hy₀_step : y₀ ≤ τ * x₀ + τ * ν₁ * y₁ := by
      have hsum : ‖Ph g + Ph (KOp (uc g).1)‖ ≤ x₀ + ν₁ * y₁ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (hBnd₁ (uc g)))
      calc y₀ = ‖T.inverse (Ph g + Ph (KOp (uc g).1))‖ := rfl
        _ ≤ ‖T.inverse‖ * ‖Ph g + Ph (KOp (uc g).1)‖ := T.inverse.le_opNorm _
        _ ≤ τ * (x₀ + ν₁ * y₁) := mul_le_mul hTNorm hsum (norm_nonneg _) hτ
        _ = τ * x₀ + τ * ν₁ * y₁ := by ring
    have hy₁_raw : y₁ ≤ τ * ν₂ * ChA * x₀ + x₁ + κ * y₁ := by
      have hTgh : ‖T.inverse (Ph g)‖ ≤ τ * x₀ :=
        (T.inverse.le_opNorm _).trans (mul_le_mul_of_nonneg_right hTNorm (norm_nonneg _))
      have hKg : ‖Pc (KOp (T.inverse (Ph g)).1)‖ ≤ ν₂ * ChA * (τ * x₀) :=
        (hBnd₂ (T.inverse (Ph g))).trans
          (mul_le_mul_of_nonneg_left hTgh (mul_nonneg hν₂ hChA))
      have hfix_norm : y₁ ≤ x₁ + ‖Pc (KOp (T.inverse (Ph g)).1)‖ + ‖S (uc g)‖ := by
        dsimp only [y₁]
        conv_lhs => rw [← huc_fix g]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      calc y₁ ≤ x₁ + ν₂ * ChA * (τ * x₀) + κ * y₁ :=
            hfix_norm.trans (add_le_add (add_le_add le_rfl hKg) (hS_bound (uc g)))
        _ = τ * ν₂ * ChA * x₀ + x₁ + κ * y₁ := by ring
    have h1sub_pos : 0 < 1 - κ := sub_pos.mpr hκ
    have hy₁_le : y₁ ≤ R 1 0 * x₀ + R 1 1 * x₁ := by
      have hmul : y₁ * (1 - κ) ≤ τ * ν₂ * ChA * x₀ + x₁ := by linarith
      rw [← le_div_iff₀ h1sub_pos] at hmul
      refine hmul.trans_eq ?_
      dsimp only [R, κ]
      rw [nakaoMatrix_apply_one_zero, nakaoMatrix_apply_one_one, div_eq_inv_mul]
      ring
    have hy₀_le : y₀ ≤ R 0 0 * x₀ + R 0 1 * x₁ := by
      have hsub_le : τ * x₀ + τ * ν₁ * y₁ ≤
          τ * x₀ + τ * ν₁ * (R 1 0 * x₀ + R 1 1 * x₁) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₁_le (mul_nonneg hτ hν₁))
      refine (hy₀_step.trans hsub_le).trans_eq ?_
      have hne : 1 - κ ≠ 0 := h1sub_pos.ne'
      dsimp only [R, κ]
      rw [nakaoMatrix_apply_zero_zero, nakaoMatrix_apply_zero_one,
        nakaoMatrix_apply_one_zero, nakaoMatrix_apply_one_one]
      change τ * x₀ + τ * ν₁ * ((1 - κ)⁻¹ * (τ * ν₂ * ChA) * x₀ + (1 - κ)⁻¹ * x₁) =
        (1 - κ)⁻¹ * (τ * (1 - κ + τ * ν₁ * ν₂ * ChA)) * x₀ + (1 - κ)⁻¹ * (τ * ν₁) * x₁
      field_simp [hne]
      ring
    have heucl := euclidNorm2_le_matrixSpectralNorm2_of_entrywise_le
      (nakaoMatrix_entry_nonneg hτ hν₁ hν₂ hChA hκ)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hy₀_le hy₁_le
    rw [← orthogonal_pythagoras_sqrt Vh (uh g) (uc g), ← orthogonal_norm_eq_sqrt Vh g] at heucl
    exact heucl
  let B : V →L[ℝ] V := B_lin.mkContinuous (matrixSpectralNorm2 R) hB_bound
  have hBg : ∀ g : V, B g = (uh g : V) + (uc g : V) := fun _ ↦ rfl
  have hPh_Au : ∀ (w_h : Vh) (w_c : Vhᗮ),
      Ph (A ((w_h : V) + (w_c : V))) = T w_h - Ph (KOp w_c.1) := fun w_h w_c ↦ by
    have h1 : Ph (A w_h.1) = T w_h := rfl
    have h2 : Ph (A w_c.1) = -Ph (KOp w_c.1) := by
      dsimp [A, Ph]
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr w_c.2, zero_sub]
    rw [map_add, map_add, h1, h2, sub_eq_add_neg]
  have hPc_Au : ∀ (w_h : Vh) (w_c : Vhᗮ),
      Pc (A ((w_h : V) + (w_c : V))) = w_c - Pc (KOp w_h.1) - Pc (KOp w_c.1) := fun w_h w_c ↦ by
    have h1 : Pc (A w_h.1) = -Pc (KOp w_h.1) := by
      dsimp [A, Pc]
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
        orthogonalProjectionOnto_orthogonal_coe Vh w_h, zero_sub]
    have h2 : Pc (A w_c.1) = w_c - Pc (KOp w_c.1) := by
      dsimp [A, Pc]
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [map_add, map_add, h1, h2]
    abel
  have hAB : A.comp B = ContinuousLinearMap.id ℝ V := by
    ext g
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [← sub_eq_zero, orthogonal_eq_zero_iff Vh]
    refine ⟨?_, ?_⟩
    · rw [map_sub, hBg g]
      change Ph (A ((uh g : V) + (uc g : V))) - Ph g = 0
      rw [hPh_Au (uh g) (uc g)]
      dsimp [uh]
      rw [hTInv.self_apply_inverse]
      abel
    · rw [map_sub, hBg g]
      change Pc (A ((uh g : V) + (uc g : V))) - Pc g = 0
      rw [hPc_Au (uh g) (uc g)]
      calc uc g - Pc (KOp ↑(uh g)) - Pc (KOp ↑(uc g)) - Pc g
          = uc g - (Pc g + Pc (KOp ↑(uh g)) + Pc (KOp ↑(uc g))) := by abel
        _ = 0 := sub_eq_zero.mpr (huc_eq g)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ V := by
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    set u_h : Vh := Ph u
    set u_c : Vhᗮ := Pc u
    have hu_sum : (u_h : V) + (u_c : V) = u := orthogonal_decomp_add Vh u
    have hPh_Au_eq : Ph (A u) = T u_h - Ph (KOp u_c.1) := by
      rw [← hu_sum]
      exact hPh_Au u_h u_c
    have hPc_Au_eq : Pc (A u) = u_c - Pc (KOp u_h.1) - Pc (KOp u_c.1) := by
      rw [← hu_sum]
      exact hPc_Au u_h u_c
    have hTh : T.inverse (Ph (A u)) + T.inverse (Ph (KOp u_c.1)) = u_h := by
      rw [← map_add, hPh_Au_eq, sub_add_cancel, hTInv.inverse_apply_self]
    have huc_Au : u_c = uc (A u) := by
      refine (hContract (A u)).fixedPoint_unique ?_
      change Φ (A u) u_c = u_c
      simp only [Φ, S, add_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply]
      have hKsum : Pc (KOp (T.inverse (Ph (A u))).1) +
          Pc (KOp (T.inverse (Ph (KOp u_c.1))).1) = Pc (KOp u_h.1) := by
        rw [← map_add Pc, ← map_add KOp, ← Submodule.coe_add, hTh]
      rw [hPc_Au_eq]
      calc u_c - Pc (KOp ↑u_h) - Pc (KOp ↑u_c) + Pc (KOp ↑(T.inverse (Ph (A u)))) +
              (Pc (KOp ↑(T.inverse (Ph (KOp ↑u_c)))) + Pc (KOp ↑u_c))
          = u_c - Pc (KOp ↑u_h) +
              (Pc (KOp ↑(T.inverse (Ph (A u)))) + Pc (KOp ↑(T.inverse (Ph (KOp ↑u_c))))) := by abel
        _ = u_c := by rw [hKsum]; abel
    have huh_Au : u_h = uh (A u) := by
      dsimp [uh]
      rw [← huc_Au, hPh_Au_eq, sub_add_cancel, hTInv.inverse_apply_self]
    change (uh (A u) : V) + (uc (A u) : V) = u
    rw [← huh_Au, ← huc_Au, hu_sum]
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hAB hBA, ?_⟩
  rw [ContinuousLinearMap.inverse_eq hAB hBA]
  exact LinearMap.mkContinuous_norm_le B_lin (matrixSpectralNorm2_nonneg R) hB_bound

/-- **Sharp Repaired Nakao Inverse-Norm Theorem — $X$-Factorized Form (Form B)**: given a continuous
linear embedding $\iota : V \to_L X$ into an inner product space $X$, a linear isomorphism
$\mathcal{A} : V \simeq_L V^\ast$, and $L_X : V \to_L X$ with $\mathcal{N}' = \iota^\ast \circ_L
L_X$, suppose the a priori projection bound (eq. 4) $\|(I - P_h)(\mathcal{A}^{-1} \iota^\ast f)\|_V
\le C_{h,\mathcal{A}} \|f\|_X$, the Galerkin coupling bound (eq. 5)
$\|P_h \mathcal{A}^{-1} \mathcal{N}' u_c\|_V \le \nu_1 \|u_c\|_V$, the pivot $X$-norm bounds
(repaired eqs. 6–7) $\|L_X u\|_X \le \nu_2 \|u\|_V$ and $\|L_X u_c\|_X \le \nu_3 \|u_c\|_V$, the
finite-part invertibility $\|T^{-1}\| \le \tau$, and $\kappa < 1$ hold. Then
$\mathcal{A} - \mathcal{N}' : V \to_L V^\ast$ is invertible and
$\|(\mathcal{A} - \mathcal{N}')^{-1}\|_{V^\ast, V} \le \|R\|_2 \|\mathcal{A}^{-1}\|_{V^\ast, V}$. -/
theorem nakao_inverse_norm_of_x_factorization (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (ι : V →L[ℝ] X) (𝒜 : V ≃L[ℝ] StrongDual ℝ V) (L_X : V →L[ℝ] X)
    {τ ν₁ ν₂ ν₃ ChA : ℝ}
    (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) (hChA : 0 ≤ ChA)
    (hAPriori : ∀ f : X,
      ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ ChA * ‖f‖)
    (hν₁Bnd : ∀ u_c : Vhᗮ,
      ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤ ν₁ * ‖u_c‖)
    (hν₂Bnd : ∀ u : V, ‖L_X u‖ ≤ ν₂ * ‖u‖)
    (hν₃Bnd : ∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ ν₃ * ‖u_c‖)
    (hTInv : (nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ V →L[ℝ] V).comp ((innerDualEmbed ι).comp L_X))).IsInvertible)
    (hTNorm : ‖(nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ V →L[ℝ] V).comp ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ τ)
    (hκ : nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1) :
    ((𝒜 : V →L[ℝ] StrongDual ℝ V) - (innerDualEmbed ι).comp L_X).IsInvertible ∧
      ‖((𝒜 : V →L[ℝ] StrongDual ℝ V) - (innerDualEmbed ι).comp L_X).inverse‖ ≤
        matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) *
          ‖(𝒜.symm : StrongDual ℝ V →L[ℝ] V)‖ := by
  let 𝒩' : V →L[ℝ] StrongDual ℝ V := (innerDualEmbed ι).comp L_X
  let KOp : V →L[ℝ] V := (𝒜.symm : StrongDual ℝ V →L[ℝ] V).comp 𝒩'
  have hBnd₂ : ∀ u_h : Vh, ‖Vhᗮ.orthogonalProjectionOnto (KOp u_h.1)‖ ≤ ν₂ * ChA * ‖u_h‖ :=
    fun u_h ↦ by
      calc ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι (L_X u_h.1)))‖
          ≤ ChA * ‖L_X u_h.1‖ := hAPriori (L_X u_h.1)
        _ ≤ ChA * (ν₂ * ‖u_h.1‖) := mul_le_mul_of_nonneg_left (hν₂Bnd u_h.1) hChA
        _ = ν₂ * ChA * ‖u_h‖ := by rw [Submodule.norm_coe]; ring
  have hBnd₃ : ∀ u_c : Vhᗮ, ‖Vhᗮ.orthogonalProjectionOnto (KOp u_c.1)‖ ≤ ν₃ * ChA * ‖u_c‖ :=
    fun u_c ↦ by
      calc ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι (L_X u_c.1)))‖
          ≤ ChA * ‖L_X u_c.1‖ := hAPriori (L_X u_c.1)
        _ ≤ ChA * (ν₃ * ‖u_c‖) := mul_le_mul_of_nonneg_left (hν₃Bnd u_c) hChA
        _ = ν₃ * ChA * ‖u_c‖ := by ring
  obtain ⟨hIdInv, hIdNorm⟩ := nakao_block_inverse_norm_bound Vh KOp hτ hν₁ hν₂ hν₃ hChA
    hTInv hTNorm hν₁Bnd hBnd₂ hBnd₃ hκ
  have hFactor : (𝒜 : V →L[ℝ] StrongDual ℝ V) - 𝒩' =
      (𝒜 : V →L[ℝ] StrongDual ℝ V).comp (ContinuousLinearMap.id ℝ V - KOp) := by
    ext u v
    simp [KOp]
  rw [hFactor]
  refine ⟨ContinuousLinearMap.isInvertible_equiv_comp.mpr hIdInv, ?_⟩
  rw [ContinuousLinearMap.inverse_equiv_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hIdNorm (norm_nonneg _))

/-- **Sharp Repaired Nakao Inverse-Norm Theorem — Viscosity Specialization**: when
$\varepsilon > 0$ and $\langle \mathcal{A} u, v \rangle = \varepsilon \langle u, v \rangle_V$ for
all $u, v \in V$, the hypotheses of `nakao_inverse_norm_of_x_factorization` imply that
$\mathcal{A} - \mathcal{N}'$ is invertible and
$\|(\mathcal{A} - \mathcal{N}')^{-1}\|_{V^\ast, V} \le \|R\|_2 / \varepsilon$. -/
theorem nakao_inverse_norm_of_viscosity (Vh : Submodule ℝ V) [Vh.HasOrthogonalProjection]
    (ι : V →L[ℝ] X) (𝒜 : V ≃L[ℝ] StrongDual ℝ V) (L_X : V →L[ℝ] X)
    {ε τ ν₁ ν₂ ν₃ ChA : ℝ} (hε : 0 < ε) (h𝒜 : ∀ u v : V, 𝒜 u v = ε * ⟪u, v⟫_ℝ)
    (hτ : 0 ≤ τ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃) (hChA : 0 ≤ ChA)
    (hAPriori : ∀ f : X,
      ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ ChA * ‖f‖)
    (hν₁Bnd : ∀ u_c : Vhᗮ,
      ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤ ν₁ * ‖u_c‖)
    (hν₂Bnd : ∀ u : V, ‖L_X u‖ ≤ ν₂ * ‖u‖)
    (hν₃Bnd : ∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ ν₃ * ‖u_c‖)
    (hTInv : (nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ V →L[ℝ] V).comp ((innerDualEmbed ι).comp L_X))).IsInvertible)
    (hTNorm : ‖(nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ V →L[ℝ] V).comp ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ τ)
    (hκ : nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1) :
    ((𝒜 : V →L[ℝ] StrongDual ℝ V) - (innerDualEmbed ι).comp L_X).IsInvertible ∧
      ‖((𝒜 : V →L[ℝ] StrongDual ℝ V) - (innerDualEmbed ι).comp L_X).inverse‖ ≤
        matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) / ε := by
  obtain ⟨hInv, hNorm⟩ := nakao_inverse_norm_of_x_factorization Vh ι 𝒜 L_X hτ hν₁ hν₂ hν₃ hChA
    hAPriori hν₁Bnd hν₂Bnd hν₃Bnd hTInv hTNorm hκ
  refine ⟨hInv, ?_⟩
  calc ‖((𝒜 : V →L[ℝ] StrongDual ℝ V) - (innerDualEmbed ι).comp L_X).inverse‖
      ≤ matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) *
          ‖(𝒜.symm : StrongDual ℝ V →L[ℝ] V)‖ := hNorm
    _ ≤ matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) * (1 / ε) :=
        mul_le_mul_of_nonneg_left (norm_symm_le_one_div_of_apply_eq_mul_inner hε 𝒜 h𝒜)
          (matrixSpectralNorm2_nonneg _)
    _ = matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) / ε := mul_one_div _ _

end NakaoMainTheorems

/-! ### Section 3: Infinite-Dimensional Hilbert Witness & Errata Counterexamples -/

section WitnessesAndCounterexamples

/-- **Infinite-dimensional Hilbert-space witness for `nakao_inverse_norm_of_viscosity`**: on
$V = X = \ell^2(\mathbb{N})$ with $V_h = \mathbb{R} \cdot e_0$, viscosity $\varepsilon = 1 / 2 > 0$,
diagonal projection-damped embedding $\iota = \frac{1}{4} I + \frac{3}{4} P_h^\ast$, and a
non-self-adjoint coupling operator $L_X : V \to_L X$ with strictly positive constants
$\tau, \nu_1, \nu_2, \nu_3, C_{h,\mathcal{A}} > 0$ and $0 < \kappa < 1$, all hypotheses of
`nakao_inverse_norm_of_viscosity` hold simultaneously and yield invertibility and the sharp
$\|R\|_2 / \varepsilon$ inverse-norm bound. -/
theorem exists_repaired_nakao_viscosity_witness :
    ∃ (Vh : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (_ : Vh.HasOrthogonalProjection)
      (ι L_X : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (𝒜 : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (ε τ ν₁ ν₂ ν₃ ChA : ℝ),
      Vh ≠ ⊥ ∧ Vhᗮ ≠ ⊥ ∧ 0 < ε ∧ 0 < τ ∧ 0 < ν₁ ∧ 0 < ν₂ ∧ 0 < ν₃ ∧ 0 < ChA ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, 𝒜 u v = ε * ⟪u, v⟫_ℝ) ∧
      (∀ f : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ ChA * ‖f‖) ∧
      (∀ u_c : Vhᗮ,
        ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤
          ν₁ * ‖u_c‖) ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖L_X u‖ ≤ ν₂ * ‖u‖) ∧
      (∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ ν₃ * ‖u_c‖) ∧
      (nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
          ((innerDualEmbed ι).comp L_X))).IsInvertible ∧
      ‖(nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
          ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ τ ∧
      0 < nakaoKappa τ ν₁ ν₂ ν₃ ChA ∧ nakaoKappa τ ν₁ ν₂ ν₃ ChA < 1 ∧
      (∃ u v : lp (fun _ : ℕ ↦ ℝ) 2, ⟪L_X u, v⟫_ℝ ≠ ⟪u, L_X v⟫_ℝ) ∧
      ((𝒜 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) -
        (innerDualEmbed ι).comp L_X).IsInvertible ∧
      ‖((𝒜 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) -
        (innerDualEmbed ι).comp L_X).inverse‖ ≤
          matrixSpectralNorm2 (nakaoMatrix τ ν₁ ν₂ ν₃ ChA) / ε := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have he₁_ne : e₁ ≠ 0 := by intro h; simp [h] at he₁_norm
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 := by dsimp [e₀, e₁]; rw [lp.inner_single_left]; simp
  have he₁₀_orth : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm e₀ e₁, he₀₁_orth]
  let Vh : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := ℝ ∙ e₀
  have hVh_fin : FiniteDimensional ℝ Vh := FiniteDimensional.span_singleton ℝ e₀
  have hVh_proj : Vh.HasOrthogonalProjection := inferInstance
  have he₀_mem : e₀ ∈ Vh := Submodule.mem_span_singleton_self e₀
  have he₁_mem_orth : e₁ ∈ Vhᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he₀₁_orth
  have hVh_ne_bot : Vh ≠ ⊥ := fun h ↦ he₀_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₀_mem))
  have hVh_orth_ne_bot : Vhᗮ ≠ ⊥ := fun h ↦ he₁_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₁_mem_orth))
  let ι : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ _ + (3 / 4 : ℝ) • Vh.starProjection
  have hι_symm : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, ⟪x, ι y⟫_ℝ = ⟪ι x, y⟫_ℝ := fun x y ↦ by
    simp only [ι, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      starProjection_inner_symm Vh x y]
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  let 𝒜 : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := viscosityDualEquiv hε
  have h𝒜_symm_embed : ∀ f : lp (fun _ : ℕ ↦ ℝ) 2,
      𝒜.symm (innerDualEmbed ι f) = (2 : ℝ) • ι f := fun f ↦ by
    refine 𝒜.injective ?_; ext v; simp [𝒜, hι_symm f v]
  have hAPriori : ∀ f : lp (fun _ : ℕ ↦ ℝ) 2,
      ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ (1 / 2 : ℝ) * ‖f‖ :=
    fun f ↦ by
      rw [h𝒜_symm_embed f]
      have hproj : Vhᗮ.orthogonalProjectionOnto ((2 : ℝ) • ι f) =
          (1 / 2 : ℝ) • Vhᗮ.orthogonalProjectionOnto f := by
        have hP0 : Vhᗮ.orthogonalProjectionOnto (Vh.starProjection f) = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
            (Vh.le_orthogonal_orthogonal (Vh.starProjection_apply_mem f))
        simp only [ι, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add, map_add,
          map_smul, hP0, smul_zero, add_zero, smul_smul]
        norm_num
      rw [hproj, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Vhᗮ.norm_orthogonalProjectionOnto_apply_le f) (by positivity)
  let L_X : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (1 / 16 : ℝ) • (innerSL ℝ e₁).smulRight e₀ + (1 / 8 : ℝ) • (innerSL ℝ e₀).smulRight e₁
  have hL_nonsym : ⟪L_X e₁, e₀⟫_ℝ ≠ ⟪e₁, L_X e₀⟫_ℝ := by
    have hLe₁ : L_X e₁ = (1 / 16 : ℝ) • e₀ := by simp [L_X, he₁_norm, he₀₁_orth]
    have hLe₀ : L_X e₀ = (1 / 8 : ℝ) • e₁ := by simp [L_X, he₀_norm, he₁₀_orth]
    rw [hLe₁, hLe₀, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, he₀_norm, he₁_norm]
    norm_num
  have hι_e₀ : ι e₀ = e₀ := by
    simp only [ι, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      Vh.starProjection_eq_self_iff.mpr he₀_mem, ← add_smul]
    norm_num
  have hι_e₁ : ι e₁ = (1 / 4 : ℝ) • e₁ := by
    have hP1 : Vh.starProjection e₁ = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he₁_mem_orth, Submodule.coe_zero]
    simp [ι, hP1]
  have hν₁Bnd : ∀ u_c : Vhᗮ,
      ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤
        (1 / 8 : ℝ) * ‖u_c‖ := fun u_c ↦ by
    have hu_c_e₀ : ⟪e₀, u_c.1⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal he₀_mem u_c.2
    have hLuc : L_X u_c.1 = ((1 / 16 : ℝ) * ⟪e₁, u_c.1⟫_ℝ) • e₀ := by
      simp [L_X, hu_c_e₀, smul_smul]
    rw [ContinuousLinearMap.comp_apply, h𝒜_symm_embed (L_X u_c.1), hLuc, map_smul ι, hι_e₀,
      smul_smul]
    have hPe₀ : Vh.orthogonalProjectionOnto (((2 : ℝ) * ((1 / 16 : ℝ) * ⟪e₁, u_c.1⟫_ℝ)) • e₀) =
        ((1 / 8 : ℝ) * ⟪e₁, u_c.1⟫_ℝ) • (⟨e₀, he₀_mem⟩ : Vh) := by
      rw [map_smul, Vh.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₀, he₀_mem⟩]
      congr 1; ring
    have h18_abs : |(1 / 8 : ℝ)| = 1 / 8 := by norm_num
    rw [hPe₀, norm_smul, show ‖(⟨e₀, he₀_mem⟩ : Vh)‖ = 1 from he₀_norm, mul_one,
      Real.norm_eq_abs, abs_mul, h18_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs, he₁_norm] using norm_inner_le_norm (𝕜 := ℝ) e₁ u_c.1)
      (by positivity)
  have hν₂Bnd : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖L_X u‖ ≤ (3 / 16 : ℝ) * ‖u‖ := fun u ↦ by
    have h1 : ‖(1 / 16 : ℝ) • ((innerSL ℝ e₁) u • e₀)‖ ≤ (1 / 16 : ℝ) * ‖u‖ := by
      rw [norm_smul, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [he₁_norm] using norm_inner_le_norm (𝕜 := ℝ) e₁ u) (by positivity)
    have h2 : ‖(1 / 8 : ℝ) • ((innerSL ℝ e₀) u • e₁)‖ ≤ (1 / 8 : ℝ) * ‖u‖ := by
      rw [norm_smul, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [he₀_norm] using norm_inner_le_norm (𝕜 := ℝ) e₀ u) (by positivity)
    calc ‖L_X u‖ ≤ (1 / 16 : ℝ) * ‖u‖ + (1 / 8 : ℝ) * ‖u‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (3 / 16 : ℝ) * ‖u‖ := by ring
  have hν₃Bnd : ∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ (1 / 16 : ℝ) * ‖u_c‖ := fun u_c ↦ by
    have hu_c_e₀ : ⟪e₀, u_c.1⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal he₀_mem u_c.2
    have hLuc : L_X u_c.1 = ((1 / 16 : ℝ) * ⟪e₁, u_c.1⟫_ℝ) • e₀ := by simp [L_X, hu_c_e₀, smul_smul]
    have h116_abs : |(1 / 16 : ℝ)| = 1 / 16 := by norm_num
    rw [hLuc, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, h116_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs, he₁_norm] using norm_inner_le_norm (𝕜 := ℝ) e₁ u_c.1)
      (by positivity)
  have hGal_eq_id : nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
        ((innerDualEmbed ι).comp L_X)) = ContinuousLinearMap.id ℝ Vh := by
    refine ContinuousLinearMap.ext fun u_h ↦ ?_
    rcases Submodule.mem_span_singleton.mp u_h.2 with ⟨c, hc⟩
    have hu_h_e₁ : ⟪e₁, u_h.1⟫_ℝ = 0 := by rw [← hc, real_inner_smul_right, he₁₀_orth, mul_zero]
    have hLuh : L_X u_h.1 = ((1 / 8 : ℝ) * ⟪e₀, u_h.1⟫_ℝ) • e₁ := by simp [L_X, hu_h_e₁, smul_smul]
    have hP0 : Vh.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι (L_X u_h.1))) = 0 := by
      rw [h𝒜_symm_embed, hLuh, map_smul ι, hι_e₁, smul_smul, smul_smul, map_smul,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he₁_mem_orth, smul_zero]
    rw [nakaoGalerkinOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.comp_apply, hP0, sub_zero, ContinuousLinearMap.id_apply]
  have hTInv : (nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
        ((innerDualEmbed ι).comp L_X))).IsInvertible := by
    rw [hGal_eq_id]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Vh)
  have hTNorm : ‖(nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
        ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ 1 := by
    rw [hGal_eq_id, ContinuousLinearMap.inverse_id]; exact ContinuousLinearMap.norm_id_le
  have hκ_pos : 0 < nakaoKappa 1 (1 / 8) (3 / 16) (1 / 16) (1 / 2) := by
    rw [nakaoKappa_def]; norm_num
  have hκ_lt : nakaoKappa 1 (1 / 8) (3 / 16) (1 / 16) (1 / 2) < 1 := by
    rw [nakaoKappa_def]; norm_num
  have hpos_1 : (0 : ℝ) < 1 := by norm_num
  have hpos_ν₁ : (0 : ℝ) < 1 / 8 := by norm_num
  have hpos_ν₂ : (0 : ℝ) < 3 / 16 := by norm_num
  have hpos_ν₃ : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨hInv, hNorm⟩ := nakao_inverse_norm_of_viscosity Vh ι 𝒜 L_X hε
    (viscosityDualEquiv_apply hε) hpos_1.le hpos_ν₁.le hpos_ν₂.le hpos_ν₃.le
    hε.le hAPriori hν₁Bnd hν₂Bnd hν₃Bnd hTInv hTNorm hκ_lt
  exact ⟨Vh, hVh_proj, ι, L_X, 𝒜, 1 / 2, 1, 1 / 8, 3 / 16, 1 / 16, 1 / 2,
    hVh_ne_bot, hVh_orth_ne_bot, hε, hpos_1, hpos_ν₁, hpos_ν₂, hpos_ν₃,
    hε, viscosityDualEquiv_apply hε, hAPriori, hν₁Bnd, hν₂Bnd, hν₃Bnd,
    hTInv, hTNorm, hκ_pos, hκ_lt, ⟨e₁, e₀, hL_nonsym⟩, hInv, hNorm⟩

/-- **Hilbert-space counterexample for source erratum (1) (missing $1 / \varepsilon$ viscosity
scaling)**: on $V = X = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ with viscosity
$\varepsilon = 1 / 2$, $\mathcal{A} = \mathcal{A}_{1/2}$, and $\mathcal{N}' = 0$, all hypotheses
hold with $\tau = 1$, $\nu_1 = \nu_2 = \nu_3 = 0$, $C_{h,\mathcal{A}} = 2$, and $\kappa = 0 < 1$,
giving $\|R\|_2 = 1$, whereas $\|(\mathcal{A} - \mathcal{N}')^{-1}\|_{V^\ast, V} = 2 > \|R\|_2$. -/
theorem exists_nakao_unscaled_viscosity_counterexample :
    ∃ (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Vh.HasOrthogonalProjection)
      (ι L_X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (𝒜 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ε : ℝ),
      Vh ≠ ⊥ ∧ Vhᗮ ≠ ⊥ ∧ Function.Injective ι ∧ IsCompactOperator ι ∧
      0 < ε ∧ (∀ u v, 𝒜 u v = ε * ⟪u, v⟫_ℝ) ∧
      (∀ f, ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ 2 * ‖f‖) ∧
      (∀ u_c : Vhᗮ,
        ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤
          0 * ‖u_c‖) ∧
      (∀ u, ‖L_X u‖ ≤ 0 * ‖u‖) ∧
      (∀ u_c : Vhᗮ, ‖L_X u_c.1‖ ≤ 0 * ‖u_c‖) ∧
      (nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin 2)).comp ((innerDualEmbed ι).comp L_X))).IsInvertible ∧
      ‖(nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin 2)).comp ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ 1 ∧
      nakaoKappa 1 0 0 0 2 < 1 ∧
      matrixSpectralNorm2 (nakaoMatrix 1 0 0 0 2) = 1 ∧
      matrixSpectralNorm2 (nakaoMatrix 1 0 0 0 2) <
        ‖((𝒜 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) -
          (innerDualEmbed ι).comp L_X).inverse‖ := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  let 𝒜 : E ≃L[ℝ] StrongDual ℝ E := viscosityDualEquiv hε
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [euclideanSpace_fin2_norm_eq_sqrt]
    simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [euclideanSpace_fin2_norm_eq_sqrt]
    simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have he₁_ne : e₁ ≠ 0 := by intro h; simp [h] at he₁_norm
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁]
  let Vh : Submodule ℝ E := ℝ ∙ e₀
  have he₀_mem : e₀ ∈ Vh := Submodule.mem_span_singleton_self e₀
  have he₁_mem_orth : e₁ ∈ Vhᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he₀₁_orth
  have hVh_ne_bot : Vh ≠ ⊥ := fun h ↦ he₀_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₀_mem))
  have hVh_orth_ne_bot : Vhᗮ ≠ ⊥ := fun h ↦ he₁_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₁_mem_orth))
  let ι : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hι_inj : Function.Injective ι := Function.injective_id
  have hι_comp : IsCompactOperator ι := (isCompactOperator_id (E := E)).comp_clm ι
  let L_X : E →L[ℝ] E := 0
  have h𝒜_symm_embed : ∀ f : E, 𝒜.symm (innerDualEmbed ι f) = (2 : ℝ) • f := fun f ↦ by
    refine 𝒜.injective ?_
    ext v
    simp [𝒜, ι]
  have hAPriori : ∀ f : E,
      ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ 2 * ‖f‖ := fun f ↦ by
    rw [h𝒜_symm_embed f, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Vhᗮ.norm_orthogonalProjectionOnto_apply_le f) (by positivity)
  have hGal_eq_id : nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp ((innerDualEmbed ι).comp L_X)) =
        ContinuousLinearMap.id ℝ Vh := by
    refine ContinuousLinearMap.ext fun u_h ↦ ?_
    simp [L_X]
  have hTInv : (nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp ((innerDualEmbed ι).comp L_X))).IsInvertible := by
    rw [hGal_eq_id]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Vh)
  have hTNorm : ‖(nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp
        ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ 1 := by
    rw [hGal_eq_id, ContinuousLinearMap.inverse_id]
    exact ContinuousLinearMap.norm_id_le
  let φ₀ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E e₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, he₀_norm]
  have h𝒜_symm_φ₀ : 𝒜.symm φ₀ = (2 : ℝ) • e₀ := by
    refine 𝒜.injective ?_
    ext v
    simp [𝒜, φ₀]
  have hnorm_ge : (2 : ℝ) ≤
      ‖((𝒜 : E →L[ℝ] StrongDual ℝ E) - (innerDualEmbed ι).comp L_X).inverse‖ := by
    have hcomp0 : (innerDualEmbed ι).comp L_X = 0 := by simp [L_X]
    rw [hcomp0, sub_zero, ContinuousLinearMap.inverse_equiv]
    have hle := (𝒜.symm : StrongDual ℝ E →L[ℝ] E).le_opNorm φ₀
    rw [ContinuousLinearEquiv.coe_coe, h𝒜_symm_φ₀, norm_smul, he₀_norm, hφ₀_norm] at hle
    norm_num at hle
    exact hle
  refine ⟨Vh, inferInstance, ι, L_X, 𝒜, 1 / 2, hVh_ne_bot, hVh_orth_ne_bot, hι_inj, hι_comp,
    hε, viscosityDualEquiv_apply hε, hAPriori, fun _ ↦ by simp [L_X], fun _ ↦ by simp [L_X],
    fun _ ↦ by simp [L_X], hTInv, hTNorm, by simp,
    by rw [nakaoMatrix_zero_perturbation, matrixSpectralNorm2_one], ?_⟩
  rw [nakaoMatrix_zero_perturbation, matrixSpectralNorm2_one]
  linarith

/-- **Hilbert-space counterexample for source erratum (2) (dual $V^\ast$-norm vs. pivot $X$-norm in
equations (6)–(7))**: on $V = X = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ with
$\varepsilon = 1$ ($\mathcal{A} = \mathrm{toDual}$, so $\|\mathcal{A}^{-1}\| = 1$), compact-type
mode-damping embedding $\iota(u_0, u_1) = (u_0, \frac{1}{4} u_1)$, $V_h = \mathbb{R} \cdot e_0$,
and $L_X(u_0, u_1) = (0, 4 u_1)$ so $\mathcal{N}' = \iota^\ast \circ_L L_X$ satisfies
$\langle \mathcal{N}' u, v \rangle = u_1 v_1$:
- the a priori projection bound (eq. 4) holds with $C_{h,\mathcal{A}} = 1 / 4$,
- the Galerkin coupling bound (eq. 5) holds with $\nu_1 = 0$ and $\|T^{-1}\| \le \tau = 1$,
- the literal $V^\ast$-norm bounds $\|\mathcal{N}' u\|_{V^\ast} \le 1 \cdot \|u\|_V$ and
  $\|\mathcal{N}' u_c\|_{V^\ast} \le 1 \cdot \|u_c\|_V$ hold with $\nu_2 = \nu_3 = 1$,
- $\kappa = (1 \cdot 0 \cdot 1 + 1) \cdot (1 / 4) = 1 / 4 < 1$,
yet $\mathcal{A} - \mathcal{N}'$ vanishes on $e_1 \neq 0$ and is therefore not invertible. -/
theorem exists_nakao_dual_norm_hypothesis_counterexample :
    ∃ (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Vh.HasOrthogonalProjection)
      (ι L_X : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (𝒜 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      Vh ≠ ⊥ ∧ Vhᗮ ≠ ⊥ ∧ Function.Injective ι ∧ IsCompactOperator ι ∧
      (∀ u v, 𝒜 u v = ⟪u, v⟫_ℝ) ∧
      (∀ f, ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ (1 / 4 : ℝ) * ‖f‖) ∧
      (∀ u_c : Vhᗮ,
        ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤
          0 * ‖u_c‖) ∧
      (∀ u, ‖(innerDualEmbed ι).comp L_X u‖ ≤ 1 * ‖u‖) ∧
      (∀ u_c : Vhᗮ, ‖(innerDualEmbed ι).comp L_X u_c.1‖ ≤ 1 * ‖u_c‖) ∧
      (nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          ((innerDualEmbed ι).comp L_X))).IsInvertible ∧
      ‖(nakaoGalerkinOp Vh
        ((𝒜.symm : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ 1 ∧
      nakaoKappa 1 0 1 1 (1 / 4) < 1 ∧
      ¬ ((𝒜 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) -
          (innerDualEmbed ι).comp L_X).IsInvertible := by
  let E := EuclideanSpace ℝ (Fin 2)
  let 𝒜 : E ≃L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by rw [euclideanSpace_fin2_norm_eq_sqrt]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [euclideanSpace_fin2_norm_eq_sqrt]; simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have he₁_ne : e₁ ≠ 0 := by intro h; simp [h] at he₁_norm
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁]
  let Vh : Submodule ℝ E := ℝ ∙ e₀
  have he₀_mem : e₀ ∈ Vh := Submodule.mem_span_singleton_self e₀
  have he₁_mem_orth : e₁ ∈ Vhᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he₀₁_orth
  have hVh_ne_bot : Vh ≠ ⊥ := fun h ↦ he₀_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₀_mem))
  have hVh_orth_ne_bot : Vhᗮ ≠ ⊥ := fun h ↦ he₁_ne ((Submodule.mem_bot ℝ).mp (h ▸ he₁_mem_orth))
  let ι : E →L[ℝ] E := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E + (3 / 4 : ℝ) • Vh.starProjection
  have hι_inj : Function.Injective ι := by
    intro u v huv
    rw [← sub_eq_zero]
    set x : E := u - v
    have hx : ι x = 0 := by rw [map_sub, huv, sub_self]
    have h0 : ⟪x, ι x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    have hstar : ⟪x, Vh.starProjection x⟫_ℝ = ‖Vh.starProjection x‖ ^ 2 := by
      have hsub : x - Vh.starProjection x ∈ Vhᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have horth : ⟪x - Vh.starProjection x, Vh.starProjection x⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Vh.starProjection_apply_mem x) hsub
      rw [inner_sub_left, sub_eq_zero] at horth
      rw [horth, real_inner_self_eq_norm_sq]
    have hexp : ⟪x, ι x⟫_ℝ = (1 / 4 : ℝ) * ‖x‖ ^ 2 + (3 / 4 : ℝ) * ‖Vh.starProjection x‖ ^ 2 := by
      simp only [ι, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hstar]
    have hnorm0 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖Vh.starProjection x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hι_comp : IsCompactOperator ι := (isCompactOperator_id (E := E)).comp_clm ι
  have hι_symm : ∀ x y : E, ⟪x, ι y⟫_ℝ = ⟪ι x, y⟫_ℝ := fun x y ↦ by
    simp only [ι, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      starProjection_inner_symm Vh x y]
  have h𝒜_symm_embed : ∀ f : E, 𝒜.symm (innerDualEmbed ι f) = ι f := fun f ↦ by
    refine 𝒜.injective ?_
    ext v
    simp [𝒜, hι_symm f v]
  let L_X : E →L[ℝ] E := (4 : ℝ) • (innerSL ℝ e₁).smulRight e₁
  have hι_e₁ : ι e₁ = (1 / 4 : ℝ) • e₁ := by
    have hP1 : Vh.starProjection e₁ = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he₁_mem_orth, Submodule.coe_zero]
    simp [ι, hP1]
  have h𝒩_eq : ∀ u : E, (innerDualEmbed ι).comp L_X u = 𝒜 (⟪e₁, u⟫_ℝ • e₁) := fun u ↦ by
    ext v
    simp [𝒜, L_X, hι_symm, hι_e₁, real_inner_smul_left]
    ring
  have hAPriori : ∀ f : E,
      ‖Vhᗮ.orthogonalProjectionOnto (𝒜.symm (innerDualEmbed ι f))‖ ≤ (1 / 4 : ℝ) * ‖f‖ :=
    fun f ↦ by
      rw [h𝒜_symm_embed f]
      have hP0 : Vhᗮ.orthogonalProjectionOnto (Vh.starProjection f) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (Vh.le_orthogonal_orthogonal (Vh.starProjection_apply_mem f))
      simp only [ι, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul, hP0, smul_zero, add_zero]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Vhᗮ.norm_orthogonalProjectionOnto_apply_le f) (by positivity)
  have hν₁Bnd : ∀ u_c : Vhᗮ,
      ‖Vh.orthogonalProjectionOnto (𝒜.symm ((innerDualEmbed ι).comp L_X u_c.1))‖ ≤
        0 * ‖u_c‖ := fun u_c ↦ by
    rw [h𝒩_eq u_c.1, 𝒜.symm_apply_apply, map_smul,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he₁_mem_orth, smul_zero, norm_zero,
      zero_mul]
  have hDualBnd : ∀ u : E, ‖(innerDualEmbed ι).comp L_X u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rw [h𝒩_eq u]
    have hnorm : ‖𝒜 (⟪e₁, u⟫_ℝ • e₁)‖ = |⟪e₁, u⟫_ℝ| := by
      change ‖InnerProductSpace.toDual ℝ E (⟪e₁, u⟫_ℝ • e₁)‖ = |⟪e₁, u⟫_ℝ|
      rw [LinearIsometryEquiv.norm_map, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs]
    rw [hnorm, one_mul]
    simpa [Real.norm_eq_abs, he₁_norm] using norm_inner_le_norm (𝕜 := ℝ) e₁ u
  have hGal_eq_id : nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp ((innerDualEmbed ι).comp L_X)) =
        ContinuousLinearMap.id ℝ Vh := by
    refine ContinuousLinearMap.ext fun u_h ↦ ?_
    rw [nakaoGalerkinOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      h𝒩_eq u_h.1, 𝒜.symm_apply_apply, map_smul,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr he₁_mem_orth, smul_zero, sub_zero,
      ContinuousLinearMap.id_apply]
  have hTInv : (nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp ((innerDualEmbed ι).comp L_X))).IsInvertible := by
    rw [hGal_eq_id]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Vh)
  have hTNorm : ‖(nakaoGalerkinOp Vh
      ((𝒜.symm : StrongDual ℝ E →L[ℝ] E).comp ((innerDualEmbed ι).comp L_X))).inverse‖ ≤ 1 := by
    rw [hGal_eq_id, ContinuousLinearMap.inverse_id]
    exact ContinuousLinearMap.norm_id_le
  have hNotInv : ¬ ((𝒜 : E →L[ℝ] StrongDual ℝ E) - (innerDualEmbed ι).comp L_X).IsInvertible := by
    intro hInv
    have hker : ((𝒜 : E →L[ℝ] StrongDual ℝ E) - (innerDualEmbed ι).comp L_X) e₁ = 0 := by
      have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm]; norm_num
      rw [sub_apply, ContinuousLinearEquiv.coe_coe, h𝒩_eq e₁, he₁₁, one_smul, sub_self]
    exact he₁_ne (hInv.injective (by simpa using hker))
  have hκ_lt : nakaoKappa 1 0 1 1 (1 / 4) < 1 := by rw [nakaoKappa_def]; norm_num
  exact ⟨Vh, inferInstance, ι, L_X, 𝒜, hVh_ne_bot, hVh_orth_ne_bot, hι_inj, hι_comp,
    fun _ _ ↦ rfl, hAPriori, hν₁Bnd, hDualBnd,
    fun u_c ↦ hDualBnd u_c.1, hTInv, hTNorm, hκ_lt, hNotInv⟩

end WitnessesAndCounterexamples

end Papers.arxiv_2101_03727
