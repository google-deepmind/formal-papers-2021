module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Sembach, Jan Pablo Burgard, Volker H.
   Schulz, "A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models",
   arXiv:2104.14957 (v2), https://arxiv.org/abs/2104.14957, DOI:
   https://doi.org/10.1007/s11222-021-10071-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14957.Boundedness
public import Papers.arxiv_2104_14957.Hessian
public import Papers.arxiv_2104_14957.TCgKrylov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Discrepancy Counterexamples for `arXiv:2104.14957v2`

Provides compiling Lean 4 counterexamples on genuine canonical carriers for three statement
discrepancies in `arXiv:2104.14957v2`:

1. **Penalty Riemannian Hessian signs (`RiemSetting_GMM.tex`, eqs. (19)–(20),
   lines 350–351)**: The displayed penalty Hessian formulas carry positive signs (`+\beta/4` and
   `+K\zeta`, recorded in `paperRawRiemHessPen`) rather than negative signs (`riemHessPen`),
   which reverses the sign of the Levi-Civita covariant derivative of `riemGradPen`.
2. **Single-component unpenalized boundedness (`Appendix/Unboundedness.tex`, lines 5–23)**:
   When $K = 1$ and the augmented observations $y_i = (x_i, 1)^T$ span $\mathbb{R}^{d+1}$ (here
   $d = 1, K = 1, m = 2$ with $x_0 = (0), x_1 = (1)$), the unpenalized reformulated
   log-likelihood $\hat{\mathcal{L}}$ is bounded from above, whereas unboundedness holds for all
   $K \ge 2$ (`not_bddAbove_reformulatedLogLik_of_two_le`) and for $K \ge 1$ whenever the
   augmented observations lie in a proper subspace (`not_bddAbove_reformulatedLogLik_of_not_span`).
3. **Algorithm 1 parameter ordering for global/local convergence (`RNTR.tex`, Algorithm 1,
   lines 14, 23–34)**: Algorithm 1 permits $0 \le \omega_1 \le \omega_2 \le 1$ and
   $\rho' \in [0, 1/4)$ without requiring $\rho' < \omega_1$. On the non-degenerate manifold
   $(\mathbb{P}^2)^2 \times \mathbb{R}^1$ ($d = 1, K = 2, m = 2$), when $\omega_1 \le \rho'$, a
   non-stationary iterate with $\omega_1 \le \rho_t \le \rho'$ rejects the step while keeping
   $\Delta_{t+1} = \Delta_t$, freezing forever at a non-stationary point.

## Main declarations

- **Penalty Hessian sign counterexamples**: `erratum_penaltyHessian_matrix_ne`,
  `erratum_penaltyHessian_weight_ne`, `erratum_paperRawRiemHessPen_not_leviCivita`.
- **Single-component full-span boundedness counterexample**: `erratumFullSpanObs`,
  `erratum_bddAbove_reformulatedLogLik_one_component_fullSpan`.
- **Algorithm 1 frozen-iterate counterexample**:
  `erratum_rtr_frozen_at_nonstationary_when_omega1_le_rhoPrime`.

## Source correspondence

- `Chapters/RiemSetting_GMM.tex` (`\label{Lemma:Hess}`,
  lines 350–351): `erratum_penaltyHessian_matrix_ne`, `erratum_penaltyHessian_weight_ne`,
  `erratum_paperRawRiemHessPen_not_leviCivita`.
- `Chapters/Appendix/Unboundedness.tex` (lines 5–23):
  `erratum_bddAbove_reformulatedLogLik_one_component_fullSpan`.
- `Chapters/RNTR.tex` (`\label{alg:RTR}`, lines 14, 23–34):
  `erratum_rtr_frozen_at_nonstationary_when_omega1_le_rhoPrime`.

## Formalization notes

- All three items above are documented with mathematical explanations and sharp repaired theorems in
  `Papers/arxiv_2104_14957/README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.Operator

namespace Papers.arxiv_2104_14957

/-! ### Counterexample 1: Sign of the Penalty Riemannian Hessian -/

section PenaltyHessianSign

/-- On the genuine manifold point $d = 1, K = 2, S_0 = S_1 = I_2, \eta = 0$ with
$\Psi = I_2, \beta = 1, \zeta = 1$ and tangent direction $\xi_{S_0} = \xi_{S_1} = I_2,
\xi_\eta = (1)$, the displayed matrix penalty Hessian `paperRawRiemHessPen` differs from the
true Levi-Civita penalty Hessian `riemHessPen` (`1/2 ≠ -1/2`). -/
theorem erratum_penaltyHessian_matrix_ne :
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξη : Fin 1 → ℝ := fun _ ↦ 1
    IsReformulatedParam S ∧ IsTangentVec ξS ∧
      (paperRawRiemHessPen 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S (0 : Fin 1 → ℝ) ξS ξη).1 0 ≠
        (riemHessPen 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S (0 : Fin 1 → ℝ) ξS ξη).1 0 := by
  dsimp only
  refine ⟨fun _ ↦ Matrix.PosDef.one, fun _ ↦ Matrix.isSymm_one, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp only [paperRawRiemHessPen_def, riemHessPen_def, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.add_apply, inv_one, Matrix.one_mul,
    smul_eq_mul] at h00
  norm_num at h00

/-- Under the same genuine parameters $d = 1, K = 2, S = (I_2, I_2), \eta = 0, \zeta = 1,
\xi_\eta = (1)$, the displayed weight penalty Hessian `paperRawRiemHessPen` differs from
`riemHessPen` (`1/2 ≠ -1/2`). -/
theorem erratum_penaltyHessian_weight_ne :
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξη : Fin 1 → ℝ := fun _ ↦ 1
    (paperRawRiemHessPen 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S (0 : Fin 1 → ℝ) ξS ξη).2 0 ≠
      (riemHessPen 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S (0 : Fin 1 → ℝ) ξS ξη).2 0 := by
  dsimp only
  have hsoft0 : softmaxWeight (K := 2) (0 : Fin 1 → ℝ) 0 = 1 / 2 := by
    have hfull : ∀ k : Fin 2, fullEta (0 : Fin 1 → ℝ) k = 0 := fun k ↦ by
      simp [fullEta_def]
    simp only [softmaxWeight_def, hfull, Real.exp_zero, Fin.sum_univ_two]
    norm_num
  intro h
  simp only [paperRawRiemHessPen_def, riemHessPen_def, Nat.cast_ofNat] at h
  have h01 : (⟨(0 : Fin 1).1, Nat.lt_of_lt_pred (0 : Fin 1).2⟩ : Fin 2) = 0 := rfl
  have hsum : (∑ j : Fin 1, softmaxWeight (K := 2) (0 : Fin 1 → ℝ)
      ⟨j.1, Nat.lt_of_lt_pred j.2⟩ * 1) = 1 / 2 := by
    rw [Fin.sum_univ_one]
    change softmaxWeight (K := 2) (0 : Fin 1 → ℝ) 0 * 1 = 1 / 2
    rw [hsoft0, mul_one]
  rw [h01, hsum, hsoft0] at h
  norm_num at h

/-- Consequently, `paperRawRiemHessPen` does not equal the Levi-Civita covariant derivative of
`riemGradPen` on $\mathcal{M} = (\mathbb{P}^2)^2 \times \mathbb{R}^1$. -/
theorem erratum_paperRawRiemHessPen_not_leviCivita :
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let ξη : Fin 1 → ℝ := fun _ ↦ 1
    (paperRawRiemHessPen 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S (0 : Fin 1 → ℝ) ξS ξη).1 0 ≠
      fderiv ℝ
          (fun p : (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) × (Fin 1 → ℝ) ↦
            (riemGradPen 1 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2).1 0)
          (S, (0 : Fin 1 → ℝ)) (ξS, ξη) -
        (1 / 2 : ℝ) •
          (ξS 0 * (S 0)⁻¹ * (riemGradPen 1 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S 0).1 0 +
            (riemGradPen 1 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) S 0).1 0 * (S 0)⁻¹ * ξS 0) := by
  dsimp only
  obtain ⟨_, _, hne⟩ := erratum_penaltyHessian_matrix_ne
  obtain ⟨hLC, _⟩ := riemHessPen_eq_leviCivita (by omega : 1 ≤ 2) 1 1 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ Matrix.PosDef.one) (0 : Fin 1 → ℝ)
    (fun _ ↦ 1) (fun _ ↦ 1)
  rw [← hLC 0]
  exact hne

end PenaltyHessianSign

/-! ### Counterexample 2: Boundedness for $K = 1$ with Full-Span Augmented Observations -/

section OneComponentFullSpan

/-- Two observations $x_0 = (0), x_1 = (1) \in \mathbb{R}^1$ whose augmented vectors
$y_0 = (0, 1)^T, y_1 = (1, 1)^T$ span $\mathbb{R}^2$. -/
def erratumFullSpanObs : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | ⟨0, _⟩ => WithLp.toLp 2 (fun _ ↦ 0)
  | ⟨1, _⟩ => WithLp.toLp 2 (fun _ ↦ 1)

private def erratumGramMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (augObs (erratumFullSpanObs 0)) (augObs (erratumFullSpanObs 0)) +
    Matrix.vecMulVec (augObs (erratumFullSpanObs 1)) (augObs (erratumFullSpanObs 1))

private lemma erratumGramMatrix_apply (i j : Fin 2) :
    erratumGramMatrix i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then 1
      else 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [erratumGramMatrix, augObs_def, erratumFullSpanObs, Matrix.vecMulVec_apply, Fin.snoc];
    norm_num

private lemma posDef_erratumGramMatrix : erratumGramMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, erratumGramMatrix_apply]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, erratumGramMatrix_apply]
    norm_num
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext fun i ↦ by fin_cases i <;> simp [h])
    have hsq : 0 < (z 0 + z 1) ^ 2 + (z 1) ^ 2 := by
      rcases hne with h0 | h1
      · by_cases h1' : z 1 = 0
        · rw [h1', add_zero, zero_pow (by decide), add_zero]; exact sq_pos_of_ne_zero h0
        · have : 0 < (z 1) ^ 2 := sq_pos_of_ne_zero h1'
          linarith [sq_nonneg (z 0 + z 1)]
      · have : 0 < (z 1) ^ 2 := sq_pos_of_ne_zero h1
        linarith [sq_nonneg (z 0 + z 1)]
    linarith

private lemma det_erratumGramMatrix : erratumGramMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [erratumGramMatrix_apply]
  norm_num

private lemma quad_sum_eq_trace_erratumGramMatrix (S : Matrix (Fin 2) (Fin 2) ℝ) :
    augObs (erratumFullSpanObs 0) ⬝ᵥ (S⁻¹ *ᵥ augObs (erratumFullSpanObs 0)) +
      augObs (erratumFullSpanObs 1) ⬝ᵥ (S⁻¹ *ᵥ augObs (erratumFullSpanObs 1)) =
      (erratumGramMatrix * S⁻¹).trace := by
  have h1 : ∀ y : Fin 2 → ℝ, y ⬝ᵥ (S⁻¹ *ᵥ y) = (Matrix.vecMulVec y y * S⁻¹).trace := by
    intro y
    calc y ⬝ᵥ (S⁻¹ *ᵥ y) = (S⁻¹ *ᵥ y) ⬝ᵥ y := dotProduct_comm _ _
      _ = (Matrix.vecMulVec (S⁻¹ *ᵥ y) y).trace := (Matrix.trace_vecMulVec _ _).symm
      _ = (S⁻¹ * Matrix.vecMulVec y y).trace := by rw [Matrix.mul_vecMulVec]
      _ = (Matrix.vecMulVec y y * S⁻¹).trace := Matrix.trace_mul_comm _ _
  rw [h1, h1, erratumGramMatrix, Matrix.add_mul, Matrix.trace_add]

private lemma neg_log_sub_rpow_neg_half_le_zero {t : ℝ} (ht : 0 < t) :
    -Real.log t - t ^ (-(1 : ℝ) / 2) ≤ 0 := by
  set w : ℝ := t ^ (-(1 : ℝ) / 4)
  have hw : 0 < w := Real.rpow_pos_of_pos ht _
  have ht_eq : t = w ^ (-4 : ℝ) := by
    dsimp only [w]
    rw [← Real.rpow_mul ht.le]
    norm_num
  have hhalf_eq : t ^ (-(1 : ℝ) / 2) = w ^ 2 := by
    calc t ^ (-(1 : ℝ) / 2) = (t ^ (-(1 : ℝ) / 4)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul ht.le]; norm_num
      _ = w ^ 2 := by rw [Real.rpow_two]
  have hlog_eq : Real.log t = -4 * Real.log w := by
    conv_lhs => rw [ht_eq]
    rw [Real.log_rpow hw]
  have hlog_le : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw
  rw [hlog_eq, hhalf_eq]
  nlinarith [sq_nonneg (w - 2)]

/-- **Erratum 2 counterexample (`Appendix/Unboundedness.tex`, lines 5–23)**:
For $K = 1$, $d = 1$, $m = 2$, and full-span augmented observations $y_0 = (0, 1)^T$,
$y_1 = (1, 1)^T$, the unpenalized reformulated log-likelihood $\hat{\mathcal{L}}$ is bounded
from above on $\mathbb{P}^2 \times \mathbb{R}^0$. -/
theorem erratum_bddAbove_reformulatedLogLik_one_component_fullSpan :
    BddAbove {v : ℝ | ∃ (S : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (η : Fin 0 → ℝ),
      IsReformulatedParam S ∧ v = reformulatedLogLik erratumFullSpanObs S η} := by
  refine ⟨2 * Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) + 1, ?_⟩
  rintro v ⟨S, η, hS, rfl⟩
  have hS0 : (S 0).PosDef := hS 0
  have hsoft0 : softmaxWeight (K := 1) η 0 = 1 := by
    simpa [Fin.sum_univ_one] using
      (sum_softmaxWeight_eq_one η : ∑ j : Fin 1, softmaxWeight (K := 1) η j = 1)
  have hlik : reformulatedLogLik erratumFullSpanObs S η =
      2 * Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) - Real.log (S 0).det + 1 -
        (1 / 2 : ℝ) * (erratumGramMatrix * (S 0)⁻¹).trace := by
    simp only [reformulatedLogLik_def, compDensity_def, hsoft0, one_mul, Fin.sum_univ_two,
      Fin.sum_univ_one, qGaussian_def, Nat.cast_one]
    have hpi : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hdet : 0 < ((S 0).det) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS0.det_pos _
    rw [Real.log_mul (mul_pos hpi hdet).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hpi hdet).ne' (Real.exp_pos _).ne',
      Real.log_mul hpi.ne' hdet.ne', Real.log_exp, Real.log_exp,
      Real.log_rpow hS0.det_pos]
    have hquad := quad_sum_eq_trace_erratumGramMatrix (S 0)
    linarith
  have htr := trace_mul_inv_ge_det_rpow posDef_erratumGramMatrix hS0
  rw [det_erratumGramMatrix, one_div] at htr
  norm_num at htr
  have hinv : (S 0).det⁻¹ ^ ((1 : ℝ) / 2) = (S 0).det ^ (-(1 : ℝ) / 2) := by
    rw [Real.inv_rpow hS0.det_pos.le, ← Real.rpow_neg hS0.det_pos.le]
    norm_num
  have hbound := neg_log_sub_rpow_neg_half_le_zero hS0.det_pos
  linarith

end OneComponentFullSpan

/-! ### Counterexample 3: Algorithm 1 Frozen at Non-Stationary Point When $\omega_1 \le \rho'$ -/

section RTRThresholdOrdering

private def frzMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a, 1]

private lemma frzMat_apply (a : ℝ) (i j : Fin 2) :
    frzMat a i j = if i = j then (if i = 0 then a else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [frzMat]

private lemma frzMat_isSymm (a : ℝ) : (frzMat a).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzMat]

private lemma frzMat_posDef {a : ℝ} (ha : 0 < a) : (frzMat a).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨frzMat_isSymm a, fun v hv ↦ ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, frzMat_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, zero_mul, add_zero, one_ne_zero, one_mul, zero_add]
  rcases hne with h0 | h1
  · have : 0 < v 0 * (a * v 0) := by nlinarith [sq_pos_of_ne_zero h0]
    nlinarith [mul_self_nonneg (v 1)]
  · have : 0 < v 1 * v 1 := by nlinarith [sq_pos_of_ne_zero h1]
    nlinarith [mul_self_nonneg (v 0)]

private lemma frzMat_inv {a : ℝ} (ha : a ≠ 0) : (frzMat a)⁻¹ = frzMat a⁻¹ := by
  refine inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzMat, Matrix.mul_apply, mul_inv_cancel₀ ha]

private lemma frzMat_det (a : ℝ) : (frzMat a).det = a := by
  simp [frzMat]

private def frzTan (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![u, 0]

private lemma frzTan_apply (u : ℝ) (i j : Fin 2) :
    frzTan u i j = if i = 0 ∧ j = 0 then u else 0 := by
  fin_cases i <;> fin_cases j <;> simp [frzTan]

private lemma frzTan_isSymm (u : ℝ) : (frzTan u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzTan]

private lemma neg_frzTan (u : ℝ) : -frzTan u = frzTan (-u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzTan]

private lemma smul_frzTan (c u : ℝ) : c • frzTan u = frzTan (c * u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzTan]

private lemma exp_frzTan (u : ℝ) :
    NormedSpace.exp (frzTan u) = Matrix.diagonal ![Real.exp u, 1] := by
  rw [frzTan, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Real.exp_eq_exp_ℝ]
  · simp
  · simp
  · simp

private lemma frzMat_inv_mul_frzTan {a u : ℝ} (ha : a ≠ 0) :
    (frzMat a)⁻¹ * frzTan u = frzTan (u / a) := by
  rw [frzMat_inv ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, frzMat_apply, frzTan_apply]; field_simp [ha]

private lemma spdInner_frzMat_frzTan {a u v : ℝ} (ha : a ≠ 0) :
    spdInner (frzMat a) (frzTan u) (frzTan v) = (u * v) / a ^ 2 := by
  rw [spdInner_def, Matrix.mul_assoc ((frzMat a)⁻¹ * frzTan u), frzMat_inv_mul_frzTan ha,
    frzMat_inv_mul_frzTan ha]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, frzTan_apply]
  norm_num
  ring

private def frzPsi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1]

private lemma frzPsi_apply (i j : Fin 2) :
    frzPsi i j = if i = j then (if i = 0 then 2 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [frzPsi]

private lemma frzPsi_isSymm : frzPsi.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frzPsi]

private lemma frzPsi_posDef : frzPsi.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨frzPsi_isSymm, fun v hv ↦ ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, frzPsi_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, zero_mul, add_zero, one_ne_zero, one_mul, zero_add]
  rcases hne with h0 | h1
  · have : 0 < v 0 * (2 * v 0) := by nlinarith [sq_pos_of_ne_zero h0]
    nlinarith [mul_self_nonneg (v 1)]
  · have : 0 < v 1 * v 1 := by nlinarith [sq_pos_of_ne_zero h1]
    nlinarith [mul_self_nonneg (v 0)]

private def frzObs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]

private lemma augObs_frzObs0 : augObs (frzObs 0) = ![1, 1] := by
  ext i; fin_cases i <;> simp [augObs_def, frzObs]

private lemma augObs_frzObs1 : augObs (frzObs 1) = ![-1, 1] := by
  ext i; fin_cases i <;> simp [augObs_def, frzObs]

private lemma vecMulVec_frzObs0_apply (i j : Fin 2) :
    Matrix.vecMulVec (augObs (frzObs 0)) (augObs (frzObs 0)) i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, augObs_frzObs0]

private lemma vecMulVec_frzObs1_apply (i j : Fin 2) :
    Matrix.vecMulVec (augObs (frzObs 1)) (augObs (frzObs 1)) i j =
      if i = j then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, augObs_frzObs1]

private lemma softmaxWeight_frz_zero (j : Fin 2) :
    softmaxWeight (K := 2) (0 : Fin 1 → ℝ) j = 1 / 2 := by
  have hfull : ∀ k : Fin 2, fullEta (0 : Fin 1 → ℝ) k = 0 := fun k ↦ by simp [fullEta_def]
  simp only [softmaxWeight_def, hfull, Real.exp_zero, Fin.sum_univ_two]
  norm_num

private lemma responsibility_frzMat {a : ℝ} (ha : 0 < a) (i l : Fin 2) :
    responsibility frzObs (fun _ : Fin 2 ↦ frzMat a) (0 : Fin 1 → ℝ) i l = 1 / 2 := by
  rw [responsibility_def, Fin.sum_univ_two]
  have hcomp : ∀ k : Fin 2,
      compDensity frzObs (fun _ : Fin 2 ↦ frzMat a) (0 : Fin 1 → ℝ) i k =
        (1 / 2 : ℝ) * qGaussian (augObs (frzObs i)) (frzMat a) := fun k ↦ by
    rw [compDensity_def, softmaxWeight_frz_zero k]
  rw [hcomp l, hcomp 0, hcomp 1]
  have hadd : (1 / 2 : ℝ) * qGaussian (augObs (frzObs i)) (frzMat a) +
      (1 / 2 : ℝ) * qGaussian (augObs (frzObs i)) (frzMat a) =
      qGaussian (augObs (frzObs i)) (frzMat a) := by ring
  rw [hadd]
  have hq : 0 < qGaussian (augObs (frzObs i)) (frzMat a) := by
    rw [qGaussian_def, frzMat_det]
    positivity
  rw [mul_div_assoc, div_self hq.ne', mul_one]

private lemma frzGrad_eq {a : ℝ} (ha : 0 < a) :
    riemGradPenalized 1 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat a) (0 : Fin 1 → ℝ) =
      (fun _ : Fin 2 ↦ frzTan ((3 - 2 * a) / 2), fun _ : Fin 1 ↦ 0) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · ext p q
    rw [riemGradPenalized_def, riemGradReformulated_def, riemGradPen_def]
    simp only [Fin.sum_univ_two, responsibility_frzMat ha, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, vecMulVec_frzObs0_apply, vecMulVec_frzObs1_apply, frzMat_apply,
      frzTan_apply, frzPsi_apply, smul_eq_mul]
    fin_cases l <;> fin_cases p <;> fin_cases q <;> norm_num <;> ring
  · fin_cases r
    rw [riemGradPenalized_def, riemGradReformulated_def, riemGradPen_def]
    simp only [Fin.sum_univ_two, responsibility_frzMat ha, softmaxWeight_frz_zero, Nat.cast_ofNat]
    ring

private lemma hessTermC_sum_frzObs {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    hessTermC (augObs (frzObs 0)) (frzMat a) (frzTan u) +
      hessTermC (augObs (frzObs 1)) (frzMat a) (frzTan u) = frzTan (4 * u / a) := by
  ext p q
  rw [Matrix.add_apply, hessTermC_def, hessTermC_def, frzMat_inv ha]
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_frzObs0_apply, vecMulVec_frzObs1_apply,
      frzMat_apply, frzTan_apply];
    ring

private lemma frzHess_eq {a : ℝ} (ha : 0 < a) (u : ℝ) :
    riemHessPenalized 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat a) (0 : Fin 1 → ℝ)
      (fun _ : Fin 2 ↦ frzTan u) (fun _ : Fin 1 ↦ 0) =
      (fun _ : Fin 2 ↦ frzTan (-(3 * u / (2 * a))), fun _ : Fin 1 ↦ 0) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hcoeff : ∀ i l : Fin 2,
      hessCoeffA (augObs (frzObs i)) (fun _ : Fin 2 ↦ frzMat a)
        (fun _ : Fin 2 ↦ frzTan u) (fun _ : Fin 1 ↦ 0) l = u / a ^ 2 - u / a := by
    intro i l
    rw [hessCoeffA_def, frzMat_inv ha_ne]
    fin_cases i <;> fin_cases l <;>
      simp [augObs_frzObs0, augObs_frzObs1, dotProduct, mulVec, Fin.sum_univ_two, Matrix.trace,
        Matrix.diag, Matrix.mul_apply, frzMat_apply, frzTan_apply, fullEta_def] <;>
      ring
  have hpen_term :
      frzPsi * (frzMat a)⁻¹ * frzTan u + frzTan u * (frzMat a)⁻¹ * frzPsi = frzTan (4 * u / a) := by
    ext p q
    rw [frzMat_inv ha_ne]
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, frzPsi_apply, frzMat_apply, frzTan_apply];
      ring
  refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
  · rw [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def]
    dsimp only
    simp only [Fin.sum_univ_two, responsibility_frzMat ha, hcoeff]
    have hzero : u / a ^ 2 - u / a -
        (1 / 2 * (u / a ^ 2 - u / a) + 1 / 2 * (u / a ^ 2 - u / a)) = 0 := by ring
    simp only [hzero, zero_smul, sub_zero, ← smul_add, hessTermC_sum_frzObs ha_ne u, hpen_term]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [frzTan_apply]; ring
  · fin_cases r
    rw [riemHessPenalized_def, riemHessReformulated_def, riemHessPen_def]
    simp only [Fin.sum_univ_two, responsibility_frzMat ha, hcoeff, Nat.cast_ofNat]
    norm_num
    ring

private lemma frz_neg_logLik {r : ℝ} (hr : 0 < r) :
    -penalizedLogLik 1 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) =
      Real.log (2 * Real.pi) + 2 * Real.log r + 3 * r⁻¹ + 1 -
        weightPenalty (K := 2) 1 (0 : Fin 1 → ℝ) := by
  have hquad_y : ∀ i : Fin 2,
      augObs (frzObs i) ⬝ᵥ ((frzMat r)⁻¹ *ᵥ augObs (frzObs i)) = r⁻¹ + 1 := fun i ↦ by
    fin_cases i <;>
      simp [frzMat_inv hr.ne', augObs_frzObs0, augObs_frzObs1, dotProduct, mulVec,
        Fin.sum_univ_two, frzMat_apply]
  have hlog_comp : ∀ i : Fin 2,
      Real.log (∑ k : Fin 2,
        compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) i k) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r - (1 / 2 : ℝ) * r⁻¹ := by
    intro i
    have hsum : ∑ k : Fin 2,
        compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) i k =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * r⁻¹) := by
      simp only [compDensity_def, Fin.sum_univ_two, softmaxWeight_frz_zero, qGaussian_def,
        Nat.cast_one, hquad_y]
      rw [frzMat_det]
      norm_num
      ring
    rw [hsum]
    have hpi : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hrp : 0 < r ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hr _
    rw [Real.log_mul (mul_pos hpi hrp).ne' (Real.exp_pos _).ne',
      Real.log_mul hpi.ne' hrp.ne', Real.log_rpow (by positivity), Real.log_rpow hr,
      Real.log_exp]
    ring
  have hmat_pen : matrixPenalty 1 1 frzPsi (frzMat r) =
      -(1 / 2 : ℝ) * Real.log r - r⁻¹ - 1 / 2 := by
    rw [matrixPenalty_def, frzMat_det, frzMat_inv hr.ne']
    have htr : (frzPsi * frzMat r⁻¹).trace = 2 * r⁻¹ + 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, frzPsi_apply, frzMat_apply]
    rw [htr]
    ring
  rw [penalizedLogLik_def, reformulatedLogLik_def, totalPenalty_def]
  simp only [Fin.sum_univ_two]
  have hl0 : Real.log (compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) 0 0 +
      compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) 0 1) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r - (1 / 2 : ℝ) * r⁻¹ := by
    simpa only [Fin.sum_univ_two] using hlog_comp 0
  have hl1 : Real.log (compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) 1 0 +
      compDensity frzObs (fun _ : Fin 2 ↦ frzMat r) (0 : Fin 1 → ℝ) 1 1) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log r - (1 / 2 : ℝ) * r⁻¹ := by
    simpa only [Fin.sum_univ_two] using hlog_comp 1
  rw [hl0, hl1, hmat_pen]
  ring

private lemma frz_nat_repeat_succ {α : Type*} (f : α → α) :
    ∀ (n : ℕ) (x : α), Nat.repeat f (n + 1) x = f (Nat.repeat f n x)
  | 0, _ => rfl
  | _ + 1, _ => by simp only [Nat.repeat]

private lemma frz_tcg_step1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (prm : TCgParams) (H : V →ₗ[ℝ] V) (gNeg sGoal : V) (α : ℝ)
    (hgNeg_ne0 : ‖gNeg‖ ≠ 0)
    (hHp0 : H (-gNeg) = α⁻¹ • (-gNeg))
    (hcurv_pos : 0 < @inner ℝ V _ (-gNeg) (H (-gNeg)))
    (hα_eq : @inner ℝ V _ gNeg gNeg / @inner ℝ V _ (-gNeg) (H (-gNeg)) = α)
    (hsNext_val : (0 : V) + α • (-gNeg) = sGoal)
    (hsGoal_le : ‖sGoal‖ ≤ prm.delta)
    (hα_ne : α ≠ 0) :
    (tcgRun prm H LinearMap.id gNeg 1).s = sGoal ∧
      (tcgRun prm H LinearMap.id gNeg 1).halted = true := by
  have hnot_curv : ¬ (@inner ℝ V _ (-gNeg) (H (-gNeg)) ≤ 0) := not_le.mpr hcurv_pos
  have hnot_bound : ¬ (prm.delta <
      ‖(0 : V) + (@inner ℝ V _ gNeg gNeg / @inner ℝ V _ (-gNeg) (H (-gNeg))) • (-gNeg)‖) := by
    rw [hα_eq, hsNext_val]
    exact not_lt.mpr hsGoal_le
  have hrNext0 : gNeg + α • H (-gNeg) = 0 := by
    rw [hHp0, smul_smul, mul_inv_cancel₀ hα_ne, one_smul, add_neg_cancel]
  rw [tcgRun_def]
  dsimp only [Nat.repeat]
  rw [tcgStep_def]
  have hhalt0 : decide (‖gNeg‖ = 0) = false := decide_eq_false hgNeg_ne0
  simp only [hhalt0, Bool.false_eq_true, ↓reduceIte, LinearMap.id_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_curv,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_bound]
  simp_rw [hα_eq]
  refine ⟨hsNext_val, ?_⟩
  rw [hrNext0, norm_zero, decide_eq_true_iff]
  exact mul_nonneg (norm_nonneg gNeg)
    (le_min (Real.rpow_nonneg (norm_nonneg gNeg) _) prm.hkappa.le)

private lemma exp_seven_quarters_bounds :
    (5.666 : ℝ) < Real.exp (7 / 4 : ℝ) ∧ Real.exp (7 / 4 : ℝ) < (5.755 : ℝ) := by
  have hpow : Real.exp (7 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hexp_pos : 0 ≤ Real.exp (7 / 4 : ℝ) := (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · have hlt : (5.666 : ℝ) ^ 4 < Real.exp (7 / 4 : ℝ) ^ 4 := by
      rw [hpow]
      have h1 : (5.666 : ℝ) ^ 4 < (2.7182818283 : ℝ) ^ 7 := by norm_num
      have h2 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
        pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
      exact lt_trans h1 h2
    exact (pow_lt_pow_iff_left₀ (by norm_num) hexp_pos (by decide)).mp hlt
  · have hlt : Real.exp (7 / 4 : ℝ) ^ 4 < (5.755 : ℝ) ^ 4 := by
      rw [hpow]
      have h1 : Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)
      have h2 : (2.7182818286 : ℝ) ^ 7 < (5.755 : ℝ) ^ 4 := by norm_num
      exact lt_trans h1 h2
    exact (pow_lt_pow_iff_left₀ hexp_pos (by norm_num) (by decide)).mp hlt

/-- **Counterexample 3 (`Chapters/RNTR.tex`, Algorithm 1, lines 14 and 23–34)**:
On the non-degenerate manifold $(\mathbb{P}^2)^2 \times \mathbb{R}^1$ ($d = 1, K = 2, m = 2$)
with full-span observations $x_0 = (1), x_1 = (-1)$ and $\Psi = \mathrm{diag}(2, 1) \succ 0$, when
$\omega_1 \le \rho'$, a trajectory generated by Algorithm 1 with unpreconditioned tCG steps
(`M = LinearMap.id`) can satisfy $\omega_1 \le \rho_t \le \rho'$ at a non-stationary point
$\theta^0$ (`riemGradPenalized ≠ 0`), causing every step to be rejected ($\theta^{t+1} = \theta^t$)
and every trust-region radius to remain unchanged ($\Delta_{t+1} = \Delta_t$) forever. -/
theorem erratum_rtr_frozen_at_nonstationary_when_omega1_le_rhoPrime :
    ∃ (p : RTRParams) (Ψ : Matrix (Fin 2) (Fin 2) ℝ) (hΨ : Ψ.PosDef)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ηSeq : ℕ → Fin 1 → ℝ) (deltaSeq : ℕ → ℝ)
      (sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (sηSeq : ℕ → Fin 1 → ℝ)
      (tcgPrm : ℕ → TCgParams),
      p.omega1 ≤ p.rhoPrime ∧
      IsRTRSequence p 1 1 1 Ψ x (1 / 2) SSeq ηSeq deltaSeq sSSeq sηSeq ∧
      (∀ t : ℕ, (tcgPrm t).delta = deltaSeq t) ∧
      (∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)) (n : ℕ), 1 ≤ n →
        let gNeg : RiemTangent hS_t := -riemGradVec 1 1 1 hΨ x hS_t (ηSeq t)
        let st := tcgRun (tcgPrm t)
          (riemHessNegOp (by omega : 1 ≤ 2) 1 1 Ψ hΨ.isHermitian.eq x hS_t (ηSeq t))
          LinearMap.id gNeg n
        (sSSeq t, sηSeq t) = st.s.val) ∧
      (∀ t : ℕ, SSeq t = SSeq 0 ∧ ηSeq t = ηSeq 0 ∧ deltaSeq t = deltaSeq 0) ∧
      riemGradPenalized 1 1 1 Ψ x (SSeq 0) (ηSeq 0) ≠ 0 := by
  let p : RTRParams :=
    { delta0 := 3
      deltaBar := 6
      rhoPrime := 1 / 8
      omega1 := 1 / 32
      omega2 := 3 / 4
      tau1 := 1 / 4
      tau2 := 2
      hdelta0 := by norm_num
      hdelta0_le := by norm_num
      hrhoPrime_pos := by norm_num
      hrhoPrime_lt := by norm_num
      homega1_nonneg := by norm_num
      homega1_le_omega2 := by norm_num
      homega2_le_one := by norm_num
      htau1_pos := by norm_num
      htau1_le := by norm_num
      htau2_gt_one := by norm_num }
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := frzPsi
  have hΨ : Ψ.PosDef := frzPsi_posDef
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := frzObs
  let S₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ frzMat (33 / 8)
  let η₀ : Fin 1 → ℝ := fun _ ↦ 0
  let sS₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ frzTan (-(231 / 32))
  let sη₀ : Fin 1 → ℝ := fun _ ↦ 0
  let SSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ S₀
  let ηSeq : ℕ → Fin 1 → ℝ := fun _ ↦ η₀
  let deltaSeq : ℕ → ℝ := fun _ ↦ 3
  let sSSeq : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ sS₀
  let sηSeq : ℕ → Fin 1 → ℝ := fun _ ↦ sη₀
  let tcgPrm : ℕ → TCgParams := fun _ ↦
    { delta := 3
      exponent := 1 / 2
      kappa := 1 / 2
      hdelta := by norm_num
      hexponent_pos := by norm_num
      hexponent_lt_one := by norm_num
      hkappa := by norm_num }
  have hS0 : IsReformulatedParam S₀ := fun _ ↦ frzMat_posDef (by norm_num)
  have hgrad_val : riemGradPenalized 1 1 1 Ψ x S₀ η₀ =
      (fun _ : Fin 2 ↦ frzTan (-(21 / 8)), fun _ : Fin 1 ↦ 0) := by
    change riemGradPenalized 1 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat (33 / 8))
        (0 : Fin 1 → ℝ) = _
    rw [frzGrad_eq (by norm_num : (0 : ℝ) < 33 / 8),
      show (3 - 2 * (33 / 8 : ℝ)) / 2 = -(21 / 8) by norm_num]
  have hgrad_ne : riemGradPenalized 1 1 1 Ψ x S₀ η₀ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (congrFun (congrArg Prod.fst h0) 0) 0) 0
    rw [hgrad_val] at h00
    simp [frzTan] at h00
  have hhess_val : ∀ u : ℝ,
      riemHessPenalized 1 1 Ψ x S₀ η₀ (fun _ : Fin 2 ↦ frzTan u) (fun _ : Fin 1 ↦ 0) =
        (fun _ : Fin 2 ↦ frzTan (-(4 / 11 * u)), fun _ : Fin 1 ↦ 0) := by
    intro u
    change riemHessPenalized 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat (33 / 8))
        (0 : Fin 1 → ℝ) (fun _ : Fin 2 ↦ frzTan u) (fun _ : Fin 1 ↦ 0) = _
    rw [frzHess_eq (by norm_num : (0 : ℝ) < 33 / 8) u,
      show -(3 * u / (2 * (33 / 8))) = -(4 / 11 * u) by ring]
  have htcg_exact : ∀ (t : ℕ) (hS_t : IsReformulatedParam (SSeq t)) (n : ℕ), 1 ≤ n →
      let gNeg : RiemTangent hS_t := -riemGradVec 1 1 1 hΨ x hS_t (ηSeq t)
      let st := tcgRun (tcgPrm t)
        (riemHessNegOp (by omega : 1 ≤ 2) 1 1 Ψ hΨ.isHermitian.eq x hS_t (ηSeq t))
        LinearMap.id gNeg n
      (sSSeq t, sηSeq t) = st.s.val := by
    intro t hS_t n hn
    dsimp only
    let H_t := riemHessNegOp (by omega : 1 ≤ 2) 1 1 Ψ hΨ.isHermitian.eq x hS_t (ηSeq t)
    let gNeg : RiemTangent hS_t := -riemGradVec 1 1 1 hΨ x hS_t (ηSeq t)
    let sGoal : RiemTangent hS_t := ⟨(sS₀, sη₀), fun _ ↦ frzTan_isSymm _⟩
    have hgNeg_val : gNeg.val = (fun _ : Fin 2 ↦ frzTan (21 / 8), fun _ : Fin 1 ↦ 0) := by
      rw [riemTangent_neg_val, riemGradVec_val]
      change -(riemGradPenalized 1 1 1 Ψ x S₀ η₀) = _
      rw [hgrad_val]
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
      · change -frzTan (-(21 / 8)) = frzTan (21 / 8)
        rw [neg_frzTan]
        congr 1
        norm_num
      · exact neg_zero
    have hp0_eq : (-gNeg).val = (fun _ : Fin 2 ↦ frzTan (-(21 / 8)), fun _ : Fin 1 ↦ 0) := by
      rw [riemTangent_neg_val, hgNeg_val]
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
      · exact neg_frzTan _
      · exact neg_zero
    have hgNeg_inner : @inner ℝ (RiemTangent hS_t) _ gNeg gNeg = 98 / 121 := by
      rw [riemTangent_inner_eq, hgNeg_val]
      dsimp only [SSeq, S₀]
      rw [riemInner_def]
      simp only [Fin.sum_univ_two, spdInner_frzMat_frzTan (by norm_num : (33 / 8 : ℝ) ≠ 0),
        mul_zero]
      norm_num
    have hgNeg_norm_pos : 0 < ‖gNeg‖ := by
      rw [norm_pos_iff, ← inner_self_ne_zero (𝕜 := ℝ), hgNeg_inner]
      norm_num
    have hgNeg_ne0 : ‖gNeg‖ ≠ 0 := hgNeg_norm_pos.ne'
    have hHp0 : H_t (-gNeg) = (4 / 11 : ℝ) • (-gNeg) := by
      refine RiemTangent.ext (Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_))
      · dsimp only [H_t]
        rw [riemTangent_smul_val]
        have hp0_1 : (-gNeg).val.1 = fun _ : Fin 2 ↦ frzTan (-(21 / 8)) := congrArg Prod.fst hp0_eq
        have hp0_2 : (-gNeg).val.2 = fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hp0_eq
        change -(riemHessPenalized 1 1 Ψ x (SSeq t) (ηSeq t) (-gNeg).val.1 (-gNeg).val.2).1 l =
          (4 / 11 : ℝ) • (-gNeg).val.1 l
        dsimp only [SSeq, ηSeq]
        rw [hp0_1, hp0_2, hhess_val (-(21 / 8))]
        change -frzTan (-(4 / 11 * -(21 / 8))) = (4 / 11 : ℝ) • frzTan (-(21 / 8))
        rw [neg_frzTan, smul_frzTan]
        congr 1
        norm_num
      · dsimp only [H_t]
        rw [riemTangent_smul_val]
        have hp0_1 : (-gNeg).val.1 = fun _ : Fin 2 ↦ frzTan (-(21 / 8)) := congrArg Prod.fst hp0_eq
        have hp0_2 : (-gNeg).val.2 = fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hp0_eq
        change -(riemHessPenalized 1 1 Ψ x (SSeq t) (ηSeq t) (-gNeg).val.1 (-gNeg).val.2).2 r =
          (4 / 11 : ℝ) • (-gNeg).val.2 r
        dsimp only [SSeq, ηSeq]
        rw [hp0_1, hp0_2, hhess_val (-(21 / 8))]
        change -(0 : ℝ) = (4 / 11 : ℝ) * 0
        ring
    have hcurv_val : @inner ℝ (RiemTangent hS_t) _ (-gNeg) (H_t (-gNeg)) = 392 / 1331 := by
      rw [hHp0, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg, hgNeg_inner]
      norm_num
    have hcurv_pos : 0 < @inner ℝ (RiemTangent hS_t) _ (-gNeg) (H_t (-gNeg)) := by
      rw [hcurv_val]
      norm_num
    have halpha_eq : @inner ℝ (RiemTangent hS_t) _ gNeg gNeg /
        @inner ℝ (RiemTangent hS_t) _ (-gNeg) (H_t (-gNeg)) = 11 / 4 := by
      rw [hgNeg_inner, hcurv_val]
      norm_num
    have hsNext_val : (0 + (11 / 4 : ℝ) • (-gNeg) : RiemTangent hS_t) = sGoal := by
      refine RiemTangent.ext (Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_))
      · rw [zero_add, riemTangent_smul_val, hp0_eq]
        change (11 / 4 : ℝ) • frzTan (-(21 / 8)) = frzTan (-(231 / 32))
        rw [smul_frzTan]
        congr 1
        norm_num
      · rw [zero_add, riemTangent_smul_val, hp0_eq]
        change (11 / 4 : ℝ) * 0 = 0
        ring
    have hsGoal_inner : @inner ℝ (RiemTangent hS_t) _ sGoal sGoal = 49 / 8 := by
      rw [riemTangent_inner_eq]
      dsimp only [sGoal, sS₀, sη₀, SSeq, S₀]
      rw [riemInner_def]
      simp only [Fin.sum_univ_two, spdInner_frzMat_frzTan (by norm_num : (33 / 8 : ℝ) ≠ 0),
        mul_zero]
      norm_num
    have hsGoal_le : ‖sGoal‖ ≤ (tcgPrm t).delta := by
      have hsq : ‖sGoal‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hsGoal_inner]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg sGoal) (by norm_num)).mp hsq
    have hHp0_inv : H_t (-gNeg) = (11 / 4 : ℝ)⁻¹ • (-gNeg) := by
      rw [hHp0]
      congr 1
      norm_num
    have hstep1 := frz_tcg_step1 (tcgPrm t) H_t gNeg sGoal (11 / 4) hgNeg_ne0 hHp0_inv hcurv_pos
      halpha_eq hsNext_val hsGoal_le (by norm_num)
    have hrun_ge : ∀ m : ℕ, (tcgRun (tcgPrm t) H_t LinearMap.id gNeg (1 + m)).s = sGoal ∧
        (tcgRun (tcgPrm t) H_t LinearMap.id gNeg (1 + m)).halted = true := by
      intro m
      induction m with
      | zero => exact hstep1
      | succ k ihk =>
        have hstep_eq : tcgRun (tcgPrm t) H_t LinearMap.id gNeg (1 + (k + 1)) =
            tcgStep (tcgPrm t) H_t LinearMap.id ‖gNeg‖
              (tcgRun (tcgPrm t) H_t LinearMap.id gNeg (1 + k)) := by
          rw [← add_assoc, tcgRun_def, frz_nat_repeat_succ]
          rfl
        rw [hstep_eq, tcgStep_def]
        simp only [ihk.2, ↓reduceIte]
        exact ⟨ihk.1, trivial⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [(hrun_ge m).1]
  have hupd : ∀ t : ℕ,
      let g := riemGradPenalized 1 1 1 Ψ x (SSeq t) (ηSeq t)
      let negGS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ -g.1 l
      let negGη : Fin 1 → ℝ := fun r ↦ -g.2 r
      let h := riemHessPenalized 1 1 Ψ x (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let negHS : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun l ↦ -h.1 l
      let negHη : Fin 1 → ℝ := fun r ↦ -h.2 r
      let fCur := -penalizedLogLik 1 1 1 Ψ x (SSeq t) (ηSeq t)
      let ms := rtrQuadModel fCur (SSeq t) negGS negHS (sSSeq t) negGη negHη (sηSeq t)
      let predRed := fCur - ms
      let nextCand := expRetraction (SSeq t) (ηSeq t) (sSSeq t) (sηSeq t)
      let fNext := -penalizedLogLik 1 1 1 Ψ x nextCand.1 nextCand.2
      let rhoT := if predRed = 0 then 0 else (fCur - fNext) / predRed
      (deltaSeq (t + 1) =
        if rhoT < p.omega1 then p.tau1 * deltaSeq t
        else if p.omega2 < rhoT ∧ riemNorm (SSeq t) (sSSeq t) (sηSeq t) = deltaSeq t then
          min (p.tau2 * deltaSeq t) p.deltaBar
        else deltaSeq t) ∧
      ((SSeq (t + 1), ηSeq (t + 1)) =
        if p.rhoPrime < rhoT then nextCand else (SSeq t, ηSeq t)) := by
    intro t
    dsimp only
    have hpred_eq :
        -penalizedLogLik 1 1 1 Ψ x S₀ η₀ -
          rtrQuadModel (-penalizedLogLik 1 1 1 Ψ x S₀ η₀) S₀
            (fun l ↦ -(riemGradPenalized 1 1 1 Ψ x S₀ η₀).1 l)
            (fun l ↦ -(riemHessPenalized 1 1 Ψ x S₀ η₀ sS₀ sη₀).1 l) sS₀
            (fun r ↦ -(riemGradPenalized 1 1 1 Ψ x S₀ η₀).2 r)
            (fun r ↦ -(riemHessPenalized 1 1 Ψ x S₀ η₀ sS₀ sη₀).2 r) sη₀ =
          49 / 44 := by
      have hh1 : riemHessPenalized 1 1 Ψ x S₀ η₀ sS₀ sη₀ =
          (fun _ : Fin 2 ↦ frzTan (21 / 8), fun _ : Fin 1 ↦ 0) := by
        change riemHessPenalized 1 1 Ψ x S₀ η₀ (fun _ : Fin 2 ↦ frzTan (-(231 / 32)))
            (fun _ : Fin 1 ↦ 0) = _
        rw [hhess_val (-(231 / 32)),
          show -(4 / 11 * -(231 / 32 : ℝ)) = 21 / 8 by norm_num]
      have hg1_fst : (riemGradPenalized 1 1 1 Ψ x S₀ η₀).1 =
          fun _ : Fin 2 ↦ frzTan (-(21 / 8)) := congrArg Prod.fst hgrad_val
      have hg1_snd : (riemGradPenalized 1 1 1 Ψ x S₀ η₀).2 =
          fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hgrad_val
      have hh1_fst : (riemHessPenalized 1 1 Ψ x S₀ η₀ sS₀ sη₀).1 =
          fun _ : Fin 2 ↦ frzTan (21 / 8) := congrArg Prod.fst hh1
      have hh1_snd : (riemHessPenalized 1 1 Ψ x S₀ η₀ sS₀ sη₀).2 =
          fun _ : Fin 1 ↦ 0 := congrArg Prod.snd hh1
      rw [rtrQuadModel_def, riemInner_def, riemInner_def, hg1_fst, hg1_snd, hh1_fst, hh1_snd]
      dsimp only [S₀, sS₀, sη₀]
      simp only [Fin.sum_univ_two, neg_zero, mul_zero]
      rw [neg_frzTan, neg_frzTan,
        spdInner_frzMat_frzTan (by norm_num : (33 / 8 : ℝ) ≠ 0),
        spdInner_frzMat_frzTan (by norm_num : (33 / 8 : ℝ) ≠ 0)]
      ring
    have hcand1 : (expRetraction S₀ η₀ sS₀ sη₀).1 =
        fun _ : Fin 2 ↦ frzMat ((33 / 8 : ℝ) * Real.exp (-(7 / 4 : ℝ))) := by
      funext _
      simp only [expRetraction_def, S₀, sS₀]
      rw [frzMat_inv_mul_frzTan (by norm_num : (33 / 8 : ℝ) ≠ 0)]
      have hdiv : -(231 / 32 : ℝ) / (33 / 8) = -(7 / 4) := by norm_num
      rw [hdiv, exp_frzTan]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, frzMat_apply]
    have hcand2 : (expRetraction S₀ η₀ sS₀ sη₀).2 = η₀ := by
      funext _
      simp [expRetraction_def, η₀, sη₀]
    have hf_diff :
        -penalizedLogLik 1 1 1 Ψ x S₀ η₀ -
          (-penalizedLogLik 1 1 1 Ψ x (expRetraction S₀ η₀ sS₀ sη₀).1
            (expRetraction S₀ η₀ sS₀ sη₀).2) =
          (8 / 11 : ℝ) * (93 / 16 - Real.exp (7 / 4 : ℝ)) := by
      rw [hcand1, hcand2]
      change -penalizedLogLik 1 1 1 frzPsi frzObs (fun _ : Fin 2 ↦ frzMat (33 / 8))
          (0 : Fin 1 → ℝ) -
        (-penalizedLogLik 1 1 1 frzPsi frzObs
          (fun _ : Fin 2 ↦ frzMat ((33 / 8 : ℝ) * Real.exp (-(7 / 4 : ℝ))))
          (0 : Fin 1 → ℝ)) = _
      have ha_pos : 0 < (33 / 8 : ℝ) * Real.exp (-(7 / 4 : ℝ)) := by positivity
      rw [frz_neg_logLik (by norm_num), frz_neg_logLik ha_pos,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, mul_inv,
        Real.exp_neg, inv_inv]
      ring
    obtain ⟨hexp_lo, hexp_hi⟩ := exp_seven_quarters_bounds
    have hpred_ne : (49 / 44 : ℝ) ≠ 0 := by norm_num
    have hrho_lo :
        p.omega1 ≤ ((8 / 11 : ℝ) * (93 / 16 - Real.exp (7 / 4 : ℝ))) / (49 / 44) := by
      dsimp only [p]; linarith
    have hrho_hi :
        ((8 / 11 : ℝ) * (93 / 16 - Real.exp (7 / 4 : ℝ))) / (49 / 44) ≤ p.rhoPrime := by
      dsimp only [p]; linarith
    have hrho_w2 :
        ¬ (p.omega2 < ((8 / 11 : ℝ) * (93 / 16 - Real.exp (7 / 4 : ℝ))) / (49 / 44)) := by
      dsimp only [p] at hrho_hi ⊢; linarith
    change _ ∧ _
    rw [hpred_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hpred_ne, hf_diff]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrho_lo),
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hrho_w2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrho_hi)]
  have hrtr := isRTRSequence_of_tcgRun (by omega : 1 ≤ 2) p 1 1 1 hΨ x SSeq ηSeq deltaSeq
    sSSeq sηSeq rfl hS0 tcgPrm (fun _ ↦ rfl) (fun _ ↦ 1) (fun _ ↦ le_rfl)
    (fun t hS_t ↦ htcg_exact t hS_t 1 le_rfl) hupd
  refine ⟨p, Ψ, hΨ, x, SSeq, ηSeq, deltaSeq, sSSeq, sηSeq, tcgPrm, by norm_num [p], hrtr,
    fun _ ↦ rfl, htcg_exact, fun _ ↦ ⟨rfl, rfl, rfl⟩, hgrad_ne⟩

end RTRThresholdOrdering

end Papers.arxiv_2104_14957
