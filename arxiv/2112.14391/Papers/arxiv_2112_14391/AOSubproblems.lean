module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Peilan Wang, S. H. Song, Khaled B.
   Letaief, "Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking
   Communication Energy for Sensing", arXiv:2112.14391 (v2), https://arxiv.org/abs/2112.14391.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.QuadraticFractional
public import PaperLib.Optimization.RiemannianGradient.EmbeddedRetraction
public import PaperLib.Optimization.RiemannianGradient.ObliqueManifold
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2112_14391.AlternatingOptimization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Optimization Subproblems for Digital Combiner, Analog Combiner, and Precoder

This module formalizes Sections III.A, III.B, and III.C (Eqs. (17)–(30) and Algorithm 1) of
`arXiv:2112.14391v2`, including quadratic reformulations of $\mathcal{F}_R$ and $\mathcal{F}_k$,
the KKT stationary point and spectral norm-squared formula for $\mathbf{w}^{(t+1)}$, the complex
circle manifold (CCM) tangent space, Riemannian gradient, and retraction for
$\mathbf{W}_{RF}^{(t+1)}$, the vectorized QCQP reformulations for $\mathbf{F}^{(t+1)}$, and
formal counterexamples and sharp repairs for the three notation discrepancies in Eqs. (20)–(21),
Eqs. (24)–(25), and Eq. (30) under standard Lean axioms.

## Main declarations

* `wLinearVec`, `wQuadMat`, `wQuadMat_isHermitian`, `wQuadMat_posSemidef`,
  `surrogateRadarObj_eq_w_quadratic`, `wLagrangian`, `scaledLagrangeMul`, `wStationaryPoint`,
  `wStationaryPoint_kkt`, `wLagrangian_stationary_le`,
  `surrogateRadarObj_le_wStationaryPoint_of_kkt`, `spectralNormSqSum`,
  `vecNormSq_wStationaryPoint_eq_spectral`, `spectralNormSqSum_antitoneOn`,
  `paperPrintedEq20_normSq_counterexample`: Section III.A digital combiner subproblem and
  Note 1 counterexample.
* `wRfLinearVec`, `wRfQuadMat`, `wRfQuadMat_isHermitian`, `wRfQuadMat_posSemidef`,
  `surrogateRadarObj_eq_wRf_quadratic`, `IsComplexCircleVec`, `isComplexCircleVec_vecMat_iff`,
  `InCCMTangentSpace`, `wRfEuclideanGrad`, `hasFDerivAt_neg_wRfQuadratic`, `riemannianGradCCM`,
  `riemannianGradCCM_mem_tangentSpace`, `paperPrintedCCMTangent_counterexample`, `ccmRetraction`,
  `ccmRetraction_mem_ccm`, `ccmGradientStep`, `ccmGradientStep_mem_ccm`: Section III.B analog
  combiner CCM optimization, Algorithm 1 step, and Note 2 counterexample.
* `fRadarLinearVec`, `fRadarQuadMat`, `fRadarQuadMat_isHermitian`, `fRadarQuadMat_posSemidef`,
  `surrogateRadarObj_eq_F_quadratic`, `fCommLinearVec`, `fCommQuadMat`, `fCommQuadMat_isHermitian`,
  `fCommQuadMat_posSemidef`, `surrogateCommObj_eq_F_quadratic`, `paperPrintedBFk_counterexample`:
  Section III.C vectorized QCQP reformulations and Note 3 counterexample.
* `surrogateRadarObj_eq_w_quadFracTransform`, `surrogateRadarObj_eq_wRf_quadFracTransform`,
  `surrogateRadarObj_eq_F_quadFracTransform`, `surrogateCommObj_eq_F_quadFracTransform`,
  `isComplexCircleVec_iff_mem_obliqueManifold`,
  `inCCMTangentSpace_iff_mem_obliqueTangentSubmodule`,
  `riemannianGradCCM_eq_ofLp_obliqueTangentProj`, `ccmRetraction_eq_sphereNormalizeRetraction`,
  `hasGradientAt_neg_wRfQuadratic_toLp`, `mvfderiv_coe_mgradient_wRfQuadratic_eq_riemannianGradCCM`:
  canonical `PaperLib` bridges to `Matrix.quadFracTransform`, `Optimization.obliqueManifold`,
  `Optimization.obliqueTangentSubmodule`, `Optimization.obliqueTangentProj`,
  `Optimization.sphereNormalizeRetraction`, and `TauCeti.Manifold.mgradient`.

## Source correspondence

* Section III.A, Eqs. (17)–(21), Section III.B, Eqs. (22)–(26) and Algorithm 1, and Section III.C,
  Eqs. (27)–(30) of
  `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`).

## Formalization notes

1. Eqs. (20)–(21): Lagrange penalty scaling
   $\tilde{\gamma}_w = \gamma_w / (\kappa_r \|\mathbf{u}_r\|^2)$ and prefactor
   $1 / \|\mathbf{u}_r\|^4$ in $\|\mathbf{w}^{(t,\star)}\|^2$.
2. Eqs. (24)–(25): complex conjugate $\mathbf{w}_{RF}^*$ in the CCM tangent
   space and Riemannian gradient projection.
3. Eq. (30) (accompanying Eq. 29 `\label{fkrefo}`): diagonal
   $\mathrm{diag}(\mathbf{1} - \mathbf{e}_k) = \mathbf{I} - \mathbf{e}_k \mathbf{e}_k^\mathrm{T}$
   versus rank-one $(\mathbf{1} - \mathbf{e}_k)(\mathbf{1} - \mathbf{e}_k)^\mathrm{T}$ in
   $\mathbf{B}_{F_k}$.
-/

public section

namespace Papers.arxiv_2112_14391

open scoped Matrix Kronecker ComplexConjugate ComplexOrder

/-! ### Section III.A — Update of the Digital Baseband Combiner $\mathbf{w}^{(t+1)}$ -/

/-- Linear coefficient vector $\mathbf{a}_w = \sigma_t \mathbf{W}_{RF}^\mathrm{H}\mathbf{A}_R
\mathbf{F}\mathbf{u}_r$ in Eq. (17). -/
def wLinearVec {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) : Fin Nrf → ℂ :=
  (σt : ℂ) • (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur)))

theorem wLinearVec_def {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    wLinearVec σt AR WRF F ur = (σt : ℂ) • (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur))) := by rfl

/-- Quadratic clutter-plus-noise matrix
$\mathbf{B}_w = \sum_{l=1}^L \sigma_{c,l}^2 \mathbf{W}_{RF}^\mathrm{H}\mathbf{A}_{c,l}
\mathbf{F}\mathbf{F}^\mathrm{H}\mathbf{A}_{c,l}^\mathrm{H}\mathbf{W}_{RF} +
\sigma_n^2 \mathbf{W}_{RF}^\mathrm{H}\mathbf{W}_{RF}$ in Eq. (17). -/
def wQuadMat {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : Matrix (Fin Nrf) (Fin Nrf) ℂ :=
  (∑ l : Fin L, (σclSq l : ℂ) • (WRFᴴ * Ac l * F * Fᴴ * (Ac l)ᴴ * WRF)) +
    (σnSq : ℂ) • (WRFᴴ * WRF)

theorem wQuadMat_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    wQuadMat σclSq Ac σnSq WRF F =
      (∑ l : Fin L, (σclSq l : ℂ) • (WRFᴴ * Ac l * F * Fᴴ * (Ac l)ᴴ * WRF)) +
        (σnSq : ℂ) • (WRFᴴ * WRF) := by rfl

@[simp] theorem wQuadMat_conjTranspose {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (wQuadMat σclSq Ac σnSq WRF F)ᴴ = wQuadMat σclSq Ac σnSq WRF F := by
  rw [wQuadMat_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem wQuadMat_isHermitian {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : (wQuadMat σclSq Ac σnSq WRF F).IsHermitian :=
  wQuadMat_conjTranspose σclSq Ac σnSq WRF F

theorem wQuadMat_posSemidef {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 ≤ σnSq) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (wQuadMat σclSq Ac σnSq WRF F).PosSemidef := by
  have hcl : (∑ l : Fin L, (σclSq l : ℂ) • (WRFᴴ * Ac l * F * Fᴴ * (Ac l)ᴴ * WRF)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun l _ ↦ ?_
    have hprod : WRFᴴ * Ac l * F * Fᴴ * (Ac l)ᴴ * WRF = (WRFᴴ * Ac l * F) * (WRFᴴ * Ac l * F)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.mpr (hσcl l))
  exact hcl.add ((Matrix.posSemidef_conjTranspose_mul_self WRF).smul
    (Complex.zero_le_real.mpr hσn))

theorem vecInner_wQuadMat_re {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (vecInner w (wQuadMat σclSq Ac σnSq WRF F *ᵥ w)).re =
      radarClutterPlusNoisePower σclSq Ac σnSq w WRF F := by
  rw [wQuadMat_def, Matrix.add_mulVec, vecInner_add_right, Complex.add_re,
    radarClutterPlusNoisePower_def, radarClutterPower_def, radarNoisePower_def]
  congr 1
  · rw [Matrix.sum_mulVec, vecInner_sum_right, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (WRFᴴ * Ac l * F * Fᴴ * (Ac l)ᴴ * WRF) *ᵥ w =
        (WRFᴴ * Ac l * F) *ᵥ (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))) := by
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [Matrix.smul_mulVec, vecInner_smul_right, hmul, vecInner_mulVec, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, vecInner_self_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, vecInner_smul_right, vecInner_mulVec,
      Matrix.conjTranspose_conjTranspose, vecInner_self_eq_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]

/-- Quadratic reformulation of $\mathcal{F}_R$ in $\mathbf{w}$ (Eq. 16). -/
theorem surrogateRadarObj_eq_w_quadratic {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * (vecInner w (wLinearVec σt AR WRF F ur)).re -
        κr * vecNormSq ur * (vecInner w (wQuadMat σclSq Ac σnSq WRF F *ᵥ w)).re := by
  rw [surrogateRadarObj_eq_paper_form, wLinearVec_def, vecInner_smul_right, vecInner_wQuadMat_re]

/-- Lagrange penalty objective $L_w(\mathbf{w}) = -\mathcal{F}_R(\mathbf{w}) + \gamma_w
(\|\mathbf{w}\|^2 - 1)$ in Eq. (18). -/
def wLagrangian {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (γw : ℝ) (w : Fin Nrf → ℂ) : ℝ :=
  -surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur + γw * (vecNormSq w - 1)

theorem wLagrangian_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (γw : ℝ) (w : Fin Nrf → ℂ) :
    wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw w =
      -surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur + γw * (vecNormSq w - 1) := by rfl

/-- Scaled Lagrange multiplier $\tilde{\gamma}_w = \gamma_w / (\kappa_r \|\mathbf{u}_r\|^2)$
correcting the missing $\kappa_r \|\mathbf{u}_r\|^2$ factor in Eq. (19). -/
noncomputable def scaledLagrangeMul {Ns : Type*} [Fintype Ns] (κr : ℝ) (ur : Ns → ℂ) (γw : ℝ) :
    ℝ :=
  γw / (κr * vecNormSq ur)

theorem scaledLagrangeMul_def {Ns : Type*} [Fintype Ns] (κr : ℝ) (ur : Ns → ℂ) (γw : ℝ) :
    scaledLagrangeMul κr ur γw = γw / (κr * vecNormSq ur) := by rfl

/-- Exact stationary point $\mathbf{w}^\star = \frac{1}{\|\mathbf{u}_r\|^2}(\mathbf{B}_w +
\tilde{\gamma}_w \mathbf{I})^{-1}\mathbf{a}_w$ of $L_w(\mathbf{w})$ (repaired Eq. 19). -/
noncomputable def wStationaryPoint {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (γw : ℝ) : Fin Nrf → ℂ :=
  ((vecNormSq ur : ℂ)⁻¹) •
    ((wQuadMat σclSq Ac σnSq WRF F +
      (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ))⁻¹ *ᵥ
      wLinearVec σt AR WRF F ur)

theorem wStationaryPoint_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (γw : ℝ) :
    wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw =
      ((vecNormSq ur : ℂ)⁻¹) •
        ((wQuadMat σclSq Ac σnSq WRF F +
          (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ))⁻¹ *ᵥ
          wLinearVec σt AR WRF F ur) := by rfl

/-- First-order KKT stationarity condition $(\kappa_r \|\mathbf{u}_r\|^2 \mathbf{B}_w +
\gamma_w \mathbf{I})\mathbf{w}^\star = \kappa_r \mathbf{a}_w$. -/
theorem wStationaryPoint_kkt {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {κr : ℝ} (hκr : κr ≠ 0)
    (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) {ur : Ns → ℂ} (hur : ur ≠ 0) (γw : ℝ)
    (hdet : IsUnit (wQuadMat σclSq Ac σnSq WRF F +
      (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)).det) :
    (((κr * vecNormSq ur : ℝ) : ℂ) • wQuadMat σclSq Ac σnSq WRF F +
        (γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)) *ᵥ
      wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw =
      (κr : ℂ) • wLinearVec σt AR WRF F ur := by
  have hunorm : vecNormSq ur ≠ 0 := ((vecNormSq_pos_iff ur).mpr hur).ne'
  set M := wQuadMat σclSq Ac σnSq WRF F +
    (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)
  have hM_eq : ((κr * vecNormSq ur : ℝ) : ℂ) • wQuadMat σclSq Ac σnSq WRF F +
      (γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ) =
      ((κr * vecNormSq ur : ℝ) : ℂ) • M := by
    rw [smul_add, smul_smul, ← Complex.ofReal_mul, scaledLagrangeMul_def,
      mul_div_cancel₀ γw (mul_ne_zero hκr hunorm)]
  rw [hM_eq, wStationaryPoint_def, Matrix.smul_mulVec, Matrix.mulVec_smul]
  change ((κr * vecNormSq ur : ℝ) : ℂ) •
      (((vecNormSq ur : ℂ)⁻¹) • (M *ᵥ (M⁻¹ *ᵥ wLinearVec σt AR WRF F ur))) =
    (κr : ℂ) • wLinearVec σt AR WRF F ur
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec, smul_smul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel_right₀ hunorm]

/-- Global optimality of $\mathbf{w}^\star$ for $L_w(\mathbf{w})$ via exact quadratic expansion
$L_w(\mathbf{w}) - L_w(\mathbf{w}^\star) = \Re((\mathbf{w} - \mathbf{w}^\star)^\mathrm{H}
(\kappa_r \|\mathbf{u}_r\|^2 \mathbf{B}_w + \gamma_w \mathbf{I})(\mathbf{w} - \mathbf{w}^\star))
\ge 0$. -/
theorem wLagrangian_stationary_le {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {κr : ℝ}
    (hκr : 0 < κr) (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 ≤ σnSq) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) {ur : Ns → ℂ}
    (hur : ur ≠ 0) {γw : ℝ} (hγw : 0 ≤ γw)
    (hdet : IsUnit (wQuadMat σclSq Ac σnSq WRF F +
      (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)).det)
    (w : Fin Nrf → ℂ) :
    wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw
        (wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw) ≤
      wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw w := by
  set wStar := wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw
  set aw := wLinearVec σt AR WRF F ur
  set M : Matrix (Fin Nrf) (Fin Nrf) ℂ :=
    ((κr * vecNormSq ur : ℝ) : ℂ) • wQuadMat σclSq Ac σnSq WRF F +
      (γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)
  have hM_herm : M.IsHermitian := by
    change Mᴴ = M
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, wQuadMat_conjTranspose,
      Matrix.conjTranspose_one]
  have hM_psd : M.PosSemidef :=
    ((wQuadMat_posSemidef hσcl Ac hσn WRF F).smul
      (Complex.zero_le_real.mpr (mul_nonneg hκr.le (vecNormSq_nonneg ur)))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hγw))
  have hMwStar : M *ᵥ wStar = (κr : ℂ) • aw :=
    wStationaryPoint_kkt hκr.ne' σt AR σclSq Ac σnSq WRF F hur γw hdet
  have hLag_eq : ∀ x : Fin Nrf → ℂ,
      wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw x =
        (vecInner x (M *ᵥ x)).re - 2 * κr * (vecInner x aw).re - γw := by
    intro x
    rw [wLagrangian_def, surrogateRadarObj_eq_w_quadratic]
    have hMx : (vecInner x (M *ᵥ x)).re =
        κr * vecNormSq ur * (vecInner x (wQuadMat σclSq Ac σnSq WRF F *ᵥ x)).re +
          γw * vecNormSq x := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        vecInner_add_right, vecInner_smul_right, vecInner_smul_right, vecInner_self_eq_ofReal,
        Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hdiff : wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw w -
      wLagrangian κr σt AR σclSq Ac σnSq WRF F ur γw wStar =
      (vecInner (w - wStar) (M *ᵥ (w - wStar))).re := by
    rw [hLag_eq w, hLag_eq wStar, Matrix.mulVec_sub, vecInner_sub_left, vecInner_sub_right,
      vecInner_sub_right, hMwStar, vecInner_smul_right, vecInner_smul_right]
    have hsym : (vecInner wStar (M *ᵥ w)).re = κr * (vecInner w aw).re := by
      have hconj := congrArg Complex.re
        (by rw [star_vecInner, ← vecInner_conjTranspose_mulVec, hM_herm.eq, hMwStar] :
          star (vecInner wStar (M *ᵥ w)) = vecInner w ((κr : ℂ) • aw))
      simp only [Complex.star_def, Complex.conj_re, vecInner_smul_right, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hconj
      exact hconj
    have hre1 : ((κr : ℂ) * vecInner w aw).re = κr * (vecInner w aw).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre2 : ((κr : ℂ) * vecInner wStar aw).re = κr * (vecInner wStar aw).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.sub_re, hsym, hre1, hre2]; ring
  rw [← sub_nonneg, hdiff]
  exact posSemidef_vecInner_re_nonneg hM_psd (w - wStar)

/-- Global optimality of $\mathbf{w}^\star$ for the constrained digital-combiner subproblem
(Eq. 15a) whenever the KKT complementary slackness condition $\gamma_w (\|\mathbf{w}^\star\|^2
- 1) = 0$ holds (e.g., $\|\mathbf{w}^\star\|^2 = 1$ or $\gamma_w = 0$). -/
theorem surrogateRadarObj_le_wStationaryPoint_of_kkt {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    {κr : ℝ} (hκr : 0 < κr) (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 ≤ σnSq) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) {ur : Ns → ℂ}
    (hur : ur ≠ 0) {γw : ℝ} (hγw : 0 ≤ γw)
    (hdet : IsUnit (wQuadMat σclSq Ac σnSq WRF F +
      (scaledLagrangeMul κr ur γw : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ)).det)
    (hcomp : γw * (vecNormSq (wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw) - 1) = 0)
    {w : Fin Nrf → ℂ} (hw : IsUnitNormVec w) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur ≤
      surrogateRadarObj κr σt AR σclSq Ac σnSq
        (wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw) WRF F ur := by
  have hlag := wLagrangian_stationary_le hκr σt AR hσcl Ac hσn WRF F hur hγw hdet w
  rw [wLagrangian_def, wLagrangian_def, hcomp, add_zero] at hlag
  have hpen : γw * (vecNormSq w - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hγw (sub_nonpos.mpr hw.vecNormSq_le_one)
  linarith

/-- Spectral sum $\sum_{i=1}^{N_{RF}^r} \frac{|\mathbf{v}_{w,i}^\mathrm{H}\mathbf{a}_w|^2}
{(\lambda_{w,i} + \tilde{\gamma}_w)^2}$ using Mathlib's `Matrix.IsHermitian.eigenvectorUnitary`
and `Matrix.IsHermitian.eigenvalues` (repaired Eq. 20). -/
noncomputable def spectralNormSqSum {Nrf : ℕ} {B : Matrix (Fin Nrf) (Fin Nrf) ℂ}
    (hB : B.IsHermitian) (a : Fin Nrf → ℂ) (γ : ℝ) : ℝ :=
  ∑ i : Fin Nrf,
    Complex.normSq (vecInner (fun r ↦ (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) a) /
      (hB.eigenvalues i + γ) ^ 2

theorem spectralNormSqSum_def {Nrf : ℕ} {B : Matrix (Fin Nrf) (Fin Nrf) ℂ} (hB : B.IsHermitian)
    (a : Fin Nrf → ℂ) (γ : ℝ) :
    spectralNormSqSum hB a γ =
      ∑ i : Fin Nrf,
        Complex.normSq (vecInner (fun r ↦ (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) a) /
          (hB.eigenvalues i + γ) ^ 2 := by rfl

private theorem hermitian_add_smul_inv_mulVec_normSq {Nrf : ℕ} {B : Matrix (Fin Nrf) (Fin Nrf) ℂ}
    (hB : B.IsHermitian) (a : Fin Nrf → ℂ) {γ : ℝ}
    (hreg : ∀ i : Fin Nrf, hB.eigenvalues i + γ ≠ 0) :
    vecNormSq ((B + (γ : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ))⁻¹ *ᵥ a) =
      spectralNormSqSum hB a γ := by
  let U : Matrix (Fin Nrf) (Fin Nrf) ℂ := hB.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  let d : Fin Nrf → ℂ := fun i ↦ ((hB.eigenvalues i + γ : ℝ) : ℂ)
  let dInv : Fin Nrf → ℂ := fun i ↦ (((hB.eigenvalues i + γ : ℝ)⁻¹) : ℂ)
  have hd_mul : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hreg i))
    · rfl
  have hspec : B = U * Matrix.diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.spectral_theorem
  have hshift : B + (γ : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ) = U * Matrix.diagonal d * Uᴴ := by
    rw [hspec]
    have hdiag : Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) +
          (γ : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ) := by
      ext i j; simp only [d, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Complex.ofReal_add]; split_ifs <;> simp
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU_mul_star]
  have hinv : (B + (γ : ℂ) • (1 : Matrix (Fin Nrf) (Fin Nrf) ℂ))⁻¹ =
      U * Matrix.diagonal dInv * Uᴴ := by
    rw [hshift]; refine Matrix.inv_eq_right_inv ?_
    calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal dInv * Uᴴ)
        = U * (Matrix.diagonal d * ((Uᴴ * U) * Matrix.diagonal dInv)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_star_mul, Matrix.one_mul, hd_mul, Matrix.mul_one, hU_mul_star]
  have hunit_norm : ∀ y : Fin Nrf → ℂ, vecNormSq (U *ᵥ y) = vecNormSq y := fun y ↦ by
    rw [← vecInner_self_re, vecInner_mulVec, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec,
      vecInner_self_re]
  rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hunit_norm, vecNormSq_def,
    spectralNormSqSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happly : (Matrix.diagonal dInv *ᵥ (Uᴴ *ᵥ a)) i =
      (((hB.eigenvalues i + γ : ℝ)⁻¹) : ℂ) *
        vecInner (fun r ↦ (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dInv, U, vecInner_apply,
      Matrix.conjTranspose_apply]
  rw [happly, map_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← sq, div_eq_mul_inv, mul_comm]

/-- Repaired Eq. (20): squared norm of $\mathbf{w}^\star$ in the eigenbasis of
$\mathbf{B}_w$ with prefactor $1 / \|\mathbf{u}_r\|^4$ and scaled multiplier $\tilde{\gamma}_w$. -/
theorem vecNormSq_wStationaryPoint_eq_spectral {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) {ur : Ns → ℂ} (hur : ur ≠ 0) (γw : ℝ)
    (hreg : ∀ i : Fin Nrf,
      (wQuadMat_isHermitian σclSq Ac σnSq WRF F).eigenvalues i + scaledLagrangeMul κr ur γw ≠ 0) :
    vecNormSq (wStationaryPoint κr σt AR σclSq Ac σnSq WRF F ur γw) =
      (1 / (vecNormSq ur) ^ 2) *
        spectralNormSqSum (wQuadMat_isHermitian σclSq Ac σnSq WRF F)
          (wLinearVec σt AR WRF F ur) (scaledLagrangeMul κr ur γw) := by
  have hunorm : vecNormSq ur ≠ 0 := ((vecNormSq_pos_iff ur).mpr hur).ne'
  rw [wStationaryPoint_def, vecNormSq_smul, ← Complex.ofReal_inv, Complex.normSq_ofReal,
    hermitian_add_smul_inv_mulVec_normSq _ _ hreg]
  field_simp [hunorm]

/-- Monotonicity of `spectralNormSqSum` on $(0, \infty)$ when $\mathbf{B}_w \succeq 0$
(justifying bisection search for $\gamma_w > 0$). -/
theorem spectralNormSqSum_antitoneOn {Nrf : ℕ} {B : Matrix (Fin Nrf) (Fin Nrf) ℂ}
    (hB : B.IsHermitian) (heig : ∀ i : Fin Nrf, 0 ≤ hB.eigenvalues i) (a : Fin Nrf → ℂ) :
    AntitoneOn (spectralNormSqSum hB a) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  rw [spectralNormSqSum_def, spectralNormSqSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos1 : 0 < hB.eigenvalues i + γ₁ := add_pos_of_nonneg_of_pos (heig i) hγ₁
  have hpos2 : 0 < hB.eigenvalues i + γ₂ := add_pos_of_nonneg_of_pos (heig i) hγ₂
  exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) (sq_pos_of_pos hpos1) (by nlinarith)

/-- Counterexample to the printed Eq. (20) spectral norm-squared formula: when
$\|\mathbf{u}_r\| \neq 1$ (specifically $N_r = N_{RF}^r = N_t = L = 1$, $\mathbf{B}_w =
\mathbf{I}_1$, $\mathbf{u}_r = [2]^\mathrm{T}$, $\gamma_w = 0$), the paper's unscaled spectral sum
$\sum_i |\mathbf{v}_{w,i}^\mathrm{H}\mathbf{a}_w|^2 / (\lambda_{w,i} + \gamma_w)^2$ equals $4$,
whereas $\|\mathbf{w}^\star\|^2 = 1/4$. -/
theorem paperPrintedEq20_normSq_counterexample :
    ∃ (AR : Matrix (Fin 1) (Fin 1) ℂ) (σclSq : Fin 1 → ℝ)
      (Ac : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) (WRF : Matrix (Fin 1) (Fin 1) ℂ)
      (F : Matrix (Fin 1) (Fin 1) ℂ) (ur : Fin 1 → ℂ),
      ur ≠ 0 ∧
      vecNormSq (wStationaryPoint 1 1 AR σclSq Ac 1 WRF F ur 0) = 1 / 4 ∧
      spectralNormSqSum (wQuadMat_isHermitian σclSq Ac 1 WRF F)
        (wLinearVec 1 AR WRF F ur) 0 = 4 := by
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  let ur : Fin 1 → ℂ := fun _ ↦ 2
  refine ⟨I1, fun _ ↦ 0, fun _ ↦ 0, I1, I1, ur, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; simp [ur] at h0
  · have hBw : wQuadMat (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ))
        1 I1 I1 = I1 := by ext i j; fin_cases i; fin_cases j; simp [wQuadMat, I1]
    have haw : wLinearVec 1 I1 I1 I1 ur = ur := by ext i; fin_cases i; simp [wLinearVec, I1, ur]
    have hur_norm : vecNormSq ur = 4 := by rw [vecNormSq_def]; simp [ur]; norm_num
    rw [wStationaryPoint_def, hBw, haw, scaledLagrangeMul_def, hur_norm]
    simp only [zero_div, Complex.ofReal_zero, zero_smul, add_zero, I1, inv_one,
      Matrix.one_mulVec, vecNormSq_smul, ← Complex.ofReal_inv, Complex.normSq_ofReal]
    rw [hur_norm]; norm_num
  · set hB := wQuadMat_isHermitian (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) 1 I1 I1
    let U : Matrix (Fin 1) (Fin 1) ℂ := hB.eigenvectorUnitary
    have hU00 : Complex.normSq (U 0 0) = 1 := by
      have hre := congrArg Complex.re
        (congrFun (congrFun (Unitary.coe_star_mul_self hB.eigenvectorUnitary) 0) 0)
      simp only [U, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.normSq_apply] at hre ⊢
      linarith
    have hspec00 := congrFun (congrFun hB.spectral_theorem 0) 0
    have hBw00 : wQuadMat (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) 1 I1 I1 0 0 = 1 := by simp [wQuadMat, I1]
    rw [hBw00, Unitary.conjStarAlgAut_apply] at hspec00
    change (1 : ℂ) = (U * Matrix.diagonal (fun x ↦ (hB.eigenvalues x : ℂ)) * Uᴴ) 0 0 at hspec00
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte] at hspec00
    have heig0 : hB.eigenvalues 0 = 1 := by
      have hre := congrArg Complex.re hspec00
      have hmul : (U 0 0 * (hB.eigenvalues 0 : ℂ) * star (U 0 0)).re =
          Complex.normSq (U 0 0) * hB.eigenvalues 0 := by
        simp [Complex.mul_re, Complex.normSq_apply]; ring
      rw [hmul, hU00, one_mul, Complex.one_re] at hre; exact hre.symm
    have haw0 : wLinearVec 1 I1 I1 I1 ur 0 = 2 := by simp [wLinearVec, I1, ur]
    rw [spectralNormSqSum_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_zero, heig0,
      one_pow, div_one, vecInner_apply, haw0, map_mul]
    change Complex.normSq (star (U 0 0)) * Complex.normSq (2 : ℂ) = 4
    rw [Complex.star_def, Complex.normSq_conj, hU00, one_mul]; norm_num [Complex.normSq_apply]

/-! ### Section III.B — Update of the Analog Combiner $\mathbf{W}_{RF}^{(t+1)}$ on the CCM -/

/-- General Kronecker quadratic form identity $\mathrm{vec}(\mathbf{X})^\mathrm{H}
(\mathbf{A} \otimes \mathbf{B}) \mathrm{vec}(\mathbf{X}) = \sum_{j_1, j_2} A_{j_1, j_2}
\mathbf{x}_{j_1}^\mathrm{H} \mathbf{B} \mathbf{x}_{j_2}$. -/
private theorem vecInner_kronecker_vecMat {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) (X : Matrix m n ℂ) :
    vecInner (vecMat X) ((A ⊗ₖ B) *ᵥ vecMat X) =
      ∑ j₁ : n, ∑ j₂ : n, A j₁ j₂ * vecInner (precoderCol X j₁) (B *ᵥ precoderCol X j₂) := by
  simp only [vecInner_apply, Fintype.sum_prod_type, vecMat_apply, Matrix.mulVec, dotProduct,
    Matrix.kronecker_apply, precoderCol_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ by ring

/-- Linear coefficient vector $\mathbf{a}_{w_{RF}} = \sigma_t \mathrm{vec}(\mathbf{A}_R
\mathbf{F} \mathbf{u}_r \mathbf{w}^\mathrm{H})$ in Eq. (22). -/
def wRfLinearVec {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ)
    (w : Fin Nrf → ℂ) : Fin Nrf × Fin Nr → ℂ :=
  (σt : ℂ) • vecMat (outerProd (AR *ᵥ (F *ᵥ ur)) w)

theorem wRfLinearVec_def {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ)
    (w : Fin Nrf → ℂ) :
    wRfLinearVec σt AR F ur w = (σt : ℂ) • vecMat (outerProd (AR *ᵥ (F *ᵥ ur)) w) := by rfl

/-- Quadratic matrix $\mathbf{B}_{w_{RF}} = (\mathbf{w}\mathbf{w}^\mathrm{H})^\mathrm{T} \otimes
\mathbf{R}_{CN}$ in Eq. (22). -/
def wRfQuadMat {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : Matrix (Fin Nrf × Fin Nr) (Fin Nrf × Fin Nr) ℂ :=
  (outerProd w w)ᵀ ⊗ₖ clutterNoiseCov σclSq Ac σnSq F

theorem wRfQuadMat_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) :
    wRfQuadMat σclSq Ac σnSq w F =
      (outerProd w w)ᵀ ⊗ₖ clutterNoiseCov σclSq Ac σnSq F := by rfl

@[simp] theorem wRfQuadMat_conjTranspose {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ)
    (w : Fin Nrf → ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (wRfQuadMat σclSq Ac σnSq w F)ᴴ = wRfQuadMat σclSq Ac σnSq w F := by
  have houter : (outerProd w w)ᵀᴴ = (outerProd w w)ᵀ := by
    ext i j
    simp [outerProd_apply, mul_comm]
  rw [wRfQuadMat_def, Matrix.conjTranspose_kronecker, houter, clutterNoiseCov_conjTranspose]

theorem wRfQuadMat_isHermitian {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) : (wRfQuadMat σclSq Ac σnSq w F).IsHermitian :=
  wRfQuadMat_conjTranspose σclSq Ac σnSq w F

theorem wRfQuadMat_posSemidef {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 ≤ σnSq) (w : Fin Nrf → ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (wRfQuadMat σclSq Ac σnSq w F).PosSemidef := by
  have houter_eq : (outerProd w w)ᵀ = Matrix.vecMulVec (star w) (star (star w)) := by
    ext i j
    simp [outerProd_apply, Matrix.vecMulVec_apply, mul_comm]
  have houter : (outerProd w w)ᵀ.PosSemidef := by
    rw [houter_eq]
    exact Matrix.posSemidef_vecMulVec_self_star (star w)
  have hcl : (∑ l : Fin L, (σclSq l : ℂ) • (Ac l * F * Fᴴ * (Ac l)ᴴ)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun l _ ↦ ?_
    have hprod : Ac l * F * Fᴴ * (Ac l)ᴴ = (Ac l * F) * (Ac l * F)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.mpr (hσcl l))
  have hnoise : ((σnSq : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσn)
  have hcov : (clutterNoiseCov σclSq Ac σnSq F).PosSemidef := by
    rw [clutterNoiseCov_def]
    exact hcl.add hnoise
  rw [wRfQuadMat_def]
  exact houter.kronecker hcov

private theorem vecInner_vecMat_wRfLinearVec {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    vecInner (vecMat WRF) (wRfLinearVec σt AR F ur w) =
      (σt : ℂ) * vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur))) := by
  rw [wRfLinearVec_def, vecInner_smul_right]
  refine congrArg ((σt : ℂ) * ·) ?_
  simp only [vecInner_apply, Fintype.sum_prod_type, vecMat_apply, outerProd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_mulVec_apply, vecInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [precoderCol_apply]; ring

private theorem vecInner_vecMat_wRfQuadMat {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    vecInner (vecMat WRF) (wRfQuadMat σclSq Ac σnSq w F *ᵥ vecMat WRF) =
      vecInner (WRF *ᵥ w) (clutterNoiseCov σclSq Ac σnSq F *ᵥ (WRF *ᵥ w)) := by
  rw [wRfQuadMat_def, vecInner_kronecker_vecMat]
  conv_rhs => rw [mulVec_eq_sum_smul_precoderCol WRF w, vecInner_sum_left, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [vecInner_smul_left, vecInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Matrix.mulVec_smul, vecInner_smul_right, Matrix.transpose_apply, outerProd_apply]; ring

/-- Quadratic reformulation of $\mathcal{F}_R$ in $\mathbf{w}_{RF} = \mathrm{vec}(\mathbf{W}_{RF})$
(Eq. 21). -/
theorem surrogateRadarObj_eq_wRf_quadratic {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * (vecInner (vecMat WRF) (wRfLinearVec σt AR F ur w)).re -
        κr * vecNormSq ur *
          (vecInner (vecMat WRF) (wRfQuadMat σclSq Ac σnSq w F *ᵥ vecMat WRF)).re := by
  rw [surrogateRadarObj_eq_paper_form, vecInner_vecMat_wRfLinearVec, vecInner_vecMat_wRfQuadMat,
    vecInner_clutterNoiseCov_eq_clutterPlusNoise]

/-- Complex circle manifold $\mathcal{M} = \{\mathbf{z} \in \mathbb{C}^\iota : |z_p|^2 = 1\}$. -/
def IsComplexCircleVec {ι : Type*} (z : ι → ℂ) : Prop :=
  ∀ p : ι, Complex.normSq (z p) = 1

theorem isComplexCircleVec_iff {ι : Type*} {z : ι → ℂ} :
    IsComplexCircleVec z ↔ ∀ p : ι, Complex.normSq (z p) = 1 := by rfl

theorem isComplexCircleVec_vecMat_iff {Nr Nrf : ℕ} (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) :
    IsComplexCircleVec (vecMat WRF) ↔ IsUnitModulusMatrix WRF := by
  rw [isComplexCircleVec_iff, isUnitModulusMatrix_iff]
  refine ⟨fun h i j ↦ ?_, fun h p ↦ ?_⟩
  · rw [← vecMat_apply WRF j i]; exact h (j, i)
  · rw [vecMat_apply WRF p.1 p.2]; exact h p.2 p.1

/-- Tangent space $\mathcal{T}_{\mathbf{w}_{RF}}\mathcal{M} = \{\mathbf{x} \in \mathbb{C}^\iota :
\Re(\mathbf{x} \circ \mathbf{w}_{RF}^*) = \mathbf{0}\}$ of the complex circle manifold
(repaired Eq. 23). -/
def InCCMTangentSpace {ι : Type*} (wRF x : ι → ℂ) : Prop :=
  ∀ p : ι, (x p * star (wRF p)).re = 0

theorem inCCMTangentSpace_iff {ι : Type*} {wRF x : ι → ℂ} :
    InCCMTangentSpace wRF x ↔ ∀ p : ι, (x p * star (wRF p)).re = 0 := by rfl

theorem InCCMTangentSpace.neg {ι : Type*} {wRF x : ι → ℂ} (hx : InCCMTangentSpace wRF x) :
    InCCMTangentSpace wRF (-x) := by
  rw [inCCMTangentSpace_iff] at hx ⊢
  intro p; rw [Pi.neg_apply, neg_mul, Complex.neg_re, hx p, neg_zero]

/-- Euclidean gradient $\nabla\mathcal{G}_w(\mathbf{w}_{RF}) = -2\kappa_r \mathbf{a}_{w_{RF}} +
2\kappa_r \|\mathbf{u}_r\|^2 \mathbf{B}_{w_{RF}}\mathbf{w}_{RF}$ of $-\mathcal{F}_R$ in Eq. (24). -/
def wRfEuclideanGrad {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (wRF : Fin Nrf × Fin Nr → ℂ) :
    Fin Nrf × Fin Nr → ℂ :=
  ((-2 * κr : ℝ) : ℂ) • wRfLinearVec σt AR F ur w +
    ((2 * κr * vecNormSq ur : ℝ) : ℂ) • (wRfQuadMat σclSq Ac σnSq w F *ᵥ wRF)

theorem wRfEuclideanGrad_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (wRF : Fin Nrf × Fin Nr → ℂ) :
    wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF =
      ((-2 * κr : ℝ) : ℂ) • wRfLinearVec σt AR F ur w +
        ((2 * κr * vecNormSq ur : ℝ) : ℂ) • (wRfQuadMat σclSq Ac σnSq w F *ᵥ wRF) := by rfl

theorem half_hermQuadLinearCLM_wRfEuclideanGrad_apply {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (wRF h : Fin Nrf × Fin Nr → ℂ) :
    ((1 / 2 : ℝ) • PaperLib.Matrix.hermQuadLinearCLM
      (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF)) h =
      (vecInner h (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF)).re := by
  simp only [smul_apply, smul_eq_mul, PaperLib.Matrix.hermQuadLinearCLM_apply,
    RCLike.re_to_complex, vecInner_def]
  ring

/-- Exact `ℝ`-Fréchet derivative of the negative quadratic radar surrogate $-\mathcal{G}_w$ in
Eq. (24), verifying `wRfEuclideanGrad`. -/
theorem hasFDerivAt_neg_wRfQuadratic {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (wRF : Fin Nrf × Fin Nr → ℂ) :
    HasFDerivAt
      (fun z : Fin Nrf × Fin Nr → ℂ ↦
        -(2 * κr * (vecInner z (wRfLinearVec σt AR F ur w)).re -
          κr * vecNormSq ur *
            (vecInner z (wRfQuadMat σclSq Ac σnSq w F *ᵥ z)).re))
      ((1 / 2 : ℝ) • PaperLib.Matrix.hermQuadLinearCLM
        (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF))
      wRF := by
  let b : Fin Nrf × Fin Nr → ℂ := (κr : ℂ) • wRfLinearVec σt AR F ur w
  let Q : Matrix (Fin Nrf × Fin Nr) (Fin Nrf × Fin Nr) ℂ :=
    ((κr * vecNormSq ur : ℝ) : ℂ) • wRfQuadMat σclSq Ac σnSq w F
  have hQ : Q.IsHermitian := by
    change Qᴴ = Q
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      wRfQuadMat_conjTranspose]
  have hfun :
      (fun z : Fin Nrf × Fin Nr → ℂ ↦
        -(2 * κr * (vecInner z (wRfLinearVec σt AR F ur w)).re -
          κr * vecNormSq ur *
            (vecInner z (wRfQuadMat σclSq Ac σnSq w F *ᵥ z)).re)) =
      fun z ↦ -(2 * RCLike.re (star z ⬝ᵥ b) - PaperLib.Matrix.hermQuadForm Q z) := by
    ext z
    rw [PaperLib.Matrix.hermQuadForm_def, ← vecInner_def, ← vecInner_def, vecInner_smul_right,
      Matrix.smul_mulVec, vecInner_smul_right, RCLike.re_to_complex, RCLike.re_to_complex]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hf := (PaperLib.Matrix.hasFDerivAt_two_re_dot_sub_hermQuadForm hQ b wRF).neg
  have hclm : -PaperLib.Matrix.hermQuadLinearCLM (b - Q *ᵥ wRF) =
      (1 / 2 : ℝ) • PaperLib.Matrix.hermQuadLinearCLM
        (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF) := by
    ext h
    simp only [neg_apply, smul_apply, smul_eq_mul,
      PaperLib.Matrix.hermQuadLinearCLM_apply, RCLike.re_to_complex, wRfEuclideanGrad_def, b, Q,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hfun, ← hclm]
  exact hf

/-- Riemannian gradient on the complex circle manifold $\mathcal{M}$: orthogonal projection
$\mathrm{grad}\,\mathcal{G}_w(\mathbf{w}_{RF}) = \nabla\mathcal{G}_w(\mathbf{w}_{RF}) -
\Re(\nabla\mathcal{G}_w(\mathbf{w}_{RF}) \circ \mathbf{w}_{RF}^*) \circ \mathbf{w}_{RF}$
(repaired Eq. 24). -/
def riemannianGradCCM {ι : Type*} (wRF gradEuc : ι → ℂ) : ι → ℂ :=
  fun p ↦ gradEuc p - (((gradEuc p * star (wRF p)).re : ℝ) : ℂ) * wRF p

theorem riemannianGradCCM_def {ι : Type*} (wRF gradEuc : ι → ℂ) :
    riemannianGradCCM wRF gradEuc =
      fun p ↦ gradEuc p - (((gradEuc p * star (wRF p)).re : ℝ) : ℂ) * wRF p := by rfl

/-- Orthogonal projection `riemannianGradCCM` always lies in $\mathcal{T}_{\mathbf{w}_{RF}}
\mathcal{M}$ whenever $\mathbf{w}_{RF} \in \mathcal{M}$. -/
theorem riemannianGradCCM_mem_tangentSpace {ι : Type*} {wRF : ι → ℂ}
    (hwRF : IsComplexCircleVec wRF) (gradEuc : ι → ℂ) :
    InCCMTangentSpace wRF (riemannianGradCCM wRF gradEuc) := by
  intro p
  rw [riemannianGradCCM_def, sub_mul, mul_assoc, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, hwRF p]
  simp [Complex.sub_re]

/-- Counterexample to the printed un-conjugated CCM formula (Eqs. 23–24):
at $\mathbf{w}_{RF} = \mathrm{i}
\mathbf{1} \in \mathcal{M}$ with $\nabla\mathcal{G}_w = \mathrm{i}\mathbf{1}$, the paper's
un-conjugated formula $\nabla\mathcal{G}_w - \Re(\nabla\mathcal{G}_w \circ \mathbf{w}_{RF}) \circ
\mathbf{w}_{RF} = 2\mathrm{i}\mathbf{1}$ fails `InCCMTangentSpace`, whereas `riemannianGradCCM`
gives $\mathbf{0} \in \mathcal{T}_{\mathbf{w}_{RF}}\mathcal{M}$. -/
theorem paperPrintedCCMTangent_counterexample :
    ∃ (wRF gradEuc : Fin 1 → ℂ),
      IsComplexCircleVec wRF ∧
      InCCMTangentSpace wRF (riemannianGradCCM wRF gradEuc) ∧
      ¬ InCCMTangentSpace wRF
        (fun p ↦ gradEuc p - (((gradEuc p * wRF p).re : ℝ) : ℂ) * wRF p) := by
  let wRF : Fin 1 → ℂ := fun _ ↦ Complex.I
  have hwRF : IsComplexCircleVec wRF := by intro p; simp [wRF, Complex.normSq_I]
  refine ⟨wRF, wRF, hwRF, riemannianGradCCM_mem_tangentSpace hwRF wRF, ?_⟩
  intro htan
  have h0 := htan 0
  simp only [wRF, Complex.I_mul_I, Complex.neg_re, Complex.one_re, Complex.ofReal_neg,
    Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add, Complex.star_def, Complex.conj_I] at h0
  have hre : ((Complex.I + Complex.I) * -Complex.I).re = 2 := by
    calc ((Complex.I + Complex.I) * -Complex.I).re = (-(2 * (Complex.I * Complex.I))).re := by
          ring_nf
      _ = 2 := by simp [Complex.I_mul_I]
  linarith

/-- Retraction $\mathcal{P}_{\mathbf{w}_{RF}}(\beta\mathbf{d})_p = \frac{w_{RF, p} + \beta d_p}
{\|w_{RF, p} + \beta d_p\|}$ onto the complex circle manifold in Eq. (25). -/
noncomputable def ccmRetraction {ι : Type*} (wRF d : ι → ℂ) (β : ℝ) : ι → ℂ :=
  fun p ↦
    ((Real.sqrt (Complex.normSq (wRF p + (β : ℂ) * d p)) : ℝ) : ℂ)⁻¹ *
      (wRF p + (β : ℂ) * d p)

theorem ccmRetraction_def {ι : Type*} (wRF d : ι → ℂ) (β : ℝ) :
    ccmRetraction wRF d β =
      fun p ↦
        ((Real.sqrt (Complex.normSq (wRF p + (β : ℂ) * d p)) : ℝ) : ℂ)⁻¹ *
          (wRF p + (β : ℂ) * d p) := by rfl

/-- For any $\mathbf{w}_{RF} \in \mathcal{M}$, tangent direction $\mathbf{d} \in
\mathcal{T}_{\mathbf{w}_{RF}}\mathcal{M}$, and step size $\beta \in \mathbb{R}$, the retraction
$\mathcal{P}_{\mathbf{w}_{RF}}(\beta\mathbf{d})$ is well-defined and lies on $\mathcal{M}$. -/
theorem ccmRetraction_mem_ccm {ι : Type*} {wRF d : ι → ℂ} (hwRF : IsComplexCircleVec wRF)
    (hd : InCCMTangentSpace wRF d) (β : ℝ) :
    IsComplexCircleVec (ccmRetraction wRF d β) := by
  intro p
  have hw := hwRF p
  have ht := hd p
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hw ht
  have hnormSq : Complex.normSq (wRF p + (β : ℂ) * d p) = 1 + β ^ 2 * Complex.normSq (d p) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    calc ((wRF p).re + (β * (d p).re - 0 * (d p).im)) *
            ((wRF p).re + (β * (d p).re - 0 * (d p).im)) +
          ((wRF p).im + (β * (d p).im + 0 * (d p).re)) *
            ((wRF p).im + (β * (d p).im + 0 * (d p).re))
        = ((wRF p).re * (wRF p).re + (wRF p).im * (wRF p).im) +
            2 * β * ((d p).re * (wRF p).re - (d p).im * -(wRF p).im) +
            β ^ 2 * ((d p).re * (d p).re + (d p).im * (d p).im) := by ring
      _ = 1 + β ^ 2 * ((d p).re * (d p).re + (d p).im * (d p).im) := by rw [hw, ht]; ring
  have hpos : 0 < Complex.normSq (wRF p + (β : ℂ) * d p) := by
    rw [hnormSq]
    have : 0 ≤ β ^ 2 * Complex.normSq (d p) := mul_nonneg (sq_nonneg β) (Complex.normSq_nonneg _)
    linarith
  rw [ccmRetraction_def, map_mul, ← Complex.ofReal_inv, Complex.normSq_ofReal, ← mul_inv,
    Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- One Riemannian gradient-retraction iteration of Algorithm 1:
$\mathbf{w}_{RF}^{(t,m+1)} = \mathcal{P}_{\mathbf{w}_{RF}^{(t,m)}}(-\beta^{(m)}
\boldsymbol{\eta}(\mathbf{w}_{RF}^{(t,m)}))$. -/
noncomputable def ccmGradientStep {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (β : ℝ) (wRF : Fin Nrf × Fin Nr → ℂ) :
    Fin Nrf × Fin Nr → ℂ :=
  ccmRetraction wRF
    (-riemannianGradCCM wRF (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur wRF)) β

/-- Every iteration of Algorithm 1 preserves membership in the complex circle manifold
$\mathcal{M}$. -/
theorem ccmGradientStep_mem_ccm {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (κr σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (β : ℝ) {wRF : Fin Nrf × Fin Nr → ℂ}
    (hwRF : IsComplexCircleVec wRF) :
    IsComplexCircleVec (ccmGradientStep κr σt AR σclSq Ac σnSq w F ur β wRF) :=
  ccmRetraction_mem_ccm hwRF (riemannianGradCCM_mem_tangentSpace hwRF _).neg β

/-! ### Section III.C — Vectorized QCQP Reformulation for the Transmit Precoder
$\mathbf{F}^{(t+1)}$ -/

/-- Linear coefficient vector $\mathbf{a}_F = \sigma_t \mathrm{vec}(\mathbf{A}_R^\mathrm{H}
\mathbf{W}_{RF}\mathbf{w}\mathbf{u}_r^\mathrm{H})$ in Eq. (27). -/
def fRadarLinearVec {Nr Nrf Nt : ℕ} {Ns : Type*} (σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (w : Fin Nrf → ℂ) (ur : Ns → ℂ) : Ns × Fin Nt → ℂ :=
  (σt : ℂ) • vecMat (outerProd (ARᴴ *ᵥ (WRF *ᵥ w)) ur)

theorem fRadarLinearVec_def {Nr Nrf Nt : ℕ} {Ns : Type*} (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (w : Fin Nrf → ℂ)
    (ur : Ns → ℂ) :
    fRadarLinearVec σt AR WRF w ur =
      (σt : ℂ) • vecMat (outerProd (ARᴴ *ᵥ (WRF *ᵥ w)) ur) := by rfl

/-- Quadratic clutter matrix $\mathbf{B}_F = \mathbf{I} \otimes \sum_{l=1}^L \sigma_{c,l}^2
\mathbf{A}_{c,l}^\mathrm{H}\mathbf{W}_{RF}\mathbf{w}\mathbf{w}^\mathrm{H}\mathbf{W}_{RF}^\mathrm{H}
\mathbf{A}_{c,l}$ in Eq. (27). -/
def fRadarQuadMat {Nr Nrf Nt L : ℕ} {Ns : Type*} [DecidableEq Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (w : Fin Nrf → ℂ) : Matrix (Ns × Fin Nt) (Ns × Fin Nt) ℂ :=
  (1 : Matrix Ns Ns ℂ) ⊗ₖ
    ∑ l : Fin L, (σclSq l : ℂ) •
      outerProd ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))

theorem fRadarQuadMat_def {Nr Nrf Nt L : ℕ} {Ns : Type*} [DecidableEq Ns] (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (w : Fin Nrf → ℂ) :
    fRadarQuadMat σclSq Ac WRF w =
      (1 : Matrix Ns Ns ℂ) ⊗ₖ
        ∑ l : Fin L, (σclSq l : ℂ) •
          outerProd ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) := by rfl

@[simp] theorem fRadarQuadMat_conjTranspose {Nr Nrf Nt L : ℕ} {Ns : Type*} [DecidableEq Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (w : Fin Nrf → ℂ) :
    (fRadarQuadMat (Ns := Ns) σclSq Ac WRF w)ᴴ = fRadarQuadMat σclSq Ac WRF w := by
  rw [fRadarQuadMat_def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, outerProd_conjTranspose]

theorem fRadarQuadMat_isHermitian {Nr Nrf Nt L : ℕ} {Ns : Type*} [DecidableEq Ns]
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (w : Fin Nrf → ℂ) :
    (fRadarQuadMat (Ns := Ns) σclSq Ac WRF w).IsHermitian :=
  fRadarQuadMat_conjTranspose σclSq Ac WRF w

theorem fRadarQuadMat_posSemidef {Nr Nrf Nt L : ℕ} {Ns : Type*} [Finite Ns] [DecidableEq Ns]
    {σclSq : Fin L → ℝ} (hσcl : ∀ l : Fin L, 0 ≤ σclSq l)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (w : Fin Nrf → ℂ) :
    (fRadarQuadMat (Ns := Ns) σclSq Ac WRF w).PosSemidef := by
  have hsum : (∑ l : Fin L, (σclSq l : ℂ) •
      outerProd ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun l _ ↦ ?_
    rw [outerProd_eq_vecMulVec]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (hσcl l))
  rw [fRadarQuadMat_def]
  exact Matrix.PosSemidef.one.kronecker hsum

private theorem vecInner_fRadarLinearVec_vecMat {Nr Nrf Nt : ℕ} {Ns : Type*} [Fintype Ns] (σt : ℝ)
    (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    vecInner (fRadarLinearVec σt AR WRF w ur) (vecMat F) =
      (σt : ℂ) * vecInner w (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur))) := by
  rw [fRadarLinearVec_def, vecInner_smul_left, Complex.star_def, Complex.conj_ofReal]
  refine congrArg ((σt : ℂ) * ·) ?_
  rw [vecInner_vecMat, outerProd_conjTranspose, Matrix.trace, mulVec_eq_sum_smul_precoderCol F ur,
    Matrix.mulVec_sum, Matrix.mulVec_sum, vecInner_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec_smul, Matrix.mulVec_smul,
    vecInner_smul_right, vecInner_conjTranspose_mulVec WRF w (AR *ᵥ precoderCol F j),
    vecInner_mulVec AR (WRF *ᵥ w) (precoderCol F j), vecInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [outerProd_apply, precoderCol_apply]; ring

private theorem vecInner_vecMat_fRadarQuadMat {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    [DecidableEq Ns] (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ)
    (w : Fin Nrf → ℂ) (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    (vecInner (vecMat F) (fRadarQuadMat σclSq Ac WRF w *ᵥ vecMat F)).re =
      radarClutterPower σclSq Ac w WRF F := by
  rw [fRadarQuadMat_def, vecInner_kronecker_vecMat, radarClutterPower_def]
  have hinner :
      (∑ j₁ : Ns, ∑ j₂ : Ns, (1 : Matrix Ns Ns ℂ) j₁ j₂ *
        vecInner (precoderCol F j₁)
          ((∑ l : Fin L, (σclSq l : ℂ) •
            outerProd ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))) *ᵥ precoderCol F j₂)) =
      ∑ l : Fin L, (σclSq l : ℂ) *
        (vecNormSq (Fᴴ *ᵥ ((Ac l)ᴴ *ᵥ (WRF *ᵥ w))) : ℂ) := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.sum_mulVec, Matrix.smul_mulVec, vecInner_sum_right, vecInner_smul_right,
      vecInner_outerProd_mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, vecNormSq_conjTranspose_mulVec, Complex.ofReal_sum]
    refine congrArg ((σclSq l : ℂ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_comm, ← star_vecInner ((Ac l)ᴴ *ᵥ (WRF *ᵥ w)) (precoderCol F j), Complex.star_def,
      Complex.mul_conj]
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Vectorized quadratic reformulation of $\mathcal{F}_R$ in $\mathbf{f} = \mathrm{vec}(\mathbf{F})$
(Eq. 26). -/
theorem surrogateRadarObj_eq_F_quadratic {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    [DecidableEq Ns] (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      2 * κr * (vecInner (fRadarLinearVec σt AR WRF w ur) (vecMat F)).re -
        κr * vecNormSq ur *
          (vecInner (vecMat F) (fRadarQuadMat σclSq Ac WRF w *ᵥ vecMat F)).re -
        κr * vecNormSq ur * radarNoisePower σnSq w WRF := by
  rw [surrogateRadarObj_eq_paper_form, vecInner_fRadarLinearVec_vecMat,
    vecInner_vecMat_fRadarQuadMat, radarClutterPlusNoisePower_def]
  ring

/-- Linear coefficient vector $\mathbf{a}_{F_k} = u_k^* \mathbf{e}_k \otimes \mathbf{h}_{c,k}$
for the $k$-th communication surrogate in Eq. (29). -/
def fCommLinearVec {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    (Fin K ⊕ Fin NsR) × Fin Nt → ℂ :=
  fun p ↦ if p.1 = (Sum.inl k : Fin K ⊕ Fin NsR) then star uk * hck p.2 else (0 : ℂ)

theorem fCommLinearVec_def {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    fCommLinearVec hck uk k =
      fun p ↦ if p.1 = (Sum.inl k : Fin K ⊕ Fin NsR) then star uk * hck p.2 else (0 : ℂ) := by
  rfl

/-- Repaired quadratic matrix $\mathbf{B}_{F_k} = |u_k|^2 \mathrm{diag}(\mathbf{1} - \mathbf{e}_k)
\otimes (\mathbf{h}_{c,k}\mathbf{h}_{c,k}^\mathrm{H})$ in Eq. (29). -/
def fCommQuadMat {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    Matrix ((Fin K ⊕ Fin NsR) × Fin Nt) ((Fin K ⊕ Fin NsR) × Fin Nt) ℂ :=
  (Complex.normSq uk : ℂ) •
    (Matrix.diagonal (fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1) ⊗ₖ
      outerProd hck hck)

theorem fCommQuadMat_def {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    fCommQuadMat hck uk k =
      (Complex.normSq uk : ℂ) •
        (Matrix.diagonal (fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1) ⊗ₖ
          outerProd hck hck) := by rfl

@[simp] theorem fCommQuadMat_conjTranspose {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ)
    (k : Fin K) : (fCommQuadMat (NsR := NsR) hck uk k)ᴴ = fCommQuadMat hck uk k := by
  rw [fCommQuadMat_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_kronecker, outerProd_conjTranspose, Matrix.diagonal_conjTranspose]
  have hdiag : star (fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1) =
      fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1 := by
    ext j; dsimp; split_ifs <;> simp
  rw [hdiag]

theorem fCommQuadMat_isHermitian {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    (fCommQuadMat (NsR := NsR) hck uk k).IsHermitian :=
  fCommQuadMat_conjTranspose hck uk k

theorem fCommQuadMat_posSemidef {Nt K NsR : ℕ} (hck : Fin Nt → ℂ) (uk : ℂ) (k : Fin K) :
    (fCommQuadMat (NsR := NsR) hck uk k).PosSemidef := by
  have hdiag : (Matrix.diagonal
      (fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun j ↦ ?_
    split_ifs <;> simp
  have houter : (outerProd hck hck).PosSemidef := by
    rw [outerProd_eq_vecMulVec]
    exact Matrix.posSemidef_vecMulVec_self_star hck
  rw [fCommQuadMat_def]
  exact (hdiag.kronecker houter).smul (Complex.zero_le_real.mpr (Complex.normSq_nonneg uk))

private theorem vecInner_fCommLinearVec_vecMat {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) (uk : ℂ) (k : Fin K) :
    vecInner (fCommLinearVec hck uk k) (vecMat F) =
      uk * vecInner hck (precoderCol (commBlock F) k) := by
  simp only [vecInner_apply, Fintype.sum_prod_type, fCommLinearVec_def, vecMat_apply,
    precoderCol_apply, commBlock_apply, Finset.mul_sum]
  have hterm : ∀ j : Fin K ⊕ Fin NsR,
      (∑ m : Fin Nt,
        star (if j = (Sum.inl k : Fin K ⊕ Fin NsR) then star uk * hck m else (0 : ℂ)) * F m j) =
      if j = (Sum.inl k : Fin K ⊕ Fin NsR) then
        ∑ m : Fin Nt, uk * (star (hck m) * F m (Sum.inl k))
      else 0 := by
    intro j; split_ifs with hj
    · subst hj; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [star_mul, star_star]; ring
    · simp
  simp_rw [hterm]; simp

private theorem vecInner_vecMat_fCommQuadMat {Nt K NsR : ℕ} (hck : Fin Nt → ℂ)
    (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) (uk : ℂ) (k : Fin K) :
    (vecInner (vecMat F) (fCommQuadMat hck uk k *ᵥ vecMat F)).re =
      Complex.normSq uk *
        (multiUserInterference hck (commBlock F) k + sensingInterference hck (radarBlock F)) := by
  rw [fCommQuadMat_def, Matrix.smul_mulVec, vecInner_smul_right, vecInner_kronecker_vecMat]
  have hdiag :
      (∑ j₁ : Fin K ⊕ Fin NsR, ∑ j₂ : Fin K ⊕ Fin NsR,
        Matrix.diagonal (fun j : Fin K ⊕ Fin NsR ↦ if j = Sum.inl k then (0 : ℂ) else 1) j₁ j₂ *
          vecInner (precoderCol F j₁) (outerProd hck hck *ᵥ precoderCol F j₂)) =
      ((multiUserInterference hck (commBlock F) k + sensingInterference hck (radarBlock F) : ℝ) :
        ℂ) := by
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, vecInner_outerProd_mulVec]
    calc (∑ j : Fin K ⊕ Fin NsR,
          if j = (Sum.inl k : Fin K ⊕ Fin NsR) then (0 : ℂ)
          else 1 * (vecInner (precoderCol F j) hck * vecInner hck (precoderCol F j)))
        = ∑ j : Fin K ⊕ Fin NsR,
            if j = (Sum.inl k : Fin K ⊕ Fin NsR) then (0 : ℂ)
            else (Complex.normSq (vecInner hck (precoderCol F j)) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · rfl
          · rw [one_mul, mul_comm, ← star_vecInner hck (precoderCol F j), Complex.star_def,
              Complex.mul_conj]
      _ = ((multiUserInterference hck (commBlock F) k +
            sensingInterference hck (radarBlock F) : ℝ) : ℂ) := by
          rw [Fintype.sum_sum_type, Complex.ofReal_add, multiUserInterference_def,
            sensingInterference_def, vecNormSq_conjTranspose_mulVec, Complex.ofReal_sum,
            Complex.ofReal_sum]
          congr 1
          · rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
            split_ifs with h; swap; · exact absurd rfl h
            rw [add_zero]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Sum.inl_injective.ne
              (Finset.ne_of_mem_erase hi)))]
            have hcol : precoderCol F (Sum.inl i) = precoderCol (commBlock F) i := by
              ext m; simp only [precoderCol_apply, commBlock_apply]
            rw [hcol]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Sum.inr_ne_inl)]
            have hcol : precoderCol F (Sum.inr r) = precoderCol (radarBlock F) r := by
              ext m; simp only [precoderCol_apply, radarBlock_apply]
            rw [hcol]
  rw [hdiag, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Vectorized quadratic reformulation of $\mathcal{F}_k(\mathbf{F}, u_k)$ in $\mathbf{f} =
\mathrm{vec}(\mathbf{F})$ (repaired Eq. 28–29). -/
theorem surrogateCommObj_eq_F_quadratic {Nt K NsR : ℕ} (κc : ℝ) (hc : Fin K → Fin Nt → ℂ)
    (σcSq : ℝ) (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) (k : Fin K) (uk : ℂ) :
    surrogateCommObj κc hc σcSq F k uk =
      2 * κc * (vecInner (fCommLinearVec (hc k) uk k) (vecMat F)).re -
        κc * (vecInner (vecMat F) (fCommQuadMat (hc k) uk k *ᵥ vecMat F)).re -
        κc * Complex.normSq uk * σcSq := by
  rw [surrogateCommObj_def, commInterferencePlusNoise_def, vecInner_fCommLinearVec_vecMat,
    vecInner_vecMat_fCommQuadMat]
  ring

/-- Counterexample to the printed rank-one $\mathbf{B}_{F_k}$ matrix (Eq. 29):
on a concrete $N_t = 1, K = 2, N_{s,R} = 1$
precoder ($\mathbf{f}_{c,0} = [0]^\mathrm{T}$, $\mathbf{f}_{c,1} = [1]^\mathrm{T}$,
$\mathbf{f}_{R,0} = [-1]^\mathrm{T}$, $u_0 = 1$, $\mathbf{h}_{c,0} = [1]^\mathrm{T}$, $\kappa_c =
1$,
$\sigma_c^2 = 1$), the paper's rank-one matrix $|u_k|^2 (\mathbf{1} - \mathbf{e}_k)(\mathbf{1} -
\mathbf{e}_k)^\mathrm{T} \otimes (\mathbf{h}_{c,k}\mathbf{h}_{c,k}^\mathrm{H})$ cancels the
interfering columns and evaluates to $-1$, whereas $\mathcal{F}_0(\mathbf{F}, u_0) = -3$. -/
theorem paperPrintedBFk_counterexample :
    ∃ (hc : Fin 2 → Fin 1 → ℂ) (F : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℂ),
      let BPrinted : Matrix ((Fin 2 ⊕ Fin 1) × Fin 1) ((Fin 2 ⊕ Fin 1) × Fin 1) ℂ :=
        (Complex.normSq (1 : ℂ) : ℂ) •
          (outerProd (fun j : Fin 2 ⊕ Fin 1 ↦ if j = Sum.inl 0 then (0 : ℂ) else 1)
            (fun j : Fin 2 ⊕ Fin 1 ↦ if j = Sum.inl 0 then (0 : ℂ) else 1) ⊗ₖ
            outerProd (hc 0) (hc 0))
      surrogateCommObj 1 hc 1 F 0 1 = -3 ∧
      2 * (1 : ℝ) * (vecInner (fCommLinearVec (hc 0) 1 0) (vecMat F)).re -
        (1 : ℝ) * (vecInner (vecMat F) (BPrinted *ᵥ vecMat F)).re -
        (1 : ℝ) * Complex.normSq (1 : ℂ) * 1 = -1 := by
  let hc : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
  let F : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
    Matrix.of fun _ j ↦
      match j with
      | Sum.inl 0 => 0
      | Sum.inl 1 => 1
      | Sum.inr 0 => -1
  refine ⟨hc, F, ?_, ?_⟩
  · simp only [surrogateCommObj_def, commInterferencePlusNoise_def, multiUserInterference_def,
      sensingInterference_def, vecInner_apply, vecNormSq_def, precoderCol_apply, commBlock_apply,
      radarBlock_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, F, hc]
    norm_num [Complex.normSq_apply]
  · simp only [vecInner_apply, Fintype.sum_prod_type, fCommLinearVec_def, vecMat_apply,
      Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.kronecker_apply, outerProd_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_sum_type,
      Fin.sum_univ_two, F, hc]
    norm_num [Complex.normSq_apply]

/-! ### Bridges to Canonical `PaperLib` Quadratic-Fractional and Oblique-Manifold Definitions -/

/-- Bridge of the digital-combiner quadratic reformulation (Eq. 16) to
`Matrix.quadFracTransform`. -/
theorem surrogateRadarObj_eq_w_quadFracTransform {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      κr *
          Matrix.quadFracTransform ((σt : ℂ) • (WRFᴴ *ᵥ (AR *ᵥ (F *ᵥ ur)))) w
            (wQuadMat σclSq Ac σnSq WRF F) -
        κr * (vecNormSq ur - 1) * (vecInner w (wQuadMat σclSq Ac σnSq WRF F *ᵥ w)).re := by
  rw [surrogateRadarObj_eq_w_quadratic, Matrix.quadFracTransform_def, wLinearVec_def,
    vecInner_def, vecInner_def, RCLike.re_to_complex, RCLike.re_to_complex]
  ring

/-- Bridge of the analog-combiner quadratic reformulation (Eq. 21) to
`Matrix.quadFracTransform`. -/
theorem surrogateRadarObj_eq_wRf_quadFracTransform {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      κr *
          Matrix.quadFracTransform (wRfLinearVec σt AR F ur w) (vecMat WRF)
            (wRfQuadMat σclSq Ac σnSq w F) -
        κr * (vecNormSq ur - 1) *
          (vecInner (vecMat WRF) (wRfQuadMat σclSq Ac σnSq w F *ᵥ vecMat WRF)).re := by
  rw [surrogateRadarObj_eq_wRf_quadratic, Matrix.quadFracTransform_def, vecInner_def, vecInner_def,
    RCLike.re_to_complex, RCLike.re_to_complex]
  ring

/-- Bridge of the transmit-precoder radar quadratic reformulation (Eq. 26) to
`Matrix.quadFracTransform`. -/
theorem surrogateRadarObj_eq_F_quadFracTransform {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    [DecidableEq Ns] (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) :
    surrogateRadarObj κr σt AR σclSq Ac σnSq w WRF F ur =
      κr *
          Matrix.quadFracTransform (fRadarLinearVec σt AR WRF w ur) (vecMat F)
            (fRadarQuadMat σclSq Ac WRF w) -
        κr * (vecNormSq ur - 1) *
          (vecInner (vecMat F) (fRadarQuadMat σclSq Ac WRF w *ᵥ vecMat F)).re -
        κr * vecNormSq ur * radarNoisePower σnSq w WRF := by
  have hre :
      (vecInner (fRadarLinearVec σt AR WRF w ur) (vecMat F)).re =
        (vecInner (vecMat F) (fRadarLinearVec σt AR WRF w ur)).re := by
    rw [← star_vecInner, Complex.star_def, Complex.conj_re]
  rw [surrogateRadarObj_eq_F_quadratic, hre, Matrix.quadFracTransform_def, vecInner_def,
    vecInner_def, RCLike.re_to_complex, RCLike.re_to_complex]
  ring

/-- Bridge of the transmit-precoder communication quadratic reformulation (Eq. 28) to
`Matrix.quadFracTransform`. -/
theorem surrogateCommObj_eq_F_quadFracTransform {Nt K NsR : ℕ} (κc : ℝ)
    (hc : Fin K → Fin Nt → ℂ) (σcSq : ℝ) (F : Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ) (k : Fin K)
    (uk : ℂ) :
    surrogateCommObj κc hc σcSq F k uk =
      κc *
          Matrix.quadFracTransform (fCommLinearVec (hc k) uk k) (vecMat F)
            (fCommQuadMat (hc k) uk k) -
        κc * Complex.normSq uk * σcSq := by
  have hre :
      (vecInner (fCommLinearVec (hc k) uk k) (vecMat F)).re =
        (vecInner (vecMat F) (fCommLinearVec (hc k) uk k)).re := by
    rw [← star_vecInner, Complex.star_def, Complex.conj_re]
  rw [surrogateCommObj_eq_F_quadratic, hre, Matrix.quadFracTransform_def, vecInner_def,
    vecInner_def, RCLike.re_to_complex, RCLike.re_to_complex]
  ring

section PaperLibObliqueBridges

open scoped InnerProductSpace

/-- Characterization of complex circle manifold membership via
`Optimization.obliqueManifold ℂ ι`. -/
theorem isComplexCircleVec_iff_mem_obliqueManifold {ι : Type*} {z : ι → ℂ} :
    IsComplexCircleVec z ↔ WithLp.toLp 2 z ∈ Optimization.obliqueManifold ℂ ι := by
  rw [isComplexCircleVec_iff, Optimization.mem_obliqueManifold_iff]
  refine forall_congr' fun p ↦ ?_
  change Complex.normSq (z p) = 1 ↔ ‖z p‖ = 1
  rw [Complex.normSq_eq_norm_sq, sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg (z p)]), fun h ↦ Or.inl h⟩

/-- Characterization of the CCM tangent space (Eq. 23) via
`Optimization.obliqueTangentSubmodule`. -/
theorem inCCMTangentSpace_iff_mem_obliqueTangentSubmodule {ι : Type*} {wRF x : ι → ℂ}
    (hwRF : IsComplexCircleVec wRF) :
    InCCMTangentSpace wRF x ↔
      WithLp.toLp 2 x ∈
        Optimization.obliqueTangentSubmodule
          ⟨WithLp.toLp 2 wRF, (isComplexCircleVec_iff_mem_obliqueManifold).mp hwRF⟩ := by
  rw [inCCMTangentSpace_iff, Optimization.mem_obliqueTangentSubmodule_iff]
  refine forall_congr' fun p ↦ ?_
  change (x p * star (wRF p)).re = 0 ↔ ⟪wRF p, x p⟫_ℝ = 0
  rw [Complex.inner, starRingEnd_apply]

/-- Identification of the CCM Riemannian gradient projection (Eq. 24) with
`Optimization.obliqueTangentProj`. -/
theorem riemannianGradCCM_eq_ofLp_obliqueTangentProj {ι : Type*} {wRF : ι → ℂ}
    (hwRF : IsComplexCircleVec wRF) (gradEuc : ι → ℂ) :
    riemannianGradCCM wRF gradEuc =
      (Optimization.obliqueTangentProj
        ⟨WithLp.toLp 2 wRF, (isComplexCircleVec_iff_mem_obliqueManifold).mp hwRF⟩
        (WithLp.toLp 2 gradEuc)).ofLp := by
  ext p
  rw [riemannianGradCCM_def, Optimization.ofLp_obliqueTangentProj]
  change gradEuc p - (((gradEuc p * star (wRF p)).re : ℝ) : ℂ) * wRF p =
    gradEuc p - ⟪wRF p, gradEuc p⟫_ℝ • wRF p
  rw [Complex.inner, starRingEnd_apply, Complex.real_smul]

/-- Coordinatewise identification of the CCM retraction (Eq. 25) with
`Optimization.sphereNormalizeRetraction`. -/
theorem ccmRetraction_eq_sphereNormalizeRetraction {ι : Type*} (wRF d : ι → ℂ) (β : ℝ) (p : ι) :
    ccmRetraction wRF d β p = Optimization.sphereNormalizeRetraction (wRF p) (β • d p) := by
  rw [ccmRetraction_def, Optimization.sphereNormalizeRetraction_def, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_inv, Complex.norm_def]

/-- The Euclidean gradient `wRfEuclideanGrad` is the true `ℝ`-gradient on
`WithLp 2 (Fin Nrf × Fin Nr → ℂ)` of the quadratic objective $-\mathcal{G}_w$ (up to additive
constants) in Eq. (24). -/
theorem hasGradientAt_neg_wRfQuadratic_toLp {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns]
    (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ) (z : WithLp 2 (Fin Nrf × Fin Nr → ℂ)) :
    HasGradientAt
      (fun u : WithLp 2 (Fin Nrf × Fin Nr → ℂ) ↦
        -(2 * κr * (vecInner u.ofLp (wRfLinearVec σt AR F ur w)).re -
          κr * vecNormSq ur *
            (vecInner u.ofLp (wRfQuadMat σclSq Ac σnSq w F *ᵥ u.ofLp)).re))
      (WithLp.toLp 2 (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.ofLp)) z := by
  let L : WithLp 2 (Fin Nrf × Fin Nr → ℂ) →L[ℝ] (Fin Nrf × Fin Nr → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Nrf × Fin Nr ↦ ℂ)).toContinuousLinearMap
  have hL_apply : ∀ u : WithLp 2 (Fin Nrf × Fin Nr → ℂ), L u = u.ofLp := fun u ↦ by
    ext p
    exact PiLp.continuousLinearEquiv_apply 2 ℝ (fun _ ↦ ℂ) u p
  have hf := (hasFDerivAt_neg_wRfQuadratic κr σt AR σclSq Ac σnSq w F ur z.ofLp).comp z
    L.hasFDerivAt
  have heq :
      InnerProductSpace.toDual ℝ (WithLp 2 (Fin Nrf × Fin Nr → ℂ))
        (WithLp.toLp 2 (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.ofLp)) =
      ((1 / 2 : ℝ) • PaperLib.Matrix.hermQuadLinearCLM
        (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.ofLp)) ∘SL L := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply, hL_apply,
      half_hermQuadLinearCLM_wRfEuclideanGrad_apply, PiLp.inner_apply, vecInner_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [WithLp.ofLp_toLp, Complex.inner, starRingEnd_apply]
    set g := wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.ofLp
    have hconj : star (h.ofLp p * star (g p)) = star (h.ofLp p) * g p := by
      rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact hf

/-- Pushforward of the intrinsic Riemannian gradient `TauCeti.Manifold.mgradient` of the quadratic
objective $-\mathcal{G}_w$ on `Optimization.obliqueManifold ℂ (Fin Nrf × Fin Nr)` equals the
CCM projection `riemannianGradCCM`. -/
theorem mvfderiv_coe_mgradient_wRfQuadratic_eq_riemannianGradCCM {Nr Nrf Nt L : ℕ}
    {Ns : Type*} [Fintype Ns] (κr σt : ℝ) (AR : Matrix (Fin Nr) (Fin Nt) ℂ)
    (σclSq : Fin L → ℝ) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ)
    (w : Fin Nrf → ℂ) (F : Matrix (Fin Nt) Ns ℂ) (ur : Ns → ℂ)
    (z : Optimization.obliqueManifold ℂ (Fin Nrf × Fin Nr)) :
    mvfderiv (Optimization.obliqueModel ℂ (Fin Nrf × Fin Nr))
      ((↑) : Optimization.obliqueManifold ℂ (Fin Nrf × Fin Nr) →
        WithLp 2 (Fin Nrf × Fin Nr → ℂ)) z
      (TauCeti.Manifold.mgradient (Optimization.obliqueModel ℂ (Fin Nrf × Fin Nr))
        ((fun u : WithLp 2 (Fin Nrf × Fin Nr → ℂ) ↦
          -(2 * κr * (vecInner u.ofLp (wRfLinearVec σt AR F ur w)).re -
            κr * vecNormSq ur *
              (vecInner u.ofLp (wRfQuadMat σclSq Ac σnSq w F *ᵥ u.ofLp)).re)) ∘
          ((↑) : Optimization.obliqueManifold ℂ (Fin Nrf × Fin Nr) →
            WithLp 2 (Fin Nrf × Fin Nr → ℂ))) z) =
      WithLp.toLp 2 (riemannianGradCCM z.1.ofLp
        (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.1.ofLp)) := by
  have hg := hasGradientAt_neg_wRfQuadratic_toLp κr σt AR σclSq Ac σnSq w F ur z.1
  rw [Optimization.mvfderiv_coe_mgradient_comp_coe_obliqueManifold hg.differentiableAt, hg.gradient]
  have hz : IsComplexCircleVec z.1.ofLp := by
    rw [isComplexCircleVec_iff_mem_obliqueManifold, WithLp.toLp_ofLp]
    exact z.2
  have hproj := riemannianGradCCM_eq_ofLp_obliqueTangentProj hz
    (wRfEuclideanGrad κr σt AR σclSq Ac σnSq w F ur z.1.ofLp)
  have hsub :
      (⟨WithLp.toLp 2 z.1.ofLp, (isComplexCircleVec_iff_mem_obliqueManifold).mp hz⟩ :
        Optimization.obliqueManifold ℂ (Fin Nrf × Fin Nr)) = z :=
    Subtype.ext (WithLp.toLp_ofLp 2 z.1)
  rw [hsub] at hproj
  rw [hproj, WithLp.toLp_ofLp]

end PaperLibObliqueBridges

end Papers.arxiv_2112_14391
