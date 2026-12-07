module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Jhe Lu, Wenrui Hao, Chun Liu, John
   Lowengrub, Shuwang Li, "Nonlinear simulation of vascular tumor growth with chemotaxis and the
   control of necrosis", arXiv:2107.11701v2, https://arxiv.org/abs/2107.11701, DOI:
   https://doi.org/10.1016/j.jcp.2022.111153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.NumericalAnalysis.BoundaryElement.ModifiedHelmholtzKernel
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import PaperLib.NumericalAnalysis.Quadrature.KressLogarithmic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Discretization: Kress Quadrature, θ–L Formulation, SSD, and Time Stepping

This module formalizes the boundary-integral quadrature splittings, interface-evolution equations,
small-scale decomposition, semi-implicit linear-propagator time-stepping scheme, interface
reconstruction, and temporal convergence-rate definition of Lu, Hao, Liu, Lowengrub, and Li
(`arXiv:2107.11701v2`, Appendices B, C, D, Algorithm 1, and Section 6.1).

1. **Boundary Integral Evaluation and Kress Singularity Splitting (Appendix B)**:
   - Planar curve arclength derivative, unit tangent, and outward unit normal on
     `EuclideanSpace ℝ (Fin 2)` aligned with `BoundaryElement.curveSpeed` and
     `BoundaryElement.outerUnitNormalParam`.
   - Exact Kress logarithmic singularity splittings for the planar Laplace kernel $\Phi$ and
     modified Helmholtz kernel $G$, together with the removable-singularity diagonal limit
     $\log(r / (2|\sin((\alpha - \alpha')/2)|)) \to \log(s_\alpha(\alpha))$.
   - Spectral exactness of Kress's logarithmic quadrature via
     `Quadrature.kressLogQuadrature_eq_integral_of_isTrigPolyDeg`.
   - Exact double-layer kernel decompositions for $\partial\Phi/\partial\mathbf{n}'$ and
     $\partial G/\partial\mathbf{n}'$ in terms of the auxiliary kernel $h$ and smooth/singular
     components $g_1, g_2$, aligned with `BoundaryElement.doubleLayerKernel` and
     `BoundaryElement.modifiedHelmholtzDoubleLayerKernel`.
   - Genuine $C^2$ diagonal limit of $h(\alpha, \alpha') / r$ and $g_2(\alpha, \alpha')$ as
     $\alpha' \to \alpha$, proving the exact value
     $-\frac{1}{4\pi}\frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}
     {x_\alpha^2 + y_\alpha^2}$ and a concrete unit-circle counterexample refuting the opposite
     sign printed in the source manuscript.
2. **$\theta$–$L$ Formulation and Small-Scale Decomposition (Appendix C)**:
   - Derivation of the $\theta$–$L$ evolution equations $\theta_t = (\theta_\alpha T - V_\alpha) /
     s_\alpha$ and $s_{\alpha t} = T_\alpha + \theta_\alpha V$ from mixed partial derivatives.
   - Equal-arclength tangential velocity $T(\alpha, t)$ with $T(0) = T(2\pi) = 0$ and
     $T_\alpha + \theta_\alpha V = M$ independent of $\alpha$.
   - Principal-value periodic Hilbert transform symbol on Fourier harmonics $e^{ik\alpha}$ and
     exact small-scale decomposition Fourier ODE
     $\hat\theta_t = -(|k|^3 / s_\alpha^3)\hat\theta + \hat N$.
3. **Semi-Implicit Time Stepping, Reconstruction, and Convergence Rate (Appendix D & Sec. 6.1)**:
   - Linear-propagator integrating factor $e_k(t_1, t_2)$, semigroup and decay bounds, and exact
     Duhamel variation-of-constants formula.
   - Second-order linear propagator Adams–Bashforth update, explicit Adams–Bashforth reduction
     when $e_k = 1$, exactness of the Adams–Bashforth and trapezoidal rules on affine functions
     (`adamsBashforth2_exact_affine`, `trapz_oneStep_exact_affine`, `trapz_twoStep_exact_affine`),
     arclength and reference-point updates, and closed-curve reconstruction $(x, y)$.
   - Temporal convergence rate $C_n = \ln(e_n / e_{n+1}) / \ln 2$ and exact second-order rate
     recovery for $O(\Delta t^2)$ errors.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11701

open Filter Finset MeasureTheory Set Topology
open scoped Real

/-! ### 1. Appendix B: Curve Geometry and Kress Singularity Splitting -/

section CurveGeometry

/-- Planar curve point `(x, y)` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[u, v]
/-- Unapplied definition of `planarVec`. -/
theorem planarVec_def : planarVec = fun u v ↦ !₂[u, v] := by rfl
/-- Evaluation of `planarVec`. -/
@[simp] theorem planarVec_apply (u v : ℝ) : planarVec u v = !₂[u, v] := by rfl

/-- Local arclength derivative $s_\alpha = \sqrt{x_\alpha^2 + y_\alpha^2}$. -/
def curveArclengthDeriv (x' y' : ℝ) : ℝ := Real.sqrt (x' ^ 2 + y' ^ 2)
/-- Unapplied definition of `curveArclengthDeriv`. -/
theorem curveArclengthDeriv_def :
    curveArclengthDeriv = fun x' y' ↦ Real.sqrt (x' ^ 2 + y' ^ 2) := by rfl
/-- Evaluation of `curveArclengthDeriv`. -/
@[simp] theorem curveArclengthDeriv_apply (x' y' : ℝ) :
    curveArclengthDeriv x' y' = Real.sqrt (x' ^ 2 + y' ^ 2) := by rfl

/-- Unit tangent vector $\hat{\mathbf{s}} = (x_\alpha / s_\alpha, y_\alpha / s_\alpha)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def curveUnitTangent (x' y' : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (x' / curveArclengthDeriv x' y') (y' / curveArclengthDeriv x' y')
/-- Unapplied definition of `curveUnitTangent`. -/
theorem curveUnitTangent_def :
    curveUnitTangent = fun x' y' ↦
      planarVec (x' / curveArclengthDeriv x' y') (y' / curveArclengthDeriv x' y') := by rfl
/-- Evaluation of `curveUnitTangent`. -/
@[simp] theorem curveUnitTangent_apply (x' y' : ℝ) :
    curveUnitTangent x' y' =
      planarVec (x' / curveArclengthDeriv x' y') (y' / curveArclengthDeriv x' y') := by rfl

/-- Outward unit normal vector $\hat{\mathbf{n}} = (y_\alpha / s_\alpha, -x_\alpha / s_\alpha)$
in `EuclideanSpace ℝ (Fin 2)`. -/
def curveOutwardNormal (x' y' : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarVec (y' / curveArclengthDeriv x' y') (-(x' / curveArclengthDeriv x' y'))
/-- Unapplied definition of `curveOutwardNormal`. -/
theorem curveOutwardNormal_def :
    curveOutwardNormal = fun x' y' ↦
      planarVec (y' / curveArclengthDeriv x' y') (-(x' / curveArclengthDeriv x' y')) := by rfl
/-- Evaluation of `curveOutwardNormal`. -/
@[simp] theorem curveOutwardNormal_apply (x' y' : ℝ) :
    curveOutwardNormal x' y' =
      planarVec (y' / curveArclengthDeriv x' y') (-(x' / curveArclengthDeriv x' y')) := by rfl

/-- The Euclidean norm of `planarVec u v` is $\sqrt{u^2 + v^2}$. -/
theorem norm_planarVec (u v : ℝ) : ‖planarVec u v‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  have hsq : ‖planarVec u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [planarVec_apply]
  rw [← Real.sqrt_sq (norm_nonneg (planarVec u v)), hsq]

/-- Inner product of two `planarVec` vectors is the planar dot product. -/
theorem inner_planarVec (u₁ v₁ u₂ v₂ : ℝ) :
    inner ℝ (planarVec u₁ v₁) (planarVec u₂ v₂) = u₁ * u₂ + v₁ * v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [planarVec_apply, mul_comm]

/-- `curveArclengthDeriv` coincides with `BoundaryElement.curveSpeed`. -/
theorem curveArclengthDeriv_eq_curveSpeed (x' y' : ℝ → ℝ) (α : ℝ) :
    curveArclengthDeriv (x' α) (y' α) =
      BoundaryElement.curveSpeed (fun t ↦ planarVec (x' t) (y' t)) α := by
  rw [curveArclengthDeriv_apply, BoundaryElement.curveSpeed_apply, norm_planarVec]

/-- `curveOutwardNormal` coincides with `BoundaryElement.outerUnitNormalParam`. -/
theorem curveOutwardNormal_eq_outerUnitNormalParam (x' y' : ℝ → ℝ) (α : ℝ) :
    curveOutwardNormal (x' α) (y' α) =
      BoundaryElement.outerUnitNormalParam (fun t ↦ planarVec (x' t) (y' t)) α := by
  have hn : ‖planarVec (x' α) (y' α)‖ = curveArclengthDeriv (x' α) (y' α) := norm_planarVec _ _
  ext i
  fin_cases i
  · change (curveOutwardNormal (x' α) (y' α)) 0 =
        (BoundaryElement.outerUnitNormalParam (fun t ↦ planarVec (x' t) (y' t)) α) 0
    rw [BoundaryElement.outerUnitNormalParam_apply_zero, hn]; simp [div_eq_inv_mul]
  · change (curveOutwardNormal (x' α) (y' α)) 1 =
        (BoundaryElement.outerUnitNormalParam (fun t ↦ planarVec (x' t) (y' t)) α) 1
    rw [BoundaryElement.outerUnitNormalParam_apply_one, hn]; simp [div_eq_inv_mul]

/-- The local arclength derivative is nonnegative. -/
theorem curveArclengthDeriv_nonneg (x' y' : ℝ) : 0 ≤ curveArclengthDeriv x' y' :=
  Real.sqrt_nonneg _

/-- Squaring `curveArclengthDeriv` recovers $x_\alpha^2 + y_\alpha^2$. -/
theorem curveArclengthDeriv_sq (x' y' : ℝ) :
    curveArclengthDeriv x' y' ^ 2 = x' ^ 2 + y' ^ 2 := Real.sq_sqrt (by positivity)

/-- The unit tangent has Euclidean norm $1$ whenever $s_\alpha > 0$. -/
theorem norm_curveUnitTangent {x' y' : ℝ} (hs : 0 < curveArclengthDeriv x' y') :
    ‖curveUnitTangent x' y'‖ = 1 := by
  rw [curveUnitTangent_apply, norm_planarVec]
  have hsq : (x' / curveArclengthDeriv x' y') ^ 2 + (y' / curveArclengthDeriv x' y') ^ 2 = 1 := by
    have hsum := (curveArclengthDeriv_sq x' y').symm
    field_simp [hs.ne']; linarith
  rw [hsq, Real.sqrt_one]

/-- The outward unit normal has Euclidean norm $1$ whenever $s_\alpha > 0$. -/
theorem norm_curveOutwardNormal {x' y' : ℝ} (hs : 0 < curveArclengthDeriv x' y') :
    ‖curveOutwardNormal x' y'‖ = 1 := by
  rw [curveOutwardNormal_apply, norm_planarVec]
  have hsq :
      (y' / curveArclengthDeriv x' y') ^ 2 + (-(x' / curveArclengthDeriv x' y')) ^ 2 = 1 := by
    have hsum := (curveArclengthDeriv_sq x' y').symm
    field_simp [hs.ne']; linarith
  rw [hsq, Real.sqrt_one]

/-- The unit tangent and outward unit normal are orthogonal. -/
theorem inner_curveUnitTangent_curveOutwardNormal (x' y' : ℝ) :
    inner ℝ (curveUnitTangent x' y') (curveOutwardNormal x' y') = 0 := by
  rw [curveUnitTangent_apply, curveOutwardNormal_apply, inner_planarVec]; ring

/-- Chord distance $r(\alpha, \alpha') = \|\mathbf{x}(\alpha) - \mathbf{x}(\alpha')\|$
between two points on a parametrized planar curve `(x, y)`. -/
def chordDist (x y : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  Real.sqrt ((x α - x α') ^ 2 + (y α - y α') ^ 2)
/-- Unapplied definition of `chordDist`. -/
theorem chordDist_def :
    chordDist = fun x y α α' ↦ Real.sqrt ((x α - x α') ^ 2 + (y α - y α') ^ 2) := by rfl
/-- Evaluation of `chordDist`. -/
@[simp] theorem chordDist_apply (x y : ℝ → ℝ) (α α' : ℝ) :
    chordDist x y α α' = Real.sqrt ((x α - x α') ^ 2 + (y α - y α') ^ 2) := by rfl

/-- `chordDist` equals the `EuclideanSpace ℝ (Fin 2)` distance between embedded curve points. -/
theorem chordDist_eq_norm_sub (x y : ℝ → ℝ) (α α' : ℝ) :
    chordDist x y α α' = ‖planarVec (x α) (y α) - planarVec (x α') (y α')‖ := by
  have hsub : planarVec (x α) (y α) - planarVec (x α') (y α') =
      planarVec (x α - x α') (y α - y α') := by ext i; fin_cases i <;> simp
  rw [hsub, norm_planarVec, chordDist_apply]

/-- Periodic logarithmic kernel $\log(2|\sin((\alpha - \alpha')/2)|)$ in Kress's splitting. -/
def kressLogKernel (α α' : ℝ) : ℝ := Real.log (2 * |Real.sin ((α - α') / 2)|)
/-- Unapplied definition of `kressLogKernel`. -/
theorem kressLogKernel_def :
    kressLogKernel = fun α α' ↦ Real.log (2 * |Real.sin ((α - α') / 2)|) := by rfl
/-- Evaluation of `kressLogKernel`. -/
@[simp] theorem kressLogKernel_apply (α α' : ℝ) :
    kressLogKernel α α' = Real.log (2 * |Real.sin ((α - α') / 2)|) := by rfl

/-- Smooth remainder $\ln r - \ln(2|\sin((\alpha - \alpha')/2)|)$ of the Laplace single-layer
Kress splitting. -/
def laplaceSingleLayerRemainder (x y : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  Real.log (chordDist x y α α') - kressLogKernel α α'
/-- Unapplied definition of `laplaceSingleLayerRemainder`. -/
theorem laplaceSingleLayerRemainder_def :
    laplaceSingleLayerRemainder = fun x y α α' ↦
      Real.log (chordDist x y α α') - kressLogKernel α α' := by rfl
/-- Evaluation of `laplaceSingleLayerRemainder`. -/
@[simp] theorem laplaceSingleLayerRemainder_apply (x y : ℝ → ℝ) (α α' : ℝ) :
    laplaceSingleLayerRemainder x y α α' =
      Real.log (chordDist x y α α') - kressLogKernel α α' := by rfl

/-- Smooth remainder $-K_0(r) - I_0(r)\ln(2|\sin((\alpha - \alpha')/2)|)$ of the modified
Helmholtz single-layer Kress splitting. -/
def mhSingleLayerRemainder (x y : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  -Real.besselK 0 (chordDist x y α α') -
    Real.besselI 0 (chordDist x y α α') * kressLogKernel α α'
/-- Unapplied definition of `mhSingleLayerRemainder`. -/
theorem mhSingleLayerRemainder_def :
    mhSingleLayerRemainder = fun x y α α' ↦
      -Real.besselK 0 (chordDist x y α α') -
        Real.besselI 0 (chordDist x y α α') * kressLogKernel α α' := by rfl
/-- Evaluation of `mhSingleLayerRemainder`. -/
@[simp] theorem mhSingleLayerRemainder_apply (x y : ℝ → ℝ) (α α' : ℝ) :
    mhSingleLayerRemainder x y α α' =
      -Real.besselK 0 (chordDist x y α α') -
        Real.besselI 0 (chordDist x y α α') * kressLogKernel α α' := by rfl

/-- Exact Kress single-layer singularity splitting for the planar Laplace Green function
$\Phi(\alpha, \alpha') = -\frac{1}{2\pi}\ln r$, aligned with
`BoundaryElement.singleLayerKernel`. -/
theorem laplace_singleLayer_kress_split (x y : ℝ → ℝ) (α α' : ℝ) :
    BoundaryElement.singleLayerKernel (planarVec (x α) (y α)) (planarVec (x α') (y α')) =
      -(1 / (2 * Real.pi)) *
        (kressLogKernel α α' + laplaceSingleLayerRemainder x y α α') := by
  rw [BoundaryElement.singleLayerKernel_apply, ← chordDist_eq_norm_sub,
    laplaceSingleLayerRemainder_apply]; ring

/-- Exact Kress single-layer singularity splitting for the planar modified Helmholtz Green
function $G(\alpha, \alpha') = \frac{1}{2\pi} K_0(r)$, aligned with
`BoundaryElement.modifiedHelmholtzSingleLayerKernel`. -/
theorem mh_singleLayer_kress_split (x y : ℝ → ℝ) (α α' : ℝ) :
    BoundaryElement.modifiedHelmholtzSingleLayerKernel
        (planarVec (x α) (y α)) (planarVec (x α') (y α')) =
      -(1 / (2 * Real.pi)) *
        (Real.besselI 0 (chordDist x y α α') * kressLogKernel α α' +
          mhSingleLayerRemainder x y α α') := by
  rw [BoundaryElement.modifiedHelmholtzSingleLayerKernel_apply, ← chordDist_eq_norm_sub,
    mhSingleLayerRemainder_apply]; ring

/-- Ratio form of the smooth Laplace single-layer remainder when $r > 0$ and
$2|\sin((\alpha - \alpha')/2)| > 0$. -/
theorem laplaceSingleLayerRemainder_eq_log_div {x y : ℝ → ℝ} {α α' : ℝ}
    (hr : chordDist x y α α' ≠ 0) (hs : 2 * |Real.sin ((α - α') / 2)| ≠ 0) :
    laplaceSingleLayerRemainder x y α α' =
      Real.log (chordDist x y α α' / (2 * |Real.sin ((α - α') / 2)|)) := by
  rw [laplaceSingleLayerRemainder_apply, kressLogKernel_apply, Real.log_div hr hs]

private lemma tendsto_slope_div_of_hasDerivAt {f : ℝ → ℝ} {α f' : ℝ}
    (hf : HasDerivAt f f' α) :
    Tendsto (fun t : ℝ ↦ (f t - f α) / (t - α)) (𝓝[≠] α) (𝓝 f') :=
  (hasDerivAt_iff_tendsto_slope.mp hf).congr fun t ↦ by simp [slope_def_field]

private lemma tendsto_abs_sin_half_div_abs_sub (α : ℝ) :
    Tendsto (fun α' : ℝ ↦ 2 * |Real.sin ((α - α') / 2)| / |α - α'|) (𝓝[≠] α) (𝓝 1) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    simpa [Real.cos_zero] using ha.sin
  have hslope : Tendsto (fun t : ℝ ↦ Real.sin (t / 2) / t) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    simpa [Real.sin_zero, sub_zero] using tendsto_slope_div_of_hasDerivAt h1
  have habs : Tendsto (fun t : ℝ ↦ 2 * |Real.sin (t / 2)| / |t|) (𝓝[≠] 0) (𝓝 1) := by
    have h2 := (hslope.abs).const_mul (2 : ℝ)
    rw [show (2 : ℝ) * |(1 / 2 : ℝ)| = 1 by norm_num] at h2
    exact h2.congr fun t ↦ by rw [abs_div, mul_div_assoc]
  have hsub : Tendsto (fun α' : ℝ ↦ α - α') (𝓝[≠] α) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun α' : ℝ ↦ α - α') (𝓝 α) (𝓝 (α - α)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α' hne
      exact sub_ne_zero.mpr (Ne.symm hne)
  exact habs.comp hsub

private lemma tendsto_chordDist_div_abs_sub {x y : ℝ → ℝ} {α x' y' : ℝ}
    (hx : HasDerivAt x x' α) (hy : HasDerivAt y y' α) :
    Tendsto (fun α' : ℝ ↦ chordDist x y α α' / |α - α'|) (𝓝[≠] α)
      (𝓝 (curveArclengthDeriv x' y')) := by
  have hsqrt : Tendsto
      (fun α' : ℝ ↦
        Real.sqrt (((x α' - x α) / (α' - α)) ^ 2 + ((y α' - y α) / (α' - α)) ^ 2))
      (𝓝[≠] α) (𝓝 (curveArclengthDeriv x' y')) :=
    (Real.continuous_sqrt.tendsto _).comp
      (((tendsto_slope_div_of_hasDerivAt hx).pow 2).add
        ((tendsto_slope_div_of_hasDerivAt hy).pow 2))
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' hne
  have h1 : ((x α' - x α) / (α' - α)) ^ 2 + ((y α' - y α) / (α' - α)) ^ 2 =
      ((x α - x α') ^ 2 + (y α - y α') ^ 2) / (α - α') ^ 2 := by
    have hd : α' - α ≠ 0 := sub_ne_zero.mpr hne
    have hd' : α - α' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    field_simp [hd, hd']; ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, chordDist_apply]

/-- Removable-singularity diagonal limit for the Laplace single-layer Kress remainder:
for a curve `(x, y)` differentiable at $\alpha$ with $s_\alpha(\alpha) > 0$,
$$
  \lim_{\alpha' \to \alpha}
    \ln \frac{\sqrt{(x(\alpha) - x(\alpha'))^2 + (y(\alpha) - y(\alpha'))^2}}
             {2|\sin((\alpha - \alpha')/2)|}
  = \ln s_\alpha(\alpha).
$$ -/
theorem tendsto_laplaceSingleLayer_log_ratio {x y : ℝ → ℝ} {α x' y' : ℝ}
    (hx : HasDerivAt x x' α) (hy : HasDerivAt y y' α)
    (hs : 0 < curveArclengthDeriv x' y') :
    Tendsto
      (fun α' : ℝ ↦
        Real.log (chordDist x y α α' / (2 * |Real.sin ((α - α') / 2)|)))
      (𝓝[≠] α) (𝓝 (Real.log (curveArclengthDeriv x' y'))) := by
  have hquot := (tendsto_chordDist_div_abs_sub hx hy).div
    (tendsto_abs_sin_half_div_abs_sub α) one_ne_zero
  rw [div_one] at hquot
  refine ((Real.continuousAt_log hs.ne').tendsto.comp hquot).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' hne
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))]

/-- Spectral exactness of Kress's $2m$-point logarithmic quadrature rule on any trigonometric
polynomial of degree $d \le m$, directly invoking
`Quadrature.kressLogQuadrature_eq_integral_of_isTrigPolyDeg`. -/
theorem kress_quadrature_exact_trigPoly {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m)
    {f : ℝ → ℝ} (hf : Quadrature.IsTrigPolyDeg d f) (i : ℕ) :
    ∑ j ∈ Finset.range (2 * m),
        Quadrature.kressLogWeight m (((j : ℤ) - (i : ℤ)).natAbs : ℤ) *
          f (Quadrature.kressLogNode m j) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f θ * kressLogKernel (Quadrature.kressLogNode m i) θ := by
  rw [← Quadrature.kressLogQuadrature_eq_natAbs]
  exact Quadrature.kressLogQuadrature_eq_integral_of_isTrigPolyDeg hm hd hf i

/-- Auxiliary double-layer kernel
$h(\alpha, \alpha') = \frac{(\mathbf{x}(\alpha) - \mathbf{x}(\alpha')) \cdot \mathbf{n}(\alpha')
s_\alpha(\alpha')}{2\pi r}$ expressed directly in terms of curve derivatives `(x', y')`. -/
def auxKernelH (x y x' y' : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  ((x α - x α') * y' α' - (y α - y α') * x' α') / (2 * Real.pi * chordDist x y α α')
/-- Unapplied definition of `auxKernelH`. -/
theorem auxKernelH_def :
    auxKernelH = fun x y x' y' α α' ↦
      ((x α - x α') * y' α' - (y α - y α') * x' α') /
        (2 * Real.pi * chordDist x y α α') := by rfl
/-- Evaluation of `auxKernelH`. -/
@[simp] theorem auxKernelH_apply (x y x' y' : ℝ → ℝ) (α α' : ℝ) :
    auxKernelH x y x' y' α α' =
      ((x α - x α') * y' α' - (y α - y α') * x' α') /
        (2 * Real.pi * chordDist x y α α') := by rfl

/-- Equivalent inner-product form of `auxKernelH`:
$h(\alpha, \alpha') = \frac{\langle \mathbf{x}(\alpha) - \mathbf{x}(\alpha'),
\mathbf{n}(\alpha')\rangle s_\alpha(\alpha')}{2\pi r}$ when $s_\alpha(\alpha') > 0$. -/
theorem auxKernelH_eq_inner_normal {x y x' y' : ℝ → ℝ} {α α' : ℝ}
    (hs : 0 < curveArclengthDeriv (x' α') (y' α')) :
    auxKernelH x y x' y' α α' =
      inner ℝ (planarVec (x α) (y α) - planarVec (x α') (y α'))
        (curveOutwardNormal (x' α') (y' α')) * curveArclengthDeriv (x' α') (y' α') /
          (2 * Real.pi * chordDist x y α α') := by
  have hsub : planarVec (x α) (y α) - planarVec (x α') (y α') =
      planarVec (x α - x α') (y α - y α') := by ext i; fin_cases i <;> simp
  rw [auxKernelH_apply, hsub, curveOutwardNormal_apply, inner_planarVec]
  field_simp [hs.ne']; ring

/-- Singular coefficient $g_1(\alpha, \alpha') = h(\alpha, \alpha') I_1(r)$ in the modified
Helmholtz double-layer Kress splitting. -/
def mhDoubleLayerG1 (x y x' y' : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  auxKernelH x y x' y' α α' * Real.besselI 1 (chordDist x y α α')
/-- Unapplied definition of `mhDoubleLayerG1`. -/
theorem mhDoubleLayerG1_def :
    mhDoubleLayerG1 = fun x y x' y' α α' ↦
      auxKernelH x y x' y' α α' * Real.besselI 1 (chordDist x y α α') := by rfl
/-- Evaluation of `mhDoubleLayerG1`. -/
@[simp] theorem mhDoubleLayerG1_apply (x y x' y' : ℝ → ℝ) (α α' : ℝ) :
    mhDoubleLayerG1 x y x' y' α α' =
      auxKernelH x y x' y' α α' * Real.besselI 1 (chordDist x y α α') := by rfl

/-- Smooth remainder $g_2(\alpha, \alpha') = h(\alpha, \alpha')(K_1(r) -
I_1(r)\ln(2|\sin((\alpha - \alpha')/2)|))$ in the modified Helmholtz double-layer splitting. -/
def mhDoubleLayerG2 (x y x' y' : ℝ → ℝ) (α α' : ℝ) : ℝ :=
  auxKernelH x y x' y' α α' *
    (Real.besselK 1 (chordDist x y α α') -
      Real.besselI 1 (chordDist x y α α') * kressLogKernel α α')
/-- Unapplied definition of `mhDoubleLayerG2`. -/
theorem mhDoubleLayerG2_def :
    mhDoubleLayerG2 = fun x y x' y' α α' ↦
      auxKernelH x y x' y' α α' *
        (Real.besselK 1 (chordDist x y α α') -
          Real.besselI 1 (chordDist x y α α') * kressLogKernel α α') := by rfl
/-- Evaluation of `mhDoubleLayerG2`. -/
@[simp] theorem mhDoubleLayerG2_apply (x y x' y' : ℝ → ℝ) (α α' : ℝ) :
    mhDoubleLayerG2 x y x' y' α α' =
      auxKernelH x y x' y' α α' *
        (Real.besselK 1 (chordDist x y α α') -
          Real.besselI 1 (chordDist x y α α') * kressLogKernel α α') := by rfl

/-- Exact Laplace double-layer kernel factorization:
$\frac{\partial\Phi(\alpha, \alpha')}{\partial\mathbf{n}(\alpha')} s_\alpha(\alpha')
= h(\alpha, \alpha') / r$, aligned with `BoundaryElement.doubleLayerKernel`. -/
theorem laplace_doubleLayer_eq_auxKernelH_div_r {x y x' y' : ℝ → ℝ} {α α' : ℝ}
    (hs : 0 < curveArclengthDeriv (x' α') (y' α')) :
    BoundaryElement.doubleLayerKernel
        (planarVec (x α) (y α)) (planarVec (x α') (y α'))
        (curveOutwardNormal (x' α') (y' α')) * curveArclengthDeriv (x' α') (y' α') =
      auxKernelH x y x' y' α α' / chordDist x y α α' := by
  rw [BoundaryElement.doubleLayerKernel_apply, ← chordDist_eq_norm_sub,
    auxKernelH_eq_inner_normal hs]; ring

/-- Exact modified Helmholtz double-layer kernel factorization:
$\frac{\partial G(\alpha, \alpha')}{\partial\mathbf{n}(\alpha')} s_\alpha(\alpha')
= h(\alpha, \alpha') K_1(r)$, aligned with
`BoundaryElement.modifiedHelmholtzDoubleLayerKernel`. -/
theorem mh_doubleLayer_eq_auxKernelH_mul_besselK {x y x' y' : ℝ → ℝ} {α α' : ℝ}
    (hs : 0 < curveArclengthDeriv (x' α') (y' α')) :
    BoundaryElement.modifiedHelmholtzDoubleLayerKernel
        (planarVec (x α) (y α)) (planarVec (x α') (y α'))
        (curveOutwardNormal (x' α') (y' α')) * curveArclengthDeriv (x' α') (y' α') =
      auxKernelH x y x' y' α α' * Real.besselK 1 (chordDist x y α α') := by
  rw [BoundaryElement.modifiedHelmholtzDoubleLayerKernel_apply, ← chordDist_eq_norm_sub,
    auxKernelH_eq_inner_normal hs]; ring

/-- Exact modified Helmholtz double-layer Kress splitting into $g_1$ and $g_2$. -/
theorem mh_doubleLayer_kress_split (x y x' y' : ℝ → ℝ) (α α' : ℝ) :
    auxKernelH x y x' y' α α' * Real.besselK 1 (chordDist x y α α') =
      mhDoubleLayerG1 x y x' y' α α' * kressLogKernel α α' +
        mhDoubleLayerG2 x y x' y' α α' := by
  rw [mhDoubleLayerG1_apply, mhDoubleLayerG2_apply]; ring

private lemma tendsto_second_order_remainder {f f' : ℝ → ℝ} {α f'' : ℝ}
    (hf : ∀ᶠ t in 𝓝 α, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' α) :
    Tendsto (fun t : ℝ ↦ (f t - f α - f' α * (t - α)) / (t - α) ^ 2)
      (𝓝[≠] α) (𝓝 (f'' / 2)) := by
  have hderiv_num : ∀ᶠ t in 𝓝[≠] α,
      HasDerivAt (fun u ↦ f u - f α - f' α * (u - α)) (f' t - f' α) t := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with t ht
    exact (ht.sub_const (f α)).sub
      (by simpa using ((hasDerivAt_id t).sub_const α).const_mul (f' α))
  have hderiv_den : ∀ᶠ t in 𝓝[≠] α, HasDerivAt (fun u : ℝ ↦ (u - α) ^ 2) (2 * (t - α)) t :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [show (fun u : ℝ ↦ (u - α) ^ 2) = (fun u : ℝ ↦ u - α) ^ 2 from rfl]
      simpa [pow_one] using ((hasDerivAt_id t).sub_const α).pow 2
  have hden_ne : ∀ᶠ t in 𝓝[≠] α, 2 * (t - α) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  have hquot : Tendsto (fun t : ℝ ↦ (f' t - f' α) / (2 * (t - α)))
      (𝓝[≠] α) (𝓝 (f'' / 2)) :=
    ((tendsto_slope_div_of_hasDerivAt hf').div_const (2 : ℝ)).congr fun t ↦ by
      rw [div_div, mul_comm]
  have hnum_zero : Tendsto (fun u ↦ f u - f α - f' α * (u - α)) (𝓝[≠] α) (𝓝 0) := by
    have h0 : Tendsto (fun u ↦ f u - f α - f' α * (u - α)) (𝓝 α)
        (𝓝 (f α - f α - f' α * (α - α))) :=
      (hf.self_of_nhds.continuousAt.tendsto.sub tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds))
    rw [sub_self, sub_self, mul_zero, sub_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hden_zero : Tendsto (fun u : ℝ ↦ (u - α) ^ 2) (𝓝[≠] α) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (u - α) ^ 2) (𝓝 α) (𝓝 ((α - α) ^ 2)) :=
      (tendsto_id.sub tendsto_const_nhds).pow 2
    rw [sub_self, zero_pow two_ne_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE hderiv_num hderiv_den hden_ne hnum_zero hden_zero hquot

private lemma tendsto_chordDist_sq_div_sub_sq {x y : ℝ → ℝ} {α x' y' : ℝ}
    (hx : HasDerivAt x x' α) (hy : HasDerivAt y y' α) :
    Tendsto (fun α' : ℝ ↦ chordDist x y α α' ^ 2 / (α' - α) ^ 2)
      (𝓝[≠] α) (𝓝 (x' ^ 2 + y' ^ 2)) := by
  have h := (tendsto_chordDist_div_abs_sub hx hy).pow 2
  rw [curveArclengthDeriv_sq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' _
  rw [div_pow, sq_abs, show (α - α') ^ 2 = (α' - α) ^ 2 by ring]

private lemma tendsto_nhdsGT_zero_of_div_abs_sub {g : ℝ → ℝ} {α c : ℝ}
    (hg : Tendsto (fun α' : ℝ ↦ g α' / |α - α'|) (𝓝[≠] α) (𝓝 c)) (hc : 0 < c) :
    Tendsto g (𝓝[≠] α) (𝓝[>] 0) := by
  have hpos_ev : ∀ᶠ α' in 𝓝[≠] α, 0 < g α' := by
    filter_upwards [hg.eventually (lt_mem_nhds (half_lt_self hc)), self_mem_nhdsWithin] with
      α' hlt hne
    have habs : 0 < |α - α'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hmul : 0 < (g α' / |α - α'|) * |α - α'| := mul_pos (lt_trans (half_pos hc) hlt) habs
    rwa [div_mul_cancel₀ _ habs.ne'] at hmul
  have habs_zero : Tendsto (fun α' : ℝ ↦ |α - α'|) (𝓝[≠] α) (𝓝 0) := by
    have h0 : Tendsto (fun α' : ℝ ↦ |α - α'|) (𝓝 α) (𝓝 |α - α|) :=
      ((continuousAt_const (y := α)).sub (continuousAt_id (x := α))).abs.tendsto
    rw [sub_self, abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto g (𝓝[≠] α) (𝓝 0) := by
    have hmul := hg.mul habs_zero; rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α' hne
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hpos_ev

private lemma tendsto_det_chord_div_sub_sq {x y x' y' : ℝ → ℝ} {α x'' y'' : ℝ}
    (hx : ∀ᶠ t in 𝓝 α, HasDerivAt x (x' t) t) (hy : ∀ᶠ t in 𝓝 α, HasDerivAt y (y' t) t)
    (hx' : HasDerivAt x' x'' α) (hy' : HasDerivAt y' y'' α) :
    Tendsto
      (fun α' : ℝ ↦ ((x α - x α') * y' α' - (y α - y α') * x' α') / (α' - α) ^ 2)
      (𝓝[≠] α) (𝓝 (-(x' α * y'' - x'' * y' α) / 2)) := by
  have hcomb := ((((tendsto_second_order_remainder hx hx').neg.mul
    (hy'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
    ((tendsto_second_order_remainder hy hy').mul
      (hx'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).sub
    ((tendsto_slope_div_of_hasDerivAt hy').const_mul (x' α))).add
    ((tendsto_slope_div_of_hasDerivAt hx').const_mul (y' α))
  rw [show -(x'' / 2) * y' α + (y'' / 2) * x' α - x' α * y'' + y' α * x'' =
      -(x' α * y'' - x'' * y' α) / 2 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' hne
  have hd : α' - α ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hd]; ring

/-- Exact $C^2$ diagonal limit of the Laplace double-layer kernel integrand
$h(\alpha, \alpha') / r(\alpha, \alpha')$ as $\alpha' \to \alpha$:
$$
  \lim_{\alpha' \to \alpha} \frac{h(\alpha, \alpha')}{r(\alpha, \alpha')}
  = -\frac{1}{4\pi}\frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}
                        {x_\alpha^2 + y_\alpha^2}.
$$ -/
theorem tendsto_auxKernelH_div_chordDist {x y x' y' : ℝ → ℝ} {α x'' y'' : ℝ}
    (hx : ∀ᶠ t in 𝓝 α, HasDerivAt x (x' t) t) (hy : ∀ᶠ t in 𝓝 α, HasDerivAt y (y' t) t)
    (hx' : HasDerivAt x' x'' α) (hy' : HasDerivAt y' y'' α)
    (hs : 0 < curveArclengthDeriv (x' α) (y' α)) :
    Tendsto (fun α' : ℝ ↦ auxKernelH x y x' y' α α' / chordDist x y α α')
      (𝓝[≠] α)
      (𝓝 (-(1 / (4 * Real.pi)) * (x' α * y'' - x'' * y' α) / (x' α ^ 2 + y' α ^ 2))) := by
  have hs_sq_pos : 0 < x' α ^ 2 + y' α ^ 2 := by rw [← curveArclengthDeriv_sq]; positivity
  have hq := ((tendsto_det_chord_div_sub_sq hx hy hx' hy').div
    (tendsto_chordDist_sq_div_sub_sq hx.self_of_nhds hy.self_of_nhds) hs_sq_pos.ne').const_mul
    (1 / (2 * Real.pi))
  rw [show (1 / (2 * Real.pi)) * (-(x' α * y'' - x'' * y' α) / 2 / (x' α ^ 2 + y' α ^ 2)) =
      -(1 / (4 * Real.pi)) * (x' α * y'' - x'' * y' α) / (x' α ^ 2 + y' α ^ 2) by ring] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' hne
  have hd : (α' - α) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  dsimp only [Pi.div_apply]; rw [auxKernelH_apply, div_div_div_cancel_right₀ hd]; ring

private lemma tendsto_chordDist_nhdsGT_zero {x y : ℝ → ℝ} {α x' y' : ℝ}
    (hx : HasDerivAt x x' α) (hy : HasDerivAt y y' α)
    (hs : 0 < curveArclengthDeriv x' y') :
    Tendsto (fun α' : ℝ ↦ chordDist x y α α') (𝓝[≠] α) (𝓝[>] 0) :=
  tendsto_nhdsGT_zero_of_div_abs_sub (tendsto_chordDist_div_abs_sub hx hy) hs

private lemma tendsto_mul_besselK_one_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r * Real.besselK 1 r) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := (1 : ℝ)) zero_lt_one
  rw [show (2 : ℝ) ^ ((1 : ℝ) - 1) * Real.Gamma 1 = 1 by simp [Real.Gamma_one]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _; simp [Real.rpow_one]

private lemma tendsto_chordDist_mul_besselI_one_mul_kressLog {x y : ℝ → ℝ} {α x' y' : ℝ}
    (hx : HasDerivAt x x' α) (hy : HasDerivAt y y' α)
    (hs : 0 < curveArclengthDeriv x' y') :
    Tendsto (fun α' : ℝ ↦
        chordDist x y α α' * Real.besselI 1 (chordDist x y α α') * kressLogKernel α α')
      (𝓝[≠] α) (𝓝 0) := by
  have hr_zero : Tendsto (fun α' : ℝ ↦ chordDist x y α α') (𝓝[≠] α) (𝓝 0) :=
    (tendsto_chordDist_nhdsGT_zero hx hy hs).mono_right nhdsWithin_le_nhds
  have hsin_gt : Tendsto (fun α' : ℝ ↦ 2 * |Real.sin ((α - α') / 2)|) (𝓝[≠] α) (𝓝[>] 0) :=
    tendsto_nhdsGT_zero_of_div_abs_sub (tendsto_abs_sin_half_div_abs_sub α) zero_lt_one
  have hI1_zero : Tendsto (fun α' : ℝ ↦ Real.besselI 1 (chordDist x y α α')) (𝓝[≠] α) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.besselI 1 r) := by
      simpa using (Real.contDiff_besselI_int 1).continuous
    have h0 : Real.besselI (1 : ℝ) 0 = 0 := by
      have hre := Complex.besselI_ofReal_re (1 : ℝ) (0 : ℝ)
      rw [Complex.ofReal_one, Complex.ofReal_zero, Complex.besselI_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Complex.zero_re] at hre
      exact hre.symm
    have hcomp := (hcont.tendsto 0).comp hr_zero; rwa [h0] at hcomp
  have hmul_log : Tendsto (fun α' : ℝ ↦
      (2 * |Real.sin ((α - α') / 2)|) * kressLogKernel α α') (𝓝[≠] α) (𝓝 0) :=
    (by simpa using Real.continuous_mul_log.tendsto 0 :
      Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝 0) (𝓝 0)).comp
      (hsin_gt.mono_right nhdsWithin_le_nhds)
  have hratio : Tendsto (fun α' : ℝ ↦ chordDist x y α α' / (2 * |Real.sin ((α - α') / 2)|))
      (𝓝[≠] α) (𝓝 (curveArclengthDeriv x' y')) := by
    have hq := (tendsto_chordDist_div_abs_sub hx hy).div
      (tendsto_abs_sin_half_div_abs_sub α) one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α' hne
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))]
  have hprod := (hratio.mul hI1_zero).mul hmul_log; rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [hsin_gt.eventually self_mem_nhdsWithin] with α' hpos
  have hsne : |Real.sin ((α - α') / 2)| ≠ 0 := by linarith
  field_simp [hsne]

/-- Exact $C^2$ diagonal limit of the smooth modified Helmholtz double-layer remainder
$g_2(\alpha, \alpha') = h(\alpha, \alpha')(K_1(r) - I_1(r)\ln(2|\sin((\alpha - \alpha')/2)|))$
as $\alpha' \to \alpha$:
$$
  \lim_{\alpha' \to \alpha} g_2(\alpha, \alpha')
  = -\frac{1}{4\pi}\frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}
                        {x_\alpha^2 + y_\alpha^2}.
$$ -/
theorem tendsto_mhDoubleLayerG2 {x y x' y' : ℝ → ℝ} {α x'' y'' : ℝ}
    (hx : ∀ᶠ t in 𝓝 α, HasDerivAt x (x' t) t) (hy : ∀ᶠ t in 𝓝 α, HasDerivAt y (y' t) t)
    (hx' : HasDerivAt x' x'' α) (hy' : HasDerivAt y' y'' α)
    (hs : 0 < curveArclengthDeriv (x' α) (y' α)) :
    Tendsto (fun α' : ℝ ↦ mhDoubleLayerG2 x y x' y' α α')
      (𝓝[≠] α)
      (𝓝 (-(1 / (4 * Real.pi)) *
        (x' α * y'' - x'' * y' α) / (x' α ^ 2 + y' α ^ 2))) := by
  have hr_gt := tendsto_chordDist_nhdsGT_zero hx.self_of_nhds hy.self_of_nhds hs
  have hfactor : Tendsto
      (fun α' : ℝ ↦
        chordDist x y α α' * Real.besselK 1 (chordDist x y α α') -
          chordDist x y α α' * Real.besselI 1 (chordDist x y α α') * kressLogKernel α α')
      (𝓝[≠] α) (𝓝 1) := by
    simpa [sub_zero] using (tendsto_mul_besselK_one_nhdsGT_zero.comp hr_gt).sub
      (tendsto_chordDist_mul_besselI_one_mul_kressLog hx.self_of_nhds hy.self_of_nhds hs)
  have hprod := (tendsto_auxKernelH_div_chordDist hx hy hx' hy' hs).mul hfactor
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hr_gt.eventually self_mem_nhdsWithin] with α' hrpos
  rw [mhDoubleLayerG2_apply]; field_simp [hrpos.ne']

/-- **Appendix B diagonal-limit counterexample**: on the counterclockwise unit circle
$(x(\alpha), y(\alpha)) = (\cos\alpha, \sin\alpha)$, the true diagonal limit of
$g_2(\alpha, \alpha')$ as $\alpha' \to \alpha$ is $-\frac{1}{4\pi}$, whereas the formula
$+\frac{1}{4\pi}\frac{x_\alpha y_{\alpha\alpha} - x_{\alpha\alpha} y_\alpha}
{x_\alpha^2 + y_\alpha^2}$ printed in the source manuscript evaluates to $+\frac{1}{4\pi}$,
which is strictly distinct from $-\frac{1}{4\pi}$. -/
theorem paper_g2_diag_erratum_counterexample (α : ℝ) :
    Tendsto (fun α' : ℝ ↦
        mhDoubleLayerG2 Real.cos Real.sin (fun t ↦ -Real.sin t) Real.cos α α')
      (𝓝[≠] α) (𝓝 (-(1 / (4 * Real.pi)))) ∧
    (1 / (4 * Real.pi)) *
      ((-Real.sin α) * (-Real.sin α) - (-Real.cos α) * Real.cos α) /
        ((-Real.sin α) ^ 2 + Real.cos α ^ 2) = 1 / (4 * Real.pi) ∧
    (1 / (4 * Real.pi) : ℝ) ≠ -(1 / (4 * Real.pi)) := by
  have hsc : (-Real.sin α) ^ 2 + Real.cos α ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq α; linarith
  have hs : 0 < curveArclengthDeriv (-Real.sin α) (Real.cos α) := by
    rw [curveArclengthDeriv_apply, hsc, Real.sqrt_one]; exact zero_lt_one
  have hlim := tendsto_mhDoubleLayerG2
    (Filter.Eventually.of_forall Real.hasDerivAt_cos)
    (Filter.Eventually.of_forall Real.hasDerivAt_sin)
    (Real.hasDerivAt_sin α).neg (Real.hasDerivAt_cos α) hs
  have hnum : (-Real.sin α) * (-Real.sin α) - (-Real.cos α) * Real.cos α = 1 := by
    have h := Real.sin_sq_add_cos_sq α; linarith
  have hval : -(1 / (4 * Real.pi)) *
      ((-Real.sin α) * (-Real.sin α) - (-Real.cos α) * Real.cos α) /
        ((-Real.sin α) ^ 2 + Real.cos α ^ 2) = -(1 / (4 * Real.pi)) := by
    rw [hnum, hsc]; ring
  refine ⟨by rwa [hval] at hlim, by rw [hnum, hsc]; ring, ?_⟩
  have hpi : 0 < 1 / (4 * Real.pi) := by positivity
  linarith

end CurveGeometry

/-! ### 2. Appendix C: $\theta$–$L$ Formulation and Small-Scale Decomposition -/

section ThetaLFormulation

/-- Derivation of the $\theta$–$L$ evolution equations
$s_{\alpha t} = T_\alpha + \theta_\alpha V$ and
$\theta_t = \frac{1}{s_\alpha}(\theta_\alpha T - V_\alpha)$ from the tangent-angle representation
$(x_\alpha, y_\alpha) = s_\alpha(\cos\theta, \sin\theta)$, the kinematic velocity
$(x_t, y_t) = V(\sin\theta, -\cos\theta) + T(\cos\theta, \sin\theta)$, and equality of mixed
partial derivatives $x_{\alpha t} = x_{t\alpha}$ and $y_{\alpha t} = y_{t\alpha}$. -/
theorem thetaL_evolution_equations {s_α s_αt θ θ_α θ_t V V_α T T_α : ℝ}
    (hs : s_α ≠ 0)
    (hx_mix : s_αt * Real.cos θ - s_α * Real.sin θ * θ_t =
      V_α * Real.sin θ + V * Real.cos θ * θ_α + T_α * Real.cos θ - T * Real.sin θ * θ_α)
    (hy_mix : s_αt * Real.sin θ + s_α * Real.cos θ * θ_t =
      -(V_α * Real.cos θ) + V * Real.sin θ * θ_α + T_α * Real.sin θ + T * Real.cos θ * θ_α) :
    s_αt = T_α + θ_α * V ∧ θ_t = (θ_α * T - V_α) / s_α := by
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hs_eq : s_αt = T_α + θ_α * V := by
    linear_combination Real.cos θ * hx_mix + Real.sin θ * hy_mix - (s_αt - (T_α + θ_α * V)) * hsc
  have hθ_eq : s_α * θ_t = θ_α * T - V_α := by
    linear_combination -Real.sin θ * hx_mix + Real.cos θ * hy_mix -
      (s_α * θ_t - (θ_α * T - V_α)) * hsc
  exact ⟨hs_eq, (eq_div_iff hs).mpr (by linarith)⟩

/-- Calculus-level derivation of the $\theta$–$L$ evolution equations from differentiable
functions $t \mapsto (s_\alpha(t), \theta(t))$ and $\alpha \mapsto (V(\alpha), T(\alpha),
\theta(\alpha))$ matching mixed partial derivatives at $(\alpha_0, t_0)$. -/
theorem thetaL_evolution_of_hasDerivAt {s_α θ_t_fn : ℝ → ℝ} {V T θ_α_fn : ℝ → ℝ}
    {t₀ α₀ s_αt θ_t V_α T_α θ_α : ℝ}
    (hs_pos : s_α t₀ ≠ 0)
    (hθ_eq : θ_t_fn t₀ = θ_α_fn α₀)
    (hs_d : HasDerivAt s_α s_αt t₀)
    (hθt_d : HasDerivAt θ_t_fn θ_t t₀)
    (hV_d : HasDerivAt V V_α α₀)
    (hT_d : HasDerivAt T T_α α₀)
    (hθα_d : HasDerivAt θ_α_fn θ_α α₀)
    (hx_eq : deriv (fun t ↦ s_α t * Real.cos (θ_t_fn t)) t₀ =
      deriv (fun α ↦ V α * Real.sin (θ_α_fn α) + T α * Real.cos (θ_α_fn α)) α₀)
    (hy_eq : deriv (fun t ↦ s_α t * Real.sin (θ_t_fn t)) t₀ =
      deriv (fun α ↦ -V α * Real.cos (θ_α_fn α) + T α * Real.sin (θ_α_fn α)) α₀) :
    s_αt = T_α + θ_α * V α₀ ∧ θ_t = (θ_α * T α₀ - V_α) / s_α t₀ := by
  have hxL : HasDerivAt (fun t ↦ s_α t * Real.cos (θ_t_fn t))
      (s_αt * Real.cos (θ_t_fn t₀) + s_α t₀ * (-Real.sin (θ_t_fn t₀) * θ_t)) t₀ :=
    hs_d.mul ((Real.hasDerivAt_cos (θ_t_fn t₀)).comp t₀ hθt_d)
  have hxR : HasDerivAt (fun α ↦ V α * Real.sin (θ_α_fn α) + T α * Real.cos (θ_α_fn α))
      (V_α * Real.sin (θ_α_fn α₀) + V α₀ * (Real.cos (θ_α_fn α₀) * θ_α) +
        (T_α * Real.cos (θ_α_fn α₀) + T α₀ * (-Real.sin (θ_α_fn α₀) * θ_α))) α₀ :=
    (hV_d.mul ((Real.hasDerivAt_sin (θ_α_fn α₀)).comp α₀ hθα_d)).add
      (hT_d.mul ((Real.hasDerivAt_cos (θ_α_fn α₀)).comp α₀ hθα_d))
  have hyL : HasDerivAt (fun t ↦ s_α t * Real.sin (θ_t_fn t))
      (s_αt * Real.sin (θ_t_fn t₀) + s_α t₀ * (Real.cos (θ_t_fn t₀) * θ_t)) t₀ :=
    hs_d.mul ((Real.hasDerivAt_sin (θ_t_fn t₀)).comp t₀ hθt_d)
  have hyR : HasDerivAt (fun α ↦ -V α * Real.cos (θ_α_fn α) + T α * Real.sin (θ_α_fn α))
      (-V_α * Real.cos (θ_α_fn α₀) + (-V α₀) * (-Real.sin (θ_α_fn α₀) * θ_α) +
        (T_α * Real.sin (θ_α_fn α₀) + T α₀ * (Real.cos (θ_α_fn α₀) * θ_α))) α₀ :=
    (hV_d.neg.mul ((Real.hasDerivAt_cos (θ_α_fn α₀)).comp α₀ hθα_d)).add
      (hT_d.mul ((Real.hasDerivAt_sin (θ_α_fn α₀)).comp α₀ hθα_d))
  rw [hxL.deriv, hxR.deriv, hθ_eq] at hx_eq
  rw [hyL.deriv, hyR.deriv, hθ_eq] at hy_eq
  exact thetaL_evolution_equations hs_pos (by linarith) (by linarith)

/-- Mean arclength growth rate $M = \frac{1}{2\pi} \int_0^{2\pi} \theta_\alpha(\alpha')
V(\alpha')\,\mathrm{d}\alpha'$. -/
def arclengthMeanRate (θ_α V : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u
/-- Unapplied definition of `arclengthMeanRate`. -/
theorem arclengthMeanRate_def :
    arclengthMeanRate = fun θ_α V ↦
      (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u := by rfl
/-- Evaluation of `arclengthMeanRate`. -/
@[simp] theorem arclengthMeanRate_apply (θ_α V : ℝ → ℝ) :
    arclengthMeanRate θ_α V =
      (1 / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u := by rfl

/-- Equal-arclength tangential velocity
$$
  T(\alpha) = \frac{\alpha}{2\pi}\int_0^{2\pi} \theta_{\alpha'} V(\alpha')\,\mathrm{d}\alpha'
              - \int_0^\alpha \theta_{\alpha'} V(\alpha')\,\mathrm{d}\alpha'.
$$ -/
def equalArclengthT (θ_α V : ℝ → ℝ) (α : ℝ) : ℝ :=
  (α / (2 * Real.pi)) * (∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u) -
    ∫ u in (0 : ℝ)..α, θ_α u * V u
/-- Unapplied definition of `equalArclengthT`. -/
theorem equalArclengthT_def (θ_α V : ℝ → ℝ) :
    equalArclengthT θ_α V = fun α ↦
      (α / (2 * Real.pi)) * (∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u) -
        ∫ u in (0 : ℝ)..α, θ_α u * V u := by rfl
/-- Evaluation of `equalArclengthT`. -/
theorem equalArclengthT_apply (θ_α V : ℝ → ℝ) (α : ℝ) :
    equalArclengthT θ_α V α =
      (α / (2 * Real.pi)) * (∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u) -
        ∫ u in (0 : ℝ)..α, θ_α u * V u := by rfl

/-- The equal-arclength tangential velocity vanishes at $\alpha = 0$. -/
@[simp] theorem equalArclengthT_zero (θ_α V : ℝ → ℝ) : equalArclengthT θ_α V 0 = 0 := by
  simp [equalArclengthT_apply]

/-- The equal-arclength tangential velocity vanishes at $\alpha = 2\pi$, preserving
$2\pi$-periodicity. -/
@[simp] theorem equalArclengthT_two_pi (θ_α V : ℝ → ℝ) :
    equalArclengthT θ_α V (2 * Real.pi) = 0 := by
  rw [equalArclengthT_apply, div_self (by positivity), one_mul, sub_self]

/-- Derivative of the equal-arclength tangential velocity: for continuous $\theta_\alpha$ and $V$,
$T_\alpha(\alpha) = M - \theta_\alpha(\alpha) V(\alpha)$, so $T_\alpha + \theta_\alpha V = M$ is
independent of $\alpha$. -/
theorem hasDerivAt_equalArclengthT {θ_α V : ℝ → ℝ}
    (hθ : Continuous θ_α) (hV : Continuous V) (α : ℝ) :
    HasDerivAt (equalArclengthT θ_α V) (arclengthMeanRate θ_α V - θ_α α * V α) α := by
  have hprod : Continuous (fun u ↦ θ_α u * V u) := hθ.mul hV
  have hlin : HasDerivAt
      (fun a ↦ (a / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u)
      (arclengthMeanRate θ_α V) α := by
    have h1 : HasDerivAt (fun a : ℝ ↦ a / (2 * Real.pi)) (1 / (2 * Real.pi)) α := by
      simpa using (hasDerivAt_id α).div_const (2 * Real.pi)
    simpa [arclengthMeanRate_apply] using
      h1.mul_const (∫ u in (0 : ℝ)..(2 * Real.pi), θ_α u * V u)
  exact hlin.sub (intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable 0 α)
    (hprod.stronglyMeasurableAtFilter volume (𝓝 α)) hprod.continuousAt)

/-- Under the equal-arclength tangential velocity, $s_{\alpha t}(\alpha) = T_\alpha(\alpha) +
\theta_\alpha(\alpha) V(\alpha) = M$ is independent of $\alpha$. -/
theorem equalArclengthT_deriv_add_eq_mean {θ_α V : ℝ → ℝ}
    (hθ : Continuous θ_α) (hV : Continuous V) (α : ℝ) :
    deriv (equalArclengthT θ_α V) α + θ_α α * V α = arclengthMeanRate θ_α V := by
  rw [(hasDerivAt_equalArclengthT hθ hV α).deriv]; ring

/-! #### Periodic Hilbert Transform and Small-Scale Decomposition Symbol -/

/-- Truncated principal-value periodic Hilbert transform integral of a complex-valued
$2\pi$-periodic function:
$$
  \mathcal{H}_\varepsilon[f](\alpha)
  = \frac{1}{2\pi} \int_\varepsilon^{2\pi - \varepsilon}
      f(\alpha - t)\,\cot\!\left(\frac{t}{2}\right)\,\mathrm{d}t.
$$ -/
def periodicHilbertTrunc (f : ℝ → ℂ) (α ε : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t in ε..(2 * Real.pi - ε), f (α - t) * (Real.cot (t / 2) : ℂ)
/-- Unapplied definition of `periodicHilbertTrunc`. -/
theorem periodicHilbertTrunc_def :
    periodicHilbertTrunc = fun f α ε ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in ε..(2 * Real.pi - ε), f (α - t) * (Real.cot (t / 2) : ℂ) := by rfl
/-- Evaluation of `periodicHilbertTrunc`. -/
@[simp] theorem periodicHilbertTrunc_apply (f : ℝ → ℂ) (α ε : ℝ) :
    periodicHilbertTrunc f α ε =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in ε..(2 * Real.pi - ε), f (α - t) * (Real.cot (t / 2) : ℂ) := by rfl

private lemma continuousOn_cot_half {ε : ℝ} (hε0 : 0 < ε) (hε2pi : ε < 2 * Real.pi) :
    ContinuousOn (fun t ↦ Real.cot (t / 2)) (Set.uIcc ε (2 * Real.pi - ε)) := by
  intro t ht
  rw [Set.mem_uIcc] at ht
  have ht_pos : 0 < t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have ht_lt : t < 2 * Real.pi := by rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show (fun u ↦ Real.cot (u / 2)) = fun u ↦ Real.cos (u / 2) / Real.sin (u / 2) from
    funext fun u ↦ Real.cot_eq_cos_div_sin (u / 2)]
  exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.div
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
    hsin_pos.ne').continuousWithinAt

/-- Integrability of $\cos(k t) \cot(t / 2)$ on $[\varepsilon, 2\pi - \varepsilon]$ for every
mode $k \in \mathbb{Z}$ and truncation parameter $0 < \varepsilon < 2\pi$. -/
theorem intervalIntegrable_cos_mul_cot_half_trunc (k : ℤ) {ε : ℝ}
    (hε0 : 0 < ε) (hε2pi : ε < 2 * Real.pi) :
    IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * t) * Real.cot (t / 2))
      volume ε (2 * Real.pi - ε) :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_cot_half hε0 hε2pi)).intervalIntegrable

/-- For every integer mode $k \in \mathbb{Z}$ and truncation $0 < \varepsilon < 2\pi$, the
cosine-cotangent integral over $[\varepsilon, 2\pi - \varepsilon]$ vanishes identically by odd
symmetry about $\pi$. -/
theorem integral_cos_mul_cot_half_trunc (k : ℤ) {ε : ℝ}
    (hε0 : 0 < ε) (hε2pi : ε < 2 * Real.pi) :
    ∫ t in ε..(2 * Real.pi - ε), Real.cos ((k : ℝ) * t) * Real.cot (t / 2) = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos ((k : ℝ) * t) * Real.cot (t / 2)
  have hint : IntervalIntegrable g volume ε (2 * Real.pi - ε) :=
    intervalIntegrable_cos_mul_cot_half_trunc k hε0 hε2pi
  have hpi_mem : Real.pi ∈ Set.uIcc ε (2 * Real.pi - ε) := by
    rw [Set.mem_uIcc]
    rcases le_total ε Real.pi with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  have hint₁ : IntervalIntegrable g volume ε Real.pi :=
    hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi_mem)
  have hint₂ : IntervalIntegrable g volume Real.pi (2 * Real.pi - ε) :=
    hint.mono_set (Set.uIcc_subset_uIcc hpi_mem Set.right_mem_uIcc)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hsym : ∀ t : ℝ, g (2 * Real.pi - t) = -g t := fun t ↦ by
    simp only [g]
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi - t)) = Real.cos ((k : ℝ) * t) := by
      rw [show (k : ℝ) * (2 * Real.pi - t) = -((k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hcot : Real.cot ((2 * Real.pi - t) / 2) = -Real.cot (t / 2) := by
      rw [show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring, Real.cot_eq_cos_div_sin,
        Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
    rw [hcos, hcot]; ring
  have hcomp := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
    (a := Real.pi) (b := 2 * Real.pi - ε)
  rw [show 2 * Real.pi - (2 * Real.pi - ε) = ε by ring,
    show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
  have hneg : (∫ t in Real.pi..(2 * Real.pi - ε), g (2 * Real.pi - t)) =
      -(∫ t in Real.pi..(2 * Real.pi - ε), g t) := by simp_rw [hsym, intervalIntegral.integral_neg]
  linarith

private lemma sin_nat_mul_cot_half_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (hsin : Real.sin (t / 2) ≠ 0) :
    Real.sin ((n : ℝ) * t) * Real.cot (t / 2) =
      1 + 2 * (∑ j ∈ Finset.Ico 1 n, Real.cos ((j : ℝ) * t)) + Real.cos ((n : ℝ) * t) := by
  rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_eq_iff hsin]
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    have h1 := Real.sin_two_mul (t / 2)
    have h2 := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1 h2; rw [h1, h2]; ring
  | succ m hm ih =>
    have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hstep :
        (Real.sin (((m + 1 : ℕ) : ℝ) * t) - Real.sin ((m : ℝ) * t)) * Real.cos (t / 2) =
          (Real.cos ((m : ℝ) * t) + Real.cos (((m + 1 : ℕ) : ℝ) * t)) * Real.sin (t / 2) := by
      have ha := Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * t) (t / 2)
      have hb := Real.two_mul_sin_mul_cos ((m : ℝ) * t) (t / 2)
      have hc := Real.two_mul_sin_mul_cos (t / 2) ((m : ℝ) * t)
      have hd := Real.two_mul_sin_mul_cos (t / 2) (((m + 1 : ℕ) : ℝ) * t)
      have h1 : ((m + 1 : ℕ) : ℝ) * t - t / 2 = (m : ℝ) * t + t / 2 := by push_cast; ring
      rw [h1] at ha
      rw [show t / 2 - (m : ℝ) * t = -((m : ℝ) * t - t / 2) by ring,
        show t / 2 + (m : ℝ) * t = (m : ℝ) * t + t / 2 by ring, Real.sin_neg] at hc
      rw [show t / 2 - ((m + 1 : ℕ) : ℝ) * t = -(((m + 1 : ℕ) : ℝ) * t - t / 2) by ring,
        show t / 2 + ((m + 1 : ℕ) : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t + t / 2 by ring,
        h1, Real.sin_neg] at hd
      linarith
    linarith

private lemma integral_cos_nat_mul_two_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * t) = 0 := by
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) hjne
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsin : Real.sin ((j : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (j : ℝ) * (2 * Real.pi) = ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * j)
  simpa [mul_zero, integral_cos, hsin] using h

private lemma sin_int_mul_cot_half_eq (k : ℤ) {t : ℝ} (hsin : Real.sin (t / 2) ≠ 0) :
    Real.sin ((k : ℝ) * t) * Real.cot (t / 2) = (k.sign : ℝ) *
      (1 + 2 * (∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) +
        Real.cos ((k.natAbs : ℝ) * t)) := by
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have hn1 : 1 ≤ k.natAbs := by omega
    have hk : (k : ℝ) = -(k.natAbs : ℝ) := by
      have hk' : k = -(k.natAbs : ℤ) := by omega
      exact_mod_cast hk'
    rw [Int.sign_eq_neg_one_of_neg hlt, Int.cast_neg, Int.cast_one, neg_one_mul,
      hk, neg_mul, Real.sin_neg, neg_mul, sin_nat_mul_cot_half_eq hn1 hsin]
  · simp
  · have hn1 : 1 ≤ k.natAbs := by omega
    have hk : (k : ℝ) = (k.natAbs : ℝ) := by
      have hk' : k = (k.natAbs : ℤ) := by omega
      simpa using congrArg (Int.cast (R := ℝ)) hk'
    rw [Int.sign_eq_one_of_pos hgt, Int.cast_one, one_mul, hk,
      sin_nat_mul_cot_half_eq hn1 hsin]

/-- Exact Fourier sine-cotangent integral over $[0, 2\pi]$ for every mode $k \in \mathbb{Z}$:
$$
  \int_0^{2\pi} \sin(k t)\,\cot\!\left(\frac{t}{2}\right)\,\mathrm{d}t = 2\pi\,\mathrm{sgn}(k).
$$ -/
theorem integral_sin_mul_cot_half (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t) * Real.cot (t / 2) =
      2 * Real.pi * (k.sign : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hn1 : 1 ≤ k.natAbs := by omega
  let Q : ℝ → ℝ := fun t ↦
    1 + 2 * (∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) +
      Real.cos ((k.natAbs : ℝ) * t)
  have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t) * Real.cot (t / 2)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (k.sign : ℝ) * Q t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ 2 * Real.pi by simp [ae_iff]] with t ht hmem
    rw [Set.uIoc_of_le (by positivity)] at hmem
    exact sin_int_mul_cot_half_eq k
      (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hmem.1]) (by linarith [lt_of_le_of_ne hmem.2 ht])).ne'
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsum_cont : Continuous (fun t ↦ 2 * ∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcos_cont : Continuous (fun t ↦ Real.cos ((k.natAbs : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsum_zero : (∫ t in (0 : ℝ)..(2 * Real.pi),
      2 * ∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_zero]; · simp
      · intro j hj; exact integral_cos_nat_mul_two_pi (Finset.mem_Ico.mp hj).1
    · exact fun j _ ↦
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h1 : IntervalIntegrable
      (fun t ↦ (1 : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t))
      volume 0 (2 * Real.pi) := (continuous_const.add hsum_cont).intervalIntegrable _ _
  rw [show (fun t ↦ Q t) = fun t ↦
      ((1 : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) +
        Real.cos ((k.natAbs : ℝ) * t) from rfl,
    intervalIntegral.integral_add h1 (hcos_cont.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (hsum_cont.intervalIntegrable _ _),
    intervalIntegral.integral_const, hsum_zero, integral_cos_nat_mul_two_pi hn1]
  simp [mul_comm]

/-- Principal-value periodic Hilbert transform symbol on Fourier harmonics $e^{i k \alpha}$:
for every $k \in \mathbb{Z}$ and $\alpha \in \mathbb{R}$,
$$
  \lim_{\varepsilon \to 0^+} \frac{1}{2\pi}
    \int_\varepsilon^{2\pi - \varepsilon}
      e^{i k (\alpha - t)}\,\cot\!\left(\frac{t}{2}\right)\,\mathrm{d}t
  = -i\,\mathrm{sgn}(k)\,e^{i k \alpha}.
$$ -/
theorem tendsto_periodicHilbertTrunc_exp (k : ℤ) (α : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ periodicHilbertTrunc (fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * θ)) α ε)
      (𝓝[>] 0)
      (𝓝 (-Complex.I * (k.sign : ℂ) * Complex.exp (Complex.I * (k : ℂ) * α))) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsplit_ev : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      periodicHilbertTrunc (fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * θ)) α ε =
        -Complex.I * Complex.exp (Complex.I * (k : ℂ) * α) * ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((∫ t in ε..(2 * Real.pi - ε), Real.sin ((k : ℝ) * t) * Real.cot (t / 2) : ℝ) : ℂ) := by
    intro ε hε0 hεpi
    rw [periodicHilbertTrunc_apply]
    have hfact : ∀ t : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * ((α - t : ℝ) : ℂ)) * (Real.cot (t / 2) : ℂ) =
          Complex.exp (Complex.I * (k : ℂ) * α) *
            (((Real.cos ((k : ℝ) * t) * Real.cot (t / 2) : ℝ) : ℂ) -
              Complex.I * ((Real.sin ((k : ℝ) * t) * Real.cot (t / 2) : ℝ) : ℂ)) := fun t ↦ by
      have hexp : Complex.exp (Complex.I * (k : ℂ) * ((α - t : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * α) *
            Complex.exp (((-((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    simp_rw [hfact, intervalIntegral.integral_const_mul]
    have hcont_cot : ContinuousOn (fun t ↦ Real.cot (t / 2)) (Set.uIcc ε (2 * Real.pi - ε)) :=
      continuousOn_cot_half hε0 (by linarith [Real.pi_pos])
    have hci : IntervalIntegrable
        (fun t ↦ ((Real.cos ((k : ℝ) * t) * Real.cot (t / 2) : ℝ) : ℂ))
        volume ε (2 * Real.pi - ε) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hcont_cot)).intervalIntegrable
    have hsi : IntervalIntegrable
        (fun t ↦ Complex.I * ((Real.sin ((k : ℝ) * t) * Real.cot (t / 2) : ℝ) : ℂ))
        volume ε (2 * Real.pi - ε) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hcont_cot))).intervalIntegrable
    rw [intervalIntegral.integral_sub hci hsi, intervalIntegral.integral_ofReal,
      integral_cos_mul_cot_half_trunc k hε0 (by linarith [Real.pi_pos]), Complex.ofReal_zero,
      zero_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; ring
  have hsin_tendsto :
      Tendsto (fun ε : ℝ ↦ ∫ t in ε..(2 * Real.pi - ε), Real.sin ((k : ℝ) * t) * Real.cot (t / 2))
        (𝓝[>] 0) (𝓝 (2 * Real.pi * (k.sign : ℝ))) := by
    let P : ℝ → ℝ := fun t ↦ (k.sign : ℝ) *
      (1 + 2 * (∑ j ∈ Finset.Ico 1 k.natAbs, Real.cos ((j : ℝ) * t)) +
        Real.cos ((k.natAbs : ℝ) * t))
    have hPcont : Continuous P :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hPeq : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        Real.sin ((k : ℝ) * t) * Real.cot (t / 2) = P t := fun t ht ↦
      sin_int_mul_cot_half_eq k
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'
    have hPint : ∫ t in (0 : ℝ)..(2 * Real.pi), P t = 2 * Real.pi * (k.sign : ℝ) := by
      rw [← integral_sin_mul_cot_half k]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ 2 * Real.pi by simp [ae_iff]] with t ht hmem
      rw [Set.uIoc_of_le (by positivity)] at hmem
      exact (hPeq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
    let F : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, P t
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hPcont.intervalIntegrable 0 u)
        (hPcont.stronglyMeasurableAtFilter volume (𝓝 u)) hPcont.continuousAt).continuousAt
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
      have hsub : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝 (0 : ℝ)) (𝓝 (2 * Real.pi - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hsub; exact hsub.mono_left nhdsWithin_le_nhds
    have hF_lim : Tendsto (fun ε : ℝ ↦ F (2 * Real.pi - ε) - F ε)
        (𝓝[>] 0) (𝓝 (F (2 * Real.pi) - F 0)) :=
      (hF_cont.continuousAt.tendsto.comp h1).sub
        (hF_cont.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds))
    rw [show F 0 = 0 from intervalIntegral.integral_same, sub_zero,
      show F (2 * Real.pi) = 2 * Real.pi * (k.sign : ℝ) from hPint] at hF_lim
    refine hF_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with ε hε0 hεpi
    rw [Set.mem_Ioi] at hε0; rw [Set.mem_Iio] at hεpi
    have hcongr_ε : (∫ t in ε..(2 * Real.pi - ε), Real.sin ((k : ℝ) * t) * Real.cot (t / 2)) =
        ∫ t in ε..(2 * Real.pi - ε), P t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact hPeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [F]
    rw [hcongr_ε, ← intervalIntegral.integral_add_adjacent_intervals
      (hPcont.intervalIntegrable 0 ε) (hPcont.intervalIntegrable ε (2 * Real.pi - ε))]; ring
  have hmain := (tendsto_const_nhds (x := -Complex.I * Complex.exp (Complex.I * (k : ℂ) * α) *
      ((1 / (2 * Real.pi) : ℝ) : ℂ))).mul
    (Complex.continuous_ofReal.tendsto _ |>.comp hsin_tendsto)
  rw [show -Complex.I * Complex.exp (Complex.I * (k : ℂ) * α) * ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((2 * Real.pi * (k.sign : ℝ) : ℝ) : ℂ) =
      -Complex.I * (k.sign : ℂ) * Complex.exp (Complex.I * (k : ℂ) * α) by
        push_cast; field_simp [hpi_ne]] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with ε hε0 hεpi
  exact (hsplit_ev ε hε0 hεpi).symm

/-- Exact third-derivative identity on Fourier modes:
$\partial_\alpha^3 (e^{i k \alpha}) = -i k^3 e^{i k \alpha}$. -/
theorem hasDerivAt_third_exp_fourier (k : ℤ) (α : ℝ) :
    HasDerivAt
      (fun θ : ℝ ↦ (Complex.I * (k : ℂ)) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * θ))
      (-Complex.I * (k : ℂ) ^ 3 * Complex.exp (Complex.I * (k : ℂ) * α)) α := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * θ))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * α)) α := by
    have ha : HasDerivAt (fun θ : ℝ ↦ Complex.I * (k : ℂ) * (θ : ℂ)) (Complex.I * (k : ℂ)) α := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (k : ℂ))
    simpa [mul_comm] using ha.cexp
  convert h1.const_mul ((Complex.I * (k : ℂ)) ^ 2) using 1
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  rw [← hI3]; ring

/-- Exact small-scale decomposition (SSD) Fourier symbol identity:
applying the principal-value periodic Hilbert transform to
$\partial_\alpha^3 (e^{i k \alpha}) = -i k^3 e^{i k \alpha}$ yields $-|k|^3 e^{i k \alpha}$,
giving the stiffness coefficient $-|k|^3 / s_\alpha^3$ in the Fourier ODE
$\hat\theta_t = -(|k|^3 / s_\alpha^3)\hat\theta + \hat N$. -/
theorem tendsto_periodicHilbertTrunc_thirdDeriv_exp (k : ℤ) (α : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        periodicHilbertTrunc
          (fun θ ↦ -Complex.I * (k : ℂ) ^ 3 * Complex.exp (Complex.I * (k : ℂ) * θ)) α ε)
      (𝓝[>] 0)
      (𝓝 (-((|k| : ℤ) : ℂ) ^ 3 * Complex.exp (Complex.I * (k : ℂ) * α))) := by
  have hbase := (tendsto_periodicHilbertTrunc_exp k α).const_mul (-Complex.I * (k : ℂ) ^ 3)
  have habs_cube : (k : ℂ) ^ 3 * (k.sign : ℂ) = ((|k| : ℤ) : ℂ) ^ 3 := by
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, abs_of_neg hlt]; push_cast; ring
    · simp
    · rw [Int.sign_eq_one_of_pos hgt, abs_of_pos hgt]; push_cast; ring
  have hcoef : (-Complex.I * (k : ℂ) ^ 3) * (-Complex.I * (k.sign : ℂ)) =
      -(((|k| : ℤ) : ℂ) ^ 3) := by
    calc (-Complex.I * (k : ℂ) ^ 3) * (-Complex.I * (k.sign : ℂ))
        = (Complex.I * Complex.I) * ((k : ℂ) ^ 3 * (k.sign : ℂ)) := by ring
      _ = -(((|k| : ℤ) : ℂ) ^ 3) := by rw [Complex.I_mul_I, habs_cube]; ring
  rw [show (-Complex.I * (k : ℂ) ^ 3) *
      (-Complex.I * (k.sign : ℂ) * Complex.exp (Complex.I * (k : ℂ) * α)) =
      -(((|k| : ℤ) : ℂ) ^ 3) * Complex.exp (Complex.I * (k : ℂ) * α) by
        rw [← mul_assoc, hcoef]] at hbase
  refine hbase.congr fun ε ↦ ?_
  rw [periodicHilbertTrunc_apply, periodicHilbertTrunc_apply]
  have hmul : ∀ t : ℝ,
      -Complex.I * (k : ℂ) ^ 3 * Complex.exp (Complex.I * (k : ℂ) * ((α - t : ℝ) : ℂ)) *
          (Real.cot (t / 2) : ℂ) =
        (-Complex.I * (k : ℂ) ^ 3) *
          (Complex.exp (Complex.I * (k : ℂ) * ((α - t : ℝ) : ℂ)) * (Real.cot (t / 2) : ℂ)) :=
    fun t ↦ by ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]; ring

/-- Small-scale decomposition Fourier ODE: multiplying the Hilbert-transform symbol by
$1 / s_\alpha^3$ yields $\hat\theta_t = -(|k|^3 / s_\alpha^3)\hat\theta + \hat N$. -/
theorem ssd_fourier_ode_symbol (k : ℤ) (s_α : ℝ) (θhat Nhat : ℂ) :
    ((1 / s_α ^ 3 : ℝ) : ℂ) * (-((|k| : ℤ) : ℂ) ^ 3 * θhat) + Nhat =
      -((((|k| : ℝ) ^ 3 / s_α ^ 3 : ℝ) : ℂ)) * θhat + Nhat := by
  have habs : ((|k| : ℤ) : ℂ) = (((|k| : ℤ) : ℝ) : ℂ) := by norm_cast
  rw [habs]; push_cast; ring

end ThetaLFormulation

/-! ### 3. Appendix D & Section 6.1: Time Stepping, Reconstruction, and Convergence -/

section TimeStepping

/-- Integrating factor of the linear propagator method:
$$
  e_k(t_1, t_2) = \exp\!\left(-|k|^3 \int_{t_1}^{t_2} \frac{\mathrm{d}t}{s_\alpha(t)^3}\right).
$$ -/
def integratingFactor (k : ℤ) (s_α : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-((|k| : ℝ) ^ 3) * ∫ t in t₁..t₂, 1 / (s_α t) ^ 3)
/-- Unapplied definition of `integratingFactor`. -/
theorem integratingFactor_def :
    integratingFactor = fun (k : ℤ) (s_α : ℝ → ℝ) (t₁ t₂ : ℝ) ↦
      Real.exp (-((|k| : ℝ) ^ 3) * ∫ t in t₁..t₂, 1 / (s_α t) ^ 3) := by rfl
/-- Evaluation of `integratingFactor`. -/
theorem integratingFactor_apply (k : ℤ) (s_α : ℝ → ℝ) (t₁ t₂ : ℝ) :
    integratingFactor k s_α t₁ t₂ =
      Real.exp (-((|k| : ℝ) ^ 3) * ∫ t in t₁..t₂, 1 / (s_α t) ^ 3) := by rfl

/-- The integrating factor over a zero-length time interval equals $1$. -/
@[simp] theorem integratingFactor_self (k : ℤ) (s_α : ℝ → ℝ) (t : ℝ) :
    integratingFactor k s_α t t = 1 := by simp [integratingFactor_apply]

/-- The integrating factor for the zero Fourier mode $k = 0$ equals $1$. -/
@[simp] theorem integratingFactor_zero_mode (s_α : ℝ → ℝ) (t₁ t₂ : ℝ) :
    integratingFactor 0 s_α t₁ t₂ = 1 := by simp [integratingFactor_apply]

/-- The integrating factor is strictly positive everywhere. -/
theorem integratingFactor_pos (k : ℤ) (s_α : ℝ → ℝ) (t₁ t₂ : ℝ) :
    0 < integratingFactor k s_α t₁ t₂ := Real.exp_pos _

/-- Semigroup property $e_k(t_1, t_2)\,e_k(t_2, t_3) = e_k(t_1, t_3)$. -/
theorem integratingFactor_mul (k : ℤ) {s_α : ℝ → ℝ} {t₁ t₂ t₃ : ℝ}
    (h₁₂ : IntervalIntegrable (fun t ↦ 1 / (s_α t) ^ 3) volume t₁ t₂)
    (h₂₃ : IntervalIntegrable (fun t ↦ 1 / (s_α t) ^ 3) volume t₂ t₃) :
    integratingFactor k s_α t₁ t₂ * integratingFactor k s_α t₂ t₃ =
      integratingFactor k s_α t₁ t₃ := by
  rw [integratingFactor_apply, integratingFactor_apply, integratingFactor_apply,
    ← Real.exp_add, ← mul_add, intervalIntegral.integral_add_adjacent_intervals h₁₂ h₂₃]

/-- Forward-time damping bound: $e_k(t_1, t_2) \le 1$ whenever $t_1 \le t_2$, $s_\alpha > 0$
on $[t_1, t_2]$, and $1 / s_\alpha^3$ is interval-integrable on $[t_1, t_2]$. -/
theorem integratingFactor_le_one (k : ℤ) {s_α : ℝ → ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hs : ∀ t ∈ Set.Icc t₁ t₂, 0 < s_α t)
    (hint : IntervalIntegrable (fun t ↦ 1 / (s_α t) ^ 3) volume t₁ t₂) :
    integratingFactor k s_α t₁ t₂ ≤ 1 := by
  rw [integratingFactor_apply]
  have hint_nonneg : 0 ≤ ∫ t in t₁..t₂, 1 / (s_α t) ^ 3 :=
    ((intervalIntegral.integral_const (a := t₁) (b := t₂) (0 : ℝ)).trans
      (smul_zero _)).symm.trans_le
      (intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        fun t ht ↦ by have := hs t ht; positivity)
  have hk_nonneg : 0 ≤ (|k| : ℝ) ^ 3 := by positivity
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Exact Duhamel / variation-of-constants identity for the SSD Fourier ODE
$\hat\theta_t(t) = -(|k|^3 / s_\alpha(t)^3)\hat\theta(t) + \hat N(t)$:
$$
  \hat\theta(t_2) = e_k(t_1, t_2)\,\hat\theta(t_1)
    + \int_{t_1}^{t_2} e_k(t, t_2)\,\hat N(t)\,\mathrm{d}t.
$$ -/
theorem duhamel_formula_ssd_ode (k : ℤ) {s_α : ℝ → ℝ} {θhat Nhat : ℝ → ℂ} {t₁ t₂ : ℝ}
    (hs_cont : Continuous s_α) (hs_pos : ∀ t, 0 < s_α t)
    (hN_cont : Continuous Nhat)
    (hode : ∀ t, HasDerivAt θhat
      (-((((|k| : ℝ) ^ 3 / (s_α t) ^ 3 : ℝ) : ℂ)) * θhat t + Nhat t) t) :
    θhat t₂ =
      (integratingFactor k s_α t₁ t₂ : ℂ) * θhat t₁ +
        ∫ t in t₁..t₂, (integratingFactor k s_α t t₂ : ℂ) * Nhat t := by
  have hinv_cont : Continuous (fun t ↦ 1 / (s_α t) ^ 3) :=
    continuous_const.div (hs_cont.pow 3) fun t ↦ pow_ne_zero 3 (hs_pos t).ne'
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (((|k| : ℝ) ^ 3) * ∫ u in t₁..t, 1 / (s_α u) ^ 3)
  have hΦ_deriv : ∀ t, HasDerivAt Φ (((|k| : ℝ) ^ 3 / (s_α t) ^ 3) * Φ t) t := fun t ↦ by
    have hint_d : HasDerivAt (fun u ↦ ∫ s in t₁..u, 1 / (s_α s) ^ 3) (1 / (s_α t) ^ 3) t :=
      intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable t₁ t)
        (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hinv_cont.continuousAt
    convert (hint_d.const_mul ((|k| : ℝ) ^ 3)).exp using 1; dsimp only [Φ]; ring
  have hprod_deriv : ∀ t, HasDerivAt (fun u ↦ (Φ u : ℂ) * θhat u) ((Φ t : ℂ) * Nhat t) t :=
    fun t ↦ by convert (hΦ_deriv t).ofReal_comp.mul (hode t) using 1; push_cast; ring
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod_deriv t)
    (((Complex.continuous_ofReal.comp hΦ_cont).mul hN_cont).intervalIntegrable t₁ t₂)
  have hΦ1 : Φ t₁ = 1 := by simp [Φ]
  have hΦ2_ne : (Φ t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hΦ_inv : ∀ t, (integratingFactor k s_α t t₂ : ℂ) = (Φ t : ℂ) * (Φ t₂ : ℂ)⁻¹ := fun t ↦ by
    rw [integratingFactor_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; dsimp only [Φ]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1
    have hsplit : (∫ u in t₁..t, 1 / (s_α u) ^ 3) + (∫ u in t..t₂, 1 / (s_α u) ^ 3) =
        ∫ u in t₁..t₂, 1 / (s_α u) ^ 3 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hinv_cont.intervalIntegrable t₁ t) (hinv_cont.intervalIntegrable t t₂)
    linear_combination -((|k| : ℝ) ^ 3) * hsplit
  have hrel : (Φ t₂ : ℂ) * θhat t₂ = θhat t₁ + ∫ t in t₁..t₂, (Φ t : ℂ) * Nhat t := by
    rw [hΦ1, Complex.ofReal_one, one_mul] at hFTC; linear_combination -hFTC
  have hmul_inv : θhat t₂ =
      (Φ t₂ : ℂ)⁻¹ * θhat t₁ + (Φ t₂ : ℂ)⁻¹ * ∫ t in t₁..t₂, (Φ t : ℂ) * Nhat t := by
    apply mul_left_cancel₀ hΦ2_ne
    rw [hrel, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hΦ2_ne, one_mul, one_mul]
  rw [hmul_inv, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [hΦ_inv t₁, hΦ1, Complex.ofReal_one, one_mul]
  · exact intervalIntegral.integral_congr fun t _ ↦ by rw [hΦ_inv t]; ring

/-- Second-order linear propagator Adams–Bashforth update step for mode $\hat\theta(k)$. -/
def linearPropagatorAB2Step (dt e_curr e_prev : ℝ) (θ_n N_n N_prev : ℂ) : ℂ :=
  (e_curr : ℂ) * θ_n + ((dt / 2 : ℝ) : ℂ) * (3 * (e_curr : ℂ) * N_n - (e_prev : ℂ) * N_prev)
/-- Unapplied definition of `linearPropagatorAB2Step`. -/
theorem linearPropagatorAB2Step_def :
    linearPropagatorAB2Step = fun (dt e_curr e_prev : ℝ) (θ_n N_n N_prev : ℂ) ↦
      (e_curr : ℂ) * θ_n +
        ((dt / 2 : ℝ) : ℂ) * (3 * (e_curr : ℂ) * N_n - (e_prev : ℂ) * N_prev) := by rfl
/-- Evaluation of `linearPropagatorAB2Step`. -/
@[simp] theorem linearPropagatorAB2Step_apply (dt e_curr e_prev : ℝ) (θ_n N_n N_prev : ℂ) :
    linearPropagatorAB2Step dt e_curr e_prev θ_n N_n N_prev =
      (e_curr : ℂ) * θ_n +
        ((dt / 2 : ℝ) : ℂ) * (3 * (e_curr : ℂ) * N_n - (e_prev : ℂ) * N_prev) := by rfl

/-- Explicit second-order Adams–Bashforth update $u^{n+1} = u^n + \frac{\Delta t}{2}(3 f^n -
f^{n-1})$ on a real scalar quantity (used for $s_\alpha$ and reference-point coordinates). -/
def adamsBashforth2Step (dt u_n f_n f_prev : ℝ) : ℝ := u_n + (dt / 2) * (3 * f_n - f_prev)
/-- Unapplied definition of `adamsBashforth2Step`. -/
theorem adamsBashforth2Step_def :
    adamsBashforth2Step = fun dt u_n f_n f_prev ↦ u_n + (dt / 2) * (3 * f_n - f_prev) := by rfl
/-- Evaluation of `adamsBashforth2Step`. -/
@[simp] theorem adamsBashforth2Step_apply (dt u_n f_n f_prev : ℝ) :
    adamsBashforth2Step dt u_n f_n f_prev = u_n + (dt / 2) * (3 * f_n - f_prev) := by rfl

/-- Setting both integrating factors to $1$ reduces `linearPropagatorAB2Step` to the explicit
second-order Adams–Bashforth scheme. -/
theorem linearPropagatorAB2Step_eq_explicit_AB2 (dt : ℝ) (θ_n N_n N_prev : ℂ) :
    linearPropagatorAB2Step dt 1 1 θ_n N_n N_prev =
      θ_n + ((dt / 2 : ℝ) : ℂ) * (3 * N_n - N_prev) := by
  simp [linearPropagatorAB2Step_apply]

/-- Second-order explicit Adams–Bashforth quadrature is exact on every affine function
$g(t) = a + b t$ over $[t_n, t_n + \Delta t]$. -/
theorem adamsBashforth2_exact_affine (a b t_n dt : ℝ) :
    (dt / 2) * (3 * (a + b * t_n) - (a + b * (t_n - dt))) =
      ∫ t in t_n..(t_n + dt), (a + b * t) := by
  have hderiv : ∀ t, HasDerivAt (fun u : ℝ ↦ a * u + (b / 2) * u ^ 2) (a + b * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ a * u) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun u : ℝ ↦ (b / 2) * u ^ 2) (b * t) t := by
      convert (by simpa [pow_one] using hasDerivAt_pow 2 t :
        HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t).const_mul (b / 2) using 1; ring
    exact h1.add h2
  have hcont : Continuous (fun t : ℝ ↦ a + b * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]; ring

/-- Single-step trapezoidal quadrature for the integrating-factor exponent is exact on every
affine integrand $g(t) = a + b t$ over $[t_n, t_n + \Delta t]$. -/
theorem trapz_oneStep_exact_affine (a b t_n dt : ℝ) :
    (dt / 2) * ((a + b * t_n) + (a + b * (t_n + dt))) =
      ∫ t in t_n..(t_n + dt), (a + b * t) := by
  rw [← adamsBashforth2_exact_affine a b t_n dt]; ring

/-- Two-step composite trapezoidal quadrature for the integrating-factor exponent over
$[t_n - \Delta t, t_n + \Delta t]$ is exact on every affine integrand $g(t) = a + b t$. -/
theorem trapz_twoStep_exact_affine (a b t_n dt : ℝ) :
    dt * ((a + b * (t_n - dt)) / 2 + (a + b * t_n) + (a + b * (t_n + dt)) / 2) =
      ∫ t in (t_n - dt)..(t_n + dt), (a + b * t) := by
  have hcont : Continuous (fun t : ℝ ↦ a + b * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (t_n - dt) t_n) (hcont.intervalIntegrable t_n (t_n + dt))]
  have h1 := trapz_oneStep_exact_affine a b (t_n - dt) dt
  have h2 := trapz_oneStep_exact_affine a b t_n dt
  rw [show t_n - dt + dt = t_n by ring] at h1; linarith

/-- Second-order Adams–Bashforth update for the reference point $(x(0, t), y(0, t))$ along the
normal velocity $V \hat{\mathbf{n}} = V(\sin\theta, -\cos\theta)$. -/
def referencePointAB2Step (dt : ℝ) (p_n : EuclideanSpace ℝ (Fin 2))
    (V_n θ_n V_prev θ_prev : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p_n + (dt / 2) •
    ((3 * V_n) • planarVec (Real.sin θ_n) (-Real.cos θ_n) -
      V_prev • planarVec (Real.sin θ_prev) (-Real.cos θ_prev))
/-- Unapplied definition of `referencePointAB2Step`. -/
theorem referencePointAB2Step_def :
    referencePointAB2Step = fun dt p_n V_n θ_n V_prev θ_prev ↦
      p_n + (dt / 2) •
        ((3 * V_n) • planarVec (Real.sin θ_n) (-Real.cos θ_n) -
          V_prev • planarVec (Real.sin θ_prev) (-Real.cos θ_prev)) := by rfl
/-- Evaluation of `referencePointAB2Step`. -/
@[simp] theorem referencePointAB2Step_apply (dt : ℝ) (p_n : EuclideanSpace ℝ (Fin 2))
    (V_n θ_n V_prev θ_prev : ℝ) :
    referencePointAB2Step dt p_n V_n θ_n V_prev θ_prev =
      p_n + (dt / 2) •
        ((3 * V_n) • planarVec (Real.sin θ_n) (-Real.cos θ_n) -
          V_prev • planarVec (Real.sin θ_prev) (-Real.cos θ_prev)) := by rfl

/-- Coordinatewise characterization of `referencePointAB2Step` via `adamsBashforth2Step`. -/
theorem referencePointAB2Step_coords (dt : ℝ) (p_n : EuclideanSpace ℝ (Fin 2))
    (V_n θ_n V_prev θ_prev : ℝ) :
    referencePointAB2Step dt p_n V_n θ_n V_prev θ_prev 0 =
      adamsBashforth2Step dt (p_n 0) (V_n * Real.sin θ_n) (V_prev * Real.sin θ_prev) ∧
    referencePointAB2Step dt p_n V_n θ_n V_prev θ_prev 1 =
      adamsBashforth2Step dt (p_n 1) (-V_n * Real.cos θ_n) (-V_prev * Real.cos θ_prev) := by
  constructor <;>
  · rw [referencePointAB2Step_apply, adamsBashforth2Step_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, planarVec_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Closed-curve $x$-coordinate reconstruction from reference coordinate $x_0$, arclength
derivative $s_\alpha$, and tangent angle $\theta(\alpha)$. -/
def reconstructX (x₀ s_α : ℝ) (θ : ℝ → ℝ) (α : ℝ) : ℝ :=
  x₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.cos (θ u)) -
    (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (θ u))
/-- Unapplied definition of `reconstructX`. -/
theorem reconstructX_def (x₀ s_α : ℝ) (θ : ℝ → ℝ) :
    reconstructX x₀ s_α θ = fun α ↦
      x₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.cos (θ u)) -
        (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (θ u)) := by rfl
/-- Evaluation of `reconstructX`. -/
@[simp] theorem reconstructX_apply (x₀ s_α : ℝ) (θ : ℝ → ℝ) (α : ℝ) :
    reconstructX x₀ s_α θ α =
      x₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.cos (θ u)) -
        (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (θ u)) := by rfl

/-- Closed-curve $y$-coordinate reconstruction from reference coordinate $y_0$, arclength
derivative $s_\alpha$, and tangent angle $\theta(\alpha)$. -/
def reconstructY (y₀ s_α : ℝ) (θ : ℝ → ℝ) (α : ℝ) : ℝ :=
  y₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.sin (θ u)) -
    (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin (θ u))
/-- Unapplied definition of `reconstructY`. -/
theorem reconstructY_def (y₀ s_α : ℝ) (θ : ℝ → ℝ) :
    reconstructY y₀ s_α θ = fun α ↦
      y₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.sin (θ u)) -
        (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin (θ u)) := by rfl
/-- Evaluation of `reconstructY`. -/
@[simp] theorem reconstructY_apply (y₀ s_α : ℝ) (θ : ℝ → ℝ) (α : ℝ) :
    reconstructY y₀ s_α θ α =
      y₀ + s_α * ((∫ u in (0 : ℝ)..α, Real.sin (θ u)) -
        (α / (2 * Real.pi)) * ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin (θ u)) := by rfl

/-- At $\alpha = 0$, the reconstructed interface starts at the reference point $(x_0, y_0)$. -/
theorem reconstruct_zero (x₀ y₀ s_α : ℝ) (θ : ℝ → ℝ) :
    reconstructX x₀ s_α θ 0 = x₀ ∧ reconstructY y₀ s_α θ 0 = y₀ := by
  simp [reconstructX_apply, reconstructY_apply]

/-- At $\alpha = 2\pi$, the reconstructed interface closes exactly at $(x_0, y_0)$. -/
theorem reconstruct_two_pi (x₀ y₀ s_α : ℝ) (θ : ℝ → ℝ) :
    reconstructX x₀ s_α θ (2 * Real.pi) = x₀ ∧ reconstructY y₀ s_α θ (2 * Real.pi) = y₀ := by
  simp [reconstructX_apply, reconstructY_apply]

/-- Whenever $\theta$ is continuous and satisfies the closed-curve zero-mean condition
$\int_0^{2\pi} \cos(\theta) = \int_0^{2\pi} \sin(\theta) = 0$, the reconstructed curve obeys
$x_\alpha = s_\alpha \cos\theta$, $y_\alpha = s_\alpha \sin\theta$, and
$x_\alpha^2 + y_\alpha^2 = s_\alpha^2$. -/
theorem hasDerivAt_reconstruct {x₀ y₀ s_α : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hcos0 : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.cos (θ u) = 0)
    (hsin0 : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sin (θ u) = 0) (α : ℝ) :
    HasDerivAt (reconstructX x₀ s_α θ) (s_α * Real.cos (θ α)) α ∧
    HasDerivAt (reconstructY y₀ s_α θ) (s_α * Real.sin (θ α)) α ∧
    (s_α * Real.cos (θ α)) ^ 2 + (s_α * Real.sin (θ α)) ^ 2 = s_α ^ 2 := by
  have hc : Continuous (fun u ↦ Real.cos (θ u)) := Real.continuous_cos.comp hθ
  have hs : Continuous (fun u ↦ Real.sin (θ u)) := Real.continuous_sin.comp hθ
  have hx_eq : reconstructX x₀ s_α θ = fun a ↦ x₀ + s_α * ∫ u in (0 : ℝ)..a, Real.cos (θ u) := by
    ext a; simp [reconstructX_apply, hcos0]
  have hy_eq : reconstructY y₀ s_α θ = fun a ↦ y₀ + s_α * ∫ u in (0 : ℝ)..a, Real.sin (θ u) := by
    ext a; simp [reconstructY_apply, hsin0]
  have hdx := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 α)
    (hc.stronglyMeasurableAtFilter volume (𝓝 α)) hc.continuousAt
  have hdy := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 α)
    (hs.stronglyMeasurableAtFilter volume (𝓝 α)) hs.continuousAt
  refine ⟨by rw [hx_eq]; simpa using (hdx.const_mul s_α).const_add x₀,
    by rw [hy_eq]; simpa using (hdy.const_mul s_α).const_add y₀,
    by have hsc := Real.cos_sq_add_sin_sq (θ α); nlinarith⟩

/-- Empirical temporal convergence rate $C_n = \ln(e_n / e_{n+1}) / \ln 2$ between successive
halved time-step refinements. -/
def temporalConvRate (e₁ e₂ : ℝ) : ℝ := Real.log (e₁ / e₂) / Real.log 2
/-- Unapplied definition of `temporalConvRate`. -/
theorem temporalConvRate_def :
    temporalConvRate = fun e₁ e₂ ↦ Real.log (e₁ / e₂) / Real.log 2 := by rfl
/-- Evaluation of `temporalConvRate`. -/
@[simp] theorem temporalConvRate_apply (e₁ e₂ : ℝ) :
    temporalConvRate e₁ e₂ = Real.log (e₁ / e₂) / Real.log 2 := by rfl

/-- Exact order recovery: for errors scaling as $e_n = C (\Delta t / 2^n)^p$ with $C > 0$ and
$\Delta t > 0$, the empirical convergence rate equals $p$. -/
theorem temporalConvRate_pow_halving {C dt : ℝ} (hC : 0 < C) (hdt : 0 < dt) (p : ℝ) (n : ℕ) :
    temporalConvRate (C * (dt / (2 : ℝ) ^ n) ^ p) (C * (dt / (2 : ℝ) ^ (n + 1)) ^ p) = p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpos₁ : 0 < dt / (2 : ℝ) ^ n := by positivity
  have hpos₂ : 0 < dt / (2 : ℝ) ^ (n + 1) := by positivity
  have hratio : (C * (dt / (2 : ℝ) ^ n) ^ p) / (C * (dt / (2 : ℝ) ^ (n + 1)) ^ p) =
      (2 : ℝ) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow hpos₁.le hpos₂.le]
    congr 1; rw [pow_succ]; field_simp [hdt.ne']
  rw [temporalConvRate_apply, hratio, Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ hlog2]

/-- Factor-of-four error reduction upon halving $\Delta t$ corresponds to exact second-order
temporal convergence ($C_n = 2$). -/
theorem temporalConvRate_four_mul {e : ℝ} (he : 0 < e) : temporalConvRate (4 * e) e = 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [temporalConvRate_apply, mul_div_cancel_right₀ _ he.ne',
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; exact mul_div_cancel_right₀ _ hlog2

end TimeStepping

end Papers.arxiv_2107_11701

end
