module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Lyapunov–Floquet Transformations, LVLH Geometry, VOP Slow–Fast Splitting, and First-Order Modes

Formalization of Sections 2, 2.1, 2.2, and 3.1 of Burnett and Schaub (arXiv:2112.02678v1),
covering general epoch-shifted Lyapunov–Floquet (LF) transformations and modal decompositions,
realification of complex-conjugate mode pairs, linear coordinate transformations of LF
representations, the Local Vertical–Local Horizontal (LVLH) right-handed orthonormal triad,
nonlinear and linear variation-of-parameters (VOP) modal equations with slow–fast splitting,
first-order perturbative modal expansions with rigorous `O(ε²)` Gronwall error bounds, mode
normalization invariance, and a concrete non-degenerate oscillatory witness.

## Main declarations

- **General epoch-shifted LF transformations**: `lfPeriodicFactor`, `lfPeriodicFactor_def`,
  `lfPeriodicFactor_self`, `lfPeriodicFactorInv`, `lfPeriodicFactorInv_def`,
  `lfPeriodicFactor_mul_inv`, `lfPeriodicFactorInv_mul`, `isUnit_lfPeriodicFactor`,
  `lfPeriodicFactor_add_period`, `lfPeriodicFactor_add_nat_mul_period`,
  `hasDerivAt_lfPeriodicFactor`, `lf_matrix_ode_iff`, `hasDerivAt_lf_transform_iff`,
  `hasDerivAt_lfPeriodicFactor_transform_iff`, `hasDerivAt_lf_eigenvector_mode`,
  `hasDerivAt_lf_modal_sum`, `hasDerivAt_lf_modal_sum_zero`.
- **Realification of conjugate mode pairs**: `realModeConstSum`, `realModeConstSum_def`,
  `realModeConstDiff`, `realModeConstDiff_def`, `realModeConstSum_conj`,
  `realModeConstDiff_conj`, `conj_mode_pair_eq_real`.
- **Coordinate transformation of LF representations**:
  `linearPropagator_conj_of_coordTransform`, `monodromyOp_conj_of_coordTransform`,
  `exp_smul_conj_monodromyOp_of_coordTransform`, `lfPeriodicFactor_conj_of_coordTransform`,
  `periodic_lfPeriodicFactor_conj_of_coordTransform`, `lfPeriodicFactor_conj_self`,
  `hasDerivAt_lfPeriodicFactor_conj_of_coordTransform`.
- **LVLH frame triad**: `euclidNorm`, `euclidNorm_def`, `euclidNorm_eq_euclideanSpace_norm`,
  `lvlhEr`, `lvlhEr_def`, `lvlhEn`, `lvlhEn_def`, `lvlhEt`, `lvlhEt_def`, `lvlhDCM`,
  `lvlhDCM_def`, `lvlh_orthonormal_triad`, `lvlhDCM_transpose_mul`, `lvlhDCM_det`.
- **VOP, slow–fast splitting, and first-order expansion**: `perturbationMatrix`,
  `perturbationMatrix_def`, `modalControlMatrix`, `modalControlMatrix_def`,
  `vop_nonlinear_iff`, `vop_linear_iff`, `vop_unperturbed_control_iff`,
  `vop_tracking_error_iff`, `vop_slowFast_iff`, `firstOrderModalCorr`,
  `firstOrderModalCorr_def`, `firstOrderApproxState`, `firstOrderApproxState_def`,
  `hasDerivAt_firstOrderModalCorr`, `firstOrderApproxState_eq`,
  `norm_sub_firstOrderApprox_le`.
- **Mode normalization invariance and witness**: `sum_rescaled_modes_eq`,
  `lf_vop_perturbation_fin2_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(arXiv:2112.02678v1):
- Section 2, Eqs. (1)–(8):
  `lfPeriodicFactor`, `lfPeriodicFactor_self`, `isUnit_lfPeriodicFactor`,
  `lfPeriodicFactor_add_period`, `lfPeriodicFactor_add_nat_mul_period`,
  `hasDerivAt_lfPeriodicFactor`, `lf_matrix_ode_iff`, `hasDerivAt_lf_transform_iff`,
  `hasDerivAt_lfPeriodicFactor_transform_iff`, `hasDerivAt_lf_eigenvector_mode`,
  `hasDerivAt_lf_modal_sum`, `hasDerivAt_lf_modal_sum_zero`.
- Section 2, Eqs. (9)–(11):
  `linearPropagator_conj_of_coordTransform`, `monodromyOp_conj_of_coordTransform`,
  `exp_smul_conj_monodromyOp_of_coordTransform`, `lfPeriodicFactor_conj_of_coordTransform`,
  `periodic_lfPeriodicFactor_conj_of_coordTransform`, `lfPeriodicFactor_conj_self`,
  `hasDerivAt_lfPeriodicFactor_conj_of_coordTransform`.
- Section 2, Eqs. (12)–(13): `euclidNorm`, `lvlhEr`, `lvlhEn`, `lvlhEt`, `lvlhDCM`,
  `lvlh_orthonormal_triad`, `lvlhDCM_transpose_mul`, `lvlhDCM_det`.
- Section 2.1, line 211: `realModeConstSum`, `realModeConstDiff`, `realModeConstSum_conj`,
  `realModeConstDiff_conj`, `conj_mode_pair_eq_real`.
- Section 2.1, Eq. (26): `sum_rescaled_modes_eq`.
- Section 2.2, Eqs. (27)–(34): `perturbationMatrix`,
  `modalControlMatrix`, `vop_nonlinear_iff`, `vop_linear_iff`,
  `vop_unperturbed_control_iff`, `vop_tracking_error_iff`, `vop_slowFast_iff`.
- Section 3.1, Eqs. (47)–(51): `firstOrderModalCorr`,
  `firstOrderApproxState`, `hasDerivAt_firstOrderModalCorr`, `firstOrderApproxState_eq`,
  `norm_sub_firstOrderApprox_le`.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator ComplexConjugate

namespace Papers.arxiv_2112_02678

/-! ### Section 2: General Epoch-Shifted Lyapunov–Floquet Transformations -/

section LyapunovFloquetGeneral

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The **epoch-shifted Lyapunov–Floquet periodic factor** associated with generator path
`A : ℝ → B`, LTI exponent `Λ : B`, and epoch `t₀ : ℝ`, defined at time `t : ℝ` by
`P(t) = Φ(t, t₀) * exp (-(t - t₀) • Λ)`, where `Φ = TauCeti.linearPropagator A`. -/
noncomputable def lfPeriodicFactor (A : ℝ → B) (Λ : B) (t₀ t : ℝ) : B :=
  TauCeti.linearPropagator A t t₀ * NormedSpace.exp ((-(t - t₀)) • Λ)

/-- Unfolded propagator-exponential formula for `lfPeriodicFactor`. -/
theorem lfPeriodicFactor_def (A : ℝ → B) (Λ : B) (t₀ t : ℝ) :
    lfPeriodicFactor A Λ t₀ t =
      TauCeti.linearPropagator A t t₀ * NormedSpace.exp ((-(t - t₀)) • Λ) := by rfl

/-- Explicit two-sided inverse `exp ((t - t₀) • Λ) * Φ(t₀, t)` of `lfPeriodicFactor`. -/
noncomputable def lfPeriodicFactorInv (A : ℝ → B) (Λ : B) (t₀ t : ℝ) : B :=
  NormedSpace.exp ((t - t₀) • Λ) * TauCeti.linearPropagator A t₀ t

/-- Unfolded formula for `lfPeriodicFactorInv`. -/
theorem lfPeriodicFactorInv_def (A : ℝ → B) (Λ : B) (t₀ t : ℝ) :
    lfPeriodicFactorInv A Λ t₀ t =
      NormedSpace.exp ((t - t₀) • Λ) * TauCeti.linearPropagator A t₀ t := by rfl

variable [CompleteSpace B]

/-- At the epoch time `t = t₀`, `lfPeriodicFactor` equals `1`. -/
@[simp, grind =]
theorem lfPeriodicFactor_self {A : ℝ → B} (hA : Continuous A) (Λ : B) (t₀ : ℝ) :
    lfPeriodicFactor A Λ t₀ t₀ = 1 := by
  simp [lfPeriodicFactor_def, TauCeti.linearPropagator_self hA t₀]

/-- Right inverse identity for `lfPeriodicFactor` and `lfPeriodicFactorInv`. -/
theorem lfPeriodicFactor_mul_inv {A : ℝ → B} (hA : Continuous A) (Λ : B) (t₀ t : ℝ) :
    lfPeriodicFactor A Λ t₀ t * lfPeriodicFactorInv A Λ t₀ t = 1 := by
  rw [lfPeriodicFactor_def, lfPeriodicFactorInv_def, mul_assoc (TauCeti.linearPropagator A t t₀),
    ← mul_assoc (NormedSpace.exp ((-(t - t₀)) • Λ)),
    ← NormedSpace.exp_add_smul Λ (-(t - t₀)) (t - t₀),
    neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul,
    TauCeti.linearPropagator_mul_swap hA t t₀]

/-- Left inverse identity for `lfPeriodicFactorInv` and `lfPeriodicFactor`. -/
theorem lfPeriodicFactorInv_mul {A : ℝ → B} (hA : Continuous A) (Λ : B) (t₀ t : ℝ) :
    lfPeriodicFactorInv A Λ t₀ t * lfPeriodicFactor A Λ t₀ t = 1 := by
  rw [lfPeriodicFactor_def, lfPeriodicFactorInv_def, mul_assoc (NormedSpace.exp ((t - t₀) • Λ)),
    ← mul_assoc (TauCeti.linearPropagator A t₀ t), TauCeti.linearPropagator_mul_swap hA t₀ t,
    one_mul, ← NormedSpace.exp_add_smul Λ (t - t₀) (-(t - t₀)), add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- Pointwise invertibility of `lfPeriodicFactor` for continuous `A : ℝ → B`. -/
theorem isUnit_lfPeriodicFactor {A : ℝ → B} (hA : Continuous A) (Λ : B) (t₀ t : ℝ) :
    IsUnit (lfPeriodicFactor A Λ t₀ t) :=
  ⟨⟨lfPeriodicFactor A Λ t₀ t, lfPeriodicFactorInv A Λ t₀ t,
    lfPeriodicFactor_mul_inv hA Λ t₀ t, lfPeriodicFactorInv_mul hA Λ t₀ t⟩, rfl⟩

/-- **Periodicity of the epoch-shifted LF factor.** If `A` is continuous and `T`-periodic and
`exp (T • Λ) = monodromyOp A T t₀`, then `lfPeriodicFactor A Λ t₀` is `T`-periodic. -/
theorem lfPeriodicFactor_add_period {A : ℝ → B} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) {Λ : B} {t₀ : ℝ}
    (hΛ : NormedSpace.exp (T • Λ) = TauCeti.monodromyOp A T t₀) :
    Function.Periodic (lfPeriodicFactor A Λ t₀) T := fun t ↦ by
  have hcancel : TauCeti.monodromyOp A T t₀ * NormedSpace.exp ((-T) • Λ) = 1 := by
    rw [← hΛ, ← NormedSpace.exp_add_smul Λ T (-T), add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hprop : TauCeti.linearPropagator A (t + T) t₀ =
      TauCeti.linearPropagator A t t₀ * TauCeti.monodromyOp A T t₀ := by
    rw [← TauCeti.linearPropagator_mul_linearPropagator hA (t + T) (t₀ + T) t₀,
      TauCeti.linearPropagator_add_period hA hper t t₀, TauCeti.monodromyOp_def]
  have hexp : NormedSpace.exp ((-(t + T - t₀)) • Λ) =
      NormedSpace.exp ((-T) • Λ) * NormedSpace.exp ((-(t - t₀)) • Λ) := by
    rw [show -(t + T - t₀) = -T + -(t - t₀) by ring,
      NormedSpace.exp_add_smul Λ (-T) (-(t - t₀))]
  rw [lfPeriodicFactor_def, hprop, hexp, mul_assoc, ← mul_assoc (TauCeti.monodromyOp A T t₀),
    hcancel, one_mul, lfPeriodicFactor_def]

/-- Evaluating the `T`-periodic epoch-shifted LF factor at `t₀ + k * T` yields `1`. -/
theorem lfPeriodicFactor_add_nat_mul_period {A : ℝ → B} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) {Λ : B} {t₀ : ℝ}
    (hΛ : NormedSpace.exp (T • Λ) = TauCeti.monodromyOp A T t₀) (k : ℕ) :
    lfPeriodicFactor A Λ t₀ (t₀ + k * T) = 1 := by
  rw [(lfPeriodicFactor_add_period hA hper hΛ).nat_mul k t₀, lfPeriodicFactor_self hA Λ t₀]

/-- **Differential equation for the epoch-shifted LF factor.** At every `t : ℝ`,
`d/dt (lfPeriodicFactor A Λ t₀ t) = A t * P t - P t * Λ`. -/
theorem hasDerivAt_lfPeriodicFactor {A : ℝ → B} (hA : Continuous A) (Λ : B) (t₀ t : ℝ) :
    HasDerivAt (lfPeriodicFactor A Λ t₀)
      (A t * lfPeriodicFactor A Λ t₀ t - lfPeriodicFactor A Λ t₀ t * Λ) t := by
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp ((-(s - t₀)) • Λ))
      (-(NormedSpace.exp ((-(t - t₀)) • Λ) * Λ)) t := by
    have hcomp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Λ) (t - t₀)).scomp t
      ((hasDerivAt_id t).sub_const t₀)
    have heq : (fun s : ℝ ↦ NormedSpace.exp ((-(s - t₀)) • Λ)) =
        (fun u : ℝ ↦ NormedSpace.exp (u • (-Λ))) ∘ fun x : ℝ ↦ id x - t₀ :=
      funext fun s ↦ by simp only [Function.comp_def, id_eq, smul_neg, neg_smul]
    rw [heq]
    exact hcomp.congr_deriv (by simp only [smul_neg, ← neg_smul, mul_neg, one_smul])
  refine ((TauCeti.hasDerivAt_linearPropagator_left hA t t₀).mul hexp).congr_deriv ?_
  simp only [lfPeriodicFactor_def, mul_neg, mul_assoc, sub_eq_add_neg]

end LyapunovFloquetGeneral

section LyapunovFloquetMatrix

private lemma hasDerivAt_mulVec_gen {n m : Type*} [Fintype m] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {M : ℝ → Matrix n m 𝕜}
    {dM : Matrix n m 𝕜} {v : ℝ → m → 𝕜} {dv : m → 𝕜} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun τ ↦ M τ *ᵥ v τ) (dM *ᵥ v t + M t *ᵥ dv) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply,
      Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp hv j)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **LF matrix differential equation equivalence.** For any invertible matrix `P_t`,
`P_t⁻¹ * (A_t * P_t - dP) = Λ` if and only if `dP = A_t * P_t - P_t * Λ`. -/
theorem lf_matrix_ode_iff {𝕜 : Type*} [CommRing 𝕜] {P_t A_t dP Λ : Matrix n n 𝕜}
    (hP : IsUnit P_t) :
    P_t⁻¹ * (A_t * P_t - dP) = Λ ↔ dP = A_t * P_t - P_t * Λ := by
  have hdet : IsUnit P_t.det := (Matrix.isUnit_iff_isUnit_det P_t).mp hP
  refine ⟨fun h ↦ eq_of_sub_eq_zero ?_, fun h ↦ by
    rw [h, sub_sub_cancel, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]⟩
  have hmul : A_t * P_t - dP = P_t * Λ := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P_t hdet, Matrix.one_mul]
  rw [← hmul]; abel

/-- **Kinematic LF coordinate-equivalence theorem.** If `P : ℝ → Matrix n n 𝕜` is pointwise
invertible and solves `P'(t) = A(t) P(t) - P(t) Λ` at `t`, and `z` is differentiable at `t`, then
`x(t) = P(t) z(t)` solves `x'(t) = A(t) x(t)` if and only if `z'(t) = Λ z(t)`. -/
theorem hasDerivAt_lf_transform_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {P A : ℝ → Matrix n n 𝕜} {Λ : Matrix n n 𝕜} {z : ℝ → n → 𝕜} {t : ℝ}
    (hP_unit : IsUnit (P t)) (hP_deriv : HasDerivAt P (A t * P t - P t * Λ) t)
    (hz_diff : DifferentiableAt ℝ z t) :
    HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (A t *ᵥ (P t *ᵥ z t)) t ↔
      HasDerivAt z (Λ *ᵥ z t) t := by
  have hdet : IsUnit (P t).det := (Matrix.isUnit_iff_isUnit_det (P t)).mp hP_unit
  refine ⟨fun hx ↦ ?_, fun hz ↦ (hasDerivAt_mulVec_gen hP_deriv hz).congr_deriv <| by
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]⟩
  have heq := (hasDerivAt_mulVec_gen hP_deriv hz_diff.hasDerivAt).unique hx
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (z t) (A t) (P t),
    ← Matrix.mulVec_mulVec (z t) (P t) Λ] at heq
  have hP_diff : P t *ᵥ deriv z t = P t *ᵥ (Λ *ᵥ z t) := sub_eq_zero.mp <| by
    calc P t *ᵥ deriv z t - P t *ᵥ (Λ *ᵥ z t)
        = (A t *ᵥ (P t *ᵥ z t) - P t *ᵥ (Λ *ᵥ z t) + P t *ᵥ deriv z t) -
            A t *ᵥ (P t *ᵥ z t) := by abel
      _ = 0 := by rw [heq, sub_self]
  have hdz : deriv z t = Λ *ᵥ z t := by
    rw [← Matrix.one_mulVec (deriv z t), ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec,
      hP_diff, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact hdz ▸ hz_diff.hasDerivAt

/-- Specialization of `hasDerivAt_lf_transform_iff` to `lfPeriodicFactor A Λ t₀`. -/
theorem hasDerivAt_lfPeriodicFactor_transform_iff {𝕜 : Type*} [RCLike 𝕜]
    {A : ℝ → Matrix n n 𝕜} (hA : Continuous A) (Λ : Matrix n n 𝕜) (t₀ : ℝ)
    {z : ℝ → n → 𝕜} {t : ℝ} (hz_diff : DifferentiableAt ℝ z t) :
    HasDerivAt (fun τ ↦ lfPeriodicFactor A Λ t₀ τ *ᵥ z τ)
        (A t *ᵥ (lfPeriodicFactor A Λ t₀ t *ᵥ z t)) t ↔
      HasDerivAt z (Λ *ᵥ z t) t := by
  have _ : CompleteSpace (Matrix n n 𝕜) := Matrix.linftyOpCompleteSpace (R := 𝕜) (p := n) (q := n)
  exact hasDerivAt_lf_transform_iff
    (isUnit_lfPeriodicFactor hA Λ t₀ t) (hasDerivAt_lfPeriodicFactor hA Λ t₀ t) hz_diff

omit [DecidableEq n] in
/-- **Fundamental modal solution for an eigenvector of `Λ`.** If `P'(t) = A(t) P(t) - P(t) Λ`
and `Λ *ᵥ v = lam • v`, then `ψ(t) = P(t) *ᵥ (exp ((t - t₀) * lam) • v)` solves
`ψ'(t) = A(t) *ᵥ ψ(t)` at `t`. -/
theorem hasDerivAt_lf_eigenvector_mode {𝕜 : Type*} [RCLike 𝕜]
    {P A : ℝ → Matrix n n 𝕜} {Λ : Matrix n n 𝕜} {lam : 𝕜} {v : n → 𝕜} (t₀ t : ℝ)
    (hP_deriv : HasDerivAt P (A t * P t - P t * Λ) t) (heig : Λ *ᵥ v = lam • v) :
    HasDerivAt (fun τ ↦ P τ *ᵥ (NormedSpace.exp (((τ - t₀ : ℝ) : 𝕜) * lam) • v))
      (A t *ᵥ (P t *ᵥ (NormedSpace.exp (((t - t₀ : ℝ) : 𝕜) * lam) • v))) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ ((τ - t₀ : ℝ) : 𝕜) * lam) (1 * lam) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ ((τ - t₀ : ℝ) : 𝕜)) (1 : 𝕜) t := by
      simpa only [Function.comp_def, RCLike.ofRealCLM_apply, id_eq,
        Algebra.algebraMap_eq_smul_one, smul_eq_mul, one_smul] using
        (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const t₀)
    exact hlin.mul_const lam
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (((τ - t₀ : ℝ) : 𝕜) * lam))
      (NormedSpace.exp (((t - t₀ : ℝ) : 𝕜) * lam) * lam) t := by
    have hbase : HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp s)
        (NormedSpace.exp (((t - t₀ : ℝ) : 𝕜) * lam)) (((t - t₀ : ℝ) : 𝕜) * lam) :=
      (hasDerivAt_exp_smul_const (𝕂 := 𝕜) (1 : 𝕜) (((t - t₀ : ℝ) : 𝕜) * lam)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv
        (by simp)
    simpa only [Function.comp_def, one_mul, smul_eq_mul, mul_comm lam] using hbase.scomp t harg
  have hz : HasDerivAt (fun τ ↦ NormedSpace.exp (((τ - t₀ : ℝ) : 𝕜) * lam) • v)
      (Λ *ᵥ (NormedSpace.exp (((t - t₀ : ℝ) : 𝕜) * lam) • v)) t :=
    (hexp.smul_const v).congr_deriv (by rw [Matrix.mulVec_smul, heig, smul_smul])
  exact (hasDerivAt_mulVec_gen hP_deriv hz).congr_deriv <| by
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]

omit [DecidableEq n] in
/-- **Modal decomposition solution theorem.** If `Λ *ᵥ v i = lam i • v i` for each `i : ι`
and `P'(t) = A(t) P(t) - P(t) Λ`, then any constant linear combination
`∑ i, c i • P(t) *ᵥ (exp ((t - t₀) * lam i) • v i)` solves `x'(t) = A(t) *ᵥ x(t)`. -/
theorem hasDerivAt_lf_modal_sum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {P A : ℝ → Matrix n n 𝕜} {Λ : Matrix n n 𝕜} {lam : ι → 𝕜} {v : ι → n → 𝕜}
    (c : ι → 𝕜) (t₀ t : ℝ)
    (hP_deriv : HasDerivAt P (A t * P t - P t * Λ) t)
    (heig : ∀ i, Λ *ᵥ v i = lam i • v i) :
    HasDerivAt
      (fun τ ↦ ∑ i, c i • (P τ *ᵥ (NormedSpace.exp (((τ - t₀ : ℝ) : 𝕜) * lam i) • v i)))
      (A t *ᵥ ∑ i, c i • (P t *ᵥ (NormedSpace.exp (((t - t₀ : ℝ) : 𝕜) * lam i) • v i))) t := by
  refine (HasDerivAt.fun_sum fun i _ ↦
    (hasDerivAt_lf_eigenvector_mode t₀ t hP_deriv (heig i)).const_smul (c i)).congr_deriv ?_
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul (A t) (c i) _).symm

omit [DecidableEq n] in
/-- Epoch-zero specialization (`t₀ = 0`) of `hasDerivAt_lf_modal_sum` (Eq. (8)). -/
theorem hasDerivAt_lf_modal_sum_zero {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {P A : ℝ → Matrix n n 𝕜} {Λ : Matrix n n 𝕜} {lam : ι → 𝕜} {v : ι → n → 𝕜}
    (c : ι → 𝕜) (t : ℝ)
    (hP_deriv : HasDerivAt P (A t * P t - P t * Λ) t)
    (heig : ∀ i, Λ *ᵥ v i = lam i • v i) :
    HasDerivAt
      (fun τ ↦ ∑ i, c i • (P τ *ᵥ (NormedSpace.exp ((τ : 𝕜) * lam i) • v i)))
      (A t *ᵥ ∑ i, c i • (P t *ᵥ (NormedSpace.exp ((t : 𝕜) * lam i) • v i))) t := by
  simpa only [sub_zero] using hasDerivAt_lf_modal_sum c 0 t hP_deriv heig

end LyapunovFloquetMatrix

/-! ### Section 2.1: Realification of Complex-Conjugate Mode Pairs -/

section Realification

/-- Real mode constant `\tilde{c}_m = (c_m + c_n) / 2` from a conjugate pair `(c_m, c_n)`. -/
noncomputable def realModeConstSum (c_m c_n : ℂ) : ℂ := (c_m + c_n) / 2

/-- Unfolded formula for `realModeConstSum`. -/
theorem realModeConstSum_def (c_m c_n : ℂ) : realModeConstSum c_m c_n = (c_m + c_n) / 2 := by rfl

/-- Real mode constant `\tilde{c}_n = (c_m - c_n) / (2i)` from a conjugate pair `(c_m, c_n)`. -/
noncomputable def realModeConstDiff (c_m c_n : ℂ) : ℂ := (c_m - c_n) / (2 * Complex.I)

/-- Unfolded formula for `realModeConstDiff`. -/
theorem realModeConstDiff_def (c_m c_n : ℂ) :
    realModeConstDiff c_m c_n = (c_m - c_n) / (2 * Complex.I) := by rfl

/-- For `c_n = starRingEnd ℂ c_m`, `realModeConstSum` equals the real part `c_m.re`. -/
@[simp, grind =]
theorem realModeConstSum_conj (c_m : ℂ) :
    realModeConstSum c_m (starRingEnd ℂ c_m) = (c_m.re : ℂ) := by
  rw [realModeConstSum_def, Complex.add_conj]; push_cast; ring

/-- For `c_n = starRingEnd ℂ c_m`, `realModeConstDiff` equals the imaginary part `c_m.im`. -/
@[simp, grind =]
theorem realModeConstDiff_conj (c_m : ℂ) :
    realModeConstDiff c_m (starRingEnd ℂ c_m) = (c_m.im : ℂ) := by
  rw [realModeConstDiff_def, Complex.sub_conj]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast; field_simp [hI]

/-- **Realification of a complex-conjugate mode pair.** For a real periodic matrix `P(t)`,
conjugate eigenvalues `α ± iω`, conjugate eigenvectors `v_re ± i v_im`, and conjugate constants
`c_m, star c_m`, the complex mode sum `c_m ψ_m(t) + star c_m ψ_n(t)` equals the cast to `ℂ` of a
purely real trigonometric modal combination. -/
theorem conj_mode_pair_eq_real {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (c_m : ℂ) (α ω t : ℝ) (v_re v_im : n → ℝ) :
    let P_C : Matrix n n ℂ := P.map Complex.ofReal
    let v_plus : n → ℂ := fun j ↦ (v_re j : ℂ) + Complex.I * (v_im j : ℂ)
    let v_minus : n → ℂ := fun j ↦ (v_re j : ℂ) - Complex.I * (v_im j : ℂ)
    let lam_plus : ℂ := (α : ℂ) + Complex.I * (ω : ℂ)
    let lam_minus : ℂ := (α : ℂ) - Complex.I * (ω : ℂ)
    c_m • (P_C *ᵥ (Complex.exp ((t : ℂ) * lam_plus) • v_plus)) +
        (star c_m) • (P_C *ᵥ (Complex.exp ((t : ℂ) * lam_minus) • v_minus)) =
      fun j ↦ ((2 * Real.exp (α * t) •
        (c_m.re • (P *ᵥ (Real.cos (ω * t) • v_re - Real.sin (ω * t) • v_im)) -
          c_m.im • (P *ᵥ (Real.sin (ω * t) • v_re + Real.cos (ω * t) • v_im))) j : ℝ) : ℂ) := by
  intro P_C v_plus v_minus lam_plus lam_minus
  have hexp_plus : Complex.exp ((t : ℂ) * lam_plus) =
      (Real.exp (α * t) : ℂ) * ((Real.cos (ω * t) : ℂ) + (Real.sin (ω * t) : ℂ) * Complex.I) := by
    rw [show (t : ℂ) * lam_plus = ((α * t : ℝ) : ℂ) + ((ω * t : ℝ) : ℂ) * Complex.I by
      dsimp only [lam_plus]; push_cast; ring, Complex.exp_add, Complex.exp_ofReal_mul_I,
      ← Complex.ofReal_exp, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_minus : Complex.exp ((t : ℂ) * lam_minus) =
      (Real.exp (α * t) : ℂ) * ((Real.cos (ω * t) : ℂ) - (Real.sin (ω * t) : ℂ) * Complex.I) := by
    rw [show (t : ℂ) * lam_minus = ((α * t : ℝ) : ℂ) + ((-(ω * t) : ℝ) : ℂ) * Complex.I by
      dsimp only [lam_minus]; push_cast; ring, Complex.exp_add, Complex.exp_ofReal_mul_I,
      ← Complex.ofReal_exp, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos, Complex.ofReal_neg,
      Complex.ofReal_sin]; ring
  have hcs : star c_m = (c_m.re : ℂ) - (c_m.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hc : c_m = (c_m.re : ℂ) + (c_m.im : ℂ) * Complex.I := (Complex.re_add_im c_m).symm
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, P_C,
    Matrix.map_apply, Pi.sub_apply]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [v_plus, v_minus]
  rw [hexp_plus, hexp_minus, hcs, ← Complex.ofReal_mul α t, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul ω t, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  nth_rw 1 [hc]
  apply Complex.ext <;> simp <;> ring

end Realification

/-! ### Section 2: Linear Coordinate Transformation of LF Representations -/

section CoordTransform

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Propagator conjugation under a differentiable invertible coordinate change.** If `x = G(t) y`
with `G'(t) + G(t) A_y(t) = A_x(t) G(t)` and `G` invertible everywhere, then
`Φ_x(t, t₀) = G(t) Φ_y(t, t₀) G(t₀)⁻¹`. -/
theorem linearPropagator_conj_of_coordTransform
    {G G' A_x A_y : ℝ → Matrix n n ℝ} (hAx : Continuous A_x) (hAy : Continuous A_y)
    (hG_unit : ∀ t, IsUnit (G t)) (hG_deriv : ∀ t, HasDerivAt G (G' t) t)
    (hG_ode : ∀ t, G' t + G t * A_y t = A_x t * G t) (t t₀ : ℝ) :
    TauCeti.linearPropagator A_x t t₀ =
      G t * TauCeti.linearPropagator A_y t t₀ * (G t₀)⁻¹ := by
  have _ : CompleteSpace (Matrix n n ℝ) := Matrix.linftyOpCompleteSpace (R := ℝ) (p := n) (q := n)
  let Y : ℝ → Matrix n n ℝ := fun τ ↦ G τ * TauCeti.linearPropagator A_y τ t₀ * (G t₀)⁻¹
  have hY_deriv : ∀ τ, HasDerivAt Y (A_x τ * Y τ) τ := fun τ ↦ by
    refine (((hG_deriv τ).mul (TauCeti.hasDerivAt_linearPropagator_left hAy τ t₀)).mul_const
      ((G t₀)⁻¹)).congr_deriv ?_
    dsimp only [Y]
    rw [← Matrix.mul_assoc (G τ), ← add_mul, hG_ode τ]; simp only [Matrix.mul_assoc]
  have huniq := TauCeti.eq_linearPropagator_mul hAx hY_deriv t t₀
  have hY0 : Y t₀ = 1 := by
    dsimp only [Y]
    rw [TauCeti.linearPropagator_self hAy t₀, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hG_unit t₀))]
  rw [hY0, Matrix.mul_one] at huniq; exact huniq.symm

/-- **Monodromy conjugation under a periodic coordinate change.** If `G` is `T`-periodic, then
`monodromyOp A_x T t₀ = G t₀ * monodromyOp A_y T t₀ * (G t₀)⁻¹`. -/
theorem monodromyOp_conj_of_coordTransform
    {G G' A_x A_y : ℝ → Matrix n n ℝ} {T : ℝ} (hAx : Continuous A_x) (hAy : Continuous A_y)
    (hG_per : Function.Periodic G T) (hG_unit : ∀ t, IsUnit (G t))
    (hG_deriv : ∀ t, HasDerivAt G (G' t) t) (hG_ode : ∀ t, G' t + G t * A_y t = A_x t * G t)
    (t₀ : ℝ) :
    TauCeti.monodromyOp A_x T t₀ = G t₀ * TauCeti.monodromyOp A_y T t₀ * (G t₀)⁻¹ := by
  rw [TauCeti.monodromyOp_def, TauCeti.monodromyOp_def,
    linearPropagator_conj_of_coordTransform hAx hAy hG_unit hG_deriv hG_ode (t₀ + T) t₀,
    hG_per t₀]

private lemma smul_conj_matrix (s : ℝ) (U M : Matrix n n ℝ) :
    s • (U * M * U⁻¹) = U * (s • M) * U⁻¹ := by
  rw [Matrix.mul_smul U s M, Matrix.smul_mul s (U * M) U⁻¹]

/-- **Conjugation of the LTI exponent matrix.** If `Λ_x = G(t₀) Λ_y G(t₀)⁻¹` and
`exp (T • Λ_y) = monodromyOp A_y T t₀`, then `exp (T • Λ_x) = monodromyOp A_x T t₀`. -/
theorem exp_smul_conj_monodromyOp_of_coordTransform
    {G G' A_x A_y : ℝ → Matrix n n ℝ} {Λ_y : Matrix n n ℝ} {T : ℝ}
    (hAx : Continuous A_x) (hAy : Continuous A_y) (hG_per : Function.Periodic G T)
    (hG_unit : ∀ t, IsUnit (G t)) (hG_deriv : ∀ t, HasDerivAt G (G' t) t)
    (hG_ode : ∀ t, G' t + G t * A_y t = A_x t * G t) {t₀ : ℝ}
    (hΛ_y : NormedSpace.exp (T • Λ_y) = TauCeti.monodromyOp A_y T t₀) :
    NormedSpace.exp (T • (G t₀ * Λ_y * (G t₀)⁻¹)) = TauCeti.monodromyOp A_x T t₀ := by
  rw [smul_conj_matrix, Matrix.exp_conj (G t₀) (T • Λ_y) (hG_unit t₀), hΛ_y,
    ← monodromyOp_conj_of_coordTransform hAx hAy hG_per hG_unit hG_deriv hG_ode t₀]

/-- **Coordinate transformation of the LF periodic factor (Eq. (10)).**
Under `x = G(t) y`, `G(t) lfPeriodicFactor A_y Λ_y t₀ t G(t₀)⁻¹ =
lfPeriodicFactor A_x (G(t₀) Λ_y G(t₀)⁻¹) t₀ t`. -/
theorem lfPeriodicFactor_conj_of_coordTransform
    {G G' A_x A_y : ℝ → Matrix n n ℝ} (Λ_y : Matrix n n ℝ)
    (hAx : Continuous A_x) (hAy : Continuous A_y) (hG_unit : ∀ t, IsUnit (G t))
    (hG_deriv : ∀ t, HasDerivAt G (G' t) t) (hG_ode : ∀ t, G' t + G t * A_y t = A_x t * G t)
    (t₀ t : ℝ) :
    G t * lfPeriodicFactor A_y Λ_y t₀ t * (G t₀)⁻¹ =
      lfPeriodicFactor A_x (G t₀ * Λ_y * (G t₀)⁻¹) t₀ t := by
  have hdet0 : IsUnit (G t₀).det := (Matrix.isUnit_iff_isUnit_det (G t₀)).mp (hG_unit t₀)
  have hexp : NormedSpace.exp ((-(t - t₀)) • (G t₀ * Λ_y * (G t₀)⁻¹)) =
      G t₀ * NormedSpace.exp ((-(t - t₀)) • Λ_y) * (G t₀)⁻¹ := by
    rw [smul_conj_matrix]; exact Matrix.exp_conj (G t₀) ((-(t - t₀)) • Λ_y) (hG_unit t₀)
  rw [lfPeriodicFactor_def, lfPeriodicFactor_def,
    linearPropagator_conj_of_coordTransform hAx hAy hG_unit hG_deriv hG_ode t t₀]
  calc G t * (TauCeti.linearPropagator A_y t t₀ * NormedSpace.exp ((-(t - t₀)) • Λ_y)) * (G t₀)⁻¹
      = (G t * TauCeti.linearPropagator A_y t t₀ * (G t₀)⁻¹) *
          (G t₀ * NormedSpace.exp ((-(t - t₀)) • Λ_y) * (G t₀)⁻¹) := by
        simp only [Matrix.mul_assoc]; congr 2
        rw [← Matrix.mul_assoc ((G t₀)⁻¹), Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mul]
    _ = (G t * TauCeti.linearPropagator A_y t t₀ * (G t₀)⁻¹) *
          NormedSpace.exp ((-(t - t₀)) • (G t₀ * Λ_y * (G t₀)⁻¹)) := by rw [hexp]

/-- The transformed LF factor `t ↦ G(t) P_y(t) G(t₀)⁻¹` is `T`-periodic whenever `G` and `P_y`
are `T`-periodic. -/
theorem periodic_lfPeriodicFactor_conj_of_coordTransform
    {G P_y : ℝ → Matrix n n ℝ} {T : ℝ}
    (hG_per : Function.Periodic G T) (hPy_per : Function.Periodic P_y T) (t₀ : ℝ) :
    Function.Periodic (fun t ↦ G t * P_y t * (G t₀)⁻¹) T := fun t ↦ by
  dsimp only; rw [hG_per t, hPy_per t]

/-- At `t = t₀`, `G(t₀) P_y(t₀) G(t₀)⁻¹ = 1` whenever `P_y(t₀) = 1` and `G(t₀)` is a unit. -/
theorem lfPeriodicFactor_conj_self {G P_y : ℝ → Matrix n n ℝ} (t₀ : ℝ)
    (hG0 : IsUnit (G t₀)) (hPy0 : P_y t₀ = 1) :
    G t₀ * P_y t₀ * (G t₀)⁻¹ = 1 := by
  rw [hPy0, Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG0)]

/-- **Differential equation for the transformed LF periodic factor.** If `P_y'(t) = A_y(t) P_y(t)
- P_y(t) Λ_y` and `G'(t) + G(t) A_y(t) = A_x(t) G(t)`, then `P_x(t) = G(t) P_y(t) G(t₀)⁻¹` obeys
`P_x'(t) = A_x(t) P_x(t) - P_x(t) Λ_x` with `Λ_x = G(t₀) Λ_y G(t₀)⁻¹`. -/
theorem hasDerivAt_lfPeriodicFactor_conj_of_coordTransform
    {G G' P_y A_x A_y : ℝ → Matrix n n ℝ} {Λ_y : Matrix n n ℝ} {t₀ : ℝ}
    (hG0 : IsUnit (G t₀)) (hG_deriv : ∀ t, HasDerivAt G (G' t) t)
    (hG_ode : ∀ t, G' t + G t * A_y t = A_x t * G t)
    (hPy_deriv : ∀ t, HasDerivAt P_y (A_y t * P_y t - P_y t * Λ_y) t) (t : ℝ) :
    HasDerivAt (fun τ ↦ G τ * P_y τ * (G t₀)⁻¹)
      (A_x t * (G t * P_y t * (G t₀)⁻¹) -
        (G t * P_y t * (G t₀)⁻¹) * (G t₀ * Λ_y * (G t₀)⁻¹)) t := by
  have hdet0 : IsUnit (G t₀).det := (Matrix.isUnit_iff_isUnit_det (G t₀)).mp hG0
  refine (((hG_deriv t).mul (hPy_deriv t)).mul_const ((G t₀)⁻¹)).congr_deriv ?_
  have h1 : G' t * P_y t + G t * (A_y t * P_y t - P_y t * Λ_y) =
      A_x t * G t * P_y t - G t * P_y t * Λ_y := by
    rw [← hG_ode t]; simp only [Matrix.mul_sub, add_mul, Matrix.mul_assoc]; abel
  rw [h1, sub_mul]; simp only [Matrix.mul_assoc]; congr 2
  rw [← Matrix.mul_assoc ((G t₀)⁻¹), Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mul]

end CoordTransform

/-! ### Section 2: LVLH Frame Orthonormal Triad -/

section LVLHFrame

/-- Euclidean norm on `Fin 3 → ℝ`, defined by `√(v ⬝ᵥ v)`. -/
noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Unfolded dot-product square-root formula for `euclidNorm`. -/
theorem euclidNorm_def (v : Fin 3 → ℝ) : euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by rfl

/-- `euclidNorm v` coincides with the `EuclideanSpace ℝ (Fin 3)` norm of `WithLp.toLp 2 v`. -/
@[simp, grind =]
theorem euclidNorm_eq_euclideanSpace_norm (v : Fin 3 → ℝ) :
    euclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]

private lemma dotProduct_self_nonneg_fin3 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [Matrix.vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private lemma euclidNorm_sq (v : Fin 3 → ℝ) : euclidNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg_fin3 v)

private lemma dotProduct_inv_euclidNorm_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((euclidNorm v)⁻¹ • v) ⬝ᵥ ((euclidNorm v)⁻¹ • v) = 1 := by
  have hpos : 0 < euclidNorm v :=
    Real.sqrt_pos.mpr <| lt_of_le_of_ne (dotProduct_self_nonneg_fin3 v)
      (fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← euclidNorm_sq v]
  field_simp [hpos.ne']

/-- Radial unit vector `e_r = r_c / ‖r_c‖` of the LVLH frame. -/
noncomputable def lvlhEr (r_c : Fin 3 → ℝ) : Fin 3 → ℝ := (euclidNorm r_c)⁻¹ • r_c

/-- Unfolded formula for `lvlhEr`. -/
theorem lvlhEr_def (r_c : Fin 3 → ℝ) : lvlhEr r_c = (euclidNorm r_c)⁻¹ • r_c := by rfl

/-- Orbit-normal unit vector `e_n = h_c / ‖h_c‖` where `h_c = r_c × v_c`. -/
noncomputable def lvlhEn (r_c v_c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (euclidNorm (r_c ⨯₃ v_c))⁻¹ • (r_c ⨯₃ v_c)

/-- Unfolded formula for `lvlhEn`. -/
theorem lvlhEn_def (r_c v_c : Fin 3 → ℝ) :
    lvlhEn r_c v_c = (euclidNorm (r_c ⨯₃ v_c))⁻¹ • (r_c ⨯₃ v_c) := by rfl

/-- Along-track unit vector `e_t = e_n × e_r` completing the LVLH triad. -/
noncomputable def lvlhEt (r_c v_c : Fin 3 → ℝ) : Fin 3 → ℝ := lvlhEn r_c v_c ⨯₃ lvlhEr r_c

/-- Unfolded cross-product formula for `lvlhEt`. -/
theorem lvlhEt_def (r_c v_c : Fin 3 → ℝ) : lvlhEt r_c v_c = lvlhEn r_c v_c ⨯₃ lvlhEr r_c := by rfl

/-- Direction cosine matrix `M = [e_r, e_t, e_n]` whose columns are the LVLH basis vectors. -/
noncomputable def lvlhDCM (r_c v_c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then lvlhEr r_c i else if j = 1 then lvlhEt r_c v_c i else lvlhEn r_c v_c i

/-- Unfolded `Matrix.of` formula for `lvlhDCM`. -/
theorem lvlhDCM_def (r_c v_c : Fin 3 → ℝ) :
    lvlhDCM r_c v_c = Matrix.of fun i j ↦
      if j = 0 then lvlhEr r_c i else if j = 1 then lvlhEt r_c v_c i else lvlhEn r_c v_c i := by rfl

/-- **LVLH right-handed orthonormal triad theorem.** Whenever `r_c ×₃ v_c ≠ 0`, `{e_r, e_t, e_n}`
has unit Euclidean norms, pairwise zero dot products, and cyclic cross-product relations. -/
theorem lvlh_orthonormal_triad {r_c v_c : Fin 3 → ℝ} (h_nondeg : r_c ⨯₃ v_c ≠ 0) :
    let e_r := lvlhEr r_c
    let e_t := lvlhEt r_c v_c
    let e_n := lvlhEn r_c v_c
    euclidNorm e_r = 1 ∧ euclidNorm e_t = 1 ∧ euclidNorm e_n = 1 ∧
      e_r ⬝ᵥ e_t = 0 ∧ e_t ⬝ᵥ e_n = 0 ∧ e_n ⬝ᵥ e_r = 0 ∧
      e_r ⨯₃ e_t = e_n ∧ e_t ⨯₃ e_n = e_r ∧ e_n ⨯₃ e_r = e_t := by
  intro e_r e_t e_n
  have her_dot : e_r ⬝ᵥ e_r = 1 := dotProduct_inv_euclidNorm_self (fun h0 ↦ h_nondeg (by simp [h0]))
  have hen_dot : e_n ⬝ᵥ e_n = 1 := dotProduct_inv_euclidNorm_self h_nondeg
  have hen_er : e_n ⬝ᵥ e_r = 0 := by
    dsimp only [e_n, e_r]
    rw [lvlhEn_def, lvlhEr_def, smul_dotProduct, dotProduct_smul, dotProduct_comm (r_c ⨯₃ v_c) r_c,
      dot_self_cross, smul_zero, smul_zero]
  have her_en : e_r ⬝ᵥ e_n = 0 := by rw [dotProduct_comm, hen_er]
  have het_dot : e_t ⬝ᵥ e_t = 1 := by
    dsimp only [e_t]; rw [lvlhEt_def, cross_dot_cross, hen_dot, her_dot, hen_er]; ring
  refine ⟨by rw [euclidNorm_def, her_dot, Real.sqrt_one],
    by rw [euclidNorm_def, het_dot, Real.sqrt_one],
    by rw [euclidNorm_def, hen_dot, Real.sqrt_one],
    by dsimp only [e_t]; rw [lvlhEt_def, dot_cross_self],
    by dsimp only [e_t]; rw [lvlhEt_def, dotProduct_comm, dot_self_cross],
    hen_er, ?_, ?_, rfl⟩
  · dsimp only [e_t]; rw [lvlhEt_def, cross_cross_eq_smul_sub_smul']
    change (e_r ⬝ᵥ e_r) • e_n - (e_n ⬝ᵥ e_r) • e_r = e_n
    rw [her_dot, hen_er, one_smul, zero_smul, sub_zero]
  · dsimp only [e_t]; rw [lvlhEt_def, cross_cross_eq_smul_sub_smul]
    change (e_n ⬝ᵥ e_n) • e_r - (e_r ⬝ᵥ e_n) • e_n = e_r
    rw [hen_dot, her_en, one_smul, zero_smul, sub_zero]

private lemma dotProduct_eq_one_of_euclidNorm {v : Fin 3 → ℝ} (h : euclidNorm v = 1) :
    v ⬝ᵥ v = 1 := by rw [← euclidNorm_sq, h, one_pow]

/-- The LVLH direction cosine matrix `lvlhDCM r_c v_c` is orthogonal (`Mᵀ * M = 1`). -/
theorem lvlhDCM_transpose_mul {r_c v_c : Fin 3 → ℝ} (h_nondeg : r_c ⨯₃ v_c ≠ 0) :
    (lvlhDCM r_c v_c)ᵀ * lvlhDCM r_c v_c = 1 := by
  obtain ⟨her_n, het_n, hen_n, her_et, het_en, hen_er, _, _, _⟩ :=
    lvlh_orthonormal_triad h_nondeg
  have her_dot := dotProduct_eq_one_of_euclidNorm her_n
  have het_dot := dotProduct_eq_one_of_euclidNorm het_n
  have hen_dot := dotProduct_eq_one_of_euclidNorm hen_n
  have het_er : lvlhEt r_c v_c ⬝ᵥ lvlhEr r_c = 0 := by rw [dotProduct_comm, her_et]
  have hen_et : lvlhEn r_c v_c ⬝ᵥ lvlhEt r_c v_c = 0 := by rw [dotProduct_comm, het_en]
  have her_en : lvlhEr r_c ⬝ᵥ lvlhEn r_c v_c = 0 := by rw [dotProduct_comm, hen_er]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, lvlhDCM_def, Fin.sum_univ_three, ← Matrix.vec3_dotProduct,
      her_dot, het_dot, hen_dot, her_et, het_en, hen_er, het_er, hen_et, her_en]

/-- The LVLH direction cosine matrix `lvlhDCM r_c v_c` has determinant `+1`. -/
theorem lvlhDCM_det {r_c v_c : Fin 3 → ℝ} (h_nondeg : r_c ⨯₃ v_c ≠ 0) :
    (lvlhDCM r_c v_c).det = 1 := by
  obtain ⟨_, _, hen_n, _, _, _, her_cross_et, _, _⟩ := lvlh_orthonormal_triad h_nondeg
  rw [← Matrix.det_transpose,
    show (lvlhDCM r_c v_c)ᵀ = ![lvlhEr r_c, lvlhEt r_c v_c, lvlhEn r_c v_c] by
      ext i j; fin_cases i <;> simp [lvlhDCM_def],
    ← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
    her_cross_et, dotProduct_eq_one_of_euclidNorm hen_n]

end LVLHFrame

/-! ### Sections 2.2 & 3.1: VOP, Slow–Fast Splitting, and First-Order Perturbation Bound -/

section VOPAndPerturbation

variable {n m : Type*} [Fintype n]

/-- Modal perturbation matrix `Ω(t) = Ψ(t)⁻¹ * δA(t) * Ψ(t)` (Eq. (33)). -/
noncomputable def perturbationMatrix [DecidableEq n] (Ψ δA : ℝ → Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ := (Ψ t)⁻¹ * δA t * Ψ t

/-- Unfolded formula for `perturbationMatrix`. -/
theorem perturbationMatrix_def [DecidableEq n] (Ψ δA : ℝ → Matrix n n ℝ) (t : ℝ) :
    perturbationMatrix Ψ δA t = (Ψ t)⁻¹ * δA t * Ψ t := by rfl

/-- Modal control influence matrix `B_c(t) = Ψ(t)⁻¹ * B_x` (Eq. (33)). -/
noncomputable def modalControlMatrix [DecidableEq n] (Ψ : ℝ → Matrix n n ℝ) (B_x : Matrix n m ℝ)
    (t : ℝ) : Matrix n m ℝ := (Ψ t)⁻¹ * B_x

/-- Unfolded formula for `modalControlMatrix`. -/
theorem modalControlMatrix_def [DecidableEq n] (Ψ : ℝ → Matrix n n ℝ) (B_x : Matrix n m ℝ)
    (t : ℝ) : modalControlMatrix Ψ B_x t = (Ψ t)⁻¹ * B_x := by rfl

private lemma vop_core_iff [DecidableEq n] {A_star : ℝ → Matrix n n ℝ} {Ψ : ℝ → Matrix n n ℝ}
    {c : ℝ → n → ℝ} {rhs : n → ℝ} {t : ℝ}
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) rhs t ↔
      HasDerivAt c ((Ψ t)⁻¹ *ᵥ (rhs - A_star t *ᵥ (Ψ t *ᵥ c t))) t := by
  have hdet : IsUnit (Ψ t).det := (Matrix.isUnit_iff_isUnit_det (Ψ t)).mp hΨ_unit
  refine ⟨fun hx ↦ ?_, fun hc ↦ (hasDerivAt_mulVec_gen hΨ_deriv hc).congr_deriv <| by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, add_sub_cancel]⟩
  have heq := (hasDerivAt_mulVec_gen hΨ_deriv hc_diff.hasDerivAt).unique hx
  rw [← Matrix.mulVec_mulVec (c t) (A_star t) (Ψ t)] at heq
  have hdc : deriv c t = (Ψ t)⁻¹ *ᵥ (rhs - A_star t *ᵥ (Ψ t *ᵥ c t)) := by
    rw [← Matrix.one_mulVec (deriv c t), ← Matrix.nonsing_inv_mul _ hdet,
      ← Matrix.mulVec_mulVec, eq_sub_of_add_eq' heq]
  exact hdc ▸ hc_diff.hasDerivAt

/-- **Nonlinear variation-of-parameters equivalence (Eqs. (27)–(30)).** -/
theorem vop_nonlinear_iff [DecidableEq n] {A_star : ℝ → Matrix n n ℝ} {Ψ : ℝ → Matrix n n ℝ}
    (f : (n → ℝ) → (m → ℝ) → ℝ → n → ℝ) (u : ℝ → m → ℝ) (c : ℝ → n → ℝ) (t : ℝ)
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) (f (Ψ t *ᵥ c t) (u t) t) t ↔
      HasDerivAt c ((Ψ t)⁻¹ *ᵥ (f (Ψ t *ᵥ c t) (u t) t - A_star t *ᵥ (Ψ t *ᵥ c t))) t :=
  vop_core_iff hΨ_deriv hΨ_unit hc_diff

/-- **Linear variation-of-parameters equivalence (Eq. (30)).** -/
theorem vop_linear_iff [Fintype m] [DecidableEq n] {A A_star : ℝ → Matrix n n ℝ}
    {Ψ : ℝ → Matrix n n ℝ} (B_x : Matrix n m ℝ) (u : ℝ → m → ℝ) (c : ℝ → n → ℝ) (t : ℝ)
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) (A t *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t) t ↔
      HasDerivAt c (((Ψ t)⁻¹ * (A t - A_star t) * Ψ t) *ᵥ c t + ((Ψ t)⁻¹ * B_x) *ᵥ u t) t := by
  rw [vop_core_iff hΨ_deriv hΨ_unit hc_diff, add_sub_right_comm, ← Matrix.sub_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc ((Ψ t)⁻¹)]

/-- **Unperturbed controlled VOP equivalence (Eq. (31)).** -/
theorem vop_unperturbed_control_iff [Fintype m] [DecidableEq n] {A_star : ℝ → Matrix n n ℝ}
    {Ψ : ℝ → Matrix n n ℝ} (B_x : Matrix n m ℝ) (u : ℝ → m → ℝ) (c : ℝ → n → ℝ) (t : ℝ)
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) (A_star t *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t) t ↔
      HasDerivAt c (((Ψ t)⁻¹ * B_x) *ᵥ u t) t := by
  simpa only [sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, zero_add] using
    vop_linear_iff (A := A_star) B_x u c t hΨ_deriv hΨ_unit hc_diff

/-- **Natural-reference tracking error VOP equivalence.** For a constant natural reference `c_r`,
`x(t) = Ψ(t) c(t)` satisfies `x'(t) = A*(t) x(t) + B_x u(t)` iff the modal error
`δc(t) = c(t) - c_r` satisfies `δc'(t) = modalControlMatrix Ψ B_x t *ᵥ u(t)`. -/
theorem vop_tracking_error_iff [Fintype m] [DecidableEq n] {A_star : ℝ → Matrix n n ℝ}
    {Ψ : ℝ → Matrix n n ℝ} (B_x : Matrix n m ℝ) (u : ℝ → m → ℝ) (c : ℝ → n → ℝ)
    (c_r : n → ℝ) (t : ℝ)
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) (A_star t *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t) t ↔
      HasDerivAt (fun τ ↦ c τ - c_r) (modalControlMatrix Ψ B_x t *ᵥ u t) t := by
  rw [vop_unperturbed_control_iff B_x u c t hΨ_deriv hΨ_unit hc_diff, modalControlMatrix_def]
  refine ⟨fun hc ↦ (hc.sub (hasDerivAt_const t c_r)).congr_deriv (sub_zero _), fun hdc ↦ ?_⟩
  exact ((hdc.add (hasDerivAt_const t c_r)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (sub_add_cancel (c τ) c_r).symm)).congr_deriv
    (add_zero _)

/-- **Slow–fast splitting equivalence (Eqs. (32)–(34)).** -/
theorem vop_slowFast_iff [Fintype m] [DecidableEq n] {A_star δA : ℝ → Matrix n n ℝ}
    {Ψ : ℝ → Matrix n n ℝ} (B_x : Matrix n m ℝ) (u : ℝ → m → ℝ) (c : ℝ → n → ℝ) (ε t : ℝ)
    (hΨ_deriv : HasDerivAt Ψ (A_star t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ)
        ((A_star t + ε • δA t) *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t) t ↔
      HasDerivAt c (ε • (perturbationMatrix Ψ δA t *ᵥ c t) +
        modalControlMatrix Ψ B_x t *ᵥ u t) t := by
  simpa only [add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
    perturbationMatrix_def, modalControlMatrix_def] using
    vop_linear_iff (A := fun τ ↦ A_star τ + ε • δA τ) B_x u c t hΨ_deriv hΨ_unit hc_diff

/-- First-order perturbative modal correction `c¹(t) = (∫ φ in t₀..t, Ω(φ)) *ᵥ c₀`
(Eq. (50)). -/
noncomputable def firstOrderModalCorr (Ω : ℝ → Matrix n n ℝ) (c₀ : n → ℝ) (t₀ t : ℝ) : n → ℝ :=
  (∫ φ in t₀..t, Ω φ) *ᵥ c₀

/-- Unfolded formula for `firstOrderModalCorr`. -/
theorem firstOrderModalCorr_def (Ω : ℝ → Matrix n n ℝ) (c₀ : n → ℝ) (t₀ t : ℝ) :
    firstOrderModalCorr Ω c₀ t₀ t = (∫ φ in t₀..t, Ω φ) *ᵥ c₀ := by rfl

/-- First-order perturbative state approximation
`Ψ(t) *ᵥ ((1 + ε • ∫ φ in 0..t, Ω(φ)) *ᵥ (Ψ(0)⁻¹ *ᵥ x₀))` (Eq. (51)). -/
noncomputable def firstOrderApproxState [DecidableEq n] (Ψ Ω : ℝ → Matrix n n ℝ) (x₀ : n → ℝ)
    (ε t : ℝ) : n → ℝ :=
  Ψ t *ᵥ ((1 + ε • ∫ φ in (0 : ℝ)..t, Ω φ) *ᵥ ((Ψ 0)⁻¹ *ᵥ x₀))

/-- Unfolded formula for `firstOrderApproxState`. -/
theorem firstOrderApproxState_def [DecidableEq n] (Ψ Ω : ℝ → Matrix n n ℝ) (x₀ : n → ℝ)
    (ε t : ℝ) :
    firstOrderApproxState Ψ Ω x₀ ε t =
      Ψ t *ᵥ ((1 + ε • ∫ φ in (0 : ℝ)..t, Ω φ) *ᵥ ((Ψ 0)⁻¹ *ᵥ x₀)) := by rfl

/-- **Derivative of the first-order modal correction (Eq. (49)).** -/
theorem hasDerivAt_firstOrderModalCorr {Ω : ℝ → Matrix n n ℝ} (hΩ : Continuous Ω)
    (c₀ : n → ℝ) (t₀ t : ℝ) :
    HasDerivAt (firstOrderModalCorr Ω c₀ t₀) (Ω t *ᵥ c₀) t := by
  let _ : NormedAddCommGroup (Matrix n n ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedSpace
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip c₀).toContinuousLinearMap
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hΩ.integral_hasStrictDerivAt t₀ t).hasDerivAt
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mp hcomp i

/-- Expansion of `firstOrderApproxState` into zeroth- and first-order modal pieces
(Eq. (51)). -/
theorem firstOrderApproxState_eq [DecidableEq n] (Ψ Ω : ℝ → Matrix n n ℝ) (x₀ : n → ℝ)
    (ε t : ℝ) :
    firstOrderApproxState Ψ Ω x₀ ε t =
      Ψ t *ᵥ ((Ψ 0)⁻¹ *ᵥ x₀) +
        ε • (Ψ t *ᵥ firstOrderModalCorr Ω ((Ψ 0)⁻¹ *ᵥ x₀) 0 t) := by
  rw [firstOrderApproxState_def, firstOrderModalCorr_def, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **Rigorous `O(ε²)` Gronwall error bound for first-order modal perturbation.**
On `[0, T]` (`0 ≤ T`), if `‖Ω(t)‖ ≤ M` in the `L∞` operator norm and `c` solves
`c'(t) = ε Ω(t) c(t)` with `c(0) = c₀`, then for all `t ∈ [0, T]`,
`‖c(t) - (c₀ + ε • firstOrderModalCorr Ω c₀ 0 t)‖ ≤ (|ε|² M² T² ‖c₀‖) * exp (|ε| M T)`. -/
theorem norm_sub_firstOrderApprox_le {Ω : ℝ → Matrix n n ℝ} (hΩ : Continuous Ω)
    {c : ℝ → n → ℝ} {c₀ : n → ℝ} {ε T M : ℝ}
    (hT : 0 ≤ T) (hM : ∀ t ∈ Icc (0 : ℝ) T, ‖Ω t‖ ≤ M)
    (hc0 : c 0 = c₀) (hc : ∀ t, HasDerivAt c (ε • (Ω t *ᵥ c t)) t) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖c t - (c₀ + ε • firstOrderModalCorr Ω c₀ 0 t)‖ ≤
        (|ε| ^ 2 * M ^ 2 * T ^ 2 * ‖c₀‖) * Real.exp (|ε| * M * T) := by
  let _ : NormedAddCommGroup (Matrix n n ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedSpace
  have hM0 : 0 ≤ M := (norm_nonneg (Ω 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  let c₁ : ℝ → n → ℝ := firstOrderModalCorr Ω c₀ 0
  let e : ℝ → n → ℝ := fun t ↦ c t - (c₀ + ε • c₁ t)
  have hc_cont : Continuous c := continuous_iff_continuousAt.2 fun t ↦ (hc t).continuousAt
  have hc₁_deriv : ∀ t, HasDerivAt c₁ (Ω t *ᵥ c₀) t := hasDerivAt_firstOrderModalCorr hΩ c₀ 0
  have hc₁_cont : Continuous c₁ := continuous_iff_continuousAt.2 fun t ↦ (hc₁_deriv t).continuousAt
  have he_cont : ContinuousOn e (Icc 0 T) :=
    (hc_cont.sub (continuous_const.add ((continuous_const (y := ε)).smul hc₁_cont))).continuousOn
  have he_deriv : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt e (ε • (Ω t *ᵥ e t) + (ε ^ 2) • (Ω t *ᵥ c₁ t)) (Ici t) t := fun t _ ↦ by
    refine ((hc t).sub ((hasDerivAt_const t c₀).add
      ((hc₁_deriv t).const_smul ε))).hasDerivWithinAt.congr_deriv ?_
    dsimp only [e, c₁]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_add, smul_smul,
      sq, zero_add]; abel
  have he0 : ‖e 0‖ ≤ 0 := by simp [e, c₁, hc0, firstOrderModalCorr_def]
  have hc₁_bound : ∀ t ∈ Icc (0 : ℝ) T, ‖c₁ t‖ ≤ M * T * ‖c₀‖ := fun t ht ↦ by
    have hint_le : ‖∫ φ in (0 : ℝ)..t, Ω φ‖ ≤ M * t := by
      simpa [abs_of_nonneg ht.1, mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (f := Ω)
          (C := M) fun φ hφ ↦ by rw [uIoc_of_le ht.1] at hφ; exact hM φ ⟨hφ.1.le, hφ.2.trans ht.2⟩
    calc ‖c₁ t‖ ≤ ‖∫ φ in (0 : ℝ)..t, Ω φ‖ * ‖c₀‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (M * t) * ‖c₀‖ := mul_le_mul_of_nonneg_right hint_le (norm_nonneg _)
      _ ≤ (M * T) * ‖c₀‖ := by gcongr; exact ht.2
  have hderiv_bound : ∀ t ∈ Ico (0 : ℝ) T,
      ‖ε • (Ω t *ᵥ e t) + (ε ^ 2) • (Ω t *ᵥ c₁ t)‖ ≤
        (|ε| * M) * ‖e t‖ + (|ε| ^ 2 * M ^ 2 * T * ‖c₀‖) := fun t ht ↦ by
    have htIcc := Ico_subset_Icc_self ht
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hM t htIcc) (norm_nonneg _))) (abs_nonneg ε)
    · rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact (mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul (hM t htIcc) (hc₁_bound t htIcc) (norm_nonneg _) hM0)) (sq_nonneg _)).trans_eq
        (by ring)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le he_cont he_deriv he0 hderiv_bound
  intro t ht
  have hgt := hgron t ht
  set K := |ε| * M
  set η := |ε| ^ 2 * M ^ 2 * T * ‖c₀‖
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg ε) hM0
  have hη0 : 0 ≤ η := by positivity
  by_cases hK : K = 0
  · have hη_zero : η = 0 := by
      rcases (by simpa [K] using hK : ε = 0 ∨ M = 0) with rfl | rfl <;> simp [η]
    rw [hK, gronwallBound_K0] at hgt; dsimp only at hgt
    rw [hη_zero, zero_mul, add_zero] at hgt
    change ‖e t‖ ≤ (|ε| ^ 2 * M ^ 2 * T ^ 2 * ‖c₀‖) * Real.exp (K * T)
    rw [norm_le_zero_iff.mp hgt, norm_zero]; positivity
  · rw [gronwallBound_of_K_ne_0 hK] at hgt; dsimp only at hgt
    rw [zero_mul, zero_add, sub_zero] at hgt
    have hexp_bound : Real.exp (K * t) - 1 ≤ (K * t) * Real.exp (K * t) := by
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * t)))
        (Real.exp_nonneg (K * t))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, neg_mul] at hmul
      linarith
    have hstep1 : η / K * (Real.exp (K * t) - 1) ≤ (η * t) * Real.exp (K * t) :=
      (mul_le_mul_of_nonneg_left hexp_bound (div_nonneg hη0 hK0)).trans_eq (by field_simp [hK])
    refine hgt.trans (hstep1.trans ?_)
    rw [show |ε| ^ 2 * M ^ 2 * T ^ 2 * ‖c₀‖ = η * T by dsimp only [η]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hη0)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK0))
      (Real.exp_nonneg _) (mul_nonneg hη0 hT)

end VOPAndPerturbation

/-! ### Section 2.1 (Eq. (26)): Mode Normalization Invariance -/

section ModeRescaling

/-- **Mode normalization invariance (Eq. (26)).** Rescaling each mode `ψ i` by a
nonzero factor `(s i)⁻¹` while multiplying its modal constant `c i` by `s i` preserves the modal
sum `∑ i, c i • ψ i t`. -/
theorem sum_rescaled_modes_eq {n m : Type*} [Fintype m]
    (c : m → ℝ) (s : m → ℝ) (hs : ∀ i, s i ≠ 0) (ψ : m → ℝ → n → ℝ) (t : ℝ) :
    ∑ i, c i • ψ i t = ∑ i, (s i * c i) • ((s i)⁻¹ • ψ i t) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_smul, mul_assoc, mul_comm (c i) (s i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hs i), one_mul]

end ModeRescaling

/-! ### Concrete `[Nontrivial]` `Fin 2` Oscillatory Witness -/

section Witnesses

private def lfWitnessMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

private def lfWitnessMatG : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0

private noncomputable def lfWitnessRot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • lfWitnessMatA

private lemma lfWitnessRot_zero : lfWitnessRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lfWitnessRot, lfWitnessMatA]

private lemma lfWitnessRot_add (s t : ℝ) :
    lfWitnessRot (s + t) = lfWitnessRot s * lfWitnessRot t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lfWitnessRot, lfWitnessMatA, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma hasDerivAt_lfWitnessRot (t : ℝ) :
    HasDerivAt lfWitnessRot (lfWitnessMatA * lfWitnessRot t) t := by
  refine (((Real.hasDerivAt_cos t).smul_const _).add
    ((Real.hasDerivAt_sin t).smul_const _)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lfWitnessRot, lfWitnessMatA, Matrix.mul_apply]

private lemma norm_lfWitnessRot_le (t : ℝ) :
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAddCommGroup
    ‖lfWitnessRot t‖ ≤ 2 := by
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linfty_opNorm_def]; norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  have hc := Real.abs_cos_le_one t; have hs := Real.abs_sin_le_one t
  fin_cases i
  · have h0 : ‖lfWitnessRot t 0 0‖ + ‖lfWitnessRot t 0 1‖ = |Real.cos t| + |Real.sin t| := by
      simp [lfWitnessRot, lfWitnessMatA]
    rw [Fin.sum_univ_two, ← NNReal.coe_le_coe]; push_cast; rw [h0]; linarith
  · have h1 : ‖lfWitnessRot t 1 0‖ + ‖lfWitnessRot t 1 1‖ = |Real.sin t| + |Real.cos t| := by
      simp [lfWitnessRot, lfWitnessMatA]
    rw [Fin.sum_univ_two, ← NNReal.coe_le_coe]; push_cast; rw [h1]; linarith

/-- **Intended-domain `Fin 2` non-degenerate oscillatory witness.**
Jointly inhabits a non-constant `2π`-periodic LF factor (`lfPeriodicFactor`), a linear coordinate
transformation (`G = diag(2, 1)`), a nonzero VOP perturbation matrix (`perturbationMatrix`), and
the `O(ε²)` Gronwall error bound for `firstOrderModalCorr` on `[0, 1]`. -/
theorem lf_vop_perturbation_fin2_witness :
    ∃ (A_y A_x δA : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Λ_y : Matrix (Fin 2) (Fin 2) ℝ) (c₀ : Fin 2 → ℝ),
      c₀ ≠ 0 ∧
      Continuous A_y ∧ Continuous A_x ∧
      Function.Periodic A_y (2 * Real.pi) ∧ Function.Periodic G (2 * Real.pi) ∧
      (∀ t, IsUnit (G t)) ∧
      Function.Periodic (lfPeriodicFactor A_y Λ_y 0) (2 * Real.pi) ∧
      lfPeriodicFactor A_y Λ_y 0 (Real.pi / 2) ≠ 1 ∧
      (∀ t, TauCeti.linearPropagator A_x t 0 =
        G t * TauCeti.linearPropagator A_y t 0 * (G 0)⁻¹) ∧
      perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA 0 ≠ 0 ∧
      (∀ ε : ℝ, ∃ c : ℝ → Fin 2 → ℝ,
        c 0 = c₀ ∧
        (∀ t, HasDerivAt c (ε • (perturbationMatrix
          (TauCeti.linearPropagator A_y · 0) δA t *ᵥ c t)) t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖c t - (c₀ + ε • firstOrderModalCorr
            (perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA) c₀ 0 t)‖ ≤
            (|ε| ^ 2 * 4 ^ 2 * 1 ^ 2 * ‖c₀‖) * Real.exp (|ε| * 4 * 1)) := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.linftyOpCompleteSpace (R := ℝ) (p := Fin 2) (q := Fin 2)
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedSpace
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
  let A_y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ lfWitnessMatA
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ lfWitnessMatG
  let A_x : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ lfWitnessMatG * lfWitnessMatA * lfWitnessMatG⁻¹
  let δA : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by simpa [c₀] using congrFun h0 0
  have hG_det : IsUnit lfWitnessMatG.det := by rw [Matrix.det_fin_two]; simp [lfWitnessMatG]
  have hG_unit : ∀ t : ℝ, IsUnit (G t) := fun _ ↦ (Matrix.isUnit_iff_isUnit_det _).mpr hG_det
  have hG_ode : ∀ t : ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ) + G t * A_y t = A_x t * G t := fun _ ↦ by
    simp only [zero_add, G, A_y, A_x, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_det,
      Matrix.mul_one]
  have hprop_y : ∀ t : ℝ, TauCeti.linearPropagator A_y t 0 = lfWitnessRot t := fun t ↦ by
    have huniq := TauCeti.eq_linearPropagator_mul continuous_const hasDerivAt_lfWitnessRot t 0
    rw [lfWitnessRot_zero, Matrix.mul_one] at huniq; exact huniq.symm
  have hΛ : NormedSpace.exp ((2 * Real.pi) • (0 : Matrix (Fin 2) (Fin 2) ℝ)) =
      TauCeti.monodromyOp A_y (2 * Real.pi) 0 := by
    rw [smul_zero, NormedSpace.exp_zero, TauCeti.monodromyOp_def, zero_add, hprop_y]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lfWitnessRot, lfWitnessMatA]
  have hΩ_eq : perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA =
      fun t ↦ lfWitnessRot (-t) * δA t * lfWitnessRot t := by
    ext t i j
    rw [perturbationMatrix_def, hprop_y t, Matrix.inv_eq_right_inv
      (by rw [← lfWitnessRot_add, add_neg_cancel, lfWitnessRot_zero])]
  have hΩ_cont : Continuous (perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA) := by
    rw [hΩ_eq]
    have hrot_c : Continuous lfWitnessRot :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact ((hrot_c.comp continuous_neg).mul continuous_const).mul hrot_c
  have hδA_norm : ∀ t : ℝ, ‖δA t‖ ≤ 1 := fun _ ↦ by
    rw [Matrix.linfty_opNorm_def]; norm_cast
    exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [δA, Fin.sum_univ_two]
  have hΩ_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA t‖ ≤ 4 := fun t _ ↦ by
    rw [hΩ_eq]
    have h1 := norm_lfWitnessRot_le (-t); have h2 := hδA_norm t; have h3 := norm_lfWitnessRot_le t
    calc ‖lfWitnessRot (-t) * δA t * lfWitnessRot t‖
        ≤ ‖lfWitnessRot (-t) * δA t‖ * ‖lfWitnessRot t‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (‖lfWitnessRot (-t)‖ * ‖δA t‖) * ‖lfWitnessRot t‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (2 * 1) * 2 := by gcongr
      _ = 4 := by norm_num
  refine ⟨A_y, A_x, δA, G, 0, c₀, hc₀_ne, continuous_const, continuous_const, fun _ ↦ rfl,
    fun _ ↦ rfl, hG_unit, lfPeriodicFactor_add_period continuous_const (fun _ ↦ rfl) hΛ,
    fun h1 ↦ by
      have h00 := congrFun (congrFun h1 0) 0
      simp [lfPeriodicFactor_def, hprop_y, lfWitnessRot, lfWitnessMatA] at h00,
    fun t ↦ linearPropagator_conj_of_coordTransform continuous_const continuous_const hG_unit
      (fun t ↦ hasDerivAt_const t lfWitnessMatG) hG_ode t 0,
    fun h0 ↦ by have h01 := congrFun (congrFun h0 0) 1; simp [perturbationMatrix_def, δA] at h01,
    fun ε ↦ ?_⟩
  let Ω := perturbationMatrix (TauCeti.linearPropagator A_y · 0) δA
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ε • Ω t
  have hB_cont : Continuous B := hΩ_cont.const_smul ε
  let c : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.linearPropagator B t 0 *ᵥ c₀
  have hc0 : c 0 = c₀ := by
    rw [show c 0 = TauCeti.linearPropagator B 0 0 *ᵥ c₀ from rfl,
      TauCeti.linearPropagator_self hB_cont 0, Matrix.one_mulVec]
  have hc_deriv : ∀ t, HasDerivAt c (ε • (Ω t *ᵥ c t)) t := fun t ↦ by
    have hPhi := TauCeti.hasDerivAt_linearPropagator_left hB_cont t 0
    have hmul : HasDerivAt c ((B t * TauCeti.linearPropagator B t 0) *ᵥ c₀) t :=
      hasDerivAt_pi.mpr fun i ↦ by
        simpa only [c, Matrix.mulVec, dotProduct] using
          HasDerivAt.fun_sum fun j _ ↦
            (hasDerivAt_pi.mp (hasDerivAt_pi.mp hPhi i) j).mul_const (c₀ j)
    refine hmul.congr_deriv ?_
    simp only [c, B, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  exact ⟨c, hc0, hc_deriv, fun t ht ↦
    norm_sub_firstOrderApprox_le hΩ_cont zero_le_one hΩ_bound hc0 hc_deriv t ht⟩

end Witnesses

end Papers.arxiv_2112_02678
