module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14641.SystemModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Closed-Form Coordinate-Wise RIS Phase-Shift Optimization

This module formalizes Section III.B (Eqs. (9)–(20), lines
379–518 of `Draft_Vaibhav_v5.tex`) of Kumar, Flanagan, Ng, and Tran
(`arXiv:2105.14641v1`), deriving the exact closed-form single-element RIS phase-shift update for
fixed beamforming vector `\mathbf{w}` and remaining phase shifts `\theta_m` (`m \ne l`).

## Main declarations

- `quadCoeffVecBob`, `quadCoeffMatBob`, `linearCoeffVecBob`, `constCoeffBob` and Eve counterparts:
  quadratic-form coefficients `\mathbf{a}_b(\mathbf{w})`, `\mathbf{A}_b(\mathbf{w})`,
  `\mathbf{b}_b(\mathbf{w})`, `c_b(\mathbf{w})`.
- `one_add_bob_norm_sq_eq_quadForm`, `one_add_eve_norm_sq_eq_quadForm`, `sinrRatio_eq_quadForm`:
  Hermitian quadratic expansion of `1 + \lvert\mathbf{z}_b(\boldsymbol{\theta})\mathbf{w}\rvert^2`
  and `1 + \lvert\mathbf{z}_e(\boldsymbol{\theta})\mathbf{w}\rvert^2` (Eqs. (9)–(13)).
- `coordComplexCoeffBob`, `coordRealConstBob`, `coordComplexCoeffEve`, `coordRealConstEve`:
  single-coordinate parameters `\alpha_{bl}, \beta_{bl}, \alpha_{el}, \beta_{el}`.
- `sinrRatio_update_eq`, `one_le_coordRealConstBob_sub_norm`,
  `one_le_coordRealConstEve_sub_norm`: single-element reduction and strict positive margin bounds
  `\beta_{bl} - \lvert\alpha_{bl}\rvert \ge 1`, `\beta_{el} - \lvert\alpha_{el}\rvert \ge 1`.
- `phaseTrigRatio`, `hasDerivAt_phaseTrigRatio`, `abs_cross_sin_le_amplitude`: trigonometric
  objective `g(\phi)`, derivative (Eqs. (16)–(17)), and proof that the critical-point
  discriminant condition
  `\lvert r_{bl} r_{el} \sin(\phi_{bl} - \phi_{el})\rvert \le r_l` always holds.
- `critPhaseAngleOne`, `critPhaseAngleTwo`, `optimalPhaseAngle`, `optimalPhaseShift`,
  `optimalPhaseShift_norm_eq_one`, `sinrRatio_update_le_optimalPhaseShift`,
  `achievableSecrecyRate_update_le_optimalPhaseShift`,
  `deriv_sinrRatio_update_exp_eq_zero_of_coord_max`: closed-form candidate angles
  `\phi_{l_1}, \phi_{l_2}`, optimal phase shift `\theta_{l,\mathrm{opt}}`
  (Eqs. (19)–(20)), global coordinate-wise optimality on the
  unit circle, and first-order coordinate-wise stationarity.
- `literalArctanQuadraturePhase`, `literalCritPhaseAngleOne`, `literalCritPhaseAngleTwo`,
  `literalOptimalTrigAngle`, `literalOptimalPhaseShift`,
  `exists_literalArctan_harmonic_and_opt_counterexample`: literal principal-`\arctan` formula from
  line 490 of `Draft_Vaibhav_v5.tex` and a concrete counterexample on genuine MISO-RIS carriers
  (`N = 2`, `N_{\mathrm{ris}} = 1`, `P = 1`).

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Section III.B, Eqs. (9)–(20) (lines 379–518).

## Formalization Notes

- Section III.B, line 490 (Eqs. (18)–(20)): defining
  `\varphi_l = \arctan[(-r_{bl}\beta_{el}\sin\phi_{bl} + r_{el}\beta_{bl}\sin\phi_{el}) /
  (r_{bl}\beta_{el}\cos\phi_{bl} - r_{el}\beta_{bl}\cos\phi_{el})]` via the principal branch
  `\arctan : \mathbb{R} \to (-\pi/2, \pi/2)` shifts `\varphi_l` by `\pi` whenever the denominator
  `X = r_{bl}\beta_{el}\cos\phi_{bl} - r_{el}\beta_{bl}\cos\phi_{el} < 0`. In that
  negative-cosine regime, the harmonic identity on line 485 flips sign and the candidate angles
  in Eqs. (18)–(20) can miss the global maximizer. Defining
  `quadraturePhase` via the four-quadrant argument `Complex.arg (quadratureVec ...)`
  (`\mathrm{atan2}(Y, X)`) ensures `hasDerivAt_phaseTrigRatio` and
  `sinrRatio_update_le_optimalPhaseShift` hold universally. A concrete counterexample to the
  literal `\arctan` formulas on genuine carriers (`N = 2`, `N_{\mathrm{ris}} = 1`, `P = 1`) is
  formalized in `exists_literalArctan_harmonic_and_opt_counterexample`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2105_14641

/-! ### Quadratic-Form Expansion in `\theta` (Eqs. (9)–(13)) -/

section QuadraticForm

variable {N N_ris : ℕ}

/-- Bob quadratic coefficient vector
`\mathbf{a}_b(\mathbf{w}) = \mathrm{diag}(\hat{\mathbf{h}}_{ib}^*)\mathbf{H}_{ai}^*\mathbf{w}^*`. -/
noncomputable def quadCoeffVecBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) : Fin N_ris → ℂ :=
  Matrix.diagonal (star h_ib_hat) *ᵥ (H_ai.map star *ᵥ star w.ofLp)

theorem quadCoeffVecBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    quadCoeffVecBob H_ai h_ib_hat w =
      Matrix.diagonal (star h_ib_hat) *ᵥ (H_ai.map star *ᵥ star w.ofLp) := by
  unfold quadCoeffVecBob; rfl

@[simp]
theorem quadCoeffVecBob_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) (l : Fin N_ris) :
    quadCoeffVecBob H_ai h_ib_hat w l =
      star (h_ib_hat l) * ∑ j : Fin N, star (H_ai l j) * star (w.ofLp j) := by
  simp [quadCoeffVecBob, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- Eve quadratic coefficient vector
`\mathbf{a}_e(\mathbf{w}) = \mathrm{diag}(\hat{\mathbf{h}}_{ie}^*)\mathbf{H}_{ai}^*\mathbf{w}^*`. -/
noncomputable def quadCoeffVecEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) : Fin N_ris → ℂ :=
  Matrix.diagonal (star h_ie_hat) *ᵥ (H_ai.map star *ᵥ star w.ofLp)

theorem quadCoeffVecEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    quadCoeffVecEve H_ai h_ie_hat w =
      Matrix.diagonal (star h_ie_hat) *ᵥ (H_ai.map star *ᵥ star w.ofLp) := by
  unfold quadCoeffVecEve; rfl

@[simp]
theorem quadCoeffVecEve_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) (l : Fin N_ris) :
    quadCoeffVecEve H_ai h_ie_hat w l =
      star (h_ie_hat l) * ∑ j : Fin N, star (H_ai l j) * star (w.ofLp j) :=
  quadCoeffVecBob_apply H_ai h_ie_hat w l

/-- Rank-1 Hermitian matrix
`\mathbf{A}_b(\mathbf{w}) = \mathbf{a}_b(\mathbf{w})\mathbf{a}_b^\dagger(\mathbf{w})`. -/
noncomputable def quadCoeffMatBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N_ris) (Fin N_ris) ℂ :=
  let a := quadCoeffVecBob H_ai h_ib_hat w
  Matrix.vecMulVec a (star a)

theorem quadCoeffMatBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    quadCoeffMatBob H_ai h_ib_hat w =
      Matrix.vecMulVec (quadCoeffVecBob H_ai h_ib_hat w)
        (star (quadCoeffVecBob H_ai h_ib_hat w)) := by
  unfold quadCoeffMatBob; rfl

/-- Rank-1 Hermitian matrix
`\mathbf{A}_e(\mathbf{w}) = \mathbf{a}_e(\mathbf{w})\mathbf{a}_e^\dagger(\mathbf{w})`. -/
noncomputable def quadCoeffMatEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N_ris) (Fin N_ris) ℂ :=
  let a := quadCoeffVecEve H_ai h_ie_hat w
  Matrix.vecMulVec a (star a)

theorem quadCoeffMatEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    quadCoeffMatEve H_ai h_ie_hat w =
      Matrix.vecMulVec (quadCoeffVecEve H_ai h_ie_hat w)
        (star (quadCoeffVecEve H_ai h_ie_hat w)) := by
  unfold quadCoeffMatEve; rfl

/-- Bob linear coefficient vector
`\mathbf{b}_b(\mathbf{w}) = \mathbf{a}_b(\mathbf{w})(\hat{\mathbf{h}}_{ab}\mathbf{w})`. -/
noncomputable def linearCoeffVecBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : Fin N_ris → ℂ :=
  (h_ab_hat ⬝ᵥ w.ofLp) • quadCoeffVecBob H_ai h_ib_hat w

theorem linearCoeffVecBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    linearCoeffVecBob H_ai h_ib_hat h_ab_hat w =
      (h_ab_hat ⬝ᵥ w.ofLp) • quadCoeffVecBob H_ai h_ib_hat w := by
  unfold linearCoeffVecBob; rfl

@[simp]
theorem linearCoeffVecBob_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (l : Fin N_ris) :
    linearCoeffVecBob H_ai h_ib_hat h_ab_hat w l =
      (h_ab_hat ⬝ᵥ w.ofLp) * quadCoeffVecBob H_ai h_ib_hat w l := by
  unfold linearCoeffVecBob; rfl

/-- Eve linear coefficient vector
`\mathbf{b}_e(\mathbf{w}) = \mathbf{a}_e(\mathbf{w})(\hat{\mathbf{h}}_{ae}\mathbf{w})`. -/
noncomputable def linearCoeffVecEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) : Fin N_ris → ℂ :=
  (h_ae_hat ⬝ᵥ w.ofLp) • quadCoeffVecEve H_ai h_ie_hat w

theorem linearCoeffVecEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    linearCoeffVecEve H_ai h_ie_hat h_ae_hat w =
      (h_ae_hat ⬝ᵥ w.ofLp) • quadCoeffVecEve H_ai h_ie_hat w := by
  unfold linearCoeffVecEve; rfl

@[simp]
theorem linearCoeffVecEve_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (l : Fin N_ris) :
    linearCoeffVecEve H_ai h_ie_hat h_ae_hat w l =
      (h_ae_hat ⬝ᵥ w.ofLp) * quadCoeffVecEve H_ai h_ie_hat w l := by
  unfold linearCoeffVecEve; rfl

/-- Bob direct-link constant `c_b(\mathbf{w}) = \lvert\hat{\mathbf{h}}_{ab}\mathbf{w}\rvert^2`. -/
noncomputable def constCoeffBob (h_ab_hat : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖h_ab_hat ⬝ᵥ w.ofLp‖ ^ 2

theorem constCoeffBob_def (h_ab_hat : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    constCoeffBob h_ab_hat w = ‖h_ab_hat ⬝ᵥ w.ofLp‖ ^ 2 := by
  unfold constCoeffBob; rfl

/-- Eve direct-link constant `c_e(\mathbf{w}) = \lvert\hat{\mathbf{h}}_{ae}\mathbf{w}\rvert^2`. -/
noncomputable def constCoeffEve (h_ae_hat : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖h_ae_hat ⬝ᵥ w.ofLp‖ ^ 2

theorem constCoeffEve_def (h_ae_hat : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    constCoeffEve h_ae_hat w = ‖h_ae_hat ⬝ᵥ w.ofLp‖ ^ 2 := by
  unfold constCoeffEve; rfl

private theorem effectiveChannel_dot_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_i_hat : Fin N_ris → ℂ) (h_d_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    (fun j : Fin N ↦ (∑ l : Fin N_ris, h_i_hat l * θ l * H_ai l j) + h_d_hat j) ⬝ᵥ w.ofLp =
      (star (quadCoeffVecBob H_ai h_i_hat w) ⬝ᵥ θ) + (h_d_hat ⬝ᵥ w.ofLp) := by
  simp only [dotProduct, quadCoeffVecBob_apply, Pi.star_apply,
    star_mul', star_sum, star_star, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem star_dot_vecMulVec_mulVec (a θ : Fin N_ris → ℂ) :
    star θ ⬝ᵥ (Matrix.vecMulVec a (star a) *ᵥ θ) =
      (star a ⬝ᵥ θ) * star (star a ⬝ᵥ θ) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
    star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private theorem re_mul_star_eq_norm_sq (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
  have h1 : z * star z = ↑(Complex.normSq z) := Complex.mul_conj z
  rw [h1, Complex.normSq_eq_norm_sq]
  exact RCLike.ofReal_re (K := ℂ) _

private theorem norm_sq_add_complex (u d : ℂ) :
    ‖u + d‖ ^ 2 = RCLike.re (u * star u) + 2 * RCLike.re (star d * u) + ‖d‖ ^ 2 := by
  have h1 : (u + d) * star (u + d) =
      u * star u + (star d * u + star (star d * u)) + d * star d := by
    simp only [star_add, star_mul', star_star]
    ring
  have h2 : RCLike.re (star d * u + star (star d * u)) = 2 * RCLike.re (star d * u) := by
    rw [map_add]
    change RCLike.re (star d * u) + RCLike.re (starRingEnd ℂ (star d * u)) =
      2 * RCLike.re (star d * u)
    rw [RCLike.conj_re]
    ring
  rw [← re_mul_star_eq_norm_sq (u + d), h1, map_add, map_add, re_mul_star_eq_norm_sq d, h2]

private theorem one_add_channel_norm_sq_eq_quadForm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_i_hat : Fin N_ris → ℂ) (h_d_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    1 + ‖(fun j : Fin N ↦
        (∑ l : Fin N_ris, h_i_hat l * θ l * H_ai l j) + h_d_hat j) ⬝ᵥ w.ofLp‖ ^ 2 =
      1 + RCLike.re (star θ ⬝ᵥ (quadCoeffMatBob H_ai h_i_hat w *ᵥ θ)) +
        2 * RCLike.re (star (linearCoeffVecBob H_ai h_i_hat h_d_hat w) ⬝ᵥ θ) +
        constCoeffBob h_d_hat w := by
  rw [effectiveChannel_dot_eq, norm_sq_add_complex, quadCoeffMatBob_def,
    star_dot_vecMulVec_mulVec, constCoeffBob_def]
  have hlin : star (linearCoeffVecBob H_ai h_i_hat h_d_hat w) ⬝ᵥ θ =
      star (h_d_hat ⬝ᵥ w.ofLp) * (star (quadCoeffVecBob H_ai h_i_hat w) ⬝ᵥ θ) := by
    simp only [dotProduct, linearCoeffVecBob_apply, Pi.star_apply, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hlin]
  ring

/-- Quadratic expansion of the numerator
`1 + \lvert\mathbf{z}_b(\boldsymbol{\theta})\mathbf{w}\rvert^2` in `\boldsymbol{\theta}`. -/
theorem one_add_bob_norm_sq_eq_quadForm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    1 + ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w.ofLp‖ ^ 2 =
      1 + RCLike.re (star θ ⬝ᵥ (quadCoeffMatBob H_ai h_ib_hat w *ᵥ θ)) +
        2 * RCLike.re (star (linearCoeffVecBob H_ai h_ib_hat h_ab_hat w) ⬝ᵥ θ) +
        constCoeffBob h_ab_hat w := by
  have heff : effectiveChannelBob H_ai h_ib_hat h_ab_hat θ =
      fun j : Fin N ↦ (∑ l : Fin N_ris, h_ib_hat l * θ l * H_ai l j) + h_ab_hat j := by
    ext j; exact effectiveChannelBob_apply H_ai h_ib_hat h_ab_hat θ j
  rw [heff]
  exact one_add_channel_norm_sq_eq_quadForm H_ai h_ib_hat h_ab_hat w θ

/-- Quadratic expansion of the denominator
`1 + \lvert\mathbf{z}_e(\boldsymbol{\theta})\mathbf{w}\rvert^2` in `\boldsymbol{\theta}`. -/
theorem one_add_eve_norm_sq_eq_quadForm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    1 + ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w.ofLp‖ ^ 2 =
      1 + RCLike.re (star θ ⬝ᵥ (quadCoeffMatEve H_ai h_ie_hat w *ᵥ θ)) +
        2 * RCLike.re (star (linearCoeffVecEve H_ai h_ie_hat h_ae_hat w) ⬝ᵥ θ) +
        constCoeffEve h_ae_hat w := by
  have heff : effectiveChannelEve H_ai h_ie_hat h_ae_hat θ =
      fun j : Fin N ↦ (∑ l : Fin N_ris, h_ie_hat l * θ l * H_ai l j) + h_ae_hat j := by
    ext j; exact effectiveChannelEve_apply H_ai h_ie_hat h_ae_hat θ j
  rw [heff]
  exact one_add_channel_norm_sq_eq_quadForm H_ai h_ie_hat h_ae_hat w θ

/-- Representation of `f(\mathbf{w}, \boldsymbol{\theta})` as a ratio of Hermitian quadratic
forms in `\boldsymbol{\theta}`. -/
theorem sinrRatio_eq_quadForm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      (1 + RCLike.re (star θ ⬝ᵥ (quadCoeffMatBob H_ai h_ib_hat w *ᵥ θ)) +
        2 * RCLike.re (star (linearCoeffVecBob H_ai h_ib_hat h_ab_hat w) ⬝ᵥ θ) +
        constCoeffBob h_ab_hat w) /
      (1 + RCLike.re (star θ ⬝ᵥ (quadCoeffMatEve H_ai h_ie_hat w *ᵥ θ)) +
        2 * RCLike.re (star (linearCoeffVecEve H_ai h_ie_hat h_ae_hat w) ⬝ᵥ θ) +
        constCoeffEve h_ae_hat w) := by
  rw [sinrRatio_def, one_add_bob_norm_sq_eq_quadForm, one_add_eve_norm_sq_eq_quadForm]

end QuadraticForm

/-! ### Single-Element Isolation (Eq. (14)) -/

section CoordinateIsolation

variable {N N_ris : ℕ}

/-- Complex linear coefficient `\alpha_{bl} = 2(a_{bl}\sum_{m \ne l} a_{bm}^*\theta_m + b_{bl})`
isolating `\theta_l` in the numerator. -/
noncomputable def coordComplexCoeffBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℂ :=
  let a := quadCoeffVecBob H_ai h_ib_hat w
  let b := linearCoeffVecBob H_ai h_ib_hat h_ab_hat w
  2 * (a l * ∑ m ∈ Finset.univ.erase l, star (a m) * θ m + b l)

theorem coordComplexCoeffBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l =
      2 * (quadCoeffVecBob H_ai h_ib_hat w l *
        (∑ m ∈ Finset.univ.erase l, star (quadCoeffVecBob H_ai h_ib_hat w m) * θ m) +
        linearCoeffVecBob H_ai h_ib_hat h_ab_hat w l) := by
  unfold coordComplexCoeffBob; rfl

/-- Real constant term
`\beta_{bl} = \lvert a_{bl}\rvert^2 + \lvert\sum_{m \ne l} a_{bm}^*\theta_m\rvert^2 +
2\Re(\sum_{m \ne l} b_{bm}^*\theta_m) + c_b + 1`
isolating `\theta_l` in the numerator. -/
noncomputable def coordRealConstBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℝ :=
  let a := quadCoeffVecBob H_ai h_ib_hat w
  let b := linearCoeffVecBob H_ai h_ib_hat h_ab_hat w
  ‖a l‖ ^ 2 + ‖∑ m ∈ Finset.univ.erase l, star (a m) * θ m‖ ^ 2 +
    2 * (∑ m ∈ Finset.univ.erase l, star (b m) * θ m).re +
    constCoeffBob h_ab_hat w + 1

theorem coordRealConstBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l =
      ‖quadCoeffVecBob H_ai h_ib_hat w l‖ ^ 2 +
        ‖∑ m ∈ Finset.univ.erase l, star (quadCoeffVecBob H_ai h_ib_hat w m) * θ m‖ ^ 2 +
        2 * (∑ m ∈ Finset.univ.erase l,
          star (linearCoeffVecBob H_ai h_ib_hat h_ab_hat w m) * θ m).re +
        constCoeffBob h_ab_hat w + 1 := by
  unfold coordRealConstBob; rfl

/-- Complex linear coefficient `\alpha_{el} = 2(a_{el}\sum_{m \ne l} a_{em}^*\theta_m + b_{el})`
isolating `\theta_l` in the denominator. -/
noncomputable def coordComplexCoeffEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℂ :=
  let a := quadCoeffVecEve H_ai h_ie_hat w
  let b := linearCoeffVecEve H_ai h_ie_hat h_ae_hat w
  2 * (a l * ∑ m ∈ Finset.univ.erase l, star (a m) * θ m + b l)

theorem coordComplexCoeffEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l =
      2 * (quadCoeffVecEve H_ai h_ie_hat w l *
        (∑ m ∈ Finset.univ.erase l, star (quadCoeffVecEve H_ai h_ie_hat w m) * θ m) +
        linearCoeffVecEve H_ai h_ie_hat h_ae_hat w l) := by
  unfold coordComplexCoeffEve; rfl

/-- Real constant term
`\beta_{el} = \lvert a_{el}\rvert^2 + \lvert\sum_{m \ne l} a_{em}^*\theta_m\rvert^2 +
2\Re(\sum_{m \ne l} b_{em}^*\theta_m) + c_e + 1`
isolating `\theta_l` in the denominator. -/
noncomputable def coordRealConstEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℝ :=
  let a := quadCoeffVecEve H_ai h_ie_hat w
  let b := linearCoeffVecEve H_ai h_ie_hat h_ae_hat w
  ‖a l‖ ^ 2 + ‖∑ m ∈ Finset.univ.erase l, star (a m) * θ m‖ ^ 2 +
    2 * (∑ m ∈ Finset.univ.erase l, star (b m) * θ m).re +
    constCoeffEve h_ae_hat w + 1

theorem coordRealConstEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l =
      ‖quadCoeffVecEve H_ai h_ie_hat w l‖ ^ 2 +
        ‖∑ m ∈ Finset.univ.erase l, star (quadCoeffVecEve H_ai h_ie_hat w m) * θ m‖ ^ 2 +
        2 * (∑ m ∈ Finset.univ.erase l,
          star (linearCoeffVecEve H_ai h_ie_hat h_ae_hat w m) * θ m).re +
        constCoeffEve h_ae_hat w + 1 := by
  unfold coordRealConstEve; rfl

private theorem star_dot_update (v θ : Fin N_ris → ℂ) (l : Fin N_ris) (θ_l : ℂ) :
    star v ⬝ᵥ Function.update θ l θ_l =
      star (v l) * θ_l + ∑ m ∈ Finset.univ.erase l, star (v m) * θ m := by
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Single-element isolation for the Bob numerator when `\lvert\theta_l\rvert = 1`. -/
theorem one_add_bob_norm_sq_update_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris)
    {θ_l : ℂ} (hθ_l : ‖θ_l‖ = 1) :
    1 + ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat (Function.update θ l θ_l) ⬝ᵥ w.ofLp‖ ^ 2 =
      (star (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l) * θ_l).re +
        coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l := by
  rw [one_add_bob_norm_sq_eq_quadForm, quadCoeffMatBob_def, star_dot_vecMulVec_mulVec,
    star_dot_update, star_dot_update, coordComplexCoeffBob_def, coordRealConstBob_def]
  set a := quadCoeffVecBob H_ai h_ib_hat w
  set b := linearCoeffVecBob H_ai h_ib_hat h_ab_hat w
  set S_a := ∑ m ∈ Finset.univ.erase l, star (a m) * θ m
  set S_b := ∑ m ∈ Finset.univ.erase l, star (b m) * θ m
  have hnorm_prod : ‖star (a l) * θ_l‖ ^ 2 = ‖a l‖ ^ 2 := by
    rw [norm_mul, norm_star, hθ_l, mul_one]
  have hsq_u : RCLike.re ((star (a l) * θ_l + S_a) * star (star (a l) * θ_l + S_a)) =
      ‖star (a l) * θ_l + S_a‖ ^ 2 := re_mul_star_eq_norm_sq _
  rw [hsq_u, norm_sq_add_complex (star (a l) * θ_l) S_a,
    re_mul_star_eq_norm_sq (star (a l) * θ_l), hnorm_prod]
  have hcross : 2 * RCLike.re (star S_a * (star (a l) * θ_l)) +
      2 * RCLike.re (star (b l) * θ_l) =
      (star (2 * (a l * S_a + b l)) * θ_l).re := by
    have hmul : star (2 * (a l * S_a + b l)) * θ_l =
        2 * (star S_a * (star (a l) * θ_l) + star (b l) * θ_l) := by
      simp only [star_add, star_mul', star_ofNat]
      ring
    rw [hmul, Complex.mul_re, Complex.add_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, RCLike.re_eq_complex_re]
    ring
  rw [map_add]
  change 1 + (‖a l‖ ^ 2 + 2 * RCLike.re (star S_a * (star (a l) * θ_l)) + ‖S_a‖ ^ 2) +
      2 * (RCLike.re (star (b l) * θ_l) + RCLike.re S_b) + constCoeffBob h_ab_hat w =
    (star (2 * (a l * S_a + b l)) * θ_l).re +
      (‖a l‖ ^ 2 + ‖S_a‖ ^ 2 + 2 * RCLike.re S_b + constCoeffBob h_ab_hat w + 1)
  linarith [hcross]

/-- Single-element isolation for the Eve denominator when `\lvert\theta_l\rvert = 1`. -/
theorem one_add_eve_norm_sq_update_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris)
    {θ_l : ℂ} (hθ_l : ‖θ_l‖ = 1) :
    1 + ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat (Function.update θ l θ_l) ⬝ᵥ w.ofLp‖ ^ 2 =
      (star (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l) * θ_l).re +
        coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l := by
  have heff : effectiveChannelEve H_ai h_ie_hat h_ae_hat (Function.update θ l θ_l) =
      effectiveChannelBob H_ai h_ie_hat h_ae_hat (Function.update θ l θ_l) := by
    ext j
    rw [effectiveChannelEve_apply, effectiveChannelBob_apply]
  rw [heff]
  exact one_add_bob_norm_sq_update_eq H_ai h_ie_hat h_ae_hat w θ l hθ_l

/-- Single-element isolation of `f(\mathbf{w}, \boldsymbol{\theta})` in `\theta_l`. -/
theorem sinrRatio_update_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris)
    {θ_l : ℂ} (hθ_l : ‖θ_l‖ = 1) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l θ_l) =
      ((star (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l) * θ_l).re +
        coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l) /
      ((star (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l) * θ_l).re +
        coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l) := by
  rw [sinrRatio_def, one_add_bob_norm_sq_update_eq _ _ _ _ _ _ hθ_l,
    one_add_eve_norm_sq_update_eq _ _ _ _ _ _ hθ_l]

/-- Strict positivity margin `1 \le \beta_{bl} - \lVert\alpha_{bl}\rVert` for the Bob
coordinate objective. -/
theorem one_le_coordRealConstBob_sub_norm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    1 ≤ coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l -
      ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖ := by
  rw [coordRealConstBob_def, coordComplexCoeffBob_def, constCoeffBob_def]
  set a := quadCoeffVecBob H_ai h_ib_hat w
  set d := h_ab_hat ⬝ᵥ w.ofLp
  set S_a := ∑ m ∈ Finset.univ.erase l, star (a m) * θ m
  have hSb : ∑ m ∈ Finset.univ.erase l,
      star (linearCoeffVecBob H_ai h_ib_hat h_ab_hat w m) * θ m = star d * S_a := by
    simp only [S_a, linearCoeffVecBob_apply, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hα : 2 * (a l * S_a + linearCoeffVecBob H_ai h_ib_hat h_ab_hat w l) =
      2 * (a l * (S_a + d)) := by
    rw [linearCoeffVecBob_apply]
    ring
  rw [hSb, hα, norm_mul, norm_mul, Complex.norm_ofNat]
  have hsd : ‖S_a + d‖ ^ 2 = ‖S_a‖ ^ 2 + 2 * (star d * S_a).re + ‖d‖ ^ 2 := by
    rw [norm_sq_add_complex S_a d, re_mul_star_eq_norm_sq S_a]
    rfl
  have hsq : 0 ≤ (‖a l‖ - ‖S_a + d‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Strict positivity margin `1 \le \beta_{el} - \lVert\alpha_{el}\rVert` for the Eve
coordinate denominator. -/
theorem one_le_coordRealConstEve_sub_norm (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    1 ≤ coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l -
      ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖ :=
  one_le_coordRealConstBob_sub_norm H_ai h_ie_hat h_ae_hat w θ l

end CoordinateIsolation

/-! ### Trigonometric Objective, Derivative & Critical-Point Optimality (Eqs. (15)–(20)) -/

section TrigonometricOpt

variable {N N_ris : ℕ}

/-- Trigonometric coordinate objective
`g(\phi) = \frac{r_b\cos(\phi - \phi_b) + \beta_b}{r_e\cos(\phi - \phi_e) + \beta_e}`. -/
noncomputable def phaseTrigRatio (r_b β_b φ_b r_e β_e φ_e φ : ℝ) : ℝ :=
  (r_b * Real.cos (φ - φ_b) + β_b) / (r_e * Real.cos (φ - φ_e) + β_e)

theorem phaseTrigRatio_def (r_b β_b φ_b r_e β_e φ_e φ : ℝ) :
    phaseTrigRatio r_b β_b φ_b r_e β_e φ_e φ =
      (r_b * Real.cos (φ - φ_b) + β_b) / (r_e * Real.cos (φ - φ_e) + β_e) := by
  unfold phaseTrigRatio; rfl

private theorem star_mul_exp_I_re (α : ℂ) (φ : ℝ) :
    (star α * Complex.exp (Complex.I * ↑φ)).re = ‖α‖ * Real.cos (φ - Complex.arg α) := by
  have hpolar : α = ↑‖α‖ * Complex.exp (Complex.I * ↑(Complex.arg α)) := by
    rw [mul_comm (Complex.I : ℂ), Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [hpolar]
  have hstar : star (↑‖α‖ * Complex.exp (Complex.I * ↑(Complex.arg α))) =
      ↑‖α‖ * Complex.exp (-(Complex.I * ↑(Complex.arg α))) := by
    rw [star_mul']
    change starRingEnd ℂ (↑‖α‖) * starRingEnd ℂ (Complex.exp (Complex.I * ↑(Complex.arg α))) = _
    rw [← Complex.exp_conj]
    simp
  rw [hstar, mul_assoc, ← Complex.exp_add]
  have harg : -(Complex.I * ↑(Complex.arg α)) + Complex.I * ↑φ =
      ↑(φ - Complex.arg α) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_one, add_zero]

/-- Polar parameterization of
`f(\mathbf{w}, \mathrm{update}\ \boldsymbol{\theta}\ l\ e^{j\phi})` as `g(\phi)`. -/
theorem sinrRatio_update_exp_eq_phaseTrigRatio (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) (φ : ℝ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ l (Complex.exp (Complex.I * ↑φ))) =
      phaseTrigRatio
        ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
        (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
        (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l))
        ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
        (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l)
        (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l)) φ := by
  rw [sinrRatio_update_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l
      (Complex.norm_exp_I_mul_ofReal φ),
    phaseTrigRatio_def, star_mul_exp_I_re, star_mul_exp_I_re]

/-- Quadrature vector
`(r_b\beta_e\cos\phi_b - r_e\beta_b\cos\phi_e,\ -r_b\beta_e\sin\phi_b + r_e\beta_b\sin\phi_e)`
combining the two sine terms in `g'(\phi)`. -/
noncomputable def quadratureVec (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℂ :=
  ⟨r_b * β_e * Real.cos φ_b - r_e * β_b * Real.cos φ_e,
   -r_b * β_e * Real.sin φ_b + r_e * β_b * Real.sin φ_e⟩

theorem quadratureVec_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    quadratureVec r_b β_b φ_b r_e β_e φ_e =
      ⟨r_b * β_e * Real.cos φ_b - r_e * β_b * Real.cos φ_e,
       -r_b * β_e * Real.sin φ_b + r_e * β_b * Real.sin φ_e⟩ := by
  unfold quadratureVec; rfl

/-- Quadrature amplitude
`r_l = \sqrt{r_b^2\beta_e^2 + r_e^2\beta_b^2 - 2 r_b r_e \beta_b \beta_e \cos(\phi_e - \phi_b)}`
(Section III.B, following Eq. (16)). -/
noncomputable def quadratureAmplitude (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.sqrt (r_b ^ 2 * β_e ^ 2 + r_e ^ 2 * β_b ^ 2 -
    2 * r_b * r_e * β_b * β_e * Real.cos (φ_e - φ_b))

theorem quadratureAmplitude_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    quadratureAmplitude r_b β_b φ_b r_e β_e φ_e =
      Real.sqrt (r_b ^ 2 * β_e ^ 2 + r_e ^ 2 * β_b ^ 2 -
        2 * r_b * r_e * β_b * β_e * Real.cos (φ_e - φ_b)) := by
  unfold quadratureAmplitude; rfl

/-- Quadrature phase angle `\varphi_l = \arg(q)` of the quadrature vector (Section III.B,
following Eq. (16)). -/
noncomputable def quadraturePhase (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Complex.arg (quadratureVec r_b β_b φ_b r_e β_e φ_e)

theorem quadraturePhase_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    quadraturePhase r_b β_b φ_b r_e β_e φ_e =
      Complex.arg (quadratureVec r_b β_b φ_b r_e β_e φ_e) := by
  unfold quadraturePhase; rfl

private theorem norm_quadratureVec_eq (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    ‖quadratureVec r_b β_b φ_b r_e β_e φ_e‖ = quadratureAmplitude r_b β_b φ_b r_e β_e φ_e := by
  rw [Complex.norm_def, quadratureAmplitude_def, quadratureVec_def, Complex.normSq_apply]
  congr 1
  have hcos : Real.cos (φ_e - φ_b) =
      Real.cos φ_e * Real.cos φ_b + Real.sin φ_e * Real.sin φ_b :=
    Real.cos_sub φ_e φ_b
  have hscb : Real.sin φ_b ^ 2 + Real.cos φ_b ^ 2 = 1 := Real.sin_sq_add_cos_sq φ_b
  have hsce : Real.sin φ_e ^ 2 + Real.cos φ_e ^ 2 = 1 := Real.sin_sq_add_cos_sq φ_e
  rw [hcos]
  linear_combination r_b ^ 2 * β_e ^ 2 * hscb + r_e ^ 2 * β_b ^ 2 * hsce

private theorem quadrature_sin_identity (r_b β_b φ_b r_e β_e φ_e φ : ℝ) :
    r_b * β_e * Real.sin (φ - φ_b) - r_e * β_b * Real.sin (φ - φ_e) =
      quadratureAmplitude r_b β_b φ_b r_e β_e φ_e *
        Real.sin (φ + quadraturePhase r_b β_b φ_b r_e β_e φ_e) := by
  set q := quadratureVec r_b β_b φ_b r_e β_e φ_e
  have hpolar : q = ↑‖q‖ * Complex.exp (↑(Complex.arg q) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I q).symm
  have hre : q.re = ‖q‖ * Real.cos (Complex.arg q) := by
    conv_lhs => rw [hpolar]
    rw [Complex.exp_mul_I]
    simp
  have him : q.im = ‖q‖ * Real.sin (Complex.arg q) := by
    conv_lhs => rw [hpolar]
    rw [Complex.exp_mul_I]
    simp
  have h1 : q.re * Real.sin φ + q.im * Real.cos φ =
      ‖q‖ * (Real.sin φ * Real.cos (Complex.arg q) + Real.cos φ * Real.sin (Complex.arg q)) := by
    rw [hre, him]
    ring
  rw [← norm_quadratureVec_eq, quadraturePhase_def, Real.sin_add]
  dsimp only [q] at h1
  rw [← h1, quadratureVec_def, Real.sin_sub, Real.sin_sub]
  dsimp only
  ring

private theorem denom_pos_of_abs_lt {r_e β_e φ_e : ℝ} (hre : |r_e| < β_e) (φ : ℝ) :
    0 < r_e * Real.cos (φ - φ_e) + β_e := by
  have habs : |r_e * Real.cos (φ - φ_e)| ≤ |r_e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp habs).1]

/-- Exact derivative `g'(\phi)` in quadrature form
(Eqs. (16) & (17)). -/
theorem hasDerivAt_phaseTrigRatio {r_b β_b φ_b r_e β_e φ_e : ℝ}
    (hre : |r_e| < β_e) (φ : ℝ) :
    HasDerivAt (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e)
      ((r_b * r_e * Real.sin (φ_b - φ_e) -
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e *
          Real.sin (φ + quadraturePhase r_b β_b φ_b r_e β_e φ_e)) /
        (r_e * Real.cos (φ - φ_e) + β_e) ^ 2) φ := by
  have hnum : HasDerivAt (fun x ↦ r_b * Real.cos (x - φ_b) + β_b)
      (-r_b * Real.sin (φ - φ_b)) φ := by
    have h1 := ((Real.hasDerivAt_cos (φ - φ_b)).comp φ
      ((hasDerivAt_id φ).sub_const φ_b)).const_mul r_b |>.add_const β_b
    convert h1 using 1
    · ext x; simp
    · ring
  have hden : HasDerivAt (fun x ↦ r_e * Real.cos (x - φ_e) + β_e)
      (-r_e * Real.sin (φ - φ_e)) φ := by
    have h1 := ((Real.hasDerivAt_cos (φ - φ_e)).comp φ
      ((hasDerivAt_id φ).sub_const φ_e)).const_mul r_e |>.add_const β_e
    convert h1 using 1
    · ext x; simp
    · ring
  have hquot := hnum.div hden (denom_pos_of_abs_lt hre φ).ne'
  have heq_fn : phaseTrigRatio r_b β_b φ_b r_e β_e φ_e =
      (fun x ↦ r_b * Real.cos (x - φ_b) + β_b) /
        (fun x ↦ r_e * Real.cos (x - φ_e) + β_e) := by
    ext x; rfl
  rw [heq_fn]
  convert hquot using 1
  have hsin : Real.sin (φ_b - φ_e) =
      Real.sin (φ - φ_e) * Real.cos (φ - φ_b) - Real.cos (φ - φ_e) * Real.sin (φ - φ_b) := by
    have heq : φ_b - φ_e = (φ - φ_e) - (φ - φ_b) := by ring
    rw [heq, Real.sin_sub]
  rw [← quadrature_sin_identity, hsin]
  ring

/-- The critical-point feasibility condition `\lvert r_b r_e \sin(\phi_b - \phi_e)\rvert \le r_l`
holds unconditionally whenever `\lvert r_b\rvert < \beta_b`. -/
theorem abs_cross_sin_le_amplitude {r_b β_b φ_b r_e β_e φ_e : ℝ}
    (hrb : |r_b| < β_b) :
    |r_b * r_e * Real.sin (φ_b - φ_e)| ≤ quadratureAmplitude r_b β_b φ_b r_e β_e φ_e := by
  rw [quadratureAmplitude_def]
  have hcos : Real.cos (φ_e - φ_b) = Real.cos (φ_b - φ_e) := by
    rw [← Real.cos_neg, neg_sub]
  have hsc : Real.sin (φ_b - φ_e) ^ 2 + Real.cos (φ_b - φ_e) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hβb : 0 ≤ β_b ^ 2 - r_b ^ 2 := by
    nlinarith [abs_nonneg r_b, le_abs_self r_b, neg_le_abs r_b]
  have hsq_le : (r_b * r_e * Real.sin (φ_b - φ_e)) ^ 2 ≤
      r_b ^ 2 * β_e ^ 2 + r_e ^ 2 * β_b ^ 2 -
        2 * r_b * r_e * β_b * β_e * Real.cos (φ_e - φ_b) := by
    rw [hcos]
    have h1 : 0 ≤ (r_b * β_e - r_e * β_b * Real.cos (φ_b - φ_e)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ r_e ^ 2 * (β_b ^ 2 - r_b ^ 2) * Real.sin (φ_b - φ_e) ^ 2 := by positivity
    linear_combination h1 + h2 + r_e ^ 2 * β_b ^ 2 * hsc
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- First stationary angle
`\phi_{l_1} = \arcsin\!\left(\frac{r_b r_e}{r_l}\sin(\phi_b - \phi_e)\right) - \varphi_l`. -/
noncomputable def critPhaseAngleOne (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
    quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
    quadraturePhase r_b β_b φ_b r_e β_e φ_e

theorem critPhaseAngleOne_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e =
      Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
        quadraturePhase r_b β_b φ_b r_e β_e φ_e := by
  unfold critPhaseAngleOne; rfl

/-- Second stationary angle
`\phi_{l_2} = \pi - \arcsin\!\left(\frac{r_b r_e}{r_l}\sin(\phi_b - \phi_e)\right) - \varphi_l`. -/
noncomputable def critPhaseAngleTwo (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.pi - Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
    quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
    quadraturePhase r_b β_b φ_b r_e β_e φ_e

theorem critPhaseAngleTwo_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e =
      Real.pi - Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
        quadraturePhase r_b β_b φ_b r_e β_e φ_e := by
  unfold critPhaseAngleTwo; rfl

/-- Optimal phase angle maximizing `g(\phi)` over `\{0, \phi_{l_1}, \phi_{l_2}\}`. -/
noncomputable def optimalTrigAngle (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  let g := phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
  let φ₁ := critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e
  let φ₂ := critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e
  if g 0 ≥ max (g φ₁) (g φ₂) then 0
  else if g φ₁ ≥ g φ₂ then φ₁
  else φ₂

theorem optimalTrigAngle_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    optimalTrigAngle r_b β_b φ_b r_e β_e φ_e =
      let g := phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
      let φ₁ := critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e
      let φ₂ := critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e
      if g 0 ≥ max (g φ₁) (g φ₂) then 0
      else if g φ₁ ≥ g φ₂ then φ₁
      else φ₂ := by
  unfold optimalTrigAngle; rfl

private theorem phaseTrigRatio_optimalTrigAngle (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (optimalTrigAngle r_b β_b φ_b r_e β_e φ_e) =
      max (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e 0)
        (max (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e))
          (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
            (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e))) := by
  rw [optimalTrigAngle_def]
  dsimp only
  split_ifs with h1 h2
  · exact (max_eq_left h1).symm
  · have hmax :
        max (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e))
          (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e)) =
        phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e) :=
      max_eq_left h2
    rw [hmax]
    exact (max_eq_right (le_of_not_ge (hmax ▸ h1))).symm
  · have hmax :
        max (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e))
          (phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e)) =
        phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e) :=
      max_eq_right (le_of_not_ge h2)
    rw [hmax]
    exact (max_eq_right (le_of_not_ge (hmax ▸ h1))).symm

private theorem phaseTrigRatio_periodic_int (r_b β_b φ_b r_e β_e φ_e φ : ℝ) (k : ℤ) :
    phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (φ + (k : ℝ) * (2 * Real.pi)) =
      phaseTrigRatio r_b β_b φ_b r_e β_e φ_e φ := by
  simp only [phaseTrigRatio_def]
  have h1 : φ + (k : ℝ) * (2 * Real.pi) - φ_b =
      (φ - φ_b) + (k : ℝ) * (2 * Real.pi) := by ring
  have h2 : φ + (k : ℝ) * (2 * Real.pi) - φ_e =
      (φ - φ_e) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h1, h2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private theorem phaseTrigRatio_two_pi (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (2 * Real.pi) =
      phaseTrigRatio r_b β_b φ_b r_e β_e φ_e 0 := by
  simpa using phaseTrigRatio_periodic_int r_b β_b φ_b r_e β_e φ_e 0 1

/-- Global optimality of `optimalTrigAngle` over all `\phi \in \mathbb{R}`. -/
theorem phaseTrigRatio_le_optimalTrigAngle {r_b β_b φ_b r_e β_e φ_e : ℝ}
    (hrb : |r_b| < β_b) (hre : |r_e| < β_e) (φ : ℝ) :
    phaseTrigRatio r_b β_b φ_b r_e β_e φ_e φ ≤
      phaseTrigRatio r_b β_b φ_b r_e β_e φ_e (optimalTrigAngle r_b β_b φ_b r_e β_e φ_e) := by
  rw [phaseTrigRatio_optimalTrigAngle]
  set g := phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
  set r_l := quadratureAmplitude r_b β_b φ_b r_e β_e φ_e
  set φ_l := quadraturePhase r_b β_b φ_b r_e β_e φ_e
  set M := max (g 0) (max (g (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e))
    (g (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e)))
  by_cases hrl : r_l = 0
  · have hq0 : quadratureVec r_b β_b φ_b r_e β_e φ_e = 0 := by
      rw [← norm_eq_zero, norm_quadratureVec_eq]
      exact hrl
    have hqre : r_b * β_e * Real.cos φ_b = r_e * β_b * Real.cos φ_e := by
      have h := congr_arg Complex.re hq0
      simp only [quadratureVec_def, Complex.zero_re] at h
      linarith
    have hqim : r_b * β_e * Real.sin φ_b = r_e * β_b * Real.sin φ_e := by
      have h := congr_arg Complex.im hq0
      simp only [quadratureVec_def, Complex.zero_im] at h
      linarith
    have hβe : 0 < β_e := lt_of_le_of_lt (abs_nonneg r_e) hre
    have hcross_sin : r_b * Real.cos φ_b * (r_e * Real.sin φ_e) =
        r_b * Real.sin φ_b * (r_e * Real.cos φ_e) := by
      apply mul_left_cancel₀ hβe.ne'
      calc β_e * (r_b * Real.cos φ_b * (r_e * Real.sin φ_e))
          = (r_b * β_e * Real.cos φ_b) * (r_e * Real.sin φ_e) := by ring
        _ = (r_e * β_b * Real.cos φ_e) * (r_e * Real.sin φ_e) := by rw [hqre]
        _ = (r_e * β_b * Real.sin φ_e) * (r_e * Real.cos φ_e) := by ring
        _ = (r_b * β_e * Real.sin φ_b) * (r_e * Real.cos φ_e) := by rw [hqim]
        _ = β_e * (r_b * Real.sin φ_b * (r_e * Real.cos φ_e)) := by ring
    have hconst : ∀ x : ℝ, g x = g 0 := fun x ↦ by
      dsimp only [g]
      simp only [phaseTrigRatio_def, zero_sub, Real.cos_neg]
      have hd1 : 0 < r_e * Real.cos (x - φ_e) + β_e := denom_pos_of_abs_lt hre x
      have hd0 : 0 < r_e * Real.cos (0 - φ_e) + β_e := denom_pos_of_abs_lt hre 0
      simp only [zero_sub, Real.cos_neg] at hd0
      rw [div_eq_div_iff hd1.ne' hd0.ne', Real.cos_sub, Real.cos_sub]
      linear_combination (Real.cos x - 1) * hqre + Real.sin x * hqim - Real.sin x * hcross_sin
    rw [hconst φ]
    exact le_max_left _ _
  · have hrl_pos : 0 < r_l := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrl)
    have hcont : Continuous g :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_phaseTrigRatio hre x).continuousAt
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨φ_star, hmem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
    have hle_star : g φ ≤ g φ_star := by
      set k : ℤ := ⌊φ / (2 * Real.pi)⌋
      set φ_red : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hred_mem : φ_red ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        constructor
        · have hfl : (k : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
          have hmul : (k : ℝ) * (2 * Real.pi) ≤ φ := (le_div_iff₀ h2pi_pos).mp hfl
          linarith
        · have hfl : φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hmul : φ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hfl
          linarith
      have hper : g φ = g φ_red := by
        have hsum : φ = φ_red + (k : ℝ) * (2 * Real.pi) := by dsimp [φ_red]; ring
        conv_lhs => rw [hsum]
        exact phaseTrigRatio_periodic_int r_b β_b φ_b r_e β_e φ_e φ_red k
      rw [hper]
      exact hmax hred_mem
    have hstar_le : g φ_star ≤ M := by
      rcases eq_or_lt_of_le hmem.1 with h0 | h0_lt
      · rw [← h0]
        exact le_max_left _ _
      · rcases eq_or_lt_of_le hmem.2 with h2pi | h2pi_lt
        · rw [h2pi]
          dsimp only [g]
          rw [phaseTrigRatio_two_pi]
          exact le_max_left _ _
        · have hloc : IsLocalMax g φ_star := by
            rw [IsLocalMax, IsMaxFilter, Filter.eventually_iff_exists_mem]
            exact ⟨Set.Ioo 0 (2 * Real.pi), Ioo_mem_nhds h0_lt h2pi_lt,
              fun x hx ↦ hmax (Set.Ioo_subset_Icc_self hx)⟩
          have hderiv0 := hloc.hasDerivAt_eq_zero (hasDerivAt_phaseTrigRatio hre φ_star)
          have hden_ne : (r_e * Real.cos (φ_star - φ_e) + β_e) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (denom_pos_of_abs_lt hre φ_star).ne'
          have hnum0 : r_b * r_e * Real.sin (φ_b - φ_e) - r_l * Real.sin (φ_star + φ_l) = 0 :=
            (div_eq_zero_iff.mp hderiv0).resolve_right hden_ne
          set s : ℝ := (r_b * r_e * Real.sin (φ_b - φ_e)) / r_l
          have hs_abs : |s| ≤ 1 := by
            rw [abs_div, abs_of_pos hrl_pos, div_le_one hrl_pos]
            exact abs_cross_sin_le_amplitude hrb
          have hsin_eq : Real.sin (Real.arcsin s) = Real.sin (φ_star + φ_l) := by
            rw [Real.sin_arcsin (abs_le.mp hs_abs).1 (abs_le.mp hs_abs).2]
            dsimp [s]
            rw [div_eq_iff hrl_pos.ne']
            linarith
          rcases Real.sin_eq_sin_iff.mp hsin_eq with ⟨k, hk1 | hk2⟩
          · have hφ1 : φ_star = critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e +
                (k : ℝ) * (2 * Real.pi) := by
              rw [critPhaseAngleOne_def]
              change φ_star = Real.arcsin s - φ_l + (k : ℝ) * (2 * Real.pi)
              linarith
            have hg1 : g φ_star = g (critPhaseAngleOne r_b β_b φ_b r_e β_e φ_e) := by
              rw [hφ1]
              exact phaseTrigRatio_periodic_int r_b β_b φ_b r_e β_e φ_e _ k
            rw [hg1]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          · have hφ2 : φ_star = critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e +
                (k : ℝ) * (2 * Real.pi) := by
              rw [critPhaseAngleTwo_def]
              change φ_star = Real.pi - Real.arcsin s - φ_l + (k : ℝ) * (2 * Real.pi)
              linarith
            have hg2 : g φ_star = g (critPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e) := by
              rw [hφ2]
              exact phaseTrigRatio_periodic_int r_b β_b φ_b r_e β_e φ_e _ k
            rw [hg2]
            exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans hle_star hstar_le

/-- Closed-form optimal phase angle `\phi_{l,\mathrm{opt}}` for RIS element `l`. -/
noncomputable def optimalPhaseAngle (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℝ :=
  optimalTrigAngle
    ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
    (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
    (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l))
    ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
    (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l)
    (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l))

theorem optimalPhaseAngle_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    optimalPhaseAngle H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l =
      optimalTrigAngle
        ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
        (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
        (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l))
        ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
        (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l)
        (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l)) := by
  unfold optimalPhaseAngle; rfl

/-- Closed-form optimal RIS phase shift `\theta_{l,\mathrm{opt}} = \exp(j\phi_{l,\mathrm{opt}})`. -/
noncomputable def optimalPhaseShift (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℂ :=
  Complex.exp (Complex.I * ↑(optimalPhaseAngle H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l))

theorem optimalPhaseShift_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l =
      Complex.exp (Complex.I *
        ↑(optimalPhaseAngle H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l)) := by
  unfold optimalPhaseShift; rfl

/-- Unit-modulus feasibility `\lvert\theta_{l,\mathrm{opt}}\rvert = 1`. -/
theorem optimalPhaseShift_norm_eq_one (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    ‖optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Updating coordinate `l` of a feasible phase vector
`\boldsymbol{\theta} \in \mathcal{S}_\theta` with `\theta_{l,\mathrm{opt}}` preserves
feasibility. -/
theorem update_optimalPhaseShift_mem_feasiblePhaseShifts
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ : Fin N_ris → ℂ}
    (hθ : θ ∈ feasiblePhaseShifts N_ris) (l : Fin N_ris) :
    Function.update θ l (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l) ∈
      feasiblePhaseShifts N_ris := by
  rw [mem_feasiblePhaseShifts_iff]
  intro m
  by_cases hm : m = l
  · subst hm
    rw [Function.update_self]
    exact optimalPhaseShift_norm_eq_one _ _ _ _ _ _ _ _
  · rw [Function.update_of_ne hm]
    exact (mem_feasiblePhaseShifts_iff.mp hθ) m

/-- Global coordinate-wise optimality of `\theta_{l,\mathrm{opt}}` for the secrecy SINR ratio
`f(\mathbf{w}, \boldsymbol{\theta})` over all unit-modulus `\theta_l`
(Eqs. (14)–(19)). -/
theorem sinrRatio_update_le_optimalPhaseShift (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris)
    {θ_l : ℂ} (hθ_l : ‖θ_l‖ = 1) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l θ_l) ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ l
          (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l)) := by
  have hexp : θ_l = Complex.exp (Complex.I * ↑(Complex.arg θ_l)) := by
    have h := Complex.norm_mul_exp_arg_mul_I θ_l
    rw [hθ_l, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  rw [hexp, optimalPhaseShift_def, sinrRatio_update_exp_eq_phaseTrigRatio,
    sinrRatio_update_exp_eq_phaseTrigRatio]
  have hmb : |‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖| <
      coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l := by
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [one_le_coordRealConstBob_sub_norm H_ai h_ib_hat h_ab_hat w θ l]
  have hme : |‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖| <
      coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l := by
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [one_le_coordRealConstEve_sub_norm H_ai h_ie_hat h_ae_hat w θ l]
  exact phaseTrigRatio_le_optimalTrigAngle hmb hme (Complex.arg θ_l)

/-- Global coordinate-wise optimality of `\theta_{l,\mathrm{opt}}` for the achievable secrecy
rate `R_s(\mathbf{w}, \boldsymbol{\theta})` over all unit-modulus `\theta_l`. -/
theorem achievableSecrecyRate_update_le_optimalPhaseShift
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris)
    {θ_l : ℂ} (hθ_l : ‖θ_l‖ = 1) :
    achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ l θ_l) ≤
      achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ l
          (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l)) :=
  (achievableSecrecyRate_le_iff _ _ _ _ _ _ _ _ _).mpr
    (sinrRatio_update_le_optimalPhaseShift _ _ _ _ _ _ _ _ hθ_l)

/-- First-order coordinate-wise stationarity on the unit circle: if
`\boldsymbol{\theta}_\ast \in \mathcal{S}_\theta` maximizes coordinate `l` of
`f(\mathbf{w}, \cdot)` over all unit-modulus `\theta_l`, then the angular derivative of
`\phi \mapsto f(\mathbf{w}, \mathrm{update}\ \boldsymbol{\theta}_\ast\ l\ e^{j\phi})` vanishes at
`\phi_\ast = \arg(\theta_{\ast,l})`. -/
theorem deriv_sinrRatio_update_exp_eq_zero_of_coord_max
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) {θ_star : Fin N_ris → ℂ}
    (hθ_star : θ_star ∈ feasiblePhaseShifts N_ris) (l : Fin N_ris)
    (hmax : ∀ θ_l : ℂ, ‖θ_l‖ = 1 →
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w (Function.update θ_star l θ_l) ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ_star) :
    HasDerivAt
      (fun φ : ℝ ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ_star l (Complex.exp (Complex.I * ↑φ))))
      0 (Complex.arg (θ_star l)) := by
  have hnorm : ‖θ_star l‖ = 1 := (mem_feasiblePhaseShifts_iff.mp hθ_star) l
  have hexp_star : Complex.exp (Complex.I * ↑(Complex.arg (θ_star l))) = θ_star l := by
    have h := Complex.norm_mul_exp_arg_mul_I (θ_star l)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hupd_star :
      Function.update θ_star l (Complex.exp (Complex.I * ↑(Complex.arg (θ_star l)))) = θ_star := by
    rw [hexp_star, Function.update_eq_self]
  let g := phaseTrigRatio
    ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ_star l‖
    (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ_star l)
    (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ_star l))
    ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ_star l‖
    (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ_star l)
    (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ_star l))
  have heq_fn :
      (fun φ : ℝ ↦ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ_star l (Complex.exp (Complex.I * ↑φ)))) = g := by
    ext φ
    exact sinrRatio_update_exp_eq_phaseTrigRatio
      H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ_star l φ
  have hloc : IsLocalMax g (Complex.arg (θ_star l)) := by
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    dsimp only [g]
    rw [← sinrRatio_update_exp_eq_phaseTrigRatio, ← sinrRatio_update_exp_eq_phaseTrigRatio,
      hupd_star]
    exact hmax _ (Complex.norm_exp_I_mul_ofReal φ)
  have hme : |‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ_star l‖| <
      coordRealConstEve H_ai h_ie_hat h_ae_hat w θ_star l := by
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [one_le_coordRealConstEve_sub_norm H_ai h_ie_hat h_ae_hat w θ_star l]
  have hderiv := hasDerivAt_phaseTrigRatio
    (r_b := ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ_star l‖)
    (β_b := coordRealConstBob H_ai h_ib_hat h_ab_hat w θ_star l)
    (φ_b := Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ_star l))
    (φ_e := Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ_star l))
    hme (Complex.arg (θ_star l))
  have hd0 := hloc.hasDerivAt_eq_zero hderiv
  rw [hd0] at hderiv
  rwa [heq_fn]

end TrigonometricOpt

/-! ### Principal-`\arctan` Discrepancy and Counterexample (Section III.B, line 490) -/

section LiteralArctanCounterexample

variable {N N_ris : ℕ}

/-- Literal principal-`\arctan` formula for `\varphi_l` written on line 490 of
`Draft_Vaibhav_v5.tex`:
`\varphi_l = \arctan[(-r_b\beta_e\sin\phi_b + r_e\beta_b\sin\phi_e) /
(r_b\beta_e\cos\phi_b - r_e\beta_b\cos\phi_e)]`. -/
noncomputable def literalArctanQuadraturePhase (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.arctan
    ((-r_b * β_e * Real.sin φ_b + r_e * β_b * Real.sin φ_e) /
      (r_b * β_e * Real.cos φ_b - r_e * β_b * Real.cos φ_e))

theorem literalArctanQuadraturePhase_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e =
      Real.arctan
        ((-r_b * β_e * Real.sin φ_b + r_e * β_b * Real.sin φ_e) /
          (r_b * β_e * Real.cos φ_b - r_e * β_b * Real.cos φ_e)) := by
  unfold literalArctanQuadraturePhase; rfl

/-- First candidate angle `\phi_{l_1}` evaluated with the literal principal
`\arctan` quadrature phase. -/
noncomputable def literalCritPhaseAngleOne (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
    quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
    literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e

theorem literalCritPhaseAngleOne_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    literalCritPhaseAngleOne r_b β_b φ_b r_e β_e φ_e =
      Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
        literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e := by
  unfold literalCritPhaseAngleOne; rfl

/-- Second candidate angle `\phi_{l_2}` evaluated with the literal principal
`\arctan` quadrature phase. -/
noncomputable def literalCritPhaseAngleTwo (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  Real.pi - Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
    quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
    literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e

theorem literalCritPhaseAngleTwo_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    literalCritPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e =
      Real.pi - Real.arcsin ((r_b * r_e * Real.sin (φ_b - φ_e)) /
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e) -
        literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e := by
  unfold literalCritPhaseAngleTwo; rfl

/-- Candidate phase angle maximizing `g(\phi)` over `\{0, \phi_{l_1}, \phi_{l_2}\}` evaluated
with the literal principal `\arctan` quadrature phase. -/
noncomputable def literalOptimalTrigAngle (r_b β_b φ_b r_e β_e φ_e : ℝ) : ℝ :=
  let g := phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
  let φ₁ := literalCritPhaseAngleOne r_b β_b φ_b r_e β_e φ_e
  let φ₂ := literalCritPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e
  if g 0 ≥ max (g φ₁) (g φ₂) then 0
  else if g φ₁ ≥ g φ₂ then φ₁
  else φ₂

theorem literalOptimalTrigAngle_def (r_b β_b φ_b r_e β_e φ_e : ℝ) :
    literalOptimalTrigAngle r_b β_b φ_b r_e β_e φ_e =
      let g := phaseTrigRatio r_b β_b φ_b r_e β_e φ_e
      let φ₁ := literalCritPhaseAngleOne r_b β_b φ_b r_e β_e φ_e
      let φ₂ := literalCritPhaseAngleTwo r_b β_b φ_b r_e β_e φ_e
      if g 0 ≥ max (g φ₁) (g φ₂) then 0
      else if g φ₁ ≥ g φ₂ then φ₁
      else φ₂ := by
  unfold literalOptimalTrigAngle; rfl

/-- Literal RIS phase-shift update `\theta_{l,\mathrm{opt}} = \exp(j\phi_{l,\mathrm{opt}})`
evaluated with the principal `\arctan` formula from line 490. -/
noncomputable def literalOptimalPhaseShift (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) : ℂ :=
  Complex.exp (Complex.I * ↑(literalOptimalTrigAngle
    ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
    (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
    (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l))
    ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
    (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l)
    (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l))))

theorem literalOptimalPhaseShift_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) (l : Fin N_ris) :
    literalOptimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l =
      Complex.exp (Complex.I * ↑(literalOptimalTrigAngle
        ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
        (coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l)
        (Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l))
        ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
        (coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l)
        (Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l)))) := by
  unfold literalOptimalPhaseShift; rfl

private noncomputable def ceHai : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]

private noncomputable def ceHib : Fin 1 → ℂ := ![1]

private noncomputable def ceHie : Fin 1 → ℂ := ![1]

private noncomputable def ceHab : Fin 2 → ℂ := ![-1, 0]

private noncomputable def ceHae : Fin 2 → ℂ := ![Complex.I, 0]

private noncomputable def ceW : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable def ceTheta : Fin 1 → ℂ := ![1]

private lemma ceW_mem : ceW ∈ feasibleBeamformers 2 1 := by
  rw [mem_feasibleBeamformers_iff, EuclideanSpace.norm_sq_eq]
  simp [ceW, Fin.sum_univ_two]

private lemma ceTheta_mem : ceTheta ∈ feasiblePhaseShifts 1 := by
  rw [mem_feasiblePhaseShifts_iff]
  intro l
  fin_cases l
  simp [ceTheta]

private lemma ce_coordComplexCoeffBob :
    coordComplexCoeffBob ceHai ceHib ceHab ceW ceTheta 0 = -2 := by
  rw [coordComplexCoeffBob_def]
  simp [ceHai, ceHib, ceHab, ceW, ceTheta, linearCoeffVecBob_apply, quadCoeffVecBob_apply,
    dotProduct, Fin.sum_univ_two]

private lemma ce_coordRealConstBob :
    coordRealConstBob ceHai ceHib ceHab ceW ceTheta 0 = 3 := by
  rw [coordRealConstBob_def, constCoeffBob_def]
  simp [ceHai, ceHib, ceHab, ceW, ceTheta, quadCoeffVecBob_apply, dotProduct, Fin.sum_univ_two]
  norm_num

private lemma ce_coordComplexCoeffEve :
    coordComplexCoeffEve ceHai ceHie ceHae ceW ceTheta 0 = 2 * Complex.I := by
  rw [coordComplexCoeffEve_def]
  simp [ceHai, ceHie, ceHae, ceW, ceTheta, linearCoeffVecEve_apply, quadCoeffVecEve_apply,
    dotProduct, Fin.sum_univ_two]

private lemma ce_coordRealConstEve :
    coordRealConstEve ceHai ceHie ceHae ceW ceTheta 0 = 3 := by
  rw [coordRealConstEve_def, constCoeffEve_def]
  simp [ceHai, ceHie, ceHae, ceW, ceTheta, quadCoeffVecEve_apply, dotProduct, Fin.sum_univ_two]
  norm_num

private lemma ce_norm_bob :
    ‖coordComplexCoeffBob ceHai ceHib ceHab ceW ceTheta 0‖ = 2 := by
  rw [ce_coordComplexCoeffBob]
  norm_num

private lemma ce_arg_bob :
    Complex.arg (coordComplexCoeffBob ceHai ceHib ceHab ceW ceTheta 0) = Real.pi := by
  rw [ce_coordComplexCoeffBob]
  have hneg : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [hneg, Complex.arg_ofReal_of_neg (by norm_num)]

private lemma ce_norm_eve :
    ‖coordComplexCoeffEve ceHai ceHie ceHae ceW ceTheta 0‖ = 2 := by
  rw [ce_coordComplexCoeffEve, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]

private lemma ce_arg_eve :
    Complex.arg (coordComplexCoeffEve ceHai ceHie ceHae ceW ceTheta 0) = Real.pi / 2 := by
  rw [ce_coordComplexCoeffEve]
  have hpos : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [hpos, Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]

private lemma ce_quadratureAmplitude :
    quadratureAmplitude 2 3 Real.pi 2 3 (Real.pi / 2) = 6 * Real.sqrt 2 := by
  rw [quadratureAmplitude_def]
  have hsub : Real.pi / 2 - Real.pi = -(Real.pi / 2) := by ring
  rw [hsub, Real.cos_neg, Real.cos_pi_div_two]
  have h72 : (2 : ℝ) ^ 2 * 3 ^ 2 + 2 ^ 2 * 3 ^ 2 - 2 * 2 * 2 * 3 * 3 * 0 = 6 ^ 2 * 2 := by
    norm_num
  rw [h72, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma ce_literalArctan :
    literalArctanQuadraturePhase 2 3 Real.pi 2 3 (Real.pi / 2) = -Real.pi / 4 := by
  rw [literalArctanQuadraturePhase_def]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hdiv : (-2 * 3 * 0 + 2 * 3 * 1) / (2 * 3 * -1 - 2 * 3 * 0) = (-1 : ℝ) := by norm_num
  rw [hdiv, Real.arctan_neg, Real.arctan_one]
  ring

private lemma ce_phaseTrigRatio_zero :
    phaseTrigRatio 2 3 Real.pi 2 3 (Real.pi / 2) 0 = 1 / 3 := by
  rw [phaseTrigRatio_def]
  simp only [zero_sub, Real.cos_neg, Real.cos_pi, Real.cos_pi_div_two]
  norm_num

private lemma ce_cos_three_pi_div_four :
    Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma ce_sin_three_pi_div_four :
    Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma ce_phaseTrigRatio_benchmark :
    phaseTrigRatio 2 3 Real.pi 2 3 (Real.pi / 2) (-3 * Real.pi / 4) =
      (3 + Real.sqrt 2) / (3 - Real.sqrt 2) := by
  rw [phaseTrigRatio_def]
  have hb : -3 * Real.pi / 4 - Real.pi = Real.pi / 4 + (-1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have he : -3 * Real.pi / 4 - Real.pi / 2 = 3 * Real.pi / 4 + (-1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hb, he, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.cos_pi_div_four, ce_cos_three_pi_div_four]
  ring

private lemma ce_arcsin_ratio :
    (2 * 2 * Real.sin (Real.pi - Real.pi / 2)) /
      quadratureAmplitude 2 3 Real.pi 2 3 (Real.pi / 2) = Real.sqrt 2 / 3 := by
  rw [ce_quadratureAmplitude]
  have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [hsub, Real.sin_pi_div_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

private lemma ce_cos_arcsin :
    Real.cos (Real.arcsin (Real.sqrt 2 / 3)) = Real.sqrt 7 / 3 := by
  rw [Real.cos_arcsin]
  have h1 : 1 - (Real.sqrt 2 / 3) ^ 2 = 7 / 3 ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma ce_phaseTrigRatio_critOne :
    phaseTrigRatio 2 3 Real.pi 2 3 (Real.pi / 2)
      (literalCritPhaseAngleOne 2 3 Real.pi 2 3 (Real.pi / 2)) <
        (3 + Real.sqrt 2) / (3 - Real.sqrt 2) := by
  rw [literalCritPhaseAngleOne_def, ce_arcsin_ratio, ce_literalArctan, phaseTrigRatio_def]
  set α := Real.arcsin (Real.sqrt 2 / 3)
  have hsin : Real.sin α = Real.sqrt 2 / 3 := by
    refine Real.sin_arcsin ?_ ?_
    · linarith [div_nonneg (Real.sqrt_nonneg 2) (show (0 : ℝ) ≤ 3 by norm_num)]
    · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith [show Real.sqrt 2 < 3 by nlinarith]
  have hcos : Real.cos α = Real.sqrt 7 / 3 := ce_cos_arcsin
  have hb_ang : α - -Real.pi / 4 - Real.pi = α - 3 * Real.pi / 4 := by ring
  have he_ang : α - -Real.pi / 4 - Real.pi / 2 = α - Real.pi / 4 := by ring
  rw [hb_ang, he_ang, Real.cos_sub, Real.cos_sub, ce_cos_three_pi_div_four,
    ce_sin_three_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_four, hsin, hcos]
  set u := Real.sqrt 2
  set v := Real.sqrt 7
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by norm_num)
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv2 : v ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hu_lt3 : u < 3 := by nlinarith
  have hden1 : 0 < 2 * (v / 3 * (u / 2) + u / 3 * (u / 2)) + 3 := by positivity
  have hden2 : 0 < 3 - u := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith [mul_pos hu_pos hv_pos]

private lemma ce_phaseTrigRatio_critTwo :
    phaseTrigRatio 2 3 Real.pi 2 3 (Real.pi / 2)
      (literalCritPhaseAngleTwo 2 3 Real.pi 2 3 (Real.pi / 2)) <
        (3 + Real.sqrt 2) / (3 - Real.sqrt 2) := by
  rw [literalCritPhaseAngleTwo_def, ce_arcsin_ratio, ce_literalArctan, phaseTrigRatio_def]
  set α := Real.arcsin (Real.sqrt 2 / 3)
  have hsin : Real.sin α = Real.sqrt 2 / 3 := by
    refine Real.sin_arcsin ?_ ?_
    · linarith [div_nonneg (Real.sqrt_nonneg 2) (show (0 : ℝ) ≤ 3 by norm_num)]
    · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith [show Real.sqrt 2 < 3 by nlinarith]
  have hcos : Real.cos α = Real.sqrt 7 / 3 := ce_cos_arcsin
  have hb_ang : Real.pi - α - -Real.pi / 4 - Real.pi = Real.pi / 4 - α := by ring
  have he_ang : Real.pi - α - -Real.pi / 4 - Real.pi / 2 = 3 * Real.pi / 4 - α := by ring
  rw [hb_ang, he_ang, Real.cos_sub, Real.cos_sub, ce_cos_three_pi_div_four,
    ce_sin_three_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_four, hsin, hcos]
  set u := Real.sqrt 2
  set v := Real.sqrt 7
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by norm_num)
  have hu2 : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv2 : v ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hu_lt3 : u < 3 := by nlinarith
  have huv_lt11 : u * v < 11 := by
    have huv_nn : 0 ≤ u * v := by positivity
    nlinarith [sq_nonneg (u * v - 11)]
  have hv3_lt11 : 3 * v < 11 := by nlinarith
  have hden1 : 0 < 2 * (-(u / 2) * (v / 3) + u / 2 * (u / 3)) + 3 := by nlinarith
  have hden2 : 0 < 3 - u := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith [mul_pos hu_pos hv_pos]

/-- Concrete counterexample on genuine MISO-RIS carriers (`N = 2`, `N_{\mathrm{ris}} = 1`, `P = 1`)
showing that defining `\varphi_l` via principal `\arctan` (line 490 of `Draft_Vaibhav_v5.tex`)
fails in the negative-cosine regime `r_b\beta_e\cos\phi_b - r_e\beta_b\cos\phi_e < 0`:
1. the quadrature cosine denominator is strictly negative (`-6 < 0`);
2. the harmonic identity on line 485 fails at `\phi = 0`;
3. the candidate phase shift `literalOptimalPhaseShift` built from Eqs. (18)–(20)
   achieves a strictly smaller secrecy SINR ratio than `optimalPhaseShift`. -/
theorem exists_literalArctan_harmonic_and_opt_counterexample :
    ∃ (H_ai : Matrix (Fin 1) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 1 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (w : EuclideanSpace ℂ (Fin 2)) (θ : Fin 1 → ℂ)
      (l : Fin 1),
      (w, θ) ∈ feasibleBeamformers 2 1 ×ˢ feasiblePhaseShifts 1 ∧
      let r_b := ‖coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l‖
      let β_b := coordRealConstBob H_ai h_ib_hat h_ab_hat w θ l
      let φ_b := Complex.arg (coordComplexCoeffBob H_ai h_ib_hat h_ab_hat w θ l)
      let r_e := ‖coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l‖
      let β_e := coordRealConstEve H_ai h_ie_hat h_ae_hat w θ l
      let φ_e := Complex.arg (coordComplexCoeffEve H_ai h_ie_hat h_ae_hat w θ l)
      r_b * β_e * Real.cos φ_b - r_e * β_b * Real.cos φ_e < 0 ∧
      r_b * β_e * Real.sin (0 - φ_b) - r_e * β_b * Real.sin (0 - φ_e) ≠
        quadratureAmplitude r_b β_b φ_b r_e β_e φ_e *
          Real.sin (0 + literalArctanQuadraturePhase r_b β_b φ_b r_e β_e φ_e) ∧
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
        (Function.update θ l
          (literalOptimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l)) <
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
          (Function.update θ l
            (optimalPhaseShift H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ l)) := by
  refine ⟨ceHai, ceHib, ceHie, ceHab, ceHae, ceW, ceTheta, 0, ⟨ceW_mem, ceTheta_mem⟩, ?_⟩
  dsimp only
  rw [ce_norm_bob, ce_coordRealConstBob, ce_arg_bob, ce_norm_eve, ce_coordRealConstEve, ce_arg_eve]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Real.cos_pi, Real.cos_pi_div_two]
    norm_num
  · rw [ce_quadratureAmplitude, ce_literalArctan]
    simp only [zero_sub, Real.sin_neg, Real.sin_pi, Real.sin_pi_div_two, zero_add,
      neg_div, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    intro heq
    linarith
  · rw [literalOptimalPhaseShift_def, ce_norm_bob, ce_coordRealConstBob, ce_arg_bob,
      ce_norm_eve, ce_coordRealConstEve, ce_arg_eve, sinrRatio_update_exp_eq_phaseTrigRatio,
      ce_norm_bob, ce_coordRealConstBob, ce_arg_bob, ce_norm_eve, ce_coordRealConstEve, ce_arg_eve]
    have hlit_lt :
        phaseTrigRatio 2 3 Real.pi 2 3 (Real.pi / 2)
          (literalOptimalTrigAngle 2 3 Real.pi 2 3 (Real.pi / 2)) <
            (3 + Real.sqrt 2) / (3 - Real.sqrt 2) := by
      rw [literalOptimalTrigAngle_def]
      dsimp only
      split_ifs
      · rw [ce_phaseTrigRatio_zero]
        have hu : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hu3 : Real.sqrt 2 < 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      · exact ce_phaseTrigRatio_critOne
      · exact ce_phaseTrigRatio_critTwo
    have hbench_le :
        (3 + Real.sqrt 2) / (3 - Real.sqrt 2) ≤
          sinrRatio ceHai ceHib ceHie ceHab ceHae ceW
            (Function.update ceTheta 0
              (optimalPhaseShift ceHai ceHib ceHie ceHab ceHae ceW ceTheta 0)) := by
      have hopt := sinrRatio_update_le_optimalPhaseShift ceHai ceHib ceHie ceHab ceHae ceW ceTheta 0
        (Complex.norm_exp_I_mul_ofReal (-3 * Real.pi / 4))
      rw [sinrRatio_update_exp_eq_phaseTrigRatio, ce_norm_bob, ce_coordRealConstBob, ce_arg_bob,
        ce_norm_eve, ce_coordRealConstEve, ce_arg_eve, ce_phaseTrigRatio_benchmark] at hopt
      exact hopt
    exact lt_of_lt_of_le hlit_lt hbench_le

end LiteralArctanCounterexample

end Papers.arxiv_2105_14641
