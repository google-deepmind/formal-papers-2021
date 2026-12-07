module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_12402.Potential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Spatial Rectification, Action-Angle Coordinates, and Monotone Frequency

Formalization of the smooth spatial rectification, intermediate $(\chi, H)$ coordinates, angular
speed, period and frequency functions, strict monotonicity of the frequency
(Lemma 4.3), and canonical angle coordinate $Q_\varepsilon(\chi, H)$ from
Sections 3–5 of Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions to 1D transport
equation in a confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- **Spatial rectification and closed-form inverse**:
  - `Papers.arxiv_2109_12402.rectifySpace`, `Papers.arxiv_2109_12402.rectifySpace_def`,
    `Papers.arxiv_2109_12402.rectifySpace_apply`, `Papers.arxiv_2109_12402.rectifySpace_zero`,
    `Papers.arxiv_2109_12402.rectifySpace_neg`, `Papers.arxiv_2109_12402.contDiff_rectifySpace`,
    `Papers.arxiv_2109_12402.rectifySpace_sq_div_two`,
    `Papers.arxiv_2109_12402.hasDerivAt_rectifySpace`,
    `Papers.arxiv_2109_12402.strictMono_rectifySpace`.
  - `Papers.arxiv_2109_12402.rectifySpaceInv`, `Papers.arxiv_2109_12402.rectifySpaceInv_def`,
    `Papers.arxiv_2109_12402.rectifySpaceInv_apply`,
    `Papers.arxiv_2109_12402.rectifySpaceInv_zero`,
    `Papers.arxiv_2109_12402.rectifySpaceInv_neg`,
    `Papers.arxiv_2109_12402.contDiff_rectifySpaceInv`,
    `Papers.arxiv_2109_12402.rectifySpace_rectifySpaceInv`,
    `Papers.arxiv_2109_12402.rectifySpaceInv_rectifySpace`,
    `Papers.arxiv_2109_12402.confiningPotential_rectifySpaceInv`,
    `Papers.arxiv_2109_12402.strictMono_rectifySpaceInv`,
    `Papers.arxiv_2109_12402.abs_rectifySpaceInv_le`,
    `Papers.arxiv_2109_12402.hasDerivAt_rectifySpaceInv`.
- **Intermediate $(\chi, H)$ coordinates (Section 3.1)**:
  - `Papers.arxiv_2109_12402.xFromChiH`, `Papers.arxiv_2109_12402.xFromChiH_def`,
    `Papers.arxiv_2109_12402.xFromChiH_apply`, `Papers.arxiv_2109_12402.xFromChiH_neg`,
    `Papers.arxiv_2109_12402.xFromChiH_add_pi`, `Papers.arxiv_2109_12402.xFromChiH_add_two_pi`,
    `Papers.arxiv_2109_12402.xFromChiH_pi_div_two`,
    `Papers.arxiv_2109_12402.xFromChiH_neg_pi_div_two`.
  - `Papers.arxiv_2109_12402.vFromChiH`, `Papers.arxiv_2109_12402.vFromChiH_def`,
    `Papers.arxiv_2109_12402.vFromChiH_apply`, `Papers.arxiv_2109_12402.vFromChiH_neg`,
    `Papers.arxiv_2109_12402.vFromChiH_add_pi`, `Papers.arxiv_2109_12402.vFromChiH_add_two_pi`,
    `Papers.arxiv_2109_12402.vFromChiH_pi_div_two`,
    `Papers.arxiv_2109_12402.vFromChiH_neg_pi_div_two`.
  - `Papers.arxiv_2109_12402.confiningPotential_xFromChiH`,
    `Papers.arxiv_2109_12402.hamiltonian_xFromChiH_vFromChiH`,
    `Papers.arxiv_2109_12402.contDiffOn_xFromChiH`,
    `Papers.arxiv_2109_12402.contDiffOn_vFromChiH`,
    `Papers.arxiv_2109_12402.hasDerivAt_chi_xFromChiH`,
    `Papers.arxiv_2109_12402.hasDerivAt_chi_vFromChiH`,
    `Papers.arxiv_2109_12402.hasDerivAt_H_xFromChiH_sq`,
    `Papers.arxiv_2109_12402.hasDerivAt_H_xFromChiH_of_ne_zero`.
- **Angular speed, period integral, frequency, and derivative bound (Lemma 4.3)**:
  - `Papers.arxiv_2109_12402.angularSpeed`, `Papers.arxiv_2109_12402.angularSpeed_def`,
    `Papers.arxiv_2109_12402.angularSpeed_apply`, `Papers.arxiv_2109_12402.invAngularSpeed`,
    `Papers.arxiv_2109_12402.invAngularSpeed_def`,
    `Papers.arxiv_2109_12402.invAngularSpeed_apply`,
    `Papers.arxiv_2109_12402.invAngularSpeed_eq_div`,
    `Papers.arxiv_2109_12402.invAngularSpeed_eq_sqrt`,
    `Papers.arxiv_2109_12402.one_le_angularSpeed`, `Papers.arxiv_2109_12402.angularSpeed_pos`,
    `Papers.arxiv_2109_12402.invAngularSpeed_pos`,
    `Papers.arxiv_2109_12402.invAngularSpeed_le_one`,
    `Papers.arxiv_2109_12402.angularSpeed_neg`, `Papers.arxiv_2109_12402.angularSpeed_add_pi`,
    `Papers.arxiv_2109_12402.angularSpeed_add_two_pi`,
    `Papers.arxiv_2109_12402.angularSpeed_eps_zero`,
    `Papers.arxiv_2109_12402.invAngularSpeed_neg`,
    `Papers.arxiv_2109_12402.invAngularSpeed_add_pi`,
    `Papers.arxiv_2109_12402.invAngularSpeed_add_two_pi`,
    `Papers.arxiv_2109_12402.invAngularSpeed_eps_zero`,
    `Papers.arxiv_2109_12402.angularSpeed_eq_of_x_ne_zero`,
    `Papers.arxiv_2109_12402.contDiffOn_invAngularSpeed`,
    `Papers.arxiv_2109_12402.hasDerivAt_H_invAngularSpeed`.
  - `Papers.arxiv_2109_12402.periodIntegral`, `Papers.arxiv_2109_12402.periodIntegral_def`,
    `Papers.arxiv_2109_12402.frequency`, `Papers.arxiv_2109_12402.frequency_def`,
    `Papers.arxiv_2109_12402.periodIntegral_pos`,
    `Papers.arxiv_2109_12402.periodIntegral_le_two_pi`,
    `Papers.arxiv_2109_12402.periodIntegral_ge_of_le`,
    `Papers.arxiv_2109_12402.one_le_frequency`,
    `Papers.arxiv_2109_12402.frequency_le_of_le`,
    `Papers.arxiv_2109_12402.periodIntegral_eps_zero`,
    `Papers.arxiv_2109_12402.frequency_eps_zero`,
    `Papers.arxiv_2109_12402.contDiffOn_periodIntegral`,
    `Papers.arxiv_2109_12402.contDiffOn_frequency`,
    `Papers.arxiv_2109_12402.hasDerivAt_periodIntegral`,
    `Papers.arxiv_2109_12402.hasDerivAt_frequency`,
    `Papers.arxiv_2109_12402.deriv_frequency_pos_on`,
    `Papers.arxiv_2109_12402.lem_c_prime_bound`,
    `Papers.arxiv_2109_12402.section3_eps_zero_paper_speed_discrepancy`.
- **Canonical angle coordinate $Q_\varepsilon(\chi, H)$ (Section 3.2, Lemma 5.2)**:
  - `Papers.arxiv_2109_12402.angleFromChi`, `Papers.arxiv_2109_12402.angleFromChi_def`,
    `Papers.arxiv_2109_12402.angleFromChi_apply`, `Papers.arxiv_2109_12402.angleFromChi_zero`,
    `Papers.arxiv_2109_12402.angleFromChi_eps_zero`, `Papers.arxiv_2109_12402.angleFromChi_neg`,
    `Papers.arxiv_2109_12402.angleFromChi_add_two_pi`,
    `Papers.arxiv_2109_12402.angleFromChi_add_pi`,
    `Papers.arxiv_2109_12402.angleFromChi_pi_div_two`,
    `Papers.arxiv_2109_12402.angleFromChi_neg_pi_div_two`,
    `Papers.arxiv_2109_12402.angleFromChi_pi`,
    `Papers.arxiv_2109_12402.hasDerivAt_chi_angleFromChi`,
    `Papers.arxiv_2109_12402.strictMono_angleFromChi`,
    `Papers.arxiv_2109_12402.tendsto_angleFromChi_atTop`,
    `Papers.arxiv_2109_12402.tendsto_angleFromChi_atBot`,
    `Papers.arxiv_2109_12402.contDiffOn_angleFromChi`,
    `Papers.arxiv_2109_12402.deriv_H_angleFromChi_pi_div_two`.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 3.1 (lines 356–405): `Papers.arxiv_2109_12402.rectifySpace`,
    `Papers.arxiv_2109_12402.rectifySpaceInv`, `Papers.arxiv_2109_12402.xFromChiH`,
    `Papers.arxiv_2109_12402.vFromChiH`, `Papers.arxiv_2109_12402.angularSpeed`.
  - Section 3.2 (Eq. (3.2), lines 407–440): `Papers.arxiv_2109_12402.invAngularSpeed`,
    `Papers.arxiv_2109_12402.periodIntegral`, `Papers.arxiv_2109_12402.frequency`,
    `Papers.arxiv_2109_12402.angleFromChi`.
  - Section 4.2 (Lemma 4.3, Eq. (4.1), Eq. (4.3), lines 465–507):
    `Papers.arxiv_2109_12402.hasDerivAt_H_xFromChiH_sq`,
    `Papers.arxiv_2109_12402.hasDerivAt_frequency`,
    `Papers.arxiv_2109_12402.deriv_frequency_pos_on`,
    `Papers.arxiv_2109_12402.lem_c_prime_bound`.
  - Section 5.1 (Lemma 5.2, Eq. (5.1), lines 537–554):
    `Papers.arxiv_2109_12402.angleFromChi_pi_div_two`,
    `Papers.arxiv_2109_12402.angleFromChi_neg_pi_div_two`.

## Formalization Notes

- **Missing factor of $1 / \sqrt{2}$ in Section 3 (`Glassey.VP.210924.tex`,
  Eq. (3.1), Eq. (3.2), lines 376–438)**:
  With $\chi = \arcsin(v / \sqrt{2H})$ and $\Phi_\varepsilon(x) = H - v^2 / 2$, one has
  $\sqrt{2H} \cos\chi = \mathrm{sgn}(x) \sqrt{2\Phi_\varepsilon(x)}$, so
  $\partial_x \chi = -\frac{v}{2H} \frac{\Phi_\varepsilon'(x)}{\sqrt{2\Phi_\varepsilon(x)}}$ and
  $\partial_v \chi = \frac{\sqrt{2\Phi_\varepsilon(x)}}{2H}$ (with Jacobian determinant
  $\mathrm{sgn}(x)\Phi_\varepsilon'(x)/\sqrt{2\Phi_\varepsilon(x)}$). The source drops
  the factor of $1 / \sqrt{2}$, writing $\Phi_x / \sqrt{\Phi}$ and
  $a(\chi, H) = \sqrt{2} (1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$ instead of the
  true angular speed $(1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$
  (`Papers.arxiv_2109_12402.angularSpeed`). At $\varepsilon = 0$ (harmonic oscillator
  $\Phi_0(x) = x^2 / 2$), the true frequency is $c_0(H) = 1$, whereas the source formula
  gives $\sqrt{2}$ (`Papers.arxiv_2109_12402.section3_eps_zero_paper_speed_discrepancy`).
- **Universal validity of $c_\varepsilon'(H) > 0$ in Lemma 4.3
  (`Glassey.VP.210924.tex`, lines 467–507)**:
  Using the true formula for $c_\varepsilon'(H)$, the integrand in
  `Papers.arxiv_2109_12402.hasDerivAt_periodIntegral` is strictly negative for all $\varepsilon > 0$
  and $H > 0$, so `Papers.arxiv_2109_12402.deriv_frequency_pos_on` holds for every $\varepsilon > 0$
  and $c_s > 0$ without requiring $\varepsilon$ to be small; the source statement's restriction
  $\varepsilon \in (0, \varepsilon_0]$ is included as the corollary
  `Papers.arxiv_2109_12402.lem_c_prime_bound`.
- **Non-empty interval and `sInf` convention in Lemma 4.3**:
  The energy interval $[c_s, c_s^{-1}]$ is non-empty only when $c_s \le 1$, and in Lean the
  empty `sInf` defaults to `0`; the lower bound holds over $[c_s, c_s^{-1}]$ for all $c_s > 0$
  (vacuously when $c_s > 1$) and for `sInf` under $0 < c_s \le 1$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Interval Topology Real

namespace Papers.arxiv_2109_12402

/-! ### 1. Spatial Rectification and Closed-Form Inverse -/

section SpatialRectification

/-- Smooth spatial rectification $\psi_\varepsilon(x) = x \sqrt{1 + \varepsilon x^2}$ mapping
$\Phi_\varepsilon(x)$ to $\psi_\varepsilon(x)^2 / 2$. -/
def rectifySpace (ε x : ℝ) : ℝ := x * Real.sqrt (1 + ε * x ^ 2)

/-- Definitional unfolding of `rectifySpace`. -/
theorem rectifySpace_def (ε x : ℝ) :
    rectifySpace ε x = x * Real.sqrt (1 + ε * x ^ 2) := rfl

@[simp, grind =]
theorem rectifySpace_apply (ε x : ℝ) :
    rectifySpace ε x = x * Real.sqrt (1 + ε * x ^ 2) := rfl

/-- Value of `rectifySpace` at the origin: $\psi_\varepsilon(0) = 0$. -/
theorem rectifySpace_zero (ε : ℝ) : rectifySpace ε 0 = 0 := by
  simp

/-- Oddness of `rectifySpace`: $\psi_\varepsilon(-x) = -\psi_\varepsilon(x)$. -/
theorem rectifySpace_neg (ε x : ℝ) : rectifySpace ε (-x) = -rectifySpace ε x := by
  simp [rectifySpace_apply]

/-- Smoothness (and real-analyticity) of `rectifySpace ε` at every order $n$ for
$\varepsilon \ge 0$. -/
theorem contDiff_rectifySpace {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞ω} :
    ContDiff ℝ n (rectifySpace ε) := by
  change ContDiff ℝ n (fun x : ℝ ↦ x * Real.sqrt (1 + ε * x ^ 2))
  have hrad : ContDiff ℝ n (fun x : ℝ ↦ 1 + ε * x ^ 2) := by fun_prop
  have hne : ∀ x : ℝ, 1 + ε * x ^ 2 ≠ 0 := fun x ↦ by
    have hx : 0 ≤ ε * x ^ 2 := mul_nonneg hε (sq_nonneg x)
    linarith
  exact contDiff_id.mul (hrad.sqrt hne)

/-- Identity $\psi_\varepsilon(x)^2 / 2 = \Phi_\varepsilon(x)$ for $\varepsilon \ge 0$. -/
theorem rectifySpace_sq_div_two {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    rectifySpace ε x ^ 2 / 2 = confiningPotential ε x := by
  rw [rectifySpace_apply, mul_pow, Real.sq_sqrt (by positivity), confiningPotential_apply]
  ring

/-- Derivative of `rectifySpace ε` at $x$ for $\varepsilon \ge 0$:
$\psi_\varepsilon'(x) = (1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$. -/
theorem hasDerivAt_rectifySpace {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    HasDerivAt (rectifySpace ε)
      ((1 + 2 * ε * x ^ 2) / Real.sqrt (1 + ε * x ^ 2)) x := by
  have hpos : 0 < 1 + ε * x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + ε * y ^ 2) (2 * ε * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul ε
    convert hp.const_add 1 using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + ε * y ^ 2))
      (2 * ε * x / (2 * Real.sqrt (1 + ε * x ^ 2))) x :=
    h1.sqrt hpos.ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt (1 + ε * y ^ 2))
      (1 * Real.sqrt (1 + ε * x ^ 2) + x * (2 * ε * x / (2 * Real.sqrt (1 + ε * x ^ 2)))) x :=
    (hasDerivAt_id x).mul h2
  refine hmul.congr_deriv ?_
  have hsq : Real.sqrt (1 + ε * x ^ 2) * Real.sqrt (1 + ε * x ^ 2) = 1 + ε * x ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hspos : 0 < Real.sqrt (1 + ε * x ^ 2) := Real.sqrt_pos.mpr hpos
  field_simp [hspos.ne']
  nlinarith [hsq]

private lemma one_le_rectifySpace_deriv {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    1 ≤ (1 + 2 * ε * x ^ 2) / Real.sqrt (1 + ε * x ^ 2) := by
  have hpos : 0 < 1 + ε * x ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + ε * x ^ 2) := Real.sqrt_pos.mpr hpos
  rw [le_div_iff₀ hspos, one_mul, Real.sqrt_le_left (by positivity)]
  have hq : 0 ≤ 4 * ε ^ 2 * x ^ 4 := by positivity
  have h2 : 0 ≤ ε * x ^ 2 := by positivity
  nlinarith

/-- Strict monotonicity of `rectifySpace ε` on $\mathbb{R}$ for $\varepsilon \ge 0$. -/
theorem strictMono_rectifySpace {ε : ℝ} (hε : 0 ≤ ε) : StrictMono (rectifySpace ε) := by
  refine strictMono_of_hasDerivAt_pos (fun x ↦ hasDerivAt_rectifySpace hε x) fun x ↦ ?_
  linarith [one_le_rectifySpace_deriv hε x]

/-- Explicit closed-form inverse of `rectifySpace`:
$\psi_\varepsilon^{-1}(u) = u / \sqrt{(1 + \sqrt{1 + 4\varepsilon u^2}) / 2}$. -/
def rectifySpaceInv (ε u : ℝ) : ℝ :=
  u / Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2)

/-- Definitional unfolding of `rectifySpaceInv`. -/
theorem rectifySpaceInv_def (ε u : ℝ) :
    rectifySpaceInv ε u = u / Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) := rfl

@[simp, grind =]
theorem rectifySpaceInv_apply (ε u : ℝ) :
    rectifySpaceInv ε u = u / Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) := rfl

/-- Value of `rectifySpaceInv` at the origin: $\psi_\varepsilon^{-1}(0) = 0$. -/
theorem rectifySpaceInv_zero (ε : ℝ) : rectifySpaceInv ε 0 = 0 := by
  simp

/-- Oddness of `rectifySpaceInv`: $\psi_\varepsilon^{-1}(-u) = -\psi_\varepsilon^{-1}(u)$. -/
theorem rectifySpaceInv_neg (ε u : ℝ) : rectifySpaceInv ε (-u) = -rectifySpaceInv ε u := by
  simp [rectifySpaceInv_apply, neg_div]

private lemma rectifySpaceInv_denom_ge_one {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    1 ≤ Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) := by
  have hs1 : 1 ≤ Real.sqrt (1 + 4 * ε * u ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [show 0 ≤ 4 * ε * u ^ 2 by positivity])
  exact Real.one_le_sqrt.mpr (by linarith)

/-- Smoothness (and real-analyticity) of `rectifySpaceInv ε` at every order $n$ for
$\varepsilon \ge 0$. -/
theorem contDiff_rectifySpaceInv {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞ω} :
    ContDiff ℝ n (rectifySpaceInv ε) := by
  change ContDiff ℝ n (fun u : ℝ ↦ u / Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2))
  have hrad1 : ContDiff ℝ n (fun u : ℝ ↦ 1 + 4 * ε * u ^ 2) := by fun_prop
  have hne1 : ∀ u : ℝ, 1 + 4 * ε * u ^ 2 ≠ 0 := fun u ↦ by
    have hu : 0 ≤ 4 * ε * u ^ 2 := by positivity
    linarith
  have hs1 : ContDiff ℝ n (fun u : ℝ ↦ (1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) :=
    (contDiff_const.add (hrad1.sqrt hne1)).div_const 2
  have hne2 : ∀ u : ℝ, (1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2 ≠ 0 := fun u ↦ by
    have h0 : 0 ≤ Real.sqrt (1 + 4 * ε * u ^ 2) := Real.sqrt_nonneg _
    linarith
  have hne3 : ∀ u : ℝ, Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) ≠ 0 := fun u ↦ by
    linarith [rectifySpaceInv_denom_ge_one hε u]
  exact contDiff_id.div (hs1.sqrt hne2) hne3

/-- Right inverse identity $\psi_\varepsilon(\psi_\varepsilon^{-1}(u)) = u$ for $\varepsilon \ge 0$.
-/
theorem rectifySpace_rectifySpaceInv {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    rectifySpace ε (rectifySpaceInv ε u) = u := by
  set s : ℝ := Real.sqrt (1 + 4 * ε * u ^ 2)
  set w : ℝ := Real.sqrt ((1 + s) / 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hw_ge : 1 ≤ w := rectifySpaceInv_denom_ge_one hε u
  have hw_pos : 0 < w := by linarith
  have hs_sq : s ^ 2 = 1 + 4 * ε * u ^ 2 := Real.sq_sqrt (by positivity)
  have hw_sq : w ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have heps_u : ε * u ^ 2 = w ^ 2 * (w ^ 2 - 1) := by
    nlinarith [hs_sq, hw_sq]
  have hrad : 1 + ε * (u / w) ^ 2 = w ^ 2 := by
    have hmul : (1 + ε * (u / w) ^ 2) * w ^ 2 = w ^ 2 * w ^ 2 := by
      have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
      calc (1 + ε * (u / w) ^ 2) * w ^ 2
          = w ^ 2 + ε * u ^ 2 := by field_simp [hw2]
        _ = w ^ 2 * w ^ 2 := by linarith [heps_u]
    exact mul_right_cancel₀ (pow_ne_zero 2 hw_pos.ne') hmul
  rw [rectifySpace_apply, rectifySpaceInv_apply]
  change (u / w) * Real.sqrt (1 + ε * (u / w) ^ 2) = u
  rw [hrad, Real.sqrt_sq hw_pos.le]
  field_simp [hw_pos.ne']

/-- Left inverse identity $\psi_\varepsilon^{-1}(\psi_\varepsilon(x)) = x$ for $\varepsilon \ge 0$.
-/
theorem rectifySpaceInv_rectifySpace {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    rectifySpaceInv ε (rectifySpace ε x) = x :=
  (strictMono_rectifySpace hε).injective (rectifySpace_rectifySpaceInv hε (rectifySpace ε x))

/-- Potential evaluation $\Phi_\varepsilon(\psi_\varepsilon^{-1}(u)) = u^2 / 2$ for
$\varepsilon \ge 0$. -/
theorem confiningPotential_rectifySpaceInv {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    confiningPotential ε (rectifySpaceInv ε u) = u ^ 2 / 2 := by
  rw [← rectifySpace_sq_div_two hε, rectifySpace_rectifySpaceInv hε]

/-- Strict monotonicity of `rectifySpaceInv ε` on $\mathbb{R}$ for $\varepsilon \ge 0$. -/
theorem strictMono_rectifySpaceInv {ε : ℝ} (hε : 0 ≤ ε) : StrictMono (rectifySpaceInv ε) := by
  intro u₁ u₂ hu
  by_contra hle
  push Not at hle
  have hmono := (strictMono_rectifySpace hε).monotone hle
  rw [rectifySpace_rectifySpaceInv hε, rectifySpace_rectifySpaceInv hε] at hmono
  linarith

/-- Contraction bound $|\psi_\varepsilon^{-1}(u)| \le |u|$ for $\varepsilon \ge 0$. -/
theorem abs_rectifySpaceInv_le {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    |rectifySpaceInv ε u| ≤ |u| := by
  have hd : 1 ≤ Real.sqrt ((1 + Real.sqrt (1 + 4 * ε * u ^ 2)) / 2) :=
    rectifySpaceInv_denom_ge_one hε u
  rw [rectifySpaceInv_apply, abs_div, abs_of_pos (a := Real.sqrt _) (by linarith)]
  exact div_le_self (abs_nonneg u) hd

/-- Exact derivative of `rectifySpaceInv ε` at $u$ for $\varepsilon \ge 0$. -/
theorem hasDerivAt_rectifySpaceInv {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    HasDerivAt (rectifySpaceInv ε)
      (Real.sqrt (1 + ε * rectifySpaceInv ε u ^ 2) /
        (1 + 2 * ε * rectifySpaceInv ε u ^ 2)) u := by
  have hd := hasDerivAt_rectifySpace hε (rectifySpaceInv ε u)
  have hd_ne : (1 + 2 * ε * rectifySpaceInv ε u ^ 2) /
      Real.sqrt (1 + ε * rectifySpaceInv ε u ^ 2) ≠ 0 := by
    linarith [one_le_rectifySpace_deriv hε (rectifySpaceInv ε u)]
  have hinv := HasDerivAt.of_local_left_inverse
    ((contDiff_rectifySpaceInv hε (n := ∞)).continuous.continuousAt)
    hd hd_ne (Filter.Eventually.of_forall (rectifySpace_rectifySpaceInv hε))
  convert hinv using 1
  rw [inv_div]

end SpatialRectification

/-! ### 2. Intermediate (χ, H) Coordinates -/

section IntermediateCoordinates

/-- Spatial coordinate $x_\varepsilon(\chi, H) = \psi_\varepsilon^{-1}(\sqrt{2H}\cos\chi)$
parametrized by phase angle $\chi$ and energy $H$. -/
def xFromChiH (ε χ H : ℝ) : ℝ :=
  rectifySpaceInv ε (Real.sqrt (2 * H) * Real.cos χ)

/-- Definitional unfolding of `xFromChiH`. -/
theorem xFromChiH_def (ε χ H : ℝ) :
    xFromChiH ε χ H = rectifySpaceInv ε (Real.sqrt (2 * H) * Real.cos χ) := rfl

@[simp, grind =]
theorem xFromChiH_apply (ε χ H : ℝ) :
    xFromChiH ε χ H = rectifySpaceInv ε (Real.sqrt (2 * H) * Real.cos χ) := rfl

/-- Velocity coordinate $v(\chi, H) = \sqrt{2H}\sin\chi$ parametrized by $\chi$ and $H$. -/
def vFromChiH (χ H : ℝ) : ℝ := Real.sqrt (2 * H) * Real.sin χ

/-- Definitional unfolding of `vFromChiH`. -/
theorem vFromChiH_def (χ H : ℝ) :
    vFromChiH χ H = Real.sqrt (2 * H) * Real.sin χ := rfl

@[simp, grind =]
theorem vFromChiH_apply (χ H : ℝ) :
    vFromChiH χ H = Real.sqrt (2 * H) * Real.sin χ := rfl

/-- Evenness of $x_\varepsilon(\chi, H)$ in $\chi$. -/
theorem xFromChiH_neg (ε χ H : ℝ) : xFromChiH ε (-χ) H = xFromChiH ε χ H := by
  simp [Real.cos_neg]

/-- Half-period antisymmetry $x_\varepsilon(\chi + \pi, H) = -x_\varepsilon(\chi, H)$. -/
theorem xFromChiH_add_pi (ε χ H : ℝ) : xFromChiH ε (χ + Real.pi) H = -xFromChiH ε χ H := by
  rw [xFromChiH_apply, Real.cos_add_pi, mul_neg, rectifySpaceInv_neg, xFromChiH_apply]

/-- $2\pi$-periodicity of $x_\varepsilon(\chi, H)$ in $\chi$. -/
theorem xFromChiH_add_two_pi (ε χ H : ℝ) :
    xFromChiH ε (χ + 2 * Real.pi) H = xFromChiH ε χ H := by
  simp [Real.cos_add_two_pi]

/-- Vanishing of $x_\varepsilon(\pi / 2, H)$. -/
theorem xFromChiH_pi_div_two (ε H : ℝ) : xFromChiH ε (Real.pi / 2) H = 0 := by
  simp [Real.cos_pi_div_two]

/-- Vanishing of $x_\varepsilon(-\pi / 2, H)$. -/
theorem xFromChiH_neg_pi_div_two (ε H : ℝ) : xFromChiH ε (-(Real.pi / 2)) H = 0 := by
  simp [Real.cos_neg, Real.cos_pi_div_two]

/-- Oddness of $v(\chi, H)$ in $\chi$. -/
theorem vFromChiH_neg (χ H : ℝ) : vFromChiH (-χ) H = -vFromChiH χ H := by
  simp [Real.sin_neg]

/-- Half-period antisymmetry $v(\chi + \pi, H) = -v(\chi, H)$. -/
theorem vFromChiH_add_pi (χ H : ℝ) : vFromChiH (χ + Real.pi) H = -vFromChiH χ H := by
  simp [Real.sin_add_pi]

/-- $2\pi$-periodicity of $v(\chi, H)$ in $\chi$. -/
theorem vFromChiH_add_two_pi (χ H : ℝ) : vFromChiH (χ + 2 * Real.pi) H = vFromChiH χ H := by
  simp [Real.sin_add_two_pi]

/-- Evaluation $v(\pi / 2, H) = \sqrt{2H}$. -/
theorem vFromChiH_pi_div_two (H : ℝ) : vFromChiH (Real.pi / 2) H = Real.sqrt (2 * H) := by
  simp [Real.sin_pi_div_two]

/-- Evaluation $v(-\pi / 2, H) = -\sqrt{2H}$. -/
theorem vFromChiH_neg_pi_div_two (H : ℝ) :
    vFromChiH (-(Real.pi / 2)) H = -Real.sqrt (2 * H) := by
  simp [Real.sin_neg, Real.sin_pi_div_two]

/-- Potential identity $\Phi_\varepsilon(x_\varepsilon(\chi, H)) = H \cos^2 \chi$ for
$\varepsilon \ge 0$ and $H \ge 0$. -/
theorem confiningPotential_xFromChiH {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    confiningPotential ε (xFromChiH ε χ H) = H * Real.cos χ ^ 2 := by
  rw [xFromChiH_apply, confiningPotential_rectifySpaceInv hε, mul_pow,
    Real.sq_sqrt (by linarith)]
  ring

/-- Hamiltonian identity $H_\varepsilon(x_\varepsilon(\chi, H), v(\chi, H)) = H$ for
$\varepsilon \ge 0$ and $H \ge 0$. -/
theorem hamiltonian_xFromChiH_vFromChiH {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    hamiltonian ε (xFromChiH ε χ H) (vFromChiH χ H) = H := by
  rw [hamiltonian_apply, confiningPotential_xFromChiH hε χ hH, vFromChiH_apply, mul_pow,
    Real.sq_sqrt (by linarith)]
  have hsc : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
  calc (2 * H) * Real.sin χ ^ 2 / 2 + H * Real.cos χ ^ 2
      = H * (Real.sin χ ^ 2 + Real.cos χ ^ 2) := by ring
    _ = H := by rw [hsc, mul_one]

/-- Joint smoothness of $(\chi, H) \mapsto x_\varepsilon(\chi, H)$ on
$\mathbb{R} \times (0, \infty)$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_xFromChiH {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ xFromChiH ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hsqrt : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (2 * p.2)) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiff_const.mul contDiff_snd).contDiffOn.sqrt fun p hp ↦ by
      have hp2 : 0 < p.2 := hp.2
      linarith
  have hcos : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Real.cos p.1) (Set.univ ×ˢ Set.Ioi 0) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffOn
  exact (contDiff_rectifySpaceInv hε).comp_contDiffOn (hsqrt.mul hcos)

/-- Joint smoothness of $(\chi, H) \mapsto v(\chi, H)$ on $\mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_vFromChiH {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ vFromChiH p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hsqrt : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (2 * p.2)) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiff_const.mul contDiff_snd).contDiffOn.sqrt fun p hp ↦ by
      have hp2 : 0 < p.2 := hp.2
      linarith
  have hsin : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Real.sin p.1) (Set.univ ×ˢ Set.Ioi 0) :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  exact hsqrt.mul hsin

/-- Derivative of $\chi \mapsto x_\varepsilon(\chi, H)$ for $\varepsilon \ge 0$. -/
theorem hasDerivAt_chi_xFromChiH {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    HasDerivAt (fun η ↦ xFromChiH ε η H)
      (-vFromChiH χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) /
        (1 + 2 * ε * xFromChiH ε χ H ^ 2)) χ := by
  have hinner : HasDerivAt (fun η : ℝ ↦ Real.sqrt (2 * H) * Real.cos η)
      (Real.sqrt (2 * H) * (-Real.sin χ)) χ :=
    (Real.hasDerivAt_cos χ).const_mul (Real.sqrt (2 * H))
  have hcomp := (hasDerivAt_rectifySpaceInv hε (Real.sqrt (2 * H) * Real.cos χ)).comp χ hinner
  refine hcomp.congr_deriv ?_
  rw [xFromChiH_apply, vFromChiH_apply]
  ring

/-- Derivative of $\chi \mapsto v(\chi, H)$ at $\chi$. -/
theorem hasDerivAt_chi_vFromChiH (χ H : ℝ) :
    HasDerivAt (fun η ↦ vFromChiH η H) (Real.sqrt (2 * H) * Real.cos χ) χ := by
  simpa [vFromChiH_apply] using (Real.hasDerivAt_sin χ).const_mul (Real.sqrt (2 * H))

private lemma hasDerivAt_H_xFromChiH {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 < H) :
    HasDerivAt (xFromChiH ε χ)
      ((Real.cos χ / Real.sqrt (2 * H)) *
        (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) /
          (1 + 2 * ε * xFromChiH ε χ H ^ 2))) H := by
  have h2H : 0 < 2 * H := by linarith
  have hsq : HasDerivAt (fun h : ℝ ↦ Real.sqrt (2 * h)) (2 / (2 * Real.sqrt (2 * H))) H := by
    have h2 : HasDerivAt (fun h : ℝ ↦ 2 * h) 2 H := by
      simpa using (hasDerivAt_id H).const_mul 2
    exact h2.sqrt h2H.ne'
  have hinner : HasDerivAt (fun h : ℝ ↦ Real.sqrt (2 * h) * Real.cos χ)
      ((Real.cos χ / Real.sqrt (2 * H))) H := by
    refine (hsq.mul_const (Real.cos χ)).congr_deriv ?_
    have hs : Real.sqrt (2 * H) ≠ 0 := (Real.sqrt_pos.mpr h2H).ne'
    field_simp [hs]
  have hcomp := (hasDerivAt_rectifySpaceInv hε (Real.sqrt (2 * H) * Real.cos χ)).comp H hinner
  refine hcomp.congr_deriv ?_
  rw [xFromChiH_apply]
  ring

/-- Derivative of $H \mapsto x_\varepsilon(\chi, H)^2$ for $\varepsilon \ge 0$ and $H > 0$,
uniformly valid without division by $x_\varepsilon$. -/
theorem hasDerivAt_H_xFromChiH_sq {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 < H) :
    HasDerivAt (fun h ↦ xFromChiH ε χ h ^ 2)
      (2 * Real.cos χ ^ 2 / (1 + 2 * ε * xFromChiH ε χ H ^ 2)) H := by
  have hx := (hasDerivAt_H_xFromChiH hε χ hH).pow 2
  refine hx.congr_deriv ?_
  have hrect : xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) =
      Real.sqrt (2 * H) * Real.cos χ := by
    rw [← rectifySpace_apply, xFromChiH_apply, rectifySpace_rectifySpaceInv hε]
  have hs : Real.sqrt (2 * H) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hden : 1 + 2 * ε * xFromChiH ε χ H ^ 2 ≠ 0 := by
    have hq : 0 ≤ ε * xFromChiH ε χ H ^ 2 := mul_nonneg hε (sq_nonneg _)
    linarith
  calc 2 * xFromChiH ε χ H ^ (2 - 1) *
        ((Real.cos χ / Real.sqrt (2 * H)) *
          (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) / (1 + 2 * ε * xFromChiH ε χ H ^ 2)))
      = 2 * (xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2)) * Real.cos χ /
          (Real.sqrt (2 * H) * (1 + 2 * ε * xFromChiH ε χ H ^ 2)) := by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
        field_simp [hs, hden]
    _ = 2 * (Real.sqrt (2 * H) * Real.cos χ) * Real.cos χ /
          (Real.sqrt (2 * H) * (1 + 2 * ε * xFromChiH ε χ H ^ 2)) := by
        rw [hrect]
    _ = 2 * Real.cos χ ^ 2 / (1 + 2 * ε * xFromChiH ε χ H ^ 2) := by
        field_simp [hs, hden]

/-- Derivative of $H \mapsto x_\varepsilon(\chi, H)$ for $\varepsilon \ge 0$, $H > 0$, and
$x_\varepsilon(\chi, H) \ne 0$: $\partial_H x = \cos^2\chi / \Phi_\varepsilon'(x)$. -/
theorem hasDerivAt_H_xFromChiH_of_ne_zero {ε : ℝ} (hε : 0 ≤ ε) {χ H : ℝ} (hH : 0 < H)
    (hx : xFromChiH ε χ H ≠ 0) :
    HasDerivAt (xFromChiH ε χ)
      (Real.cos χ ^ 2 / confiningPotentialDeriv ε (xFromChiH ε χ H)) H := by
  have hd := hasDerivAt_H_xFromChiH hε χ hH
  refine hd.congr_deriv ?_
  have hrect : xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) =
      Real.sqrt (2 * H) * Real.cos χ := by
    rw [← rectifySpace_apply, xFromChiH_apply, rectifySpace_rectifySpaceInv hε]
  have hs : Real.sqrt (2 * H) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hden : 1 + 2 * ε * xFromChiH ε χ H ^ 2 ≠ 0 := by
    have hq : 0 ≤ ε * xFromChiH ε χ H ^ 2 := mul_nonneg hε (sq_nonneg _)
    linarith
  have hphi : confiningPotentialDeriv ε (xFromChiH ε χ H) =
      xFromChiH ε χ H * (1 + 2 * ε * xFromChiH ε χ H ^ 2) := by
    rw [confiningPotentialDeriv_apply]
    ring
  rw [hphi]
  calc (Real.cos χ / Real.sqrt (2 * H)) *
        (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) / (1 + 2 * ε * xFromChiH ε χ H ^ 2))
      = (xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2)) * Real.cos χ /
          (Real.sqrt (2 * H) * (xFromChiH ε χ H * (1 + 2 * ε * xFromChiH ε χ H ^ 2))) := by
        field_simp [hs, hx, hden]
    _ = (Real.sqrt (2 * H) * Real.cos χ) * Real.cos χ /
          (Real.sqrt (2 * H) * (xFromChiH ε χ H * (1 + 2 * ε * xFromChiH ε χ H ^ 2))) := by
        rw [hrect]
    _ = Real.cos χ ^ 2 / (xFromChiH ε χ H * (1 + 2 * ε * xFromChiH ε χ H ^ 2)) := by
        field_simp [hs, hx, hden]

end IntermediateCoordinates

/-! ### 3. Angular Speed, Period Integral, Frequency, and Lemma 4.3 -/

section AngularSpeedAndFrequency

/-- True angular speed
$a_\varepsilon(\chi, H) = (1 + 2\varepsilon x^2) / \sqrt{1 + \varepsilon x^2}$
where $x = x_\varepsilon(\chi, H)$. -/
def angularSpeed (ε χ H : ℝ) : ℝ :=
  (1 + 2 * ε * xFromChiH ε χ H ^ 2) / Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2)

/-- Definitional unfolding of `angularSpeed`. -/
theorem angularSpeed_def (ε χ H : ℝ) :
    angularSpeed ε χ H =
      (1 + 2 * ε * xFromChiH ε χ H ^ 2) / Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) := rfl

@[simp, grind =]
theorem angularSpeed_apply (ε χ H : ℝ) :
    angularSpeed ε χ H =
      (1 + 2 * ε * xFromChiH ε χ H ^ 2) / Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) := rfl

/-- Reciprocal angular speed $1 / a_\varepsilon(\chi, H)$. -/
def invAngularSpeed (ε χ H : ℝ) : ℝ := (angularSpeed ε χ H)⁻¹

/-- Definitional unfolding of `invAngularSpeed`. -/
theorem invAngularSpeed_def (ε χ H : ℝ) :
    invAngularSpeed ε χ H = (angularSpeed ε χ H)⁻¹ := rfl

@[simp, grind =]
theorem invAngularSpeed_apply (ε χ H : ℝ) :
    invAngularSpeed ε χ H = (angularSpeed ε χ H)⁻¹ := rfl

/-- Explicit fraction formula for `invAngularSpeed`. -/
theorem invAngularSpeed_eq_div (ε χ H : ℝ) :
    invAngularSpeed ε χ H =
      Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) / (1 + 2 * ε * xFromChiH ε χ H ^ 2) := by
  rw [invAngularSpeed_apply, angularSpeed_apply, inv_div]

/-- Uniform lower bound $1 \le a_\varepsilon(\chi, H)$ for $\varepsilon \ge 0$. -/
theorem one_le_angularSpeed {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    1 ≤ angularSpeed ε χ H := by
  rw [angularSpeed_apply]
  exact one_le_rectifySpace_deriv hε (xFromChiH ε χ H)

/-- Strict positivity $0 < a_\varepsilon(\chi, H)$ for $\varepsilon \ge 0$. -/
theorem angularSpeed_pos {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    0 < angularSpeed ε χ H := by
  linarith [one_le_angularSpeed hε χ H]

/-- Strict positivity $0 < 1 / a_\varepsilon(\chi, H)$ for $\varepsilon \ge 0$. -/
theorem invAngularSpeed_pos {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    0 < invAngularSpeed ε χ H := by
  rw [invAngularSpeed_apply]
  exact inv_pos.mpr (angularSpeed_pos hε χ H)

/-- Upper bound $1 / a_\varepsilon(\chi, H) \le 1$ for $\varepsilon \ge 0$. -/
theorem invAngularSpeed_le_one {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    invAngularSpeed ε χ H ≤ 1 := by
  rw [invAngularSpeed_apply]
  exact inv_le_one_of_one_le₀ (one_le_angularSpeed hε χ H)

/-- Evenness of `angularSpeed` in $\chi$. -/
theorem angularSpeed_neg (ε χ H : ℝ) :
    angularSpeed ε (-χ) H = angularSpeed ε χ H := by
  simp only [angularSpeed_apply, xFromChiH_neg]

/-- $\pi$-periodicity of `angularSpeed` in $\chi$. -/
theorem angularSpeed_add_pi (ε χ H : ℝ) :
    angularSpeed ε (χ + Real.pi) H = angularSpeed ε χ H := by
  simp only [angularSpeed_apply, xFromChiH_add_pi, neg_sq]

/-- $2\pi$-periodicity of `angularSpeed` in $\chi$. -/
theorem angularSpeed_add_two_pi (ε χ H : ℝ) :
    angularSpeed ε (χ + 2 * Real.pi) H = angularSpeed ε χ H := by
  simp only [angularSpeed_apply, xFromChiH_add_two_pi]

/-- Evaluation at $\varepsilon = 0$: $a_0(\chi, H) = 1$. -/
theorem angularSpeed_eps_zero (χ H : ℝ) : angularSpeed 0 χ H = 1 := by
  simp

/-- Evenness of `invAngularSpeed` in $\chi$. -/
theorem invAngularSpeed_neg (ε χ H : ℝ) :
    invAngularSpeed ε (-χ) H = invAngularSpeed ε χ H := by
  simp only [invAngularSpeed_apply, angularSpeed_neg]

/-- $\pi$-periodicity of `invAngularSpeed` in $\chi$. -/
theorem invAngularSpeed_add_pi (ε χ H : ℝ) :
    invAngularSpeed ε (χ + Real.pi) H = invAngularSpeed ε χ H := by
  simp only [invAngularSpeed_apply, angularSpeed_add_pi]

/-- $2\pi$-periodicity of `invAngularSpeed` in $\chi$. -/
theorem invAngularSpeed_add_two_pi (ε χ H : ℝ) :
    invAngularSpeed ε (χ + 2 * Real.pi) H = invAngularSpeed ε χ H := by
  simp only [invAngularSpeed_apply, angularSpeed_add_two_pi]

/-- Evaluation at $\varepsilon = 0$: $a_0(\chi, H)^{-1} = 1$. -/
theorem invAngularSpeed_eps_zero (χ H : ℝ) : invAngularSpeed 0 χ H = 1 := by
  simp

/-- Potential-derivative representation $a_\varepsilon(\chi, H) = |\Phi_\varepsilon'(x)| /
\sqrt{2 \Phi_\varepsilon(x)}$ when $\varepsilon \ge 0$ and $x = x_\varepsilon(\chi, H) \ne 0$. -/
theorem angularSpeed_eq_of_x_ne_zero {ε : ℝ} (hε : 0 ≤ ε) {χ H : ℝ}
    (hx : xFromChiH ε χ H ≠ 0) :
    angularSpeed ε χ H =
      |confiningPotentialDeriv ε (xFromChiH ε χ H)| /
        Real.sqrt (2 * confiningPotential ε (xFromChiH ε χ H)) := by
  set x := xFromChiH ε χ H
  have h1 : 0 < 1 + 2 * ε * x ^ 2 := by positivity
  have h2 : 0 < 1 + ε * x ^ 2 := by positivity
  have hnum : |confiningPotentialDeriv ε x| = |x| * (1 + 2 * ε * x ^ 2) := by
    rw [confiningPotentialDeriv_apply, show x + 2 * ε * x ^ 3 = x * (1 + 2 * ε * x ^ 2) by ring,
      abs_mul, abs_of_pos h1]
  have hden : Real.sqrt (2 * confiningPotential ε x) = |x| * Real.sqrt (1 + ε * x ^ 2) := by
    rw [confiningPotential_apply,
      show 2 * (x ^ 2 / 2 + ε * x ^ 4 / 2) = x ^ 2 * (1 + ε * x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs]
  rw [hnum, hden, angularSpeed_apply]
  change (1 + 2 * ε * x ^ 2) / Real.sqrt (1 + ε * x ^ 2) =
    |x| * (1 + 2 * ε * x ^ 2) / (|x| * Real.sqrt (1 + ε * x ^ 2))
  have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hs : Real.sqrt (1 + ε * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  field_simp [hax, hs]

/-- Algebraic expression of `invAngularSpeed ε χ H` in terms of
$s = \sqrt{1 + 8 \varepsilon H \cos^2 \chi}$ for $\varepsilon \ge 0$ and $H \ge 0$. -/
theorem invAngularSpeed_eq_sqrt {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    invAngularSpeed ε χ H =
      Real.sqrt ((1 + Real.sqrt (1 + 8 * ε * H * Real.cos χ ^ 2)) / 2) /
        Real.sqrt (1 + 8 * ε * H * Real.cos χ ^ 2) := by
  set u := Real.sqrt (2 * H) * Real.cos χ
  set s := Real.sqrt (1 + 8 * ε * H * Real.cos χ ^ 2)
  have hu_sq : 4 * ε * u ^ 2 = 8 * ε * H * Real.cos χ ^ 2 := by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hs_eq : Real.sqrt (1 + 4 * ε * u ^ 2) = s := by rw [hu_sq]
  have hrect : xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) = u := by
    rw [← rectifySpace_apply, xFromChiH_apply, rectifySpace_rectifySpaceInv hε]
  have hsq_rect : xFromChiH ε χ H ^ 2 * (1 + ε * xFromChiH ε χ H ^ 2) = u ^ 2 := by
    calc xFromChiH ε χ H ^ 2 * (1 + ε * xFromChiH ε χ H ^ 2)
        = (xFromChiH ε χ H * Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = u ^ 2 := by rw [hrect]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + 4 * ε * u ^ 2 := by
    rw [hu_sq]
    exact Real.sq_sqrt (by positivity)
  have hlin_sq : (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 2 = 1 + 4 * ε * u ^ 2 := by
    nlinarith [hsq_rect]
  have hlin_nonneg : 0 ≤ 1 + 2 * ε * xFromChiH ε χ H ^ 2 := by positivity
  have hlin_eq : 1 + 2 * ε * xFromChiH ε χ H ^ 2 = s := by
    calc 1 + 2 * ε * xFromChiH ε χ H ^ 2
        = Real.sqrt ((1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 2) := (Real.sqrt_sq hlin_nonneg).symm
      _ = Real.sqrt (1 + 4 * ε * u ^ 2) := by rw [hlin_sq]
      _ = s := hs_eq
  have hrad_eq : 1 + ε * xFromChiH ε χ H ^ 2 = (1 + s) / 2 := by linarith
  rw [invAngularSpeed_eq_div, hlin_eq, hrad_eq]

/-- Joint smoothness of $(\chi, H) \mapsto a_\varepsilon(\chi, H)^{-1}$ on
$\mathbb{R} \times (0, \infty)$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_invAngularSpeed {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hx := contDiffOn_xFromChiH hε (n := n)
  have hrad : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ 1 + ε * xFromChiH ε p.1 p.2 ^ 2)
      (Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_const.add (contDiffOn_const.mul (hx.pow 2))
  have hden : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ 1 + 2 * ε * xFromChiH ε p.1 p.2 ^ 2)
      (Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_const.add (contDiffOn_const.mul (hx.pow 2))
  have hsqrt : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Real.sqrt (1 + ε * xFromChiH ε p.1 p.2 ^ 2))
      (Set.univ ×ˢ Set.Ioi 0) :=
    hrad.sqrt fun p _ ↦ by
      have hq : 0 ≤ ε * xFromChiH ε p.1 p.2 ^ 2 := mul_nonneg hε (sq_nonneg _)
      linarith
  have hdiv : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦
        Real.sqrt (1 + ε * xFromChiH ε p.1 p.2 ^ 2) / (1 + 2 * ε * xFromChiH ε p.1 p.2 ^ 2))
      (Set.univ ×ˢ Set.Ioi 0) :=
    hsqrt.div hden fun p _ ↦ by
      have hq : 0 ≤ ε * xFromChiH ε p.1 p.2 ^ 2 := mul_nonneg hε (sq_nonneg _)
      linarith
  exact hdiv.congr fun p _ ↦ invAngularSpeed_eq_div ε p.1 p.2

/-- Exact derivative of $H \mapsto a_\varepsilon(\chi, H)^{-1}$ for $\varepsilon \ge 0$ and
$H > 0$. -/
theorem hasDerivAt_H_invAngularSpeed {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (hH : 0 < H) :
    HasDerivAt (invAngularSpeed ε χ)
      (-(Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
        (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
          (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3))) H := by
  set y : ℝ → ℝ := fun h ↦ xFromChiH ε χ h ^ 2
  set y' : ℝ := 2 * Real.cos χ ^ 2 / (1 + 2 * ε * y H)
  have hy : HasDerivAt y y' H := hasDerivAt_H_xFromChiH_sq hε χ hH
  have h1pos : 0 < 1 + ε * y H := by positivity
  have h2pos : 0 < 1 + 2 * ε * y H := by positivity
  have hspos : 0 < Real.sqrt (1 + ε * y H) := Real.sqrt_pos.mpr h1pos
  have hnum : HasDerivAt (fun h ↦ Real.sqrt (1 + ε * y h))
      ((ε * y') / (2 * Real.sqrt (1 + ε * y H))) H :=
    ((hy.const_mul ε).const_add 1).sqrt h1pos.ne'
  have hden : HasDerivAt (fun h ↦ 1 + 2 * ε * y h) (2 * ε * y') H :=
    ((hy.const_mul (2 * ε)).const_add 1).congr_deriv (by ring)
  have hquot := hnum.div hden h2pos.ne'
  have hfun : ((fun h ↦ Real.sqrt (1 + ε * y h)) / fun h ↦ 1 + 2 * ε * y h) =
      invAngularSpeed ε χ :=
    funext fun h ↦ (invAngularSpeed_eq_div ε χ h).symm
  rw [hfun] at hquot
  refine hquot.congr_deriv ?_
  dsimp only [y, y']
  field_simp [hspos.ne', h2pos.ne']
  have hsq : Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) ^ 2 = 1 + ε * xFromChiH ε χ H ^ 2 :=
    Real.sq_sqrt h1pos.le
  rw [hsq]
  ring

/-- Period integral $T_\varepsilon(H) = \int_0^{2\pi} a_\varepsilon(\chi, H)^{-1}\, d\chi$. -/
def periodIntegral (ε H : ℝ) : ℝ :=
  ∫ χ in (0 : ℝ)..(2 * Real.pi), invAngularSpeed ε χ H

/-- Definitional unfolding of `periodIntegral`. -/
theorem periodIntegral_def (ε H : ℝ) :
    periodIntegral ε H = ∫ χ in (0 : ℝ)..(2 * Real.pi), invAngularSpeed ε χ H := rfl

/-- Angular frequency $c_\varepsilon(H) = 2\pi / T_\varepsilon(H)$. -/
def frequency (ε H : ℝ) : ℝ :=
  2 * Real.pi / periodIntegral ε H

/-- Definitional unfolding of `frequency`. -/
theorem frequency_def (ε H : ℝ) :
    frequency ε H = 2 * Real.pi / periodIntegral ε H := rfl

private lemma continuous_chi_invAngularSpeed {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    Continuous (fun χ : ℝ ↦ invAngularSpeed ε χ H) := by
  have hfun : (fun χ : ℝ ↦ invAngularSpeed ε χ H) =
      fun χ ↦ Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) / (1 + 2 * ε * xFromChiH ε χ H ^ 2) :=
    funext fun χ ↦ invAngularSpeed_eq_div ε χ H
  rw [hfun]
  have hx : Continuous (fun χ : ℝ ↦ xFromChiH ε χ H) :=
    (contDiff_rectifySpaceInv hε (n := ∞)).continuous.comp
      (continuous_const.mul Real.continuous_cos)
  have hne : ∀ χ : ℝ, 1 + 2 * ε * xFromChiH ε χ H ^ 2 ≠ 0 := fun χ ↦ by
    have hq : 0 ≤ ε * xFromChiH ε χ H ^ 2 := mul_nonneg hε (sq_nonneg _)
    linarith
  exact (Continuous.sqrt (continuous_const.add (continuous_const.mul (hx.pow 2)))).div
    (continuous_const.add (continuous_const.mul (hx.pow 2))) hne

/-- Upper bound $T_\varepsilon(H) \le 2\pi$ for $\varepsilon \ge 0$. -/
theorem periodIntegral_le_two_pi {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    periodIntegral ε H ≤ 2 * Real.pi := by
  rw [periodIntegral_def]
  have hi : IntervalIntegrable (fun χ ↦ invAngularSpeed ε χ H) volume 0 (2 * Real.pi) :=
    (continuous_chi_invAngularSpeed hε H).intervalIntegrable 0 (2 * Real.pi)
  calc ∫ χ in (0 : ℝ)..(2 * Real.pi), invAngularSpeed ε χ H
      ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hi intervalIntegrable_const
          fun χ _ ↦ invAngularSpeed_le_one hε χ H
    _ = 2 * Real.pi := by simp

/-- Lower bound $T_\varepsilon(H) \ge 2\pi / (1 + 4\varepsilon b)$ for $\varepsilon \ge 0$ and
$0 \le H \le b$. -/
theorem periodIntegral_ge_of_le {ε : ℝ} (hε : 0 ≤ ε) {H b : ℝ} (hH : 0 ≤ H) (hHb : H ≤ b) :
    2 * Real.pi / (1 + 4 * ε * b) ≤ periodIntegral ε H := by
  have hb : 0 ≤ b := hH.trans hHb
  have hden : 0 < 1 + 4 * ε * b := by positivity
  have hpt : ∀ χ : ℝ, (1 + 4 * ε * b)⁻¹ ≤ invAngularSpeed ε χ H := fun χ ↦ by
    have hax : |xFromChiH ε χ H| ≤ Real.sqrt (2 * H) := by
      rw [xFromChiH_apply]
      calc |rectifySpaceInv ε (Real.sqrt (2 * H) * Real.cos χ)|
          ≤ |Real.sqrt (2 * H) * Real.cos χ| := abs_rectifySpaceInv_le hε _
        _ = Real.sqrt (2 * H) * |Real.cos χ| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ Real.sqrt (2 * H) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one χ) (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * H) := mul_one _
    have hxsq : xFromChiH ε χ H ^ 2 ≤ 2 * b := by
      calc xFromChiH ε χ H ^ 2 = |xFromChiH ε χ H| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt (2 * H) ^ 2 := by nlinarith [abs_nonneg (xFromChiH ε χ H)]
        _ = 2 * H := Real.sq_sqrt (by linarith)
        _ ≤ 2 * b := by linarith
    have h1 : 1 ≤ Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [show 0 ≤ ε * xFromChiH ε χ H ^ 2 by positivity])
    have h2 : 1 + 2 * ε * xFromChiH ε χ H ^ 2 ≤ 1 + 4 * ε * b := by nlinarith
    have h2pos : 0 < 1 + 2 * ε * xFromChiH ε χ H ^ 2 := by positivity
    rw [invAngularSpeed_eq_div]
    calc (1 + 4 * ε * b)⁻¹ ≤ (1 + 2 * ε * xFromChiH ε χ H ^ 2)⁻¹ :=
          inv_anti₀ h2pos h2
      _ = 1 / (1 + 2 * ε * xFromChiH ε χ H ^ 2) := (one_div _).symm
      _ ≤ Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) / (1 + 2 * ε * xFromChiH ε χ H ^ 2) :=
          div_le_div_of_nonneg_right h1 h2pos.le
  rw [periodIntegral_def]
  have hi : IntervalIntegrable (fun χ ↦ invAngularSpeed ε χ H) volume 0 (2 * Real.pi) :=
    (continuous_chi_invAngularSpeed hε H).intervalIntegrable 0 (2 * Real.pi)
  calc 2 * Real.pi / (1 + 4 * ε * b)
      = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 + 4 * ε * b)⁻¹ := by
        simp [div_eq_mul_inv, mul_comm]
    _ ≤ ∫ χ in (0 : ℝ)..(2 * Real.pi), invAngularSpeed ε χ H :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const hi
          fun χ _ ↦ hpt χ

/-- Strict positivity $0 < T_\varepsilon(H)$ for $\varepsilon \ge 0$. -/
theorem periodIntegral_pos {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    0 < periodIntegral ε H := by
  rw [periodIntegral_def]
  exact intervalIntegral.integral_pos Real.two_pi_pos
    (continuous_chi_invAngularSpeed hε H).continuousOn
    (fun χ _ ↦ (invAngularSpeed_pos hε χ H).le)
    ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, invAngularSpeed_pos hε 0 H⟩

/-- Uniform lower bound $1 \le c_\varepsilon(H)$ for $\varepsilon \ge 0$. -/
theorem one_le_frequency {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    1 ≤ frequency ε H := by
  rw [frequency_def, one_le_div (periodIntegral_pos hε H)]
  exact periodIntegral_le_two_pi hε H

/-- Upper bound $c_\varepsilon(H) \le 1 + 4\varepsilon b$ for $\varepsilon \ge 0$ and
$0 \le H \le b$. -/
theorem frequency_le_of_le {ε : ℝ} (hε : 0 ≤ ε) {H b : ℝ} (hH : 0 ≤ H) (hHb : H ≤ b) :
    frequency ε H ≤ 1 + 4 * ε * b := by
  have hge := periodIntegral_ge_of_le hε hH hHb
  have hpos := periodIntegral_pos hε H
  have hb : 0 ≤ b := hH.trans hHb
  have hden : 0 < 1 + 4 * ε * b := by positivity
  rw [frequency_def, div_le_iff₀ hpos]
  have h2 := mul_le_mul_of_nonneg_left hge hden.le
  rw [mul_div_cancel₀ _ hden.ne'] at h2
  linarith

/-- Evaluation at $\varepsilon = 0$: $T_0(H) = 2\pi$. -/
@[simp]
theorem periodIntegral_eps_zero (H : ℝ) : periodIntegral 0 H = 2 * Real.pi := by
  simp [periodIntegral_def]

/-- Evaluation at $\varepsilon = 0$: $c_0(H) = 1$. -/
@[simp]
theorem frequency_eps_zero (H : ℝ) : frequency 0 H = 1 := by
  simp [frequency_def, Real.two_pi_pos.ne']

/-- Smoothness of $H \mapsto T_\varepsilon(H)$ on $(0, \infty)$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_periodIntegral {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (periodIntegral ε) (Set.Ioi 0) := by
  have hinv := (contDiffOn_invAngularSpeed hε (n := n)).comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), 2 * Real.pi]]) ↦ ⟨mem_univ _, hq.1⟩)
  exact hinv.parametric_intervalIntegral isOpen_Ioi

/-- Smoothness of $H \mapsto c_\varepsilon(H)$ on $(0, \infty)$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_frequency {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (frequency ε) (Set.Ioi 0) :=
  contDiffOn_const.div (contDiffOn_periodIntegral hε) fun H _ ↦
    (periodIntegral_pos hε H).ne'

private lemma hasDerivAt_integral_param {V : Set ℝ} (hV : IsOpen V) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 p.2) (V ×ˢ Set.univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ V) (a b : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in a..b, G x u) (∫ u in a..b, deriv (fun x ↦ G x u) x₀) x₀ := by
  have hVprod : IsOpen (V ×ˢ (Set.univ : Set ℝ)) := hV.prod isOpen_univ
  have hsub : {x₀} ×ˢ Set.uIcc a b ⊆ V ×ˢ (Set.univ : Set ℝ) := fun p hp ↦ by
    rcases p with ⟨x, u⟩
    have hx : x = x₀ := Set.mem_singleton_iff.mp hp.1
    rw [hx]
    exact ⟨hx₀, Set.mem_univ _⟩
  have hderiv := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hVprod hG hsub).2
  refine hderiv.congr_deriv (intervalIntegral.integral_congr fun u _ ↦ ?_)
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (x₀, u) :=
    (hG.differentiableOn one_ne_zero (x₀, u) ⟨hx₀, Set.mem_univ u⟩).differentiableAt
      (hVprod.mem_nhds ⟨hx₀, Set.mem_univ u⟩)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x₀
    ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ u))).deriv.symm

/-- Exact derivative of the period integral $T_\varepsilon(H)$ for $\varepsilon \ge 0$ and $H > 0$.
-/
theorem hasDerivAt_periodIntegral {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (hH : 0 < H) :
    HasDerivAt (periodIntegral ε)
      (-∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
          (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
            (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3)) H := by
  have hinv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_invAngularSpeed hε
  have hswap : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.2, q.1)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.2 p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hinv.comp hswap fun q hq ↦ ⟨Set.mem_univ _, hq.1⟩).congr fun _ _ ↦ rfl
  have hdt := hasDerivAt_integral_param (V := Set.Ioi (0 : ℝ)) isOpen_Ioi
    (G := fun h χ ↦ invAngularSpeed ε χ h) hG hH 0 (2 * Real.pi)
  have hper_eq : (fun h ↦ ∫ χ in (0 : ℝ)..(2 * Real.pi), invAngularSpeed ε χ h) =
      periodIntegral ε :=
    funext fun h ↦ (periodIntegral_def ε h).symm
  rw [hper_eq] at hdt
  refine hdt.congr_deriv ?_
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun χ _ ↦ (hasDerivAt_H_invAngularSpeed hε χ hH).deriv

/-- Exact derivative of the frequency $c_\varepsilon(H)$ (Eq. (4.1)) for $\varepsilon \ge 0$
and $H > 0$. -/
theorem hasDerivAt_frequency {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (hH : 0 < H) :
    HasDerivAt (frequency ε)
      ((frequency ε H ^ 2 / (2 * Real.pi)) *
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
            (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
              (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3)) H := by
  have hT := hasDerivAt_periodIntegral hε hH
  have hTpos : periodIntegral ε H ≠ 0 := (periodIntegral_pos hε H).ne'
  have hc := (hasDerivAt_const H (2 * Real.pi)).div hT hTpos
  have hfreq_eq : ((fun _ : ℝ ↦ 2 * Real.pi) / periodIntegral ε) = frequency ε :=
    funext fun h ↦ (frequency_def ε h).symm
  rw [hfreq_eq] at hc
  refine hc.congr_deriv ?_
  rw [frequency_def]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  generalize (∫ χ in (0 : ℝ)..(2 * Real.pi),
      Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
        (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
          (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3)) = J
  field_simp [hTpos, hpi]
  ring

/-- Uniform strict positivity of $c_\varepsilon'(H)$ on $[c_s, c_s^{-1}]$ for every
$\varepsilon > 0$ and $c_s > 0$. -/
theorem deriv_frequency_pos_on {cₛ ε : ℝ} (hc : 0 < cₛ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ H ∈ Set.Icc cₛ cₛ⁻¹, δ ≤ deriv (frequency ε) H := by
  set M_sq : ℝ := 2 * cₛ⁻¹
  set den : ℝ := Real.sqrt (1 + ε * M_sq) * (1 + 2 * ε * M_sq) ^ 3
  set m : ℝ := 3 * ε / den
  have hM_pos : 0 < M_sq := by positivity
  have h1 : 0 < 1 + ε * M_sq := by positivity
  have h2 : 0 < 1 + 2 * ε * M_sq := by positivity
  have hden_pos : 0 < den := mul_pos (Real.sqrt_pos.mpr h1) (pow_pos h2 3)
  have hm_pos : 0 < m := div_pos (by positivity) hden_pos
  refine ⟨m / 2, by linarith, fun H hH ↦ ?_⟩
  have hH_pos : 0 < H := lt_of_lt_of_le hc hH.1
  have hH_le : H ≤ cₛ⁻¹ := hH.2
  have hderiv_eq : deriv (frequency ε) H =
      (frequency ε H ^ 2 / (2 * Real.pi)) *
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
            (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
              (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3) :=
    (hasDerivAt_frequency hε.le hH_pos).deriv
  rw [hderiv_eq]
  have hpt : ∀ χ : ℝ,
      Real.cos χ ^ 2 * m ≤
        Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
          (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
            (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3) := fun χ ↦ by
    have hax : |xFromChiH ε χ H| ≤ Real.sqrt (2 * H) := by
      rw [xFromChiH_apply]
      calc |rectifySpaceInv ε (Real.sqrt (2 * H) * Real.cos χ)|
          ≤ |Real.sqrt (2 * H) * Real.cos χ| := abs_rectifySpaceInv_le hε.le _
        _ = Real.sqrt (2 * H) * |Real.cos χ| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ Real.sqrt (2 * H) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one χ) (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * H) := mul_one _
    have hxsq : xFromChiH ε χ H ^ 2 ≤ M_sq := by
      calc xFromChiH ε χ H ^ 2 = |xFromChiH ε χ H| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt (2 * H) ^ 2 := by nlinarith [abs_nonneg (xFromChiH ε χ H)]
        _ = 2 * H := Real.sq_sqrt (by linarith)
        _ ≤ 2 * cₛ⁻¹ := by linarith
    have hnum_ge : 3 * ε ≤ ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2) := by
      have hq : 0 ≤ 2 * ε ^ 2 * xFromChiH ε χ H ^ 2 := by positivity
      linarith
    have hs_le : Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) ≤ Real.sqrt (1 + ε * M_sq) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hp_le : (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3 ≤ (1 + 2 * ε * M_sq) ^ 3 := by
      have hbase : 1 + 2 * ε * xFromChiH ε χ H ^ 2 ≤ 1 + 2 * ε * M_sq := by nlinarith
      exact pow_le_pow_left₀ (by positivity) hbase 3
    have hden_le :
        Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) * (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3 ≤ den :=
      mul_le_mul hs_le hp_le (by positivity) (Real.sqrt_nonneg _)
    have hden_loc_pos :
        0 < Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) * (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by positivity) 3)
    have hfrac : m ≤
        ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2) /
          (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) * (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3) :=
      div_le_div₀ (by positivity) hnum_ge hden_loc_pos hden_le
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
  have hint_left : IntervalIntegrable (fun χ ↦ Real.cos χ ^ 2 * m) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).mul continuous_const).intervalIntegrable 0 (2 * Real.pi)
  have hint_right :
      IntervalIntegrable
        (fun χ ↦
          Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
            (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
              (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3))
        volume 0 (2 * Real.pi) := by
    have hx : Continuous (fun χ : ℝ ↦ xFromChiH ε χ H) :=
      (contDiff_rectifySpaceInv hε.le (n := ∞)).continuous.comp
        (continuous_const.mul Real.continuous_cos)
    have hne : ∀ χ : ℝ,
        Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) * (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3 ≠ 0 :=
      fun χ ↦ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by positivity) 3)).ne'
    exact Continuous.intervalIntegrable
      (((Real.continuous_cos.pow 2).mul
          (continuous_const.mul (continuous_const.add (continuous_const.mul (hx.pow 2))))).div
        ((Continuous.sqrt (continuous_const.add (continuous_const.mul (hx.pow 2)))).mul
          ((continuous_const.add (continuous_const.mul (hx.pow 2))).pow 3)) hne)
      0 (2 * Real.pi)
  have hint_mono :
      Real.pi * m ≤
        ∫ χ in (0 : ℝ)..(2 * Real.pi),
          Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
            (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
              (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3) := by
    have hcos_int : (∫ χ in (0 : ℝ)..(2 * Real.pi), Real.cos χ ^ 2 * m) = Real.pi * m := by
      rw [intervalIntegral.integral_mul_const, integral_cos_sq]
      simp [Real.sin_two_pi]
    rw [← hcos_int]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_left hint_right
      fun χ _ ↦ hpt χ
  have hfreq_ge : 1 / (2 * Real.pi) ≤ frequency ε H ^ 2 / (2 * Real.pi) := by
    have hf1 := one_le_frequency hε.le H
    exact div_le_div_of_nonneg_right (by nlinarith) Real.two_pi_pos.le
  calc m / 2 = (1 / (2 * Real.pi)) * (Real.pi * m) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ (frequency ε H ^ 2 / (2 * Real.pi)) *
          ∫ χ in (0 : ℝ)..(2 * Real.pi),
            Real.cos χ ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε χ H ^ 2)) /
              (Real.sqrt (1 + ε * xFromChiH ε χ H ^ 2) *
                (1 + 2 * ε * xFromChiH ε χ H ^ 2) ^ 3) :=
        mul_le_mul hfreq_ge hint_mono (by positivity) (by positivity)

/-- Uniform positive lower bound on $\inf_{H \in [c_s, c_s^{-1}]} |c_\varepsilon'(H)|$ for
$0 < c_s \le 1$ and $\varepsilon \in (0, \varepsilon_0]$. -/
theorem lem_c_prime_bound {cₛ : ℝ} (hc_pos : 0 < cₛ) (hc_le : cₛ ≤ 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ δ > 0,
      δ ≤ sInf ((fun H ↦ |deriv (frequency ε) H|) '' Set.Icc cₛ cₛ⁻¹) ∧
        ∀ H ∈ Set.Icc cₛ cₛ⁻¹, δ ≤ |deriv (frequency ε) H| := by
  refine ⟨1, one_pos, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := deriv_frequency_pos_on hc_pos hε.1
  refine ⟨δ, hδ_pos, ?_, fun H hH ↦ ?_⟩
  · have hne : ((fun H ↦ |deriv (frequency ε) H|) '' Set.Icc cₛ cₛ⁻¹).Nonempty := by
      refine ⟨|deriv (frequency ε) cₛ|, cₛ, ⟨le_rfl, ?_⟩, rfl⟩
      exact le_trans hc_le ((one_le_inv₀ hc_pos).mpr hc_le)
    refine le_csInf hne ?_
    rintro _ ⟨H, hH, rfl⟩
    have hHδ := hδ H hH
    dsimp only
    rw [abs_of_pos (lt_of_lt_of_le hδ_pos hHδ)]
    exact hHδ
  · have hHδ := hδ H hH
    rw [abs_of_pos (lt_of_lt_of_le hδ_pos hHδ)]
    exact hHδ

/-- Discrepancy at $\varepsilon = 0$ when omitting the factor of $1 / \sqrt{2}$ in
$\sqrt{\Phi_0(x)} / |\Phi_0'(x)|$: the resulting effective frequency is $\sqrt{2}$, differing from
the true harmonic-oscillator frequency $c_0(H) = 1$. -/
theorem section3_eps_zero_paper_speed_discrepancy {H : ℝ} (hH : 0 < H) :
    2 * Real.pi /
      (∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (confiningPotential 0 (xFromChiH 0 χ H)) /
          |confiningPotentialDeriv 0 (xFromChiH 0 χ H)|) = Real.sqrt 2 ∧
      Real.sqrt 2 ≠ frequency 0 H := by
  have hae : (fun χ : ℝ ↦
      Real.sqrt (confiningPotential 0 (xFromChiH 0 χ H)) /
        |confiningPotentialDeriv 0 (xFromChiH 0 χ H)|) =ᵐ[volume]
      fun _ ↦ (Real.sqrt 2)⁻¹ := by
    have hnull : volume {χ : ℝ | Real.cos χ = 0} = 0 := by
      have hsub : {χ : ℝ | Real.cos χ = 0} ⊆
          Set.range (fun k : ℤ ↦ (2 * (k : ℝ) + 1) * Real.pi / 2) := by
        intro χ hχ
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hχ
        exact ⟨k, hk.symm⟩
      exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
    have hae_cos : ∀ᵐ χ : ℝ, Real.cos χ ≠ 0 := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae_cos] with χ hcos
    have hx_eq : xFromChiH 0 χ H = Real.sqrt (2 * H) * Real.cos χ := by simp
    have hx_ne : xFromChiH 0 χ H ≠ 0 := by
      rw [hx_eq]
      exact mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' hcos
    rw [confiningPotential_apply, confiningPotentialDeriv_apply]
    simp only [zero_mul, zero_div, add_zero, mul_zero]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hax : |xFromChiH 0 χ H| ≠ 0 := abs_ne_zero.mpr hx_ne
    field_simp [hax]
  have hint_eq : (∫ χ in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (confiningPotential 0 (xFromChiH 0 χ H)) /
        |confiningPotentialDeriv 0 (xFromChiH 0 χ H)|) =
      2 * Real.pi * (Real.sqrt 2)⁻¹ := by
    rw [intervalIntegral.integral_congr_ae (hae.mono fun χ hχ _ ↦ hχ)]
    simp [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hint_eq]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi, hs2]
  · rw [frequency_eps_zero]
    intro hsqrt
    have h2 : Real.sqrt 2 ^ 2 = (1 : ℝ) ^ 2 := by rw [hsqrt]
    rw [Real.sq_sqrt (by norm_num)] at h2
    norm_num at h2

end AngularSpeedAndFrequency

/-! ### 4. Canonical Angle Coordinate Q_ε(χ, H) -/

section AngleCoordinate

/-- Canonical action-angle angle coordinate
$Q_\varepsilon(\chi, H) = c_\varepsilon(H) \int_0^\chi a_\varepsilon(\eta, H)^{-1}\, d\eta$. -/
def angleFromChi (ε χ H : ℝ) : ℝ :=
  frequency ε H * ∫ η in (0 : ℝ)..χ, invAngularSpeed ε η H

/-- Definitional unfolding of `angleFromChi`. -/
theorem angleFromChi_def (ε χ H : ℝ) :
    angleFromChi ε χ H = frequency ε H * ∫ η in (0 : ℝ)..χ, invAngularSpeed ε η H := rfl

@[simp, grind =]
theorem angleFromChi_apply (ε χ H : ℝ) :
    angleFromChi ε χ H = frequency ε H * ∫ η in (0 : ℝ)..χ, invAngularSpeed ε η H := rfl

/-- Normalization at the origin: $Q_\varepsilon(0, H) = 0$. -/
theorem angleFromChi_zero (ε H : ℝ) : angleFromChi ε 0 H = 0 := by
  simp

/-- Evaluation at $\varepsilon = 0$: $Q_0(\chi, H) = \chi$ for $H > 0$. -/
theorem angleFromChi_eps_zero (χ : ℝ) {H : ℝ} (_hH : 0 < H) : angleFromChi 0 χ H = χ := by
  simp

/-- Oddness of $Q_\varepsilon(\chi, H)$ in $\chi$:
$Q_\varepsilon(-\chi, H) = -Q_\varepsilon(\chi, H)$. -/
theorem angleFromChi_neg (ε χ H : ℝ) : angleFromChi ε (-χ) H = -angleFromChi ε χ H := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := χ)
    (fun η ↦ invAngularSpeed ε η H)
  have heven : (∫ η in (0 : ℝ)..χ, invAngularSpeed ε (-η) H) =
      ∫ η in (0 : ℝ)..χ, invAngularSpeed ε η H :=
    intervalIntegral.integral_congr fun η _ ↦ invAngularSpeed_neg ε η H
  rw [heven, neg_zero, intervalIntegral.integral_symm 0 (-χ)] at hcomp
  rw [angleFromChi_apply, angleFromChi_apply, show (∫ η in (0 : ℝ)..(-χ), invAngularSpeed ε η H) =
    -∫ η in (0 : ℝ)..χ, invAngularSpeed ε η H by linarith [hcomp], mul_neg]

/-- Period shift $Q_\varepsilon(\chi + 2\pi, H) = Q_\varepsilon(\chi, H) + 2\pi$ for
$\varepsilon \ge 0$. -/
theorem angleFromChi_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    angleFromChi ε (χ + 2 * Real.pi) H = angleFromChi ε χ H + 2 * Real.pi := by
  have hc : Continuous (fun η ↦ invAngularSpeed ε η H) :=
    continuous_chi_invAngularSpeed hε H
  have hper : Function.Periodic (fun η ↦ invAngularSpeed ε η H) (2 * Real.pi) :=
    fun η ↦ invAngularSpeed_add_two_pi ε η H
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 χ)
    (hc.intervalIntegrable (μ := volume) χ (χ + 2 * Real.pi))
  have hshift : (∫ η in χ..(χ + 2 * Real.pi), invAngularSpeed ε η H) = periodIntegral ε H := by
    simpa [periodIntegral_def] using hper.intervalIntegral_add_eq χ 0
  rw [angleFromChi_apply, angleFromChi_apply, ← hadj, hshift, mul_add, frequency_def]
  have hT : periodIntegral ε H ≠ 0 := (periodIntegral_pos hε H).ne'
  rw [div_mul_cancel₀ _ hT]

/-- Half-period shift $Q_\varepsilon(\chi + \pi, H) = Q_\varepsilon(\chi, H) + \pi$ for
$\varepsilon \ge 0$. -/
theorem angleFromChi_add_pi {ε : ℝ} (hε : 0 ≤ ε) (χ H : ℝ) :
    angleFromChi ε (χ + Real.pi) H = angleFromChi ε χ H + Real.pi := by
  have hc : Continuous (fun η ↦ invAngularSpeed ε η H) :=
    continuous_chi_invAngularSpeed hε H
  have hper : Function.Periodic (fun η ↦ invAngularSpeed ε η H) Real.pi :=
    fun η ↦ invAngularSpeed_add_pi ε η H
  have hadj_2pi : periodIntegral ε H =
      (∫ η in (0 : ℝ)..Real.pi, invAngularSpeed ε η H) +
        (∫ η in Real.pi..(Real.pi + Real.pi), invAngularSpeed ε η H) := by
    rw [periodIntegral_def, show (2 * Real.pi : ℝ) = Real.pi + Real.pi by ring]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 Real.pi)
      (hc.intervalIntegrable (μ := volume) Real.pi (Real.pi + Real.pi))).symm
  have hshift_pi : (∫ η in Real.pi..(Real.pi + Real.pi), invAngularSpeed ε η H) =
      ∫ η in (0 : ℝ)..Real.pi, invAngularSpeed ε η H := by
    simpa using hper.intervalIntegral_add_eq Real.pi 0
  have hhalf : (∫ η in (0 : ℝ)..Real.pi, invAngularSpeed ε η H) = periodIntegral ε H / 2 := by
    linarith [hadj_2pi, hshift_pi]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 χ)
    (hc.intervalIntegrable (μ := volume) χ (χ + Real.pi))
  have hshift : (∫ η in χ..(χ + Real.pi), invAngularSpeed ε η H) = periodIntegral ε H / 2 := by
    rw [← hhalf]
    simpa using hper.intervalIntegral_add_eq χ 0
  rw [angleFromChi_apply, angleFromChi_apply, ← hadj, hshift, mul_add, frequency_def]
  have hT : periodIntegral ε H ≠ 0 := (periodIntegral_pos hε H).ne'
  field_simp [hT]

/-- Quarter-period value $Q_\varepsilon(\pi / 2, H) = \pi / 2$ for $\varepsilon \ge 0$. -/
theorem angleFromChi_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    angleFromChi ε (Real.pi / 2) H = Real.pi / 2 := by
  have h1 := angleFromChi_add_pi hε (-(Real.pi / 2)) H
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, angleFromChi_neg] at h1
  linarith

/-- Negative quarter-period value $Q_\varepsilon(-\pi / 2, H) = -\pi / 2$ for
$\varepsilon \ge 0$. -/
theorem angleFromChi_neg_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    angleFromChi ε (-(Real.pi / 2)) H = -(Real.pi / 2) := by
  rw [angleFromChi_neg, angleFromChi_pi_div_two hε H]

/-- Half-period value $Q_\varepsilon(\pi, H) = \pi$ for $\varepsilon \ge 0$. -/
theorem angleFromChi_pi {ε : ℝ} (hε : 0 ≤ ε) (H : ℝ) :
    angleFromChi ε Real.pi H = Real.pi := by
  simpa using angleFromChi_add_pi hε 0 H

/-- Exact derivative $\partial_\chi Q_\varepsilon(\chi, H) = c_\varepsilon(H)
a_\varepsilon(\chi, H)^{-1}$ for $\varepsilon \ge 0$ and $H > 0$. -/
theorem hasDerivAt_chi_angleFromChi {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {H : ℝ} (_hH : 0 < H) :
    HasDerivAt (fun η ↦ angleFromChi ε η H) (frequency ε H * invAngularSpeed ε χ H) χ := by
  have hint := ((continuous_chi_invAngularSpeed hε H).integral_hasStrictDerivAt 0 χ).hasDerivAt
  simpa [angleFromChi_apply] using hint.const_mul (frequency ε H)

/-- Strict monotonicity of $\chi \mapsto Q_\varepsilon(\chi, H)$ on $\mathbb{R}$ for
$\varepsilon \ge 0$ and $H > 0$. -/
theorem strictMono_angleFromChi {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (hH : 0 < H) :
    StrictMono (fun χ ↦ angleFromChi ε χ H) := by
  refine strictMono_of_hasDerivAt_pos (fun χ ↦ hasDerivAt_chi_angleFromChi hε χ hH) fun χ ↦ ?_
  have hf : 0 < frequency ε H := lt_of_lt_of_le zero_lt_one (one_le_frequency hε H)
  exact mul_pos hf (invAngularSpeed_pos hε χ H)

/-- Asymptotic divergence $Q_\varepsilon(\chi, H) \to +\infty$ as $\chi \to +\infty$ for
$\varepsilon \ge 0$ and $H > 0$. -/
theorem tendsto_angleFromChi_atTop {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (_hH : 0 < H) :
    Tendsto (fun χ ↦ angleFromChi ε χ H) atTop atTop := by
  have hper : Function.Periodic (fun η ↦ invAngularSpeed ε η H) (2 * Real.pi) :=
    fun η ↦ invAngularSpeed_add_two_pi ε η H
  have hint : IntervalIntegrable (fun η ↦ invAngularSpeed ε η H) volume 0 (2 * Real.pi) :=
    (continuous_chi_invAngularSpeed hε H).intervalIntegrable 0 (2 * Real.pi)
  have ht := hper.tendsto_atTop_intervalIntegral_of_pos' hint
    (fun η ↦ invAngularSpeed_pos hε η H) Real.two_pi_pos
  have hf : 0 < frequency ε H := lt_of_lt_of_le zero_lt_one (one_le_frequency hε H)
  simpa [angleFromChi_apply] using ht.const_mul_atTop hf

/-- Asymptotic divergence $Q_\varepsilon(\chi, H) \to -\infty$ as $\chi \to -\infty$ for
$\varepsilon \ge 0$ and $H > 0$. -/
theorem tendsto_angleFromChi_atBot {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (_hH : 0 < H) :
    Tendsto (fun χ ↦ angleFromChi ε χ H) atBot atBot := by
  have hper : Function.Periodic (fun η ↦ invAngularSpeed ε η H) (2 * Real.pi) :=
    fun η ↦ invAngularSpeed_add_two_pi ε η H
  have hint : IntervalIntegrable (fun η ↦ invAngularSpeed ε η H) volume 0 (2 * Real.pi) :=
    (continuous_chi_invAngularSpeed hε H).intervalIntegrable 0 (2 * Real.pi)
  have ht := hper.tendsto_atBot_intervalIntegral_of_pos' hint
    (fun η ↦ invAngularSpeed_pos hε η H) Real.two_pi_pos
  have hf : 0 < frequency ε H := lt_of_lt_of_le zero_lt_one (one_le_frequency hε H)
  simpa [angleFromChi_apply] using ht.const_mul_atBot hf

/-- Joint smoothness of $(\chi, H) \mapsto Q_\varepsilon(\chi, H)$ on
$\mathbb{R} \times (0, \infty)$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_angleFromChi {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hmap : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 * q.1.1, q.1.2)) :=
    (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hinv_base : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_invAngularSpeed hε
  have hmap_on : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 * q.1.1, q.1.2))
      (((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ×ˢ [[(0 : ℝ), 1]]) :=
    (hmap.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hinv : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ invAngularSpeed ε (q.2 * q.1.1) q.1.2)
      (((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ×ˢ [[(0 : ℝ), 1]]) :=
    (hinv_base.comp hmap_on fun q hq ↦ ⟨mem_univ _, hq.1.2⟩).congr fun _ _ ↦ rfl
  have hint : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, invAngularSpeed ε (θ * p.1) p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    hinv.parametric_intervalIntegral hU
  have hprim : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..p.1, invAngularSpeed ε η p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    refine (contDiffOn_fst.mul hint).congr fun p _ ↦ ?_
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (fun η ↦ invAngularSpeed ε η p.2) p.1).symm
  have hfreq : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ frequency ε p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    (contDiffOn_frequency hε (n := n)).comp contDiffOn_snd fun _ hp ↦ hp.2
  exact (hfreq.mul hprim).congr fun p _ ↦ (angleFromChi_apply ε p.1 p.2).symm

/-- Vanishing of the energy derivative of $Q_\varepsilon(\pi / 2, H)$ for $\varepsilon \ge 0$
and $H > 0$. -/
theorem deriv_H_angleFromChi_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ} (_hH : 0 < H) :
    deriv (fun h ↦ angleFromChi ε (Real.pi / 2) h) H = 0 := by
  have hconst : (fun h ↦ angleFromChi ε (Real.pi / 2) h) = fun _ ↦ Real.pi / 2 :=
    funext fun h ↦ angleFromChi_pi_div_two hε h
  rw [hconst, deriv_const]

end AngleCoordinate

end Papers.arxiv_2109_12402
