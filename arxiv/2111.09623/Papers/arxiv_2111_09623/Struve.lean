module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Struve Functions $\mathbf{H}_\nu$ and $\mathbf{K}_\nu$ on the Slit Plane

This module develops in Lean with standard axioms the complex-analytic theory of Struve's
function $\mathbf{H}_\nu(z)$ and the Struve–Weber difference
$\mathbf{K}_\nu(z) = \mathbf{H}_\nu(z) - Y_\nu(z)$:

1. Power-series definition of $\mathbf{H}_\nu(z)$ and factorization
   $\mathbf{H}_\nu(z) = (z / 2)^{\nu + 1} \Phi_\nu(-(z / 2)^2)$ via `Complex.modStruveLCore`.
2. Holomorphy in $z$ on `Complex.slitPlane` and entireness in the complex order
   $\nu \in \mathbb{C}$.
3. Three-term contiguous recurrence, complex differentiation formulas, and the inhomogeneous
   Bessel differential equation on `Complex.slitPlane`.

## Main declarations

* `Papers.arxiv_2111_09623.struveH`, `Papers.arxiv_2111_09623.struveK`,
  `Papers.arxiv_2111_09623.struveH_def`, `Papers.arxiv_2111_09623.struveK_def`.
* `Papers.arxiv_2111_09623.hasSum_struveH`, `Papers.arxiv_2111_09623.struveH_eq_cpow_mul_core`.
* `Papers.arxiv_2111_09623.analyticAt_struveH`,
  `Papers.arxiv_2111_09623.analyticOnNhd_struveH`,
  `Papers.arxiv_2111_09623.analyticOnNhd_struveK`,
  `Papers.arxiv_2111_09623.analyticOnNhd_struveH_order`,
  `Papers.arxiv_2111_09623.analyticOnNhd_struveK_order`.
* `Papers.arxiv_2111_09623.struveH_sub_add_struveH_add`,
  `Papers.arxiv_2111_09623.hasDerivAt_struveH`,
  `Papers.arxiv_2111_09623.hasDerivAt_struveK`,
  `Papers.arxiv_2111_09623.sq_mul_deriv_deriv_struveH_add`,
  `Papers.arxiv_2111_09623.sq_mul_deriv_deriv_struveK_add`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (``,
  lines 300–305): Struve functions $\mathbf{H}_\nu$ and $\mathbf{K}_\nu$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-- Struve's function $\mathbf{H}_\nu(z)$ of complex order $\nu$ and complex argument $z$, defined
by its alternating power series
$\sum_{m=0}^\infty (-1)^m (z / 2)^{2 m + \nu + 1} /
(\Gamma(m + 3 / 2)\,\Gamma(m + \nu + 3 / 2))$. -/
noncomputable def struveH (ν z : ℂ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
    (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2))

/-- Unfolding formula for `struveH`. -/
theorem struveH_def (ν z : ℂ) :
    struveH ν z =
      ∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
        (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2)) := by
  rfl

/-- The Struve–Weber difference function $\mathbf{K}_\nu(z) = \mathbf{H}_\nu(z) - Y_\nu(z)$. -/
noncomputable def struveK (ν z : ℂ) : ℂ :=
  struveH ν z - Complex.besselY ν z

/-- Unfolding formula for `struveK`. -/
theorem struveK_def (ν z : ℂ) :
    struveK ν z = struveH ν z - Complex.besselY ν z := by
  rfl

private lemma hasSum_struveH_of_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2)))
      ((z / 2) ^ (ν + 1) * Complex.modStruveLCore ν (-(z / 2) ^ 2)) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine ((Complex.hasSum_modStruveLCore ν (-(z / 2) ^ 2)).mul_left
    ((z / 2) ^ (ν + 1))).congr_fun fun m ↦ ?_
  rw [show 2 * (m : ℂ) + ν + 1 = (ν + 1) + ((2 * m : ℕ) : ℂ) by push_cast; ring,
    Complex.cpow_add (ν + 1) ((2 * m : ℕ) : ℂ) hz2, Complex.cpow_natCast, pow_mul,
    show (-(z / 2) ^ 2) ^ m = (-1 : ℂ) ^ m * ((z / 2) ^ 2) ^ m by
      rw [show -(z / 2) ^ 2 = (-1 : ℂ) * (z / 2) ^ 2 by ring, mul_pow]]
  ring

/-- Unconditional convergence of the power series defining `struveH ν z`. -/
theorem hasSum_struveH (ν z : ℂ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2)))
      (struveH ν z) := by
  rw [struveH_def]; refine Summable.hasSum ?_
  rcases eq_or_ne z 0 with rfl | hz
  · let s : Set ℕ := {m : ℕ | (-1 : ℂ) ^ m * (0 / 2 : ℂ) ^ (2 * (m : ℂ) + ν + 1) /
      (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2)) ≠ 0}
    have hsub : s.Subsingleton := fun m₁ hm₁ m₂ hm₂ ↦ by
      have he (m : ℕ) (hm : m ∈ s) : 2 * (m : ℂ) + ν + 1 = 0 := by
        by_contra hne; exact hm (by simp [zero_div, Complex.zero_cpow hne])
      exact Nat.cast_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        (by linear_combination he m₁ hm₁ - he m₂ hm₂))
    exact summable_of_ne_finset_zero (s := hsub.finite.toFinset) fun m hm ↦ by
      by_contra hne; exact hm (hsub.finite.mem_toFinset.mpr hne)
  · exact (hasSum_struveH_of_ne_zero ν hz).summable

/-- Factorization $\mathbf{H}_\nu(z) = (z / 2)^{\nu + 1} \Phi_\nu(-(z / 2)^2)$ in terms of the
entire regularized hypergeometric core `Complex.modStruveLCore` for $z \ne 0$. -/
theorem struveH_eq_cpow_mul_core (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveH ν z = (z / 2) ^ (ν + 1) * Complex.modStruveLCore ν (-(z / 2) ^ 2) :=
  (hasSum_struveH ν z).unique (hasSum_struveH_of_ne_zero ν hz)

/-- `struveH ν` is complex-analytic at every $z \in \mathrm{slitPlane}$. -/
@[fun_prop]
theorem analyticAt_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (struveH ν) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (w / 2) ^ (ν + 1)) z :=
    (analyticAt_id.div analyticAt_const two_ne_zero).cpow analyticAt_const
      (by simpa [Complex.slitPlane] using hz)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.modStruveLCore ν (-(w / 2) ^ 2)) z :=
    (Complex.analyticAt_modStruveLCore ν _).comp
      (((analyticAt_id.div analyticAt_const two_ne_zero).pow 2).neg)
  refine (h1.mul h2).congr ?_
  filter_upwards [eventually_ne_nhds (Complex.slitPlane_ne_zero hz)] with w hw
  exact (struveH_eq_cpow_mul_core ν hw).symm

/-- `struveH ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_struveH (ν : ℂ) : AnalyticOnNhd ℂ (struveH ν) Complex.slitPlane :=
  fun _ hz ↦ analyticAt_struveH ν hz

/-- `struveK ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_struveK (ν : ℂ) : AnalyticOnNhd ℂ (struveK ν) Complex.slitPlane :=
  (analyticOnNhd_struveH ν).sub (Complex.analyticOnNhd_besselY ν)

private noncomputable def struveHOrderTerm (z : ℂ) (m : ℕ) (ν : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
    (Complex.Gamma ((m : ℂ) + 3 / 2) * Complex.Gamma ((m : ℂ) + ν + 3 / 2))

private lemma struveHOrderTerm_eq (z : ℂ) (m : ℕ) (ν : ℂ) :
    struveHOrderTerm z m ν =
      ((-1 : ℂ) ^ m / Complex.Gamma ((m : ℂ) + 3 / 2)) *
        (z / 2) ^ (2 * (m : ℂ) + ν + 1) *
        (Complex.Gamma ((m : ℂ) + ν + 3 / 2))⁻¹ := by
  simp only [struveHOrderTerm]; ring

private lemma differentiable_struveHOrderTerm {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    Differentiable ℂ (struveHOrderTerm z m) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have heq : struveHOrderTerm z m = fun ν : ℂ ↦
      ((-1 : ℂ) ^ m / Complex.Gamma ((m : ℂ) + 3 / 2)) *
        (z / 2) ^ (2 * (m : ℂ) + ν + 1) *
        (Complex.Gamma ((m : ℂ) + ν + 3 / 2))⁻¹ :=
    funext (struveHOrderTerm_eq z m)
  rw [heq]
  refine ((differentiable_const _).mul ?_).mul ?_
  · exact ((differentiable_const _ |>.add differentiable_id).add
      (differentiable_const _)).const_cpow (Or.inl hz2)
  · exact Complex.differentiable_one_div_Gamma.comp
      ((differentiable_const _ |>.add differentiable_id).add (differentiable_const _))

private lemma exists_summable_bound_struveHOrderTerm {z : ℂ} (hz : z ≠ 0) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (m : ℕ) (ν : ℂ), ν ∈ Metric.ball 0 R →
      ‖struveHOrderTerm z m ν‖ ≤ u m := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set N : ℕ := ⌈max R 0⌉₊ + 1
  have hN_max : max R 0 ≤ (N : ℝ) :=
    (Nat.le_ceil (max R 0)).trans (by exact_mod_cast Nat.le_succ ⌈max R 0⌉₊)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  have hne : (Metric.closedBall (0 : ℂ) (max R 0)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨ν₀, -, hC₀⟩ := hcomp.exists_isMaxOn hne
    (show Continuous (fun ν : ℂ ↦ ‖(Complex.Gamma ((N : ℂ) + ν + 3 / 2))⁻¹‖) from
      (Complex.differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.add continuous_id).add continuous_const)).norm).continuousOn
  set C₀ : ℝ := ‖(Complex.Gamma ((N : ℂ) + ν₀ + 3 / 2))⁻¹‖
  have hM : ∀ m : ℕ, ∃ M : ℝ, ∀ ν ∈ Metric.closedBall (0 : ℂ) (max R 0),
      ‖struveHOrderTerm z m ν‖ ≤ M := fun m ↦ by
    obtain ⟨w, -, hw⟩ := hcomp.exists_isMaxOn hne
      ((differentiable_struveHOrderTerm hz m).continuous.norm.continuousOn)
    exact ⟨‖struveHOrderTerm z m w‖, fun ν hν ↦ hw hν⟩
  choose M hM_spec using hM
  set E : ℝ := Real.exp ((max R 0 + 1) * ‖Complex.log (z / 2)‖)
  set K : ℝ := C₀ * E * ‖(Complex.Gamma (3 / 2 : ℂ))⁻¹‖
  refine ⟨fun m ↦ (if m < N then max (M m) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ m / m.factorial,
    ?_, fun m ν hν ↦ ?_⟩
  · refine Summable.add ?_ ?_
    · refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      simp [not_lt.mpr hm]
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left K
  · have hν_mem : ν ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hν
      exact hν.le.trans (le_max_left R 0)
    by_cases hm : m < N
    · have hK : 0 ≤ K * (‖z / 2‖ ^ 2) ^ m / m.factorial := by positivity
      calc ‖struveHOrderTerm z m ν‖
          ≤ M m := hM_spec m ν hν_mem
        _ ≤ max (M m) 0 := le_max_left _ _
        _ ≤ (if m < N then max (M m) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ m / m.factorial := by
          simp only [hm, ↓reduceIte]; linarith
    · push Not at hm
      have hν_norm : ‖ν‖ ≤ max R 0 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hν_mem
      have hre : 1 ≤ ((N : ℂ) + ν + 3 / 2).re := by
        have h32 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
        simp only [Complex.add_re, Complex.natCast_re, h32]
        linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm ν).trans hν_norm), hN_max]
      have hgam_ν : ‖(Complex.Gamma ((m : ℂ) + ν + 3 / 2))⁻¹‖ ≤ C₀ := by
        have hshift : (m : ℂ) + ν + 3 / 2 = ((N : ℂ) + ν + 3 / 2) + ((m - N : ℕ) : ℂ) := by
          push_cast [hm]; ring
        rw [hshift]
        refine (Complex.norm_inv_Gamma_add_natCast_le hre (m - N)).trans ?_
        have hfac1 : (1 : ℝ) ≤ ((m - N).factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
        exact (div_le_self (norm_nonneg _) hfac1).trans (hC₀ hν_mem)
      have hre32 : 1 ≤ (3 / 2 : ℂ).re := by norm_num
      have hgam_m : ‖(Complex.Gamma ((m : ℂ) + 3 / 2))⁻¹‖ ≤
          ‖(Complex.Gamma (3 / 2 : ℂ))⁻¹‖ / m.factorial := by
        rw [add_comm (m : ℂ) (3 / 2 : ℂ)]
        exact Complex.norm_inv_Gamma_add_natCast_le hre32 m
      have hpow_eq : (z / 2) ^ (2 * (m : ℂ) + ν + 1) = (z / 2) ^ (2 * m) * (z / 2) ^ (ν + 1) := by
        rw [show 2 * (m : ℂ) + ν + 1 = ((2 * m : ℕ) : ℂ) + (ν + 1) by push_cast; ring,
          Complex.cpow_add _ _ hz2, Complex.cpow_natCast]
      have hcpow_le : ‖(z / 2) ^ (ν + 1)‖ ≤ E := by
        rw [Complex.cpow_def_of_ne_zero hz2, Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (Complex.log (z / 2) * (ν + 1)).re
            ≤ ‖Complex.log (z / 2) * (ν + 1)‖ := Complex.re_le_norm _
          _ = ‖ν + 1‖ * ‖Complex.log (z / 2)‖ := by rw [norm_mul, mul_comm]
          _ ≤ (max R 0 + 1) * ‖Complex.log (z / 2)‖ := by
            gcongr
            exact (norm_add_le ν 1).trans (by simpa using add_le_add_right hν_norm 1)
      rw [struveHOrderTerm_eq, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        one_div, hpow_eq, norm_mul, norm_pow, pow_mul]
      have hmain : ‖Complex.Gamma ((m : ℂ) + 3 / 2)‖⁻¹ * ((‖z / 2‖ ^ 2) ^ m * ‖(z / 2) ^ (ν + 1)‖) *
          ‖(Complex.Gamma ((m : ℂ) + ν + 3 / 2))⁻¹‖ ≤ K * (‖z / 2‖ ^ 2) ^ m / m.factorial := by
        rw [← norm_inv]
        calc ‖(Complex.Gamma ((m : ℂ) + 3 / 2))⁻¹‖ * ((‖z / 2‖ ^ 2) ^ m * ‖(z / 2) ^ (ν + 1)‖) *
              ‖(Complex.Gamma ((m : ℂ) + ν + 3 / 2))⁻¹‖
            ≤ (‖(Complex.Gamma (3 / 2 : ℂ))⁻¹‖ / m.factorial) * ((‖z / 2‖ ^ 2) ^ m * E) * C₀ := by
              gcongr
          _ = K * (‖z / 2‖ ^ 2) ^ m / m.factorial := by simp only [K]; ring
      simp only [not_lt.mpr hm, ↓reduceIte, zero_add]
      exact hmain

/-- For every fixed $z \ne 0$, the order map $\nu \mapsto \mathbf{H}_\nu(z)$ is complex-analytic
on all of $\mathbb{C}$. -/
@[fun_prop]
theorem analyticOnNhd_struveH_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ struveH ν z) univ := by
  have hdiff : DifferentiableOn ℂ (fun ν : ℂ ↦ struveH ν z) univ := fun ν₀ _ ↦ by
    obtain ⟨u, hu, hbound⟩ := exists_summable_bound_struveHOrderTerm hz (‖ν₀‖ + 1)
    have hev : (fun ν : ℂ ↦ struveH ν z) = fun ν ↦ ∑' m : ℕ, struveHOrderTerm z m ν :=
      funext fun ν ↦ (hasSum_struveH ν z).tsum_eq.symm
    rw [hev]
    have hd := Complex.differentiableOn_tsum_of_summable_norm hu
      (fun m ↦ (differentiable_struveHOrderTerm hz m).differentiableOn) Metric.isOpen_ball hbound
    exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

/-- For every fixed $z \ne 0$, the order map $\nu \mapsto \mathbf{K}_\nu(z)$ is complex-analytic
on all of $\mathbb{C}$. -/
@[fun_prop]
theorem analyticOnNhd_struveK_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ struveK ν z) univ :=
  (analyticOnNhd_struveH_order hz).sub (Complex.analyticOnNhd_besselY_order hz)

/-- Three-term contiguous recurrence
$\mathbf{H}_{\nu - 1}(z) + \mathbf{H}_{\nu + 1}(z) = \frac{2 \nu}{z} \mathbf{H}_\nu(z) +
\frac{(z / 2)^\nu}{\sqrt{\pi}\,\Gamma(\nu + 3 / 2)}$ for $z \ne 0$. -/
theorem struveH_sub_add_struveH_add (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveH (ν - 1) z + struveH (ν + 1) z =
      2 * ν / z * struveH ν z +
        (z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hcore := Complex.mul_modStruveLCore ν (-(z / 2) ^ 2)
  have hp1 : (z / 2) ^ (ν + 1) = (z / 2) ^ ν * (z / 2) := by
    rw [Complex.cpow_add _ _ hz2, Complex.cpow_one]
  have hp2 : (z / 2) ^ (ν + 1 + 1) = (z / 2) ^ ν * (z / 2) ^ 2 := by
    rw [show ν + 1 + 1 = ν + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hz2, Complex.cpow_natCast]
  rw [struveH_eq_cpow_mul_core (ν - 1) hz, struveH_eq_cpow_mul_core (ν + 1) hz,
    struveH_eq_cpow_mul_core ν hz, show ν - 1 + 1 = ν by ring, hp1, hp2]
  have hmul : 2 * ν / z * ((z / 2) ^ ν * (z / 2) * Complex.modStruveLCore ν (-(z / 2) ^ 2)) =
      (z / 2) ^ ν * (ν * Complex.modStruveLCore ν (-(z / 2) ^ 2)) := by
    field_simp [hz]
  rw [hmul, div_eq_mul_inv ((z / 2) ^ ν)]
  linear_combination -(z / 2) ^ ν * hcore

/-- Derivative of $\mathbf{H}_\nu$ on `Complex.slitPlane`:
$\mathbf{H}_\nu'(z) = (\mathbf{H}_{\nu - 1}(z) - \mathbf{H}_{\nu + 1}(z)) / 2 +
(z / 2)^\nu / (2 \sqrt{\pi}\,\Gamma(\nu + 3 / 2))$. -/
theorem hasDerivAt_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (struveH ν)
      ((struveH (ν - 1) z - struveH (ν + 1) z) / 2 +
        (z / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2))) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hev : struveH ν =ᶠ[𝓝 z]
      fun w : ℂ ↦ (w / 2) ^ (ν + 1) * Complex.modStruveLCore ν (-(w / 2) ^ 2) := by
    filter_upwards [eventually_ne_nhds hz0] with w hw using struveH_eq_cpow_mul_core ν hw
  have hd_pow := (((hasDerivAt_id' z).div_const (2 : ℂ)).cpow_const (c := ν + 1)
    (by simpa [Complex.slitPlane] using hz)).congr_deriv (by rw [add_sub_cancel_right])
  have hq : HasDerivAt (fun w : ℂ ↦ -(w / 2) ^ 2) (-(z / 2)) z :=
    (((hasDerivAt_id' z).div_const (2 : ℂ)).pow 2).neg.congr_deriv (by ring)
  have hd_core := ((Complex.differentiable_modStruveLCore ν _).hasDerivAt).comp z hq
  refine ((hd_pow.mul hd_core).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hp1 : (z / 2) ^ (ν + 1) = (z / 2) ^ ν * (z / 2) := by
    rw [Complex.cpow_add _ _ hz2, Complex.cpow_one]
  have hp2 : (z / 2) ^ (ν + 1 + 1) = (z / 2) ^ ν * (z / 2) ^ 2 := by
    rw [show ν + 1 + 1 = ν + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hz2, Complex.cpow_natCast]
  rw [struveH_eq_cpow_mul_core (ν - 1) hz0, struveH_eq_cpow_mul_core (ν + 1) hz0,
    show ν - 1 + 1 = ν by ring, hp1, hp2, one_div,
    show (z / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)) =
      (z / 2) ^ ν * ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2))⁻¹ / 2 by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring]
  linear_combination
    (z / 2) ^ ν / 2 * Complex.modStruveLCore_lowering ν (-(z / 2) ^ 2) +
    (z / 2) ^ ν / 2 * Complex.modStruveLCore_raising ν (-(z / 2) ^ 2)

/-- Derivative of $\mathbf{K}_\nu$ on `Complex.slitPlane`:
$\mathbf{K}_\nu'(z) = (\mathbf{K}_{\nu - 1}(z) - \mathbf{K}_{\nu + 1}(z)) / 2 +
(z / 2)^\nu / (2 \sqrt{\pi}\,\Gamma(\nu + 3 / 2))$. -/
theorem hasDerivAt_struveK (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (struveK ν)
      ((struveK (ν - 1) z - struveK (ν + 1) z) / 2 +
        (z / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2))) z := by
  refine ((hasDerivAt_struveH ν hz).sub (Complex.hasDerivAt_besselY_div ν hz)).congr_deriv ?_
  simp only [struveK_def]; ring

private lemma self_div_Gamma_add_one_complex (s : ℂ) :
    s / Complex.Gamma (s + 1) = (Complex.Gamma s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_div, Complex.Gamma_zero, inv_zero]
  · rw [Complex.Gamma_add_one s hs, div_mul_cancel_left₀ hs]

/-- **Inhomogeneous Bessel differential equation** for `struveH ν` on `Complex.slitPlane`:
$z^2 \mathbf{H}_\nu''(z) + z \mathbf{H}_\nu'(z) + (z^2 - \nu^2) \mathbf{H}_\nu(z) =
4 (z / 2)^{\nu + 1} / (\sqrt{\pi}\,\Gamma(\nu + 1 / 2))$. -/
theorem sq_mul_deriv_deriv_struveH_add (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (struveH ν)) z + z * deriv (struveH ν) z +
      (z ^ 2 - ν ^ 2) * struveH ν z =
      4 * (z / 2) ^ (ν + 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hp_sub : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring, Complex.cpow_add _ _ hz2, Complex.cpow_one]
  have hp_add : (z / 2) ^ (ν + 1) = (z / 2) ^ ν * (z / 2) := by
    rw [Complex.cpow_add _ _ hz2, Complex.cpow_one]
  have hev : deriv (struveH ν) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (struveH (ν - 1) w - struveH (ν + 1) w) / 2 +
        (w / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using
      (hasDerivAt_struveH ν hw).deriv
  have hd_inhom : HasDerivAt
      (fun w : ℂ ↦ (w / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)))
      (ν / z * ((z / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)))) z := by
    refine (((hasDerivAt_id' z).div_const (2 : ℂ)).cpow_const (c := ν)
      (by simpa [Complex.slitPlane] using hz) |>.div_const _).congr_deriv ?_
    rw [hp_sub, one_div]; field_simp [hz0]
  have hd2 := ((((hasDerivAt_struveH (ν - 1) hz).sub
    (hasDerivAt_struveH (ν + 1) hz)).div_const 2).add hd_inhom).congr_of_eventuallyEq hev
  have hrec_mul (μ : ℂ) : z * (struveH (μ - 1) z + struveH (μ + 1) z) =
      2 * μ * struveH μ z +
        z * ((z / 2) ^ μ / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (μ + 3 / 2))) := by
    rw [struveH_sub_add_struveH_add μ hz0, mul_add, ← mul_assoc, mul_div_cancel₀ _ hz0]
  have h0' := hrec_mul ν; have hm' := hrec_mul (ν - 1); have hp' := hrec_mul (ν + 1)
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 3 / 2 = ν + 1 / 2 by ring] at hm'
  rw [show ν + 1 - 1 = ν by ring] at hp'
  rw [hd2.deriv, (hasDerivAt_struveH ν hz).deriv, show ν - 1 + 1 = ν by ring,
    show ν - 1 + 3 / 2 = ν + 1 / 2 by ring, show ν + 1 - 1 = ν by ring, mul_add (z ^ 2),
    show z ^ 2 * (ν / z * ((z / 2) ^ ν /
        (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)))) =
      ν * z * ((z / 2) ^ ν / (2 * (Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2))) by
      field_simp [hz0]]
  have hD : z ^ 2 * ((z / 2) ^ (ν - 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))) =
      4 * (z / 2) ^ (ν + 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) := by
    rw [hp_add, hp_sub]; ring
  have hC : (2 * ν + 1) * z *
        ((z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2))) =
      4 * (z / 2) ^ (ν + 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) := by
    have hgam : (ν + 1 / 2) / Complex.Gamma (ν + 3 / 2) = (Complex.Gamma (ν + 1 / 2))⁻¹ := by
      rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring, self_div_Gamma_add_one_complex]
    calc (2 * ν + 1) * z * ((z / 2) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)))
        = 4 * ((z / 2) ^ ν * (z / 2)) * (Real.sqrt Real.pi : ℂ)⁻¹ *
            ((ν + 1 / 2) / Complex.Gamma (ν + 3 / 2)) := by
          rw [div_eq_mul_inv _ ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 3 / 2)), mul_inv]
          ring
      _ = 4 * (z / 2) ^ (ν + 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) := by
          rw [← hp_add, hgam,
            div_eq_mul_inv _ ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)), mul_inv]
          ring
  linear_combination z / 4 * hm' + z / 4 * hp' + ν / 2 * h0' + 1 / 2 * hD + 1 / 2 * hC

/-- **Inhomogeneous Bessel differential equation** for `struveK ν` on `Complex.slitPlane`:
$z^2 \mathbf{K}_\nu''(z) + z \mathbf{K}_\nu'(z) + (z^2 - \nu^2) \mathbf{K}_\nu(z) =
4 (z / 2)^{\nu + 1} / (\sqrt{\pi}\,\Gamma(\nu + 1 / 2))$. -/
theorem sq_mul_deriv_deriv_struveK_add (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (struveK ν)) z + z * deriv (struveK ν) z +
      (z ^ 2 - ν ^ 2) * struveK ν z =
      4 * (z / 2) ^ (ν + 1) / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) := by
  have hdH : DifferentiableAt ℂ (struveH ν) z := (analyticAt_struveH ν hz).differentiableAt
  have hdY : DifferentiableAt ℂ (Complex.besselY ν) z :=
    (Complex.analyticOnNhd_besselY ν z hz).differentiableAt
  have hd1 : deriv (struveK ν) z = deriv (struveH ν) z - deriv (Complex.besselY ν) z := by
    have heq : struveK ν = fun w ↦ struveH ν w - Complex.besselY ν w := funext (struveK_def ν)
    rw [heq]; exact (hdH.hasDerivAt.sub hdY.hasDerivAt).deriv
  have hd1_ev : deriv (struveK ν) =ᶠ[𝓝 z]
      fun w ↦ deriv (struveH ν) w - deriv (Complex.besselY ν) w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    have heq : struveK ν = fun u ↦ struveH ν u - Complex.besselY ν u := funext (struveK_def ν)
    rw [heq]
    exact ((analyticAt_struveH ν hw).differentiableAt.hasDerivAt.sub
      (Complex.analyticOnNhd_besselY ν w hw).differentiableAt.hasDerivAt).deriv
  have hd2 : deriv (deriv (struveK ν)) z =
      deriv (deriv (struveH ν)) z - deriv (deriv (Complex.besselY ν)) z := by
    rw [hd1_ev.deriv_eq]
    exact (((analyticAt_struveH ν hz).deriv.differentiableAt.hasDerivAt).sub
      ((Complex.analyticOnNhd_besselY ν z hz).deriv.differentiableAt.hasDerivAt)).deriv
  rw [hd1, hd2, struveK_def]
  linear_combination sq_mul_deriv_deriv_struveH_add ν hz -
    Complex.sq_mul_deriv_deriv_besselY_add ν hz

end Papers.arxiv_2111_09623

end
