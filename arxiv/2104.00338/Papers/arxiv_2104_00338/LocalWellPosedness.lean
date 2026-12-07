

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios,
   "Dynamics of nonlocal and local discrete Ginzburg-Landau equations: global attractors and
   their congruence", arXiv:2104.00338v3, https://arxiv.org/abs/2104.00338v3, DOI:
   https://doi.org/10.1016/j.na.2021.112647. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2104_00338.DiscreteLaplacian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Regularity

/-!
# Local Well-Posedness, Duhamel Equivalence, and Energy Identities for DGL Equations

This module develops the local Cauchy theory on $\ell^2(\mathbb{Z}, \mathbb{C})$ for the unified
Salerno / discrete Ginzburg–Landau family, specializing to the local discrete Ginzburg–Landau
equation (L-DGL) and the nonlocal discrete Ginzburg–Landau equation (NL-DGL).

## Main declarations

* **Salerno, L-DGL, and NL-DGL operators & Lipschitz estimates**:
  `DiscreteGL.salernoNonlinOp`, `DiscreteGL.salernoNonlinOp_def`,
  `DiscreteGL.salernoNonlinOp_apply`, `DiscreteGL.norm_salernoNonlinOp_le`,
  `DiscreteGL.lipschitzOnWith_salernoNonlinOp_closedBall`, `DiscreteGL.salernoPerturb`,
  `DiscreteGL.salernoPerturb_def`, `DiscreteGL.salernoPerturb_apply`,
  `DiscreteGL.salernoOp`, `DiscreteGL.salernoOp_def`, `DiscreteGL.salernoOp_apply`,
  `DiscreteGL.ldglOp`, `DiscreteGL.ldglOp_def`, `DiscreteGL.ldglOp_apply`,
  `DiscreteGL.ldglOp_apply_apply`, `DiscreteGL.nldglOp`, `DiscreteGL.nldglOp_def`,
  `DiscreteGL.nldglOp_apply`, `DiscreteGL.nldglOp_apply_apply`,
  `DiscreteGL.lipschitzOnWith_salernoOp_closedBall`,
  `DiscreteGL.lipschitzOnWith_salernoOp_of_isBounded`, `DiscreteGL.locallyLipschitz_salernoOp`,
  `DiscreteGL.continuous_salernoOp`, `DiscreteGL.locallyLipschitz_ldglOp`,
  `DiscreteGL.locallyLipschitz_nldglOp`.
* **Duhamel variation-of-constants equivalence**:
  `DiscreteGL.isLocalForwardODESol_boundedAdd_iff_duhamel`,
  `DiscreteGL.isLocalForwardODESol_salernoOp_iff_duhamel`.
* **Local existence, blow-up alternative, regularity, and continuous dependence**:
  `DiscreteGL.salernoForwardExistenceSet`, `DiscreteGL.salernoForwardExistenceSet_def`,
  `DiscreteGL.mem_salernoForwardExistenceSet_iff`, `DiscreteGL.maxExistenceTime`,
  `DiscreteGL.maxExistenceTime_def`, `DiscreteGL.maxExistenceTime_pos`,
  `DiscreteGL.mem_salernoForwardExistenceSet_iff_ofReal_lt`,
  `DiscreteGL.maxExistenceTime_eq_top_iff`, `DiscreteGL.exists_localForwardODESol_salernoOp`,
  `DiscreteGL.exists_maximalForwardODESol_salernoOp`,
  `DiscreteGL.existsUnique_globalForwardODESol_salernoOp_of_norm_bound`,
  `DiscreteGL.contDiffOn_one_of_isLocalForwardODESol_salernoOp`,
  `DiscreteGL.contDiffOn_one_of_isGlobalForwardODESol_salernoOp`,
  `DiscreteGL.continuous_dependence_salernoOp`, `DiscreteGL.lowerSemicontinuous_maxExistenceTime`.
* **Energy balance, tail-cutoff, and difference derivative identities**:
  `DiscreteGL.hasDerivWithinAt_norm_sq_salernoOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_ldglOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_nldglOp`,
  `DiscreteGL.hasDerivWithinAt_tailWeight_salernoOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_ldgl_sub_nldgl`,
  `DiscreteGL.deriv_norm_sq_ldgl_sub_nldgl_le`.

## Source correspondence

`GLEv27_NonlinearAnalysis.tex`:
- Section 1 (`(44)`, `(53)`) and Section 2 (`(155)`, `(241)–(243)`):
  `DiscreteGL.salernoNonlinOp`, `DiscreteGL.salernoPerturb`, `DiscreteGL.salernoOp`,
  `DiscreteGL.ldglOp`, `DiscreteGL.nldglOp`.
- Section 2 (`Lemma:Lipschitz`, line 294):
  `DiscreteGL.lipschitzOnWith_salernoOp_of_isBounded`, `DiscreteGL.locallyLipschitz_salernoOp`.
- Section 2 (`(211)`):
  `DiscreteGL.isLocalForwardODESol_salernoOp_iff_duhamel`.
- Section 2 (`Proposition:thloc`, line 302):
  `DiscreteGL.exists_localForwardODESol_salernoOp`,
  `DiscreteGL.exists_maximalForwardODESol_salernoOp`,
  `DiscreteGL.contDiffOn_one_of_isLocalForwardODESol_salernoOp`,
  `DiscreteGL.continuous_dependence_salernoOp`,
  `DiscreteGL.lowerSemicontinuous_maxExistenceTime`.
- Section 2 (`(322)`, `(451)`), Section 3 (tail cutoff), and Section 4 (`(1170)–(1174)`):
  `DiscreteGL.hasDerivWithinAt_norm_sq_salernoOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_ldglOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_nldglOp`,
  `DiscreteGL.hasDerivWithinAt_tailWeight_salernoOp`,
  `DiscreteGL.hasDerivWithinAt_norm_sq_ldgl_sub_nldgl`.

## Formalization Notes

1. **Missing $\gamma$ parameter in `\label{Lemma:Lipschitz}` (`GLEv27_NonlinearAnalysis.tex`,
   line 294)**: The source statement omits the local cubic coefficient $\gamma$ in its displayed
   Lipschitz estimate for the Salerno nonlinearity;
   `DiscreteGL.lipschitzOnWith_salernoNonlinOp_closedBall` and
   `DiscreteGL.lipschitzOnWith_salernoOp_closedBall` include the exact factor
   $3(|\gamma| + |\mu|)$.
2. **Duhamel integrand double-counting `\eqref{eq:211}` (`GLEv27_NonlinearAnalysis.tex`,
   line 211)**: The source writes $u(t) = U(t)u^0 + \int_0^t U(t-s)F(u(s))\,ds$ with the full
   right-hand side $F = L + N$ instead of the nonlinear-plus-forcing perturbation $N$
   (`DiscreteGL.salernoPerturb`), which double-counts the linear generator $L$. The exact
   variation-of-constants characterization proved in
   `DiscreteGL.isLocalForwardODESol_salernoOp_iff_duhamel` uses `DiscreteGL.salernoPerturb`.
3. **Neighbor index typo in `\eqref{eq:451}` (`GLEv27_NonlinearAnalysis.tex`, line 451)**:
   In the NL-DGL energy identity `(451)`, the paper writes $v_{n+1} + v_n$ in the nonlocal cubic
   term; comparing with the NL-DGL equation `(53)` and the Salerno nonlinearity `(155)` shows it
   must be $v_{n+1} + v_{n-1}$, which is proved in `DiscreteGL.hasDerivWithinAt_norm_sq_nldglOp`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2104_00338

/-! ### 1. Salerno, L-DGL, and NL-DGL Operators and Lipschitz Estimates -/

section Operators

private lemma norm_one_add_mul_I_sq (r : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.I‖ = Real.sqrt (1 + r ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

private lemma norm_sq_cast_complex (r : ℝ) : ‖(r : ℂ) ^ 2‖ = r ^ 2 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_salernoNonlin_coord_le (β γ μ : ℝ) (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ‖-((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
          ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))))‖ ≤
      Real.sqrt (1 + β ^ 2) * (|γ| + |μ|) * ‖u‖ ^ 2 * ‖u n‖ := by
  have hun : ‖u n‖ ≤ ‖u‖ := lpTwo_norm_apply_le u n
  have hun_p : ‖u (n + 1)‖ ≤ ‖u‖ := lpTwo_norm_apply_le u (n + 1)
  have hun_m : ‖u (n - 1)‖ ≤ ‖u‖ := lpTwo_norm_apply_le u (n - 1)
  have h1 : ‖(γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n)‖ ≤ |γ| * ‖u‖ ^ 2 * ‖u n‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sq_cast_complex]
    have hsq : ‖u n‖ ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    calc |γ| * (‖u n‖ ^ 2 * ‖u n‖)
        = |γ| * ‖u n‖ ^ 2 * ‖u n‖ := by ring
      _ ≤ |γ| * ‖u‖ ^ 2 * ‖u n‖ := by gcongr
  have h2 :
      ‖((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))‖ ≤
        |μ| * ‖u‖ ^ 2 * ‖u n‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      show |(2 : ℝ)| = 2 by norm_num, norm_sq_cast_complex]
    have hsum : ‖u (n + 1) + u (n - 1)‖ ≤ 2 * ‖u‖ :=
      (norm_add_le _ _).trans (by linarith)
    have hprod : ‖u n‖ * ‖u (n + 1) + u (n - 1)‖ ≤ ‖u‖ * (2 * ‖u‖) :=
      mul_le_mul hun hsum (norm_nonneg _) (norm_nonneg _)
    calc (|μ| / 2) * (‖u n‖ ^ 2 * ‖u (n + 1) + u (n - 1)‖)
        = (|μ| / 2) * ‖u n‖ * (‖u n‖ * ‖u (n + 1) + u (n - 1)‖) := by ring
      _ ≤ (|μ| / 2) * ‖u n‖ * (‖u‖ * (2 * ‖u‖)) := by gcongr
      _ = |μ| * ‖u‖ ^ 2 * ‖u n‖ := by ring
  rw [norm_mul, norm_neg, norm_one_add_mul_I_sq]
  have htri :
      ‖(γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
          ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))‖ ≤
        (|γ| + |μ|) * ‖u‖ ^ 2 * ‖u n‖ :=
    (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- The cubic Salerno nonlinearity
$u \mapsto -(1 + i\beta)\bigl(\gamma |u_n|^2 u_n + \frac{\mu}{2}|u_n|^2(u_{n+1} + u_{n-1})\bigr)$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def salernoNonlinOp (β γ μ : ℝ) (u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n ↦ -((1 : ℂ) + (β : ℂ) * Complex.I) *
      ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
        ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))), by
    refine memℓp_two_of_norm_le (u := u) (by positivity) (norm_salernoNonlin_coord_le β γ μ u)⟩

/-- Function-level formula for `DiscreteGL.salernoNonlinOp`. -/
theorem salernoNonlinOp_def (β γ μ : ℝ) (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⇑(salernoNonlinOp β γ μ u) = fun n ↦
      -((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
          ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))) :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.salernoNonlinOp`. -/
@[simp, grind =]
theorem salernoNonlinOp_apply (β γ μ : ℝ) (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    salernoNonlinOp β γ μ u n =
      -((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
          ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))) :=
  rfl

/-- Cubic $\ell^2$ norm bound for `DiscreteGL.salernoNonlinOp`:
$\|\mathrm{salernoNonlinOp}\,\beta\,\gamma\,\mu\,u\| \le
\sqrt{1 + \beta^2}(|\gamma| + |\mu|)\|u\|^3$. -/
theorem norm_salernoNonlinOp_le (β γ μ : ℝ) (u : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖salernoNonlinOp β γ μ u‖ ≤ Real.sqrt (1 + β ^ 2) * (|γ| + |μ|) * ‖u‖ ^ 3 := by
  let C : ℝ := Real.sqrt (1 + β ^ 2) * (|γ| + |μ|) * ‖u‖ ^ 2
  have hC : 0 ≤ C := by positivity
  have hmono : ‖salernoNonlinOp β γ μ u‖ ≤ ‖((C : ℝ) : ℂ) • u‖ := by
    refine lp.norm_mono (by norm_num) fun n ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hC]
    exact norm_salernoNonlin_coord_le β γ μ u n
  refine hmono.trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  dsimp [C]
  ring

private def absLp (u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n ↦ (‖u n‖ : ℂ), memℓp_two_of_norm_le (u := u) zero_le_one fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]⟩

private lemma absLp_apply (u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) : absLp u n = (‖u n‖ : ℂ) := rfl

private lemma norm_absLp (u : lp (fun _ : ℤ ↦ ℂ) 2) : ‖absLp u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← lpTwo_tsum_norm_sq, ← lpTwo_tsum_norm_sq u]
  congr 1 with n
  rw [absLp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Explicit Lipschitz bound for `DiscreteGL.salernoNonlinOp` on any closed ball centered at $0$
of radius $R \ge 0$. -/
theorem lipschitzOnWith_salernoNonlinOp_closedBall (β γ μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith
      ⟨Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2, by positivity⟩
      (salernoNonlinOp β γ μ) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  rw [dist_eq_norm, dist_eq_norm]
  let d : lp (fun _ : ℤ ↦ ℂ) 2 := u - v
  let A : ℝ := Real.sqrt (1 + β ^ 2) * (3 * |γ| + 2 * |μ|) * R ^ 2
  let B : ℝ := Real.sqrt (1 + β ^ 2) * (|μ| / 2) * R ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  let w : lp (fun _ : ℤ ↦ ℂ) 2 :=
    ((A : ℝ) : ℂ) • absLp d + ((B : ℝ) : ℂ) • shiftRight (absLp d) +
      ((B : ℝ) : ℂ) • shiftLeft (absLp d)
  have hcoord : ∀ n : ℤ, ‖(salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v) n‖ ≤ ‖w n‖ := by
    intro n
    have hun : ‖u n‖ ≤ R := (lpTwo_norm_apply_le u n).trans hu
    have hvn : ‖v n‖ ≤ R := (lpTwo_norm_apply_le v n).trans hv
    have hvp : ‖v (n + 1)‖ ≤ R := (lpTwo_norm_apply_le v (n + 1)).trans hv
    have hvm : ‖v (n - 1)‖ ≤ R := (lpTwo_norm_apply_le v (n - 1)).trans hv
    have habs : |‖u n‖ - ‖v n‖| ≤ ‖d n‖ := by
      simpa [d, lp.coeFn_sub, Pi.sub_apply] using abs_norm_sub_norm_le (u n) (v n)
    have hsq_diff : ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * R * ‖d n‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        show ‖u n‖ ^ 2 - ‖v n‖ ^ 2 = (‖u n‖ - ‖v n‖) * (‖u n‖ + ‖v n‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsum_le : ‖u n‖ + ‖v n‖ ≤ 2 * R := by linarith
      exact (mul_le_mul habs hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)
    have hcub :
        ‖((‖u n‖ ^ 2 : ℂ) * u n) - ((‖v n‖ ^ 2 : ℂ) * v n)‖ ≤ 3 * R ^ 2 * ‖d n‖ := by
      have hsp :
          ((‖u n‖ ^ 2 : ℂ) * u n) - ((‖v n‖ ^ 2 : ℂ) * v n) =
            (‖u n‖ ^ 2 : ℂ) * d n + ((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * v n := by
        simp only [d, lp.coeFn_sub, Pi.sub_apply]
        push_cast
        ring
      rw [hsp]
      have ht1 : ‖(‖u n‖ ^ 2 : ℂ) * d n‖ ≤ R ^ 2 * ‖d n‖ := by
        rw [norm_mul, norm_sq_cast_complex]
        exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
      have ht2 : ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * v n‖ ≤ 2 * R ^ 2 * ‖d n‖ := by
        rw [norm_mul]
        calc ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ)‖ * ‖v n‖
            ≤ (2 * R * ‖d n‖) * R := mul_le_mul hsq_diff hvn (norm_nonneg _) (by positivity)
          _ = 2 * R ^ 2 * ‖d n‖ := by ring
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hnonloc :
        ‖((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) -
            ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))‖ ≤
          4 * R ^ 2 * ‖d n‖ + R ^ 2 * (‖d (n + 1)‖ + ‖d (n - 1)‖) := by
      have hsp :
          ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) -
              ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1))) =
            (‖u n‖ ^ 2 : ℂ) * (d (n + 1) + d (n - 1)) +
              ((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * (v (n + 1) + v (n - 1)) := by
        simp only [d, lp.coeFn_sub, Pi.sub_apply]
        push_cast
        ring
      rw [hsp]
      have ht1 : ‖(‖u n‖ ^ 2 : ℂ) * (d (n + 1) + d (n - 1))‖ ≤
          R ^ 2 * (‖d (n + 1)‖ + ‖d (n - 1)‖) := by
        rw [norm_mul, norm_sq_cast_complex]
        exact mul_le_mul (by gcongr) (norm_add_le _ _) (norm_nonneg _) (by positivity)
      have ht2 :
          ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * (v (n + 1) + v (n - 1))‖ ≤
            4 * R ^ 2 * ‖d n‖ := by
        rw [norm_mul]
        have hvsum : ‖v (n + 1) + v (n - 1)‖ ≤ 2 * R := (norm_add_le _ _).trans (by linarith)
        calc ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ)‖ * ‖v (n + 1) + v (n - 1)‖
            ≤ (2 * R * ‖d n‖) * (2 * R) :=
              mul_le_mul hsq_diff hvsum (norm_nonneg _) (by positivity)
          _ = 4 * R ^ 2 * ‖d n‖ := by ring
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hdiff_eq :
        (salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v) n =
          -((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((γ : ℂ) * (((‖u n‖ ^ 2 : ℂ) * u n) - ((‖v n‖ ^ 2 : ℂ) * v n)) +
              ((μ / 2 : ℝ) : ℂ) *
                (((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) -
                  ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1))))) := by
      rw [lp.coeFn_sub, Pi.sub_apply, salernoNonlinOp_apply, salernoNonlinOp_apply]
      ring
    have hw_norm : ‖w n‖ = A * ‖d n‖ + B * ‖d (n + 1)‖ + B * ‖d (n - 1)‖ := by
      have hwn : w n =
          ((A * ‖d n‖ + B * ‖d (n + 1)‖ + B * ‖d (n - 1)‖ : ℝ) : ℂ) := by
        simp only [w, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          shiftRight_apply, shiftLeft_apply, absLp_apply]
        push_cast
        ring
      rw [hwn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hdiff_eq, norm_mul, norm_neg, norm_one_add_mul_I_sq, hw_norm]
    have hgamma : ‖(γ : ℂ) * (((‖u n‖ ^ 2 : ℂ) * u n) - ((‖v n‖ ^ 2 : ℂ) * v n))‖ ≤
        |γ| * (3 * R ^ 2 * ‖d n‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hcub (abs_nonneg γ)
    have hmu :
        ‖((μ / 2 : ℝ) : ℂ) *
            (((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) -
              ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1))))‖ ≤
          (|μ| / 2) * (4 * R ^ 2 * ‖d n‖ + R ^ 2 * (‖d (n + 1)‖ + ‖d (n - 1)‖)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        show |(2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hnonloc (by positivity)
    have hinner :
        ‖(γ : ℂ) * (((‖u n‖ ^ 2 : ℂ) * u n) - ((‖v n‖ ^ 2 : ℂ) * v n)) +
            ((μ / 2 : ℝ) : ℂ) *
              (((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) -
                ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1))))‖ ≤
          (3 * |γ| + 2 * |μ|) * R ^ 2 * ‖d n‖ + (|μ| / 2) * R ^ 2 * ‖d (n + 1)‖ +
            (|μ| / 2) * R ^ 2 * ‖d (n - 1)‖ :=
      (norm_add_le _ _).trans ((add_le_add hgamma hmu).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)).trans_eq (by dsimp [A, B]; ring)
  have hnorm_w : ‖salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v‖ ≤ ‖w‖ :=
    lp.norm_mono (by norm_num) hcoord
  have hw_le : ‖w‖ ≤ (A + 2 * B) * ‖d‖ := by
    have h1 : ‖((A : ℝ) : ℂ) • absLp d‖ = A * ‖d‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, norm_absLp]
    have h2 : ‖((B : ℝ) : ℂ) • shiftRight (absLp d)‖ = B * ‖d‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB,
        shiftRight.norm_map, norm_absLp]
    have h3 : ‖((B : ℝ) : ℂ) • shiftLeft (absLp d)‖ = B * ‖d‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB,
        shiftLeft.norm_map, norm_absLp]
    calc ‖w‖
        ≤ ‖((A : ℝ) : ℂ) • absLp d + ((B : ℝ) : ℂ) • shiftRight (absLp d)‖ +
            ‖((B : ℝ) : ℂ) • shiftLeft (absLp d)‖ := norm_add_le _ _
      _ ≤ ‖((A : ℝ) : ℂ) • absLp d‖ + ‖((B : ℝ) : ℂ) • shiftRight (absLp d)‖ +
            ‖((B : ℝ) : ℂ) • shiftLeft (absLp d)‖ := by gcongr; exact norm_add_le _ _
      _ = (A + 2 * B) * ‖d‖ := by rw [h1, h2, h3]; ring
  exact hnorm_w.trans (hw_le.trans_eq (by
    change (A + 2 * B) * ‖d‖ =
      (Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2) * ‖u - v‖
    dsimp [A, B, d]; ring))

/-- The non-principal linear damping, Salerno nonlinearity, and forcing perturbation
$u \mapsto (1 - \delta)u + \mathrm{salernoNonlinOp}\,\beta\,\gamma\,\mu\,u + g$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def salernoPerturb (β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  (((1 - δ : ℝ) : ℂ) • u) + salernoNonlinOp β γ μ u + g

/-- Definitional formula for `DiscreteGL.salernoPerturb`. -/
theorem salernoPerturb_def (β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) :
    salernoPerturb β γ μ δ g u = (((1 - δ : ℝ) : ℂ) • u) + salernoNonlinOp β γ μ u + g :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.salernoPerturb`. -/
@[simp, grind =]
theorem salernoPerturb_apply (β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    salernoPerturb β γ μ δ g u n =
      ((1 - δ : ℝ) : ℂ) * u n -
        ((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
            ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))) + g n := by
  rw [salernoPerturb_def, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, salernoNonlinOp_apply]
  ring

/-- The full vector field for the unified Salerno discrete Ginzburg–Landau equation
$\dot{u} = (1 + i\alpha)\Delta_d u + (1 - \delta)u -
(1 + i\beta)(\gamma |u_n|^2 u_n + \frac{\mu}{2}|u_n|^2(u_{n+1} + u_{n-1})) + g$
on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def salernoOp (α β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  dglLinearOp α u + salernoPerturb β γ μ δ g u

/-- Definitional formula for `DiscreteGL.salernoOp`. -/
theorem salernoOp_def (α β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) :
    salernoOp α β γ μ δ g u = dglLinearOp α u + salernoPerturb β γ μ δ g u :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.salernoOp`. -/
@[simp, grind =]
theorem salernoOp_apply (α β γ μ δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    salernoOp α β γ μ δ g u n =
      ((1 - δ : ℝ) : ℂ) * u n +
        ((1 : ℂ) + (α : ℂ) * Complex.I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((γ : ℂ) * ((‖u n‖ ^ 2 : ℂ) * u n) +
            ((μ / 2 : ℝ) : ℂ) * ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1)))) + g n := by
  rw [salernoOp_def, lp.coeFn_add, Pi.add_apply, dglLinearOp_apply_apply, salernoPerturb_apply]
  ring

/-- The local discrete Ginzburg–Landau (L-DGL) vector field ($\gamma = 1$, $\mu = 0$) on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def ldglOp (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  salernoOp α β 1 0 δ g u

/-- Operator-level definition of `DiscreteGL.ldglOp`. -/
theorem ldglOp_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglOp α β δ g = salernoOp α β 1 0 δ g :=
  rfl

/-- Evaluation of `DiscreteGL.ldglOp`. -/
@[simp, grind =]
theorem ldglOp_apply (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) :
    ldglOp α β δ g u = salernoOp α β 1 0 δ g u :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.ldglOp`. -/
theorem ldglOp_apply_apply (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ldglOp α β δ g u n =
      ((1 - δ : ℝ) : ℂ) * u n +
        ((1 : ℂ) + (α : ℂ) * Complex.I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((1 : ℂ) + (β : ℂ) * Complex.I) * ((‖u n‖ ^ 2 : ℂ) * u n) + g n := by
  rw [ldglOp_apply, salernoOp_apply]
  simp

/-- The nonlocal discrete Ginzburg–Landau (NL-DGL) vector field ($\gamma = 0$, $\mu = 1$) on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def nldglOp (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  salernoOp α β 0 1 δ g u

/-- Operator-level definition of `DiscreteGL.nldglOp`. -/
theorem nldglOp_def (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglOp α β δ g = salernoOp α β 0 1 δ g :=
  rfl

/-- Evaluation of `DiscreteGL.nldglOp`. -/
@[simp, grind =]
theorem nldglOp_apply (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) :
    nldglOp α β δ g u = salernoOp α β 0 1 δ g u :=
  rfl

/-- Coordinate evaluation of `DiscreteGL.nldglOp`. -/
theorem nldglOp_apply_apply (α β δ : ℝ) (g u : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    nldglOp α β δ g u n =
      ((1 - δ : ℝ) : ℂ) * u n +
        ((1 : ℂ) + (α : ℂ) * Complex.I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖u n‖ ^ 2 : ℂ) * (u (n + 1) + u (n - 1))) + g n := by
  rw [nldglOp_apply, salernoOp_apply]
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  ring

/-- Explicit Lipschitz bound for `DiscreteGL.salernoOp` on any closed ball centered at $0$ of
radius $R \ge 0$. -/
theorem lipschitzOnWith_salernoOp_closedBall (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith
      ⟨4 * Real.sqrt (1 + α ^ 2) + |1 - δ| +
          Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2, by positivity⟩
      (salernoOp α β γ μ δ g) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hnl := (lipschitzOnWith_salernoNonlinOp_closedBall β γ μ hR).dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at hnl
  have hdiff :
      salernoOp α β γ μ δ g u - salernoOp α β γ μ δ g v =
        dglLinearOp α (u - v) + ((1 - δ : ℝ) : ℂ) • (u - v) +
          (salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v) := by
    rw [salernoOp_def, salernoOp_def, salernoPerturb_def, salernoPerturb_def, map_sub, smul_sub]
    abel
  have hlin : ‖dglLinearOp α (u - v)‖ ≤ 4 * Real.sqrt (1 + α ^ 2) * ‖u - v‖ :=
    norm_dglLinearOp_le α (u - v)
  have hdamp : ‖((1 - δ : ℝ) : ℂ) • (u - v)‖ = |1 - δ| * ‖u - v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hdiff]
  calc ‖dglLinearOp α (u - v) + ((1 - δ : ℝ) : ℂ) • (u - v) +
        (salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v)‖
      ≤ ‖dglLinearOp α (u - v) + ((1 - δ : ℝ) : ℂ) • (u - v)‖ +
          ‖salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v‖ := norm_add_le _ _
    _ ≤ ‖dglLinearOp α (u - v)‖ + ‖((1 - δ : ℝ) : ℂ) • (u - v)‖ +
          ‖salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (4 * Real.sqrt (1 + α ^ 2) + |1 - δ| +
          Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2) * ‖u - v‖ := by
        have hnl' : ‖salernoNonlinOp β γ μ u - salernoNonlinOp β γ μ v‖ ≤
            (Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2) * ‖u - v‖ := hnl
        linarith
    _ = _ := rfl

/-- On any bounded subset $B \subseteq \ell^2(\mathbb{Z}, \mathbb{C})$, the Salerno vector field
`DiscreteGL.salernoOp` is globally Lipschitz. -/
theorem lipschitzOnWith_salernoOp_of_isBounded (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    {B : Set (lp (fun _ : ℤ ↦ ℂ) 2)} (hB : Bornology.IsBounded B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (salernoOp α β γ μ δ g) B := by
  obtain ⟨R, hRB⟩ := hB.subset_closedBall 0
  refine ⟨_, (lipschitzOnWith_salernoOp_closedBall α β γ μ δ g (le_max_right R 0)).mono ?_⟩
  exact hRB.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))

/-- The Salerno vector field `DiscreteGL.salernoOp` is locally Lipschitz on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem locallyLipschitz_salernoOp (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    LocallyLipschitz (salernoOp α β γ μ δ g) := fun u ↦ by
  obtain ⟨K, hK⟩ := lipschitzOnWith_salernoOp_of_isBounded α β γ μ δ g
    (Metric.isBounded_ball (x := u) (r := 1))
  exact ⟨K, Metric.ball u 1, Metric.ball_mem_nhds u zero_lt_one, hK⟩

/-- The Salerno vector field `DiscreteGL.salernoOp` is continuous on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem continuous_salernoOp (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    Continuous (salernoOp α β γ μ δ g) :=
  (locallyLipschitz_salernoOp α β γ μ δ g).continuous

/-- The L-DGL vector field `DiscreteGL.ldglOp` is locally Lipschitz on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem locallyLipschitz_ldglOp (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    LocallyLipschitz (ldglOp α β δ g) := by
  simpa only [ldglOp_def] using locallyLipschitz_salernoOp α β 1 0 δ g

/-- The NL-DGL vector field `DiscreteGL.nldglOp` is locally Lipschitz on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem locallyLipschitz_nldglOp (α β δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    LocallyLipschitz (nldglOp α β δ g) := by
  simpa only [nldglOp_def] using locallyLipschitz_salernoOp α β 0 1 δ g

end Operators

/-! ### 2. Duhamel Variation-of-Constants Equivalence -/

section Duhamel

/-- **Duhamel equivalence on `[0, T]` for bounded linear generators**: on a real Banach space `E`,
for `B : E →L[ℝ] E`, continuous `N : E → E`, and `0 ≤ T`, a curve `u : ℝ → E` is a local forward
solution of `x ↦ B x + N x` on `[0, T]` with `u 0 = u₀` if and only if `u` is continuous on
`[0, T]` and satisfies the variation-of-constants integral equation with semigroup
`StronglyContinuousSemigroup.ofBounded B` and integrand `N (u s)`. -/
theorem isLocalForwardODESol_boundedAdd_iff_duhamel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] E) {N : E → E} (hN : Continuous N)
    (u₀ : E) {T : ℝ} (hT : 0 ≤ T) (u : ℝ → E) :
    ODE.IsLocalForwardODESol (fun x ↦ B x + N x) Set.univ u₀ T u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          u t = (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).realOperator t u₀ +
            ∫ s in (0 : ℝ)..t,
              (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B).realOperator (t - s)
                (N (u s)) := by
  let S := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded B
  have hS_eq : ∀ r : ℝ, 0 ≤ r → S.realOperator r = NormedSpace.exp (r • B) := fun r hr ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg B hr
  constructor
  · intro hu
    refine ⟨hu.continuousOn, fun t ht ↦ ?_⟩
    have hu_sub : ContinuousOn u (Set.Icc 0 t) := hu.continuousOn.mono (Icc_subset_Icc_right ht.2)
    let φ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • B) (u s)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := by
      have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • B) :=
        (differentiable_exp_smul_const ℝ B).continuous.comp (continuous_const.sub continuous_id)
      exact hexp.continuousOn.clm_apply hu_sub
    have hφ_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt φ (NormedSpace.exp ((t - s) • B) (N (u s))) s := fun s hs ↦ by
      have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • B))
          (-(NormedSpace.exp ((t - s) • B) * B)) s := by
        have h1 := (hasDerivAt_exp_smul_const B (t - s)).scomp s ((hasDerivAt_id' s).const_sub t)
        convert h1 using 1
        · rfl
        · simp [neg_smul, one_smul]
      have hu_d : HasDerivAt u (B (u s) + N (u s)) s :=
        hu.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩
      refine (hexp_d.clm_apply hu_d).congr_deriv ?_
      simp only [neg_apply, mul_apply_eq_comp, map_add]
      abel
    have hint_cont : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • B) (N (u s)))
        (Set.Icc 0 t) := by
      have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • B) :=
        (differentiable_exp_smul_const ℝ B).continuous.comp (continuous_const.sub continuous_id)
      exact hexp.continuousOn.clm_apply (hN.continuousOn.comp hu_sub (mapsTo_univ _ _))
    have hint : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • B) (N (u s))) volume 0 t :=
      (hint_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hftc : ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) (N (u s)) = φ t - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le ht.1])
        (fun s hs ↦ by
          rw [min_eq_left ht.1, max_eq_right ht.1] at hs
          exact (hφ_deriv s hs).hasDerivWithinAt)
        hint
    have hφt : φ t = u t := by simp [φ]
    have hφ0 : φ 0 = S.realOperator t u₀ := by
      simp [φ, hu.apply_zero, hS_eq t ht.1]
    have hint_eq :
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (N (u s)) =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • B) (N (u s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hS_eq (t - s) (sub_nonneg.mpr hs.2)]
    rw [hint_eq, hftc, hφt, hφ0, add_sub_cancel]
  · rintro ⟨hu_cont, hduh⟩
    have hNu_cont : ContinuousOn (fun s ↦ N (u s)) (Set.Icc 0 T) :=
      hN.continuousOn.comp hu_cont (mapsTo_univ _ _)
    let g : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • B) (N (u s))
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      ((differentiable_exp_smul_const ℝ B).continuous.comp continuous_neg).continuousOn.clm_apply
        hNu_cont
    let w : ℝ → E := fun t ↦
      NormedSpace.exp (t • B) (u₀ + ∫ s in (0 : ℝ)..t, g s)
    have hw_eq : EqOn w u (Set.Icc 0 T) := fun t ht ↦ by
      have hint_g : IntervalIntegrable g volume 0 t :=
        (hg_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hcomm : NormedSpace.exp (t • B) (∫ s in (0 : ℝ)..t, g s) =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp (t • B) (g s) :=
        (ContinuousLinearMap.intervalIntegral_comp_comm _ hint_g).symm
      have hint_S : ∫ s in (0 : ℝ)..t, NormedSpace.exp (t • B) (g s) =
          ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (N (u s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        rw [hS_eq (t - s) (sub_nonneg.mpr hs.2), sub_eq_add_neg,
          ContinuousLinearMap.exp_add_smul_apply]
      rw [hduh t ht, hS_eq t ht.1, ← hint_S, ← hcomm, ← map_add]
    have hu0 : u 0 = u₀ := by
      have h0 := hduh 0 ⟨le_rfl, hT⟩
      simpa [hS_eq 0 le_rfl] using h0
    refine ⟨hT, hu0, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
    rcases hT.eq_or_lt with rfl | hTpos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
    · have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
      have hint_g : IntervalIntegrable g volume 0 t :=
        (hg_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hG_deriv : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Set.Icc 0 T) t :=
        intervalIntegral.integral_hasDerivWithinAt_right hint_g
          (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg_cont t ht)
      have hw_deriv : HasDerivWithinAt w (B (w t) + N (u t)) (Set.Icc 0 T) t := by
        have hexp_d : HasDerivWithinAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B))
            (B * NormedSpace.exp (t • B)) (Set.Icc 0 T) t :=
          (hasDerivAt_exp_smul_const' B t).hasDerivWithinAt
        have hcomb := hexp_d.clm_apply ((hasDerivWithinAt_const t (Set.Icc 0 T) u₀).add hG_deriv)
        refine hcomb.congr_deriv ?_
        have hinv : NormedSpace.exp (t • B) (NormedSpace.exp ((-t) • B) (N (u t))) = N (u t) := by
          rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
            NormedSpace.exp_zero, one_apply_eq_self]
        simp only [zero_add, mul_apply_eq_comp, Pi.add_apply, g, hinv, w]
      have hw_deriv' : HasDerivWithinAt w (B (u t) + N (u t)) (Set.Icc 0 T) t := by
        rwa [hw_eq ht] at hw_deriv
      exact hw_deriv'.congr hw_eq.symm (hw_eq ht).symm

/-- **Exact Duhamel equivalence on `[0, T]` for `DiscreteGL.salernoOp`**:
a curve `u` is a local forward ODE solution of `salernoOp α β γ μ δ g` on `[0, T]` starting at
`u₀` if and only if `u` is continuous on `[0, T]` and satisfies the variation-of-constants integral
equation with `dglLinearSemigroup α` and `salernoPerturb β γ μ δ g`. -/
theorem isLocalForwardODESol_salernoOp_iff_duhamel (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} (hT : 0 ≤ T) (u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2) :
    ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          u t = (dglLinearSemigroup α).realOperator t u₀ +
            ∫ s in (0 : ℝ)..t,
              (dglLinearSemigroup α).realOperator (t - s) (salernoPerturb β γ μ δ g (u s)) := by
  have hN : Continuous (salernoPerturb β γ μ δ g) := by
    have hlin : Continuous (salernoOp α β γ μ δ g) := continuous_salernoOp α β γ μ δ g
    have heq : salernoPerturb β γ μ δ g = fun x ↦ salernoOp α β γ μ δ g x - dglLinearOp α x := by
      ext x n
      rw [lp.coeFn_sub, Pi.sub_apply, salernoOp_def, lp.coeFn_add, Pi.add_apply,
        add_sub_cancel_left]
    rw [heq]
    exact hlin.sub (dglLinearOp α).continuous
  have hop : salernoOp α β γ μ δ g = fun x ↦ dglLinearOp α x + salernoPerturb β γ μ δ g x :=
    funext (salernoOp_def α β γ μ δ g)
  rw [hop, dglLinearSemigroup_def]
  exact isLocalForwardODESol_boundedAdd_iff_duhamel (dglLinearOp α) hN u₀ hT u

end Duhamel

/-! ### 3. Local Existence, Blow-up Alternative, Regularity, and Continuous Dependence -/

section WellPosedness

/-- The set of finite forward horizons `T : ℝ` admitting a local forward ODE solution of
`DiscreteGL.salernoOp α β γ μ δ g` starting from `u₀`. -/
def salernoForwardExistenceSet (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) : Set ℝ :=
  ODE.forwardExistenceSet (salernoOp α β γ μ δ g) Set.univ u₀

/-- Definitional formula for `DiscreteGL.salernoForwardExistenceSet`. -/
theorem salernoForwardExistenceSet_def (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    salernoForwardExistenceSet α β γ μ δ g u₀ =
      ODE.forwardExistenceSet (salernoOp α β γ μ δ g) Set.univ u₀ :=
  rfl

/-- Membership characterization for `DiscreteGL.salernoForwardExistenceSet`. -/
@[simp, grind =]
theorem mem_salernoForwardExistenceSet_iff (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {T : ℝ} :
    T ∈ salernoForwardExistenceSet α β γ μ δ g u₀ ↔
      ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u :=
  Iff.rfl

/-- The maximal forward existence time $T^*(u^0) \in (0, \infty]$ of the Salerno ODE starting at
`u₀`, equal to `⊤` for global solutions and `ENNReal.ofReal Tstar` for finite blow-up at
`Tstar`. -/
def maxExistenceTime (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' salernoForwardExistenceSet α β γ μ δ g u₀)

/-- Definitional formula for `DiscreteGL.maxExistenceTime`. -/
theorem maxExistenceTime_def (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    maxExistenceTime α β γ μ δ g u₀ =
      sSup (ENNReal.ofReal '' salernoForwardExistenceSet α β γ μ δ g u₀) :=
  rfl

/-- Local forward existence on `[0, δ']` (`δ' > 0`) for `DiscreteGL.salernoOp` from any initial
datum `u₀ ∈ ℓ²(ℤ, ℂ)`. -/
theorem exists_localForwardODESol_salernoOp (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∃ δ' > (0 : ℝ), ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ δ' u :=
  ODE.exists_localForwardODESol isOpen_univ
    ((locallyLipschitz_salernoOp α β γ μ δ g).locallyLipschitzOn (s := Set.univ))
    (Set.mem_univ u₀)

private lemma exists_closedBall_step_salernoOp (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ' > (0 : ℝ), ∀ y ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R,
      ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ y δ' u := by
  let v := salernoOp α β γ μ δ g
  let a : ℝ≥0 := ⟨R + 1, by positivity⟩
  let r : ℝ≥0 := ⟨R, hR⟩
  have hlip := lipschitzOnWith_salernoOp_closedBall α β γ μ δ g (R := (a : ℝ)) (by positivity)
  let K : ℝ≥0 := ⟨4 * Real.sqrt (1 + α ^ 2) + |1 - δ| +
    Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * (a : ℝ) ^ 2, by positivity⟩
  let L : ℝ≥0 := K * a + ⟨‖v 0‖, norm_nonneg _⟩ + 1
  have hL_pos : (0 : ℝ) < L := by positivity
  let δ' : ℝ := 1 / L
  have hδ'_pos : 0 < δ' := one_div_pos.mpr hL_pos
  have hbound : ∀ w ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) a, ‖v w‖ ≤ (L : ℝ) := by
    intro w hw
    have hns : ‖v w - v 0‖ ≤ (K : ℝ) * ‖w - 0‖ := by
      simpa only [dist_eq_norm] using hlip.dist_le_mul w hw 0 (Metric.mem_closedBall_self a.2)
    have hdw : ‖w - 0‖ ≤ (a : ℝ) := mem_closedBall_iff_norm.mp hw
    have hL_eq : (L : ℝ) = (K : ℝ) * (a : ℝ) + ‖v 0‖ + 1 := rfl
    calc ‖v w‖ ≤ ‖v w - v 0‖ + ‖v 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖w - 0‖ + ‖v 0‖ := by linarith
      _ ≤ (K : ℝ) * (a : ℝ) + ‖v 0‖ := by gcongr
      _ ≤ (L : ℝ) := by linarith
  have hmul : (L : ℝ) * max (δ' - 0) (0 - 0) ≤ (a : ℝ) - r := by
    rw [sub_zero, sub_self, max_eq_left hδ'_pos.le]
    have har : (a : ℝ) - (r : ℝ) = 1 := by
      change (R + 1) - R = 1
      ring
    rw [har]
    dsimp only [δ']
    rw [mul_one_div_cancel hL_pos.ne']
  let t₀ : Set.Icc (0 : ℝ) δ' := ⟨0, le_rfl, hδ'_pos.le⟩
  have hpl := IsPicardLindelof.of_time_independent (t₀ := t₀) hbound hlip hmul
  refine ⟨δ', hδ'_pos, fun y hy ↦ ?_⟩
  obtain ⟨u, hu0, hud⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hy
  exact ⟨u, hδ'_pos.le, hu0, fun _ _ ↦ Set.mem_univ _, hud⟩

/-- **Maximal forward existence and norm-blow-up dichotomy** for `DiscreteGL.salernoOp`:
starting from any `u₀ ∈ ℓ²(ℤ, ℂ)`, either
1. a unique global forward solution `u` exists on `[0, ∞)` (and `maxExistenceTime = ⊤`), or
2. there exist a finite maximal time `Tstar > 0` (`maxExistenceTime = ENNReal.ofReal Tstar`) and
   a unique maximal forward solution `u` on `[0, Tstar)` such that
   `salernoForwardExistenceSet = Ico 0 Tstar` and `‖u t‖ → ∞` as `t ↑ Tstar`. -/
theorem exists_maximalForwardODESol_salernoOp (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u ∧
      (∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ y →
          Set.EqOn y u (Set.Ici 0))) ∨
    (∃ Tstar > (0 : ℝ), ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      salernoForwardExistenceSet α β γ μ δ g u₀ = Set.Ico 0 Tstar ∧
      ODE.IsForwardODESolIco (salernoOp α β γ μ δ g) Set.univ u₀ Tstar u ∧
      (∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsForwardODESolIco (salernoOp α β γ μ δ g) Set.univ u₀ Tstar y →
          Set.EqOn y u (Set.Ico 0 Tstar)) ∧
      Filter.Tendsto (fun t ↦ ‖u t‖) (𝓝[<] Tstar) Filter.atTop) := by
  have hlip := (locallyLipschitz_salernoOp α β γ μ δ g).locallyLipschitzOn (s := Set.univ)
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (Set.mem_univ u₀) with
    ⟨u, hu, huniq⟩ | ⟨Tstar, hTstar, u, hS_eq, hu, huniq, _⟩
  · exact Or.inl ⟨u, hu, huniq⟩
  · refine Or.inr ⟨Tstar, hTstar, u, hS_eq, hu, huniq, ?_⟩
    rw [Filter.tendsto_atTop]
    intro R
    by_contra hnot
    let R' : ℝ := max R 0
    have hfreq : ∃ᶠ t in 𝓝[<] Tstar, ‖u t‖ < R' := by
      have hfreq0 : ∃ᶠ t in 𝓝[<] Tstar, ¬ R ≤ ‖u t‖ := Filter.not_eventually.mp hnot
      exact hfreq0.mono fun t ht ↦ lt_of_lt_of_le (not_le.mp ht) (le_max_left R 0)
    obtain ⟨δ', hδ'_pos, hstep⟩ :=
      exists_closedBall_step_salernoOp α β γ μ δ g (R := R') (le_max_right R 0)
    have hmem_nhds : Set.Ioo (max 0 (Tstar - δ' / 2)) Tstar ∈ 𝓝[<] Tstar :=
      Ioo_mem_nhdsLT (max_lt hTstar (by linarith))
    obtain ⟨t, ht_norm, ht_Ioo⟩ := (hfreq.and_eventually hmem_nhds).exists
    have ht_0 : 0 ≤ t := (le_max_left 0 (Tstar - δ' / 2)).trans ht_Ioo.1.le
    have ht_mem : u t ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ht_norm.le
    obtain ⟨u₂, hu₂⟩ := hstep (u t) ht_mem
    have hsol_glue :
        ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ (t + δ')
          (ODE.glueForward t u u₂) :=
      (hu.restrict_Icc ht_0 ht_Ioo.2).glue hu₂
    have hmem_ex : t + δ' ∈ salernoForwardExistenceSet α β γ μ δ g u₀ := ⟨_, hsol_glue⟩
    rw [salernoForwardExistenceSet_def, hS_eq] at hmem_ex
    have ht_gt : Tstar - δ' / 2 < t := (le_max_right 0 (Tstar - δ' / 2)).trans_lt ht_Ioo.1
    linarith [hmem_ex.2]

/-- The maximal forward existence time `DiscreteGL.maxExistenceTime` is strictly positive for
every initial datum `u₀`. -/
theorem maxExistenceTime_pos (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 < maxExistenceTime α β γ μ δ g u₀ := by
  obtain ⟨δ', hδ'_pos, u, hu⟩ := exists_localForwardODESol_salernoOp α β γ μ δ g u₀
  have hmem : δ' ∈ salernoForwardExistenceSet α β γ μ δ g u₀ := ⟨u, hu⟩
  exact (ENNReal.ofReal_pos.mpr hδ'_pos).trans_le
    (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hmem))

private lemma sSup_ofReal_Ico {Tstar : ℝ} (hTstar : 0 < Tstar) :
    sSup (ENNReal.ofReal '' Set.Ico 0 Tstar) = ENNReal.ofReal Tstar := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_le_ofReal ht.2.le
  · by_contra hlt
    push Not at hlt
    set b : ℝ≥0∞ := sSup (ENNReal.ofReal '' Set.Ico 0 Tstar)
    have hb_top : b < ⊤ := hlt.trans_le le_top
    have hb_lt : b.toReal < Tstar := by
      rwa [← ENNReal.ofReal_toReal hb_top.ne, ENNReal.ofReal_lt_ofReal_iff hTstar] at hlt
    have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    let t : ℝ := (b.toReal + Tstar) / 2
    have ht_mem : t ∈ Set.Ico 0 Tstar := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hbt : b < ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal hb_top.ne,
        ENNReal.ofReal_lt_ofReal_iff (by dsimp [t]; linarith)]
      dsimp [t]
      linarith
    exact not_lt_of_ge (le_sSup (Set.mem_image_of_mem ENNReal.ofReal ht_mem)) hbt

private lemma maxExistenceTime_eq_top_of_global (α β γ μ δ : ℝ)
    {g u₀ : lp (fun _ : ℤ ↦ ℂ) 2} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u) :
    maxExistenceTime α β γ μ δ g u₀ = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun y hy ↦ ?_)
  have hy_top : y < ⊤ := hy.trans_le le_top
  let R : ℝ := y.toReal + 1
  have hR : 0 ≤ R := by positivity
  have hmem : R ∈ salernoForwardExistenceSet α β γ μ δ g u₀ := ⟨u, hu.restrict_Icc hR⟩
  have hyR : y < ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hy_top.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    dsimp [R]
    linarith [ENNReal.toReal_nonneg (a := y)]
  exact hyR.trans_le (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hmem))

/-- Characterization of the forward existence set in terms of `DiscreteGL.maxExistenceTime`:
`T ∈ salernoForwardExistenceSet` if and only if `0 ≤ T` and
`ENNReal.ofReal T < maxExistenceTime`. -/
theorem mem_salernoForwardExistenceSet_iff_ofReal_lt (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} :
    T ∈ salernoForwardExistenceSet α β γ μ δ g u₀ ↔
      0 ≤ T ∧ ENNReal.ofReal T < maxExistenceTime α β γ μ δ g u₀ := by
  rcases exists_maximalForwardODESol_salernoOp α β γ μ δ g u₀ with
    ⟨u, hu, _⟩ | ⟨Tstar, hTstar, _, hS_eq, _⟩
  · rw [maxExistenceTime_eq_top_of_global α β γ μ δ hu]
    refine ⟨fun hT ↦ ⟨ODE.nonneg_of_mem_forwardExistenceSet hT, ENNReal.ofReal_lt_top⟩,
      fun ⟨hT0, _⟩ ↦ ⟨u, hu.restrict_Icc hT0⟩⟩
  · have hval : maxExistenceTime α β γ μ δ g u₀ = ENNReal.ofReal Tstar := by
      rw [maxExistenceTime_def, hS_eq, sSup_ofReal_Ico hTstar]
    rw [hS_eq, hval]
    refine ⟨fun ⟨hT0, hTlt⟩ ↦ ⟨hT0, (ENNReal.ofReal_lt_ofReal_iff hTstar).mpr hTlt⟩,
      fun ⟨hT0, hTlt⟩ ↦ ⟨hT0, (ENNReal.ofReal_lt_ofReal_iff hTstar).mp hTlt⟩⟩

/-- `DiscreteGL.maxExistenceTime` equals `⊤` if and only if a global forward solution exists on
`[0, ∞)`. -/
theorem maxExistenceTime_eq_top_iff (α β γ μ δ : ℝ) (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) :
    maxExistenceTime α β γ μ δ g u₀ = ⊤ ↔
      ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u := by
  constructor
  · intro htop
    rcases exists_maximalForwardODESol_salernoOp α β γ μ δ g u₀ with
      ⟨u, hu, _⟩ | ⟨Tstar, hTstar, _, hS_eq, _⟩
    · exact ⟨u, hu⟩
    · have hval : maxExistenceTime α β γ μ δ g u₀ = ENNReal.ofReal Tstar := by
        rw [maxExistenceTime_def, hS_eq, sSup_ofReal_Ico hTstar]
      rw [htop] at hval
      exact False.elim (ENNReal.ofReal_ne_top hval.symm)
  · rintro ⟨u, hu⟩
    exact maxExistenceTime_eq_top_of_global α β γ μ δ hu

/-- **Global existence from a priori norm bounds**: if every local forward solution of
`DiscreteGL.salernoOp α β γ μ δ g` starting at `u₀` remains bounded in norm by `M`, then a
unique global forward solution exists on `[0, ∞)` and stays bounded by `M`. -/
theorem existsUnique_globalForwardODESol_salernoOp_of_norm_bound (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {M : ℝ}
    (hbound : ∀ T ≥ (0 : ℝ), ∀ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u →
        ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ M) :
    ∃ u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u ∧
      (∀ t ∈ Set.Ici 0, ‖u t‖ ≤ M) ∧
      ∀ y : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ y →
          Set.EqOn y u (Set.Ici 0) := by
  rcases exists_maximalForwardODESol_salernoOp α β γ μ δ g u₀ with
    ⟨u, hu, huniq⟩ | ⟨Tstar, hTstar, u, _, hu, _, hblow⟩
  · exact ⟨u, hu, fun t ht ↦ hbound t ht u (hu.restrict_Icc ht) t ⟨ht, le_rfl⟩, huniq⟩
  · rw [Filter.tendsto_atTop] at hblow
    obtain ⟨t, ht_norm, ht_Ico⟩ := ((hblow (M + 1)).and (Ico_mem_nhdsLT hTstar)).exists
    have hle := hbound t ht_Ico.1 u (hu.restrict_Icc ht_Ico.1 ht_Ico.2) t ⟨ht_Ico.1, le_rfl⟩
    linarith

/-- Any local forward ODE solution of `DiscreteGL.salernoOp` on `[0, T]` with `0 < T` belongs to
$C^1([0, T], \ell^2(\mathbb{Z}, \mathbb{C}))$. -/
theorem contDiffOn_one_of_isLocalForwardODESol_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} (hT : 0 < T) {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u) :
    ContDiffOn ℝ 1 u (Set.Icc 0 T) := by
  have h0 : ContDiffOn ℝ 0 (salernoOp α β γ μ δ g) Set.univ :=
    contDiffOn_zero.mpr (continuous_salernoOp α β γ μ δ g).continuousOn
  exact TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (uniqueDiffOn_Icc hT) h0
    (mapsTo_univ _ _) (fun t ht ↦ hu.hasDerivWithinAt ht)

/-- Any global forward ODE solution of `DiscreteGL.salernoOp` on `[0, ∞)` belongs to
$C^1([0, \infty), \ell^2(\mathbb{Z}, \mathbb{C}))$. -/
theorem contDiffOn_one_of_isGlobalForwardODESol_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsGlobalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ u) :
    ContDiffOn ℝ 1 u (Set.Ici 0) := by
  have h0 : ContDiffOn ℝ 0 (salernoOp α β γ μ δ g) Set.univ :=
    contDiffOn_zero.mpr (continuous_salernoOp α β γ μ δ g).continuousOn
  exact TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (uniqueDiffOn_Ici 0) h0
    (mapsTo_univ _ _) (fun t ht ↦ hu.hasDerivWithinAt ht)

/-- **Continuous dependence on initial data in $C([0, T], \ell^2(\mathbb{Z}, \mathbb{C}))$**:
if `u` is a local forward solution of `DiscreteGL.salernoOp` on `[0, T]` starting at `u₀`, then for
every `ε > 0` there exists `r > 0` such that every `v₀` with `‖v₀ - u₀‖ < r` also admits a
solution `v` on `[0, T]` satisfying `∀ t ∈ [0, T], ‖v t - u t‖ < ε` and
`dist (v|_{[0, T]}) (u|_{[0, T]}) < ε` in $C([0, T], \ell^2(\mathbb{Z}, \mathbb{C}))$. -/
theorem continuous_dependence_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2, ‖v₀ - u₀‖ < r →
      ∃ (v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2)
        (hv : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ v₀ T v),
        (∀ t ∈ Set.Icc 0 T, ‖v t - u t‖ < ε) ∧
          dist (⟨(Set.Icc 0 T).domRestrict v,
              continuousOn_iff_continuous_domRestrict.mp hv.continuousOn⟩ :
              C(Set.Icc 0 T, lp (fun _ : ℤ ↦ ℂ) 2))
            ⟨(Set.Icc 0 T).domRestrict u,
              continuousOn_iff_continuous_domRestrict.mp hu.continuousOn⟩ < ε := by
  have hT : 0 ≤ T := hu.nonneg
  have hcomp_norm : IsCompact ((fun t ↦ ‖u t‖) '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn hu.continuousOn.norm
  obtain ⟨M', hM'⟩ := hcomp_norm.bddAbove
  let R : ℝ := max M' 0 + 1
  have hR_pos : 0 ≤ R := by dsimp [R]; positivity
  have hu_R : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ max M' 0 := fun t ht ↦
    (hM' ⟨t, ht, rfl⟩).trans (le_max_left M' 0)
  let K : ℝ≥0 := ⟨4 * Real.sqrt (1 + α ^ 2) + |1 - δ| +
    Real.sqrt (1 + β ^ 2) * (3 * |γ| + 3 * |μ|) * R ^ 2, by positivity⟩
  have hlip : LipschitzOnWith K (salernoOp α β γ μ δ g) (Metric.closedBall 0 R) :=
    lipschitzOnWith_salernoOp_closedBall α β γ μ δ g hR_pos
  let η : ℝ := min ε 1 / 2
  have hη_pos : 0 < η := half_pos (lt_min hε zero_lt_one)
  have hη_lt_one : η < 1 := by
    have : min ε 1 ≤ 1 := min_le_right ε 1
    dsimp [η]
    linarith
  have hη_lt_eps : η < ε := by
    have : min ε 1 ≤ ε := min_le_left ε 1
    dsimp [η]
    linarith
  let r : ℝ := η * Real.exp (-(K : ℝ) * T)
  have hr_pos : 0 < r := mul_pos hη_pos (Real.exp_pos _)
  refine ⟨r, hr_pos, fun v₀ hv₀ ↦ ?_⟩
  have hv₀_lt_eta : ‖v₀ - u₀‖ < η := by
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.2
    have hexp_le : Real.exp (-(K : ℝ) * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hK0, hT])
    calc ‖v₀ - u₀‖ < r := hv₀
      _ = η * Real.exp (-(K : ℝ) * T) := rfl
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hexp_le hη_pos.le
      _ = η := mul_one η
  have htrap_step : ∀ {T' : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2},
      T' ≤ T → ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ v₀ T' v →
        ∀ t ∈ Set.Icc 0 T', ‖v t - u t‖ < 1 := by
    intro T' v hT'T hv t ht
    by_contra hge
    push Not at hge
    let S : Set ℝ := {s ∈ Set.Icc 0 t | 1 ≤ ‖v s - u s‖}
    have hS_closed : IsClosed S := by
      have hcont_diff : ContinuousOn (fun s ↦ ‖v s - u s‖) (Set.Icc 0 t) :=
        ((hv.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub
          (hu.continuousOn.mono (Icc_subset_Icc_right (ht.2.trans hT'T)))).norm
      exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_0 : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ ?_
      have h1 := ht₁_mem.2
      rw [← h0, hv.apply_zero, hu.apply_zero] at h1
      linarith [hv₀_lt_eta, hη_lt_one]
    have h_lt_one : ∀ s ∈ Set.Ico 0 t₁, ‖v s - u s‖ < 1 := fun s hs ↦ by
      by_contra hs_ge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hs_ge⟩)
        hs.2
    have hv_in : ∀ s ∈ Set.Ico 0 t₁, v s ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R :=
      fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans (ht₁_mem.1.2.trans (ht.2.trans hT'T))⟩
        calc ‖v s‖ = ‖u s + (v s - u s)‖ := by abel_nf
          _ ≤ ‖u s‖ + ‖v s - u s‖ := norm_add_le _ _
          _ ≤ max M' 0 + 1 := add_le_add (hu_R s hs_T) (h_lt_one s hs).le
    have hu_in : ∀ s ∈ Set.Ico 0 t₁, u s ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R :=
      fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans (ht₁_mem.1.2.trans (ht.2.trans hT'T))⟩
        exact (hu_R s hs_T).trans (by dsimp [R]; linarith)
    have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ salernoOp α β γ μ δ g)
      (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := t₁)
      (f := v) (g := u) (δ := ‖v₀ - u₀‖)
      (fun _ _ ↦ hlip)
      (hv.continuousOn.mono (Icc_subset_Icc_right (ht₁_mem.1.2.trans ht.2)))
      (fun s hs ↦ hv.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le (ht₁_mem.1.2.trans ht.2)⟩)
      hv_in
      (hu.continuousOn.mono (Icc_subset_Icc_right (ht₁_mem.1.2.trans (ht.2.trans hT'T))))
      (fun s hs ↦ hu.hasDerivWithinAt_Ici
        ⟨hs.1, hs.2.trans_le (ht₁_mem.1.2.trans (ht.2.trans hT'T))⟩)
      hu_in (by rw [dist_eq_norm, hv.apply_zero, hu.apply_zero])
      t₁ ⟨ht₁_0.le, le_rfl⟩
    rw [dist_eq_norm, sub_zero] at hgr
    have hlt_eta : ‖v₀ - u₀‖ * Real.exp ((K : ℝ) * t₁) < η := by
      have hexp_le : Real.exp ((K : ℝ) * t₁) ≤ Real.exp ((K : ℝ) * T) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ht₁_mem.1.2.trans (ht.2.trans hT'T)) K.2)
      calc ‖v₀ - u₀‖ * Real.exp ((K : ℝ) * t₁)
          < r * Real.exp ((K : ℝ) * t₁) := mul_lt_mul_of_pos_right hv₀ (Real.exp_pos _)
        _ ≤ r * Real.exp ((K : ℝ) * T) := mul_le_mul_of_nonneg_left hexp_le hr_pos.le
        _ = η := by
            dsimp [r]
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    linarith [ht₁_mem.2, hlt_eta, hη_lt_one]
  have hex_v : ∃ v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
      ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ v₀ T v := by
    rcases exists_maximalForwardODESol_salernoOp α β γ μ δ g v₀ with
      ⟨v, hv, _⟩ | ⟨Tstar, hTstar, v, _, hv, _, hblow⟩
    · exact ⟨v, hv.restrict_Icc hT⟩
    · by_cases hle : T < Tstar
      · exact ⟨v, hv.restrict_Icc hT hle⟩
      · have hTstar_le : Tstar ≤ T := not_lt.mp hle
        rw [Filter.tendsto_atTop] at hblow
        obtain ⟨t, ht_norm, ht_Ico⟩ := ((hblow (R + 1)).and (Ico_mem_nhdsLT hTstar)).exists
        have ht_lt : ‖v t - u t‖ < 1 :=
          htrap_step (ht_Ico.2.le.trans hTstar_le) (hv.restrict_Icc ht_Ico.1 ht_Ico.2)
            t ⟨ht_Ico.1, le_rfl⟩
        have ht_le : ‖v t‖ ≤ R := by
          have hs_T : t ∈ Set.Icc 0 T := ⟨ht_Ico.1, ht_Ico.2.le.trans hTstar_le⟩
          calc ‖v t‖ = ‖u t + (v t - u t)‖ := by abel_nf
            _ ≤ ‖u t‖ + ‖v t - u t‖ := norm_add_le _ _
            _ ≤ max M' 0 + 1 := add_le_add (hu_R t hs_T) ht_lt.le
        linarith
  obtain ⟨v, hv⟩ := hex_v
  have hlt1 : ∀ t ∈ Set.Icc 0 T, ‖v t - u t‖ < 1 := htrap_step le_rfl hv
  have hv_in : ∀ t ∈ Set.Ico 0 T, v t ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R :=
    fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖v t‖ = ‖u t + (v t - u t)‖ := by abel_nf
        _ ≤ ‖u t‖ + ‖v t - u t‖ := norm_add_le _ _
        _ ≤ max M' 0 + 1 := add_le_add (hu_R t (Ico_subset_Icc_self ht))
            (hlt1 t (Ico_subset_Icc_self ht)).le
  have hu_in : ∀ t ∈ Set.Ico 0 T, u t ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℂ) 2) R :=
    fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hu_R t (Ico_subset_Icc_self ht)).trans (by dsimp [R]; linarith)
  have hgr : ∀ t ∈ Set.Icc 0 T, ‖v t - u t‖ < ε := fun t ht ↦ by
    have hle := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ salernoOp α β γ μ δ g)
      (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := T)
      (f := v) (g := u) (δ := ‖v₀ - u₀‖)
      (fun _ _ ↦ hlip) hv.continuousOn (fun s hs ↦ hv.hasDerivWithinAt_Ici hs) hv_in
      hu.continuousOn (fun s hs ↦ hu.hasDerivWithinAt_Ici hs) hu_in
      (by rw [dist_eq_norm, hv.apply_zero, hu.apply_zero]) t ht
    rw [dist_eq_norm, sub_zero] at hle
    have hexp_le : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
    have hlt_eta : ‖v₀ - u₀‖ * Real.exp ((K : ℝ) * t) < η := by
      calc ‖v₀ - u₀‖ * Real.exp ((K : ℝ) * t)
          < r * Real.exp ((K : ℝ) * t) := mul_lt_mul_of_pos_right hv₀ (Real.exp_pos _)
        _ ≤ r * Real.exp ((K : ℝ) * T) := mul_le_mul_of_nonneg_left hexp_le hr_pos.le
        _ = η := by
            dsimp [r]
            rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    exact (hle.trans_lt hlt_eta).trans hη_lt_eps
  refine ⟨v, hv, hgr, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  rintro ⟨t, ht⟩
  simpa only [ContinuousMap.coe_mk, Set.domRestrict_apply, dist_eq_norm] using hgr t ht

/-- **Lower semicontinuity of the maximal existence time** `DiscreteGL.maxExistenceTime` with
respect to the initial condition `u₀ ∈ ℓ²(ℤ, ℂ)`. -/
theorem lowerSemicontinuous_maxExistenceTime (α β γ μ δ : ℝ) (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    LowerSemicontinuous (maxExistenceTime α β γ μ δ g) := by
  intro u₀ y hy
  change y < maxExistenceTime α β γ μ δ g u₀ at hy
  rw [maxExistenceTime_def, lt_sSup_iff] at hy
  obtain ⟨_, ⟨T, hT_mem, rfl⟩, hyT⟩ := hy
  obtain ⟨u, hu⟩ := hT_mem
  obtain ⟨r, hr_pos, hdep⟩ :=
    continuous_dependence_salernoOp α β γ μ δ g u₀ hu zero_lt_one
  refine Filter.mem_of_superset (Metric.ball_mem_nhds u₀ hr_pos) fun v₀ hv₀ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hv₀
  obtain ⟨v, hv, _⟩ := hdep v₀ hv₀
  have hv_mem : T ∈ salernoForwardExistenceSet α β γ μ δ g v₀ := ⟨v, hv⟩
  exact hyT.trans_le (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hv_mem))

end WellPosedness

/-! ### 4. Energy Balance, Tail-Cutoff, and Difference Derivative Identities -/

section EnergyIdentities

private lemma inner_real_smul_cast_left (r : ℝ) (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪((r : ℝ) : ℂ) • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ := by
  have hsmul : ((r : ℝ) : ℂ) • u = r • u := by
    ext n
    rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul]
  rw [hsmul, real_inner_smul_left]

private lemma salernoNonlin_coord_inner_re (β γ μ : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (salernoNonlinOp β γ μ v n * starRingEnd ℂ (v n)).re =
      -γ * ‖v n‖ ^ 4 -
        (μ / 2) *
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re := by
  let c : ℂ := (1 : ℂ) + (β : ℂ) * Complex.I
  have hmul : v n * starRingEnd ℂ (v n) = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
  have hsplit :
      salernoNonlinOp β γ μ v n * starRingEnd ℂ (v n) =
        -((c * ((‖v n‖ ^ 2 : ℂ) * (v n * starRingEnd ℂ (v n)))) * (γ : ℂ)) -
          ((μ / 2 : ℝ) : ℂ) *
            ((c * ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)) := by
    rw [salernoNonlinOp_apply]
    dsimp only [c]
    ring
  have hre1 :
      (-((c * ((‖v n‖ ^ 2 : ℂ) * (v n * starRingEnd ℂ (v n)))) * (γ : ℂ))).re =
        -γ * ‖v n‖ ^ 4 := by
    rw [hmul]
    have hpow : (‖v n‖ ^ 2 : ℂ) * ((‖v n‖ ^ 2 : ℝ) : ℂ) = ((‖v n‖ ^ 4 : ℝ) : ℂ) := by
      push_cast
      ring
    have hmul_c :
        c * ((‖v n‖ ^ 4 : ℝ) : ℂ) * (γ : ℂ) = ((γ * ‖v n‖ ^ 4 : ℝ) : ℂ) * c := by
      push_cast
      ring
    rw [hpow, Complex.neg_re, hmul_c, Complex.re_ofReal_mul]
    simp [c]
  rw [hsplit, Complex.sub_re, hre1, Complex.re_ofReal_mul]

private lemma summable_nonlocal_inner_re (β : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable fun n : ℤ ↦
      ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re := by
  have hs := lpTwo_summable_inner_mul_re (salernoNonlinOp β 0 1 v) v
  have hcongr :
      (fun n : ℤ ↦
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re) =
        fun n : ℤ ↦ (-2 : ℝ) * (salernoNonlinOp β 0 1 v n * starRingEnd ℂ (v n)).re := by
    ext n
    rw [salernoNonlin_coord_inner_re]
    ring
  rw [hcongr]
  exact hs.mul_left (-2)

private lemma inner_salernoNonlinOp_self (β γ μ : ℝ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪salernoNonlinOp β γ μ v, v⟫_ℝ =
      -γ * ∑' n : ℤ, ‖v n‖ ^ 4 -
        (μ / 2) * ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re := by
  rw [lpTwo_inner_real_eq_tsum]
  have hs1 : Summable fun n : ℤ ↦ -γ * ‖v n‖ ^ 4 :=
    (lpTwo_summable_norm_pow_four v).mul_left (-γ)
  have hs2 : Summable fun n : ℤ ↦
      (μ / 2) *
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re :=
    (summable_nonlocal_inner_re β v).mul_left (μ / 2)
  have hfun :
      (fun n : ℤ ↦ (salernoNonlinOp β γ μ v n * starRingEnd ℂ (v n)).re) =
        fun n : ℤ ↦ -γ * ‖v n‖ ^ 4 -
          (μ / 2) *
            ((((1 : ℂ) + (β : ℂ) * Complex.I) *
              ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re :=
    funext (salernoNonlin_coord_inner_re β γ μ v)
  rw [hfun, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]

private lemma hasDerivWithinAt_norm_sq_of_sol {v : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2}
    {u₀ : lp (fun _ : ℤ ↦ ℂ) 2} {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol v Set.univ u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪v (u t), u t⟫_ℝ) (Set.Icc 0 T) t := by
  have hd := (hu.hasDerivWithinAt ht).inner (𝕜 := ℝ) (hu.hasDerivWithinAt ht)
  have heq : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ ⟪u s, u s⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (u s)).symm
  rw [heq]
  refine hd.congr_deriv ?_
  rw [real_inner_comm (u t) (v (u t))]
  ring

/-- **Exact $\ell^2$-norm energy balance identity for `DiscreteGL.salernoOp`** along any local
forward ODE solution on `[0, T]`. -/
theorem hasDerivWithinAt_norm_sq_salernoOp (α β γ μ δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * (δ - 1) * ‖u t‖ ^ 2 - 2 * ∑' n : ℤ, ‖u t (n + 1) - u t n‖ ^ 2 -
        2 * γ * ∑' n : ℤ, ‖u t n‖ ^ 4 -
        μ * ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖u t n‖ ^ 2 : ℂ) * (u t (n + 1) + u t (n - 1)))) * starRingEnd ℂ (u t n)).re +
        2 * ⟪g, u t⟫_ℝ)
      (Set.Icc 0 T) t := by
  refine (hasDerivWithinAt_norm_sq_of_sol hu ht).congr_deriv ?_
  let x := u t
  have hinner :
      ⟪salernoOp α β γ μ δ g x, x⟫_ℝ =
        ⟪dglLinearOp α x, x⟫_ℝ + ⟪((1 - δ : ℝ) : ℂ) • x, x⟫_ℝ +
          ⟪salernoNonlinOp β γ μ x, x⟫_ℝ + ⟪g, x⟫_ℝ := by
    rw [salernoOp_def, salernoPerturb_def, inner_add_left, inner_add_left, inner_add_left]
    ring
  rw [hinner, dglLinearOp_apply, inner_smul_discreteLaplacian_self α x,
    inner_real_smul_cast_left (1 - δ) x x, real_inner_self_eq_norm_sq x,
    inner_salernoNonlinOp_self β γ μ x]
  dsimp only [x]
  ring

/-- **Exact L-DGL energy balance identity**: along any local forward solution `u` of
`DiscreteGL.ldglOp α β δ g` on `[0, T]`,
$\frac{d}{dt}\|u(t)\|^2 = -2(\delta - 1)\|u(t)\|^2 - 2\sum_n |u_{n+1}-u_n|^2 -
2\sum_n |u_n|^4 + 2\mathrm{Re}\langle g, u(t)\rangle$. -/
theorem hasDerivWithinAt_norm_sq_ldglOp (α β δ : ℝ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖u s‖ ^ 2)
      (-2 * (δ - 1) * ‖u t‖ ^ 2 - 2 * ∑' n : ℤ, ‖u t (n + 1) - u t n‖ ^ 2 -
        2 * ∑' n : ℤ, ‖u t n‖ ^ 4 + 2 * ⟪g, u t⟫_ℝ)
      (Set.Icc 0 T) t := by
  have hu' : ODE.IsLocalForwardODESol (salernoOp α β 1 0 δ g) Set.univ u₀ T u := by
    simpa only [ldglOp_def] using hu
  refine (hasDerivWithinAt_norm_sq_salernoOp α β 1 0 δ g u₀ hu' ht).congr_deriv ?_
  ring

/-- **Exact NL-DGL energy balance identity** (using the symmetric neighbor sum
$v_{n+1} + v_{n-1}$): along any local forward solution `v` of
`DiscreteGL.nldglOp α β δ g` on `[0, T]`,
$\frac{d}{dt}\|v(t)\|^2 = -2(\delta - 1)\|v(t)\|^2 - 2\sum_n |v_{n+1}-v_n|^2 -
\mathrm{Re}\sum_n (1+i\beta)|v_n|^2(v_{n+1}+v_{n-1})\overline{v_n} +
2\mathrm{Re}\langle g, v(t)\rangle$. -/
theorem hasDerivWithinAt_norm_sq_nldglOp (α β δ : ℝ)
    (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖v s‖ ^ 2)
      (-2 * (δ - 1) * ‖v t‖ ^ 2 - 2 * ∑' n : ℤ, ‖v t (n + 1) - v t n‖ ^ 2 -
        ∑' n : ℤ,
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v t n‖ ^ 2 : ℂ) * (v t (n + 1) + v t (n - 1)))) * starRingEnd ℂ (v t n)).re +
        2 * ⟪g, v t⟫_ℝ)
      (Set.Icc 0 T) t := by
  have hv' : ODE.IsLocalForwardODESol (salernoOp α β 0 1 δ g) Set.univ v₀ T v := by
    simpa only [nldglOp_def] using hv
  refine (hasDerivWithinAt_norm_sq_salernoOp α β 0 1 δ g v₀ hv' ht).congr_deriv ?_
  ring

private lemma summable_tailWeight_nonlocal_inner_re (β : ℝ) (K : ℕ)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable fun n : ℤ ↦ tailWeight K n *
      ((((1 : ℂ) + (β : ℂ) * Complex.I) *
        ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re := by
  have hs := lpTwo_summable_inner_mul_re (salernoNonlinOp β 0 1 v) (tailWeightOp K v)
  have hcongr :
      (fun n : ℤ ↦ tailWeight K n *
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re) =
        fun n : ℤ ↦ (-2 : ℝ) *
          (salernoNonlinOp β 0 1 v n * starRingEnd ℂ (tailWeightOp K v n)).re := by
    ext n
    rw [tailWeightOp_apply, map_mul, Complex.conj_ofReal,
      show salernoNonlinOp β 0 1 v n * ((tailWeight K n : ℂ) * starRingEnd ℂ (v n)) =
        ((tailWeight K n : ℂ)) * (salernoNonlinOp β 0 1 v n * starRingEnd ℂ (v n)) from by ring,
      Complex.re_ofReal_mul, salernoNonlin_coord_inner_re]
    ring
  rw [hcongr]
  exact hs.mul_left (-2)

private lemma summable_tailWeight_norm_pow_four (K : ℕ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    Summable fun n : ℤ ↦ tailWeight K n * ‖v n‖ ^ 4 :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (tailWeight_nonneg K n) (by positivity))
    (fun n ↦ mul_le_of_le_one_left (by positivity) (tailWeight_le_one K n))
    (lpTwo_summable_norm_pow_four v)

private lemma inner_salernoNonlinOp_tailWeightOp (β γ μ : ℝ) (K : ℕ)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪salernoNonlinOp β γ μ v, tailWeightOp K v⟫_ℝ =
      -γ * ∑' n : ℤ, tailWeight K n * ‖v n‖ ^ 4 -
        (μ / 2) * ∑' n : ℤ, tailWeight K n *
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re := by
  rw [lpTwo_inner_real_eq_tsum]
  have hs1 : Summable fun n : ℤ ↦ -γ * (tailWeight K n * ‖v n‖ ^ 4) :=
    (summable_tailWeight_norm_pow_four K v).mul_left (-γ)
  have hs2 : Summable fun n : ℤ ↦
      (μ / 2) * (tailWeight K n *
        ((((1 : ℂ) + (β : ℂ) * Complex.I) *
          ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re) :=
    (summable_tailWeight_nonlocal_inner_re β K v).mul_left (μ / 2)
  have hfun :
      (fun n : ℤ ↦ (salernoNonlinOp β γ μ v n * starRingEnd ℂ (tailWeightOp K v n)).re) =
        fun n : ℤ ↦ -γ * (tailWeight K n * ‖v n‖ ^ 4) -
          (μ / 2) * (tailWeight K n *
            ((((1 : ℂ) + (β : ℂ) * Complex.I) *
              ((‖v n‖ ^ 2 : ℂ) * (v (n + 1) + v (n - 1)))) * starRingEnd ℂ (v n)).re) := by
    ext n
    rw [tailWeightOp_apply, map_mul, Complex.conj_ofReal,
      show salernoNonlinOp β γ μ v n * ((tailWeight K n : ℂ) * starRingEnd ℂ (v n)) =
        (tailWeight K n : ℂ) * (salernoNonlinOp β γ μ v n * starRingEnd ℂ (v n)) from by ring,
      Complex.re_ofReal_mul, salernoNonlin_coord_inner_re]
    ring
  rw [hfun, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]

/-- **Tail-cutoff energy balance identity for `DiscreteGL.salernoOp`**:
derivative of `t ↦ ⟪tailWeightOp K (u t), u t⟫_ℝ` along any local forward solution `u` on
`[0, T]`, cleanly decomposed into the commutator linear term, damping term, local/nonlocal cubic
terms, and forcing pairing. -/
theorem hasDerivWithinAt_tailWeight_salernoOp (α β γ μ δ : ℝ) (K : ℕ)
    (g u₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (salernoOp α β γ μ δ g) Set.univ u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ⟪tailWeightOp K (u s), u s⟫_ℝ)
      (2 * ⟪dglLinearOp α (u t), tailWeightOp K (u t)⟫_ℝ +
        2 * (1 - δ) * ⟪tailWeightOp K (u t), u t⟫_ℝ -
        2 * γ * ∑' n : ℤ, tailWeight K n * ‖u t n‖ ^ 4 -
        μ * ∑' n : ℤ, tailWeight K n *
          ((((1 : ℂ) + (β : ℂ) * Complex.I) *
            ((‖u t n‖ ^ 2 : ℂ) * (u t (n + 1) + u t (n - 1)))) * starRingEnd ℂ (u t n)).re +
        2 * ⟪g, tailWeightOp K (u t)⟫_ℝ)
      (Set.Icc 0 T) t := by
  have h1 : HasDerivWithinAt (fun s ↦ tailWeightOp K (u s))
      (tailWeightOp K (salernoOp α β γ μ δ g (u t))) (Set.Icc 0 T) t :=
    (tailWeightOp K).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hd := h1.inner (𝕜 := ℝ) (hu.hasDerivWithinAt ht)
  refine hd.congr_deriv ?_
  have hsymm : ⟪tailWeightOp K (salernoOp α β γ μ δ g (u t)), u t⟫_ℝ =
      ⟪salernoOp α β γ μ δ g (u t), tailWeightOp K (u t)⟫_ℝ :=
    tailWeightOp_symmetric K (salernoOp α β γ μ δ g (u t)) (u t)
  have hcomm : ⟪tailWeightOp K (u t), salernoOp α β γ μ δ g (u t)⟫_ℝ =
      ⟪salernoOp α β γ μ δ g (u t), tailWeightOp K (u t)⟫_ℝ :=
    real_inner_comm _ _
  let x := u t
  have hinner :
      ⟪salernoOp α β γ μ δ g x, tailWeightOp K x⟫_ℝ =
        ⟪dglLinearOp α x, tailWeightOp K x⟫_ℝ + ⟪((1 - δ : ℝ) : ℂ) • x, tailWeightOp K x⟫_ℝ +
          ⟪salernoNonlinOp β γ μ x, tailWeightOp K x⟫_ℝ + ⟪g, tailWeightOp K x⟫_ℝ := by
    rw [salernoOp_def, salernoPerturb_def, inner_add_left, inner_add_left, inner_add_left]
    ring
  rw [hcomm, hsymm, hinner, inner_real_smul_cast_left (1 - δ) x (tailWeightOp K x),
    real_inner_comm x (tailWeightOp K x), inner_salernoNonlinOp_tailWeightOp β γ μ K x]
  dsimp only [x]
  ring

/-- **Difference energy derivative identity between L-DGL and NL-DGL**: for local forward
solutions `u` of `DiscreteGL.ldglOp α β δ g` and `v` of `DiscreteGL.nldglOp α β δ g`
on `[0, T]`, with $\Delta = u - v$,
$\frac{d}{dt}\|u(t) - v(t)\|^2 = 2(1 - \delta)\|u(t) - v(t)\|^2 -
2\sum_n |\Delta_{n+1}(t) - \Delta_n(t)|^2 +
2\mathrm{Re}\langle \mathrm{salernoNonlinOp}\,\beta\,1\,0\,(u(t)) -
\mathrm{salernoNonlinOp}\,\beta\,0\,1\,(v(t)), u(t) - v(t)\rangle$. -/
theorem hasDerivWithinAt_norm_sq_ldgl_sub_nldgl (α β δ : ℝ)
    (g u₀ v₀ : lp (fun _ : ℤ ↦ ℂ) 2) {T : ℝ} {u v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ODE.IsLocalForwardODESol (ldglOp α β δ g) Set.univ u₀ T u)
    (hv : ODE.IsLocalForwardODESol (nldglOp α β δ g) Set.univ v₀ T v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ‖u s - v s‖ ^ 2)
      (2 * (1 - δ) * ‖u t - v t‖ ^ 2 -
        2 * ∑' n : ℤ, ‖(u t - v t) (n + 1) - (u t - v t) n‖ ^ 2 +
        2 * ⟪salernoNonlinOp β 1 0 (u t) - salernoNonlinOp β 0 1 (v t), u t - v t⟫_ℝ)
      (Set.Icc 0 T) t := by
  have hd_sub := (hu.hasDerivWithinAt ht).sub (hv.hasDerivWithinAt ht)
  have hd_norm := hd_sub.inner (𝕜 := ℝ) hd_sub
  have heq : (fun s ↦ ‖u s - v s‖ ^ 2) = fun s ↦ ⟪u s - v s, u s - v s⟫_ℝ :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (u s - v s)).symm
  rw [heq]
  refine hd_norm.congr_deriv ?_
  let Δ : lp (fun _ : ℤ ↦ ℂ) 2 := u t - v t
  have hdiff_op :
      ldglOp α β δ g (u t) - nldglOp α β δ g (v t) =
        dglLinearOp α Δ + ((1 - δ : ℝ) : ℂ) • Δ +
          (salernoNonlinOp β 1 0 (u t) - salernoNonlinOp β 0 1 (v t)) := by
    rw [ldglOp_apply, nldglOp_apply, salernoOp_def, salernoOp_def, salernoPerturb_def,
      salernoPerturb_def]
    dsimp only [Δ]
    rw [map_sub, smul_sub]
    abel
  have hsub_t : (u - v) t = Δ := rfl
  have hcomm : ⟪Δ, ldglOp α β δ g (u t) - nldglOp α β δ g (v t)⟫_ℝ =
      ⟪ldglOp α β δ g (u t) - nldglOp α β δ g (v t), Δ⟫_ℝ := real_inner_comm _ _
  rw [hsub_t, hcomm, hdiff_op, inner_add_left, inner_add_left, dglLinearOp_apply,
    inner_smul_discreteLaplacian_self α Δ, inner_real_smul_cast_left (1 - δ) Δ Δ,
    real_inner_self_eq_norm_sq Δ]
  dsimp only [Δ]
  ring

/-- Upper bound for the right-hand side of `DiscreteGL.hasDerivWithinAt_norm_sq_ldgl_sub_nldgl`
in terms of `‖u‖ ^ 3 + ‖v‖ ^ 3` and `‖u - v‖`. -/
theorem deriv_norm_sq_ldgl_sub_nldgl_le (β δ : ℝ) (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    2 * (1 - δ) * ‖u - v‖ ^ 2 -
        2 * ∑' n : ℤ, ‖(u - v) (n + 1) - (u - v) n‖ ^ 2 +
        2 * ⟪salernoNonlinOp β 1 0 u - salernoNonlinOp β 0 1 v, u - v⟫_ℝ ≤
      2 * (1 - δ) * ‖u - v‖ ^ 2 +
        2 * Real.sqrt (1 + β ^ 2) * (‖u‖ ^ 3 + ‖v‖ ^ 3) * ‖u - v‖ := by
  have htsum : 0 ≤ ∑' n : ℤ, ‖(u - v) (n + 1) - (u - v) n‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hcs : ⟪salernoNonlinOp β 1 0 u - salernoNonlinOp β 0 1 v, u - v⟫_ℝ ≤
      Real.sqrt (1 + β ^ 2) * (‖u‖ ^ 3 + ‖v‖ ^ 3) * ‖u - v‖ := by
    have h1 := real_inner_le_norm (salernoNonlinOp β 1 0 u - salernoNonlinOp β 0 1 v) (u - v)
    have h2 : ‖salernoNonlinOp β 1 0 u - salernoNonlinOp β 0 1 v‖ ≤
        Real.sqrt (1 + β ^ 2) * (‖u‖ ^ 3 + ‖v‖ ^ 3) := by
      have hu := norm_salernoNonlinOp_le β 1 0 u
      have hv := norm_salernoNonlinOp_le β 0 1 v
      simp only [abs_one, abs_zero, add_zero, zero_add, mul_one] at hu hv
      exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  linarith

end EnergyIdentities

end Papers.arxiv_2104_00338

end
