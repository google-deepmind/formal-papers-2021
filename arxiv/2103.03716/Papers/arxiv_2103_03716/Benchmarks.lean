module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_03716.Categorical
public import Papers.arxiv_2103_03716.Core
public import Papers.arxiv_2103_03716.Defs
public import Papers.arxiv_2103_03716.Discrete
public import Papers.arxiv_2103_03716.Ensemble
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Papers.arxiv_2103_03716.SurfacesAndBounds

/-!
# Multi-Objective Robustness, Ensemble LCB, and Optimum Shift (`arXiv:2103.03716v2`)

This module formalizes the multi-objective robustness measures, hierarchical LCB scalarization
properties for noisy HPLC protocol optimization, zero-truncated normal support/normalization, and
robust optimum shift phenomena from Sections III, VI, and Supplementary Information Section S.1.D of
Aldeghi, Häse, Hickman, Tamblyn, and Aspuru-Guzik, *Golem: An algorithm for robust experiment and
process optimization* (`arXiv:2103.03716v2`).

## Main declarations

All declarations reside inside `namespace Papers.arxiv_2103_03716`:

- **Multi-objective robustness and scalarization (`Section III.B`, `SI S.1.D`)**:
  - `outputStd`: standard deviation $\sigma[f(\widetilde{\bm{x}})] = \mathrm{Var}[f]^{1/2}$ (with
    closed forms `outputStd_regressionTree_pi`, `outputStd_discreteRegressionTree_pi`,
    `outputStd_categoricalTree_pi`, `outputStd_treeEnsemble_pi`).
  - `meanStdWeightedObj`: weighted-sum scalarization
    $g_{w_1, w_2}(\bm{x}) = w_1 \mathbb{E}[f(\widetilde{\bm{x}})]
    + w_2 \sigma[f(\widetilde{\bm{x}})]$, including Pareto-dominance monotonicity.
- **Ensemble lower confidence bound and HPLC constraint satisfaction (`Applications`)**:
  - `ensembleLCB`: lower confidence bound
    $\mathbb{E}[E] - z \cdot \sigma_{\mathrm{trees}}(\mathbb{E}[E])$, comparison
    `ensembleLCB_le_golemExpectation`, threshold implication
    `ensembleLCB_gt_threshold_implies_expectation_gt`, concrete 2D witness
    `witnessEnsemble2D_lcb` at $z = 1.96$, and false-satisfaction witness
    `exists_expectation_gt_threshold_lcb_le` demonstrating why optimizing $\mathbb{E}[\mathrm{Area}]
    > \tau$ alone admits false-positive candidates rejected by the $95\%$ LCB constraint.
  - `IsHierarchicalTwoObjective`: abstract hierarchical two-objective scalarization specification
    formalizing the exact two-objective hierarchy stated in `applications.tex:53–59` (primary
    constraint $\mu > \tau$, secondary minimization of $\sigma$ on the feasible region) without
    inventing a closed-form formula for the externally cited *Chimera* scalarizer
    (`Hase:2018_chimera`), whose formula is absent from the compiled `.source/` LaTeX; together
    with `IsHierarchicalTwoObjective.lcb_feasible_dominates` and
    `IsHierarchicalTwoObjective.feasible_min_std`.
  - `hplcHierarchicalScore` and `hplcHierarchicalScore_isHierarchical`: explicit piecewise-linear
    witness satisfying `IsHierarchicalTwoObjective` for minimizing output variability $\sigma[f]$
    subject to a primary threshold $\mathbb{E}[f] > \tau$ (or LCB threshold).
  - `isProbabilityMeasure_truncatedNormal_Ici_zero` and `truncatedNormal_Ici_zero_Iio_zero`:
    normalization and physical nonnegativity of zero-truncated normal input noise.
- **Non-robust vs. robust optimum shift witnesses (`Fig. 2`, `Surfaces`)**:
  - `exists_robust_optimum_shift`: concrete 1D regression tree surrogate where zero noise selects
    a narrow deep minimum while uniform input noise shifts the optimum to a broad minimum.
  - `exists_robust_optimum_shift_meanStd`: extension showing strict shift also under the
    variance-penalized weighted scalarization `meanStdWeightedObj`.

## Source correspondence

- `methods.tex:36–43` (Figure 2): `outputStd`, `meanStdWeightedObj`,
  `exists_robust_optimum_shift`, `exists_robust_optimum_shift_meanStd`.
- `applications.tex:47–59`: `ensembleLCB`, `ensembleLCB_le_golemExpectation`,
  `ensembleLCB_gt_threshold_implies_expectation_gt`, `exists_expectation_gt_threshold_lcb_le`,
  `IsHierarchicalTwoObjective`, `IsHierarchicalTwoObjective.lcb_feasible_dominates`,
  `IsHierarchicalTwoObjective.feasible_min_std`, `hplcHierarchicalScore`,
  `hplcHierarchicalScore_isHierarchical`, `witnessEnsemble2D_lcb`,
  `isProbabilityMeasure_truncatedNormal_Ici_zero`, `truncatedNormal_Ici_zero_Iio_zero`.
- `supplementary.tex:177–188` (SI Section S.1.D): `outputStd`, `meanStdWeightedObj`.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2103_03716

/-! ### Multi-objective robustness: standard deviation, scalarization, and LCB -/

section MultiObjective

variable {E : Type*} [MeasurableSpace E]

/-- Output standard deviation
$\sigma[f(\widetilde{\bm{x}})] = \mathrm{Var}[f(\widetilde{\bm{x}})]^{1/2}$
under input distribution $\mu$. -/
@[expose] noncomputable def outputStd (f : E → ℝ) (μ : Measure E) : ℝ :=
  Real.sqrt (Var[f; μ])

lemma outputStd_def (f : E → ℝ) (μ : Measure E) :
    outputStd f μ = Real.sqrt (Var[f; μ]) := rfl

/-- Standard deviation is always nonnegative. -/
theorem outputStd_nonneg (f : E → ℝ) (μ : Measure E) : 0 ≤ outputStd f μ :=
  Real.sqrt_nonneg _

/-- Squaring the output standard deviation recovers the variance. -/
theorem sq_outputStd (f : E → ℝ) (μ : Measure E) :
    (outputStd f μ) ^ 2 = Var[f; μ] :=
  Real.sq_sqrt (variance_nonneg f μ)

/-- For a single regression tree under independent coordinate laws, $\sigma[T(\widetilde{\bm{x}})]$
equals $(\mathrm{Golem}_2(T, \nu) - \mathrm{Golem}(T, \nu)^2)^{1/2}$. -/
theorem outputStd_regressionTree_pi {D : ℕ} (T : RegressionTree D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    outputStd T.eval (Measure.pi ν) =
      Real.sqrt (T.golemSecondMoment ν - (T.golemExpectation ν) ^ 2) := by
  rw [outputStd_def, T.variance_eval_pi_eq_golem ν]

/-- For a continuous tree ensemble under independent coordinate laws,
$\sigma[E(\widetilde{\bm{x}})]$ equals
$(\mathrm{Golem}_2(E, \nu) - \mathrm{Golem}(E, \nu)^2)^{1/2}$. -/
theorem outputStd_treeEnsemble_pi {D : ℕ} (E : TreeEnsemble D)
    (ν : Fin D → Measure ℝ) [∀ d, IsProbabilityMeasure (ν d)] :
    outputStd E.eval (Measure.pi ν) =
      Real.sqrt (E.golemSecondMoment ν - (E.golemExpectation ν) ^ 2) := by
  rw [outputStd_def, E.variance_eval_pi_eq_golem ν]

/-- For a discrete regression tree under independent coordinate laws on $\mathbb{N}^D$,
$\sigma[T(\widetilde{\bm{x}})]$ equals
$(\mathrm{Golem}_2(T, \nu) - \mathrm{Golem}(T, \nu)^2)^{1/2}$. -/
theorem outputStd_discreteRegressionTree_pi {D : ℕ} (T : DiscreteRegressionTree D)
    (ν : Fin D → Measure ℕ) [∀ d, IsProbabilityMeasure (ν d)] :
    outputStd T.eval (Measure.pi ν) =
      Real.sqrt (T.golemSecondMoment ν - (T.golemExpectation ν) ^ 2) := by
  rw [outputStd_def, T.variance_eval_pi_eq_golem ν]

/-- For a categorical regression tree under independent simplex laws,
$\sigma[T(\widetilde{\bm{x}})]$ equals $(\mathrm{Golem}_2(T, p) - \mathrm{Golem}(T, p)^2)^{1/2}$. -/
theorem outputStd_categoricalTree_pi {D C : ℕ} (T : CategoricalTree D C)
    (p : Fin D → Convexity.StdSimplex ℝ≥0 (Fin C)) :
    outputStd T.eval (Measure.pi fun d ↦ TauCeti.Probability.categoricalMeasure (p d)) =
      Real.sqrt (T.golemSecondMoment p - (T.golemExpectation p) ^ 2) := by
  rw [outputStd_def, T.variance_eval_pi_eq_golem p]

/-- Weighted-sum multi-objective robust merit
$g_{w_1, w_2}(\bm{x}) = w_1 \mathbb{E}_\mu[f] + w_2 \sigma_\mu[f]$. -/
@[expose] noncomputable def meanStdWeightedObj (w₁ w₂ : ℝ) (f : E → ℝ)
    (μ : Measure E) : ℝ :=
  w₁ * (∫ x, f x ∂μ) + w₂ * outputStd f μ

lemma meanStdWeightedObj_def (w₁ w₂ : ℝ) (f : E → ℝ) (μ : Measure E) :
    meanStdWeightedObj w₁ w₂ f μ = w₁ * (∫ x, f x ∂μ) + w₂ * outputStd f μ := rfl

/-- Pareto dominance compatibility for nonnegative weights: if point $x_1$ has both no greater
expectation and no greater standard deviation than $x_2$, then it achieves no greater weighted-sum
scalarized merit for all $w_1, w_2 \ge 0$. -/
theorem meanStdWeightedObj_le_of_dominates {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) {f : E → ℝ} {μ₁ μ₂ : Measure E}
    (hmean : ∫ x, f x ∂μ₁ ≤ ∫ x, f x ∂μ₂)
    (hstd : outputStd f μ₁ ≤ outputStd f μ₂) :
    meanStdWeightedObj w₁ w₂ f μ₁ ≤ meanStdWeightedObj w₁ w₂ f μ₂ := by
  rw [meanStdWeightedObj_def, meanStdWeightedObj_def]
  gcongr

/-- Lower confidence bound on Golem's ensemble expectation estimate:
$\mathrm{LCB}_z(E, \nu) = \mathbb{E}[E(\widetilde{\bm{x}})]
- z \cdot \sigma_{\mathrm{trees}}(\mathbb{E}[E])$,
used with $z = 1.96$ for $95\%$ confidence satisfaction of $\mathbb{E}[\mathrm{Area}] > 1000$. -/
@[expose] noncomputable def ensembleLCB {D : ℕ} (z : ℝ) (E : TreeEnsemble D)
    (ν : Fin D → Measure ℝ) : ℝ :=
  E.golemExpectation ν - z * Real.sqrt (E.acrossTreeVariance ν)

lemma ensembleLCB_def {D : ℕ} (z : ℝ) (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    ensembleLCB z E ν = E.golemExpectation ν - z * Real.sqrt (E.acrossTreeVariance ν) := rfl

/-- For any confidence multiplier $z \ge 0$, the lower confidence bound never exceeds the
ensemble's Golem expectation estimate. -/
theorem ensembleLCB_le_golemExpectation {D : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (E : TreeEnsemble D) (ν : Fin D → Measure ℝ) :
    ensembleLCB z E ν ≤ E.golemExpectation ν := by
  rw [ensembleLCB_def]
  have hnonneg : 0 ≤ z * Real.sqrt (E.acrossTreeVariance ν) :=
    mul_nonneg hz (Real.sqrt_nonneg _)
  linarith

/-- If the lower confidence bound satisfies `ensembleLCB z E ν > τ` for $z \ge 0$, then the
expectation estimate automatically exceeds the threshold $\tau$ (`applications.tex:59`). -/
theorem ensembleLCB_gt_threshold_implies_expectation_gt {D : ℕ} {z τ : ℝ} (hz : 0 ≤ z)
    {E : TreeEnsemble D} {ν : Fin D → Measure ℝ} (hlcb : τ < ensembleLCB z E ν) :
    τ < E.golemExpectation ν :=
  hlcb.trans_le (ensembleLCB_le_golemExpectation hz E ν)

/-- Concrete $95\%$ LCB evaluation ($z = 1.96$) on the 2-tree ensemble `witnessEnsemble2D`,
showing a strict conservative margin below the ensemble expectation $13/2$. -/
theorem witnessEnsemble2D_lcb :
    ensembleLCB (196 / 100) witnessEnsemble2D
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 138 / 25 ∧
      ensembleLCB (196 / 100) witnessEnsemble2D
          (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) <
        witnessEnsemble2D.golemExpectation
          (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  have hexp := witnessEnsemble2D_golemExpectation_uniform
  have hvar := witnessEnsemble2D_acrossTreeVariance_pos.1
  have hlcb :
      ensembleLCB (196 / 100) witnessEnsemble2D
          (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) = 138 / 25 := by
    rw [ensembleLCB_def, hexp, hvar]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  refine ⟨hlcb, ?_⟩
  rw [hlcb, hexp]
  norm_num

/-- **False-satisfaction witness under epistemic uncertainty (`applications.tex:59`)**: there
exists a concrete 1D tree ensemble $E$ under `TauCeti.Probability.uniformMeasure 0 1` noise and
threshold $\tau = 1000$ such that $\mathbb{E}[E(\widetilde{\bm{x}})] > 1000$ (so the naive mean
constraint appears satisfied), yet the $95\%$ lower confidence bound satisfies
$\mathrm{LCB}_{1.96}(E, \nu) \le 1000$ because the across-tree epistemic spread exceeds the
margin above $\tau$. -/
theorem exists_expectation_gt_threshold_lcb_le :
    ∃ (E : TreeEnsemble 1),
      let ν : Fin 1 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
      (1000 : ℝ) < E.golemExpectation ν ∧
      ensembleLCB (196 / 100) E ν ≤ 1000 := by
  let E : TreeEnsemble 1 :=
    { size := 2
      trees := ![.leaf 900, .leaf 1102] }
  let ν : Fin 1 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  have hleaf : ∀ c : ℝ, (RegressionTree.leaf c : RegressionTree 1).golemExpectation ν = c := by
    intro c
    rw [RegressionTree.golemExpectation_eq_golemExpectationIn,
      RegressionTree.golemExpectationIn_leaf, Fin.prod_univ_one]
    simp only [AxisBox.coord_univ, BoxInterval.cdfDiff_univ, mul_one]
  have hexp : E.golemExpectation ν = 1001 := by
    rw [TreeEnsemble.golemExpectation_def]
    simp only [E, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hleaf]
    norm_num
  have hvar : E.acrossTreeVariance ν = 10201 := by
    rw [TreeEnsemble.acrossTreeVariance_def, hexp]
    simp only [E, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hleaf]
    norm_num
  refine ⟨E, ?_, ?_⟩
  · rw [hexp]; norm_num
  · rw [ensembleLCB_def, hexp, hvar]
    have hsqrt : Real.sqrt (10201 : ℝ) = 101 := by
      rw [show (10201 : ℝ) = 101 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num

/-- Abstract hierarchical two-objective scalarization specification modeling the Chimera
two-objective hierarchy stated in `applications.tex:53–59`:
1. Any feasible point ($\mu_1 > \tau$) with output standard deviation $0 \le \sigma_1 \le M$
   strictly outperforms every infeasible point ($\mu_2 \le \tau$, $\sigma_2 \ge 0$), up to
   strictness at the boundary $(\sigma_1, \mu_2, \sigma_2) = (M, \tau, 0)$.
2. Among feasible points ($\mu_1, \mu_2 > \tau$ with $\sigma_1, \sigma_2 \ge 0$), minimizing
   the scalarization $S(\mu, \sigma)$ is equivalent to minimizing the secondary variability
   objective $\sigma$.

Because Chimera's explicit closed-form formula (`Hase:2018_chimera`) is external and absent from
the compiled `.source/` LaTeX, this specification captures the exact two-objective hierarchy
stated in `applications.tex:53–59` without inventing a formula for Chimera. -/
structure IsHierarchicalTwoObjective (S : ℝ → ℝ → ℝ) (τ M : ℝ) : Prop where
  /-- Feasible candidates ($\mu_1 > \tau$, $0 \le \sigma_1 \le M$) strictly dominate infeasible
  candidates ($\mu_2 \le \tau$, $\sigma_2 \ge 0$), modulo strictness on the boundary. -/
  feasible_lt_infeasible :
    ∀ {μ₁ μ₂ σ₁ σ₂ : ℝ}, τ < μ₁ → μ₂ ≤ τ → 0 ≤ σ₁ →
      σ₁ ≤ M → 0 ≤ σ₂ → (σ₁ < M ∨ μ₂ < τ ∨ 0 < σ₂) →
      S μ₁ σ₁ < S μ₂ σ₂
  /-- On the feasible region ($\mu_1, \mu_2 > \tau$ with $\sigma_1, \sigma_2 \ge 0$), the
  scalarization order agrees with the secondary variability objective $\sigma$. -/
  feasible_le_iff :
    ∀ {μ₁ μ₂ σ₁ σ₂ : ℝ}, τ < μ₁ → τ < μ₂ → 0 ≤ σ₁ →
      0 ≤ σ₂ → (S μ₁ σ₁ ≤ S μ₂ σ₂ ↔ σ₁ ≤ σ₂)

/-- For any scalarizer `S` satisfying `IsHierarchicalTwoObjective S τ M` (representing any
compliant hierarchical scalarizer such as Chimera in `applications.tex:53–59`) and any
continuous tree ensembles `E₁, E₂` under input coordinate laws `ν₁, ν₂` with $z \ge 0$,
every LCB-feasible candidate ($\mathrm{LCB}_z(E_1, \nu_1) > \tau$ with $\sigma_1 \le M$) strictly
improves on every LCB-infeasible candidate ($\mathrm{LCB}_z(E_2, \nu_2) \le \tau$), and
automatically satisfies the primary expectation threshold
$\mathbb{E}[E_1(\widetilde{\bm{x}})] > \tau$. -/
theorem IsHierarchicalTwoObjective.lcb_feasible_dominates
    {S : ℝ → ℝ → ℝ} {τ M : ℝ} (hS : IsHierarchicalTwoObjective S τ M)
    {D₁ D₂ : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {E₁ : TreeEnsemble D₁} {E₂ : TreeEnsemble D₂}
    {ν₁ : Fin D₁ → Measure ℝ} {ν₂ : Fin D₂ → Measure ℝ}
    (hfeas : τ < ensembleLCB z E₁ ν₁) (hinfeas : ensembleLCB z E₂ ν₂ ≤ τ)
    (hσ₁ : outputStd E₁.eval (Measure.pi ν₁) ≤ M)
    (hstrict : outputStd E₁.eval (Measure.pi ν₁) < M ∨
      ensembleLCB z E₂ ν₂ < τ ∨ 0 < outputStd E₂.eval (Measure.pi ν₂)) :
    S (ensembleLCB z E₁ ν₁) (outputStd E₁.eval (Measure.pi ν₁)) <
        S (ensembleLCB z E₂ ν₂) (outputStd E₂.eval (Measure.pi ν₂)) ∧
      τ < E₁.golemExpectation ν₁ :=
  ⟨hS.feasible_lt_infeasible hfeas hinfeas (outputStd_nonneg _ _) hσ₁
      (outputStd_nonneg _ _) hstrict,
    ensembleLCB_gt_threshold_implies_expectation_gt hz hfeas⟩

/-- For any scalarizer `S` satisfying `IsHierarchicalTwoObjective S τ M`
(`applications.tex:53–59`), among LCB-feasible candidates ($\mathrm{LCB}_z(E, \nu) > \tau$),
minimizing `S (ensembleLCB z E ν) (outputStd E.eval (Measure.pi ν))` is equivalent to minimizing
the output standard deviation `outputStd E.eval (Measure.pi ν)`. -/
theorem IsHierarchicalTwoObjective.feasible_min_std
    {S : ℝ → ℝ → ℝ} {τ M : ℝ} (hS : IsHierarchicalTwoObjective S τ M)
    {D₁ D₂ : ℕ} {z : ℝ}
    {E₁ : TreeEnsemble D₁} {E₂ : TreeEnsemble D₂}
    {ν₁ : Fin D₁ → Measure ℝ} {ν₂ : Fin D₂ → Measure ℝ}
    (hfeas₁ : τ < ensembleLCB z E₁ ν₁) (hfeas₂ : τ < ensembleLCB z E₂ ν₂) :
    S (ensembleLCB z E₁ ν₁) (outputStd E₁.eval (Measure.pi ν₁)) ≤
        S (ensembleLCB z E₂ ν₂) (outputStd E₂.eval (Measure.pi ν₂)) ↔
      outputStd E₁.eval (Measure.pi ν₁) ≤ outputStd E₂.eval (Measure.pi ν₂) :=
  hS.feasible_le_iff hfeas₁ hfeas₂ (outputStd_nonneg _ _) (outputStd_nonneg _ _)

/-- Explicit piecewise-linear witness satisfying the hierarchical two-objective specification
`IsHierarchicalTwoObjective` for noisy HPLC protocol optimization (`applications.tex:53–59`).
Because the source paper's *Chimera* scalarizing function (`Hase:2018_chimera`) is cited
externally and its closed-form formula is absent from the compiled `.source/` LaTeX,
`IsHierarchicalTwoObjective` captures the exact two-objective hierarchy stated in
`applications.tex:53–59` abstractly, while `hplcHierarchicalScore τ M μ σ` gives a concrete
piecewise-linear witness: points satisfying the primary goal $\mu > \tau$ are scored by $\sigma$,
whereas points violating it ($\mu \le \tau$) receive penalty $M + (\tau - \mu) + \sigma$. -/
@[expose] noncomputable def hplcHierarchicalScore (τ M μ σ : ℝ) : ℝ :=
  if τ < μ then σ else M + (τ - μ) + σ

lemma hplcHierarchicalScore_def (τ M μ σ : ℝ) :
    hplcHierarchicalScore τ M μ σ = if τ < μ then σ else M + (τ - μ) + σ := rfl

/-- In the hierarchical objective `hplcHierarchicalScore`, any feasible candidate ($\mu_1 > \tau$)
with standard deviation $\sigma_1 \le M$ strictly improves on every infeasible candidate
($\mu_2 \le \tau$, $\sigma_2 \ge 0$), and among feasible candidates minimizing the score is
equivalent to minimizing output variability $\sigma$. -/
theorem hplcHierarchicalScore_feasible_lt_infeasible {τ M μ₁ μ₂ σ₁ σ₂ : ℝ}
    (hfeas : τ < μ₁) (hinfeas : μ₂ ≤ τ) (hσ₁ : σ₁ ≤ M) (hσ₂ : 0 ≤ σ₂)
    (hstrict : σ₁ < M ∨ μ₂ < τ ∨ 0 < σ₂) :
    hplcHierarchicalScore τ M μ₁ σ₁ < hplcHierarchicalScore τ M μ₂ σ₂ := by
  rw [hplcHierarchicalScore_def, hplcHierarchicalScore_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hfeas h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hinfeas))]
  rcases hstrict with h | h | h <;> linarith

/-- The explicit piecewise-linear score `hplcHierarchicalScore τ M` is a witness satisfying the
abstract hierarchical two-objective specification `IsHierarchicalTwoObjective`. -/
theorem hplcHierarchicalScore_isHierarchical (τ M : ℝ) :
    IsHierarchicalTwoObjective (hplcHierarchicalScore τ M) τ M where
  feasible_lt_infeasible hfeas hinfeas _ hσ₁ hσ₂ hstrict :=
    hplcHierarchicalScore_feasible_lt_infeasible hfeas hinfeas hσ₁ hσ₂ hstrict
  feasible_le_iff hfeas₁ hfeas₂ _ _ := by
    rw [hplcHierarchicalScore_def, hplcHierarchicalScore_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hfeas₁ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hfeas₂ h)]

/-- Truncated normal noise truncated to $[0, \infty)$ is a genuine probability measure whenever
the variance $v \ne 0$. -/
theorem isProbabilityMeasure_truncatedNormal_Ici_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure m v (Ici 0)) := by
  refine TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv
    (by simp : (0 : EReal) < ⊤) fun x hx ↦ ?_
  simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_top, and_true] at hx
  exact (EReal.coe_pos.mp hx).le

/-- Truncated normal noise truncated to $[0, \infty)$ (used for physical volumes, flow rates, and
wait times) assigns probability $0$ to negative inputs. -/
theorem truncatedNormal_Ici_zero_Iio_zero (m : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.truncatedNormalMeasure m v (Ici 0) (Iio 0) = 0 := by
  rw [TauCeti.Probability.truncatedNormalMeasure_def, cond_apply measurableSet_Ici]
  have hempty : Ici (0 : ℝ) ∩ Iio (0 : ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, Set.mem_Ici, Set.mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro h; exact not_lt_of_ge h
  rw [hempty, measure_empty, mul_zero]

end MultiObjective

/-! ### Robust optimum shift phenomenon -/

/-- **Robust optimum shift witness**: there exists a concrete 1D regression tree surrogate $T$ with
a deep narrow minimum at $x_1 = 0$ ($T(0) = 0$) and a broad shallower minimum at $x_2 = 5$
($T(5) = 1$) such that:
1. Under zero noise ($\delta \sim \delta_0$), the narrow minimum is strictly preferred:
   $g_0(0) < g_0(5)$.
2. Under uniform input noise $\delta \sim \mathrm{Uniform}(-1, 1)$, the robust optimum shifts
   strictly to the broad minimum: $g_{\mathrm{Unif}}(5) < g_{\mathrm{Unif}}(0)$. -/
theorem exists_robust_optimum_shift :
    ∃ (T : RegressionTree 1) (x₁ x₂ : Fin 1 → ℝ),
      probabilisticObjective T.eval (Measure.dirac 0) x₁ <
        probabilisticObjective T.eval (Measure.dirac 0) x₂ ∧
      probabilisticObjective T.eval
        (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (-1) 1) x₂ <
        probabilisticObjective T.eval
          (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (-1) 1) x₁ := by
  let T : RegressionTree 1 :=
    .node 0 (-(1 / 10)) (.leaf 10)
      (.node 0 (1 / 10) (.leaf 0)
        (.node 0 3 (.leaf 10) (.leaf 1)))
  let x₁ : Fin 1 → ℝ := fun _ ↦ 0
  let x₂ : Fin 1 → ℝ := fun _ ↦ 5
  refine ⟨T, x₁, x₂, ?_, ?_⟩
  · rw [probabilisticObjective_dirac_zero, probabilisticObjective_dirac_zero]
    simp only [T, x₁, x₂, RegressionTree.eval_node, RegressionTree.eval_leaf]
    norm_num
  · have hprob : ∀ _ : Fin 1,
        IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
      fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    have hshift : ∀ a : ℝ,
        (TauCeti.Probability.uniformMeasure (-1) 1).map (a + ·) =
          TauCeti.Probability.uniformMeasure (a - 1) (a + 1) := by
      intro a
      rw [← TauCeti.Probability.map_uniformMeasure_affine (a := (-1 : ℝ)) (b := 1)
            (by norm_num),
        Measure.map_map (f := fun x : ℝ ↦ -1 + (1 - -1) * x) (g := fun t : ℝ ↦ a + t)
          (by fun_prop) (by fun_prop)]
      have hcomp :
          ((fun t : ℝ ↦ a + t) ∘ fun x : ℝ ↦ -1 + (1 - -1) * x) =
            fun x : ℝ ↦ (a - 1) + ((a + 1) - (a - 1)) * x := by
        ext x; simp only [Function.comp_apply]; ring
      rw [hcomp]
      exact TauCeti.Probability.map_uniformMeasure_affine (by linarith)
    rw [@RegressionTree.probabilisticObjective_eval_pi_eq_golemExpectation 1 T
          (fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1) hprob x₂,
        @RegressionTree.probabilisticObjective_eval_pi_eq_golemExpectation 1 T
          (fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1) hprob x₁]
    have hx1 : (fun d : Fin 1 ↦ (TauCeti.Probability.uniformMeasure (-1) 1).map (x₁ d + ·)) =
        (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (-1) 1) := by
      funext d; rw [hshift]; simp [x₁]
    have hx2 : (fun d : Fin 1 ↦ (TauCeti.Probability.uniformMeasure (-1) 1).map (x₂ d + ·)) =
        (fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 4 6) := by
      funext d; rw [hshift]; simp [x₂]; norm_num
    rw [hx1, hx2]
    have hc1_lo : cdf (TauCeti.Probability.uniformMeasure (-1) 1) (-(1 / 10)) = 9 / 20 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc1_hi : cdf (TauCeti.Probability.uniformMeasure (-1) 1) (1 / 10) = 11 / 20 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc1_3 : cdf (TauCeti.Probability.uniformMeasure (-1) 1) 3 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc2_lo : cdf (TauCeti.Probability.uniformMeasure 4 6) (-(1 / 10)) = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc2_hi : cdf (TauCeti.Probability.uniformMeasure 4 6) (1 / 10) = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc2_3 : cdf (TauCeti.Probability.uniformMeasure 4 6) 3 = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    rw [RegressionTree.golemExpectation_eq_golemExpectationIn,
        RegressionTree.golemExpectation_eq_golemExpectationIn]
    dsimp only [T]
    simp only [RegressionTree.golemExpectationIn_node, RegressionTree.golemExpectationIn_leaf,
      Fin.prod_univ_one, Fin.isValue,
      AxisBox.coord_univ, AxisBox.coord_splitLeft_self, AxisBox.coord_splitRight_self,
      BoxInterval.splitLeft_univ, BoxInterval.splitRight_univ,
      BoxInterval.splitLeft_none_upper, BoxInterval.splitRight_some_lower,
      BoxInterval.cdfDiff_none_some, BoxInterval.cdfDiff_some_none,
      BoxInterval.cdfDiff_some_some]
    norm_num [hc1_lo, hc1_hi, hc1_3, hc2_lo, hc2_hi, hc2_3]

/-- **Multi-objective robust optimum shift witness (`Fig. 2`, `SI S.1.D`)**: for any
nonnegative weights $w_1 > 0$ and $w_2 \ge 0$, the 1D regression tree `T` above has strictly lower
zero-noise merit at $x_1 = 0$, whereas under uniform noise $\mathrm{Uniform}(-1, 1)$ both the
expectation and the output standard deviation are strictly smaller at the broad minimum $x_2 = 5$
($\sigma(5) = 0 < \sigma(0)$), so `meanStdWeightedObj w₁ w₂` strictly favors $x_2 = 5$. -/
theorem exists_robust_optimum_shift_meanStd {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 ≤ w₂) :
    ∃ (T : RegressionTree 1) (x₁ x₂ : Fin 1 → ℝ),
      meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₁ + δ)) (Measure.dirac 0) <
        meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₂ + δ)) (Measure.dirac 0) ∧
      meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₂ + δ))
          (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (-1) 1) <
        meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₁ + δ))
          (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure (-1) 1) := by
  let T : RegressionTree 1 :=
    .node 0 (-(1 / 10)) (.leaf 10)
      (.node 0 (1 / 10) (.leaf 0)
        (.node 0 3 (.leaf 10) (.leaf 1)))
  let x₁ : Fin 1 → ℝ := fun _ ↦ 0
  let x₂ : Fin 1 → ℝ := fun _ ↦ 5
  let η : Fin 1 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1
  have hprob : ∀ _ : Fin 1, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hpi_prob : IsProbabilityMeasure (Measure.pi η) :=
    @MeasureTheory.Measure.pi.instIsProbabilityMeasure (Fin 1) (fun _ ↦ ℝ) _ _ η hprob
  have hvar0 : ∀ x : Fin 1 → ℝ, Var[fun δ ↦ T.eval (x + δ); Measure.dirac 0] = 0 :=
    fun _ ↦ variance_dirac 0
  have hzero :
      meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₁ + δ)) (Measure.dirac 0) <
        meanStdWeightedObj w₁ w₂ (fun δ ↦ T.eval (x₂ + δ)) (Measure.dirac 0) := by
    rw [meanStdWeightedObj_def, meanStdWeightedObj_def, outputStd_def, outputStd_def,
      hvar0 x₁, hvar0 x₂, Real.sqrt_zero, mul_zero, add_zero, add_zero,
      integral_dirac, integral_dirac, add_zero, add_zero]
    have he1 : T.eval x₁ = 0 := by
      simp only [T, x₁, RegressionTree.eval_node, RegressionTree.eval_leaf]
      norm_num
    have he2 : T.eval x₂ = 1 := by
      simp only [T, x₂, RegressionTree.eval_node, RegressionTree.eval_leaf]
      norm_num
    rw [he1, he2]; nlinarith
  have hae_x2 : ∀ᵐ δ ∂(Measure.pi η), T.eval (x₂ + δ) = 1 := by
    have hcoord :
        ∀ᵐ t ∂TauCeti.Probability.uniformMeasure (-1 : ℝ) 1, t ∈ Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hnull : (Measure.pi η) {δ : Fin 1 → ℝ | ¬ (δ 0 ∈ Ioc (-1 : ℝ) 1)} = 0 := by
      have hset : {δ : Fin 1 → ℝ | ¬ (δ 0 ∈ Ioc (-1 : ℝ) 1)} =
          Set.univ.pi fun _ : Fin 1 ↦ (Ioc (-1 : ℝ) 1)ᶜ := by
        ext δ; simp [Fin.forall_fin_one]
      rw [hset, Measure.pi_pi, Fin.prod_univ_one]
      exact ae_iff.mp hcoord
    filter_upwards [compl_mem_ae_iff.mpr hnull] with δ hδ
    have hmem : δ 0 ∈ Ioc (-1 : ℝ) 1 := by
      simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hδ
    simp only [T, x₂, Pi.add_apply, RegressionTree.eval_node, RegressionTree.eval_leaf]
    have hnot1 : ¬ (5 + δ 0 ≤ -(1 / 10 : ℝ)) := by linarith [hmem.1]
    have hnot2 : ¬ (5 + δ 0 ≤ (1 / 10 : ℝ)) := by linarith [hmem.1]
    have hnot3 : ¬ (5 + δ 0 ≤ (3 : ℝ)) := by linarith [hmem.1]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot3)]
  have hmean_x2 : ∫ δ, T.eval (x₂ + δ) ∂(Measure.pi η) = 1 := by
    rw [integral_congr_ae hae_x2, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hstd_x2 : outputStd (fun δ ↦ T.eval (x₂ + δ)) (Measure.pi η) = 0 := by
    rw [outputStd_def, variance_congr hae_x2, variance_eq_sub (memLp_const 1)]
    simp [integral_const, probReal_univ]
  have hmean_x1 : ∫ δ, T.eval (x₁ + δ) ∂(Measure.pi η) = 9 := by
    have hx1_eq : (fun δ ↦ T.eval (x₁ + δ)) = T.eval := by
      ext δ; congr 1; ext i; simp [x₁]
    rw [hx1_eq, @RegressionTree.integral_eval_pi_eq_golemExpectation 1 T η hprob]
    have hc1_lo : cdf (TauCeti.Probability.uniformMeasure (-1) 1) (-(1 / 10)) = 9 / 20 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc1_hi : cdf (TauCeti.Probability.uniformMeasure (-1) 1) (1 / 10) = 11 / 20 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    have hc1_3 : cdf (TauCeti.Probability.uniformMeasure (-1) 1) 3 = 1 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]; norm_num
    rw [RegressionTree.golemExpectation_eq_golemExpectationIn]
    dsimp only [T, η]
    simp only [RegressionTree.golemExpectationIn_node, RegressionTree.golemExpectationIn_leaf,
      Fin.prod_univ_one, Fin.isValue,
      AxisBox.coord_univ, AxisBox.coord_splitLeft_self, AxisBox.coord_splitRight_self,
      BoxInterval.splitLeft_univ, BoxInterval.splitRight_univ,
      BoxInterval.splitLeft_none_upper, BoxInterval.splitRight_some_lower,
      BoxInterval.cdfDiff_none_some, BoxInterval.cdfDiff_some_none,
      BoxInterval.cdfDiff_some_some]
    norm_num [hc1_lo, hc1_hi, hc1_3]
  have hstd_x1 : 0 ≤ outputStd (fun δ ↦ T.eval (x₁ + δ)) (Measure.pi η) :=
    outputStd_nonneg _ _
  refine ⟨T, x₁, x₂, hzero, ?_⟩
  rw [meanStdWeightedObj_def, meanStdWeightedObj_def, hmean_x2, hstd_x2, hmean_x1]
  nlinarith

end Papers.arxiv_2103_03716
