module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Stochastic Convergence Tools and Appendix B Lemmas for Regularized FIR Least Squares

This module develops the asymptotic probability definitions and Appendix B convergence lemmas for
the tutorial by Ju, Chen, Mu, and Ljung (`arXiv:2112.10319v2`).

## Main declarations

* `FIRLeastSquares.TendstoAE`, `FIRLeastSquares.TendstoInProb`, `FIRLeastSquares.IsBigOP`,
  `FIRLeastSquares.multivariateCdf`, `FIRLeastSquares.IsMDependentArray`: asymptotic convergence
  predicates, boundedness in probability, joint cumulative distribution functions, and
  $M$-dependent triangular arrays.
* `FIRLeastSquares.markov_ineq_rpow`, `FIRLeastSquares.tendstoAE_zero_of_summable_prob_gt`,
  `FIRLeastSquares.abs_integral_mul_le_sqrt_integral_sq`, `FIRLeastSquares.cr_ineq_rpow`,
  `FIRLeastSquares.finset_sum_rpow_le`, `FIRLeastSquares.lyapunov_rpow_le`: moment and tail
  inequalities together with Borel–Cantelli almost sure convergence to zero.
* `FIRLeastSquares.tendstoInDistribution_sum_mDependent_real`,
  `FIRLeastSquares.tendstoInDistribution_sum_mDependent_multivariateGaussian`: Orey's scalar and
  multivariate $M$-dependent triangular-array central limit theorems.

## Source correspondence

* Section II (`Tutorial_ls_estimator.tex`, lines 296, 372): `FIRLeastSquares.TendstoAE`,
  `FIRLeastSquares.tendstoAE_def`, `FIRLeastSquares.tendstoAE_iff`,
  `FIRLeastSquares.TendstoAE.const`, `FIRLeastSquares.TendstoAE.congr_eventually`,
  `FIRLeastSquares.TendstoAE.add`, `FIRLeastSquares.TendstoAE.sub`,
  `FIRLeastSquares.TendstoAE.mul`, `FIRLeastSquares.TendstoAE.smul`,
  `FIRLeastSquares.tendstoAE_pi_iff`, `FIRLeastSquares.tendstoAE_matrix_iff`,
  `FIRLeastSquares.TendstoInProb`, `FIRLeastSquares.tendstoInProb_def`,
  `FIRLeastSquares.tendstoInProb_iff`, `FIRLeastSquares.tendstoInProb_iff_ge`,
  `FIRLeastSquares.IsBigOP`, `FIRLeastSquares.isBigOP_def`, `FIRLeastSquares.isBigOP_iff`,
  `FIRLeastSquares.bddAbove_image_prob_norm_inv_smul_gt`, `FIRLeastSquares.isBigOP_iff_forall_le`,
  `FIRLeastSquares.multivariateCdf`, `FIRLeastSquares.multivariateCdf_def`,
  `FIRLeastSquares.multivariateCdf_apply`, `FIRLeastSquares.monotone_multivariateCdf`.
* Appendix B (`Tutorial_ls_estimator.tex`, lines 1343–1415):
  * `\label{lem:Markov's inequality}`: `FIRLeastSquares.markov_ineq_rpow`.
  * `\label{lem:Borel-Cantelli's Lemma}`: `FIRLeastSquares.tendstoAE_zero_of_summable_prob_gt`.
  * `\label{lem:cauchy schwarz inequality}`: `FIRLeastSquares.abs_integral_mul_le_sqrt_integral_sq`.
  * `\label{lem:C_r inequality}`: `FIRLeastSquares.cr_ineq_rpow`,
    `FIRLeastSquares.finset_sum_rpow_le`.
  * `\label{lemma:Lyapounov inequality}`: `FIRLeastSquares.lyapunov_rpow_le`.
  * `\label{lem:CLT for M-dependent sequence}`: `FIRLeastSquares.IsMDependentArray`,
    `FIRLeastSquares.isMDependentArray_def`, `FIRLeastSquares.isMDependentArray_iff`,
    `FIRLeastSquares.IsMDependentArray.mono`, `FIRLeastSquares.isMDependentArray_of_block_indep`,
    `FIRLeastSquares.tendstoInDistribution_sum_mDependent_real`,
    `FIRLeastSquares.tendstoInDistribution_sum_mDependent_multivariateGaussian`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Asymptotic Predicates, Joint CDFs, and $M$-Dependence -/

section AsymptoticPredicates

/-- Almost sure convergence of a sequence of random variables `X : ℕ → Ω → E` to `X₀ : Ω → E`
with respect to a measure `μ`. -/
def TendstoAE {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : ℕ → Ω → E) (X₀ : Ω → E) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun N ↦ X N ω) atTop (𝓝 (X₀ ω))

/-- Definitional unfolding of `FIRLeastSquares.TendstoAE`. -/
theorem tendstoAE_def {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X : ℕ → Ω → E) (X₀ : Ω → E) (μ : Measure Ω) :
    TendstoAE X X₀ μ = ∀ᵐ ω ∂μ, Tendsto (fun N ↦ X N ω) atTop (𝓝 (X₀ ω)) := by rfl

@[simp, grind =]
theorem tendstoAE_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X : ℕ → Ω → E} {X₀ : Ω → E} {μ : Measure Ω} :
    TendstoAE X X₀ μ ↔ ∀ᵐ ω ∂μ, Tendsto (fun N ↦ X N ω) atTop (𝓝 (X₀ ω)) := by rfl

/-- A constant sequence of random variables converges almost surely to itself. -/
theorem TendstoAE.const {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (X₀ : Ω → E) (μ : Measure Ω) : TendstoAE (fun _ ↦ X₀) X₀ μ :=
  ae_of_all _ fun _ ↦ tendsto_const_nhds

/-- Almost sure convergence is preserved under eventual almost-everywhere equality. -/
theorem TendstoAE.congr_eventually {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {X Y : ℕ → Ω → E} {X₀ Y₀ : Ω → E} {μ : Measure Ω}
    (hX : TendstoAE X X₀ μ) (hXY : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, X N ω = Y N ω) (h0 : X₀ =ᵐ[μ] Y₀) :
    TendstoAE Y Y₀ μ := by
  rw [tendstoAE_iff] at hX ⊢
  filter_upwards [hX, hXY, h0] with ω hω hωXY hω0; exact hω0 ▸ hω.congr' hωXY

/-- Pointwise sum closure for almost sure convergence. -/
theorem TendstoAE.add {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [Add E]
    [ContinuousAdd E] {X Y : ℕ → Ω → E} {X₀ Y₀ : Ω → E} {μ : Measure Ω}
    (hX : TendstoAE X X₀ μ) (hY : TendstoAE Y Y₀ μ) :
    TendstoAE (fun N ω ↦ X N ω + Y N ω) (fun ω ↦ X₀ ω + Y₀ ω) μ :=
  (tendstoAE_iff.mp hX).mp ((tendstoAE_iff.mp hY).mono fun _ hYω hXω ↦ hXω.add hYω)

/-- Pointwise difference closure for almost sure convergence. -/
theorem TendstoAE.sub {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] {X Y : ℕ → Ω → E} {X₀ Y₀ : Ω → E} {μ : Measure Ω}
    (hX : TendstoAE X X₀ μ) (hY : TendstoAE Y Y₀ μ) :
    TendstoAE (fun N ω ↦ X N ω - Y N ω) (fun ω ↦ X₀ ω - Y₀ ω) μ :=
  (tendstoAE_iff.mp hX).mp ((tendstoAE_iff.mp hY).mono fun _ hYω hXω ↦ hXω.sub hYω)

/-- Pointwise product closure for almost sure convergence. -/
theorem TendstoAE.mul {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [Mul E]
    [ContinuousMul E] {X Y : ℕ → Ω → E} {X₀ Y₀ : Ω → E} {μ : Measure Ω}
    (hX : TendstoAE X X₀ μ) (hY : TendstoAE Y Y₀ μ) :
    TendstoAE (fun N ω ↦ X N ω * Y N ω) (fun ω ↦ X₀ ω * Y₀ ω) μ :=
  (tendstoAE_iff.mp hX).mp ((tendstoAE_iff.mp hY).mono fun _ hYω hXω ↦ hXω.mul hYω)

/-- Pointwise scalar-multiplication closure for almost sure convergence. -/
theorem TendstoAE.smul {Ω R E : Type*} [MeasurableSpace Ω] [TopologicalSpace R]
    [TopologicalSpace E] [SMul R E] [ContinuousSMul R E]
    {c : ℕ → Ω → R} {c₀ : Ω → R} {X : ℕ → Ω → E} {X₀ : Ω → E} {μ : Measure Ω}
    (hc : TendstoAE c c₀ μ) (hX : TendstoAE X X₀ μ) :
    TendstoAE (fun N ω ↦ c N ω • X N ω) (fun ω ↦ c₀ ω • X₀ ω) μ :=
  (tendstoAE_iff.mp hc).mp ((tendstoAE_iff.mp hX).mono fun _ hXω hcω ↦ hcω.smul hXω)

/-- Coordinatewise characterization of almost sure convergence into a countable dependent Pi
space. -/
theorem tendstoAE_pi_iff {Ω ι : Type*} [Countable ι] [MeasurableSpace Ω] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {X : ℕ → Ω → ∀ i, E i} {X₀ : Ω → ∀ i, E i} {μ : Measure Ω} :
    TendstoAE X X₀ μ ↔ ∀ i, TendstoAE (fun N ω ↦ X N ω i) (fun ω ↦ X₀ ω i) μ := by
  simp_rw [tendstoAE_iff, tendsto_pi_nhds, ae_all_iff]

/-- Entrywise characterization of almost sure convergence of random matrices indexed by
countable row and column types. -/
theorem tendstoAE_matrix_iff {Ω m n E : Type*} [Countable m] [Countable n] [MeasurableSpace Ω]
    [TopologicalSpace E] {A : ℕ → Ω → Matrix m n E} {A₀ : Ω → Matrix m n E} {μ : Measure Ω} :
    TendstoAE A A₀ μ ↔ ∀ i j, TendstoAE (fun N ω ↦ A N ω i j) (fun ω ↦ A₀ ω i j) μ := by
  refine ⟨fun h i j ↦ (tendstoAE_iff.mp h).mono fun _ hω ↦
    (Continuous.matrix_elem continuous_id i j).tendsto _ |>.comp hω, fun h ↦ ?_⟩
  rw [tendstoAE_iff]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ tendstoAE_iff.mp (h i j)]
    with _ hω
  exact (continuous_matrixOf.mpr continuous_id).tendsto _ |>.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j)

/-- Convergence in probability of `X : ℕ → Ω → E` to `X₀ : Ω → E` with respect to `μ`, phrased
via real tail probabilities `μ.real {ω | ε < dist (X N ω) (X₀ ω)} → 0` for all `ε > 0`. -/
def TendstoInProb {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (X : ℕ → Ω → E) (X₀ : Ω → E) (μ : Measure Ω) : Prop :=
  ∀ ε > 0, Tendsto (fun N ↦ μ.real {ω | ε < dist (X N ω) (X₀ ω)}) atTop (𝓝 0)

/-- Definitional unfolding of `FIRLeastSquares.TendstoInProb`. -/
theorem tendstoInProb_def {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (X : ℕ → Ω → E) (X₀ : Ω → E) (μ : Measure Ω) :
    TendstoInProb X X₀ μ =
      ∀ ε > 0, Tendsto (fun N ↦ μ.real {ω | ε < dist (X N ω) (X₀ ω)}) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem tendstoInProb_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {X : ℕ → Ω → E} {X₀ : Ω → E} {μ : Measure Ω} :
    TendstoInProb X X₀ μ ↔
      ∀ ε > 0, Tendsto (fun N ↦ μ.real {ω | ε < dist (X N ω) (X₀ ω)}) atTop (𝓝 0) := by rfl

/-- Equivalence between strict (`ε < dist`) and non-strict (`ε ≤ dist`) tail-probability
formulations of `FIRLeastSquares.TendstoInProb` on finite measure spaces. -/
theorem tendstoInProb_iff_ge {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {X : ℕ → Ω → E} {X₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ] :
    TendstoInProb X X₀ μ ↔
      ∀ ε > 0, Tendsto (fun N ↦ μ.real {ω | ε ≤ dist (X N ω) (X₀ ω)}) atTop (𝓝 0) := by
  rw [tendstoInProb_iff]
  refine ⟨fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun N ↦ measureReal_mono fun ω hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith)
    (h (ε / 2) (half_pos hε)), fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun N ↦ measureReal_mono fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω) (h ε hε)⟩

/-- Boundedness in probability `ξ = O_p(a)` over sample sizes `N ≥ 1`: for every `ε > 0`, there
exists `L > 0` such that the supremum over `N ≥ 1` of `μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}` is
strictly less than `ε`. -/
def IsBigOP {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (a : ℕ → ℝ) (μ : Measure Ω) : Prop :=
  ∀ ε > 0, ∃ L > 0, sSup ((fun N : ℕ ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) < ε

/-- Definitional unfolding of `FIRLeastSquares.IsBigOP`. -/
theorem isBigOP_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℕ → Ω → E) (a : ℕ → ℝ) (μ : Measure Ω) :
    IsBigOP ξ a μ = ∀ ε > 0, ∃ L > 0,
      sSup ((fun N : ℕ ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) < ε := by rfl

@[simp, grind =]
theorem isBigOP_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : ℕ → Ω → E} {a : ℕ → ℝ} {μ : Measure Ω} :
    IsBigOP ξ a μ ↔ ∀ ε > 0, ∃ L > 0,
      sSup ((fun N : ℕ ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) < ε := by rfl

/-- On a finite measure space, the image of `Ici 1` under the tail-probability map
`N ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}` is bounded above, ensuring `sSup` is never a junk
default. -/
theorem bddAbove_image_prob_norm_inv_smul_gt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : ℕ → Ω → E) (a : ℕ → ℝ) (μ : Measure Ω)
    [IsFiniteMeasure μ] (L : ℝ) :
    BddAbove ((fun N : ℕ ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) :=
  ⟨μ.real univ, by rintro _ ⟨N, -, rfl⟩; exact measureReal_mono (subset_univ _)⟩

/-- Pointwise characterization of `FIRLeastSquares.IsBigOP` on finite measure spaces without
explicit `sSup`. -/
theorem isBigOP_iff_forall_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : ℕ → Ω → E} {a : ℕ → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsBigOP ξ a μ ↔
      ∀ ε > 0, ∃ L > 0, ∀ N ≥ 1, μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖} ≤ ε / 2 := by
  rw [isBigOP_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨L, hL, hsup⟩ := h (ε / 2) (half_pos hε)
    exact ⟨L, hL, fun N hN ↦
      (le_csSup (bddAbove_image_prob_norm_inv_smul_gt ξ a μ L) ⟨N, hN, rfl⟩).trans hsup.le⟩
  · obtain ⟨L, hL, hle⟩ := h ε hε
    refine ⟨L, hL, lt_of_le_of_lt (csSup_le
      ⟨μ.real {ω | L < ‖(a 1)⁻¹ • ξ 1 ω‖}, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_)
      (half_lt_self hε)⟩
    rintro _ ⟨N, hN, rfl⟩; exact hle N hN

/-- Joint cumulative distribution function `z ↦ μ.real {ω | ∀ i, X ω i ≤ z i}` of a
`d`-dimensional random vector `X : Ω → Fin d → ℝ` under `μ`. -/
noncomputable def multivariateCdf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → Fin d → ℝ) (μ : Measure Ω) (z : Fin d → ℝ) : ℝ :=
  μ.real {ω | ∀ i, X ω i ≤ z i}

/-- Definitional unfolding of `FIRLeastSquares.multivariateCdf`. -/
theorem multivariateCdf_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → Fin d → ℝ) (μ : Measure Ω) :
    multivariateCdf X μ = fun z ↦ μ.real {ω | ∀ i, X ω i ≤ z i} := by rfl

@[simp, grind =]
theorem multivariateCdf_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → Fin d → ℝ) (μ : Measure Ω) (z : Fin d → ℝ) :
    multivariateCdf X μ z = μ.real {ω | ∀ i, X ω i ≤ z i} := by rfl

/-- Coordinatewise monotonicity of `FIRLeastSquares.multivariateCdf` on finite measure spaces. -/
theorem monotone_multivariateCdf {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → Fin d → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Monotone (multivariateCdf X μ) := fun u v huv ↦
  measureReal_mono fun _ hω i ↦ (hω i).trans (huv i)

/-- A doubly indexed sequence `x : ℕ → ℕ → Ω → E` is `$M$-dependent` under `μ` if for every
sample size `N` and indices `1 ≤ s < t ≤ N` with `t - s > M`, the prefix tuple
`(x N 1, …, x N s)` and the suffix tuple `(x N t, …, x N N)` are independent. -/
def IsMDependentArray {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : ℕ) (x : ℕ → ℕ → Ω → E) (μ : Measure Ω) : Prop :=
  ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
    IndepFun (fun ω (i : Icc 1 s) ↦ x N i ω) (fun ω (j : Icc t N) ↦ x N j ω) μ

/-- Definitional unfolding of `FIRLeastSquares.IsMDependentArray`. -/
theorem isMDependentArray_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (M : ℕ) (x : ℕ → ℕ → Ω → E) (μ : Measure Ω) :
    IsMDependentArray M x μ =
      ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
        IndepFun (fun ω (i : Icc 1 s) ↦ x N i ω) (fun ω (j : Icc t N) ↦ x N j ω) μ := by rfl

@[simp, grind =]
theorem isMDependentArray_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {M : ℕ} {x : ℕ → ℕ → Ω → E} {μ : Measure Ω} :
    IsMDependentArray M x μ ↔
      ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
        IndepFun (fun ω (i : Icc 1 s) ↦ x N i ω) (fun ω (j : Icc t N) ↦ x N j ω) μ := by rfl

/-- Monotonicity of `$M$-dependence` in the lag parameter `M`. -/
theorem IsMDependentArray.mono {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {M M' : ℕ} {x : ℕ → ℕ → Ω → E} {μ : Measure Ω}
    (h : IsMDependentArray M x μ) (hMM' : M ≤ M') :
    IsMDependentArray M' x μ := by
  rw [isMDependentArray_iff] at h ⊢
  exact fun N s t hs hst ht hgap ↦ h N s t hs hst ht (lt_of_le_of_lt hMM' hgap)

/-- Finite-memory measurable functions `x N t ω = f N t (fun k : Fin (M + 1) ↦ w (t - k) ω)` of
a mutually independent innovation sequence `w : ℤ → Ω → F` form an `$M$-dependent` array. -/
theorem isMDependentArray_of_block_indep {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {M : ℕ} {w : ℤ → Ω → F} {f : ℕ → ℕ → (Fin (M + 1) → F) → E}
    {x : ℕ → ℕ → Ω → E} {μ : Measure Ω}
    (hw_indep : iIndepFun w μ) (hw_meas : ∀ z : ℤ, Measurable (w z))
    (hf_meas : ∀ N t, Measurable (f N t))
    (hx : ∀ N t, t ∈ Finset.Icc 1 N →
      ∀ ω, x N t ω = f N t (fun k : Fin (M + 1) ↦ w ((t : ℤ) - (k : ℤ)) ω)) :
    IsMDependentArray M x μ := by
  rw [isMDependentArray_iff]
  intro N s t hs hst ht hgap
  let S : Finset ℤ := Finset.Icc ((1 : ℤ) - (M : ℤ)) (s : ℤ)
  let T : Finset ℤ := Finset.Icc ((t : ℤ) - (M : ℤ)) (N : ℤ)
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun z hzS hzT ↦ by
    simp only [S, T, Finset.mem_Icc] at hzS hzT; omega
  let gL : (S → F) → (Icc 1 s → E) := fun u i ↦
    f N i.1 (fun k : Fin (M + 1) ↦ u ⟨(i.1 : ℤ) - (k : ℤ), by
      simp only [S, Finset.mem_Icc]; have hi := Set.mem_Icc.mp i.2; have hk := k.2; omega⟩)
  let gR : (T → F) → (Icc t N → E) := fun v j ↦
    f N j.1 (fun k : Fin (M + 1) ↦ v ⟨(j.1 : ℤ) - (k : ℤ), by
      simp only [T, Finset.mem_Icc]; have hj := Set.mem_Icc.mp j.2; have hk := k.2; omega⟩)
  have hgL : Measurable gL := Measurable.of_eval fun (i : Icc 1 s) ↦
    (hf_meas N i.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hgR : Measurable gR := Measurable.of_eval fun (j : Icc t N) ↦
    (hf_meas N j.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  refine ((hw_indep.indepFun_finset S T hST hw_meas).comp hgL hgR).congr
    (.of_forall fun ω ↦ funext fun i ↦ ?_) (.of_forall fun ω ↦ funext fun j ↦ ?_)
  · exact (hx N i.1 (Finset.mem_Icc.mpr ⟨i.2.1, i.2.2.trans (hst.le.trans ht)⟩) ω).symm
  · exact (hx N j.1 (Finset.mem_Icc.mpr ⟨(hs.trans hst.le).trans j.2.1, j.2.2⟩) ω).symm
end AsymptoticPredicates

/-! ### 2. Moment and Tail Inequalities and First Borel–Cantelli Convergence -/

section MomentAndTailInequalities
private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : MemLp X (ENNReal.ofReal r) μ) :
    Integrable (fun ω ↦ |X ω| ^ r) μ := by
  have hm := hX.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  simpa only [Real.norm_eq_abs] using memLp_one_iff_integrable.mp hm

/-- **Markov's inequality** for `r`-th absolute moments (`r > 0`): if `X ∈ L^r(μ)` and `ε > 0`,
then `μ.real {ω | ε < |X ω|} ≤ (∫ ω, |X ω| ^ r ∂μ) / ε ^ r`. -/
theorem markov_ineq_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hX : MemLp X (ENNReal.ofReal r) μ) :
    μ.real {ω | ε < |X ω|} ≤ (∫ ω, |X ω| ^ r ∂μ) / ε ^ r := by
  have hint := integrable_abs_rpow_of_memLp hr hX
  have hεr_pos : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  rw [le_div_iff₀' hεr_pos]
  refine (mul_le_mul_of_nonneg_left ?_ hεr_pos.le).trans (mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω ↦ |X ω| ^ r) (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
    hint (ε ^ r))
  have hsub : {ω | ε < |X ω|} ⊆ {ω | ε ^ r ≤ |X ω| ^ r} := fun _ hω ↦
    Real.rpow_le_rpow hε.le (le_of_lt hω) hr.le
  rcases eq_top_or_lt_top (μ {ω | ε ^ r ≤ |X ω| ^ r}) with htop | hlt
  · exfalso
    have hlint : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ r) ∂μ < ∞ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)).mp
        hint.hasFiniteIntegral
    have hge := mul_meas_ge_le_lintegral₀
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ r))
    rw [show {ω | ENNReal.ofReal (ε ^ r) ≤ ENNReal.ofReal (|X ω| ^ r)} =
        {ω | ε ^ r ≤ |X ω| ^ r} from Set.ext fun _ ↦ by
      simp only [mem_ofPred_eq]
      exact ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (abs_nonneg _) r),
      htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hεr_pos).ne'] at hge
    exact not_top_lt (hge.trans_lt hlint)
  · exact measureReal_mono hsub hlt.ne

/-- **First Borel–Cantelli almost sure convergence**: on a finite measure space, if for every
`ε > 0` the tail probabilities `N ↦ μ.real {ω | ε < |X N ω|}` over `N ≥ 1` are summable, then
`X N → 0` almost surely as `N → ∞`. -/
theorem tendstoAE_zero_of_summable_prob_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hsum : ∀ ε > 0, Summable (fun k : ℕ ↦ μ.real {ω | ε < |X (k + 1) ω|})) :
    TendstoAE X (fun _ ↦ 0) μ := by
  rw [tendstoAE_iff]
  have hnull (m : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, |X N ω| ≤ ((m : ℝ) + 1)⁻¹ := by
    let s : ℕ → Set Ω := fun k ↦ {ω | ((m : ℝ) + 1)⁻¹ < |X (k + 1) ω|}
    have hs_sum : ∑' k : ℕ, μ (s k) ≠ ∞ := by
      rw [show (fun k : ℕ ↦ μ (s k)) = fun k : ℕ ↦ ENNReal.ofReal (μ.real (s k)) from
          funext fun k ↦ (MeasureTheory.ofReal_measureReal).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) (hsum _ (by positivity))]
      exact ENNReal.ofReal_ne_top
    have hbc : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, ω ∉ s k := by
      rw [ae_iff]; convert measure_limsup_atTop_eq_zero (μ := μ) hs_sum using 2
      ext ω; simp [limsup_eq_iInf_iSup_of_nat, eventually_atTop]
    filter_upwards [hbc] with ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.mp hω
    refine eventually_atTop.mpr ⟨K + 1, fun N hN ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩; exact not_lt.mp (hK k (by omega))
  filter_upwards [ae_all_iff.mpr hnull] with ω hω
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm_lt : ((m : ℝ) + 1)⁻¹ < δ := by rw [inv_lt_comm₀ (by positivity) hδ]; linarith
  filter_upwards [hω m] with N hN; simpa only [Real.dist_eq, sub_zero] using hN.trans_lt hm_lt

/-- **Probabilistic Cauchy–Schwarz inequality**: for `X₁, X₂ ∈ L²(μ)`, both
`|∫ ω, X₁ ω * X₂ ω ∂μ| ≤ ∫ ω, |X₁ ω * X₂ ω| ∂μ` and
`∫ ω, |X₁ ω * X₂ ω| ∂μ ≤ √((∫ ω, X₁ ω ^ 2 ∂μ) * (∫ ω, X₂ ω ^ 2 ∂μ))`. -/
theorem abs_integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) :
    |∫ ω, X₁ ω * X₂ ω ∂μ| ≤ ∫ ω, |X₁ ω * X₂ ω| ∂μ ∧
      ∫ ω, |X₁ ω * X₂ ω| ∂μ ≤ Real.sqrt ((∫ ω, X₁ ω ^ 2 ∂μ) * (∫ ω, X₂ ω ^ 2 ∂μ)) := by
  refine ⟨by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (fun ω ↦ X₁ ω * X₂ ω)), ?_⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hconj : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ hX₁) (h2.symm ▸ hX₂)
  have h_rhs (f : Ω → ℝ) : ∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂μ = ∫ ω, f ω ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  rw [show ∫ ω, |X₁ ω * X₂ ω| ∂μ = ∫ ω, ‖X₁ ω‖ * ‖X₂ ω‖ ∂μ from
    integral_congr_ae (ae_of_all _ fun _ ↦ by simp [abs_mul])]
  refine hholder.trans_eq ?_
  rw [h_rhs X₁, h_rhs X₂, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- **The $C_r$ inequality**: for `r > 0` and `X₁, X₂ ∈ L^r(μ)`,
`∫ ω, |X₁ ω + X₂ ω| ^ r ∂μ ≤ c_r * (∫ ω, |X₁ ω| ^ r ∂μ + ∫ ω, |X₂ ω| ^ r ∂μ)` with
`c_r = 1` if `r ≤ 1` and `c_r = 2 ^ (r - 1)` if `1 < r`. -/
theorem cr_ineq_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hX₁ : MemLp X₁ (ENNReal.ofReal r) μ) (hX₂ : MemLp X₂ (ENNReal.ofReal r) μ) :
    ∫ ω, |X₁ ω + X₂ ω| ^ r ∂μ ≤
      (if r ≤ 1 then (1 : ℝ) else 2 ^ (r - 1)) *
        ((∫ ω, |X₁ ω| ^ r ∂μ) + ∫ ω, |X₂ ω| ^ r ∂μ) := by
  have hint1 := integrable_abs_rpow_of_memLp hr hX₁
  have hint2 := integrable_abs_rpow_of_memLp hr hX₂
  let cr : ℝ := if r ≤ 1 then 1 else 2 ^ (r - 1)
  have hpt (ω : Ω) : |X₁ ω + X₂ ω| ^ r ≤ cr * (|X₁ ω| ^ r + |X₂ ω| ^ r) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hr.le).trans ?_
    dsimp only [cr]; split_ifs with hr1
    · rw [one_mul]; exact Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hr.le hr1
    · push Not at hr1
      lift |X₁ ω| to ℝ≥0 using abs_nonneg _ with a
      lift |X₂ ω| to ℝ≥0 using abs_nonneg _ with b
      exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hr1.le
  calc ∫ ω, |X₁ ω + X₂ ω| ^ r ∂μ
      ≤ ∫ ω, cr * (|X₁ ω| ^ r + |X₂ ω| ^ r) ∂μ :=
        integral_mono (integrable_abs_rpow_of_memLp hr (hX₁.add hX₂))
          ((hint1.add hint2).const_mul cr) hpt
    _ = cr * ((∫ ω, |X₁ ω| ^ r ∂μ) + ∫ ω, |X₂ ω| ^ r ∂μ) := by
        rw [integral_const_mul, integral_add hint1 hint2]

/-- Pointwise finite-sum power inequality via Hölder/Jensen: for `r ≥ 1` and any finite index set
`s`, `|∑ i ∈ s, f i| ^ r ≤ (#s : ℝ) ^ (r - 1) * ∑ i ∈ s, |f i| ^ r`. -/
theorem finset_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |∑ i ∈ s, f i| ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ i ∈ s, |f i| ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hr_pos.ne']
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
    have hw_sum : ∑ _i ∈ s, ((s.card : ℝ≥0∞)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')
          (ENNReal.natCast_ne_top s.card)]
    have hjensen := ENNReal.rpow_arith_mean_le_arith_mean_rpow s
      (fun _ ↦ (s.card : ℝ≥0∞)⁻¹) (fun i ↦ ENNReal.ofReal |f i|) hw_sum hr
    have h_lhs : ENNReal.ofReal (((s.card : ℝ)⁻¹ * ∑ i ∈ s, |f i|) ^ r) =
        (∑ i ∈ s, (s.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal |f i|) ^ r := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]; congr 1
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard_pos,
          ENNReal.ofReal_natCast]
    have h_rhs : ∑ i ∈ s, (s.card : ℝ≥0∞)⁻¹ * (ENNReal.ofReal |f i|) ^ r =
        ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ i ∈ s, |f i| ^ r) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard_pos,
          ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_lhs ▸ h_rhs ▸ hjensen)
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.inv_rpow hcard_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hcard_pos r),
      ← mul_assoc] at hreal
    refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) hr_pos.le).trans
      (hreal.trans_eq ?_)
    congr 1; rw [mul_inv_eq_iff_eq_mul₀ hcard_pos.ne', ← Real.rpow_add_one hcard_pos.ne']; ring_nf

/-- **Lyapunov's moment inequality**: on a probability space `(Ω, μ)`, if `0 < r ≤ p` and
`X ∈ L^p(μ)`, then `(∫ ω, |X ω| ^ r ∂μ) ^ (1 / r) ≤ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)`. -/
theorem lyapunov_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hX : MemLp X (ENNReal.ofReal p) μ) :
    (∫ ω, |X ω| ^ r ∂μ) ^ (1 / r) ≤ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) := by
  have hp : 0 < p := hr.trans_le hrp
  have heq_q {q : ℝ} (hq : 0 < q) (hXq : MemLp X (ENNReal.ofReal q) μ) :
      (eLpNorm' X q μ).toReal = (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.toReal_rpow,
      show ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ ω, |X ω| ^ q ∂μ) from by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_of_memLp hq hXq)
          (ae_of_all _ fun _ ↦ by positivity)]
        exact lintegral_congr fun ω ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le],
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  have hp_fin : eLpNorm' X p μ ≠ ∞ := by
    have heq := eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp.le] at heq; exact heq ▸ hX.eLpNorm_ne_top
  rw [← heq_q hr (hX.mono_exponent (ENNReal.ofReal_le_ofReal hrp)), ← heq_q hp hX]
  exact ENNReal.toReal_mono hp_fin
    (eLpNorm'_le_eLpNorm'_of_exponent_le hr hrp μ hX.aestronglyMeasurable)
end MomentAndTailInequalities

/-! ### 3. Orey's $M$-Dependent Multivariate Central Limit Theorem -/

section MDependentCLT
private lemma integral_mul_eq_zero_of_mDependent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {y : ℕ → Ω → ℝ} {N i j : ℕ}
    (hind : ∀ s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ y a ω) (fun ω (b : Icc t N) ↦ y b ω) μ)
    (hLp : ∀ t ∈ Finset.Icc 1 N, MemLp (y t) 2 μ)
    (hmean : ∀ t ∈ Finset.Icc 1 N, ∫ ω, y t ω ∂μ = 0)
    (hi : i ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 N)
    (hgap : M < i - j ∨ M < j - i) :
    ∫ ω, y i ω * y j ω ∂μ = 0 := by
  have hi' := Finset.mem_Icc.mp hi; have hj' := Finset.mem_Icc.mp hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h_ind : IndepFun (y i) (y j) μ := (hind i j hi'.1 hij hj'.2
        (hgap.resolve_left (by omega))).comp
      (measurable_pi_apply (⟨i, Set.mem_Icc.mpr ⟨hi'.1, le_rfl⟩⟩ : Icc 1 i))
      (measurable_pi_apply (⟨j, Set.mem_Icc.mpr ⟨le_rfl, hj'.2⟩⟩ : Icc j N))
    rw [h_ind.integral_fun_mul_eq_mul_integral (hLp i hi).aestronglyMeasurable
      (hLp j hj).aestronglyMeasurable, hmean i hi, zero_mul]
  · omega
  · have h_ind : IndepFun (y j) (y i) μ := (hind j i hj'.1 hji hi'.2
        (hgap.resolve_right (by omega))).comp
      (measurable_pi_apply (⟨j, Set.mem_Icc.mpr ⟨hj'.1, le_rfl⟩⟩ : Icc 1 j))
      (measurable_pi_apply (⟨i, Set.mem_Icc.mpr ⟨le_rfl, hi'.2⟩⟩ : Icc i N))
    rw [h_ind.symm.integral_fun_mul_eq_mul_integral (hLp i hi).aestronglyMeasurable
      (hLp j hj).aestronglyMeasurable, hmean i hi, zero_mul]
private lemma integral_sq_sum_filter_le_mul_sum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {y : ℕ → Ω → ℝ} {N : ℕ} (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 N)
    (hind : ∀ s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ y a ω) (fun ω (b : Icc t N) ↦ y b ω) μ)
    (hLp : ∀ t ∈ Finset.Icc 1 N, MemLp (y t) 2 μ)
    (hmean : ∀ t ∈ Finset.Icc 1 N, ∫ ω, y t ω ∂μ = 0)
    {C : ℕ} (hdeg : ∀ i ∈ S, (S.filter fun j ↦ i - j ≤ M ∧ j - i ≤ M).card ≤ C) :
    ∫ ω, (∑ t ∈ S, y t ω) ^ 2 ∂μ ≤ (C : ℝ) * ∑ t ∈ S, ∫ ω, y t ω ^ 2 ∂μ := by
  have hint_prod (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : Integrable (fun ω ↦ y i ω * y j ω) μ :=
    (hLp i (hS_sub hi)).integrable_mul (hLp j (hS_sub hj))
  rw [show ∫ ω, (∑ t ∈ S, y t ω) ^ 2 ∂μ = ∑ i ∈ S, ∑ j ∈ S, ∫ ω, y i ω * y j ω ∂μ by
    simp_rw [show ∀ ω : Ω, (∑ t ∈ S, y t ω) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, y i ω * y j ω from fun ω ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum S _ (y i ω)]
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum S fun j hj ↦ hint_prod i j hi hj]
    exact Finset.sum_congr rfl fun i hi ↦ integral_finsetSum S fun j hj ↦ hint_prod i j hi hj]
  have hterm (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      ∫ ω, y i ω * y j ω ∂μ ≤
        if i - j ≤ M ∧ j - i ≤ M then ((∫ ω, y i ω ^ 2 ∂μ) + ∫ ω, y j ω ^ 2 ∂μ) / 2 else 0 := by
    split_ifs with hclose
    · have hint_rhs : Integrable (fun ω ↦ (y i ω ^ 2 + y j ω ^ 2) / 2) μ :=
        ((hLp i (hS_sub hi)).integrable_sq.add (hLp j (hS_sub hj)).integrable_sq).div_const 2
      refine (integral_mono (hint_prod i j hi hj) hint_rhs
        fun ω ↦ by nlinarith [sq_nonneg (y i ω - y j ω)]).trans_eq ?_
      rw [integral_div,
        integral_add (hLp i (hS_sub hi)).integrable_sq (hLp j (hS_sub hj)).integrable_sq]
    · rw [integral_mul_eq_zero_of_mDependent hind hLp hmean (hS_sub hi) (hS_sub hj) (by omega)]
  calc ∑ i ∈ S, ∑ j ∈ S, ∫ ω, y i ω * y j ω ∂μ
      ≤ ∑ i ∈ S, ∑ j ∈ S, (if i - j ≤ M ∧ j - i ≤ M then
          ((∫ ω, y i ω ^ 2 ∂μ) + ∫ ω, y j ω ^ 2 ∂μ) / 2 else 0) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i j hi hj
    _ = (∑ i ∈ S, ∑ j ∈ S, if i - j ≤ M ∧ j - i ≤ M then (∫ ω, y i ω ^ 2 ∂μ) / 2 else 0) +
        ∑ i ∈ S, ∑ j ∈ S, if i - j ≤ M ∧ j - i ≤ M then (∫ ω, y j ω ^ 2 ∂μ) / 2 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = (∑ i ∈ S, ((S.filter fun j ↦ i - j ≤ M ∧ j - i ≤ M).card : ℝ) *
          ((∫ ω, y i ω ^ 2 ∂μ) / 2)) +
        ∑ j ∈ S, ((S.filter fun i ↦ i - j ≤ M ∧ j - i ≤ M).card : ℝ) *
          ((∫ ω, y j ω ^ 2 ∂μ) / 2) := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ i ∈ S, (C : ℝ) * ((∫ ω, y i ω ^ 2 ∂μ) / 2)) +
        ∑ j ∈ S, (C : ℝ) * ((∫ ω, y j ω ^ 2 ∂μ) / 2) :=
        add_le_add (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hdeg i hi))
          (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_two))
          (Finset.sum_le_sum fun j hj ↦ by
            rw [show (S.filter fun i ↦ i - j ≤ M ∧ j - i ≤ M) =
              (S.filter fun i ↦ j - i ≤ M ∧ i - j ≤ M) from by ext i; simp [and_comm]]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg j hj))
              (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_two))
    _ = (C : ℝ) * ∑ t ∈ S, ∫ ω, y t ω ^ 2 ∂μ := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma exists_shift_sum_mod_lt_le {N q M' : ℕ} (hq : M' ≤ q) (hq_pos : 0 < q)
    (v : ℕ → ℝ) :
    ∃ s < q, (∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ (t + s) % q < M'), v t) ≤
      ((M' : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, v t := by
  have hsum_eq :
      ∑ s ∈ Finset.range q,
          (∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ (t + s) % q < M'), v t) =
        (M' : ℝ) * ∑ t ∈ Finset.Icc 1 N, v t := by
    calc ∑ s ∈ Finset.range q, ∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ (t + s) % q < M'), v t
        = ∑ s ∈ Finset.range q, ∑ t ∈ Finset.Icc 1 N, if (t + s) % q < M' then v t else 0 :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_filter _ _
      _ = ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.range q,
            v t * (if (t + s) % q < M' then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦
            Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      _ = ∑ t ∈ Finset.Icc 1 N, v t *
            ((Finset.range q).filter (fun s ↦ (t + s) % q < M')).card :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ t ∈ Finset.Icc 1 N, v t * (M' : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ congrArg (v t * ·) ?_
          have hcard_M : ((Finset.range q).filter (fun s ↦ (t + s) % q < M')).card = M' := by
            conv_rhs => rw [← Finset.card_range M']
            refine Finset.card_bij (fun s _ ↦ (t + s) % q)
              (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2) ?_ ?_
            · intro s₁ hs₁ s₂ hs₂ heq
              have hs₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
              have hs₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
              have hdiv1 := Nat.div_add_mod (t + s₁) q; have hdiv2 := Nat.div_add_mod (t + s₂) q
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : q * ((t + s₁) / q + 1) ≤ q * ((t + s₂) / q) :=
                  Nat.mul_le_mul_left q (by nlinarith)
                linarith [Nat.left_distrib q ((t + s₁) / q) 1]
              · have : q * ((t + s₂) / q + 1) ≤ q * ((t + s₁) / q) :=
                  Nat.mul_le_mul_left q (by nlinarith)
                linarith [Nat.left_distrib q ((t + s₂) / q) 1]
            · intro r hr; have hrM := Finset.mem_range.mp hr; let s := (q - t % q + r) % q
              have hts : (t + s) % q = r := by
                have ht_mod := Nat.mod_lt t hq_pos
                rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
                  show t % q + (q - t % q + r) = q + r by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (hrM.trans_le hq)]
              exact ⟨s, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), hts.symm ▸ hrM⟩, hts⟩
          exact_mod_cast hcard_M
      _ = (M' : ℝ) * ∑ t ∈ Finset.Icc 1 N, v t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  by_contra! hall
  have hgt : (q : ℝ) * (((M' : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, v t) <
      ∑ s ∈ Finset.range q, ∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ (t + s) % q < M'), v t := by
    rw [show (q : ℝ) * (((M' : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, v t) =
        ∑ _s ∈ Finset.range q, (((M' : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, v t) from by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hq_pos⟩
      fun s hs ↦ hall s (Finset.mem_range.mp hs)
  have hcancel : (q : ℝ) * (((M' : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, v t) =
      (M' : ℝ) * ∑ t ∈ Finset.Icc 1 N, v t := by field_simp [Nat.cast_ne_zero.mpr hq_pos.ne']
  linarith
private lemma iIndepFun_fin_blocks_of_mDependent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M' N : ℕ} {y : ℕ → Ω → ℝ}
    (hind : ∀ s t : ℕ, 1 ≤ s → s < t → t ≤ N → M' < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ y a ω) (fun ω (b : Icc t N) ↦ y b ω) μ) :
    ∀ (K : ℕ) (B : ℕ → Finset ℕ) (a b : ℕ → ℕ),
      (∀ r < K, (B r).Nonempty → 1 ≤ a r ∧ b r ≤ N ∧ ∀ t ∈ B r, a r ≤ t ∧ t ≤ b r) →
      (∀ r₁ r₂, r₁ < r₂ → r₂ < K → (B r₁).Nonempty → (B r₂).Nonempty →
        b r₁ < a r₂ ∧ M' < a r₂ - b r₁) →
      iIndepFun (fun (r : Fin K) ω ↦ ∑ t ∈ B r.1, y t ω) μ := by
  intro K
  induction K with
  | zero => intro B a b _ _; exact iIndepFun.of_subsingleton
  | succ K ih =>
    intro B a b hB_bounds hB_sep
    have hB_bounds_K : ∀ r < K, (B r).Nonempty →
        1 ≤ a r ∧ b r ≤ N ∧ ∀ t ∈ B r, a r ≤ t ∧ t ≤ b r :=
      fun r hr ↦ hB_bounds r (Nat.lt_succ_of_lt hr)
    have hB_sep_K : ∀ r₁ r₂, r₁ < r₂ → r₂ < K → (B r₁).Nonempty → (B r₂).Nonempty →
        b r₁ < a r₂ ∧ M' < a r₂ - b r₁ :=
      fun r₁ r₂ hr₁₂ hr₂ ↦ hB_sep r₁ r₂ hr₁₂ (Nat.lt_succ_of_lt hr₂)
    have ih_K := ih B a b hB_bounds_K hB_sep_K
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at ih_K ⊢
    intro S sets hsets
    let lastIdx : Fin (K + 1) := Fin.last K
    let S' : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ r.castSucc ∈ S
    let sets' : Fin K → Set ℝ := fun r ↦ sets r.castSucc
    have hsets' : ∀ r ∈ S', MeasurableSet (sets' r) :=
      fun r hr ↦ hsets r.castSucc (Finset.mem_filter.mp hr).2
    have h_ih := ih_K S' hsets'
    have h_inter_sub :
        (⋂ r ∈ S', (fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r) =
          ⋂ i ∈ S.erase lastIdx, (fun ω ↦ ∑ t ∈ B i.1, y t ω) ⁻¹' sets i := by
      ext ω; simp only [mem_iInter, mem_preimage, S', sets']
      refine ⟨fun h x hx ↦ ?_, fun h r hr ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last x with ⟨r, rfl⟩ | rfl
        · exact h r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_erase.mp hx).2⟩)
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
      · exact h r.castSucc (Finset.mem_erase.mpr
          ⟨Fin.castSucc_ne_last r, (Finset.mem_filter.mp hr).2⟩)
    by_cases hK_in : lastIdx ∈ S
    · have h_inter_eq :
          (⋂ i ∈ S, (fun ω ↦ ∑ t ∈ B i.1, y t ω) ⁻¹' sets i) =
            (⋂ r ∈ S', (fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r) ∩
              ((fun ω ↦ ∑ t ∈ B K, y t ω) ⁻¹' sets lastIdx) := by
        rw [h_inter_sub]; ext ω
        simp only [mem_iInter, mem_inter_iff, mem_preimage, Finset.mem_erase]
        refine ⟨fun h ↦ ⟨fun i hi ↦ h i hi.2, h lastIdx hK_in⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        exact if heq : i = lastIdx then heq ▸ h2 else h1 i ⟨heq, hi⟩
      rw [h_inter_eq, show (∏ i ∈ S, μ ((fun ω ↦ ∑ t ∈ B i.1, y t ω) ⁻¹' sets i)) =
          (∏ r ∈ S', μ ((fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r)) *
            μ ((fun ω ↦ ∑ t ∈ B K, y t ω) ⁻¹' sets lastIdx) from by
        rw [← Finset.prod_erase_mul S _ hK_in]; congr 1; symm
        refine Finset.prod_bij (fun r _ ↦ r.castSucc)
          (fun r hr ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_ fun r _ ↦ by simp [sets']
        intro x hx; rcases Fin.eq_castSucc_or_eq_last x with ⟨r, rfl⟩ | rfl
        · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.mem_of_mem_erase hx⟩, rfl⟩
        · exact absurd rfl (Finset.ne_of_mem_erase hx), ← h_ih]
      by_cases hBK : (B K).Nonempty
      · let S'_ne := S'.filter fun r ↦ (B r.1).Nonempty
        by_cases hSne : S'_ne.Nonempty
        · let r_max := S'_ne.max' hSne
          have hrmax_ne : (B r_max.1).Nonempty := (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
          obtain ⟨ha_max, _, hB_max⟩ := hB_bounds_K r_max.1 r_max.2 hrmax_ne
          obtain ⟨_, hb_K, hB_K⟩ := hB_bounds K (Nat.lt_succ_self K) hBK
          obtain ⟨hb_lt_a, hgap⟩ := hB_sep r_max.1 K r_max.2 (Nat.lt_succ_self K) hrmax_ne hBK
          have hs_le : 1 ≤ b r_max.1 := by
            obtain ⟨t₀, ht₀⟩ := hrmax_ne
            exact ha_max.trans ((hB_max t₀ ht₀).1.trans (hB_max t₀ ht₀).2)
          have ha_K_le_N : a K ≤ N := by
            obtain ⟨t₁, ht₁⟩ := hBK; exact ((hB_K t₁ ht₁).1.trans (hB_K t₁ ht₁).2).trans hb_K
          have hr_sub : ∀ r ∈ S', ∀ t ∈ B r.1, t ∈ Icc 1 (b r_max.1) := by
            intro r hr t ht
            have hr_ne : (B r.1).Nonempty := ⟨t, ht⟩
            have hr_le_max := Finset.le_max' S'_ne r (Finset.mem_filter.mpr ⟨hr, hr_ne⟩)
            obtain ⟨ha_r, _, hB_r⟩ := hB_bounds_K r.1 r.2 hr_ne
            refine Set.mem_Icc.mpr ⟨ha_r.trans (hB_r t ht).1, ?_⟩
            rcases lt_or_eq_of_le (show r.1 ≤ r_max.1 from hr_le_max) with hlt | heq
            · obtain ⟨h_b_lt_a, _⟩ := hB_sep_K r.1 r_max.1 hlt r_max.2 hr_ne hrmax_ne
              obtain ⟨t', ht'⟩ := hrmax_ne
              exact (hB_r t ht).2.trans
                (h_b_lt_a.le.trans ((hB_max t' ht').1.trans (hB_max t' ht').2))
            · rw [← heq]; exact (hB_r t ht).2
          have hK_sub : ∀ t ∈ B K, t ∈ Icc (a K) N := fun t ht ↦
            Set.mem_Icc.mpr ⟨(hB_K t ht).1, (hB_K t ht).2.trans hb_K⟩
          let φL : (Icc 1 (b r_max.1) → ℝ) → (S' → ℝ) := fun u r ↦
            ∑ t ∈ (B r.1.1).attach, u ⟨t.1, hr_sub r.1 r.2 t.1 t.2⟩
          let φR : (Icc (a K) N → ℝ) → ℝ := fun v ↦ ∑ t ∈ (B K).attach, v ⟨t.1, hK_sub t.1 t.2⟩
          have hφL : Measurable φL := Measurable.of_eval fun (r : S') ↦
            Finset.measurable_sum (B r.1.1).attach fun t _ ↦
              (continuous_apply (⟨t.1, hr_sub r.1 r.2 t.1 t.2⟩ : Icc 1 (b r_max.1))).measurable
          have hφR : Measurable φR := Finset.measurable_sum (B K).attach fun t _ ↦
            (continuous_apply (⟨t.1, hK_sub t.1 t.2⟩ : Icc (a K) N)).measurable
          have hind_comp := (hind (b r_max.1) (a K) hs_le hb_lt_a ha_K_le_N hgap).comp hφL hφR
          let AL : Set (S' → ℝ) := Set.pi univ fun r ↦ sets' r.1
          have hpreL : (φL ∘ fun ω (i : Icc 1 (b r_max.1)) ↦ y i ω) ⁻¹' AL =
              ⋂ r ∈ S', (fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r := by
            ext ω; simp only [AL, mem_preimage, Function.comp_apply, mem_univ_pi, φL, mem_iInter]
            refine ⟨fun h r hr ↦ ?_, fun h ⟨r, hr⟩ ↦ ?_⟩
            · simpa [Finset.sum_attach (B r.1) (fun t ↦ y t ω)] using h ⟨r, hr⟩
            · rw [Finset.sum_attach (B r.1) (fun t ↦ y t ω)]; exact h r hr
          have hpreR : (φR ∘ fun ω (j : Icc (a K) N) ↦ y j ω) ⁻¹' sets lastIdx =
              (fun ω ↦ ∑ t ∈ B K, y t ω) ⁻¹' sets lastIdx := by
            ext ω; simp [φR, Finset.sum_attach (B K) (fun t ↦ y t ω)]
          rw [← hpreL, ← hpreR]
          exact hind_comp.measure_inter_preimage_eq_mul AL (sets lastIdx)
            (MeasurableSet.univ_pi fun r ↦ hsets' r.1 r.2) (hsets lastIdx hK_in)
        · have hall_empty : ∀ r ∈ S', B r.1 = ∅ := fun r hr ↦ by
            by_contra hne_r
            exact hSne ⟨r, Finset.mem_filter.mpr ⟨hr, Finset.nonempty_iff_ne_empty.mpr hne_r⟩⟩
          by_cases hall0 : ∀ r ∈ S', (0 : ℝ) ∈ sets' r
          · rw [show (⋂ r ∈ S', (fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r) = univ from
              eq_univ_of_forall fun _ ↦ by
                simp only [mem_iInter, mem_preimage]
                intro r hr; simp [hall_empty r hr, hall0 r hr],
              univ_inter, measure_univ, one_mul]
          · push Not at hall0; obtain ⟨r₀, hr₀, h0_not⟩ := hall0
            rw [show (⋂ r ∈ S', (fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r) = ∅ from
              eq_empty_of_forall_notMem fun _ h ↦ h0_not (by
                simpa [hall_empty r₀ hr₀] using (mem_iInter₂.mp h r₀ hr₀)),
              empty_inter, measure_empty, zero_mul]
      · simp only [Finset.not_nonempty_iff_eq_empty.mp hBK, Finset.sum_empty]
        by_cases h0 : (0 : ℝ) ∈ sets lastIdx
        · rw [show (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets lastIdx = univ from eq_univ_of_forall fun _ ↦ h0,
            inter_univ, measure_univ, mul_one]
        · rw [show (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets lastIdx = ∅ from
            eq_empty_of_forall_notMem fun _ ↦ h0, inter_empty, measure_empty, mul_zero]
    · rw [show (∏ i ∈ S, μ ((fun ω ↦ ∑ t ∈ B i.1, y t ω) ⁻¹' sets i)) =
          ∏ r ∈ S', μ ((fun ω ↦ ∑ t ∈ B r.1, y t ω) ⁻¹' sets' r) from by
        symm; refine Finset.prod_bij (fun r _ ↦ r.castSucc)
          (fun r hr ↦ (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_
          fun r _ ↦ by simp [sets']
        intro x hx; rcases Fin.eq_castSucc_or_eq_last x with ⟨r, rfl⟩ | rfl
        · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hx⟩, rfl⟩
        · exact absurd hx hK_in,
        ← Finset.erase_eq_of_notMem hK_in, ← h_inter_sub]
      exact h_ih
private lemma mDep_blocks_pairwiseDisjoint (M N q K s : ℕ) :
    (Finset.range K : Set ℕ).PairwiseDisjoint
      (fun r ↦ (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q) := by
  intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi₁ hi₂
  have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r₁ + 1) * q ≤ r₂ * q := Nat.mul_le_mul_right q hlt; omega
  · have : (r₂ + 1) * q ≤ r₁ * q := Nat.mul_le_mul_right q hgt; omega
private lemma mDep_bad_deg_le (M : ℕ) (G : Finset ℕ) :
    ∀ i ∈ G, (G.filter fun j ↦ i - j ≤ M ∧ j - i ≤ M).card ≤ 2 * M + 1 := fun i _ ↦
  (Finset.card_le_card (s := G.filter fun j ↦ i - j ≤ M ∧ j - i ≤ M)
    (t := Finset.Icc (i - M) (i + M)) fun j hj ↦ by
      have hcond := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩).trans
    (by rw [Nat.card_Icc]; omega)
private lemma sum_filter_blocks_eq {Ω : Type*} {M N q K s : ℕ} (y : ℕ → Ω → ℝ)
    (hq : M + 1 ≤ q) (hs_le_N : N + s < K * q) (ω : Ω) :
    let B : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q
    let G : Finset ℕ := (Finset.Icc 1 N).filter fun i ↦ (i + s) % q < M + 1
    (∑ i ∈ Finset.Icc 1 N, y i ω) =
      (∑ r ∈ Finset.range K, ∑ i ∈ B r, y i ω) + ∑ i ∈ G, y i ω := by
  intro B G
  have hpart :
      (∑ r ∈ Finset.range K, ∑ i ∈ B r, y i ω) =
        ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ M + 1 ≤ (i + s) % q), y i ω := by
    rw [← Finset.sum_biUnion (mDep_blocks_pairwiseDisjoint M N q K s)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨r, -, hi, hlo, hhi⟩; refine ⟨hi, ?_⟩
      have hdiv := Nat.div_add_mod (i + s) q
      rw [Nat.div_eq_of_lt_le (by omega) hhi, mul_comm q r] at hdiv; omega
    · rintro ⟨hi, hmod_ge⟩
      have hi_le := (Finset.mem_Icc.mp hi).2
      have hdiv := Nat.div_add_mod (i + s) q; have hmod := Nat.mod_lt (i + s) (by omega : 0 < q)
      have hlt_K : (i + s) / q < K := by
        by_contra hge; push Not at hge
        have : K * q ≤ ((i + s) / q) * q := Nat.mul_le_mul_right q hge
        nlinarith [mul_comm q ((i + s) / q)]
      refine ⟨(i + s) / q, hlt_K, hi, by nlinarith [mul_comm q ((i + s) / q)], ?_⟩
      rw [Nat.add_mul, one_mul]; nlinarith [mul_comm q ((i + s) / q)]
  rw [hpart]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun i ↦ M + 1 ≤ (i + s) % q) (fun i ↦ y i ω)
  have hnot : (Finset.Icc 1 N).filter (fun i ↦ ¬ M + 1 ≤ (i + s) % q) = G := by
    ext i; simp only [Finset.mem_filter, not_le, G]
  rw [hnot] at hsplit; exact hsplit.symm
private lemma memLp_finset_sum_loc {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} {f : ℕ → Ω → E} {I : Finset ℕ}
    (hf : ∀ i ∈ I, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ I, f i ω) p μ := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma mDep_block_pair_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N q s : ℕ} {y : ℕ → Ω → ℝ}
    (hind : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → M < b - a →
      IndepFun (fun ω (i : Icc 1 a) ↦ y i ω) (fun ω (j : Icc b N) ↦ y j ω) μ) :
    let B : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q
    ∀ r₁ r₂, r₁ ≠ r₂ → IndepFun (fun ω ↦ ∑ i ∈ B r₁, y i ω) (fun ω ↦ ∑ i ∈ B r₂, y i ω) μ := by
  intro B r₁ r₂ hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact (this r₂ r₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rcases Finset.eq_empty_or_nonempty (B r₁) with h1 | ⟨i₁, hi₁⟩
  · simp only [h1, Finset.sum_empty]; exact ProbabilityTheory.indepFun_const_left 0 _
  rcases Finset.eq_empty_or_nonempty (B r₂) with h2 | ⟨i₂, hi₂⟩
  · simp only [h2, Finset.sum_empty]; exact ProbabilityTheory.indepFun_const_right _ 0
  let b1 := min N ((r₁ + 1) * q - s - 1); let a2 := max 1 (r₂ * q + M + 1 - s)
  have hmul : (r₁ + 1) * q ≤ r₂ * q := Nat.mul_le_mul_right q hlt
  have hi₁_mem := Finset.mem_filter.mp hi₁; have hi₂_mem := Finset.mem_filter.mp hi₂
  have hi₁_Icc := Finset.mem_Icc.mp hi₁_mem.1; have hi₂_Icc := Finset.mem_Icc.mp hi₂_mem.1
  have hN_ge1 : 1 ≤ N := hi₁_Icc.1.trans hi₁_Icc.2
  have h1_lt : i₁ + s < (r₁ + 1) * q := hi₁_mem.2.2
  have h2_le : r₂ * q + M + 1 ≤ i₂ + s := hi₂_mem.2.1
  have hsub1 : ∀ i ∈ B r₁, i ∈ Icc 1 b1 := fun i hi ↦ by
    have hm := Finset.mem_filter.mp hi
    exact Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm.1).1,
      le_min (Finset.mem_Icc.mp hm.1).2 (by have h := hm.2.2; omega)⟩
  have hsub2 : ∀ j ∈ B r₂, j ∈ Icc a2 N := fun j hj ↦ by
    have hm := Finset.mem_filter.mp hj
    exact Set.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp hm.1).1 (by have h := hm.2.1; omega),
      (Finset.mem_Icc.mp hm.1).2⟩
  let φ1 : (Icc 1 b1 → ℝ) → ℝ := fun u ↦ ∑ i ∈ (B r₁).attach, u ⟨i.1, hsub1 i.1 i.2⟩
  let φ2 : (Icc a2 N → ℝ) → ℝ := fun v ↦ ∑ j ∈ (B r₂).attach, v ⟨j.1, hsub2 j.1 j.2⟩
  have hφ1 : Measurable φ1 := Finset.measurable_sum (B r₁).attach fun i _ ↦
    (continuous_apply (⟨i.1, hsub1 i.1 i.2⟩ : Icc 1 b1)).measurable
  have hφ2 : Measurable φ2 := Finset.measurable_sum (B r₂).attach fun j _ ↦
    (continuous_apply (⟨j.1, hsub2 j.1 j.2⟩ : Icc a2 N)).measurable
  exact ((hind b1 a2 (le_min hN_ge1 (by omega)) (by omega) (max_le hN_ge1 (by omega))
    (by omega)).comp hφ1 hφ2).congr
    (.of_forall fun ω ↦ Finset.sum_attach (B r₁) (fun i ↦ y i ω))
    (.of_forall fun ω ↦ Finset.sum_attach (B r₂) (fun j ↦ y j ω))

private lemma norm_charFun_sum_mDependent_sub_exp_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M N q K s : ℕ} {y : ℕ → Ω → ℝ}
    (hind : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → M < b - a →
      IndepFun (fun ω (i : Icc 1 a) ↦ y i ω) (fun ω (j : Icc b N) ↦ y j ω) μ)
    (hLp : ∀ t ∈ Finset.Icc 1 N, MemLp (y t) 2 μ)
    (hmean : ∀ t ∈ Finset.Icc 1 N, ∫ ω, y t ω ∂μ = 0)
    (hq : M + 1 ≤ q) (hs_le_N : N + s < K * q)
    (hG_bound : ∑ t ∈ (Finset.Icc 1 N).filter (fun t ↦ (t + s) % q < M + 1),
      ∫ ω, y t ω ^ 2 ∂μ ≤ ((M + 1 : ℝ) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 N, ∫ ω, y t ω ^ 2 ∂μ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let B : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q
    let U : ℕ → Ω → ℝ := fun r ω ↦ ∑ i ∈ B r, y i ω
    let V : ℝ := ∑ r ∈ Finset.range K, ∫ ω, U r ω ^ 2 ∂μ
    ‖charFun (μ.map (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y i ω)) t - Complex.exp (-(t ^ 2 * V / 2))‖ ≤
      |t| * Real.sqrt ((((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q : ℝ))) *
          ∑ i ∈ Finset.Icc 1 N, ∫ ω, y i ω ^ 2 ∂μ) +
        (|t| ^ 3 * ε * V / 6 +
          t ^ 2 * (∑ r ∈ Finset.range K, ∫ ω in {ω | ε < |U r ω|}, U r ω ^ 2 ∂μ) +
          t ^ 4 * (∑ r ∈ Finset.range K, (∫ ω, U r ω ^ 2 ∂μ) ^ 2) / 8) := by
  intro B U V
  let G : Finset ℕ := (Finset.Icc 1 N).filter fun i ↦ (i + s) % q < M + 1
  have hB_sub (r : ℕ) : B r ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hG_sub : G ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hU_Lp (r : ℕ) : MemLp (U r) 2 μ := memLp_finset_sum_loc fun i hi ↦ hLp i (hB_sub r hi)
  have hG_Lp : MemLp (fun ω ↦ ∑ i ∈ G, y i ω) 2 μ :=
    memLp_finset_sum_loc fun i hi ↦ hLp i (hG_sub hi)
  have hS_Lp : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y i ω) 2 μ := memLp_finset_sum_loc hLp
  have hU_sum_Lp : MemLp (fun ω ↦ ∑ r ∈ Finset.range K, U r ω) 2 μ :=
    memLp_finset_sum_loc fun r _ ↦ hU_Lp r
  have hdiff_cf :
      ‖charFun (μ.map (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y i ω)) t -
          charFun (μ.map (fun ω ↦ ∑ r ∈ Finset.range K, U r ω)) t‖ ≤
        |t| * Real.sqrt ((((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q : ℝ))) *
          ∑ i ∈ Finset.Icc 1 N, ∫ ω, y i ω ^ 2 ∂μ) := by
    have hcf (f : Ω → ℝ) (hf : MemLp f 2 μ) : charFun (μ.map f) t =
        ∫ ω, Complex.exp ((t * f ω : ℝ) * Complex.I) ∂μ := by
      rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]; simp [Complex.ofReal_mul]
    rw [hcf _ hS_Lp, hcf _ hU_sum_Lp]
    have hint_exp {f : Ω → ℝ} (hf : MemLp f 2 μ) :
        Integrable (fun ω ↦ Complex.exp ((t * f ω : ℝ) * Complex.I)) μ :=
      Integrable.of_bound ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable) 1 (ae_of_all _ fun _ ↦ by
          simp only [Complex.norm_exp_ofReal_mul_I]; exact le_rfl)
    have hpt (ω : Ω) :
        ‖Complex.exp ((t * ∑ i ∈ Finset.Icc 1 N, y i ω : ℝ) * Complex.I) -
            Complex.exp ((t * ∑ r ∈ Finset.range K, U r ω : ℝ) * Complex.I)‖ ≤
          |t| * |∑ i ∈ G, y i ω| := by
      rw [show Complex.exp ((t * ∑ i ∈ Finset.Icc 1 N, y i ω : ℝ) * Complex.I) -
            Complex.exp ((t * ∑ r ∈ Finset.range K, U r ω : ℝ) * Complex.I) =
          Complex.exp ((t * ∑ r ∈ Finset.range K, U r ω : ℝ) * Complex.I) *
            (Complex.exp ((t * ∑ i ∈ G, y i ω : ℝ) * Complex.I) - 1) by
          rw [sum_filter_blocks_eq y hq hs_le_N ω, mul_add, Complex.ofReal_add, add_mul,
            Complex.exp_add]; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa only [mul_comm, Real.norm_eq_abs, abs_mul] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * ∑ i ∈ G, y i ω)
    have hle1 :
        ‖∫ ω, Complex.exp ((t * ∑ i ∈ Finset.Icc 1 N, y i ω : ℝ) * Complex.I) ∂μ -
            ∫ ω, Complex.exp ((t * ∑ r ∈ Finset.range K, U r ω : ℝ) * Complex.I) ∂μ‖ ≤
          |t| * ∫ ω, |∑ i ∈ G, y i ω| ∂μ := by
      rw [← integral_sub (hint_exp hS_Lp) (hint_exp hU_sum_Lp)]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((hint_exp hS_Lp).sub (hint_exp hU_sum_Lp)).norm
        ((hG_Lp.integrable one_le_two).abs.const_mul |t|) hpt).trans_eq (integral_const_mul _ _))
    have hG_sq_le := integral_sq_sum_filter_le_mul_sum_sq G hG_sub hind hLp hmean
      (mDep_bad_deg_le M G)
    have hlyap : ∫ ω, |∑ i ∈ G, y i ω| ∂μ ≤ Real.sqrt (∫ ω, (∑ i ∈ G, y i ω) ^ 2 ∂μ) := by
      have h1 := lyapunov_rpow_le (r := 1) (p := 2) zero_lt_one one_le_two (by simpa using hG_Lp)
      have heq_l : (∫ ω, |∑ i ∈ G, y i ω| ^ (1 : ℝ) ∂μ) ^ (1 / (1 : ℝ)) =
          ∫ ω, |∑ i ∈ G, y i ω| ∂μ := by simp
      have heq_r : (∫ ω, |∑ i ∈ G, y i ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
          Real.sqrt (∫ ω, (∑ i ∈ G, y i ω) ^ 2 ∂μ) := by
        rw [← Real.sqrt_eq_rpow]
        exact congrArg Real.sqrt (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [Real.rpow_two, sq_abs]))
      rwa [heq_l, heq_r] at h1
    exact hle1.trans (mul_le_mul_of_nonneg_left (hlyap.trans (Real.sqrt_le_sqrt
      (hG_sq_le.trans ((mul_le_mul_of_nonneg_left hG_bound (Nat.cast_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm)))) (abs_nonneg t))
  have hU_ind : iIndepFun (fun (r : Fin K) ω ↦ U r.1 ω) μ := by
    let a : ℕ → ℕ := fun r ↦ if r = 0 then 1 else max 1 (r * q + M + 1 - s)
    let b : ℕ → ℕ := fun r ↦ min N ((r + 1) * q - s - 1)
    refine iIndepFun_fin_blocks_of_mDependent hind K B a b ?_ ?_
    · intro r _ _
      refine ⟨by dsimp only [a]; split_ifs <;> omega, min_le_left _ _, fun i hi ↦ ?_⟩
      have hi_mem := Finset.mem_filter.mp hi
      have h_i_ub : i + s < (r + 1) * q := hi_mem.2.2
      have h_i_lb : r * q + M + 1 ≤ i + s := hi_mem.2.1
      refine ⟨?_, le_min (Finset.mem_Icc.mp hi_mem.1).2 (by omega)⟩
      dsimp only [a]; split_ifs
      · exact (Finset.mem_Icc.mp hi_mem.1).1
      · exact max_le (Finset.mem_Icc.mp hi_mem.1).1 (by omega)
    · intro r₁ r₂ hr₁₂ _ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      have hi₁_mem := Finset.mem_filter.mp hi₁; have hi₂_mem := Finset.mem_filter.mp hi₂
      have hmul : (r₁ + 1) * q ≤ r₂ * q := Nat.mul_le_mul_right q hr₁₂
      have h1 : i₁ + s < (r₁ + 1) * q := hi₁_mem.2.2
      have h2 : r₂ * q + M + 1 ≤ i₂ + s := hi₂_mem.2.1
      have h_b1 : b r₁ ≤ (r₁ + 1) * q - s - 1 := min_le_right _ _
      rw [show a r₂ = max 1 (r₂ * q + M + 1 - s) by dsimp only [a]; simp [show r₂ ≠ 0 by omega]]
      omega
  have hU_mean (r : ℕ) : ∫ ω, U r ω ∂μ = 0 := by
    dsimp only [U]
    rw [integral_finsetSum (B r) fun i hi ↦ (hLp i (hB_sub r hi)).integrable one_le_two]
    exact Finset.sum_eq_zero fun i hi ↦ hmean i (hB_sub r hi)
  have hprod_char : charFun (μ.map (fun ω ↦ ∑ r ∈ Finset.range K, U r ω)) t =
      ∏ r ∈ Finset.range K, charFun (μ.map (U r)) t := by
    rw [show (fun ω ↦ ∑ r ∈ Finset.range K, U r ω) = fun ω ↦ ∑ r : Fin K, U r.1 ω from
        funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun r ↦ U r ω) K).symm,
      (Fin.prod_univ_eq_prod_range (fun r ↦ charFun (μ.map (U r)) t) K).symm]
    simpa [Finset.prod_apply] using congr_fun
      ((hU_ind.restrict Finset.univ).charFun_map_fun_finsetSum_eq_prod
        (fun r _ ↦ (hU_Lp r.1).aemeasurable)) t
  have htele :
      ‖charFun (μ.map (fun ω ↦ ∑ r ∈ Finset.range K, U r ω)) t - Complex.exp (-(t ^ 2 * V / 2))‖ ≤
        |t| ^ 3 * ε * V / 6 +
          t ^ 2 * (∑ r ∈ Finset.range K, ∫ ω in {ω | ε < |U r ω|}, U r ω ^ 2 ∂μ) +
          t ^ 4 * (∑ r ∈ Finset.range K, (∫ ω, U r ω ^ 2 ∂μ) ^ 2) / 8 := by
    rw [hprod_char, show Complex.exp (-(t ^ 2 * V / 2)) =
        ∏ r ∈ Finset.range K, Complex.exp (-(t ^ 2 * (∫ ω, U r ω ^ 2 ∂μ) / 2)) from by
      rw [← Complex.exp_sum]; congr 1; dsimp only [V]; push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]]
    refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.range K)
      (fun r _ ↦ norm_charFun_le_one t) (fun r _ ↦ ?_)).trans ?_
    · rw [show Complex.exp (-(t ^ 2 * (∫ ω, U r ω ^ 2 ∂μ) / 2)) =
          ((Real.exp (-(t ^ 2 * (∫ ω, U r ω ^ 2 ∂μ) / 2)) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg t,
        show 0 ≤ ∫ ω, U r ω ^ 2 ∂μ from integral_nonneg fun _ ↦ sq_nonneg _]
    · refine (Finset.sum_le_sum fun r _ ↦
        norm_charFun_map_sub_exp_le (hU_Lp r) (hU_mean r) t hε).trans_eq ?_
      dsimp only [V]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (charFun (μ.map (fun ω ↦ ∑ r ∈ Finset.range K, U r ω)) t) _).trans (add_le_add hdiff_cf htele)

private lemma exists_good_block_decomp_of_mDependent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M N q : ℕ} (y : ℕ → Ω → ℝ) (hq : M + 1 ≤ q) :
    ∃ s < q, ∃ K : ℕ, N + s < K * q ∧
      (∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ (i + s) % q < M + 1), ∫ ω, y i ω ^ 2 ∂μ) ≤
        ((M + 1 : ℝ) / (q : ℝ)) * ∑ i ∈ Finset.Icc 1 N, ∫ ω, y i ω ^ 2 ∂μ := by
  have hq_pos : 0 < q := by omega
  obtain ⟨s, hs_lt, hs_bound⟩ := exists_shift_sum_mod_lt_le (N := N) hq hq_pos
    (fun i ↦ ∫ ω, y i ω ^ 2 ∂μ)
  have hlt_K : N + s < ((N + s) / q + 1) * q := by
    have hmod := Nat.mod_lt (N + s) hq_pos; have hdiv := Nat.div_add_mod (N + s) q
    rw [Nat.add_mul, one_mul]; nlinarith [mul_comm q ((N + s) / q)]
  exact ⟨s, hs_lt, (N + s) / q + 1, hlt_K, by simpa using hs_bound⟩

private lemma var_full_sub_block_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M N q K s : ℕ} {y : ℕ → Ω → ℝ}
    (hind : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → M < b - a →
      IndepFun (fun ω (i : Icc 1 a) ↦ y i ω) (fun ω (j : Icc b N) ↦ y j ω) μ)
    (hLp : ∀ t ∈ Finset.Icc 1 N, MemLp (y t) 2 μ)
    (hmean : ∀ t ∈ Finset.Icc 1 N, ∫ ω, y t ω ∂μ = 0)
    (hq : M + 1 ≤ q) (hs_le_N : N + s < K * q)
    (hG_bound : ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ (i + s) % q < M + 1),
      ∫ ω, y i ω ^ 2 ∂μ ≤ ((M + 1 : ℝ) / (q : ℝ)) * ∑ i ∈ Finset.Icc 1 N, ∫ ω, y i ω ^ 2 ∂μ) :
    let B : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q
    let U : ℕ → Ω → ℝ := fun r ω ↦ ∑ i ∈ B r, y i ω
    let S_full : ℝ := ∫ ω, (∑ i ∈ Finset.Icc 1 N, y i ω) ^ 2 ∂μ
    let V : ℝ := ∑ r ∈ Finset.range K, ∫ ω, U r ω ^ 2 ∂μ
    let R_bound : ℝ := (((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q : ℝ))) *
      ∑ i ∈ Finset.Icc 1 N, ∫ ω, y i ω ^ 2 ∂μ
    |S_full - V| ≤ R_bound + 2 * Real.sqrt (S_full * R_bound) := by
  intro B U S_full V R_bound
  let G : Finset ℕ := (Finset.Icc 1 N).filter fun i ↦ (i + s) % q < M + 1
  let Xsum : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y i ω
  let Usum : Ω → ℝ := fun ω ↦ ∑ r ∈ Finset.range K, U r ω
  let Gsum : Ω → ℝ := fun ω ↦ ∑ i ∈ G, y i ω
  have hB_sub (r : ℕ) : B r ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hG_sub : G ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hU_Lp (r : ℕ) : MemLp (U r) 2 μ := memLp_finset_sum_loc fun i hi ↦ hLp i (hB_sub r hi)
  have hG_Lp : MemLp Gsum 2 μ := memLp_finset_sum_loc fun i hi ↦ hLp i (hG_sub hi)
  have hX_Lp : MemLp Xsum 2 μ := memLp_finset_sum_loc hLp
  have hU_mean (r : ℕ) : ∫ ω, U r ω ∂μ = 0 := by
    dsimp only [U]
    rw [integral_finsetSum (B r) fun i hi ↦ (hLp i (hB_sub r hi)).integrable one_le_two]
    exact Finset.sum_eq_zero fun i hi ↦ hmean i (hB_sub r hi)
  have hV_eq : V = ∫ ω, Usum ω ^ 2 ∂μ := by
    have hpt (ω : Ω) : Usum ω ^ 2 = ∑ r₁ ∈ Finset.range K, ∑ r₂ ∈ Finset.range K,
        U r₁ ω * U r₂ ω := by
      dsimp only [Usum]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.mul_sum _ (fun r₂ ↦ U r₂ ω) (U r₁ ω)
    have hint_pair (r₁ r₂ : ℕ) : Integrable (fun ω ↦ U r₁ ω * U r₂ ω) μ :=
      (hU_Lp r₁).integrable_mul (hU_Lp r₂)
    have h_exp : ∫ ω, Usum ω ^ 2 ∂μ =
        ∑ r₁ ∈ Finset.range K, ∑ r₂ ∈ Finset.range K, ∫ ω, U r₁ ω * U r₂ ω ∂μ := by
      simp_rw [hpt]; rw [integral_finsetSum (Finset.range K) fun r₁ _ ↦
        integrable_finsetSum (Finset.range K) fun r₂ _ ↦ hint_pair r₁ r₂]
      exact Finset.sum_congr rfl fun r₁ _ ↦
        integral_finsetSum (Finset.range K) fun r₂ _ ↦ hint_pair r₁ r₂
    rw [h_exp]; refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [Finset.sum_eq_single r₁]
    · simp only [sq]
    · intro r₂ _ hne
      rw [(mDep_block_pair_indep hind r₁ r₂ hne.symm).integral_fun_mul_eq_mul_integral
        (hU_Lp r₁).aestronglyMeasurable (hU_Lp r₂).aestronglyMeasurable, hU_mean r₁, zero_mul]
    · intro hnot; exact absurd hr₁ hnot
  have hG_sq_le : ∫ ω, Gsum ω ^ 2 ∂μ ≤ R_bound := by
    refine (integral_sq_sum_filter_le_mul_sum_sq G hG_sub hind hLp hmean
      (mDep_bad_deg_le M G)).trans ?_
    dsimp only [R_bound]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG_bound (Nat.cast_nonneg _)
  have hdiff_eq : S_full - V = 2 * ∫ ω, Xsum ω * Gsum ω ∂μ - ∫ ω, Gsum ω ^ 2 ∂μ := by
    have hU_pt (ω : Ω) : Usum ω ^ 2 = Xsum ω ^ 2 - 2 * (Xsum ω * Gsum ω) + Gsum ω ^ 2 := by
      have hsp := sum_filter_blocks_eq y hq hs_le_N ω
      have hgu : Usum ω = Xsum ω - Gsum ω := eq_sub_of_add_eq hsp.symm
      rw [hgu]; ring
    have hint_XG := hX_Lp.integrable_mul hG_Lp
    have hV_id : V = S_full - 2 * ∫ ω, Xsum ω * Gsum ω ∂μ + ∫ ω, Gsum ω ^ 2 ∂μ := by
      rw [hV_eq]; simp_rw [hU_pt]
      exact (integral_add (hX_Lp.integrable_sq.sub (hint_XG.const_mul 2))
        hG_Lp.integrable_sq).trans (congrArg (· + ∫ ω, Gsum ω ^ 2 ∂μ)
          ((integral_sub hX_Lp.integrable_sq (hint_XG.const_mul 2)).trans
            (congrArg (S_full - ·) (integral_const_mul 2 _))))
    linarith
  have hcs := abs_integral_mul_le_sqrt_integral_sq hX_Lp hG_Lp
  have hcs_XG : |∫ ω, Xsum ω * Gsum ω ∂μ| ≤ Real.sqrt (S_full * R_bound) :=
    (hcs.1.trans hcs.2).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG_sq_le
      (integral_nonneg fun _ ↦ sq_nonneg _)))
  rw [hdiff_eq]
  calc |2 * ∫ ω, Xsum ω * Gsum ω ∂μ - ∫ ω, Gsum ω ^ 2 ∂μ|
      ≤ |2 * ∫ ω, Xsum ω * Gsum ω ∂μ| + |∫ ω, Gsum ω ^ 2 ∂μ| := abs_sub _ _
    _ = 2 * |∫ ω, Xsum ω * Gsum ω ∂μ| + ∫ ω, Gsum ω ^ 2 ∂μ := by
        rw [abs_mul, abs_of_pos zero_lt_two,
          abs_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg (Gsum ω))]
    _ ≤ 2 * Real.sqrt (S_full * R_bound) + R_bound := add_le_add (by linarith) hG_sq_le
    _ = R_bound + 2 * Real.sqrt (S_full * R_bound) := add_comm _ _

private lemma block_rpow_sum_le_of_mDependent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M N q K s : ℕ} {y : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hy_rpow : ∀ t ∈ Finset.Icc 1 N, MemLp (y t) (ENNReal.ofReal (2 + δ)) μ) :
    let B : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc 1 N).filter fun i ↦ r * q + M + 1 ≤ i + s ∧ i + s < (r + 1) * q
    let U : ℕ → Ω → ℝ := fun r ω ↦ ∑ i ∈ B r, y i ω
    ∑ r ∈ Finset.range K, ∫ ω, |U r ω| ^ (2 + δ) ∂μ ≤
      (q : ℝ) ^ (1 + δ) * ∑ i ∈ Finset.Icc 1 N, ∫ ω, |y i ω| ^ (2 + δ) ∂μ := by
  intro B U
  have hB_sub (r : ℕ) : B r ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hint_y (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : Integrable (fun ω ↦ |y i ω| ^ (2 + δ)) μ :=
    integrable_abs_rpow_of_memLp (by linarith) (hy_rpow i hi)
  have hint_U (r : ℕ) : Integrable (fun ω ↦ |U r ω| ^ (2 + δ)) μ :=
    integrable_abs_rpow_of_memLp (by linarith)
      (memLp_finset_sum_loc fun i hi ↦ hy_rpow i (hB_sub r hi))
  have hB_card (r : ℕ) : (B r).card ≤ q := by
    have h_inj : Set.InjOn (fun i ↦ i + s) (B r : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp only at h; omega
    have h_maps : Set.MapsTo (fun i ↦ i + s) (B r : Set ℕ)
        (Finset.Ico (r * q) ((r + 1) * q) : Set ℕ) := fun i hi ↦ by
      have hm := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hm.2⟩
    exact (Finset.card_le_card_of_injOn (fun i ↦ i + s) h_maps h_inj).trans
      (by rw [Nat.card_Ico, Nat.add_mul, one_mul]; omega)
  have h_block_le (r : ℕ) :
      ∫ ω, |U r ω| ^ (2 + δ) ∂μ ≤ (q : ℝ) ^ (1 + δ) * ∑ i ∈ B r, ∫ ω, |y i ω| ^ (2 + δ) ∂μ := by
    have hpt (ω : Ω) :
        |U r ω| ^ (2 + δ) ≤ (q : ℝ) ^ (1 + δ) * ∑ i ∈ B r, |y i ω| ^ (2 + δ) := by
      have hfin := finset_sum_rpow_le (B r) (fun i ↦ y i ω) (by linarith : 1 ≤ 2 + δ)
      rw [show (2 + δ) - 1 = 1 + δ by ring] at hfin
      exact hfin.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hB_card r)) (by linarith))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    refine (integral_mono (hint_U r)
      ((integrable_finsetSum (B r) fun i hi ↦ hint_y i (hB_sub r hi)).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (B r) fun i hi ↦ hint_y i (hB_sub r hi)]
  calc ∑ r ∈ Finset.range K, ∫ ω, |U r ω| ^ (2 + δ) ∂μ
      ≤ ∑ r ∈ Finset.range K, (q : ℝ) ^ (1 + δ) * ∑ i ∈ B r, ∫ ω, |y i ω| ^ (2 + δ) ∂μ :=
        Finset.sum_le_sum fun r _ ↦ h_block_le r
    _ = (q : ℝ) ^ (1 + δ) * ∑ i ∈ (Finset.range K).biUnion B, ∫ ω, |y i ω| ^ (2 + δ) ∂μ := by
        rw [← Finset.mul_sum, Finset.sum_biUnion (mDep_blocks_pairwiseDisjoint M N q K s)]
    _ ≤ (q : ℝ) ^ (1 + δ) * ∑ i ∈ Finset.Icc 1 N, ∫ ω, |y i ω| ^ (2 + δ) ∂μ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
          fun _ _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩; exact hB_sub r hir

private lemma exists_adaptive_block_size {M : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {a : ℕ → ℝ} (ha_nn : ∀ N, 0 ≤ a N) (ha_tendsto : Tendsto a atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, (∀ N, M + 1 ≤ q N) ∧
      Tendsto (fun N ↦ (q N : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ (q N : ℝ) ^ (1 + δ) * a N) atTop (𝓝 0) := by
  let α : ℝ := 1 / (2 * (1 + δ))
  have hα_pos : 0 < α := by positivity
  let q : ℕ → ℕ := fun N ↦
    max (M + 1) (if a N = 0 then N + M + 1 else min (N + M + 1) (Nat.floor ((a N) ^ (-α))))
  refine ⟨q, fun N ↦ le_max_left _ _, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]; intro B
    let K₀ : ℕ := Nat.ceil (max B 1)
    have hK₀_ge1 : (1 : ℝ) ≤ K₀ := (le_max_right B 1).trans (Nat.le_ceil _)
    have hB_le_K₀ : B ≤ K₀ := (le_max_left B 1).trans (Nat.le_ceil _)
    let η : ℝ := (K₀ : ℝ) ^ (-(2 * (1 + δ)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((tendsto_order.mp ha_tendsto).2 η
      (Real.rpow_pos_of_pos (by positivity) _)).and (eventually_ge_atTop K₀))
    refine ⟨N₀, fun N hN ↦ hB_le_K₀.trans (Nat.cast_le.mpr ?_)⟩
    obtain ⟨ha_lt, hKN⟩ := hN₀ N hN
    refine le_trans ?_ (le_max_right _ _)
    split_ifs with ha0
    · omega
    · refine le_min (by omega) (Nat.le_floor ?_)
      have ha_pos : 0 < a N := lt_of_le_of_ne (ha_nn N) (Ne.symm ha0)
      have hrpow := Real.rpow_le_rpow_of_nonpos ha_pos ha_lt.le (by linarith : -α ≤ 0)
      have hη_pow : η ^ (-α) = (K₀ : ℝ) := by
        dsimp only [η, α]; rw [← Real.rpow_mul (by positivity)]
        rw [show -(2 * (1 + δ)) * -(1 / (2 * (1 + δ))) = 1 by field_simp, Real.rpow_one]
      rwa [hη_pow] at hrpow
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ha_tendsto.sqrt.const_mul ((M + 2 : ℝ) ^ (1 + δ)))
      (Eventually.of_forall fun N ↦ mul_nonneg (by positivity) (ha_nn N)) ?_
    filter_upwards [(tendsto_order.mp ha_tendsto).2 1 zero_lt_one] with N ha_lt1
    by_cases ha0 : a N = 0
    · simp [ha0]
    · have ha_pos : 0 < a N := lt_of_le_of_ne (ha_nn N) (Ne.symm ha0)
      have h1_le_pow : (1 : ℝ) ≤ (a N) ^ (-α) := by
        simpa using Real.rpow_le_rpow_of_nonpos ha_pos ha_lt1.le (by linarith : -α ≤ 0)
      have hq_le : (q N : ℝ) ≤ (M + 2 : ℝ) * (a N) ^ (-α) := by
        have hfl := Nat.floor_le (Real.rpow_nonneg ha_pos.le (-α))
        have hq_r : (q N : ℝ) ≤ (M + 1 : ℝ) + (a N) ^ (-α) := by
          exact_mod_cast (Nat.cast_le (α := ℝ).mpr (by
            dsimp only [q]; simp only [ha0, ↓reduceIte]
            exact max_le (Nat.le_add_right _ _)
              ((min_le_right _ _).trans (Nat.le_add_left _ _)) :
            q N ≤ (M + 1) + Nat.floor ((a N) ^ (-α)))).trans (by push_cast; linarith)
        linarith [mul_le_mul_of_nonneg_left h1_le_pow (by positivity : (0 : ℝ) ≤ M + 1)]
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le
        (by linarith)) ha_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha_pos.le _),
        ← Real.rpow_mul ha_pos.le, mul_assoc]
      congr 1; conv_lhs => rhs; rw [← Real.rpow_one (a N)]
      rw [← Real.rpow_add ha_pos, Real.sqrt_eq_rpow,
        show (-α) * (1 + δ) + 1 = 1 / 2 by dsimp only [α]; field_simp; ring]

private lemma var_block_tendsto_of_mDependent {v : ℝ} {Sfull V err : ℕ → ℝ}
    (hvar : Tendsto Sfull atTop (𝓝 v)) (herr : Tendsto err atTop (𝓝 0))
    (hbound : ∀ N, |Sfull N - V N| ≤ err N + 2 * Real.sqrt (Sfull N * err N)) :
    Tendsto V atTop (𝓝 v) := by
  have hdiff_zero : Tendsto (fun N ↦ Sfull N - V N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Real.sqrt_zero, add_zero] using
        herr.add (((hvar.mul herr).sqrt).const_mul 2))
      (fun _ ↦ norm_nonneg _) fun N ↦ (Real.norm_eq_abs _).symm ▸ hbound N
  rw [show V = fun N ↦ Sfull N - (Sfull N - V N) from funext fun _ ↦ (sub_sub_cancel _ _).symm]
  simpa only [sub_zero] using hvar.sub hdiff_zero

private lemma charFun_sum_mDependent_tendsto {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {M : ℕ} {y : (N : ℕ) → ℕ → Ω N → ℝ} {v : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hind : ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ y N a ω) (fun ω (b : Icc t N) ↦ y N b ω) (P N))
    (hy_rpow : ∀ N, ∀ t ∈ Finset.Icc 1 N, MemLp (y N t) (ENNReal.ofReal (2 + δ)) (P N))
    (hmean : ∀ N, ∀ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ∂P N = 0)
    (h2_bound : ∃ C₂ : ℝ, ∀ᶠ N in atTop, ∑ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ^ 2 ∂P N ≤ C₂)
    (hmom_tendsto : Tendsto
      (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ ω, |y N t ω| ^ (2 + δ) ∂P N) atTop (𝓝 0))
    (hvar : Tendsto (fun N ↦ ∫ ω, (∑ t ∈ Finset.Icc 1 N, y N t ω) ^ 2 ∂P N) atTop (𝓝 (v : ℝ)))
    (t : ℝ) :
    Tendsto (fun N ↦ charFun ((P N).map (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y N i ω)) t)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  have hLp2 (N : ℕ) : ∀ t ∈ Finset.Icc 1 N, MemLp (y N t) 2 (P N) := fun t ht ↦
    (hy_rpow N t ht).mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨q, hq_ge, hq_tendsto, hq_pow_a⟩ := exists_adaptive_block_size (M := M) hδ
    (fun N ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hmom_tendsto
  have h_exist (N : ℕ) : ∃ s < q N, ∃ K : ℕ, N + s < K * q N ∧
      (∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ (i + s) % q N < M + 1),
        ∫ ω, y N i ω ^ 2 ∂P N) ≤
        ((M + 1 : ℝ) / (q N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, ∫ ω, y N i ω ^ 2 ∂P N :=
    exists_good_block_decomp_of_mDependent (y N) (hq_ge N)
  choose s _ K hK_lt hG_bound using h_exist
  let B : ℕ → ℕ → Finset ℕ := fun N r ↦
    (Finset.Icc 1 N).filter fun i ↦ r * q N + M + 1 ≤ i + s N ∧ i + s N < (r + 1) * q N
  let U : (N : ℕ) → ℕ → Ω N → ℝ := fun N r ω ↦ ∑ i ∈ B N r, y N i ω
  let V : ℕ → ℝ := fun N ↦ ∑ r ∈ Finset.range (K N), ∫ ω, U N r ω ^ 2 ∂P N
  let R_sum : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.Icc 1 N, ∫ ω, y N i ω ^ 2 ∂P N
  obtain ⟨C₂, hR_sum_bdd⟩ := h2_bound
  have hR_bound_tendsto :
      Tendsto (fun N ↦ (((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q N : ℝ))) * R_sum N)
        atTop (𝓝 0) := by
    let C₂' : ℝ := max C₂ 0
    have hq_inv : Tendsto (fun N ↦ (q N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hq_tendsto
    have hpref : Tendsto (fun N ↦ (((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q N : ℝ))) * C₂')
        atTop (𝓝 0) := by
      rw [show (fun N ↦ (((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) / (q N : ℝ))) * C₂') =
          fun N ↦ ((2 * M + 1 : ℕ) : ℝ) * ((M + 1 : ℝ) * (q N : ℝ)⁻¹) * C₂' from
        funext fun N ↦ by simp [div_eq_mul_inv]]
      simpa only [mul_zero, zero_mul] using
        ((hq_inv.const_mul (M + 1 : ℝ)).const_mul ((2 * M + 1 : ℕ) : ℝ)).mul_const C₂'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpref
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) ?_
    filter_upwards [hR_sum_bdd] with N hRN
    exact mul_le_mul_of_nonneg_left (hRN.trans (le_max_left C₂ 0)) (by positivity)
  have hV_tendsto : Tendsto V atTop (𝓝 (v : ℝ)) :=
    var_block_tendsto_of_mDependent hvar hR_bound_tendsto fun N ↦
      var_full_sub_block_sum_le (hind N) (hLp2 N) (hmean N) (hq_ge N) (hK_lt N) (hG_bound N)
  have hU_lind : IsLindebergArray (fun N r ω ↦ U N r ω) K P :=
    isLindebergArray_of_lyapunov hδ
      (fun N r _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦
        (hLp2 N i (Finset.filter_subset _ _ hi)).aestronglyMeasurable)
      (fun N r _ ↦ integrable_abs_rpow_of_memLp (by linarith)
        (memLp_finset_sum_loc fun i hi ↦ hy_rpow N i (Finset.filter_subset _ _ hi)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_pow_a
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall fun N ↦ block_rpow_sum_le_of_mDependent hδ (hy_rpow N)))
  have hdiff_zero : Tendsto (fun N ↦
      charFun ((P N).map (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, y N i ω)) t -
        Complex.exp (-(t ^ 2 * V N / 2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro η hη
    let C₀ : ℝ := |t| ^ 3 * ((v : ℝ) + 1) / 6
    let ε : ℝ := η / (5 * (C₀ + 1))
    have hε : 0 < ε := by positivity
    filter_upwards [(tendsto_order.mp hV_tendsto).2 ((v : ℝ) + 1) (by linarith),
      (tendsto_order.mp (by simpa using hR_bound_tendsto.sqrt.const_mul |t| :
        Tendsto (fun N ↦ |t| * Real.sqrt ((((2 * M + 1 : ℕ) : ℝ) *
          ((M + 1 : ℝ) / (q N : ℝ))) * R_sum N)) atTop (𝓝 0))).2 (η / 4) (by positivity),
      (tendsto_order.mp (by simpa using (hU_lind.tendsto_sum_setIntegral hε).const_mul (t ^ 2) :
        Tendsto (fun N ↦ t ^ 2 * ∑ r ∈ Finset.range (K N),
          ∫ ω in {ω | ε < |U N r ω|}, U N r ω ^ 2 ∂P N) atTop (𝓝 0))).2 (η / 4) (by positivity),
      (tendsto_order.mp (by simpa [div_eq_mul_inv] using
        (((hU_lind.tendsto_sum_sq_integral_sq hV_tendsto).const_mul (t ^ 4)).mul_const (8 : ℝ)⁻¹) :
        Tendsto (fun N ↦ t ^ 4 * (∑ r ∈ Finset.range (K N),
          (∫ ω, U N r ω ^ 2 ∂P N) ^ 2) / 8) atTop (𝓝 0))).2 (η / 4) (by positivity)]
      with N hNV hNcf hNL hNS
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h_est := norm_charFun_sum_mDependent_sub_exp_le (hind N) (hLp2 N) (hmean N)
      (hq_ge N) (hK_lt N) (hG_bound N) hε t
    have hle1 : |t| ^ 3 * ε * V N / 6 ≤ ε * C₀ := by
      have := mul_le_mul_of_nonneg_left hNV.le (show 0 ≤ |t| ^ 3 * ε by positivity)
      dsimp only [C₀]; linarith
    have hle2 : ε * C₀ ≤ η / 5 := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hexp_tendsto : Tendsto (fun N ↦ Complex.exp (-(t ^ 2 * V N / 2))) atTop
      (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
    have h1 := ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-(t ^ 2 * (x : ℂ) / 2))).tendsto (v : ℝ)).comp hV_tendsto
    rwa [show -(t ^ 2 * ((v : ℝ) : ℂ) / 2) = -((v : ℝ) : ℂ) * t ^ 2 / 2 by ring] at h1
  simpa using hdiff_zero.add hexp_tendsto

/-- **Orey's $M$-dependent scalar triangular-array central limit theorem**: if for each sample size
`N`, `(y N t)_{1 ≤ t ≤ N}` is centered, `$M$-dependent` under `P N`, has uniformly bounded sum of
second moments (`limsup_{N→∞} ∑_{t=1}^N ∫ (y N t)^2 < ∞`) and vanishing `(2 + δ)`-moment sum
(`∑_{t=1}^N ∫ |y N t|^(2+δ) → 0`) for some `δ > 0`, and its row-sum variance converges to
`v : ℝ≥0`, then `∑ t ∈ Finset.Icc 1 N, y N t ω` converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_sum_mDependent_real {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {M : ℕ} {y : (N : ℕ) → ℕ → Ω N → ℝ} {v : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ)
    (hind : ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ y N a ω) (fun ω (b : Icc t N) ↦ y N b ω) (P N))
    (hy_rpow : ∀ N, ∀ t ∈ Finset.Icc 1 N, MemLp (y N t) (ENNReal.ofReal (2 + δ)) (P N))
    (hmean : ∀ N, ∀ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ∂P N = 0)
    (h2_bound : ∃ C₂ : ℝ, ∀ᶠ N in atTop, ∑ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ^ 2 ∂P N ≤ C₂)
    (hmom_tendsto : Tendsto
      (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ ω, |y N t ω| ^ (2 + δ) ∂P N) atTop (𝓝 0))
    (hvar : Tendsto (fun N ↦ ∫ ω, (∑ t ∈ Finset.Icc 1 N, y N t ω) ^ 2 ∂P N) atTop (𝓝 (v : ℝ)))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun N ω ↦ ∑ t ∈ Finset.Icc 1 N, y N t ω) atTop Z P P' := by
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ Finset.aemeasurable_fun_sum _ fun t ht ↦
      ((hy_rpow N t ht).mono_exponent h2_le).aemeasurable)
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq, charFun_gaussianReal, show Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
    (v : ℂ) * (t : ℂ) ^ 2 / 2) = Complex.exp (-(v : ℝ) * t ^ 2 / 2) by simp [neg_div]]
  exact charFun_sum_mDependent_tendsto hδ hind hy_rpow hmean h2_bound hmom_tendsto hvar t

/-- **Orey's $M$-dependent multivariate triangular-array central limit theorem**: if for each
sample size `N`, `(x N t)_{1 ≤ t ≤ N}` in `EuclideanSpace ℝ ι` is centered, `$M$-dependent` under
`P N`, has uniformly bounded sum of squared norms (`limsup_{N→∞} ∑_{t=1}^N ∫ ‖x N t‖^2 < ∞`)
and vanishing `(2 + δ)`-moment sum (`∑_{t=1}^N ∫ ‖x N t‖^(2+δ) → 0`) for some `δ > 0`, and the
covariance matrix of `∑ t ∈ Finset.Icc 1 N, x N t` converges entrywise to `S : Matrix ι ι ℝ`
(`S.PosSemidef`), then `∑ t ∈ Finset.Icc 1 N, x N t` converges in distribution to
`multivariateGaussian 0 S`. -/
theorem tendstoInDistribution_sum_mDependent_multivariateGaussian {ι Ω' : Type*}
    [Fintype ι] [DecidableEq ι] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι} {M : ℕ}
    {x : (N : ℕ) → ℕ → Ω N → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {δ : ℝ}
    (hS : S.PosSemidef) (hδ : 0 < δ)
    (hind : ∀ N s t : ℕ, 1 ≤ s → s < t → t ≤ N → M < t - s →
      IndepFun (fun ω (a : Icc 1 s) ↦ x N a ω) (fun ω (b : Icc t N) ↦ x N b ω) (P N))
    (hx_rpow : ∀ N, ∀ t ∈ Finset.Icc 1 N, MemLp (x N t) (ENNReal.ofReal (2 + δ)) (P N))
    (hmean : ∀ N, ∀ t ∈ Finset.Icc 1 N, ∫ ω, x N t ω ∂P N = 0)
    (h2_bound : ∃ C₂ : ℝ, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖x N t ω‖ ^ 2 ∂P N ≤ C₂)
    (hmom_tendsto : Tendsto
      (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖x N t ω‖ ^ (2 + δ) ∂P N) atTop (𝓝 0))
    (hcov : ∀ a b : ι, Tendsto (fun N ↦ ∫ ω,
        (∑ t ∈ Finset.Icc 1 N, x N t ω) a * (∑ t ∈ Finset.Icc 1 N, x N t ω) b ∂P N)
      atTop (𝓝 (S a b)))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun N ω ↦ ∑ t ∈ Finset.Icc 1 N, x N t ω) atTop Z P P' := by
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hLp2 (N : ℕ) : ∀ t ∈ Finset.Icc 1 N, MemLp (x N t) 2 (P N) := fun t ht ↦
    (hx_rpow N t ht).mono_exponent h2_le
  have hS_meas (N : ℕ) : AEMeasurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 N, x N t ω) (P N) :=
    Finset.aemeasurable_fun_sum _ fun t ht ↦ (hLp2 N t ht).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS hS_meas hZ]
  intro u
  let y : (N : ℕ) → ℕ → Ω N → ℝ := fun N t ω ↦ ⟪x N t ω, u⟫
  have hy_ind (N s t : ℕ) (hs : 1 ≤ s) (hst : s < t) (ht : t ≤ N) (hgap : M < t - s) :
      IndepFun (fun ω (a : Icc 1 s) ↦ y N a ω) (fun ω (b : Icc t N) ↦ y N b ω) (P N) :=
    (hind N s t hs hst ht hgap).comp
      (Measurable.of_eval fun a ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_pi_apply a))
      (Measurable.of_eval fun b ↦ (continuous_id.inner continuous_const).measurable.comp
        (measurable_pi_apply b))
  have hy_rpow (N : ℕ) : ∀ t ∈ Finset.Icc 1 N, MemLp (y N t) (ENNReal.ofReal (2 + δ)) (P N) := by
    intro t ht
    rw [show y N t = ⇑(innerSL ℝ u) ∘ x N t from funext fun ω ↦ real_inner_comm u (x N t ω)]
    exact (innerSL ℝ u).comp_memLp' (hx_rpow N t ht)
  have hy_mean (N : ℕ) : ∀ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ∂P N = 0 := fun t ht ↦ by
    rw [show y N t = fun ω ↦ (innerSL ℝ u) (x N t ω) from
        funext fun ω ↦ real_inner_comm u (x N t ω),
      (innerSL ℝ u).integral_comp_comm ((hLp2 N t ht).integrable one_le_two),
      hmean N t ht, map_zero]
  have hy_2_bound : ∃ C₂' : ℝ, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, y N t ω ^ 2 ∂P N ≤ C₂' := by
    obtain ⟨C₂, hC₂⟩ := h2_bound; refine ⟨‖u‖ ^ 2 * C₂, ?_⟩
    filter_upwards [hC₂] with N hN
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hN (sq_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono (((hy_rpow N t ht).mono_exponent h2_le).integrable_sq)
      ((hLp2 N t ht).norm.integrable_sq.const_mul _) fun ω ↦ ?_
    have hcs := abs_real_inner_le_norm (x N t ω) u
    have hsq : y N t ω ^ 2 ≤ (‖x N t ω‖ * ‖u‖) ^ 2 := by
      dsimp only [y]; rw [← sq_abs ⟪x N t ω, u⟫]; gcongr
    linarith [show (‖x N t ω‖ * ‖u‖) ^ 2 = ‖u‖ ^ 2 * ‖x N t ω‖ ^ 2 by ring]
  have hy_mom :
      Tendsto (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ ω, |y N t ω| ^ (2 + δ) ∂P N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hmom_tendsto.const_mul (‖u‖ ^ (2 + δ)))
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun N ↦ ?_
    have h2δ_pos : 0 < 2 + δ := by linarith
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hm := (hx_rpow N t ht).norm_rpow (ENNReal.ofReal_pos.mpr h2δ_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal h2δ_pos.le] at hm
    rw [← integral_const_mul]
    refine integral_mono (integrable_abs_rpow_of_memLp h2δ_pos (hy_rpow N t ht))
      ((memLp_one_iff_integrable.mp hm).const_mul _) fun ω ↦ ?_
    dsimp only [y]; rw [← Real.mul_rpow (norm_nonneg u) (norm_nonneg (x N t ω)), mul_comm ‖u‖]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm (x N t ω) u) h2δ_pos.le
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) (hS.dotProduct_mulVec_nonneg u.ofLp)
  have hvar_u : Tendsto (fun N ↦ ∫ ω, (∑ t ∈ Finset.Icc 1 N, y N t ω) ^ 2 ∂P N)
      atTop (𝓝 (vu : ℝ)) := by
    have hSum_eq (N : ℕ) :
        ∫ ω, (∑ t ∈ Finset.Icc 1 N, y N t ω) ^ 2 ∂P N =
          ∑ a : ι, ∑ b : ι, u a * u b *
            ∫ ω, (∑ t ∈ Finset.Icc 1 N, x N t ω) a * (∑ t ∈ Finset.Icc 1 N, x N t ω) b ∂P N := by
      let S_N : Ω N → EuclideanSpace ℝ ι := fun ω ↦ ∑ t ∈ Finset.Icc 1 N, x N t ω
      have hS_Lp : MemLp S_N 2 (P N) := memLp_finset_sum_loc (hLp2 N)
      have hint_ab (a b : ι) : Integrable (fun ω ↦ u a * u b * (S_N ω a * S_N ω b)) (P N) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hS_Lp).integrable_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hS_Lp)).const_mul _
      simp_rw [show ∀ ω : Ω N, (∑ t ∈ Finset.Icc 1 N, y N t ω) ^ 2 =
          ∑ a : ι, ∑ b : ι, u a * u b * (S_N ω a * S_N ω b) from fun ω ↦ by
        rw [show ∑ t ∈ Finset.Icc 1 N, y N t ω = ⟪S_N ω, u⟫ by dsimp only [y, S_N]; rw [sum_inner]]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
      exact Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum Finset.univ fun b _ ↦
        hint_ab a b).trans (Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _)
    simp_rw [hSum_eq]
    rw [show (vu : ℝ) = ∑ a : ι, ∑ b : ι, u a * u b * S a b by
      change u.ofLp ⬝ᵥ S.mulVec u.ofLp = _; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
      (hcov a b).const_mul (u a * u b)
  simpa only [inner_zero_left, y, sum_inner] using
    tendstoInDistribution_sum_mDependent_real hδ hy_ind hy_rpow hy_mean hy_2_bound hy_mom
      hvar_u (HasLaw.id (μ := gaussianReal 0 vu))

end MDependentCLT

end Papers.arxiv_2112_10319.FIRLeastSquares
