module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Statistical Learning and Ergodic Assumptions (`arXiv:2107.06658`)

Core statistical-learning definitions and dynamical-system assumptions for Matthew E. Levine and
Andrew M. Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

1. **Statistical learning losses, linear hypothesis classes, and normal-equation matrices**
   (Sections 3–5.2): population loss `L_μ(m, m†)`, empirical trajectory loss `I_T(m)`, excess
   risk `R_T`, generalization error `G_T`, linear hypothesis class `m(x; θ) = ∑ ℓ, θ_ℓ f_ℓ(x)`,
   population and empirical Gram matrices and right-hand sides `A_∞, b_∞, A_T, b_T`, and
   exact-minimizer quantities `R_T^+`, `G_T^+`.
2. **Ergodic CLT / LIL and hypothesis-class assumptions** (Section 5.2, Assumptions `A1` and `A2`):
   `IsErgodicFlowCLTLIL` (`asp:1`, backed by `MeasureTheory.IsErgodicSemiflow`) and
   `IsHolderInvertibleBasis` (`asp:2`, with `m† ∈ C¹`).

All declarations live in `namespace Papers.arxiv_2107_06658` using canonical Euclidean spaces
`EuclideanSpace ℝ (Fin d)` and standard `Mathlib`/`PaperLib` types.

## Main declarations

* `Papers.arxiv_2107_06658.linearModel`,
  `Papers.arxiv_2107_06658.linearHypothesisClass`: linear-in-parameters hypothesis class.
* `Papers.arxiv_2107_06658.populationLoss`, `Papers.arxiv_2107_06658.empiricalLoss`,
  `Papers.arxiv_2107_06658.excessRisk`, `Papers.arxiv_2107_06658.generalizationError`:
  population risk, empirical trajectory risk, excess risk `R_T`, and generalization error `G_T`.
* `Papers.arxiv_2107_06658.popGram`, `Papers.arxiv_2107_06658.popRhs`,
  `Papers.arxiv_2107_06658.empGram`, `Papers.arxiv_2107_06658.empRhs`,
  `Papers.arxiv_2107_06658.thetaInf`, `Papers.arxiv_2107_06658.thetaT`,
  `Papers.arxiv_2107_06658.auxExcessVec`, `Papers.arxiv_2107_06658.auxGenErr`:
  normal-equation matrices, minimizers, and auxiliary error quantities `R_T^+`, `G_T^+`.
* `Papers.arxiv_2107_06658.timeAvg`, `Papers.arxiv_2107_06658.centeredTimeAvg`:
  Birkhoff trajectory averages.
* `Papers.arxiv_2107_06658.IsHolderContinuous`,
  `Papers.arxiv_2107_06658.IsErgodicFlowCLTLIL`,
  `Papers.arxiv_2107_06658.IsHolderInvertibleBasis`: Hölder observables and Assumptions
  `asp:1`, `asp:2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 3 (`\label{eq:lossc}`, `\label{eq:RT}`, `\label{eq:GT}`): `populationLoss`,
  `empiricalLoss`, `excessRisk`, `generalizationError`.
* Section 5.2 (`\label{eq:hc2}`, `\label{asp:1}`, `\label{eq:ts}`, `\label{eq:tst}`,
  `\label{asp:2}`): `linearModel`, `linearHypothesisClass`, `IsErgodicFlowCLTLIL`,
  `popGram`, `popRhs`, `empGram`, `empRhs`, `thetaInf`, `thetaT`, `IsHolderInvertibleBasis`,
  `auxExcessVec`, `auxGenErr`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

/-! ### 1. Linear Hypothesis Class and Statistical Learning Losses (Sections 3 & 5.2) -/

section StatisticalLearning

variable {d p : ℕ}

/-- Linear-in-parameters model `m(x; θ) = ∑ ℓ, θ_ℓ • f_ℓ(x)` from equation `\label{eq:hc2}`. -/
def linearModel (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ ℓ : Fin p, θ.ofLp ℓ • f ℓ x

/-- Definitional unfolding of `linearModel`. -/
theorem linearModel_def (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel f θ x = ∑ ℓ : Fin p, θ.ofLp ℓ • f ℓ x := by rfl

@[simp, grind =]
theorem linearModel_zero (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    linearModel f 0 x = 0 := by
  simp [linearModel_def]

@[simp, grind =]
theorem linearModel_add (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel f (θ₁ + θ₂) x = linearModel f θ₁ x + linearModel f θ₂ x := by
  simp [linearModel_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem linearModel_sub (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel f (θ₁ - θ₂) x = linearModel f θ₁ x - linearModel f θ₂ x := by
  simp [linearModel_def, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem linearModel_smul (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    linearModel f (c • θ) x = c • linearModel f θ x := by
  simp [linearModel_def, mul_smul, Finset.smul_sum]

/-- The linear hypothesis class `ℳ = {m | ∃ θ ∈ ℝ^p, m = linearModel f θ}` (`\label{eq:hc2}`). -/
def linearHypothesisClass (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {m | ∃ θ : EuclideanSpace ℝ (Fin p), m = linearModel f θ}

/-- Definitional unfolding of `linearHypothesisClass`. -/
theorem mem_linearHypothesisClass_iff
    {f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    m ∈ linearHypothesisClass f ↔ ∃ θ : EuclideanSpace ℝ (Fin p), m = linearModel f θ :=
  Iff.rfl

/-- Population `L²(μ)` loss `ℒ_μ(m, m†) = ∫ ‖m(x) - m†(x)‖² dμ(x)` (Section 3). -/
def populationLoss (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ‖m x - mDag x‖ ^ 2 ∂μ

/-- Definitional unfolding of `populationLoss`. -/
theorem populationLoss_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    populationLoss μ m mDag = ∫ x, ‖m x - mDag x‖ ^ 2 ∂μ :=
  rfl

@[simp, grind =]
theorem populationLoss_self (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    populationLoss μ m m = 0 := by
  simp [populationLoss_def]

/-- Empirical trajectory loss `ℐ_T(m) = T⁻¹ ∫₀ᵀ ‖m(x(t)) - m†(x(t))‖² dt` over `[0, T]`
(Section 3, `\label{eq:lossc}`). -/
def empiricalLoss (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (m mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ‖m (traj t) - mDag (traj t)‖ ^ 2

/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (m mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss traj T m mDag = T⁻¹ * ∫ t in (0 : ℝ)..T, ‖m (traj t) - mDag (traj t)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem empiricalLoss_self (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss traj T m m = 0 := by
  simp [empiricalLoss_def]

/-- Excess risk `R_T = ℒ_μ(m_T*, m†) - ℒ_μ(m_∞*, m†)` (`\label{eq:RT}`). -/
def excessRisk (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (mT mInf mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  populationLoss μ mT mDag - populationLoss μ mInf mDag

/-- Definitional unfolding of `excessRisk`. -/
theorem excessRisk_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (mT mInf mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    excessRisk μ mT mInf mDag = populationLoss μ mT mDag - populationLoss μ mInf mDag :=
  rfl

/-- Generalization error `G_T = ℐ_T(m_T*) - ℒ_μ(m_T*, m†)` (`\label{eq:GT}`). -/
def generalizationError (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (mT mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalLoss traj T mT mDag - populationLoss μ mT mDag

/-- Definitional unfolding of `generalizationError`. -/
theorem generalizationError_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (mT mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    generalizationError μ traj T mT mDag =
      empiricalLoss traj T mT mDag - populationLoss μ mT mDag :=
  rfl

/-- Population Gram matrix `(A_∞)_{i j} = ∫ ⟪f_i(x), f_j(x)⟫ dμ(x)` (Section 5.2). -/
def popGram (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ x, ⟪f i x, f j x⟫_ℝ ∂μ

/-- Definitional unfolding of `popGram`. -/
theorem popGram_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    popGram μ f = Matrix.of fun i j ↦ ∫ x, ⟪f i x, f j x⟫_ℝ ∂μ :=
  rfl

@[simp, grind =]
theorem popGram_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin p) :
    popGram μ f i j = ∫ x, ⟪f i x, f j x⟫_ℝ ∂μ :=
  rfl

/-- Population right-hand side `(b_∞)_j = ∫ ⟪m†(x), f_j(x)⟫ dμ(x)` (Section 5.2). -/
def popRhs (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ ∫ x, ⟪mDag x, f j x⟫_ℝ ∂μ

/-- Definitional unfolding of `popRhs`. -/
theorem popRhs_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    popRhs μ f mDag = WithLp.toLp 2 fun j ↦ ∫ x, ⟪mDag x, f j x⟫_ℝ ∂μ :=
  rfl

@[simp, grind =]
theorem popRhs_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    (popRhs μ f mDag).ofLp j = ∫ x, ⟪mDag x, f j x⟫_ℝ ∂μ :=
  rfl

/-- Empirical Gram matrix `(A_T)_{i j} = T⁻¹ ∫₀ᵀ ⟪f_i(x(t)), f_j(x(t))⟫ dt` (Section 5.2). -/
def empGram (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪f i (traj t), f j (traj t)⟫_ℝ

/-- Definitional unfolding of `empGram`. -/
theorem empGram_def (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    empGram f traj T =
      Matrix.of fun i j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪f i (traj t), f j (traj t)⟫_ℝ :=
  rfl

@[simp, grind =]
theorem empGram_apply (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (i j : Fin p) :
    empGram f traj T i j = T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪f i (traj t), f j (traj t)⟫_ℝ :=
  rfl

/-- Empirical right-hand side `(b_T)_j = T⁻¹ ∫₀ᵀ ⟪m†(x(t)), f_j(x(t))⟫ dt` (Section 5.2). -/
def empRhs (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪mDag (traj t), f j (traj t)⟫_ℝ

/-- Definitional unfolding of `empRhs`. -/
theorem empRhs_def (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    empRhs f mDag traj T =
      WithLp.toLp 2 fun j ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪mDag (traj t), f j (traj t)⟫_ℝ :=
  rfl

@[simp, grind =]
theorem empRhs_apply (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (j : Fin p) :
    (empRhs f mDag traj T).ofLp j =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ⟪mDag (traj t), f j (traj t)⟫_ℝ :=
  rfl

/-- Population normal-equation solution `θ_∞* = A_∞⁻¹ b_∞` (`\label{eq:ts}`). -/
def thetaInf (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin p) :=
  (popGram μ f)⁻¹.toEuclideanLin (popRhs μ f mDag)

/-- Definitional unfolding of `thetaInf`. -/
theorem thetaInf_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    thetaInf μ f mDag = (popGram μ f)⁻¹.toEuclideanLin (popRhs μ f mDag) :=
  rfl

/-- Empirical normal-equation solution `θ_T* = A_T⁻¹ b_T` (`\label{eq:tst}`). -/
def thetaT (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  (empGram f traj T)⁻¹.toEuclideanLin (empRhs f mDag traj T)

/-- Definitional unfolding of `thetaT`. -/
theorem thetaT_def (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    thetaT f mDag traj T = (empGram f traj T)⁻¹.toEuclideanLin (empRhs f mDag traj T) :=
  rfl

/-- Auxiliary excess-risk vector `R_T^+ = (‖θ_T*‖ + ‖θ_∞*‖ + 1) • (θ_T* - θ_∞*)`
(Section 8.1 / Appendix, preceding `\label{lem:2}`). -/
def auxExcessVec (θT θInf : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (‖θT‖ + ‖θInf‖ + 1) • (θT - θInf)

/-- Definitional unfolding of `auxExcessVec`. -/
theorem auxExcessVec_def (θT θInf : EuclideanSpace ℝ (Fin p)) :
    auxExcessVec θT θInf = (‖θT‖ + ‖θInf‖ + 1) • (θT - θInf) :=
  rfl

/-- Auxiliary generalization-error scalar `G_T^+ = ℐ_T(m_∞*) - ℒ_μ(m_∞*, m†)`
(Section 8.1 / Appendix, preceding `\label{lem:2}`). -/
def auxGenErr (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (mInf mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalLoss traj T mInf mDag - populationLoss μ mInf mDag

/-- Definitional unfolding of `auxGenErr`. -/
theorem auxGenErr_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (mInf mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    auxGenErr μ traj T mInf mDag = empiricalLoss traj T mInf mDag - populationLoss μ mInf mDag :=
  rfl

/-- Time average `T⁻¹ ∫₀ᵀ φ(x(t)) dt` of a scalar observable `φ` along a trajectory `x`. -/
def timeAvg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, φ (traj t)

/-- Definitional unfolding of `timeAvg`. -/
theorem timeAvg_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) :
    timeAvg φ traj T = T⁻¹ * ∫ t in (0 : ℝ)..T, φ (traj t) :=
  rfl

/-- Centered Birkhoff time average `T⁻¹ ∫₀ᵀ φ(Φ_t(x₀)) dt - ∫ φ dμ`. -/
def centeredTimeAvg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeAvg φ (fun t ↦ Φ t x₀) T - ∫ x, φ x ∂μ

/-- Definitional unfolding of `centeredTimeAvg`. -/
theorem centeredTimeAvg_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Φ : Flow ℝ (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    centeredTimeAvg μ Φ φ T x₀ = timeAvg φ (fun t ↦ Φ t x₀) T - ∫ x, φ x ∂μ :=
  rfl

/-- A scalar observable `φ : ℝ^d → ℝ` is globally Hölder continuous on `ℝ^d` with some exponent
`0 < α ≤ 1` and Hölder constant `H`. -/
def IsHolderContinuous {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F] (φ : E → F) :
    Prop :=
  ∃ (H α : ℝ≥0), 0 < (α : ℝ) ∧ (α : ℝ) ≤ 1 ∧ HolderWith H α φ

/-- Definitional unfolding of `IsHolderContinuous`. -/
theorem isHolderContinuous_def {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {φ : E → F} :
    IsHolderContinuous φ ↔ ∃ (H α : ℝ≥0), 0 < (α : ℝ) ∧ (α : ℝ) ≤ 1 ∧ HolderWith H α φ :=
  Iff.rfl

/-- **Assumption A1 (`\label{asp:1}`)**: the continuous-time dynamical system with flow `Φ`
possesses a compact forward-invariant attractor `𝒜` supporting an invariant Borel probability
measure `μ` (`μ(𝒜ᶜ) = 0`), is ergodic with respect to `μ` (`MeasureTheory.IsErgodicSemiflow`), and
satisfies a Central Limit Theorem and Law of the Iterated Logarithm for all Hölder continuous
observables `φ : ℝ^d → ℝ` with respect to `x(0) ~ μ`.

Note on LIL: the paper states `\limsup_{T → ∞} (T / log log T)^{1/2} (T⁻¹ ∫₀ᵀ φ(x(t)) dt - ∫ φ dμ)
= σ` a.s. (and uses it symmetrically for both `+φ` and `-φ`, since if `φ` is Hölder so is `-φ`,
giving `|...|` bounded by `σ` in limsup). Recording the stated limsup equality for all Hölder `φ`
automatically yields the two-sided absolute-value limsup bound via `φ` and `-φ`. -/
class IsErgodicFlowCLTLIL (Φ : Flow ℝ (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- `μ` is a Borel probability measure on `ℝ^d`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The attractor `𝒜` is compact. -/
  isCompact_attractor : IsCompact 𝒜
  /-- The attractor `𝒜` is forward-invariant under the flow `Φ`. -/
  invariant_attractor : ∀ x ∈ 𝒜, ∀ t ≥ (0 : ℝ), Φ t x ∈ 𝒜
  /-- The invariant measure `μ` is supported on `𝒜` (`μ(𝒜ᶜ) = 0`). -/
  measure_compl_attractor : μ 𝒜ᶜ = 0
  /-- `μ` is invariant under the flow `Φ` for `t ≥ 0`. -/
  measurePreserving : ∀ t ≥ (0 : ℝ), MeasurePreserving (Φ t) μ μ
  /-- The semiflow `(t, x) ↦ Φ t x` is ergodic with respect to `μ`. -/
  isErgodicSemiflow : MeasureTheory.IsErgodicSemiflow (fun t x ↦ Φ t x) μ
  /-- Functional Central Limit Theorem and Law of the Iterated Logarithm for every Hölder
  observable `φ : ℝ^d → ℝ`: there exists `σ ≥ 0` such that
  `√T (T⁻¹ ∫₀ᵀ φ(Φ_t(x₀)) dt - ∫ φ dμ) ⇒ N(0, σ²)` along `atTop` (`T → ∞`) and, for `μ`-a.e. `x₀`,
  the LIL-rescaled trajectory average is bounded above at infinity (`IsBoundedUnder`) with
  `limsup_{T → ∞} √(T / log (log T)) (T⁻¹ ∫₀ᵀ φ(Φ_t(x₀)) dt - ∫ φ dμ) = σ`. -/
  exists_clt_lil : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsHolderContinuous φ →
    ∃ σ : ℝ≥0,
      TendstoInDistribution
        (fun (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) ↦
          Real.sqrt T * centeredTimeAvg μ Φ φ T x₀)
        atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (σ ^ 2)) ∧
      ∀ᵐ x₀ ∂μ,
        IsBoundedUnder (· ≤ ·) atTop
          (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
            centeredTimeAvg μ Φ φ T x₀) ∧
        limsup (fun T : ℝ ↦ Real.sqrt (T / Real.log (Real.log T)) *
          centeredTimeAvg μ Φ φ T x₀) atTop = (σ : ℝ)

/-- **Assumption A2 (`\label{asp:2}`)**: the dictionary vector fields `{f_ℓ}_{ℓ=1}^p` are Hölder
continuous on `ℝ^d`, the true model error `m†` is `C¹` on `ℝ^d` (Section 5.2), and the population
Gram matrix `A_∞` is invertible. -/
class IsHolderInvertibleBasis (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mDag : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Each dictionary vector field `f_ℓ` is Hölder continuous on `ℝ^d`. -/
  isHolder_basis : ∀ ℓ : Fin p, IsHolderContinuous (f ℓ)
  /-- The true model error `m†` is continuously differentiable (`C¹`) on `ℝ^d`. -/
  contDiff_mDag : ContDiff ℝ 1 mDag
  /-- The population Gram matrix `A_∞` is invertible (`IsUnit`). -/
  isUnit_popGram : IsUnit (popGram μ f)

end StatisticalLearning

end Papers.arxiv_2107_06658
