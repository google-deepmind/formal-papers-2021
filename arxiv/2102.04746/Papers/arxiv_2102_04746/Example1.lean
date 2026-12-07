module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04746.Models
public import Papers.arxiv_2102_04746.SpeciesModels
public import Papers.arxiv_2102_04746.TimeDiscrete
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian Density Reconstruction and Benchmark Example 1 Parameters

This module formalizes the Gaussian density reconstruction operator and the 3D double-attractor
speciation benchmark parameter set and linear step coefficients (Section 7.0 and Section 7.2) of
Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the
process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The admissible rank-one nonlinear operator
and initial witness appear in `Papers/arxiv-2102.04746/Example1Interaction.lean`, and the exact
eq. (2.3) interaction operator and Assumption 3.2 refutation appear in
`Papers/arxiv-2102.04746/Example1Refutation.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».gaussianDensityRec` and
  `Papers.«arxiv-2102.04746».weightedGaussianDensityRec`: positive-definite-guarded Gaussian
  density reconstruction operator
  $(\mathcal{D}N_i^k)(x) = \Lambda(\upsilon_i^k)^{-1}\exp(-\frac{1}{2}\langle x - x_i^k,
  (\upsilon_i^k)^{-1}(x - x_i^k)\rangle)$ and its abundance-weighted counterpart, together with
  positivity, attainment of the global maximum at the mean trait $x_i^k$, reflection and radial
  symmetry, inverse-covariance symmetry, and $C^\infty$ smoothness.
* `Papers.«arxiv-2102.04746».ex1InitialState`, `Papers.«arxiv-2102.04746».ex1Attractor0`,
  `Papers.«arxiv-2102.04746».ex1AttractorInfty`, `Papers.«arxiv-2102.04746».ex1Weight0`,
  `Papers.«arxiv-2102.04746».ex1WeightInfty`, `Papers.«arxiv-2102.04746».ex1GrowthRate`,
  `Papers.«arxiv-2102.04746».ex1LimitationB`, `Papers.«arxiv-2102.04746».ex1InteractionAlpha`, and
  `Papers.«arxiv-2102.04746».ex1DiffusionG`: full parameter set of Example 1 (3D single-species
  double-attractor speciation on $\Omega = (0,1)^3$).
* `Papers.«arxiv-2102.04746».ex1StepCoeff`: coefficient package `StepCoeff` for Example 1 at any
  time $t \ge 0$.

## Source correspondence

* Section 7 (`\label{sec:ex}`, eq. 7.1): Gaussian density reconstruction operator $\mathcal{D}$.
* Section 7.2 (eqs. 7.2–7.7): Example 1 parameters, double-attractor growth rate, and
  verification of Assumption 3.1 (`ex1StepCoeff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746

open MeasureTheory Set Filter Matrix
open scoped InnerProductSpace Matrix

/-! ### Gaussian density reconstruction operator -/

/-- Normal distribution density reconstruction operator
$(\mathcal{D}N_i)(x) := \Lambda(\upsilon_i)^{-1}\exp\left(-\frac{1}{2}\langle x - x_i,
\upsilon_i^{-1}(x - x_i)\rangle\right)$ for a species state $N_i = (n_i, x_i, \upsilon_i)$ with
positive-definite covariance $\upsilon_i$. -/
def gaussianDensityRec {d : ℕ} (N_i : SpeciesState d) (_hcov : N_i.covariance.PosDef)
    (x : Euc d) : ℝ :=
  (gaussianNormFactor N_i.covariance)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ)

/-- Definitional unfolding of `gaussianDensityRec`. -/
theorem gaussianDensityRec_def {d : ℕ} (N_i : SpeciesState d) (hcov : N_i.covariance.PosDef)
    (x : Euc d) :
    gaussianDensityRec N_i hcov x = (gaussianNormFactor N_i.covariance)⁻¹ *
      Real.exp
        (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) := by
  rfl

/-- Abundance-weighted Gaussian density reconstruction $n_i (\mathcal{D}N_i)(x)$ for a
positive-definite trait covariance matrix $\upsilon_i$. -/
def weightedGaussianDensityRec {d : ℕ} (N_i : SpeciesState d) (hcov : N_i.covariance.PosDef)
    (x : Euc d) : ℝ :=
  N_i.abundance * gaussianDensityRec N_i hcov x

/-- Definitional unfolding of `weightedGaussianDensityRec`. -/
theorem weightedGaussianDensityRec_def {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) (x : Euc d) :
    weightedGaussianDensityRec N_i hcov x = N_i.abundance * gaussianDensityRec N_i hcov x := by
  rfl

/-- For positive-definite $\upsilon_i$, $(\mathcal{D}N_i)(x)$ is strictly positive on
$\mathbb{R}^d$. -/
theorem gaussianDensityRec_pos {d : ℕ} {N_i : SpeciesState d} (hcov : N_i.covariance.PosDef)
    (x : Euc d) : 0 < gaussianDensityRec N_i hcov x :=
  mul_pos (inv_pos.mpr (gaussianNormFactor_pos_of_posDef hcov)) (Real.exp_pos _)

/-- The Gaussian reconstructed density $(\mathcal{D}N_i)(x)$ is non-negative. -/
theorem gaussianDensityRec_nonneg {d : ℕ} (N_i : SpeciesState d) (hcov : N_i.covariance.PosDef)
    (x : Euc d) : 0 ≤ gaussianDensityRec N_i hcov x :=
  (gaussianDensityRec_pos hcov x).le

/-- Non-negativity of `weightedGaussianDensityRec` when $n_i \ge 0$. -/
theorem weightedGaussianDensityRec_nonneg {d : ℕ} {N_i : SpeciesState d}
    (hn : 0 ≤ N_i.abundance) (hcov : N_i.covariance.PosDef) (x : Euc d) :
    0 ≤ weightedGaussianDensityRec N_i hcov x :=
  mul_nonneg hn (gaussianDensityRec_nonneg N_i hcov x)

/-- Strict positivity of `weightedGaussianDensityRec` when $n_i > 0$ and $\upsilon_i$ is positive
definite. -/
theorem weightedGaussianDensityRec_pos {d : ℕ} {N_i : SpeciesState d}
    (hn : 0 < N_i.abundance) (hcov : N_i.covariance.PosDef) (x : Euc d) :
    0 < weightedGaussianDensityRec N_i hcov x :=
  mul_pos hn (gaussianDensityRec_pos hcov x)

/-- At the species mean trait $x = x_i$, $(\mathcal{D}N_i)(x_i) = \Lambda(\upsilon_i)^{-1}$. -/
@[simp, grind =] theorem gaussianDensityRec_meanTrait {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) :
    gaussianDensityRec N_i hcov N_i.meanTrait = (gaussianNormFactor N_i.covariance)⁻¹ := by
  simp [gaussianDensityRec, matVec_zero]

/-- At the mean trait $x = x_i$, $n_i(\mathcal{D}N_i)(x_i) = n_i\Lambda(\upsilon_i)^{-1}$. -/
@[simp, grind =] theorem weightedGaussianDensityRec_meanTrait {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) :
    weightedGaussianDensityRec N_i hcov N_i.meanTrait =
      N_i.abundance * (gaussianNormFactor N_i.covariance)⁻¹ := by
  simp [weightedGaussianDensityRec]

/-- Global maximization of $(\mathcal{D}N_i)$ at $x = x_i$ when $\upsilon_i$ is positive
definite. -/
theorem gaussianDensityRec_le_meanTrait {d : ℕ} {N_i : SpeciesState d}
    (hcov : N_i.covariance.PosDef) (x : Euc d) :
    gaussianDensityRec N_i hcov x ≤ gaussianDensityRec N_i hcov N_i.meanTrait := by
  rw [gaussianDensityRec_meanTrait, gaussianDensityRec_def]
  have hq : 0 ≤ ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ := by
    rw [real_inner_comm, inner_matVec_eq_dotProduct]
    have hnn := hcov.inv.posSemidef.dotProduct_mulVec_nonneg (x - N_i.meanTrait).ofLp
    rwa [star_trivial] at hnn
  have hexp :
      Real.exp
        (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) ≤
        1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc (gaussianNormFactor N_i.covariance)⁻¹ *
        Real.exp
          (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ)
      ≤ (gaussianNormFactor N_i.covariance)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (gaussianNormFactor_nonneg _))
    _ = (gaussianNormFactor N_i.covariance)⁻¹ := mul_one _

/-- Global maximization of `weightedGaussianDensityRec` at $x = x_i$ when $n_i \ge 0$ and
$\upsilon_i$ is positive definite. -/
theorem weightedGaussianDensityRec_le_meanTrait {d : ℕ} {N_i : SpeciesState d}
    (hn : 0 ≤ N_i.abundance) (hcov : N_i.covariance.PosDef) (x : Euc d) :
    weightedGaussianDensityRec N_i hcov x ≤ weightedGaussianDensityRec N_i hcov N_i.meanTrait :=
  mul_le_mul_of_nonneg_left (gaussianDensityRec_le_meanTrait hcov x) hn

/-- Strict global maximization of $(\mathcal{D}N_i)$ at $x_i$ when $\upsilon_i$ is positive
definite. -/
theorem gaussianDensityRec_lt_meanTrait {d : ℕ} {N_i : SpeciesState d}
    (hcov : N_i.covariance.PosDef) {x : Euc d} (hx : x ≠ N_i.meanTrait) :
    gaussianDensityRec N_i hcov x < gaussianDensityRec N_i hcov N_i.meanTrait := by
  rw [gaussianDensityRec_meanTrait, gaussianDensityRec_def]
  have hnorm_pos : 0 < (gaussianNormFactor N_i.covariance)⁻¹ :=
    inv_pos.mpr (gaussianNormFactor_pos_of_posDef hcov)
  have hdiff : (x - N_i.meanTrait).ofLp ≠ 0 := by
    intro h0
    apply hx
    apply sub_eq_zero.mp
    ext i
    exact congrFun h0 i
  have hq : 0 < ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ := by
    rw [real_inner_comm, inner_matVec_eq_dotProduct]
    have hpos := hcov.inv.dotProduct_mulVec_pos hdiff
    rwa [star_trivial] at hpos
  have hexp :
      Real.exp
        (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) <
        1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  calc (gaussianNormFactor N_i.covariance)⁻¹ *
        Real.exp
          (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ)
      < (gaussianNormFactor N_i.covariance)⁻¹ * 1 := mul_lt_mul_of_pos_left hexp hnorm_pos
    _ = (gaussianNormFactor N_i.covariance)⁻¹ := mul_one _

/-- Reflection symmetry around the mean trait: $(\mathcal{D}N_i)(x_i + z) =
(\mathcal{D}N_i)(x_i - z)$. -/
theorem gaussianDensityRec_add_eq_sub {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) (z : Euc d) :
    gaussianDensityRec N_i hcov (N_i.meanTrait + z) =
      gaussianDensityRec N_i hcov (N_i.meanTrait - z) := by
  rw [gaussianDensityRec_def, gaussianDensityRec_def]
  have h1 : N_i.meanTrait + z - N_i.meanTrait = z := add_sub_cancel_left N_i.meanTrait z
  have h2 : N_i.meanTrait - z - N_i.meanTrait = -z := by abel
  rw [h1, h2, matVec_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Reflection symmetry of `weightedGaussianDensityRec` around $x_i$. -/
theorem weightedGaussianDensityRec_add_eq_sub {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) (z : Euc d) :
    weightedGaussianDensityRec N_i hcov (N_i.meanTrait + z) =
      weightedGaussianDensityRec N_i hcov (N_i.meanTrait - z) := by
  simp [weightedGaussianDensityRec, gaussianDensityRec_add_eq_sub]

private theorem inv_smul_one_matrix {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hσ, one_smul]

private theorem inner_matVec_inv_smul_one {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (ξ : Euc d) :
    ⟪ξ, matVec (σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ξ⟫_ℝ = σ⁻¹ * ‖ξ‖ ^ 2 := by
  rw [inv_smul_one_matrix hσ, real_inner_comm, inner_matVec_eq_dotProduct,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h := real_inner_self_eq_norm_sq ξ
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [h]

/-- Radial formula for `gaussianDensityRec` when $\upsilon_i = \sigma I_d$ ($\sigma \ne 0$). -/
theorem gaussianDensityRec_of_covariance_eq_smul_one {d : ℕ} {N_i : SpeciesState d}
    (hcov : N_i.covariance.PosDef) {σ : ℝ}
    (heq : N_i.covariance = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (hσ : σ ≠ 0) (x : Euc d) :
    gaussianDensityRec N_i hcov x =
      (gaussianNormFactor N_i.covariance)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (σ⁻¹ * ‖x - N_i.meanTrait‖ ^ 2)) := by
  rw [gaussianDensityRec_def]; congr 2; rw [heq, inner_matVec_inv_smul_one hσ]

/-- Radial symmetry of `gaussianDensityRec` when $\upsilon_i = \sigma I_d$ ($\sigma \ne 0$). -/
theorem gaussianDensityRec_eq_of_norm_sub_eq {d : ℕ} {N_i : SpeciesState d}
    (hcov : N_i.covariance.PosDef) {σ : ℝ}
    (heq : N_i.covariance = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (hσ : σ ≠ 0)
    {x y : Euc d} (hnorm : ‖x - N_i.meanTrait‖ = ‖y - N_i.meanTrait‖) :
    gaussianDensityRec N_i hcov x = gaussianDensityRec N_i hcov y := by
  rw [gaussianDensityRec_of_covariance_eq_smul_one hcov heq hσ,
    gaussianDensityRec_of_covariance_eq_smul_one hcov heq hσ, hnorm]

/-- Symmetry of the inverse trait covariance matrix $\upsilon_i^{-1}$ whenever $\upsilon_i$ is
positive definite. -/
theorem isSymm_inv_covariance {d : ℕ} {N_i : SpeciesState d} (hcov : N_i.covariance.PosDef) :
    N_i.covariance⁻¹.IsSymm := by
  have hsymm : N_i.covariance.IsSymm := hcov.isHermitian.isSymm
  change (N_i.covariance⁻¹)ᵀ = N_i.covariance⁻¹
  rw [Matrix.transpose_nonsing_inv, hsymm.eq]

/-- Smoothness ($C^n$ for all $n$, including $C^\infty$) of `gaussianDensityRec` on
$\mathbb{R}^d$. -/
theorem contDiff_gaussianDensityRec {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianDensityRec N_i hcov) := by
  have hfn : gaussianDensityRec N_i hcov = fun x : Euc d =>
      (gaussianNormFactor N_i.covariance)⁻¹ * Real.exp
        (-(1 / 2 : ℝ) * ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) := by
    ext x; exact gaussianDensityRec_def N_i hcov x
  rw [hfn]
  have hquad :
      (fun x : Euc d =>
        ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) =
      fun x : Euc d =>
        ∑ i : Fin d, (x i - N_i.meanTrait i) *
          ∑ j : Fin d, N_i.covariance⁻¹ i j * (x j - N_i.meanTrait j) := by
    ext x
    rw [real_inner_comm, inner_matVec_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply]
  have hcoord : ∀ i : Fin d, ContDiff ℝ n (fun x : Euc d => x i) :=
    fun i => (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff
  have hquad_smooth :
      ContDiff ℝ n (fun x : Euc d =>
        ⟪x - N_i.meanTrait, matVec N_i.covariance⁻¹ (x - N_i.meanTrait)⟫_ℝ) := by
    rw [hquad]
    refine ContDiff.sum fun i _ => ((hcoord i).sub contDiff_const).mul ?_
    exact ContDiff.sum fun j _ => contDiff_const.mul ((hcoord j).sub contDiff_const)
  exact contDiff_const.mul (contDiff_const.mul hquad_smooth).exp

/-- Smoothness of `weightedGaussianDensityRec` on $\mathbb{R}^d$. -/
theorem contDiff_weightedGaussianDensityRec {d : ℕ} (N_i : SpeciesState d)
    (hcov : N_i.covariance.PosDef) {n : WithTop ℕ∞} :
    ContDiff ℝ n (weightedGaussianDensityRec N_i hcov) := by
  have hfn :
      weightedGaussianDensityRec N_i hcov =
        fun x => N_i.abundance * gaussianDensityRec N_i hcov x := by
    ext x; exact weightedGaussianDensityRec_def N_i hcov x
  rw [hfn]
  exact contDiff_const.mul (contDiff_gaussianDensityRec N_i hcov)

/-! ### Benchmark Example 1: 3D double-attractor speciation on $\Omega = (0,1)^3$ -/

/-- Micro time increment $\tau_m = 5 \times 10^{-2} = 1/20$ for the 3D benchmark example. -/
def ex1TauMicro : ℝ := 1 / 20
/-- Macro time increment $\tau_M = 5 \times 10^{-2} = 1/20$ for the 3D benchmark example. -/
def ex1TauMacro : ℝ := 1 / 20
/-- Final simulation time $T = 600$ for the 3D benchmark example. -/
def ex1FinalTime : ℝ := 600
/-- Residual relative tolerance $\mathrm{TOL}_{\mathrm{res}} = 50$ for the 3D benchmark example. -/
def ex1ResidualTol : ℝ := 50
/-- Number of standard deviations $\nu = 10$ for trait density regions in the 3D benchmark. -/
def ex1StdDevMult : ℕ := 10
/-- Backtrack window duration $100$ time units before initiating speciation in the 3D benchmark. -/
def ex1BacktrackTime : ℝ := 100

/-- Initial species state $N_0 = (n_0, x_0, \upsilon_0)$ for the 3D benchmark, with $n_0 = 0.2$,
$x_0 = (0.2, 0.2, 0.2)$, and $\upsilon_0 = 5 \times 10^{-3} I_3$. -/
def ex1InitialState : SpeciesState 3 where
  abundance := 1 / 5
  meanTrait := !₂[1 / 5, 1 / 5, 1 / 5]
  covariance := (5e-3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Abundance component $n_0 = 1/5$ of `ex1InitialState`. -/
@[simp, grind =] theorem ex1InitialState_abundance : ex1InitialState.abundance = 1 / 5 := by rfl
/-- Mean trait component $x_0 = (1/5, 1/5, 1/5)$ of `ex1InitialState`. -/
@[simp, grind =] theorem ex1InitialState_meanTrait :
    ex1InitialState.meanTrait = !₂[1 / 5, 1 / 5, 1 / 5] := by rfl
/-- Trait covariance matrix $\upsilon_0 = 5 \times 10^{-3} I_3$ of `ex1InitialState`. -/
@[simp, grind =] theorem ex1InitialState_covariance :
    ex1InitialState.covariance = (5e-3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Strict positivity of the initial abundance $n_0 = 0.2$. -/
theorem ex1InitialState_abundance_pos : 0 < ex1InitialState.abundance := by
  rw [ex1InitialState_abundance]; norm_num

/-- Membership of $x_0 = (0.2, 0.2, 0.2)$ in the open unit cube $\Omega = (0,1)^3$. -/
theorem ex1InitialState_meanTrait_mem_unitCube3D :
    ex1InitialState.meanTrait ∈ (unitCube3D : Set (Euc 3)) := by
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  intro i; fin_cases i <;> simp [ex1InitialState_meanTrait, Set.mem_Ioo] <;> norm_num

/-- Symmetry of the initial covariance matrix $\upsilon_0 = 5 \times 10^{-3} I_3$. -/
theorem ex1InitialState_covariance_isSymm : ex1InitialState.covariance.IsSymm := by
  rw [ex1InitialState_covariance]; exact Matrix.isSymm_one.smul (5e-3 : ℝ)

/-- Positive definiteness of the initial covariance matrix $\upsilon_0 = 5 \times 10^{-3} I_3$. -/
theorem ex1InitialState_covariance_posDef : ex1InitialState.covariance.PosDef := by
  rw [ex1InitialState_covariance]
  exact (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 5e-3)

/-- Strict positivity of $\det \upsilon_0$. -/
theorem ex1InitialState_covariance_det_pos : 0 < ex1InitialState.covariance.det := by
  rw [ex1InitialState_covariance, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num

/-- Strict positivity of $\Lambda(\upsilon_0)$ for `ex1InitialState`. -/
theorem ex1InitialState_gaussianNormFactor_pos :
    0 < gaussianNormFactor ex1InitialState.covariance :=
  gaussianNormFactor_pos_of_posDef ex1InitialState_covariance_posDef

/-- Strict positivity of the reconstructed Gaussian initial density $(\mathcal{D}N_0)(x)$ on
$\mathbb{R}^3$. -/
theorem ex1InitialState_gaussianDensityRec_pos (x : Euc 3) :
    0 < gaussianDensityRec ex1InitialState ex1InitialState_covariance_posDef x :=
  gaussianDensityRec_pos ex1InitialState_covariance_posDef x

/-- $C^\infty$ smoothness of `gaussianDensityRec ex1InitialState` on $\mathbb{R}^3$. -/
theorem contDiff_ex1InitialState_gaussianDensityRec :
    ContDiff ℝ ⊤ (gaussianDensityRec ex1InitialState ex1InitialState_covariance_posDef) :=
  contDiff_gaussianDensityRec ex1InitialState ex1InitialState_covariance_posDef

/-- Strict global maximization of `gaussianDensityRec ex1InitialState` at $x_0$. -/
theorem ex1InitialState_gaussianDensityRec_lt_meanTrait {x : Euc 3}
    (hx : x ≠ ex1InitialState.meanTrait) :
    gaussianDensityRec ex1InitialState ex1InitialState_covariance_posDef x <
      gaussianDensityRec ex1InitialState ex1InitialState_covariance_posDef
        ex1InitialState.meanTrait :=
  gaussianDensityRec_lt_meanTrait ex1InitialState_covariance_posDef hx

/-- Initial single-attractor center $(0.5, 0.5, 0.5) \in (0,1)^3$. -/
def ex1Center0 : Euc 3 := !₂[0.5, 0.5, 0.5]
/-- First post-speciation attractor center $(0.2, 0.8, 0.8) \in (0,1)^3$. -/
def ex1Center1 : Euc 3 := !₂[0.2, 0.8, 0.8]
/-- Second post-speciation attractor center $(0.8, 0.2, 0.2) \in (0,1)^3$. -/
def ex1Center2 : Euc 3 := !₂[0.8, 0.2, 0.2]

/-- Membership of $(0.5, 0.5, 0.5)$ in $\Omega = (0,1)^3$. -/
theorem ex1Center0_mem_unitCube3D : ex1Center0 ∈ (unitCube3D : Set (Euc 3)) := by
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  intro i; fin_cases i <;> simp [ex1Center0, Set.mem_Ioo] <;> norm_num

/-- Membership of $(0.2, 0.8, 0.8)$ in $\Omega = (0,1)^3$. -/
theorem ex1Center1_mem_unitCube3D : ex1Center1 ∈ (unitCube3D : Set (Euc 3)) := by
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  intro i; fin_cases i <;> simp [ex1Center1, Set.mem_Ioo] <;> norm_num

/-- Membership of $(0.8, 0.2, 0.2)$ in $\Omega = (0,1)^3$. -/
theorem ex1Center2_mem_unitCube3D : ex1Center2 ∈ (unitCube3D : Set (Euc 3)) := by
  rw [SetLike.mem_coe, mem_unitCube3D_iff]
  intro i; fin_cases i <;> simp [ex1Center2, Set.mem_Ioo] <;> norm_num

/-- Distinctness of the two post-speciation attractor centers. -/
theorem ex1Center1_ne_ex1Center2 : ex1Center1 ≠ ex1Center2 := by
  intro h
  have h0 : ex1Center1 0 = ex1Center2 0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [ex1Center1, ex1Center2] at h0; norm_num at h0

/-- Single-attractor potential $r_0(x) := \|x - (0.5, 0.5, 0.5)\|^2$. -/
def ex1Attractor0 (x : Euc 3) : ℝ := ‖x - !₂[0.5, 0.5, 0.5]‖ ^ 2
/-- Definitional unfolding of `ex1Attractor0`. -/
theorem ex1Attractor0_def (x : Euc 3) : ex1Attractor0 x = ‖x - !₂[0.5, 0.5, 0.5]‖ ^ 2 := by rfl

/-- Double-attractor potential
$r_\infty(x) := \|x - (0.2, 0.8, 0.8)\|^2 \|x - (0.8, 0.2, 0.2)\|^2$. -/
def ex1AttractorInfty (x : Euc 3) : ℝ :=
  ‖x - !₂[0.2, 0.8, 0.8]‖ ^ 2 * ‖x - !₂[0.8, 0.2, 0.2]‖ ^ 2

/-- Definitional unfolding of `ex1AttractorInfty`. -/
theorem ex1AttractorInfty_def (x : Euc 3) :
    ex1AttractorInfty x = ‖x - !₂[0.2, 0.8, 0.8]‖ ^ 2 * ‖x - !₂[0.8, 0.2, 0.2]‖ ^ 2 := by rfl

/-- Non-negativity of $r_0(x) \ge 0$. -/
theorem ex1Attractor0_nonneg (x : Euc 3) : 0 ≤ ex1Attractor0 x := sq_nonneg _

/-- Zero locus characterization for $r_0(x)$. -/
@[simp, grind =] theorem ex1Attractor0_eq_zero_iff (x : Euc 3) :
    ex1Attractor0 x = 0 ↔ x = !₂[0.5, 0.5, 0.5] := by
  rw [ex1Attractor0, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Non-negativity of $r_\infty(x) \ge 0$. -/
theorem ex1AttractorInfty_nonneg (x : Euc 3) : 0 ≤ ex1AttractorInfty x :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Zero locus characterization for $r_\infty(x)$. -/
@[simp, grind =] theorem ex1AttractorInfty_eq_zero_iff (x : Euc 3) :
    ex1AttractorInfty x = 0 ↔ x = !₂[0.2, 0.8, 0.8] ∨ x = !₂[0.8, 0.2, 0.2] := by
  rw [ex1AttractorInfty, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    sub_eq_zero, sub_eq_zero]

private theorem norm_sub_sq_le_three_of_mem_unitCube3D {x c : Euc 3}
    (hx : x ∈ (unitCube3D : Set (Euc 3))) (hc : ∀ i : Fin 3, c i ∈ Set.Icc (0 : ℝ) 1) :
    ‖x - c‖ ^ 2 ≤ 3 := by
  rw [SetLike.mem_coe, mem_unitCube3D_iff] at hx
  rw [EuclideanSpace.norm_sq_eq]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ‖(x - c) i‖ ^ 2 ≤ (1 : ℝ) := by
    intro i _
    have hxi : x i ∈ Set.Ioo (0 : ℝ) 1 := hx i
    have hci : c i ∈ Set.Icc (0 : ℝ) 1 := hc i
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith [hxi.1, hxi.2, hci.1, hci.2]
  calc ∑ i : Fin 3, ‖(x - c) i‖ ^ 2
      ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum hle
    _ = 3 := by norm_num

/-- Upper bound $r_0(x) \le 3$ on $\Omega = (0,1)^3$. -/
theorem ex1Attractor0_le_three_of_mem_unitCube3D {x : Euc 3}
    (hx : x ∈ (unitCube3D : Set (Euc 3))) : ex1Attractor0 x ≤ 3 := by
  refine norm_sub_sq_le_three_of_mem_unitCube3D hx ?_
  intro i; fin_cases i <;> simp [Set.mem_Icc] <;> norm_num

/-- Upper bound $r_\infty(x) \le 9$ on $\Omega = (0,1)^3$. -/
theorem ex1AttractorInfty_le_nine_of_mem_unitCube3D {x : Euc 3}
    (hx : x ∈ (unitCube3D : Set (Euc 3))) : ex1AttractorInfty x ≤ 9 := by
  rw [ex1AttractorInfty_def]
  have h1 : ‖x - !₂[0.2, 0.8, 0.8]‖ ^ 2 ≤ 3 := by
    refine norm_sub_sq_le_three_of_mem_unitCube3D hx ?_
    intro i; fin_cases i <;> simp [Set.mem_Icc] <;> norm_num
  have h2 : ‖x - !₂[0.8, 0.2, 0.2]‖ ^ 2 ≤ 3 := by
    refine norm_sub_sq_le_three_of_mem_unitCube3D hx ?_
    intro i; fin_cases i <;> simp [Set.mem_Icc] <;> norm_num
  nlinarith [sq_nonneg ‖x - !₂[0.2, 0.8, 0.8]‖, sq_nonneg ‖x - !₂[0.8, 0.2, 0.2]‖]

/-- First temporal interpolation weight $f_0(t) := 1 - t/\theta$ for $t < \theta$ and $0$ for
$t \ge \theta$. -/
def ex1Weight0 (θ t : ℝ) : ℝ := if t < θ then 1 - t / θ else 0
/-- Second temporal interpolation weight $f_\infty(t) := t/\theta$ for $t < \theta$ and $1$ for
$t \ge \theta$. -/
def ex1WeightInfty (θ t : ℝ) : ℝ := if t < θ then t / θ else 1

/-- Partition of unity $f_0(t) + f_\infty(t) = 1$. -/
@[simp, grind =] theorem ex1Weight0_add_ex1WeightInfty (θ t : ℝ) :
    ex1Weight0 θ t + ex1WeightInfty θ t = 1 := by
  unfold ex1Weight0 ex1WeightInfty; split_ifs <;> ring

/-- Non-negativity $f_0(t) \ge 0$ for $\theta > 0$. -/
theorem ex1Weight0_nonneg {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : 0 ≤ ex1Weight0 θ t := by
  unfold ex1Weight0
  split_ifs with hlt
  · have hdiv : t / θ < 1 := (div_lt_one hθ).mpr hlt; linarith
  · exact le_rfl

/-- Non-negativity $f_\infty(t) \ge 0$ for $\theta > 0$ and $t \ge 0$. -/
theorem ex1WeightInfty_nonneg {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    0 ≤ ex1WeightInfty θ t := by
  unfold ex1WeightInfty
  split_ifs with hlt
  · exact div_nonneg ht hθ.le
  · norm_num

/-- Upper bound $f_0(t) \le 1$ for $\theta > 0$ and $t \ge 0$. -/
theorem ex1Weight0_le_one {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) : ex1Weight0 θ t ≤ 1 := by
  linarith [ex1Weight0_add_ex1WeightInfty θ t, ex1WeightInfty_nonneg hθ ht]

/-- Upper bound $f_\infty(t) \le 1$ for $\theta > 0$. -/
theorem ex1WeightInfty_le_one {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : ex1WeightInfty θ t ≤ 1 := by
  linarith [ex1Weight0_add_ex1WeightInfty θ t, ex1Weight0_nonneg hθ t]

/-- Attractor speed parameter $\gamma = 2$. -/
def ex1Gamma : ℝ := 2
/-- Transition time parameter $\theta = 300$. -/
def ex1Theta : ℝ := 300

/-- Time-dependent per-capita growth rate
$r(x, t) := 1 - \gamma(f_0(t) r_0(x) + f_\infty(t) r_\infty(x))$. -/
def ex1GrowthRate (γ θ : ℝ) (x : Euc 3) (t : ℝ) : ℝ :=
  1 - γ * (ex1Weight0 θ t * ex1Attractor0 x + ex1WeightInfty θ t * ex1AttractorInfty x)

/-- Definitional unfolding of `ex1GrowthRate`. -/
theorem ex1GrowthRate_def (γ θ : ℝ) (x : Euc 3) (t : ℝ) :
    ex1GrowthRate γ θ x t =
      1 - γ * (ex1Weight0 θ t * ex1Attractor0 x + ex1WeightInfty θ t * ex1AttractorInfty x) := by
  rfl

/-- Constant local self-limitation coefficient $b(x, t) = 10^{-3}$. -/
def ex1LimitationB (_x : Euc 3) (_t : ℝ) : ℝ := 1e-3
/-- Constant nonlocal competitive interaction kernel $\alpha(x, y, t) = -1$. -/
def ex1InteractionAlpha (_x _y : Euc 3) (_t : ℝ) : ℝ := -1
/-- Constant isotropic diffusion tensor $g(x, t) = 5 \times 10^{-6} I_3$. -/
def ex1DiffusionG (_x : Euc 3) (_t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (5e-6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Evaluation of `ex1LimitationB` as $10^{-3}$. -/
@[simp, grind =] theorem ex1LimitationB_apply (x : Euc 3) (t : ℝ) :
    ex1LimitationB x t = 1e-3 := by rfl

/-- Evaluation of `ex1InteractionAlpha` as $-1$. -/
@[simp, grind =] theorem ex1InteractionAlpha_apply (x y : Euc 3) (t : ℝ) :
    ex1InteractionAlpha x y t = -1 := by rfl

/-- Evaluation of `ex1DiffusionG` as $5 \times 10^{-6} I_3$. -/
@[simp, grind =] theorem ex1DiffusionG_apply (x : Euc 3) (t : ℝ) :
    ex1DiffusionG x t = (5e-6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Spatial continuity of `ex1GrowthRate` at any time $t \in \mathbb{R}$. -/
theorem continuous_ex1GrowthRate (γ θ t : ℝ) :
    Continuous (fun x : Euc 3 => ex1GrowthRate γ θ x t) := by
  unfold ex1GrowthRate ex1Attractor0 ex1AttractorInfty; fun_prop

/-- Pointwise bound $|r(x, t)| \le 17$ for `ex1GrowthRate` ($\gamma = 2, \theta = 300$) on
$\Omega = (0,1)^3$ at any time $t \ge 0$. -/
theorem abs_ex1GrowthRate_le_seventeen {x : Euc 3} {t : ℝ}
    (hx : x ∈ (unitCube3D : Set (Euc 3))) (ht : 0 ≤ t) :
    |ex1GrowthRate ex1Gamma ex1Theta x t| ≤ 17 := by
  have hθ : (0 : ℝ) < ex1Theta := by unfold ex1Theta; norm_num
  have hw0_nonneg : 0 ≤ ex1Weight0 ex1Theta t := ex1Weight0_nonneg hθ t
  have hwinf_nonneg : 0 ≤ ex1WeightInfty ex1Theta t := ex1WeightInfty_nonneg hθ ht
  have hw_sum : ex1Weight0 ex1Theta t + ex1WeightInfty ex1Theta t = 1 :=
    ex1Weight0_add_ex1WeightInfty ex1Theta t
  have hr0_nonneg : 0 ≤ ex1Attractor0 x := ex1Attractor0_nonneg x
  have hrinf_nonneg : 0 ≤ ex1AttractorInfty x := ex1AttractorInfty_nonneg x
  have hr0_le : ex1Attractor0 x ≤ 3 := ex1Attractor0_le_three_of_mem_unitCube3D hx
  have hrinf_le : ex1AttractorInfty x ≤ 9 := ex1AttractorInfty_le_nine_of_mem_unitCube3D hx
  have hcomb_nonneg :
      0 ≤ ex1Weight0 ex1Theta t * ex1Attractor0 x +
        ex1WeightInfty ex1Theta t * ex1AttractorInfty x :=
    add_nonneg (mul_nonneg hw0_nonneg hr0_nonneg) (mul_nonneg hwinf_nonneg hrinf_nonneg)
  have hcomb_le :
      ex1Weight0 ex1Theta t * ex1Attractor0 x +
        ex1WeightInfty ex1Theta t * ex1AttractorInfty x ≤ 9 := by
    calc ex1Weight0 ex1Theta t * ex1Attractor0 x +
          ex1WeightInfty ex1Theta t * ex1AttractorInfty x
        ≤ ex1Weight0 ex1Theta t * 9 + ex1WeightInfty ex1Theta t * 9 :=
          add_le_add (mul_le_mul_of_nonneg_left (hr0_le.trans (by norm_num)) hw0_nonneg)
            (mul_le_mul_of_nonneg_left hrinf_le hwinf_nonneg)
      _ = (ex1Weight0 ex1Theta t + ex1WeightInfty ex1Theta t) * 9 := by ring
      _ = 9 := by rw [hw_sum, one_mul]
  rw [abs_le]; unfold ex1GrowthRate ex1Gamma; constructor <;> linarith

/-- Quadratic $L^2(\Omega)$ bound $|\int_\Omega r(x,t) u(x)^2\,\mathrm{d}x| \le 17 \|u\|^2$ for
`ex1GrowthRate` at any time $t \ge 0$. -/
theorem ex1GrowthRate_l2_bound {t : ℝ} (ht : 0 ≤ t) (u : L2Scalar 3 unitCube3D) :
    |∫ x, ex1GrowthRate ex1Gamma ex1Theta x t * (u x * u x) ∂(domainMeasure unitCube3D)| ≤
      17 * ‖u‖ ^ 2 := by
  have hpt : ∀ x, ⟪u x, u x⟫_ℝ = u x * u x := fun x => by
    rw [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, abs_mul_abs_self]
  have hint_u2 : Integrable (fun x => u x * u x) (domainMeasure unitCube3D) :=
    (L2.integrable_inner (𝕜 := ℝ) u u).congr (Eventually.of_forall hpt)
  have hr_meas :
      AEStronglyMeasurable (fun x => ex1GrowthRate ex1Gamma ex1Theta x t)
        (domainMeasure unitCube3D) :=
    (continuous_ex1GrowthRate ex1Gamma ex1Theta t).aestronglyMeasurable
  have hint_ru2 :
      Integrable (fun x => ‖ex1GrowthRate ex1Gamma ex1Theta x t * (u x * u x)‖)
        (domainMeasure unitCube3D) := by
    refine (hint_u2.bdd_mul (c := 17) hr_meas ?_).norm
    filter_upwards [ae_restrict_mem unitCube3D.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact abs_ex1GrowthRate_le_seventeen hx ht
  have h1 : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [L2.inner_def] at h1
  have h2 : ∫ x, 17 * (u x * u x) ∂(domainMeasure unitCube3D) = 17 * ‖u‖ ^ 2 := by
    rw [integral_const_mul, ← h1]
    exact congrArg (17 * ·) (integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm))
  calc |∫ x, ex1GrowthRate ex1Gamma ex1Theta x t * (u x * u x) ∂(domainMeasure unitCube3D)|
      = ‖∫ x, ex1GrowthRate ex1Gamma ex1Theta x t * (u x * u x) ∂(domainMeasure unitCube3D)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖ex1GrowthRate ex1Gamma ex1Theta x t * (u x * u x)‖ ∂(domainMeasure unitCube3D) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, 17 * (u x * u x) ∂(domainMeasure unitCube3D) := by
        refine integral_mono_ae hint_ru2 (hint_u2.const_mul 17) ?_
        filter_upwards [ae_restrict_mem unitCube3D.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_self_nonneg (u x))]
        exact mul_le_mul_of_nonneg_right (abs_ex1GrowthRate_le_seventeen hx ht)
          (mul_self_nonneg (u x))
    _ = 17 * ‖u‖ ^ 2 := h2

/-- Concrete `StepCoeff 3 unitCube3D` package at any time $t \ge 0$ with $\tau_k = 1/20$,
$r^k(x) = r(x,t)$, $b^k = 10^{-3}$, $\alpha^k = -1$, $g^k = 5 \times 10^{-6} I_3$,
$R_k = R_{\max}^k = 17$, $\gamma_k = 3/20 > 0$, and $G_k = G_{\max}^k = 5 \times 10^{-6} > 0$. -/
def ex1StepCoeff (t : ℝ) (ht : 0 ≤ t) : StepCoeff 3 unitCube3D where
  τ := ex1TauMicro
  τ_pos := by unfold ex1TauMicro; norm_num
  r := fun x => ex1GrowthRate ex1Gamma ex1Theta x t
  b := fun x => ex1LimitationB x t
  α := fun p => ex1InteractionAlpha p.1 p.2 t
  g := fun x => ex1DiffusionG x t
  f := 0
  R := 17
  R_pos := by norm_num
  R_max := 17
  R_max_nonneg := by norm_num
  B_max := 1e-3
  B_max_nonneg := by norm_num
  α_max := 1
  α_max_nonneg := by norm_num
  G := 5e-6
  G_pos := by norm_num
  G_max := 5e-6
  G_le_G_max := le_rfl
  r_measurable := (continuous_ex1GrowthRate ex1Gamma ex1Theta t).aestronglyMeasurable
  r_bound := fun _ hx => abs_ex1GrowthRate_le_seventeen hx ht
  r_l2_bound := ex1GrowthRate_l2_bound ht
  b_measurable := aestronglyMeasurable_const
  b_bound := fun _ _ => by unfold ex1LimitationB; norm_num
  α_measurable := aestronglyMeasurable_const
  α_bound := fun _ _ => by unfold ex1InteractionAlpha; norm_num
  γ_pos := by unfold ex1TauMicro; norm_num
  g_measurable := aestronglyMeasurable_const
  g_symm := fun _ _ => Matrix.isSymm_one.smul (5e-6 : ℝ)
  g_elliptic := fun _ _ ζ => by
    unfold ex1DiffusionG
    have h := real_inner_self_eq_norm_sq ζ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, h]
  g_upper := fun _ _ η ζ => by
    unfold ex1DiffusionG
    have h := abs_real_inner_le_norm ζ η
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm ‖ζ‖ ‖η‖] at h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 5e-6), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- At every time $t \ge 0$, the coercivity constant $\gamma_k$ of `ex1StepCoeff` equals $3/20$. -/
@[simp, grind =] theorem ex1StepCoeff_gamma (t : ℝ) (ht : 0 ≤ t) :
    (ex1StepCoeff t ht).γ = 3 / 20 := by
  rw [StepCoeff.γ_def]; dsimp only [ex1StepCoeff, ex1TauMicro]; norm_num

/-- At every time $t \ge 0$, the step size $\tau_k$ of `ex1StepCoeff` equals $1/20$. -/
@[simp, grind =] theorem ex1StepCoeff_τ (t : ℝ) (ht : 0 ≤ t) :
    (ex1StepCoeff t ht).τ = 1 / 20 := by rfl

end Papers.arxiv_2102_04746
