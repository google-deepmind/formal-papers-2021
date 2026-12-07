module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellProblemsPathExpectations

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Discrete Cell Problem Existence and Uniqueness (`lem:existenceofcellpro`)

This module formalizes the existence, continuity, spatial mean-zero property, discrete cell
equation (line 490), 1-period reduction, and uniqueness in $\mathcal{B}_0(\mathbb{T} \times
\mathbb{T}^2)$ from Lemma 4.5 (`lem:existenceofcellpro`) of Section 4.2 (`sec:ProbabilisticProof`)
of `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Definitions & probabilistic representation (line 482)**: `discreteCell2D`,
   `discreteCell1 := discreteCell2D v σ N (v.val 0)`, and `discreteCell2D_eq_tsum_expectation`.
2. **Convergence, regularity & spatial zero mean**: `summable_discreteCell2D` (uniform exponential
   convergence and sup bound), `stronglyMeasurable_discreteCell2D`, `continuous_discreteCell2D`,
   and `discreteCell2D_meanZero`.
3. **Discrete cell equation `(490)` & uniqueness in $\mathcal{B}_0$**: `discreteCell2D_eq`,
   `discreteCell2D_eq_finiteSum_add_periodOp2D`, and `discreteCell2D_unique`.

## Main declarations

* `Papers.«arxiv-2106.00953».discreteCell2D`, `Papers.«arxiv-2106.00953».discreteCell1`,
  `Papers.«arxiv-2106.00953».discreteCell2D_eq_tsum_expectation`
* `Papers.«arxiv-2106.00953».summable_discreteCell2D`,
  `Papers.«arxiv-2106.00953».stronglyMeasurable_discreteCell2D`,
  `Papers.«arxiv-2106.00953».continuous_discreteCell2D`,
  `Papers.«arxiv-2106.00953».discreteCell2D_meanZero`
* `Papers.«arxiv-2106.00953».discreteCell2D_eq`,
  `Papers.«arxiv-2106.00953».discreteCell2D_eq_finiteSum_add_periodOp2D`,
  `Papers.«arxiv-2106.00953».discreteCell2D_unique`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.2 (`sec:ProbabilisticProof`), lines 482–513 of Lemma 4.5
  (`lem:existenceofcellpro`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Discrete Cell Problem Definition, Convergence, Continuity, and Zero Mean -/

section DiscreteCellExistence

/-- Discrete cell problem series (line 482) for any test function `g : SpaceTimeTorus 2 → ℝ`:
$\hat g_N(\tau, \mathbf{x}) = \frac{1}{N} \sum_{i=0}^\infty \int_{\mathbb{T}^2}
g(\tau + (i + \frac{1}{2})/N, \mathbf{y}) \, P^{(i)}_{\tau}(\mathbf{x}, d\mathbf{y})$. -/
def discreteCell2D (v : VelocityField 2) (σ : ℝ) (N : ℕ) (g : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) : ℝ :=
  (1 / (N : ℝ)) * ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
    g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
      ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)

/-- Definitional unfolding of `discreteCell2D`. -/
theorem discreteCell2D_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) (g : SpaceTimeTorus 2 → ℝ) :
    discreteCell2D v σ N g = fun p ↦
      (1 / (N : ℝ)) * ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2) :=
  by rfl

/-- Pointwise evaluation of `discreteCell2D`. -/
@[simp] theorem discreteCell2D_apply (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (g : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) :
    discreteCell2D v σ N g p =
      (1 / (N : ℝ)) * ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2) :=
  by rfl

/-- First discrete cell function $\hat{v}_{1,N}$ from line 482. -/
def discreteCell1 (v : VelocityField 2) (σ : ℝ) (N : ℕ) : SpaceTimeTorus 2 → ℝ :=
  discreteCell2D v σ N (v.val 0)

/-- Definitional unfolding of `discreteCell1`. -/
theorem discreteCell1_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) :
    discreteCell1 v σ N = discreteCell2D v σ N (v.val 0) := by rfl

/-- Pointwise evaluation of `discreteCell1`. -/
@[simp] theorem discreteCell1_apply (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (p : SpaceTimeTorus 2) :
    discreteCell1 v σ N p = discreteCell2D v σ N (v.val 0) p := by rfl

/-- Probabilistic representation (line 482) of `discreteCell2D` at lifted `(τ, x)` as an
infinite sum
of expectations along `schemePath2DFrom`. -/
theorem discreteCell2D_eq_tsum_expectation (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) (τ : ℝ) (x : Fin 2 → ℝ) :
    discreteCell2D v σ N g (spaceTimeLift τ x) =
      (1 / (N : ℝ)) * ∑' i : ℕ,
        ∫ ξ, g (spaceTimeLift (τ + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)))
            (schemePath2DFrom v σ (1 / (N : ℝ)) τ ξ x i))
          ∂(Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)) := by
  rw [discreteCell2D_apply, spaceTimeLift_apply]
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hlaw := (schemePath2DFrom_law v σ (1 / (N : ℝ)) τ x i).symm
  have hmeas_y : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦
      fun j : Fin 2 ↦ (schemePath2DFrom v σ (1 / (N : ℝ)) τ ξ x i j : UnitAddCircle)) :=
    measurable_pi_iff.mpr fun j ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply j).comp (measurable_schemePath2DFrom v σ (1 / (N : ℝ)) τ x i))
  have hτ : (τ : UnitAddCircle) + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) =
      ((τ + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add]
  have hmeas_g : AEStronglyMeasurable (fun y : UnitAddTorus (Fin 2) ↦
      g ((τ : UnitAddCircle) + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y))
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)).map
        (fun ξ ↦ fun j : Fin 2 ↦ (schemePath2DFrom v σ (1 / (N : ℝ)) τ ξ x i j : UnitAddCircle))) :=
    (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [hlaw, integral_map hmeas_y.aemeasurable hmeas_g]
  simp only [spaceTimeLift_apply, hτ]

private lemma summable_exp_decay_mul {ρ C M : ℝ} (hρ : 0 < ρ) :
    Summable (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) := by
  have hlt1 : ‖Real.exp (-ρ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hρ
  simpa only [← Real.exp_nat_mul, mul_comm _ (-ρ)] using
    (summable_geometric_of_norm_lt_one hlt1).mul_left (C * M)

/-- Absolute & geometric summability of the series defining `discreteCell2D` and uniform sup bound
for any bounded measurable spatial-mean-zero `g`. -/
theorem summable_discreteCell2D (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g) (hgb : ∀ p, |g p| ≤ M)
    (hgmean : IsMeanZeroSpace 2 g) :
    let δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
    let ρ : ℝ := Real.log (1 / (1 - δ)) / N
    let C : ℝ := 2 / (1 - δ)
    (∀ p : SpaceTimeTorus 2,
      Summable (fun i : ℕ ↦ ‖∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)‖)) ∧
    (∀ p : SpaceTimeTorus 2,
      Summable (fun i : ℕ ↦ ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2))) ∧
    (∀ p : SpaceTimeTorus 2,
      |discreteCell2D v σ N g p| ≤ ((1 / (N : ℝ)) * C / (1 - Real.exp (-ρ))) * M) := by
  dsimp only
  obtain ⟨hρ_pos, _, hgen⟩ := decay_expectation_472_of_meanZero v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have hgeom : Summable (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) :=
    summable_exp_decay_mul hρ_pos
  have habs : ∀ p : SpaceTimeTorus 2,
      Summable (fun i : ℕ ↦ ‖∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)‖) := fun p ↦ by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using hgen hM hgm hgb hgmean p.1 i p.2
  have hsum : ∀ p : SpaceTimeTorus 2,
      Summable (fun i : ℕ ↦ ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)) := fun p ↦
    (habs p).of_norm
  refine ⟨habs, hsum, fun p ↦ ?_⟩
  rw [discreteCell2D_apply, abs_mul, abs_of_nonneg (by positivity)]
  have htsum_norm : |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
      g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)| ≤
      ∑' i : ℕ, C * M * Real.exp (-ρ * i) := by
    calc |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
          g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)|
        ≤ ∑' i : ℕ, ‖∫ y : UnitAddTorus (Fin 2),
            g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
              ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (habs p)
      _ ≤ ∑' i : ℕ, C * M * Real.exp (-ρ * i) :=
          (habs p).tsum_le_tsum (fun i ↦ by
            simpa only [Real.norm_eq_abs] using hgen hM hgm hgb hgmean p.1 i p.2) hgeom
  have hgeom_val : ∑' i : ℕ, C * M * Real.exp (-ρ * i) = (C * M) / (1 - Real.exp (-ρ)) := by
    have hlt1 : ‖Real.exp (-ρ)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr hρ_pos
    have heq : (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) =
        fun i : ℕ ↦ (C * M) * (Real.exp (-ρ)) ^ i := funext fun i ↦ by
      rw [← Real.exp_nat_mul, mul_comm (i : ℝ) (-ρ)]
    rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hlt1, div_eq_mul_inv]
  calc (1 / (N : ℝ)) * |∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)|
      ≤ (1 / (N : ℝ)) * ((C * M) / (1 - Real.exp (-ρ))) :=
        mul_le_mul_of_nonneg_left (htsum_norm.trans_eq hgeom_val) (by positivity)
    _ = ((1 / (N : ℝ)) * C / (1 - Real.exp (-ρ))) * M := by ring

private def multiStepKernel2DMap (v : VelocityField 2) (σ dt : ℝ) (k : ℕ) :
    Kernel (SpaceTimeTorus 2) (UnitAddTorus (Fin 2)) :=
  { toFun := fun p ↦ multiStepKernel2D v σ dt p.1 k p.2
    measurable' := by
      induction k with
      | zero =>
        simp_rw [multiStepKernel2D_zero, Kernel.id_apply]
        exact Measure.measurable_dirac.comp measurable_snd
      | succ k ih =>
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have heq : ∀ p : SpaceTimeTorus 2,
            multiStepKernel2D v σ dt p.1 (k + 1) p.2 s =
              ∫⁻ y : UnitAddTorus (Fin 2),
                stepKernel2DMap v σ dt (p.1 + ((k : ℝ) * dt : UnitAddCircle), y) s
                  ∂(multiStepKernel2D v σ dt p.1 k p.2) := fun p ↦ by
          rw [multiStepKernel2D_succ, Kernel.comp_apply' _ _ _ hs]
          refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [stepKernel2D_def, Kernel.comap_apply]
        simp_rw [heq]
        have hstep_meas : Measurable (fun q : SpaceTimeTorus 2 × UnitAddTorus (Fin 2) ↦
            stepKernel2DMap v σ dt (q.1.1 + ((k : ℝ) * dt : UnitAddCircle), q.2) s) :=
          ((stepKernel2DMap v σ dt).measurable_coe hs).comp
            (((measurable_fst.comp measurable_fst).add measurable_const).prodMk measurable_snd)
        let mk : Kernel (SpaceTimeTorus 2) (UnitAddTorus (Fin 2)) :=
          ⟨fun p ↦ multiStepKernel2D v σ dt p.1 k p.2, ih⟩
        have : IsMarkovKernel mk := ⟨fun p ↦
          (inferInstance : IsProbabilityMeasure (multiStepKernel2D v σ dt p.1 k p.2))⟩
        exact hstep_meas.lintegral_kernel_prod_right' (κ := mk) }

private instance instIsMarkovKernelMultiStepKernel2DMap (v : VelocityField 2) (σ dt : ℝ) (k : ℕ) :
    IsMarkovKernel (multiStepKernel2DMap v σ dt k) :=
  ⟨fun p ↦ (inferInstance : IsProbabilityMeasure (multiStepKernel2D v σ dt p.1 k p.2))⟩

/-- Strong measurability of `discreteCell2D` for any measurable `g : SpaceTimeTorus 2 → ℝ`. -/
theorem stronglyMeasurable_discreteCell2D (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    {g : SpaceTimeTorus 2 → ℝ} (hgm : Measurable g) :
    StronglyMeasurable (discreteCell2D v σ N g) := by
  have hterm_sm : ∀ i : ℕ, StronglyMeasurable (fun p : SpaceTimeTorus 2 ↦
      ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)) := fun i ↦ by
    let G : SpaceTimeTorus 2 × UnitAddTorus (Fin 2) → ℝ := fun q ↦
      g (q.1.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), q.2)
    have hGm : StronglyMeasurable G :=
      (hgm.comp (((measurable_fst.comp measurable_fst).add measurable_const).prodMk
        measurable_snd)).stronglyMeasurable
    exact hGm.integral_kernel_prod_right' (κ := multiStepKernel2DMap v σ (1 / (N : ℝ)) i)
  have htsum : StronglyMeasurable (fun p : SpaceTimeTorus 2 ↦
      ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)) :=
    StronglyMeasurable.tsum hterm_sm
  rw [discreteCell2D_def]
  exact stronglyMeasurable_const.mul htsum

/-- Continuity of `discreteCell2D` on `SpaceTimeTorus 2` when `g` is continuous and spatial
mean-zero. -/
theorem continuous_discreteCell2D (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} (hgc : Continuous g) (hgmean : IsMeanZeroSpace 2 g) :
    Continuous (discreteCell2D v σ N g) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgb : ∀ p, |g p| ≤ M := fun p ↦ (Real.norm_eq_abs _ ▸ hM₀ p (mem_univ p)).trans
    (le_max_left _ _)
  have hdt : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr hN)
  obtain ⟨hρ_pos, _, hgen⟩ := decay_expectation_472_of_meanZero v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  have hgeom : Summable (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) :=
    summable_exp_decay_mul hρ_pos
  have hterm_cont : ∀ i : ℕ, Continuous (fun p : SpaceTimeTorus 2 ↦
      ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)) := fun i ↦ by
    cases i with
    | zero =>
      have heq : (fun p : SpaceTimeTorus 2 ↦ ∫ y : UnitAddTorus (Fin 2),
          g (p.1 + ((((0 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 0 p.2)) =
          fun p ↦ g (p.1 + (((0 : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), p.2) := funext fun p ↦ by
        simp only [Nat.cast_zero, multiStepKernel2D_zero, Kernel.id_apply]
        exact integral_dirac _ p.2
      rw [heq]
      exact hgc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    | succ m =>
      have hdens : ∀ p : SpaceTimeTorus 2, (∫ y : UnitAddTorus (Fin 2),
          g (p.1 + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 (m + 1) p.2)) =
          ∫ y : UnitAddTorus (Fin 2),
            g (p.1 + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y) *
              multiStepKernelDensity2D v σ (1 / (N : ℝ)) p.1 (m + 1) p.2 y ∂volume := fun p ↦ by
        rw [multiStepKernel2D_succ_eq_withDensity v hσ hdt p.1 m p.2]
        have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
            ENNReal.ofReal (multiStepKernelDensity2D v σ (1 / (N : ℝ)) p.1 (m + 1) p.2 y)) :=
          ((continuous_multiStepKernelDensity2D_succ v σ (1 / (N : ℝ)) m).comp
            (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
        rw [integral_withDensity_eq_integral_toReal_smul hd_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _),
          mul_comm]
      simp_rw [hdens]
      let F : SpaceTimeTorus 2 → UnitAddTorus (Fin 2) → ℝ := fun p y ↦
        g (p.1 + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y) *
          multiStepKernelDensity2D v σ (1 / (N : ℝ)) p.1 (m + 1) p.2 y
      have hF_cont : Continuous F.uncurry := by
        have hleft : Continuous (fun q : SpaceTimeTorus 2 × UnitAddTorus (Fin 2) ↦
            g (q.1.1 + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), q.2)) :=
          hgc.comp
            (((continuous_fst.comp continuous_fst).add continuous_const).prodMk continuous_snd)
        have hright : Continuous (fun q : SpaceTimeTorus 2 × UnitAddTorus (Fin 2) ↦
            multiStepKernelDensity2D v σ (1 / (N : ℝ)) q.1.1 (m + 1) q.1.2 q.2) :=
          (continuous_multiStepKernelDensity2D_succ v σ (1 / (N : ℝ)) m).comp
            ((continuous_fst.comp continuous_fst).prodMk
              ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        exact hleft.mul hright
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
      refine continuous_of_dominated (F := F) (bound := fun _ ↦ B)
        (fun p ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
        (fun p ↦ Eventually.of_forall fun y ↦ hB (p, y) (mem_univ _))
        (integrable_const B)
        (Eventually.of_forall fun y ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
  have htsum_cont : Continuous (fun p : SpaceTimeTorus 2 ↦
      ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)) :=
    continuous_tsum hterm_cont hgeom fun i p ↦ by
      simpa only [Real.norm_eq_abs] using hgen hM hgc.measurable hgb hgmean p.1 i p.2
  rw [discreteCell2D_def]
  exact continuous_const.mul htsum_cont

private theorem kernel_invariant_integral_integral {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} {μ : Measure α} (hinv : κ.Invariant μ)
    {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∫ x, ∫ y, φ y ∂(κ x) ∂μ = ∫ y, φ y ∂μ := by
  have hcomp : (κ ∘ₖ Kernel.const Unit μ) () = μ := by
    rw [Kernel.comp_const, Kernel.const_apply, hinv.def]
  have hφ' : Integrable φ ((κ ∘ₖ Kernel.const Unit μ) ()) := hcomp.symm ▸ hφ
  have heq := (Kernel.integral_comp hφ').symm
  simp only [Kernel.const_apply] at heq
  rw [heq, hcomp]

private theorem discreteCell2D_swap_kernel (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g)
    (hgb : ∀ p, |g p| ≤ M) (hgmean : IsMeanZeroSpace 2 g) (τ₁ : UnitAddCircle)
    (μ : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure μ] :
    (∫ y : UnitAddTorus (Fin 2), discreteCell2D v σ N g (τ₁, y) ∂μ) =
      (1 / (N : ℝ)) * ∑' i : ℕ, ∫ y : UnitAddTorus (Fin 2),
        (∫ z : UnitAddTorus (Fin 2),
          g (τ₁ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ₁ i y)) ∂μ := by
  obtain ⟨hρ_pos, _, hgen⟩ := decay_expectation_472_of_meanZero v hσ hN
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  let F : ℕ → UnitAddTorus (Fin 2) → ℝ := fun i y ↦
    ∫ z : UnitAddTorus (Fin 2),
      g (τ₁ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ₁ i y)
  have hF_int : ∀ i : ℕ, Integrable (F i) μ := fun i ↦ by
    refine .of_bound ?_ M (Eventually.of_forall fun y ↦ ?_)
    · have hgm' : StronglyMeasurable (fun z : UnitAddTorus (Fin 2) ↦
          g (τ₁ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)) :=
        (hgm.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      exact hgm'.integral_kernel.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦
          g (τ₁ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z))
          (multiStepKernel2D v σ (1 / (N : ℝ)) τ₁ i y) :=
        .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
          (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hgb _)
      have hmono := integral_mono hint.abs (integrable_const M) fun z ↦ hgb _
      simpa [measure_univ] using hmono
  have hgeom : Summable (fun i : ℕ ↦ C * M * Real.exp (-ρ * i)) :=
    summable_exp_decay_mul hρ_pos
  have hF_sum : Summable (fun i : ℕ ↦ ∫ y : UnitAddTorus (Fin 2), ‖F i y‖ ∂μ) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hmono := integral_mono (hF_int i).norm (integrable_const (C * M * Real.exp (-ρ * i)))
      fun y ↦ by simpa only [Real.norm_eq_abs] using hgen hM hgm hgb hgmean τ₁ i y
    simpa [measure_univ] using hmono
  simp_rw [discreteCell2D_apply]
  rw [integral_const_mul, integral_tsum_of_summable_integral_norm hF_int hF_sum]

/-- Spatial zero-mean property `IsMeanZeroSpace 2 (discreteCell2D v σ N g)` for any bounded
measurable spatial-mean-zero `g`. -/
theorem discreteCell2D_meanZero (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g) (hgb : ∀ p, |g p| ≤ M)
    (hgmean : IsMeanZeroSpace 2 g) :
    IsMeanZeroSpace 2 (discreteCell2D v σ N g) := by
  rw [isMeanZeroSpace_iff]
  intro τ
  rw [discreteCell2D_swap_kernel v hσ hN hM hgm hgb hgmean τ volume]
  have hterm0 : ∀ i : ℕ, ∫ y : UnitAddTorus (Fin 2),
      (∫ z : UnitAddTorus (Fin 2),
        g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i y)) ∂volume = 0 := fun i ↦ by
    set τi : UnitAddCircle := τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle)
    have hint_g : Integrable (fun z : UnitAddTorus (Fin 2) ↦ g (τi, z))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hgb (τi, z))
    exact (kernel_invariant_integral_integral
      (multiStepKernel2D_invariant_volume v σ (1 / (N : ℝ)) τ i) hint_g).trans
        (isMeanZeroSpace_iff.mp hgmean τi)
  simp_rw [hterm0]
  simp

/-- **Discrete cell equation (line 490)**: `discreteCell2D v σ N g` solves
$w = I_{\Delta t} w + \Delta t \, g(\tau + \frac{\Delta t}{2}, x)$ for $\Delta t = 1/N$. -/
theorem discreteCell2D_eq (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g) (hgb : ∀ p, |g p| ≤ M)
    (hgmean : IsMeanZeroSpace 2 g) (p : SpaceTimeTorus 2) :
    discreteCell2D v σ N g p =
      flowOp2D v σ (1 / (N : ℝ)) (discreteCell2D v σ N g) p +
        (1 / (N : ℝ)) * g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) := by
  have hsum_pkg := summable_discreteCell2D v hσ hN hM hgm hgb hgmean
  have hsum_p := hsum_pkg.2.1 p
  have hw_sm := stronglyMeasurable_discreteCell2D v σ N hgm
  have hw_bdd := hsum_pkg.2.2
  rcases p with ⟨τ, x⟩
  rw [flowOp2D_eq_integral_stepKernel2D v σ (1 / (N : ℝ)) hw_sm hw_bdd τ x]
  have hswap := discreteCell2D_swap_kernel v hσ hN hM hgm hgb hgmean
    (τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) (stepKernel2D v σ (1 / (N : ℝ)) τ x)
  have hsplit := hsum_p.tsum_eq_zero_add
  have hterm0 : (∫ y : UnitAddTorus (Fin 2),
      g (τ + ((((0 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
        ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ 0 x)) =
      g (τ + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), x) := by
    simp only [Nat.cast_zero, zero_add, multiStepKernel2D_zero, Kernel.id_apply]
    rw [integral_dirac _ x]
    congr 2; congr 2; ring
  have htail : ∀ i : ℕ,
      (∫ y : UnitAddTorus (Fin 2),
        g (τ + ((((i + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ (i + 1) x)) =
      ∫ y : UnitAddTorus (Fin 2),
        (∫ z : UnitAddTorus (Fin 2),
          g ((τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) +
              ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ))
              (τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) i y))
        ∂(stepKernel2D v σ (1 / (N : ℝ)) τ x) := fun i ↦ by
    have htime : τ + ((((i + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) =
        (τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) +
          ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) := by
      push_cast
      rw [show ((i : ℝ) + 1 + 1 / 2) * (1 / (N : ℝ)) =
          1 / (N : ℝ) + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) by ring,
        QuotientAddGroup.mk_add, add_assoc]
    have hadd : multiStepKernel2D v σ (1 / (N : ℝ)) τ (i + 1) x =
        (multiStepKernel2D v σ (1 / (N : ℝ)) (τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) i ∘ₖ
          stepKernel2D v σ (1 / (N : ℝ)) τ) x := by
      rw [add_comm i 1, multiStepKernel2D_add]
      simp [one_mul]
    have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        g ((τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) +
          ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z))
        ((multiStepKernel2D v σ (1 / (N : ℝ)) (τ + ((1 / (N : ℝ) : ℝ) : UnitAddCircle)) i ∘ₖ
          stepKernel2D v σ (1 / (N : ℝ)) τ) x) :=
      .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hgb _)
    simp_rw [htime]
    rw [hadd]
    exact Kernel.integral_comp hint
  rw [discreteCell2D_apply, hsplit, hterm0, tsum_congr htail, mul_add, ← hswap, add_comm]

/-- Iterating `(490)` $N$ times reduces `discreteCell2D v σ N g` to the finite $N$-step sum plus
the 1-period operator `periodOp2D`. -/
theorem discreteCell2D_eq_finiteSum_add_periodOp2D (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g)
    (hgb : ∀ p, |g p| ≤ M) (hgmean : IsMeanZeroSpace 2 g)
    (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    discreteCell2D v σ N g (τ, x) =
      (1 / (N : ℝ)) * (∑ i ∈ Finset.range N,
        ∫ y : UnitAddTorus (Fin 2),
          g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)) +
        periodOp2D v σ N τ (fun y ↦ discreteCell2D v σ N g (τ, y)) x := by
  have hsum_pkg := summable_discreteCell2D v hσ hN hM hgm hgb hgmean
  have hsum_p := hsum_pkg.2.1 (τ, x)
  have hper_time : τ + (((N : ℕ) : ℝ) * (1 / (N : ℝ)) : UnitAddCircle) = τ := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h1 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hN0]
    rw [h1, AddCircle.coe_period 1, add_zero]
  have hswap := discreteCell2D_swap_kernel v hσ hN hM hgm hgb hgmean τ
    (periodKernel2D v σ N τ x)
  rw [← periodOp2D_apply] at hswap
  have htail : ∀ i : ℕ,
      (∫ y : UnitAddTorus (Fin 2),
        g (τ + ((((i + N : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ (i + N) x)) =
      ∫ y : UnitAddTorus (Fin 2),
        (∫ z : UnitAddTorus (Fin 2),
          g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i y))
        ∂(periodKernel2D v σ N τ x) := fun i ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have htime : τ + ((((i + N : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) =
        τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) := by
      push_cast
      have hadd1 : ((i : ℝ) + (N : ℝ) + 1 / 2) * (1 / (N : ℝ)) =
          1 + ((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) := by field_simp [hN0]; ring
      rw [hadd1, QuotientAddGroup.mk_add, AddCircle.coe_period 1, zero_add]
    have hadd : multiStepKernel2D v σ (1 / (N : ℝ)) τ (i + N) x =
        (multiStepKernel2D v σ (1 / (N : ℝ)) τ i ∘ₖ periodKernel2D v σ N τ) x := by
      rw [add_comm i N, multiStepKernel2D_add, hper_time, periodKernel2D_def]
    have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), z))
        ((multiStepKernel2D v σ (1 / (N : ℝ)) τ i ∘ₖ periodKernel2D v σ N τ) x) :=
      .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hgb _)
    simp_rw [htime]
    rw [hadd]
    exact Kernel.integral_comp hint
  rw [discreteCell2D_apply, ← hsum_p.sum_add_tsum_nat_add N, tsum_congr htail, mul_add, ← hswap]

private theorem flowOp2D_sub (v : VelocityField 2) (σ dt : ℝ)
    {φ ψ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ) {M₁ : ℝ} (hφb : ∀ p, |φ p| ≤ M₁)
    (hψm : StronglyMeasurable ψ) {M₂ : ℝ} (hψb : ∀ p, |ψ p| ≤ M₂) (p : SpaceTimeTorus 2) :
    flowOp2D v σ dt (fun q ↦ φ q - ψ q) p = flowOp2D v σ dt φ p - flowOp2D v σ dt ψ p := by
  have hint1 : Integrable φ (spaceTimeStepKernel2D v σ dt p) :=
    .of_bound hφm.aestronglyMeasurable M₁
      (Eventually.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hφb q)
  have hint2 : Integrable ψ (spaceTimeStepKernel2D v σ dt p) :=
    .of_bound hψm.aestronglyMeasurable M₂
      (Eventually.of_forall fun q ↦ by simpa only [Real.norm_eq_abs] using hψb q)
  rw [flowOp2D_apply, flowOp2D_apply, flowOp2D_apply]
  exact integral_sub hint1 hint2

/-- **Uniqueness in $\mathcal{B}_0(\mathbb{T} \times \mathbb{T}^2)$ (`lem:existenceofcellpro`)**:
any bounded strongly measurable spatial-mean-zero function satisfying the discrete cell equation
(line 490) coincides with
`discreteCell2D v σ N g`. -/
theorem discreteCell2D_unique (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hgm : Measurable g) (hgb : ∀ p, |g p| ≤ M)
    (hgmean : IsMeanZeroSpace 2 g)
    {w : SpaceTimeTorus 2 → ℝ} (hwm : StronglyMeasurable w) {Mw : ℝ} (hwb : ∀ p, |w p| ≤ Mw)
    (hwmean : IsMeanZeroSpace 2 w)
    (hweq : ∀ p : SpaceTimeTorus 2,
      w p = flowOp2D v σ (1 / (N : ℝ)) w p +
        (1 / (N : ℝ)) * g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)) :
    w = discreteCell2D v σ N g := by
  have hc_pkg := summable_discreteCell2D v hσ hN hM hgm hgb hgmean
  have hc_sm := stronglyMeasurable_discreteCell2D v σ N hgm
  have hc_bdd := hc_pkg.2.2
  have hc_mean := discreteCell2D_meanZero v hσ hN hM hgm hgb hgmean
  set δ : ℝ := (2 * π * (σ ^ 2 / N))⁻¹ * Real.exp (-(N : ℝ) / σ ^ 2)
  set ρ : ℝ := Real.log (1 / (1 - δ)) / N
  set C : ℝ := 2 / (1 - δ)
  set Mc : ℝ := ((1 / (N : ℝ)) * C / (1 - Real.exp (-ρ))) * M
  let d : SpaceTimeTorus 2 → ℝ := fun p ↦ w p - discreteCell2D v σ N g p
  have hdm : StronglyMeasurable d := hwm.sub hc_sm
  have hdb : ∀ p, |d p| ≤ Mw + Mc := fun p ↦
    (abs_sub _ _).trans (add_le_add (hwb p) (hc_bdd p))
  have hd_fix : flowOp2D v σ (1 / (N : ℝ)) d = d := by
    ext p
    have heq1 := hweq p
    have heq2 := discreteCell2D_eq v hσ hN hM hgm hgb hgmean p
    dsimp only [d]
    rw [flowOp2D_sub v σ (1 / (N : ℝ)) hwm hwb hc_sm hc_bdd p]
    linarith
  have hd_pow : (flowOp2D v σ (1 / (N : ℝ)))^[N] d = d := by
    have hit : ∀ k : ℕ, (flowOp2D v σ (1 / (N : ℝ)))^[k] d = d := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hd_fix]
    exact hit N
  obtain ⟨c, -, -, hdc⟩ := (theorem_4_1_c v hσ hN hdm hdb).mp hd_pow
  ext ⟨τ, x⟩
  have hzero_int : ∫ y : UnitAddTorus (Fin 2), d (τ, y) ∂volume = 0 := by
    have hiw : Integrable (fun y : UnitAddTorus (Fin 2) ↦ w (τ, y)) volume :=
      .of_bound (hwm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        Mw (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hwb (τ, y))
    have hic : Integrable (fun y : UnitAddTorus (Fin 2) ↦ discreteCell2D v σ N g (τ, y)) volume :=
      .of_bound (hc_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        Mc (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hc_bdd (τ, y))
    change ∫ y : UnitAddTorus (Fin 2), (w (τ, y) - discreteCell2D v σ N g (τ, y)) ∂volume = 0
    rw [integral_sub hiw hic, isMeanZeroSpace_iff.mp hwmean τ,
      isMeanZeroSpace_iff.mp hc_mean τ, sub_zero]
  have hc0 : c τ = 0 := by
    have hconst : ∫ y : UnitAddTorus (Fin 2), d (τ, y) ∂volume = c τ := by
      simp_rw [hdc]
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    exact hconst.symm.trans hzero_int
  have hd0 : d (τ, x) = 0 := (hdc τ x).trans hc0
  exact sub_eq_zero.mp hd0

end DiscreteCellExistence

end Papers.arxiv_2106_00953
