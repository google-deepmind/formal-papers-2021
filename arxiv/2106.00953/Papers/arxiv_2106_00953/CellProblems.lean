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

public import Papers.arxiv_2106_00953.CellProblemsSmooth
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Discrete Cell Problem Lemma 4.5 (`lem:existenceofcellpro`) and Remarks 4.1–4.2

This module assembles the Section 4.2 (`sec:ProbabilisticProof`) results and Remarks 4.1–
4.2 from `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):

1. **Lemma 4.5 (`lem:existenceofcellpro`)**: `discreteCell2D_lemma` (for general smooth
   spatial-mean-zero data `g`) and `lemma_existenceofcellpro` (for `discreteCell1 v σ N`),
   bundling joint $C^\infty$ regularity, spatial zero mean, the discrete cell equation (line 490),
   and uniqueness in $\mathcal{B}_0(\mathbb{T} \times \mathbb{T}^2)$.
2. **Time-independent simplification (line 531, Remark 4.2)**: `IsTimeIndepSpaceTime`,
   `discreteCell1_timeIndep`, the Markov-kernel form `discreteCell1_timeIndep_stepKernel_eq`, and
   the pathwise conditional-expectation form `discreteCell1_timeIndep_condExp_eq` along
   `schemePath2D`.
3. **Remark 4.1 coordinate-dependence discrepancy**: `remark_4_1_x1_dependence_counterexample`
   exhibits a smooth separable-Hamiltonian `VelocityField 2` for which `discreteCell1 v 1 1`
   genuinely depends on $x_1$.
4. **Shifted second-component velocity approximation (Remark 4.4)**: `abs_shiftedVel2_sub_le`
   and `supNorm_shiftedVel2_sub_le` establishing $|\tilde v_2 - v_2| = \mathcal{O}(\Delta t)$
   uniformly on `SpaceTimeTorus 2`.

## Main declarations

* `Papers.«arxiv-2106.00953».discreteCell2D_lemma`,
  `Papers.«arxiv-2106.00953».lemma_existenceofcellpro`
* `Papers.«arxiv-2106.00953».IsTimeIndepSpaceTime`,
  `Papers.«arxiv-2106.00953».discreteCell1_timeIndep`,
  `Papers.«arxiv-2106.00953».discreteCell1_timeIndep_stepKernel_eq`,
  `Papers.«arxiv-2106.00953».discreteCell1_timeIndep_condExp_eq`
* `Papers.«arxiv-2106.00953».remark_4_1_x1_dependence_counterexample`
* `Papers.«arxiv-2106.00953».abs_shiftedVel2_sub_le`,
  `Papers.«arxiv-2106.00953».supNorm_shiftedVel2_sub_le`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.2 (`sec:ProbabilisticProof`), Lemma 4.5 (`lem:existenceofcellpro`, line 490), and
  line 531 (Remark 4.2 after Lemma 4.5).
* Remark 4.4 on $\tilde v_2$ at the end of Section 4.4 (lines 743–745).

## Formalization notes

* Remark 4.1 (line 526 of `TDFlows-JSCV6.tex`) states that $\hat v_{1,N}$ only depends on the
  second component $x_2$; in general, the symplectic Euler update for $x_2^n$ depends on
  $x_1^{n-1}$ through $v_2$, so $\hat v_{1,N}(\tau, x_1, x_2)$ depends on $x_1$ as well
  (`remark_4_1_x1_dependence_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Lemma 4.5 (`lem:existenceofcellpro`) -/

section Lemma4_2

/-- General form of **Lemma 4.5 (`lem:existenceofcellpro`)**: for any smooth spatial-mean-zero
function `g : SpaceTimeTorus 2 → ℝ`, `σ ≠ 0`, and `0 < N`, `discreteCell2D v σ N g` is the unique
bounded strongly measurable spatial-mean-zero solution to the discrete cell equation (line 490)
and is jointly $C^\infty$. -/
theorem discreteCell2D_lemma (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 0 < N)
    {g : SpaceTimeTorus 2 → ℝ} (hg : IsSmoothSpaceTime 2 g) (hgmean : IsMeanZeroSpace 2 g) :
    IsSmoothSpaceTime 2 (discreteCell2D v σ N g) ∧
    IsMeanZeroSpace 2 (discreteCell2D v σ N g) ∧
    (∀ p : SpaceTimeTorus 2,
      discreteCell2D v σ N g p =
        flowOp2D v σ (1 / (N : ℝ)) (discreteCell2D v σ N g) p +
          (1 / (N : ℝ)) * g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)) ∧
    (∀ (w : SpaceTimeTorus 2 → ℝ), StronglyMeasurable w → (∃ Mw, ∀ p, |w p| ≤ Mw) →
      IsMeanZeroSpace 2 w →
      (∀ p : SpaceTimeTorus 2,
        w p = flowOp2D v σ (1 / (N : ℝ)) w p +
          (1 / (N : ℝ)) * g (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)) →
      w = discreteCell2D v σ N g) := by
  obtain ⟨M, _, hgb⟩ := hg.exists_abs_le
  refine ⟨isSmoothSpaceTime_discreteCell2D v hσ hN hg hgmean,
    discreteCell2D_meanZero v hσ hN (abs_nonneg _ |>.trans (hgb (0, 0))) hg.measurable hgb hgmean,
    fun p ↦ discreteCell2D_eq v hσ hN (abs_nonneg _ |>.trans (hgb (0, 0))) hg.measurable hgb
      hgmean p,
    fun w hwm ⟨Mw, hwb⟩ hwmean hweq ↦ discreteCell2D_unique v hσ hN
      (abs_nonneg _ |>.trans (hgb (0, 0))) hg.measurable hgb hgmean hwm hwb hwmean hweq⟩

/-- **Lemma 4.5 (`lem:existenceofcellpro`)**: `discreteCell1 v σ N` ($\hat v_{1,N}$) is the
unique solution in $\mathcal{B}_0(\mathbb{T} \times \mathbb{T}^2)$ to the discrete cell equation
(line 490), $\hat v_{1,N} = I_{1/N} \hat v_{1,N} + \frac{1}{N} v_1(\tau + \frac{1}{2N}, x)$,
and is jointly $C^\infty$ on `SpaceTimeTorus 2`. -/
theorem lemma_existenceofcellpro (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    IsSmoothSpaceTime 2 (discreteCell1 v σ N) ∧
    IsMeanZeroSpace 2 (discreteCell1 v σ N) ∧
    (∀ p : SpaceTimeTorus 2,
      discreteCell1 v σ N p =
        flowOp2D v σ (1 / (N : ℝ)) (discreteCell1 v σ N) p +
          (1 / (N : ℝ)) * v.val 0 (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)) ∧
    (∀ (w : SpaceTimeTorus 2 → ℝ), StronglyMeasurable w → (∃ Mw, ∀ p, |w p| ≤ Mw) →
      IsMeanZeroSpace 2 w →
      (∀ p : SpaceTimeTorus 2,
        w p = flowOp2D v σ (1 / (N : ℝ)) w p +
          (1 / (N : ℝ)) * v.val 0 (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2)) →
      w = discreteCell1 v σ N) := by
  simpa only [discreteCell1_def] using
    discreteCell2D_lemma v hσ hN (v.smooth 0) (v.meanZero 0)

end Lemma4_2

/-! ### 2. Time-Independent Simplification (line 531, Remark 4.2) -/

section TimeIndependentSimplification

/-- Time-independence predicate on `SpaceTimeTorus 2`: `f (τ₁, x) = f (τ₂, x)` for all
`τ₁ τ₂ : UnitAddCircle` and `x : UnitAddTorus (Fin 2)`. -/
def IsTimeIndepSpaceTime (f : SpaceTimeTorus 2 → ℝ) : Prop :=
  ∀ (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 2)), f (τ₁, x) = f (τ₂, x)

/-- Definitional unfolding of `IsTimeIndepSpaceTime`. -/
theorem isTimeIndepSpaceTime_def (f : SpaceTimeTorus 2 → ℝ) :
    IsTimeIndepSpaceTime f =
      (∀ (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 2)), f (τ₁, x) = f (τ₂, x)) := by
  rfl

/-- Characterization of `IsTimeIndepSpaceTime`. -/
@[simp] theorem isTimeIndepSpaceTime_iff {f : SpaceTimeTorus 2 → ℝ} :
    IsTimeIndepSpaceTime f ↔
      ∀ (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 2)), f (τ₁, x) = f (τ₂, x) := by
  rfl

private theorem torusStepDet2D_timeIndep (v : VelocityField 2) (dt : ℝ)
    (hv0 : IsTimeIndepSpaceTime (v.val 0)) (hv1 : IsTimeIndepSpaceTime (v.val 1))
    (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    torusStepDet2D v dt τ₁ x = torusStepDet2D v dt τ₂ x := by
  ext i
  fin_cases i
  · change torusStepDet2D v dt τ₁ x 0 = torusStepDet2D v dt τ₂ x 0
    simp only [torusStepDet2D_zero, hv0 _ (τ₂ + ((dt / 2 : ℝ) : UnitAddCircle)) x]
  · change torusStepDet2D v dt τ₁ x 1 = torusStepDet2D v dt τ₂ x 1
    simp only [torusStepDet2D_one, torusStepDet2D_zero,
      hv0 (τ₁ + ((dt / 2 : ℝ) : UnitAddCircle)) (τ₂ + ((dt / 2 : ℝ) : UnitAddCircle)) x,
      hv1 (τ₁ + ((dt / 2 : ℝ) : UnitAddCircle)) (τ₂ + ((dt / 2 : ℝ) : UnitAddCircle))]

/-- Time-independence of `stepKernel2D` when both velocity components are time-independent. -/
theorem stepKernel2D_timeIndep (v : VelocityField 2) (σ dt : ℝ)
    (hv0 : IsTimeIndepSpaceTime (v.val 0)) (hv1 : IsTimeIndepSpaceTime (v.val 1))
    (τ₁ τ₂ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    stepKernel2D v σ dt τ₁ x = stepKernel2D v σ dt τ₂ x := by
  rw [stepKernel2D_apply, stepKernel2D_apply, torusStepDet2D_timeIndep v dt hv0 hv1 τ₁ τ₂ x]

/-- Time-independence of `multiStepKernel2D` when both velocity components are time-independent. -/
theorem multiStepKernel2D_timeIndep (v : VelocityField 2) (σ dt : ℝ)
    (hv0 : IsTimeIndepSpaceTime (v.val 0)) (hv1 : IsTimeIndepSpaceTime (v.val 1))
    (τ₁ τ₂ : UnitAddCircle) (k : ℕ) (x : UnitAddTorus (Fin 2)) :
    multiStepKernel2D v σ dt τ₁ k x = multiStepKernel2D v σ dt τ₂ k x := by
  induction k generalizing x with
  | zero => rw [multiStepKernel2D_zero, multiStepKernel2D_zero]
  | succ k ih =>
    have hk_eq : multiStepKernel2D v σ dt τ₁ k = multiStepKernel2D v σ dt τ₂ k := by
      ext y s _; exact congrArg (fun μ : Measure _ ↦ μ s) (ih y)
    have hstep_eq : stepKernel2D v σ dt (τ₁ + ((k : ℝ) * dt : UnitAddCircle)) =
        stepKernel2D v σ dt (τ₂ + ((k : ℝ) * dt : UnitAddCircle)) := by
      ext y s _; exact congrArg (fun μ : Measure _ ↦ μ s)
        (stepKernel2D_timeIndep v σ dt hv0 hv1 _ _ y)
    rw [multiStepKernel2D_succ, multiStepKernel2D_succ, hk_eq, hstep_eq]

/-- Time-independence of `discreteCell2D v σ N g` when `v` and `g` are time-independent. -/
theorem discreteCell2D_timeIndep (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    {g : SpaceTimeTorus 2 → ℝ} (hv0 : IsTimeIndepSpaceTime (v.val 0))
    (hv1 : IsTimeIndepSpaceTime (v.val 1)) (hg : IsTimeIndepSpaceTime g) :
    IsTimeIndepSpaceTime (discreteCell2D v σ N g) := fun τ₁ τ₂ x ↦ by
  simp only [discreteCell2D_apply]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [multiStepKernel2D_timeIndep v σ (1 / (N : ℝ)) hv0 hv1 τ₁ τ₂ i x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ hg _ _ y)

/-- Time-independence of `discreteCell1 v σ N` for time-independent velocity fields. -/
theorem discreteCell1_timeIndep (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (hv0 : IsTimeIndepSpaceTime (v.val 0)) (hv1 : IsTimeIndepSpaceTime (v.val 1)) :
    IsTimeIndepSpaceTime (discreteCell1 v σ N) := by
  rw [discreteCell1_def]
  exact discreteCell2D_timeIndep v σ N hv0 hv1 hv0

/-- **Time-independent identity (line 531, Markov-kernel form)**: when `v` is time-independent,
the discrete cell equation (line 490) simplifies to
`∫ y, discreteCell1 v σ N (0, y) ∂(stepKernel2D v σ (1/N) 0 x) - discreteCell1 v σ N (0, x)`
`= -(1/N) * v₁(0, x)`. -/
theorem discreteCell1_timeIndep_stepKernel_eq (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (hv0 : IsTimeIndepSpaceTime (v.val 0))
    (hv1 : IsTimeIndepSpaceTime (v.val 1)) (x : UnitAddTorus (Fin 2)) :
    (∫ y : UnitAddTorus (Fin 2), discreteCell1 v σ N (0, y)
        ∂(stepKernel2D v σ (1 / (N : ℝ)) 0 x)) - discreteCell1 v σ N (0, x) =
      -(1 / (N : ℝ)) * v.val 0 (0, x) := by
  have hcell := lemma_existenceofcellpro v hσ hN
  have hw_sm : StronglyMeasurable (discreteCell1 v σ N) := hcell.1.measurable.stronglyMeasurable
  obtain ⟨M, _, hwb⟩ := hcell.1.exists_abs_le
  have h490 := hcell.2.2.1 (0, x)
  rw [flowOp2D_eq_integral_stepKernel2D v σ (1 / (N : ℝ)) hw_sm hwb 0 x] at h490
  have hindep_int : (∫ y : UnitAddTorus (Fin 2),
      discreteCell1 v σ N ((0 : UnitAddCircle) + ((1 / (N : ℝ) : ℝ) : UnitAddCircle), y)
        ∂(stepKernel2D v σ (1 / (N : ℝ)) 0 x)) =
      ∫ y : UnitAddTorus (Fin 2), discreteCell1 v σ N (0, y)
        ∂(stepKernel2D v σ (1 / (N : ℝ)) 0 x) :=
    integral_congr_ae (Eventually.of_forall fun y ↦
      discreteCell1_timeIndep v σ N hv0 hv1 _ 0 y)
  have hv_time : v.val 0 ((0 : UnitAddCircle) + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), x) =
      v.val 0 (0, x) := hv0 _ 0 x
  dsimp only at h490
  rw [hindep_int, hv_time] at h490
  linarith

/-- $\sigma$-algebra generated by the first `n` Gaussian increments `ξ 0, ..., ξ (n - 1)`. -/
@[instance_reducible]
def noisePrefixFiltration (n : ℕ) : MeasurableSpace (ℕ → Fin 2 → ℝ) :=
  MeasurableSpace.comap (fun (ξ : ℕ → Fin 2 → ℝ) (i : Finset.range n) ↦ ξ i.1) inferInstance

private theorem noisePrefixFiltration_le (n : ℕ) :
    noisePrefixFiltration n ≤ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)) :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).comap_le

private theorem schemePath2D_prefix_factor (v : VelocityField 2) (σ dt : ℝ) (x₀ : Fin 2 → ℝ)
    (n : ℕ) :
    ∃ g : (Finset.range n → Fin 2 → ℝ) → (Fin 2 → ℝ), Measurable g ∧
      ∀ ξ : ℕ → Fin 2 → ℝ,
        schemePath2D v σ dt ξ x₀ n = g (fun i : Finset.range n ↦ ξ i.1) := by
  let ext : (Finset.range n → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ := fun η k ↦
    if hk : k ∈ Finset.range n then η ⟨k, hk⟩ else 0
  have hext_meas : Measurable ext := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    dsimp only [ext]
    split_ifs with hk
    · exact measurable_pi_apply (⟨k, hk⟩ : Finset.range n)
    · exact measurable_const
  refine ⟨fun η ↦ schemePath2D v σ dt (ext η) x₀ n, ?_, fun ξ ↦ ?_⟩
  · simp_rw [schemePath2D_def]
    exact (measurable_schemePath2DFrom v σ dt 0 x₀ n).comp hext_meas
  · have hagree : ∀ m ≤ n, schemePath2D v σ dt ξ x₀ m =
        schemePath2D v σ dt (ext fun i : Finset.range n ↦ ξ i.1) x₀ m := fun m hm ↦ by
      induction m with
      | zero => simp [schemePath2D_zero]
      | succ m ih =>
        have hm_lt : m < n := Nat.lt_of_succ_le hm
        have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr hm_lt
        simp only [schemePath2D_succ, ih hm_lt.le]
        have hξm : (ext fun i : Finset.range n ↦ ξ i.1) m = ξ m := by
          dsimp only [ext]; simp [hm_mem]
        rw [hξm]
    exact hagree n le_rfl

/-- **Time-independent identity (line 531, conditional-expectation form)**: for time-independent
velocity fields, along
the scheme trajectory `X^n = schemePath2D v σ (1/N) ξ x₀ n` and the filtration
$\mathcal{F}_n = \sigma(\xi_0, \dots, \xi_{n-1})$,
`𝔼[v̂_{1,N}(X^{n+1}) | ℱ_n] - v̂_{1,N}(X^n) = -Δt v_1(X^n)` almost surely. -/
theorem discreteCell1_timeIndep_condExp_eq (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) (hv0 : IsTimeIndepSpaceTime (v.val 0))
    (hv1 : IsTimeIndepSpaceTime (v.val 1)) (x₀ : Fin 2 → ℝ) (n : ℕ) :
    MeasureTheory.condExp (noisePrefixFiltration n)
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D))
        (fun ξ ↦ discreteCell1 v σ N
          (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ (n + 1)))) -
      (fun ξ ↦ discreteCell1 v σ N
        (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n))) =ᵐ[
          Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)]
      fun ξ ↦ -(1 / (N : ℝ)) *
        v.val 0 (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n)) := by
  let probP : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ stdGaussian2D)
  have hm : noisePrefixFiltration n ≤ (inferInstance : MeasurableSpace (ℕ → Fin 2 → ℝ)) :=
    noisePrefixFiltration_le n
  have hcell := lemma_existenceofcellpro v hσ hN
  obtain ⟨M, _, hwb⟩ := hcell.1.exists_abs_le
  have hc_cont := hcell.1.continuous
  obtain ⟨gp, hgp_meas, hgp_eq⟩ := schemePath2D_prefix_factor v σ (1 / (N : ℝ)) x₀ n
  let prefixMap : (ℕ → Fin 2 → ℝ) → (Finset.range n → Fin 2 → ℝ) :=
    fun ξ i ↦ ξ i.1
  have hprefix_meas : Measurable[noisePrefixFiltration n] prefixMap :=
    comap_measurable prefixMap
  have hXn_meas : Measurable[noisePrefixFiltration n]
      (fun ξ ↦ schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n) := by
    have heq : (fun ξ ↦ schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n) = gp ∘ prefixMap :=
      funext hgp_eq
    rw [heq]
    exact hgp_meas.comp hprefix_meas
  let lhsFun : (ℕ → Fin 2 → ℝ) → ℝ := fun ξ ↦
    discreteCell1 v σ N (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ (n + 1)))
  let rhsFun : (ℕ → Fin 2 → ℝ) → ℝ := fun ξ ↦
    discreteCell1 v σ N (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n)) -
      (1 / (N : ℝ)) * v.val 0 (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n))
  have hlhs_int : Integrable lhsFun probP := by
    refine .of_bound ?_ M (Eventually.of_forall fun ξ ↦ ?_)
    · have hlhs_meas : Measurable lhsFun := by
        dsimp only [lhsFun]
        simp_rw [schemePath2D_def]
        exact hc_cont.measurable.comp (measurable_spaceTimeLift.comp (measurable_const.prodMk
          (measurable_schemePath2DFrom v σ (1 / (N : ℝ)) 0 x₀ (n + 1))))
      exact hlhs_meas.aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hwb _
  have hrhs_meas : Measurable[noisePrefixFiltration n] rhsFun := by
    have hst : Measurable[noisePrefixFiltration n]
        (fun ξ ↦ spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n)) :=
      measurable_spaceTimeLift.comp (measurable_const.prodMk hXn_meas)
    exact (hc_cont.measurable.comp hst).sub
      (measurable_const.mul ((v.smooth 0).measurable.comp hst))
  have hrhs_int : ∀ s : Set (ℕ → Fin 2 → ℝ), MeasurableSet[noisePrefixFiltration n] s →
      probP s < ⊤ → IntegrableOn rhsFun s probP := fun s _ _ ↦ by
    obtain ⟨M0, _, hM0⟩ := (v.smooth 0).exists_abs_le
    have hbound : ∀ ξ, ‖rhsFun ξ‖ ≤ M + (1 / (N : ℝ)) * M0 := fun ξ ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hwb _) ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (hM0 _) (by positivity)
    exact (Integrable.of_bound (hrhs_meas.mono hm le_rfl).aestronglyMeasurable
      (M + (1 / (N : ℝ)) * M0) (Eventually.of_forall hbound)).integrableOn
  have hind : IndepFun prefixMap (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ n) probP := by
    have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdGaussian2D) (X := fun _ ζ ↦ ζ)
      (fun _ ↦ measurable_id)
    have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) := by
      simp [Finset.disjoint_singleton_right]
    have hpair := hi.indepFun_finset (Finset.range n) {n} hdisj (fun _ ↦ measurable_pi_apply _)
    let ψ : (({n} : Finset ℕ) → Fin 2 → ℝ) → Fin 2 → ℝ := fun η ↦
      η ⟨n, Finset.mem_singleton_self n⟩
    have hψm : Measurable ψ :=
      measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
    exact hpair.comp measurable_id hψm
  have hprod_law : probP.map (fun ξ ↦ (prefixMap ξ, ξ n)) =
      (probP.map prefixMap).prod stdGaussian2D := by
    have hp1 : Measurable prefixMap := hprefix_meas.mono hm le_rfl
    have hp2 : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ ξ n) := measurable_pi_apply n
    rw [hind.map_prod_eq_prod_map_map hp1.aemeasurable hp2.aemeasurable,
      Measure.infinitePi_map_eval]
  have hrhs_eq : ∀ s : Set (ℕ → Fin 2 → ℝ), MeasurableSet[noisePrefixFiltration n] s →
      probP s < ⊤ → ∫ ξ in s, rhsFun ξ ∂probP = ∫ ξ in s, lhsFun ξ ∂probP := fun s hs _ ↦ by
    obtain ⟨t, ht, rfl⟩ := hs
    have hF_eq : ∀ (η : Finset.range n → Fin 2 → ℝ) (ζ : Fin 2 → ℝ),
        discreteCell1 v σ N (spaceTimeLift 0 (liftStep2D v σ (1 / (N : ℝ))
          ((n : ℝ) * (1 / (N : ℝ))) ζ (gp η))) =
        discreteCell1 v σ N (0, torusStepDet2D v (1 / (N : ℝ)) 0
          (fun j ↦ (gp η j : UnitAddCircle)) +
            fun j ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * ζ j : ℝ) : UnitAddCircle)) := fun η ζ ↦ by
      rw [spaceTimeLift_apply]
      refine congrArg (discreteCell1 v σ N) (Prod.ext (AddCircle.coe_zero _) (funext fun j ↦ ?_))
      dsimp only
      rw [Pi.add_apply, liftStep2D_apply, QuotientAddGroup.mk_add]
      have hdet := congrFun (torusStepDet2D_coe v (1 / (N : ℝ)) ((n : ℝ) * (1 / (N : ℝ)))
        (gp η)) j
      rw [← hdet, torusStepDet2D_timeIndep v (1 / (N : ℝ)) hv0 hv1 _ 0 _]
    let Φ : (Finset.range n → Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦
      t.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        discreteCell1 v σ N (0, torusStepDet2D v (1 / (N : ℝ)) 0
          (fun j ↦ (gp q.1 j : UnitAddCircle)) +
            fun j ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * q.2 j : ℝ) : UnitAddCircle))
    have hΦ_meas : Measurable Φ := by
      have h1 : Measurable (fun q : (Finset.range n → Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          t.indicator (fun _ ↦ (1 : ℝ)) q.1) :=
        (measurable_const.indicator ht).comp measurable_fst
      have h2 : Measurable (fun q : (Finset.range n → Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          torusStepDet2D v (1 / (N : ℝ)) 0 (fun j ↦ (gp q.1 j : UnitAddCircle)) +
            fun j ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * q.2 j : ℝ) : UnitAddCircle)) :=
        ((measurable_torusStepDet2D v (1 / (N : ℝ))).comp (measurable_const.prodMk
          (measurable_pi_iff.mpr fun j ↦ AddCircle.measurable_mk'.comp
            ((measurable_pi_apply j).comp (hgp_meas.comp measurable_fst))))).add
          (measurable_pi_iff.mpr fun j ↦ AddCircle.measurable_mk'.comp
            (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)))
      exact h1.mul (hc_cont.measurable.comp (measurable_const.prodMk h2))
    have hΦ_int : Integrable Φ ((probP.map prefixMap).prod stdGaussian2D) := by
      refine .of_bound hΦ_meas.aestronglyMeasurable M (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hi1 : |t.indicator (fun _ ↦ (1 : ℝ)) q.1| ≤ 1 := by
        by_cases hq : q.1 ∈ t <;> simp [hq]
      exact (mul_le_mul hi1 (hwb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hlhs_ind : ∫ ξ in prefixMap ⁻¹' t, lhsFun ξ ∂probP =
        ∫ q, Φ q ∂((probP.map prefixMap).prod stdGaussian2D) := by
      rw [← integral_indicator (hm _ (⟨t, ht, rfl⟩)), ← hprod_law]
      have hpair_meas : Measurable (fun ξ : ℕ → Fin 2 → ℝ ↦ (prefixMap ξ, ξ n)) :=
        (hprefix_meas.mono hm le_rfl).prodMk (measurable_pi_apply n)
      rw [integral_map hpair_meas.aemeasurable
        (hΦ_meas.aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [Φ, lhsFun]
      by_cases hξ : prefixMap ξ ∈ t
      · have hξ' : ξ ∈ prefixMap ⁻¹' t := hξ
        rw [Set.indicator_of_mem hξ', Set.indicator_of_mem hξ, one_mul]
        rw [schemePath2D_def, schemePath2DFrom_succ, zero_add, ← schemePath2D_def, hgp_eq ξ,
          hF_eq]
      · have hξ' : ξ ∉ prefixMap ⁻¹' t := hξ
        rw [Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ, zero_mul]
    have hfub := MeasureTheory.integral_prod Φ hΦ_int
    have hinner : ∀ η : Finset.range n → Fin 2 → ℝ,
        (∫ ζ : Fin 2 → ℝ, Φ (η, ζ) ∂stdGaussian2D) =
        t.indicator (fun _ ↦ (1 : ℝ)) η *
          (discreteCell1 v σ N (spaceTimeLift 0 (gp η)) -
            (1 / (N : ℝ)) * v.val 0 (spaceTimeLift 0 (gp η))) := fun η ↦ by
      dsimp only [Φ]
      rw [integral_const_mul]
      congr 1
      let xη : UnitAddTorus (Fin 2) := fun j ↦ (gp η j : UnitAddCircle)
      have hstep : (∫ ζ : Fin 2 → ℝ, discreteCell1 v σ N
          (0, torusStepDet2D v (1 / (N : ℝ)) 0 xη +
            fun j ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * ζ j : ℝ) : UnitAddCircle)) ∂stdGaussian2D) =
          ∫ y : UnitAddTorus (Fin 2), discreteCell1 v σ N (0, y)
            ∂(stepKernel2D v σ (1 / (N : ℝ)) 0 xη) := by
        rw [stepKernel2D_apply]
        have hFm : Measurable (fun ζ : Fin 2 → ℝ ↦ torusStepDet2D v (1 / (N : ℝ)) 0 xη +
            fun j ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * ζ j : ℝ) : UnitAddCircle)) :=
          measurable_const.add (measurable_pi_iff.mpr fun j ↦ AddCircle.measurable_mk'.comp
            (measurable_const.mul (measurable_pi_apply j)))
        exact (integral_map hFm.aemeasurable
          (hc_cont.measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
      have hker := discreteCell1_timeIndep_stepKernel_eq v hσ hN hv0 hv1 xη
      rw [hstep]
      have hst0 : spaceTimeLift 0 (gp η) = (0, xη) := by
        rw [spaceTimeLift_apply]; exact Prod.ext (AddCircle.coe_zero _) rfl
      rw [hst0]
      linarith
    have hrhs_ind : ∫ ξ in prefixMap ⁻¹' t, rhsFun ξ ∂probP =
        ∫ q, Φ q ∂((probP.map prefixMap).prod stdGaussian2D) := by
      rw [hfub]
      simp_rw [hinner]
      have hmap_meas : Measurable prefixMap := hprefix_meas.mono hm le_rfl
      let ψ : (Finset.range n → Fin 2 → ℝ) → ℝ := fun η ↦
        t.indicator (fun _ ↦ (1 : ℝ)) η *
          (discreteCell1 v σ N (spaceTimeLift 0 (gp η)) -
            (1 / (N : ℝ)) * v.val 0 (spaceTimeLift 0 (gp η)))
      have hψm : Measurable ψ := by
        have h1 : Measurable (fun η : Finset.range n → Fin 2 → ℝ ↦
            t.indicator (fun _ ↦ (1 : ℝ)) η) := measurable_const.indicator ht
        have h2 : Measurable (fun η : Finset.range n → Fin 2 → ℝ ↦
            spaceTimeLift 0 (gp η)) :=
          measurable_spaceTimeLift.comp (measurable_const.prodMk hgp_meas)
        exact h1.mul ((hc_cont.measurable.comp h2).sub
          (measurable_const.mul ((v.smooth 0).measurable.comp h2)))
      rw [integral_map hmap_meas.aemeasurable hψm.aestronglyMeasurable,
        ← integral_indicator (hm _ ⟨t, ht, rfl⟩)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [ψ, rhsFun]
      by_cases hξ : prefixMap ξ ∈ t
      · have hξ' : ξ ∈ prefixMap ⁻¹' t := hξ
        rw [Set.indicator_of_mem hξ', Set.indicator_of_mem hξ, one_mul, hgp_eq ξ]
      · have hξ' : ξ ∉ prefixMap ⁻¹' t := hξ
        rw [Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ, zero_mul]
    rw [hrhs_ind, ← hlhs_ind]
  have hae := ae_eq_condExp_of_forall_setIntegral_eq hm hlhs_int hrhs_int hrhs_eq
    hrhs_meas.aestronglyMeasurable
  filter_upwards [hae] with ξ hξ
  change MeasureTheory.condExp (noisePrefixFiltration n) probP lhsFun ξ -
      discreteCell1 v σ N (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n)) =
    -(1 / (N : ℝ)) * v.val 0 (spaceTimeLift 0 (schemePath2D v σ (1 / (N : ℝ)) ξ x₀ n))
  rw [← hξ]
  dsimp only [rhsFun]
  ring

end TimeIndependentSimplification

/-! ### 3. Remark 4.1 Coordinate-Dependence Counterexample -/

section Remark4_1Counterexample

private def cos2pi (z : UnitAddCircle) : ℝ := (fourier (T := 1) 1 z).re

private def sin2pi (z : UnitAddCircle) : ℝ := (fourier (T := 1) 1 z).im

private theorem cos2pi_coe (r : ℝ) : cos2pi (r : UnitAddCircle) = Real.cos (2 * π * r) := by
  rw [cos2pi, fourier_coe_apply]
  have h : (2 * π * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ)) =
      (((2 * π * r : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem sin2pi_coe (r : ℝ) : sin2pi (r : UnitAddCircle) = Real.sin (2 * π * r) := by
  rw [sin2pi, fourier_coe_apply]
  have h : (2 * π * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ)) =
      (((2 * π * r : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

/-- **Remark 4.1 discrepancy counterexample**: although `v₁` is independent of $x_1$, the
discrete cell solution `discreteCell1 v σ N` in general depends on $x_1$ because the
symplectic Euler update for $x_2^n$ depends on $x_1^{n-1}$ through $v_2$. -/
theorem remark_4_1_x1_dependence_counterexample :
    ∃ (v : VelocityField 2) (σ : ℝ) (N : ℕ),
      σ ≠ 0 ∧ 0 < N ∧
      ¬ ∀ (τ x₁ x₁' x₂ : UnitAddCircle),
          discreteCell1 v σ N (τ, ![x₁, x₂]) = discreteCell1 v σ N (τ, ![x₁', x₂]) := by
  let v : VelocityField 2 :=
    { val := Fin.cases (fun (_, x) ↦ sin2pi (x 1))
        (Fin.cases (fun (_, x) ↦ (1 / 4 : ℝ) * sin2pi (x 0)) Fin.elim0)
      smooth i := by
        rw [isSmoothSpaceTime_iff]
        fin_cases i
        · change ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ sin2pi ((spaceTimeLift p.1 p.2).2 1))
          have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ sin2pi ((spaceTimeLift p.1 p.2).2 1)) =
              fun p : ℝ × (Fin 2 → ℝ) ↦ Real.sin (2 * π * p.2 1) := funext fun p ↦ by
            simp only [spaceTimeLift_apply, sin2pi_coe]
          rw [heq]
          exact Real.contDiff_sin.comp
            (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd))
        · change ContDiff ℝ ∞
            (fun p : ℝ × (Fin 2 → ℝ) ↦ (1 / 4 : ℝ) * sin2pi ((spaceTimeLift p.1 p.2).2 0))
          have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦
              (1 / 4 : ℝ) * sin2pi ((spaceTimeLift p.1 p.2).2 0)) =
              fun p : ℝ × (Fin 2 → ℝ) ↦ (1 / 4 : ℝ) * Real.sin (2 * π * p.2 0) :=
            funext fun p ↦ by simp only [spaceTimeLift_apply, sin2pi_coe]
          rw [heq]
          exact contDiff_const.mul (Real.contDiff_sin.comp
            (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd)))
      indepCoord i τ x y hxy := by
        fin_cases i
        · have hx : x 1 = y 1 := hxy 1 (by decide)
          change sin2pi (x 1) = sin2pi (y 1)
          rw [hx]
        · have hx : x 0 = y 0 := hxy 0 (by decide)
          change (1 / 4 : ℝ) * sin2pi (x 0) = (1 / 4 : ℝ) * sin2pi (y 0)
          rw [hx]
      meanZero i := by
        rw [isMeanZeroSpace_iff]
        intro τ
        let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
          MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
        have hmp : MeasurePreserving e volume volume :=
          MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
        have hsin_cont : Continuous sin2pi := Complex.continuous_im.comp (fourier 1).continuous
        have hsin_int : ∫ z : UnitAddCircle, sin2pi z = 0 := by
          rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
          rw [intervalIntegral.integral_congr (fun u _ ↦ by rw [sin2pi_coe])]
          have hint : ∫ u in (0 : ℝ)..1, Real.sin (2 * π * u) =
              ((-Real.cos (2 * π * 1)) / (2 * π)) - ((-Real.cos (2 * π * 0)) / (2 * π)) := by
            have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
                HasDerivAt (fun s ↦ (-Real.cos (2 * π * s)) / (2 * π))
                  (Real.sin (2 * π * u)) u := fun u _ ↦ by
                have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * π * s))
                    (-Real.sin (2 * π * u) * (2 * π)) u :=
                  (Real.hasDerivAt_cos (2 * π * u)).comp u
                    (by simpa using (hasDerivAt_id u).const_mul (2 * π))
                simpa [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] using
                  (hcos.neg).div_const (2 * π)
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable
                0 1)
          rw [hint]
          simp [Real.cos_two_pi]
        fin_cases i
        · have hint : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦ sin2pi q.2)
              (volume.prod volume) :=
            (hsin_cont.comp continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)
          have heq : (∫ x : UnitAddTorus (Fin 2), sin2pi (x 1)) =
              ∫ q : UnitAddCircle × UnitAddCircle, sin2pi q.2 := by
            simpa only [e, MeasurableEquiv.piFinTwo_apply] using
              hmp.integral_comp' (g := fun q : UnitAddCircle × UnitAddCircle ↦ sin2pi q.2)
          change ∫ x : UnitAddTorus (Fin 2), sin2pi (x 1) = 0
          rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint]
          simp [hsin_int]
        · have hint : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦
              (1 / 4 : ℝ) * sin2pi q.1) (volume.prod volume) :=
            (continuous_const.mul (hsin_cont.comp continuous_fst)).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          have heq : (∫ x : UnitAddTorus (Fin 2), (1 / 4 : ℝ) * sin2pi (x 0)) =
              ∫ q : UnitAddCircle × UnitAddCircle, (1 / 4 : ℝ) * sin2pi q.1 := by
            simpa only [e, MeasurableEquiv.piFinTwo_apply] using hmp.integral_comp'
              (g := fun q : UnitAddCircle × UnitAddCircle ↦ (1 / 4 : ℝ) * sin2pi q.1)
          change ∫ x : UnitAddTorus (Fin 2), (1 / 4 : ℝ) * sin2pi (x 0) = 0
          rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint]
          simp [integral_const_mul, hsin_int] }
  refine ⟨v, 1, 1, one_ne_zero, Nat.one_pos, fun hindep ↦ ?_⟩
  have hv0_eq : ∀ (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
      v.val 0 (τ, x) = sin2pi (x 1) := fun _ _ ↦ rfl
  have hv1_eq : ∀ (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)),
      v.val 1 (τ, x) = (1 / 4 : ℝ) * sin2pi (x 0) := fun _ _ ↦ rfl
  have hv0_ti : IsTimeIndepSpaceTime (v.val 0) := fun _ _ _ ↦ rfl
  have hv1_ti : IsTimeIndepSpaceTime (v.val 1) := fun _ _ _ ↦ rfl
  let h : UnitAddCircle → ℝ := fun x₂ ↦ discreteCell1 v 1 1 (0, ![0, x₂])
  have hw_eq : ∀ p : SpaceTimeTorus 2, discreteCell1 v 1 1 p = h (p.2 1) := fun ⟨τ, x⟩ ↦ by
    have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
    calc discreteCell1 v 1 1 (τ, x)
        = discreteCell1 v 1 1 (0, x) := discreteCell1_timeIndep v 1 1 hv0_ti hv1_ti τ 0 x
      _ = discreteCell1 v 1 1 (0, ![x 0, x 1]) := by conv_lhs => rw [hx]
      _ = discreteCell1 v 1 1 (0, ![0, x 1]) := hindep 0 (x 0) 0 (x 1)
      _ = h ((τ, x).2 1) := rfl
  have hcell := lemma_existenceofcellpro v one_ne_zero Nat.one_pos
  have hcont_w : Continuous (discreteCell1 v 1 1) := hcell.1.continuous
  have hcont_h : Continuous h := hcont_w.comp (continuous_const.prodMk
    (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_const; exact continuous_id]))
  let F : UnitAddCircle → ℝ := fun z ↦ ∫ y₂ : UnitAddCircle, periodicGaussian1D 1 (y₂ - z) * h y₂
  have hstep_eq : ∀ x₁ x₂ : UnitAddCircle,
      (∫ y : UnitAddTorus (Fin 2), discreteCell1 v 1 1 (0, y)
          ∂(stepKernel2D v 1 (1 / ((1 : ℕ) : ℝ)) 0 ![x₁, x₂])) =
        F (x₂ + (((1 / 4 : ℝ) * sin2pi (x₁ + (sin2pi x₂ : UnitAddCircle)) : ℝ) :
          UnitAddCircle)) := fun x₁ x₂ ↦ by
    have hdt1 : (1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hdt1, stepKernel2D_eq_withDensity v one_ne_zero one_pos 0 ![x₁, x₂]]
    have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦
        ENNReal.ofReal (stepKernelDensity2D v 1 1 0 ![x₁, x₂] y)) :=
      ((continuous_stepKernelDensity2D v 1 1).comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : (fun y : UnitAddTorus (Fin 2) ↦
        (ENNReal.ofReal (stepKernelDensity2D v 1 1 0 ![x₁, x₂] y)).toReal •
          discreteCell1 v 1 1 (0, y)) =
        fun y ↦ stepKernelDensity2D v 1 1 0 ![x₁, x₂] y * h (y 1) := funext fun y ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (stepKernelDensity2D_nonneg _ _ _ _ _ _), hw_eq]
    rw [h1]
    let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
      MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
    have hcont_prod : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
        stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![q.1, q.2] * h q.2) :=
      (((continuous_stepKernelDensity2D v 1 1).comp (continuous_const.prodMk
        (continuous_const.prodMk (continuous_pi fun j ↦ by
          fin_cases j <;> [exact continuous_fst; exact continuous_snd])))).mul
        (hcont_h.comp continuous_snd))
    have hfub : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦
        stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![q.1, q.2] * h q.2) (volume.prod volume) :=
      hcont_prod.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpi : ∀ y : UnitAddTorus (Fin 2), ![y 0, y 1] = y := fun y ↦ by
      ext j; fin_cases j <;> rfl
    have heq_prod : (∫ y : UnitAddTorus (Fin 2),
        stepKernelDensity2D v 1 1 0 ![x₁, x₂] y * h (y 1)) =
        ∫ q : UnitAddCircle × UnitAddCircle,
          stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![q.1, q.2] * h q.2 := by
      simpa only [e, MeasurableEquiv.piFinTwo_apply, hpi] using hmp.integral_comp'
        (g := fun q : UnitAddCircle × UnitAddCircle ↦
          stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![q.1, q.2] * h q.2)
    rw [heq_prod, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hfub]
    have hdet0 : torusStepDet2D v 1 0 ![x₁, x₂] 0 = x₁ + (sin2pi x₂ : UnitAddCircle) := by
      simp [torusStepDet2D_zero, hv0_eq]
    have hdet1 : torusStepDet2D v 1 0 ![x₁, x₂] 1 =
        x₂ + (((1 / 4 : ℝ) * sin2pi (x₁ + (sin2pi x₂ : UnitAddCircle)) : ℝ) : UnitAddCircle) := by
      simp [torusStepDet2D_one, hdet0, hv1_eq]
    have hinner : ∀ y₂ : UnitAddCircle, (∫ y₁ : UnitAddCircle,
        stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![y₁, y₂] * h y₂) =
        periodicGaussian1D 1 (y₂ - torusStepDet2D v 1 0 ![x₁, x₂] 1) * h y₂ := fun y₂ ↦ by
      have hdens : ∀ y₁ : UnitAddCircle,
          stepKernelDensity2D v 1 1 0 ![x₁, x₂] ![y₁, y₂] * h y₂ =
            periodicGaussian1D 1 (y₁ - torusStepDet2D v 1 0 ![x₁, x₂] 0) *
              (periodicGaussian1D 1 (y₂ - torusStepDet2D v 1 0 ![x₁, x₂] 1) * h y₂) := fun y₁ ↦ by
        rw [stepKernelDensity2D_def]
        norm_num [mul_assoc]
      simp_rw [hdens, integral_mul_const, integral_periodicGaussian1D one_pos, one_mul]
    simp_rw [hinner, hdet1]
    rfl
  have hF_const_x1 : ∀ x₁ x₂ : UnitAddCircle,
      F (x₂ + (((1 / 4 : ℝ) * sin2pi (x₁ + (sin2pi x₂ : UnitAddCircle)) : ℝ) : UnitAddCircle)) =
        h x₂ - sin2pi x₂ := fun x₁ x₂ ↦ by
    have h531 := discreteCell1_timeIndep_stepKernel_eq v one_ne_zero Nat.one_pos hv0_ti hv1_ti
      ![x₁, x₂]
    rw [hstep_eq x₁ x₂] at h531
    have hlhs : discreteCell1 v 1 1 (0, ![x₁, x₂]) = h x₂ := hw_eq (0, ![x₁, x₂])
    have hrhs : v.val 0 (0, ![x₁, x₂]) = sin2pi x₂ := hv0_eq 0 ![x₁, x₂]
    rw [hlhs, hrhs] at h531
    norm_num at h531
    linarith
  have hφ_cd : ContDiff ℝ ∞ fun s : ℝ ↦ F (s : UnitAddCircle) := by
    let G_tor : ℝ → UnitAddTorus (Fin 2) → ℝ := fun s y ↦
      periodicGaussian1D 1 (y 1 - (s : UnitAddCircle)) * h (y 1)
    have hF_tor : ∀ s : ℝ, F (s : UnitAddCircle) = ∫ y : UnitAddTorus (Fin 2), G_tor s y :=
      fun s ↦ by
        let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
          MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
        have hmp : MeasurePreserving e volume volume :=
          MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
        have hcont_g : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
            periodicGaussian1D 1 (q.2 - (s : UnitAddCircle)) * h q.2) :=
          ((continuous_periodicGaussian1D 1).comp
            (continuous_snd.sub continuous_const)).mul (hcont_h.comp continuous_snd)
        have hfub : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦
            periodicGaussian1D 1 (q.2 - (s : UnitAddCircle)) * h q.2) (volume.prod volume) :=
          hcont_g.integrable_of_hasCompactSupport (.of_compactSpace _)
        have heq_tor : (∫ y : UnitAddTorus (Fin 2), G_tor s y) =
            ∫ q : UnitAddCircle × UnitAddCircle,
              periodicGaussian1D 1 (q.2 - (s : UnitAddCircle)) * h q.2 := by
          simpa only [e, MeasurableEquiv.piFinTwo_apply, G_tor] using hmp.integral_comp'
            (g := fun q : UnitAddCircle × UnitAddCircle ↦
              periodicGaussian1D 1 (q.2 - (s : UnitAddCircle)) * h q.2)
        rw [heq_tor, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hfub]
        simp [integral_const, F]
    simp_rw [hF_tor]
    refine contDiff_integral_torus (H := ℝ) ?_
    have hh_cd : ContDiff ℝ ∞ fun r : ℝ ↦ h (r : UnitAddCircle) := by
      have heq_h : (fun r : ℝ ↦ h (r : UnitAddCircle)) =
          fun r : ℝ ↦ discreteCell1 v 1 1 (spaceTimeLift 0 ![0, r]) := funext fun r ↦ by
        simp only [h, spaceTimeLift_apply]
        congr 2
        ext j; fin_cases j <;> simp
      rw [heq_h]
      exact (isSmoothSpaceTime_iff.mp hcell.1).comp
        (contDiff_const.prodMk (contDiff_pi.mpr fun j ↦ by
          fin_cases j <;> [exact contDiff_const; exact contDiff_id]))
    have hlift_cd : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) ↦
        G_tor q.1 ![(q.2.1 : UnitAddCircle), (q.2.2 : UnitAddCircle)] := by
      have heq_G : (fun q : ℝ × (ℝ × ℝ) ↦
          G_tor q.1 ![(q.2.1 : UnitAddCircle), (q.2.2 : UnitAddCircle)]) =
          fun q ↦ periodicGaussian1D 1 ((q.2.2 - q.1 : ℝ) : UnitAddCircle) *
            h (q.2.2 : UnitAddCircle) := funext fun q ↦ by
        simp only [G_tor, Matrix.cons_val_one, Matrix.cons_val_fin_one, QuotientAddGroup.mk_sub]
      rw [heq_G]
      exact ((contDiff_periodicGaussian1D_coe one_pos).comp
        ((contDiff_snd.comp contDiff_snd).sub contDiff_fst)).mul
        (hh_cd.comp (contDiff_snd.comp contDiff_snd))
    exact hlift_cd
  have hderiv_zero : ∀ u₂ : ℝ, deriv (fun s : ℝ ↦ F (s : UnitAddCircle)) u₂ = 0 := fun u₂ ↦ by
    let ψ : ℝ → ℝ := fun s ↦ F ((u₂ + (1 / 4 : ℝ) * Real.sin (2 * π * s) : ℝ) : UnitAddCircle)
    have hψ_const : ∀ s : ℝ, ψ s = h (u₂ : UnitAddCircle) - sin2pi (u₂ : UnitAddCircle) :=
      fun s ↦ by
        have harg : ((u₂ + (1 / 4 : ℝ) * Real.sin (2 * π * s) : ℝ) : UnitAddCircle) =
            (u₂ : UnitAddCircle) +
              (((1 / 4 : ℝ) * sin2pi (((s - sin2pi (u₂ : UnitAddCircle) : ℝ) : UnitAddCircle) +
                (sin2pi (u₂ : UnitAddCircle) : UnitAddCircle)) : ℝ) : UnitAddCircle) := by
          rw [QuotientAddGroup.mk_add]
          congr 2
          rw [← QuotientAddGroup.mk_add, sub_add_cancel, sin2pi_coe]
        change F ((u₂ + (1 / 4 : ℝ) * Real.sin (2 * π * s) : ℝ) : UnitAddCircle) = _
        rw [harg]
        exact hF_const_x1 ((s - sin2pi (u₂ : UnitAddCircle) : ℝ) : UnitAddCircle)
          (u₂ : UnitAddCircle)
    have hd_sin : HasDerivAt (fun s : ℝ ↦ u₂ + (1 / 4 : ℝ) * Real.sin (2 * π * s))
        (π / 2) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * π * s) (2 * π) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * s))
          (Real.cos (2 * π * 0) * (2 * π)) 0 :=
        (Real.hasDerivAt_sin (2 * π * 0)).comp (0 : ℝ) harg
      have hd0 := (hsin.const_mul (1 / 4 : ℝ)).const_add u₂
      rw [show (1 / 4 : ℝ) * (Real.cos (2 * π * 0) * (2 * π)) = π / 2 by simp; ring] at hd0
      exact hd0
    have hd_φ : HasDerivAt (fun s : ℝ ↦ F (s : UnitAddCircle))
        (deriv (fun s : ℝ ↦ F (s : UnitAddCircle)) u₂) u₂ :=
      (hφ_cd.differentiable (by decide) u₂).hasDerivAt
    have hd_ψ : HasDerivAt ψ (deriv (fun s : ℝ ↦ F (s : UnitAddCircle)) u₂ * (π / 2)) 0 := by
      have hψ_comp : ψ = (fun s : ℝ ↦ F (s : UnitAddCircle)) ∘
          fun s : ℝ ↦ u₂ + (1 / 4 : ℝ) * Real.sin (2 * π * s) := rfl
      rw [hψ_comp]
      exact hd_φ.comp_of_eq (0 : ℝ) hd_sin (by simp)
    have hψ_eq : ψ = fun _ ↦ h (u₂ : UnitAddCircle) - sin2pi (u₂ : UnitAddCircle) :=
      funext hψ_const
    have hd0 : deriv (fun s : ℝ ↦ F (s : UnitAddCircle)) u₂ * (π / 2) = 0 := by
      rw [← hd_ψ.deriv, hψ_eq, deriv_const]
    exact (mul_eq_zero.mp hd0).resolve_right (by positivity)
  have hφ_const : ∀ u : ℝ, F (u : UnitAddCircle) = F 0 := fun u ↦ by
    have := is_const_of_deriv_eq_zero (hφ_cd.differentiable (by decide)) hderiv_zero u 0
    simpa [QuotientAddGroup.mk_zero] using this
  have hF_const : ∀ z : UnitAddCircle, F z = F 0 := fun z ↦ by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hφ_const u
  have hh_mean : ∫ y₂ : UnitAddCircle, h y₂ = 0 := by
    have hm0 := isMeanZeroSpace_iff.mp hcell.2.1 0
    let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
      MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
    have hfub : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦ h q.2)
        (volume.prod volume) :=
      (hcont_h.comp continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq : (∫ x : UnitAddTorus (Fin 2), discreteCell1 v 1 1 (0, x)) =
        ∫ q : UnitAddCircle × UnitAddCircle, h q.2 := by
      have hpi : ∀ x : UnitAddTorus (Fin 2), discreteCell1 v 1 1 (0, x) = h (e x).2 := fun x ↦
        hw_eq (0, x)
      simp_rw [hpi]
      exact hmp.integral_comp' (g := fun q : UnitAddCircle × UnitAddCircle ↦ h q.2)
    rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hfub] at hm0
    simpa [integral_const] using hm0
  have hF_int : ∫ z : UnitAddCircle, F z = 0 := by
    have hcont_F : Continuous (fun q : UnitAddCircle × UnitAddCircle ↦
        periodicGaussian1D 1 (q.2 - q.1) * h q.2) :=
      ((continuous_periodicGaussian1D 1).comp (continuous_snd.sub continuous_fst)).mul
        (hcont_h.comp continuous_snd)
    have hfub : Integrable (fun q : UnitAddCircle × UnitAddCircle ↦
        periodicGaussian1D 1 (q.2 - q.1) * h q.2) (volume.prod volume) :=
      hcont_F.integrable_of_hasCompactSupport (.of_compactSpace _)
    change ∫ z : UnitAddCircle, ∫ y₂ : UnitAddCircle,
      periodicGaussian1D 1 (y₂ - z) * h y₂ = 0
    rw [← MeasureTheory.integral_prod _ hfub, MeasureTheory.integral_prod_symm _ hfub]
    have hinner : ∀ y₂ : UnitAddCircle,
        (∫ z : UnitAddCircle, periodicGaussian1D 1 (y₂ - z) * h y₂) = h y₂ := fun y₂ ↦ by
      rw [integral_mul_const]
      have hsub : (∫ z : UnitAddCircle, periodicGaussian1D 1 (y₂ - z)) =
          ∫ u : UnitAddCircle, periodicGaussian1D 1 (u - 0) := by
        have h1 : (fun z : UnitAddCircle ↦ periodicGaussian1D 1 (y₂ - z)) =
            fun z ↦ (fun u : UnitAddCircle ↦ periodicGaussian1D 1 u) (y₂ - z) := rfl
        rw [h1,
          integral_sub_left_eq_self (fun u : UnitAddCircle ↦ periodicGaussian1D 1 u) volume y₂]
        simp
      rw [hsub, integral_periodicGaussian1D one_pos 0, one_mul]
    simp_rw [hinner]
    exact hh_mean
  have hF0 : F 0 = 0 := by
    simpa [hF_const] using hF_int
  have hF_all : ∀ z : UnitAddCircle, F z = 0 := fun z ↦ (hF_const z).trans hF0
  have hh_val : ∀ x₂ : UnitAddCircle, h x₂ = sin2pi x₂ := fun x₂ ↦ by
    have h1 := hF_const_x1 0 x₂
    rw [hF_all] at h1
    linarith
  have hF_quarter : F ((1 / 4 : ℝ) : UnitAddCircle) =
      ∫ u : UnitAddCircle, periodicGaussian1D 1 u * cos2pi u := by
    have h1 : F ((1 / 4 : ℝ) : UnitAddCircle) =
        ∫ y₂ : UnitAddCircle, periodicGaussian1D 1 (y₂ - ((1 / 4 : ℝ) : UnitAddCircle)) *
          sin2pi y₂ := by
      simp_rw [F, hh_val]
    rw [h1, ← integral_add_right_eq_self _ ((1 / 4 : ℝ) : UnitAddCircle)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
    dsimp only
    rw [add_sub_cancel_right, ← QuotientAddGroup.mk_add, sin2pi_coe, cos2pi_coe]
    congr 1
    rw [show 2 * π * (r + 1 / 4) = 2 * π * r + π / 2 by ring, Real.sin_add_pi_div_two]
  have hgauss_int : (∫ u : UnitAddCircle, periodicGaussian1D 1 u * cos2pi u) =
      Real.exp (-(2 * π) ^ 2 / 2) := by
    have hdens := gaussianReal_map_add_mul_coe (v := 1) one_pos 0 (one_pow 2)
    have hdens' : (gaussianReal 0 1).map (fun ξ : ℝ ↦ (ξ : UnitAddCircle)) =
        (volume : Measure UnitAddCircle).withDensity
          (fun y ↦ ENNReal.ofReal (periodicGaussian1D 1 y)) := by
      simpa using hdens
    have hd_meas : Measurable (fun u : UnitAddCircle ↦ ENNReal.ofReal (periodicGaussian1D 1 u)) :=
      (continuous_periodicGaussian1D 1).measurable.ennreal_ofReal
    have hcos_cont : Continuous cos2pi := by
      unfold cos2pi
      exact Complex.continuous_re.comp (fourier 1).continuous
    have heq1 : (∫ u : UnitAddCircle, periodicGaussian1D 1 u * cos2pi u) =
        ∫ u : UnitAddCircle, cos2pi u
          ∂((volume : Measure UnitAddCircle).withDensity
            (fun y ↦ ENNReal.ofReal (periodicGaussian1D 1 y))) := by
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (periodicGaussian1D_nonneg 1 u)]
    rw [heq1, ← hdens', integral_map AddCircle.measurable_mk'.aemeasurable
      hcos_cont.measurable.aestronglyMeasurable]
    simp_rw [cos2pi_coe]
    have hint_re : Integrable (fun x : ℝ ↦ Complex.exp (((2 * π : ℝ) * x : ℂ) * Complex.I))
        (gaussianReal 0 1) := by
      refine .of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ ?_)
      rw [show (((2 * π : ℝ) * x : ℂ) * Complex.I) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hcf := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) (2 * π))
    rw [charFun_apply_real] at hcf
    have hcomm := Complex.reCLM.integral_comp_comm hint_re
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm] at hcf
    have hre_eq : (fun x : ℝ ↦ (Complex.exp (((2 * π : ℝ) * x : ℂ) * Complex.I)).re) =
        fun x : ℝ ↦ Real.cos (2 * π * x) := funext fun x ↦ by
      rw [show (((2 * π : ℝ) * x : ℂ) * Complex.I) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [hre_eq] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub] at hcf
    rw [show -(↑(2 * π) ^ 2 / 2 : ℂ) = ((-(2 * π) ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re] at hcf
    exact hcf
  have hpos : 0 < Real.exp (-(2 * π) ^ 2 / 2) := Real.exp_pos _
  rw [hF_all ((1 / 4 : ℝ) : UnitAddCircle), hgauss_int] at hF_quarter
  exact hpos.ne' hF_quarter.symm

end Remark4_1Counterexample

/-! ### 4. Shifted Second-Component Velocity Approximation (Remark 4.4) -/

section Remark4_4

private theorem isSmoothSpaceTime_partialSpace {d : ℕ} (i : Fin d) {f : SpaceTimeTorus d → ℝ}
    (hf : IsSmoothSpaceTime d f) : IsSmoothSpaceTime d (partialSpace i f) := by
  rw [isSmoothSpaceTime_iff] at hf ⊢
  let G : ℝ × (Fin d → ℝ) → ℝ := fun q ↦ f (spaceTimeLift q.1 q.2)
  have hfn : (fun p : ℝ × (Fin d → ℝ) ↦ partialSpace i f (spaceTimeLift p.1 p.2)) =
      fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ G p (0, Pi.single i 1) := by
    ext p
    have hdir : HasDerivAt (fun s : ℝ ↦ p.2 + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add p.2
    have hd : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single i (1 : ℝ)))
        (0, Pi.single i (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk hdir
    have hcomp :=
      ((hf.differentiable (by decide)
        (p.1, p.2 + 0 • Pi.single i 1)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd
    simp only [zero_smul, add_zero] at hcomp
    have heq : (fun s : ℝ ↦ f (spaceTimeLift p.1 p.2 |>.1,
        fun j ↦ (spaceTimeLift p.1 p.2).2 j + if j = i then (s : UnitAddCircle) else 0)) =
        G ∘ fun s : ℝ ↦ (p.1, p.2 + s • Pi.single i (1 : ℝ)) := funext fun s ↦ by
      simp only [Function.comp_apply, G, spaceTimeLift_apply]
      congr 2
      ext j
      by_cases hj : j = i
      · subst hj; simp [QuotientAddGroup.mk_add]
      · simp [hj]
    rw [partialSpace_apply, heq, hcomp.deriv]
  rw [hfn]
  have hfderiv : ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) ↦
      fderiv ℝ G q (0, Pi.single i (1 : ℝ))) :=
    (hf.fderiv_right (by decide : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  exact hfderiv

/-- **Remark 4.4 ($\mathcal{O}(\Delta t)$ approximation)**: uniform bound
$|\tilde v_2(p) - v_2(p)| \le |\Delta t| \cdot \|\partial_{x_1} v_2\|_\infty \cdot$
$\|v_1\|_\infty$. -/
theorem abs_shiftedVel2_sub_le (v : VelocityField 2) (dt : ℝ) (p : SpaceTimeTorus 2) :
    |shiftedVel2 v dt p - v.val 1 p| ≤
      |dt| * supNorm (partialSpace 0 (v.val 1)) * supNorm (v.val 0) := by
  obtain ⟨τ, hτ⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨u₀, hu₀⟩ := QuotientAddGroup.mk_surjective (p.2 0)
  obtain ⟨u₁, hu₁⟩ := QuotientAddGroup.mk_surjective (p.2 1)
  have hp_eq : p = spaceTimeLift τ ![u₀, u₁] := by
    rw [spaceTimeLift_apply]
    refine Prod.ext hτ.symm ?_
    ext j; fin_cases j <;> [exact hu₀.symm; exact hu₁.symm]
  let φ : ℝ → ℝ := fun s ↦ v.val 1 (p.1, ![p.2 0 + (s : UnitAddCircle), p.2 1])
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have heq : φ = fun s ↦ v.val 1 (spaceTimeLift τ ![u₀ + s, u₁]) := funext fun s ↦ by
      simp only [φ, hp_eq, spaceTimeLift_apply]
      congr 2
      ext j; fin_cases j <;> simp [QuotientAddGroup.mk_add]
    rw [heq]
    refine (isSmoothSpaceTime_iff.mp (v.smooth 1)).comp (contDiff_const.prodMk ?_)
    exact contDiff_pi.mpr fun j ↦ by
      fin_cases j
      · exact contDiff_const.add contDiff_id
      · exact contDiff_const
  have hφ_diff : ∀ s : ℝ, DifferentiableAt ℝ φ s := fun s ↦ hφ_cd.differentiable (by decide) s
  have hφ_deriv : ∀ s : ℝ, deriv φ s =
      partialSpace 0 (v.val 1) (p.1, ![p.2 0 + (s : UnitAddCircle), p.2 1]) := fun s ↦ by
    have heq : (fun u : ℝ ↦ φ (s + u)) = fun u : ℝ ↦ v.val 1 (p.1, fun j ↦
        ![p.2 0 + (s : UnitAddCircle), p.2 1] j + if j = 0 then (u : UnitAddCircle) else 0) :=
      funext fun u ↦ by
        change v.val 1 (p.1, ![p.2 0 + ((s + u : ℝ) : UnitAddCircle), p.2 1]) = _
        congr 2
        ext j; fin_cases j <;> simp [QuotientAddGroup.mk_add, add_assoc]
    have hcomp : deriv (fun u : ℝ ↦ φ (s + u)) 0 = deriv φ s := by
      have hh : HasDerivAt (fun u : ℝ ↦ s + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
      have hd1 := ((hφ_diff (s + 0)).hasDerivAt.comp (0 : ℝ) hh).deriv
      simpa only [Function.comp_def, add_zero, mul_one] using hd1
    rw [← hcomp, heq, partialSpace_apply]
  have hcont_d : Continuous (partialSpace 0 (v.val 1)) :=
    (isSmoothSpaceTime_partialSpace 0 (v.smooth 1)).continuous
  have hbd : ∀ s ∈ Set.univ, ‖deriv φ s‖ ≤ supNorm (partialSpace 0 (v.val 1)) := fun s _ ↦ by
    rw [Real.norm_eq_abs, hφ_deriv s]
    exact abs_le_supNorm_of_continuous hcont_d _
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hφ_diff s) hbd
    (mem_univ 0) (mem_univ (dt * v.val 0 p))
  have hφ0 : φ 0 = v.val 1 p := by
    simp only [φ, AddCircle.coe_zero, add_zero]
    congr 2
    ext j; fin_cases j <;> rfl
  have hφ_shift : φ (dt * v.val 0 p) = shiftedVel2 v dt p := by
    simp [φ, shiftedVel2_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, hφ_shift, hφ0, abs_mul] at hmvt
  have hv0_le : |v.val 0 p| ≤ supNorm (v.val 0) :=
    abs_le_supNorm_of_continuous (v.smooth 0).continuous p
  calc |shiftedVel2 v dt p - v.val 1 p|
      ≤ supNorm (partialSpace 0 (v.val 1)) * (|dt| * |v.val 0 p|) := hmvt
    _ ≤ supNorm (partialSpace 0 (v.val 1)) * (|dt| * supNorm (v.val 0)) := by
        gcongr
        exact supNorm_nonneg _
    _ = |dt| * supNorm (partialSpace 0 (v.val 1)) * supNorm (v.val 0) := by ring

/-- Uniform sup-norm form of Remark 4.4:
`supNorm (fun p ↦ shiftedVel2 v dt p - v.val 1 p) ≤ |dt| * supNorm (partialSpace 0 (v.val 1)) *`
`supNorm (v.val 0)`. -/
theorem supNorm_shiftedVel2_sub_le (v : VelocityField 2) (dt : ℝ) :
    supNorm (fun p ↦ shiftedVel2 v dt p - v.val 1 p) ≤
      |dt| * supNorm (partialSpace 0 (v.val 1)) * supNorm (v.val 0) :=
  supNorm_le (mul_nonneg (mul_nonneg (abs_nonneg _) (supNorm_nonneg _)) (supNorm_nonneg _))
    fun p ↦ abs_shiftedVel2_sub_le v dt p

end Remark4_4

end Papers.arxiv_2106_00953
