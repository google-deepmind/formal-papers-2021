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

public import Papers.arxiv_2106_00953.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# 2D Splitting Scheme, Transition Kernels, and Flow Operators for `arxiv-2106.00953`

This module defines the 2D stochastic structure-preserving Lie–Trotter / symplectic Euler
splitting scheme `(16)`/`(41)`, its $\mathbb{R}^2$ lifted sample paths, the single-step and
multi-step Markov transition kernels on `UnitAddTorus (Fin 2)` and `SpaceTimeTorus 2`, and the
discrete flow operators $I_{\Delta t}$ (`flowOp2D`) and $I_{\tau, 1+\tau}$ (`periodOp2D`).

## Main declarations

* `Papers.«arxiv-2106.00953».liftStepDet2D`, `Papers.«arxiv-2106.00953».torusStepDet2D`,
  `Papers.«arxiv-2106.00953».liftStep2D`, `Papers.«arxiv-2106.00953».schemePath2DFrom`,
  `Papers.«arxiv-2106.00953».schemePath2D`: deterministic symplectic Euler step and full
  $\mathbb{R}^2$ stochastic splitting recursion.
* `Papers.«arxiv-2106.00953».stdGaussian2D`, `Papers.«arxiv-2106.00953».stepKernel2D`,
  `Papers.«arxiv-2106.00953».stepKernel2DMap`,
  `Papers.«arxiv-2106.00953».spaceTimeStepKernel2D`: 1-step Markov transition kernels on the
  2-torus and space-time torus.
* `Papers.«arxiv-2106.00953».multiStepKernel2D`, `Papers.«arxiv-2106.00953».periodKernel2D`,
  `Papers.«arxiv-2106.00953».flowOp2D`, `Papers.«arxiv-2106.00953».periodOp2D`: multi-step and
  1-period kernels, discrete flow operators, and `(flowOp2D ...)^[N] φ (τ, x) = periodOp2D ...`.

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Eqn. `(15)` (`scheme`) and Eqn. `(32)` (`scheme_analysis`).
* Eqn. `(20)` (`eqn:operatorflow`) and Eqn. `(27)` (`eqn:defineKtauktau`).
* Section 4.1 (`lem:kernel`, `thm:main-per`).

## Formalization notes

None. (Eqn. `(15)`/`scheme` is exact as written; the typo in `(25)`/`(26)` of the paper is
handled in the kernel density module.)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Deterministic Symplectic Euler and Stochastic Splitting Paths -/

section DeterministicAndPath

/-- Deterministic symplectic Euler step on $\mathbb{R}^2$ over time step `dt` starting from time
`τ` for a 2D coordinate-decoupled velocity field `v`. -/
def liftStepDet2D (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let x₁' := x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x)
  let xmid : Fin 2 → ℝ := ![x₁', x 1]
  ![x₁', x 1 + dt * v.val 1 (spaceTimeLift (τ + dt / 2) xmid)]

/-- Definitional unfolding of `liftStepDet2D`. -/
theorem liftStepDet2D_def (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) :
    liftStepDet2D v dt τ x =
      let x₁' := x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x)
      ![x₁', x 1 + dt * v.val 1 (spaceTimeLift (τ + dt / 2) ![x₁', x 1])] := by
  rfl

/-- Coordinate `0` of `liftStepDet2D`. -/
@[simp] theorem liftStepDet2D_zero (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) :
    liftStepDet2D v dt τ x 0 = x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x) := by rfl

/-- Coordinate `1` of `liftStepDet2D`. -/
@[simp] theorem liftStepDet2D_one (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) :
    liftStepDet2D v dt τ x 1 =
      x 1 + dt * v.val 1 (spaceTimeLift (τ + dt / 2)
        ![x 0 + dt * v.val 0 (spaceTimeLift (τ + dt / 2) x), x 1]) :=
  by rfl

/-- Deterministic symplectic Euler step on the 2-torus `UnitAddTorus (Fin 2)`. -/
def torusStepDet2D (v : VelocityField 2) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) :=
  let τ' : UnitAddCircle := τ + ((dt / 2 : ℝ) : UnitAddCircle)
  let x₁' : UnitAddCircle := x 0 + ((dt * v.val 0 (τ', x) : ℝ) : UnitAddCircle)
  let xmid : UnitAddTorus (Fin 2) := ![x₁', x 1]
  ![x₁', x 1 + ((dt * v.val 1 (τ', xmid) : ℝ) : UnitAddCircle)]

/-- Coordinate `0` of `torusStepDet2D`. -/
@[simp] theorem torusStepDet2D_zero (v : VelocityField 2) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin 2)) :
    torusStepDet2D v dt τ x 0 =
      x 0 + ((dt * v.val 0 (τ + ((dt / 2 : ℝ) : UnitAddCircle), x) : ℝ) : UnitAddCircle) :=
  by rfl

/-- Coordinate `1` of `torusStepDet2D`. -/
@[simp] theorem torusStepDet2D_one (v : VelocityField 2) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin 2)) :
    torusStepDet2D v dt τ x 1 =
      x 1 + ((dt * v.val 1 (τ + ((dt / 2 : ℝ) : UnitAddCircle),
        ![torusStepDet2D v dt τ x 0, x 1]) : ℝ) : UnitAddCircle) :=
  by rfl

/-- `torusStepDet2D` commutes with quotient projection from $\mathbb{R}^2$ to
`UnitAddTorus (Fin 2)`. -/
theorem torusStepDet2D_coe (v : VelocityField 2) (dt τ : ℝ) (x : Fin 2 → ℝ) :
    torusStepDet2D v dt (τ : UnitAddCircle) (fun i ↦ (x i : UnitAddCircle)) =
      fun i ↦ (liftStepDet2D v dt τ x i : UnitAddCircle) := by
  ext i
  fin_cases i
  · change torusStepDet2D v dt (τ : UnitAddCircle) (fun i ↦ (x i : UnitAddCircle)) 0 =
      (liftStepDet2D v dt τ x 0 : UnitAddCircle)
    simp [QuotientAddGroup.mk_add]
  · change torusStepDet2D v dt (τ : UnitAddCircle) (fun i ↦ (x i : UnitAddCircle)) 1 =
      (liftStepDet2D v dt τ x 1 : UnitAddCircle)
    rw [torusStepDet2D_one, liftStepDet2D_one, QuotientAddGroup.mk_add]
    refine congrArg (fun p : SpaceTimeTorus 2 ↦
      (x 1 : UnitAddCircle) + ((dt * v.val 1 p : ℝ) : UnitAddCircle)) ?_
    refine Prod.ext (by simp [QuotientAddGroup.mk_add]) ?_
    ext j
    fin_cases j <;> simp [QuotientAddGroup.mk_add]

/-- Continuity of `torusStepDet2D` jointly in `(τ, x)`. -/
@[fun_prop] theorem continuous_torusStepDet2D (v : VelocityField 2) (dt : ℝ) :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 2) ↦
      torusStepDet2D v dt p.1 p.2) := by
  have h0 : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 2) ↦
      torusStepDet2D v dt p.1 p.2 0) := by
    simp_rw [torusStepDet2D_zero]
    exact ((continuous_apply 0).comp continuous_snd).add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul ((v.smooth 0).continuous.comp ((continuous_fst.add
        continuous_const).prodMk continuous_snd))))
  have h1 : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 2) ↦
      torusStepDet2D v dt p.1 p.2 1) := by
    simp_rw [torusStepDet2D_one]
    refine ((continuous_apply 1).comp continuous_snd).add ((AddCircle.continuous_mk' 1).comp
      (continuous_const.mul ((v.smooth 1).continuous.comp ((continuous_fst.add
        continuous_const).prodMk (continuous_pi fun j ↦ ?_)))))
    fin_cases j <;> dsimp
    · exact h0
    · exact (continuous_apply 1).comp continuous_snd
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

/-- Measurability of `torusStepDet2D` jointly in `(τ, x)`. -/
@[fun_prop] theorem measurable_torusStepDet2D (v : VelocityField 2) (dt : ℝ) :
    Measurable (fun p : UnitAddCircle × UnitAddTorus (Fin 2) ↦
      torusStepDet2D v dt p.1 p.2) :=
  (continuous_torusStepDet2D v dt).measurable

/-- Single-step $\mathbb{R}^2$ stochastic splitting update `(16)` driven by noise increment
$\xi \in \mathbb{R}^2$. -/
def liftStep2D (v : VelocityField 2) (σ dt τ : ℝ) (ξ : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  liftStepDet2D v dt τ x + fun i ↦ σ * Real.sqrt dt * ξ i

/-- Definitional unfolding of `liftStep2D`. -/
theorem liftStep2D_def (v : VelocityField 2) (σ dt τ : ℝ) (ξ x : Fin 2 → ℝ) :
    liftStep2D v σ dt τ ξ x = liftStepDet2D v dt τ x + fun i ↦ σ * Real.sqrt dt * ξ i := by rfl

/-- Pointwise coordinate evaluation of `liftStep2D`. -/
@[simp] theorem liftStep2D_apply (v : VelocityField 2) (σ dt τ : ℝ) (ξ x : Fin 2 → ℝ)
    (i : Fin 2) :
    liftStep2D v σ dt τ ξ x i = liftStepDet2D v dt τ x i + σ * Real.sqrt dt * ξ i := by rfl

/-- Lifted $\mathbb{R}^2$ trajectory `schemePath2DFrom v σ dt τ₀ ξ x₀ n` starting at initial
time `τ₀` and state `x₀`, driven by i.i.d. noise vectors `ξ n : Fin 2 → ℝ`. -/
def schemePath2DFrom (v : VelocityField 2) (σ dt τ₀ : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x₀
  | n + 1 => liftStep2D v σ dt (τ₀ + (n : ℝ) * dt) (ξ n) (schemePath2DFrom v σ dt τ₀ ξ x₀ n)

/-- Initial state of `schemePath2DFrom`. -/
@[simp] theorem schemePath2DFrom_zero (v : VelocityField 2) (σ dt τ₀ : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) : schemePath2DFrom v σ dt τ₀ ξ x₀ 0 = x₀ := by rfl

/-- Recursive step of `schemePath2DFrom`. -/
@[simp] theorem schemePath2DFrom_succ (v : VelocityField 2) (σ dt τ₀ : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    schemePath2DFrom v σ dt τ₀ ξ x₀ (n + 1) =
      liftStep2D v σ dt (τ₀ + (n : ℝ) * dt) (ξ n) (schemePath2DFrom v σ dt τ₀ ξ x₀ n) :=
  by rfl

/-- Lifted $\mathbb{R}^2$ numerical trajectory `X^n` starting at `τ₀ = 0`. -/
def schemePath2D (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) :
    ℕ → Fin 2 → ℝ :=
  schemePath2DFrom v σ dt 0 ξ x₀

/-- Definitional unfolding of `schemePath2D`. -/
theorem schemePath2D_def (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) : schemePath2D v σ dt ξ x₀ = schemePath2DFrom v σ dt 0 ξ x₀ := by rfl

/-- Evaluation of `schemePath2D` at step `0`. -/
@[simp] theorem schemePath2D_zero (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) : schemePath2D v σ dt ξ x₀ 0 = x₀ := by rfl

/-- Recursive step of `schemePath2D`. -/
@[simp] theorem schemePath2D_succ (v : VelocityField 2) (σ dt : ℝ) (ξ : ℕ → Fin 2 → ℝ)
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    schemePath2D v σ dt ξ x₀ (n + 1) =
      liftStep2D v σ dt ((n : ℝ) * dt) (ξ n) (schemePath2D v σ dt ξ x₀ n) := by
  simp [schemePath2D_def v]

end DeterministicAndPath

/-! ### 2. Transition Kernels and Discrete Flow Operators -/

section KernelsAndFlowOperators

/-- Two-dimensional standard Gaussian noise measure `Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)`.
-/
def stdGaussian2D : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussian2D`. -/
theorem stdGaussian2D_def : stdGaussian2D = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
  rfl

instance instIsProbabilityMeasureStdGaussian2D : IsProbabilityMeasure stdGaussian2D := by
  rw [stdGaussian2D_def]
  exact Measure.pi.instIsProbabilityMeasure _

private theorem measurable_torusStepNoise (v : VelocityField 2) (σ dt : ℝ) :
    Measurable (fun q : SpaceTimeTorus 2 × (Fin 2 → ℝ) ↦
      torusStepDet2D v dt q.1.1 q.1.2 +
        fun i ↦ ((σ * Real.sqrt dt * q.2 i : ℝ) : UnitAddCircle)) :=
  ((measurable_torusStepDet2D v dt).comp measurable_fst).add
    (measurable_pi_iff.mpr fun i ↦ (AddCircle.measurable_mk').comp
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))

private theorem measurable_noiseMap (v : VelocityField 2) (σ dt : ℝ) (p : SpaceTimeTorus 2) :
    Measurable (fun ξ : Fin 2 → ℝ ↦
      torusStepDet2D v dt p.1 p.2 +
        fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)) :=
  measurable_const.add (measurable_pi_iff.mpr fun i ↦
    (AddCircle.measurable_mk').comp (measurable_const.mul (measurable_pi_apply i)))

/-- Joint space-time-indexed spatial transition kernel
`(τ, x) ↦ stepKernel2D v σ dt τ x : Kernel (SpaceTimeTorus 2) (UnitAddTorus (Fin 2))`. -/
def stepKernel2DMap (v : VelocityField 2) (σ dt : ℝ) :
    Kernel (SpaceTimeTorus 2) (UnitAddTorus (Fin 2)) where
  toFun p := stdGaussian2D.map fun ξ ↦
    torusStepDet2D v dt p.1 p.2 + fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmap : ∀ p : SpaceTimeTorus 2,
        (stdGaussian2D.map fun ξ ↦ torusStepDet2D v dt p.1 p.2 +
            fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)) s =
          ∫⁻ ξ : Fin 2 → ℝ,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusStepDet2D v dt p.1 p.2 +
              fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle)) ∂stdGaussian2D := fun p ↦ by
      rw [Measure.map_apply (measurable_noiseMap v σ dt p) hs,
        ← lintegral_indicator_one (hs.preimage (measurable_noiseMap v σ dt p))]
      rfl
    simp_rw [hmap]
    exact ((Measurable.indicator measurable_const hs).comp
      (measurable_torusStepNoise v σ dt)).lintegral_prod_right'

/-- Evaluation of `stepKernel2DMap`. -/
@[simp] theorem stepKernel2DMap_apply (v : VelocityField 2) (σ dt : ℝ) (p : SpaceTimeTorus 2) :
    stepKernel2DMap v σ dt p = stdGaussian2D.map fun ξ ↦
      torusStepDet2D v dt p.1 p.2 + fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle) :=
  by rfl

/-- `stepKernel2DMap` is a Markov kernel. -/
instance instIsMarkovKernelStepKernel2DMap (v : VelocityField 2) (σ dt : ℝ) :
    IsMarkovKernel (stepKernel2DMap v σ dt) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [stepKernel2DMap_apply, Measure.map_apply (measurable_noiseMap v σ dt p) .univ]
  simp [measure_univ]

/-- Single-step Markov transition kernel on `UnitAddTorus (Fin 2)` induced by `scheme` at time
`τ`, time step `dt`, and molecular diffusivity `σ`. -/
def stepKernel2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2)) :=
  Kernel.comap (stepKernel2DMap v σ dt) (fun x ↦ (τ, x)) measurable_prodMk_left

/-- Definitional unfolding of `stepKernel2D`. -/
theorem stepKernel2D_def (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    stepKernel2D v σ dt τ =
      Kernel.comap (stepKernel2DMap v σ dt) (fun x ↦ (τ, x)) measurable_prodMk_left :=
  by rfl

/-- Evaluation of `stepKernel2D`. -/
@[simp] theorem stepKernel2D_apply (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin 2)) :
    stepKernel2D v σ dt τ x = stdGaussian2D.map fun ξ ↦
      torusStepDet2D v dt τ x + fun i ↦ ((σ * Real.sqrt dt * ξ i : ℝ) : UnitAddCircle) := by
  rw [stepKernel2D_def v, Kernel.comap_apply, stepKernel2DMap_apply v]

/-- `stepKernel2D` is a Markov kernel. -/
instance instIsMarkovKernelStepKernel2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    IsMarkovKernel (stepKernel2D v σ dt τ) := by
  rw [stepKernel2D_def]
  infer_instance

/-- Joint space-time single-step Markov kernel on `SpaceTimeTorus 2`, advancing time by `dt` and
state by `stepKernel2D`. -/
def spaceTimeStepKernel2D (v : VelocityField 2) (σ dt : ℝ) :
    Kernel (SpaceTimeTorus 2) (SpaceTimeTorus 2) :=
  (Kernel.deterministic (fun p : SpaceTimeTorus 2 ↦ p.1 + (dt : UnitAddCircle))
    (measurable_fst.add measurable_const)) ×ₖ stepKernel2DMap v σ dt

/-- Definitional unfolding of `spaceTimeStepKernel2D`. -/
theorem spaceTimeStepKernel2D_def (v : VelocityField 2) (σ dt : ℝ) :
    spaceTimeStepKernel2D v σ dt =
      (Kernel.deterministic (fun p : SpaceTimeTorus 2 ↦ p.1 + (dt : UnitAddCircle))
        (measurable_fst.add measurable_const)) ×ₖ stepKernel2DMap v σ dt :=
  by rfl

/-- `spaceTimeStepKernel2D` is a Markov kernel. -/
instance instIsMarkovKernelSpaceTimeStepKernel2D (v : VelocityField 2) (σ dt : ℝ) :
    IsMarkovKernel (spaceTimeStepKernel2D v σ dt) := by
  rw [spaceTimeStepKernel2D_def]
  infer_instance

/-- Measure-level evaluation of `spaceTimeStepKernel2D`. -/
@[simp] theorem spaceTimeStepKernel2D_apply (v : VelocityField 2) (σ dt : ℝ)
    (p : SpaceTimeTorus 2) :
    spaceTimeStepKernel2D v σ dt p =
      (Measure.dirac (p.1 + (dt : UnitAddCircle))).prod (stepKernel2D v σ dt p.1 p.2) := by
  rw [spaceTimeStepKernel2D_def v, Kernel.prod_apply, Kernel.deterministic_apply,
    stepKernel2D_apply v, stepKernel2DMap_apply v]

/-- `k`-step transition kernel on `UnitAddTorus (Fin 2)` starting at time `τ` with step `dt`. -/
def multiStepKernel2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    ℕ → Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2))
  | 0 => Kernel.id
  | k + 1 =>
      stepKernel2D v σ dt (τ + ((k : ℝ) * dt : UnitAddCircle)) ∘ₖ
        multiStepKernel2D v σ dt τ k

/-- `0`-step transition kernel is the identity kernel. -/
@[simp] theorem multiStepKernel2D_zero (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle) :
    multiStepKernel2D v σ dt τ 0 = Kernel.id := by rfl

/-- Inductive step of `multiStepKernel2D`. -/
@[simp] theorem multiStepKernel2D_succ (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (k : ℕ) :
    multiStepKernel2D v σ dt τ (k + 1) =
      stepKernel2D v σ dt (τ + ((k : ℝ) * dt : UnitAddCircle)) ∘ₖ
        multiStepKernel2D v σ dt τ k :=
  by rfl

/-- Every `multiStepKernel2D` is a Markov kernel. -/
instance instIsMarkovKernelMultiStepKernel2D (v : VelocityField 2) (σ dt : ℝ) (τ : UnitAddCircle)
    (k : ℕ) : IsMarkovKernel (multiStepKernel2D v σ dt τ k) := by
  induction k with
  | zero => rw [multiStepKernel2D_zero]; infer_instance
  | succ k _ => rw [multiStepKernel2D_succ]; infer_instance

/-- One-period transition kernel on `UnitAddTorus (Fin 2)` from time `τ` to `τ + 1` with time
step $\Delta t = 1/N$. -/
def periodKernel2D (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle) :
    Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2)) :=
  multiStepKernel2D v σ (1 / (N : ℝ)) τ N

/-- Definitional unfolding of `periodKernel2D`. -/
theorem periodKernel2D_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle) :
    periodKernel2D v σ N τ = multiStepKernel2D v σ (1 / (N : ℝ)) τ N := by rfl

/-- `periodKernel2D` is a Markov kernel. -/
instance instIsMarkovKernelPeriodKernel2D (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (τ : UnitAddCircle) : IsMarkovKernel (periodKernel2D v σ N τ) := by
  rw [periodKernel2D_def]
  infer_instance

/-- Discrete space-time flow operator $I_{\Delta t}$ acting on functions on `SpaceTimeTorus 2`.
-/
def flowOp2D (v : VelocityField 2) (σ dt : ℝ) (φ : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) : ℝ :=
  ∫ q, φ q ∂spaceTimeStepKernel2D v σ dt p

/-- Definitional unfolding of `flowOp2D`. -/
theorem flowOp2D_def (v : VelocityField 2) (σ dt : ℝ) (φ : SpaceTimeTorus 2 → ℝ) :
    flowOp2D v σ dt φ = fun p ↦ ∫ q, φ q ∂spaceTimeStepKernel2D v σ dt p := by rfl

/-- Pointwise evaluation of `flowOp2D`. -/
@[simp] theorem flowOp2D_apply (v : VelocityField 2) (σ dt : ℝ) (φ : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) :
    flowOp2D v σ dt φ p = ∫ q, φ q ∂spaceTimeStepKernel2D v σ dt p := by rfl

/-- One-step space-time flow expressed as spatial integration against `stepKernel2D`. -/
theorem flowOp2D_eq_integral_stepKernel2D (v : VelocityField 2) (σ dt : ℝ)
    {φ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ)
    {M : ℝ} (hφb : ∀ p, |φ p| ≤ M) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    flowOp2D v σ dt φ (τ, x) =
      ∫ y : UnitAddTorus (Fin 2), φ (τ + (dt : UnitAddCircle), y) ∂stepKernel2D v σ dt τ x := by
  rw [flowOp2D_apply, spaceTimeStepKernel2D_apply]
  have hint : Integrable φ ((Measure.dirac (τ + (dt : UnitAddCircle))).prod
      (stepKernel2D v σ dt τ x)) :=
    .of_bound hφm.aestronglyMeasurable M (Eventually.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using hφb p)
  rw [MeasureTheory.integral_prod _ hint, integral_dirac]

/-- Discrete 1-period spatial flow operator $I_{\tau, 1+\tau}$ on `UnitAddTorus (Fin 2)`. -/
def periodOp2D (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle)
    (ψ : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) : ℝ :=
  ∫ y, ψ y ∂periodKernel2D v σ N τ x

/-- Definitional unfolding of `periodOp2D`. -/
theorem periodOp2D_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle)
    (ψ : UnitAddTorus (Fin 2) → ℝ) :
    periodOp2D v σ N τ ψ = fun x ↦ ∫ y, ψ y ∂periodKernel2D v σ N τ x := by rfl

/-- Pointwise evaluation of `periodOp2D`. -/
@[simp] theorem periodOp2D_apply (v : VelocityField 2) (σ : ℝ) (N : ℕ) (τ : UnitAddCircle)
    (ψ : UnitAddTorus (Fin 2) → ℝ) (x : UnitAddTorus (Fin 2)) :
    periodOp2D v σ N τ ψ x = ∫ y, ψ y ∂periodKernel2D v σ N τ x := by rfl

/-- Iterating `flowOp2D` $k$ times integrates against `multiStepKernel2D`. -/
theorem flowOp2D_iterate_eq_multiStepKernel2D (v : VelocityField 2) (σ dt : ℝ)
    {φ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ) {M : ℝ} (hφb : ∀ p, |φ p| ≤ M)
    (k : ℕ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    (flowOp2D v σ dt)^[k] φ (τ, x) =
      ∫ y : UnitAddTorus (Fin 2), φ (τ + ((k : ℝ) * dt : UnitAddCircle), y)
        ∂multiStepKernel2D v σ dt τ k x := by
  induction k generalizing φ with
  | zero =>
    simp [Kernel.id_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hfm : StronglyMeasurable (flowOp2D v σ dt φ) := by
      rw [flowOp2D_def]
      exact hφm.integral_kernel
    have hfb : ∀ p : SpaceTimeTorus 2, |flowOp2D v σ dt φ p| ≤ M := fun p ↦ by
      rw [flowOp2D_apply]
      have hint : Integrable φ (spaceTimeStepKernel2D v σ dt p) :=
        .of_bound hφm.aestronglyMeasurable M (Eventually.of_forall fun q ↦ by
          simpa only [Real.norm_eq_abs] using hφb q)
      refine (abs_integral_le_integral_abs).trans ?_
      have h1 : ∫ q, |φ q| ∂spaceTimeStepKernel2D v σ dt p ≤
          ∫ _ : SpaceTimeTorus 2, M ∂spaceTimeStepKernel2D v σ dt p :=
        integral_mono hint.abs (integrable_const _) fun q ↦ hφb q
      simpa [measure_univ] using h1
    rw [ih hfm hfb]
    have hk : (τ + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle)) =
        (τ + ((k : ℝ) * dt : UnitAddCircle)) + (dt : UnitAddCircle) := by
      push_cast
      rw [add_mul, one_mul, QuotientAddGroup.mk_add, add_assoc]
    have hstep : (fun y : UnitAddTorus (Fin 2) ↦
          flowOp2D v σ dt φ (τ + ((k : ℝ) * dt : UnitAddCircle), y)) =
        fun y ↦ ∫ z : UnitAddTorus (Fin 2),
          φ ((τ + ((k : ℝ) * dt : UnitAddCircle)) + (dt : UnitAddCircle), z)
            ∂stepKernel2D v σ dt (τ + ((k : ℝ) * dt : UnitAddCircle)) y := funext fun y ↦
      flowOp2D_eq_integral_stepKernel2D v σ dt hφm hφb _ y
    rw [hstep, multiStepKernel2D_succ]
    have hint2 : Integrable (fun z ↦
        φ ((τ + ((k : ℝ) * dt : UnitAddCircle)) + (dt : UnitAddCircle), z))
        ((stepKernel2D v σ dt (τ + ((k : ℝ) * dt : UnitAddCircle)) ∘ₖ
          multiStepKernel2D v σ dt τ k) x) :=
      .of_bound (hφm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        M (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hφb _)
    have heq := (Kernel.integral_comp hint2).symm
    simpa only [hk] using heq

/-- When $\Delta t = 1/N$ ($N \ge 1$), one full time-period iterate $(I_{\Delta t})^N$ agrees
with the 1-period spatial operator $I_{\tau, 1+\tau}$. -/
theorem flowOp2D_pow_N_eq_periodOp2D (v : VelocityField 2) (σ : ℝ) {N : ℕ} (hN : 0 < N)
    {φ : SpaceTimeTorus 2 → ℝ} (hφm : StronglyMeasurable φ) {M : ℝ} (hφb : ∀ p, |φ p| ≤ M)
    (τ : UnitAddCircle) (x : UnitAddTorus (Fin 2)) :
    (flowOp2D v σ (1 / (N : ℝ)))^[N] φ (τ, x) =
      periodOp2D v σ N τ (fun y ↦ φ (τ, y)) x := by
  have hper : ((N : ℝ) * (1 / (N : ℝ)) : UnitAddCircle) = 0 := by
    have h1 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNr]
    rw [h1]
    exact AddCircle.coe_period 1
  rw [flowOp2D_iterate_eq_multiStepKernel2D v σ (1 / (N : ℝ)) hφm hφb N τ x,
    hper, add_zero, periodOp2D_apply, periodKernel2D_def]

end KernelsAndFlowOperators

end Papers.arxiv_2106_00953
