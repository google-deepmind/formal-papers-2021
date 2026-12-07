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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2106_00953.Defs

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# High-Dimensional Shear-Splitting Scheme `(772)` and Haar Invariance for `arxiv-2106.00953`

Formalization of the general $d$-dimensional shear-splitting scheme `(772)`
(`scheme:multiDimension`) from Section 4.5 of Zhongjian Wang, Jack Xin, and Zhiwen Zhang (2021),
*"Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of 3D
time-dependent flows"* (`arXiv:2106.00953v1`):

1. **Shear-splitting scheme `(772)`**: sequential coordinate shear updates `liftStepSeq` on
   $\mathbb{R}^d$ and `torusStepSeq` on `UnitAddTorus (Fin d)`, full deterministic steps
   `liftStepDetMultiD` and `torusStepDetMultiD`, quotient commutation `torusStepDetMultiD_coe`,
   continuity `continuous_torusStepDetMultiD`, standard Gaussian noise `stdGaussianMultiD`, and
   the single-step, $k$-step, and 1-period Markov transition kernels `stepKernelMultiDMap`,
   `stepKernelMultiD`, `multiStepKernelMultiD`, and `periodKernelMultiD`.
2. **Haar preservation & invariance**: coordinate-by-coordinate Fubini/translation-invariance proof
   that `torusStepDetMultiD` preserves Haar `volume` on `UnitAddTorus (Fin d)`
   (`measurePreserving_torusStepDetMultiD`), and invariance of `volume` under `stepKernelMultiD`,
   `multiStepKernelMultiD`, and `periodKernelMultiD`.

## Main declarations

* `Papers.«arxiv-2106.00953».liftStepSeq`, `Papers.«arxiv-2106.00953».liftStepDetMultiD`,
  `Papers.«arxiv-2106.00953».torusStepSeq`, `Papers.«arxiv-2106.00953».torusStepDetMultiD`
* `Papers.«arxiv-2106.00953».stdGaussianMultiD`, `Papers.«arxiv-2106.00953».stepKernelMultiDMap`,
  `Papers.«arxiv-2106.00953».stepKernelMultiD`, `Papers.«arxiv-2106.00953».multiStepKernelMultiD`,
  `Papers.«arxiv-2106.00953».periodKernelMultiD`
* `Papers.«arxiv-2106.00953».measurePreserving_torusStepDetMultiD`,
  `Papers.«arxiv-2106.00953».invariant_volume_stepKernelMultiD`,
  `Papers.«arxiv-2106.00953».invariant_volume_multiStepKernelMultiD`,
  `Papers.«arxiv-2106.00953».invariant_volume_periodKernelMultiD`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.5 (`sec:HighDimensionalCases`), Eqns. `(751)` (`eqn:multiDSDE`) and `(772)`
  (`scheme:multiDimension`), plus the Haar volume-preservation argument in lines 783–788.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2106_00953

/-! ### 1. High-Dimensional Shear-Splitting Scheme `(772)` -/

section MultiDimScheme

/-- Sequential deterministic shear updates on $\mathbb{R}^d$ over coordinates `0 .. min k d - 1`
at time `τ` and step size `dt`. -/
def liftStepSeq {d : ℕ} (v : VelocityField d) (dt τ : ℝ) : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, x => x
  | k + 1, x =>
      let y := liftStepSeq v dt τ k x
      if hk : k < d then
        Function.update y ⟨k, hk⟩
          (y ⟨k, hk⟩ + dt * v.val ⟨k, hk⟩ (spaceTimeLift (τ + dt / 2) y))
      else y

@[simp] theorem liftStepSeq_zero {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (x : Fin d → ℝ) :
    liftStepSeq v dt τ 0 x = x := by rfl

@[simp] theorem liftStepSeq_succ {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (k : ℕ)
    (x : Fin d → ℝ) :
    liftStepSeq v dt τ (k + 1) x =
      if hk : k < d then
        let y := liftStepSeq v dt τ k x
        Function.update y ⟨k, hk⟩
          (y ⟨k, hk⟩ + dt * v.val ⟨k, hk⟩ (spaceTimeLift (τ + dt / 2) y))
      else liftStepSeq v dt τ k x := by rfl

/-- Full deterministic shear-splitting step on $\mathbb{R}^d$ for `(772)`. -/
def liftStepDetMultiD {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  liftStepSeq v dt τ d x

theorem liftStepDetMultiD_def {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (x : Fin d → ℝ) :
    liftStepDetMultiD v dt τ x = liftStepSeq v dt τ d x := by rfl

/-- Sequential deterministic shear updates on `UnitAddTorus (Fin d)` over `0 .. min k d - 1`. -/
def torusStepSeq {d : ℕ} (v : VelocityField d) (dt : ℝ) (τ : UnitAddCircle) :
    ℕ → UnitAddTorus (Fin d) → UnitAddTorus (Fin d)
  | 0, x => x
  | k + 1, x =>
      let y := torusStepSeq v dt τ k x
      if hk : k < d then
        Function.update y ⟨k, hk⟩
          (y ⟨k, hk⟩ + ((dt * v.val ⟨k, hk⟩
            (τ + ((dt / 2 : ℝ) : UnitAddCircle), y) : ℝ) : UnitAddCircle))
      else y

@[simp] theorem torusStepSeq_zero {d : ℕ} (v : VelocityField d) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin d)) : torusStepSeq v dt τ 0 x = x := by rfl

@[simp] theorem torusStepSeq_succ {d : ℕ} (v : VelocityField d) (dt : ℝ) (τ : UnitAddCircle)
    (k : ℕ) (x : UnitAddTorus (Fin d)) :
    torusStepSeq v dt τ (k + 1) x =
      if hk : k < d then
        let y := torusStepSeq v dt τ k x
        Function.update y ⟨k, hk⟩
          (y ⟨k, hk⟩ + ((dt * v.val ⟨k, hk⟩
            (τ + ((dt / 2 : ℝ) : UnitAddCircle), y) : ℝ) : UnitAddCircle))
      else torusStepSeq v dt τ k x := by rfl

/-- Full deterministic shear-splitting step on `UnitAddTorus (Fin d)` for `(772)`. -/
def torusStepDetMultiD {d : ℕ} (v : VelocityField d) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin d)) : UnitAddTorus (Fin d) :=
  torusStepSeq v dt τ d x

theorem torusStepDetMultiD_def {d : ℕ} (v : VelocityField d) (dt : ℝ) (τ : UnitAddCircle)
    (x : UnitAddTorus (Fin d)) :
    torusStepDetMultiD v dt τ x = torusStepSeq v dt τ d x := by rfl

/-- `torusStepSeq` commutes with quotient projection from $\mathbb{R}^d$ to `UnitAddTorus`. -/
theorem torusStepSeq_coe {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (k : ℕ) (x : Fin d → ℝ) :
    torusStepSeq v dt (τ : UnitAddCircle) k (fun i ↦ (x i : UnitAddCircle)) =
      fun i ↦ (liftStepSeq v dt τ k x i : UnitAddCircle) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [torusStepSeq_succ, liftStepSeq_succ]
      split_ifs with hk
      · rw [ih]; ext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp only [Function.update_self, QuotientAddGroup.mk_add, spaceTimeLift_apply]
        · simp [Function.update_of_ne hj]
      · exact ih

/-- `torusStepDetMultiD` commutes with quotient projection from $\mathbb{R}^d$ to `UnitAddTorus`.
-/
theorem torusStepDetMultiD_coe {d : ℕ} (v : VelocityField d) (dt τ : ℝ) (x : Fin d → ℝ) :
    torusStepDetMultiD v dt (τ : UnitAddCircle) (fun i ↦ (x i : UnitAddCircle)) =
      fun i ↦ (liftStepDetMultiD v dt τ x i : UnitAddCircle) :=
  torusStepSeq_coe v dt τ d x

/-- Joint continuity of `torusStepSeq` in `(τ, x)`. -/
@[fun_prop] theorem continuous_torusStepSeq {d : ℕ} (v : VelocityField d) (dt : ℝ) (k : ℕ) :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      torusStepSeq v dt p.1 k p.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
      simp only [torusStepSeq_succ]
      split_ifs with hk
      · refine continuous_pi fun j ↦ ?_
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp only [Function.update_self]
          exact ((continuous_apply ⟨k, hk⟩).comp ih).add ((AddCircle.continuous_mk' 1).comp
            (continuous_const.mul ((v.smooth ⟨k, hk⟩).continuous.comp
              ((continuous_fst.add continuous_const).prodMk ih))))
        · simp only [Function.update_of_ne hj]; exact (continuous_apply j).comp ih
      · exact ih

/-- Joint continuity of `torusStepDetMultiD` in `(τ, x)`. -/
@[fun_prop] theorem continuous_torusStepDetMultiD {d : ℕ} (v : VelocityField d) (dt : ℝ) :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      torusStepDetMultiD v dt p.1 p.2) :=
  continuous_torusStepSeq v dt d

/-- Joint measurability of `torusStepDetMultiD` in `(τ, x)`. -/
@[fun_prop] theorem measurable_torusStepDetMultiD {d : ℕ} (v : VelocityField d) (dt : ℝ) :
    Measurable (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      torusStepDetMultiD v dt p.1 p.2) :=
  (continuous_torusStepDetMultiD v dt).measurable

/-- Standard $d$-dimensional Gaussian noise measure `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)`.
-/
def stdGaussianMultiD (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

theorem stdGaussianMultiD_def (d : ℕ) :
    stdGaussianMultiD d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussianMultiD (d : ℕ) :
    IsProbabilityMeasure (stdGaussianMultiD d) := by
  rw [stdGaussianMultiD_def]; exact Measure.pi.instIsProbabilityMeasure _

private def noiseShiftTorus {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ)
    (ξ : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle)

private theorem measurable_noiseShiftTorus {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Measurable (noiseShiftTorus M dt) :=
  measurable_pi_iff.mpr fun i ↦ (AddCircle.measurable_mk').comp <| measurable_const.mul <| by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Joint space-time-indexed spatial transition kernel `(τ, x) ↦ stepKernelMultiD v M dt τ x`. -/
def stepKernelMultiDMap {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) : Kernel (SpaceTimeTorus d) (UnitAddTorus (Fin d)) where
  toFun p := (stdGaussianMultiD d).map fun ξ ↦
    torusStepDetMultiD v dt p.1 p.2 + fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm (p : SpaceTimeTorus d) : Measurable (fun ξ : Fin d → ℝ ↦
        torusStepDetMultiD v dt p.1 p.2 + noiseShiftTorus M dt ξ) :=
      measurable_const.add (measurable_noiseShiftTorus M dt)
    have hmap (p : SpaceTimeTorus d) :
        ((stdGaussianMultiD d).map fun ξ ↦ torusStepDetMultiD v dt p.1 p.2 +
            fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle)) s =
          ∫⁻ ξ : Fin d → ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (torusStepDetMultiD v dt p.1 p.2 + noiseShiftTorus M dt ξ) ∂stdGaussianMultiD d := by
      change ((stdGaussianMultiD d).map fun ξ ↦
          torusStepDetMultiD v dt p.1 p.2 + noiseShiftTorus M dt ξ) s = _
      rw [Measure.map_apply (hm p) hs, ← lintegral_indicator_one ((hm p) hs)]
      simp [Set.indicator_apply]
    simp_rw [hmap]
    exact ((Measurable.indicator measurable_const hs).comp
      (((measurable_torusStepDetMultiD v dt).comp measurable_fst).add
        ((measurable_noiseShiftTorus M dt).comp measurable_snd))).lintegral_prod_right'

@[simp] theorem stepKernelMultiDMap_apply {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (p : SpaceTimeTorus d) :
    stepKernelMultiDMap v M dt p = (stdGaussianMultiD d).map fun ξ ↦
      torusStepDetMultiD v dt p.1 p.2 +
        fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle) := by rfl

instance instIsMarkovKernelStepKernelMultiDMap {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) : IsMarkovKernel (stepKernelMultiDMap v M dt) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  have hm : Measurable (fun ξ : Fin d → ℝ ↦
      torusStepDetMultiD v dt p.1 p.2 + noiseShiftTorus M dt ξ) :=
    measurable_const.add (measurable_noiseShiftTorus M dt)
  rw [stepKernelMultiDMap_apply]
  change ((stdGaussianMultiD d).map fun ξ ↦
      torusStepDetMultiD v dt p.1 p.2 + noiseShiftTorus M dt ξ) Set.univ = 1
  rw [Measure.map_apply hm .univ]; simp [measure_univ]

/-- Single-step Markov transition kernel on `UnitAddTorus (Fin d)` induced by `(772)`. -/
def stepKernelMultiD {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ)
    (τ : UnitAddCircle) : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) :=
  Kernel.comap (stepKernelMultiDMap v M dt) (fun x ↦ (τ, x)) measurable_prodMk_left

theorem stepKernelMultiD_def {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (τ : UnitAddCircle) :
    stepKernelMultiD v M dt τ =
      Kernel.comap (stepKernelMultiDMap v M dt) (fun x ↦ (τ, x))
        measurable_prodMk_left := by rfl

@[simp] theorem stepKernelMultiD_apply {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) (x : UnitAddTorus (Fin d)) :
    stepKernelMultiD v M dt τ x = (stdGaussianMultiD d).map fun ξ ↦
      torusStepDetMultiD v dt τ x +
        fun i ↦ ((Real.sqrt dt * M.mulVec ξ i : ℝ) : UnitAddCircle) := by
  rw [stepKernelMultiD_def v, Kernel.comap_apply, stepKernelMultiDMap_apply v]

instance instIsMarkovKernelStepKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) :
    IsMarkovKernel (stepKernelMultiD v M dt τ) := by
  rw [stepKernelMultiD_def]; infer_instance

/-- `k`-step transition kernel on `UnitAddTorus (Fin d)` for `(772)` starting at time `τ`. -/
def multiStepKernelMultiD {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) (τ : UnitAddCircle) : ℕ → Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d))
  | 0 => Kernel.id
  | k + 1 =>
      stepKernelMultiD v M dt (τ + ((k : ℝ) * dt : UnitAddCircle)) ∘ₖ
        multiStepKernelMultiD v M dt τ k

@[simp] theorem multiStepKernelMultiD_zero {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) :
    multiStepKernelMultiD v M dt τ 0 = Kernel.id := by rfl

@[simp] theorem multiStepKernelMultiD_succ {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) (k : ℕ) :
    multiStepKernelMultiD v M dt τ (k + 1) =
      stepKernelMultiD v M dt (τ + ((k : ℝ) * dt : UnitAddCircle)) ∘ₖ
        multiStepKernelMultiD v M dt τ k := by rfl

instance instIsMarkovKernelMultiStepKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) (k : ℕ) :
    IsMarkovKernel (multiStepKernelMultiD v M dt τ k) := by
  induction k with
  | zero => rw [multiStepKernelMultiD_zero]; infer_instance
  | succ k _ => rw [multiStepKernelMultiD_succ]; infer_instance

/-- One-period transition kernel on `UnitAddTorus (Fin d)` from `τ` to `τ + 1` with step
$\Delta t = 1/N$. -/
def periodKernelMultiD {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (τ : UnitAddCircle) : Kernel (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) :=
  multiStepKernelMultiD v M (1 / (N : ℝ)) τ N

theorem periodKernelMultiD_def {d : ℕ} (v : VelocityField d) (M : Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (τ : UnitAddCircle) :
    periodKernelMultiD v M N τ = multiStepKernelMultiD v M (1 / (N : ℝ)) τ N := by rfl

instance instIsMarkovKernelPeriodKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (τ : UnitAddCircle) :
    IsMarkovKernel (periodKernelMultiD v M N τ) := by
  rw [periodKernelMultiD_def]; infer_instance

end MultiDimScheme

/-! ### 2. Haar Volume Preservation and Invariant Measure -/

section HaarInvariance

private lemma measurePreserving_shearStep {d : ℕ} (idx : Fin d)
    {g : UnitAddTorus (Fin d) → UnitAddCircle} (hg_meas : Measurable g)
    (hg_indep : ∀ x y : UnitAddTorus (Fin d), (∀ j ≠ idx, x j = y j) → g x = g y) :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) ↦ Function.update x idx (x idx + g x))
      volume volume := by
  classical
  let S : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) :=
    fun x ↦ Function.update x idx (x idx + g x)
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = idx
    · subst hj
      have hm : Measurable (fun x : UnitAddTorus (Fin d) ↦ x j + g x) :=
        Measurable.add (measurable_pi_apply j) hg_meas
      simpa only [S, Function.update_self] using hm
    · simpa only [S, Function.update_of_ne hj] using measurable_pi_apply j
  refine ⟨hS_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hS_meas hA, ← lintegral_indicator_one (hS_meas hA),
    ← lintegral_indicator_one hA]
  change (∫⁻ x : UnitAddTorus (Fin d),
      (S ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂Measure.pi (fun _ ↦ volume)) =
    ∫⁻ x : UnitAddTorus (Fin d),
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂Measure.pi (fun _ ↦ volume)
  rw [← TauCeti.lintegral_pi_update (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas hA)) idx,
    ← TauCeti.lintegral_pi_update (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA) idx]
  refine lintegral_congr fun x ↦ ?_
  have hg_upd (y : UnitAddCircle) : g (Function.update x idx y) = g x :=
    hg_indep _ x fun j hj ↦ Function.update_of_ne hj y x
  have hind (y : UnitAddCircle) :
      (S ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x idx y) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Function.update x idx (y + g x)) := by
    have hS_upd : S (Function.update x idx y) = Function.update x idx (y + g x) := by
      simp only [S, Function.update_self, Function.update_idem, hg_upd]
    rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, hS_upd]
  simp_rw [hind]
  exact (measurePreserving_add_right (volume : Measure UnitAddCircle) (g x)).lintegral_comp
    ((measurable_const.indicator hA).comp (measurable_update x))

/-- Each intermediate shear step `torusStepSeq v dt τ k` preserves `volume` on `UnitAddTorus`. -/
theorem measurePreserving_torusStepSeq {d : ℕ} (v : VelocityField d) (dt : ℝ)
    (τ : UnitAddCircle) (k : ℕ) : MeasurePreserving (torusStepSeq v dt τ k) volume volume := by
  induction k with
  | zero => exact MeasurePreserving.id volume
  | succ k ih =>
      by_cases hk : k < d
      · let idx : Fin d := ⟨k, hk⟩
        let g : UnitAddTorus (Fin d) → UnitAddCircle := fun y ↦
          ((dt * v.val idx (τ + ((dt / 2 : ℝ) : UnitAddCircle), y) : ℝ) : UnitAddCircle)
        have hstep : torusStepSeq v dt τ (k + 1) =
            (fun y ↦ Function.update y idx (y idx + g y)) ∘ torusStepSeq v dt τ k := by
          ext y; simp [torusStepSeq_succ, hk, g, idx]
        rw [hstep]
        refine (measurePreserving_shearStep idx
          ((AddCircle.measurable_mk').comp (measurable_const.mul
            ((v.smooth idx).measurable.comp (measurable_const.prodMk measurable_id))))
          fun x y hxy ↦ ?_).comp ih
        exact congrArg (fun r : ℝ ↦ ((dt * r : ℝ) : UnitAddCircle))
          (v.indepCoord idx (τ + ((dt / 2 : ℝ) : UnitAddCircle)) x y hxy)
      · have hstep : torusStepSeq v dt τ (k + 1) = torusStepSeq v dt τ k := by
          ext y; simp [torusStepSeq_succ, hk]
        rw [hstep]; exact ih

/-- **Haar-volume preservation for `(772)`**: `torusStepDetMultiD v dt τ` preserves `volume`. -/
theorem measurePreserving_torusStepDetMultiD {d : ℕ} (v : VelocityField d) (dt : ℝ)
    (τ : UnitAddCircle) : MeasurePreserving (torusStepDetMultiD v dt τ) volume volume :=
  measurePreserving_torusStepSeq v dt τ d

/-- `volume` is invariant under `stepKernelMultiD v M dt τ`. -/
theorem invariant_volume_stepKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) :
    (stepKernelMultiD v M dt τ).Invariant volume := by
  classical
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (stepKernelMultiD v M dt τ).aemeasurable]
  have hrow (x : UnitAddTorus (Fin d)) :
      stepKernelMultiD v M dt τ x B = ∫⁻ ξ : Fin d → ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (torusStepDetMultiD v dt τ x + noiseShiftTorus M dt ξ) ∂stdGaussianMultiD d := by
    have hm : Measurable (fun ξ : Fin d → ℝ ↦
        torusStepDetMultiD v dt τ x + noiseShiftTorus M dt ξ) :=
      measurable_const.add (measurable_noiseShiftTorus M dt)
    rw [stepKernelMultiD_apply]
    change ((stdGaussianMultiD d).map fun ξ ↦
        torusStepDetMultiD v dt τ x + noiseShiftTorus M dt ξ) B = _
    rw [Measure.map_apply hm hB, ← lintegral_indicator_one (hm hB)]
    simp [Set.indicator_apply]
  simp_rw [hrow]
  have hmeas_pair : Measurable (fun p : UnitAddTorus (Fin d) × (Fin d → ℝ) ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (torusStepDetMultiD v dt τ p.1 + noiseShiftTorus M dt p.2)) :=
    (measurable_const.indicator hB).comp
      (((measurable_torusStepDetMultiD v dt).comp (measurable_const.prodMk measurable_fst)).add
        ((measurable_noiseShiftTorus M dt).comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner (ξ : Fin d → ℝ) :
      ∫⁻ x : UnitAddTorus (Fin d), B.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (torusStepDetMultiD v dt τ x + noiseShiftTorus M dt ξ) ∂volume = volume B := by
    calc ∫⁻ x : UnitAddTorus (Fin d), B.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (torusStepDetMultiD v dt τ x + noiseShiftTorus M dt ξ) ∂volume
        = ∫⁻ y : UnitAddTorus (Fin d),
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y + noiseShiftTorus M dt ξ) ∂volume :=
          (measurePreserving_torusStepDetMultiD v dt τ).lintegral_comp
            ((measurable_const.indicator hB).comp (measurable_id.add measurable_const))
      _ = ∫⁻ y : UnitAddTorus (Fin d), B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume :=
          (measurePreserving_add_right (volume : Measure (UnitAddTorus (Fin d)))
            (noiseShiftTorus M dt ξ)).lintegral_comp (measurable_const.indicator hB)
      _ = volume B := lintegral_indicator_one hB
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]

/-- `volume` is invariant under `multiStepKernelMultiD v M dt τ k`. -/
theorem invariant_volume_multiStepKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) (τ : UnitAddCircle) (k : ℕ) :
    (multiStepKernelMultiD v M dt τ k).Invariant volume := by
  induction k with
  | zero => exact Measure.id_comp
  | succ k ih =>
      rw [multiStepKernelMultiD_succ]
      exact (invariant_volume_stepKernelMultiD v M dt
        (τ + ((k : ℝ) * dt : UnitAddCircle))).comp ih

/-- `volume` is invariant under `periodKernelMultiD v M N τ`. -/
theorem invariant_volume_periodKernelMultiD {d : ℕ} (v : VelocityField d)
    (M : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (τ : UnitAddCircle) :
    (periodKernelMultiD v M N τ).Invariant volume :=
  invariant_volume_multiStepKernelMultiD v M (1 / (N : ℝ)) τ N

end HaarInvariance

end Papers.arxiv_2106_00953
