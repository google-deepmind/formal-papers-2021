/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Function Spaces, Exponents, Rescaling, and Weak Solutions for Einstein–de Sitter Waves

Foundational definitions and structural properties for the semilinear damped wave equation in the
generalized Einstein–de Sitter spacetime:

`u_{tt} - t^{-2k} Δ u + (μ / t) u_t = |u_t|^p` on `ℝ^N × [1, T)`,
with Cauchy data `u(x, 1) = ε f(x)` and `u_t(x, 1) = ε g(x)`.

## Main declarations

* `Papers.arxiv_2102_01137.L2Space`, `Papers.arxiv_2102_01137.H1Space`,
  `Papers.arxiv_2102_01137.h1ValueToL2`: canonical `L²(ℝ^N)` and `H¹(ℝ^N)` function spaces with
  the continuous value embedding `H¹ → L²` and its inner-product API.
* `Papers.arxiv_2102_01137.timeInterval`, `Papers.arxiv_2102_01137.timeSliceOpen`,
  `Papers.arxiv_2102_01137.openTimeSlice`, `Papers.arxiv_2102_01137.timeDeriv`,
  `Papers.arxiv_2102_01137.spatialGrad`, `Papers.arxiv_2102_01137.spatialLaplacian`,
  `Papers.arxiv_2102_01137.testFunctionSpatialSlice`: time intervals, space-time domains,
  differential operators, and test-function slices on `ℝ^N × ℝ`.
* `Papers.arxiv_2102_01137.glasseyExp`, `Papers.arxiv_2102_01137.tricomiExp`,
  `Papers.arxiv_2102_01137.criticalExpReal`, `Papers.arxiv_2102_01137.criticalExp`,
  `Papers.arxiv_2102_01137.scaleFun`, `Papers.arxiv_2102_01137.invScaleFun`,
  `Papers.arxiv_2102_01137.scaleExponent`, `Papers.arxiv_2102_01137.scaleConstant`,
  `Papers.arxiv_2102_01137.lifespanExponent`, `Papers.arxiv_2102_01137.lifespanBound`,
  `Papers.arxiv_2102_01137.classicalWaveEq_rescaled_iff`: critical exponents, dimensional shift,
  time rescaling, classical rescaled PDE equivalence, and lifespan upper-bound formula.
* `Papers.arxiv_2102_01137.WeakEq`, `Papers.arxiv_2102_01137.IntegratedWeakEq`,
  `Papers.arxiv_2102_01137.IsEnergySolution`, `Papers.arxiv_2102_01137.HasCompactPropagation`:
  weak formulations, energy-solution predicate, and finite-speed compact support condition.

## Source correspondence

* `arXiv:2102.01137v2`:
  - ``: Cauchy problem formalized by `Papers.arxiv_2102_01137.IsEnergySolution`
  - ``: `Papers.arxiv_2102_01137.glasseyExp`
  - ``: `Papers.arxiv_2102_01137.tricomiExp`
  - ``: `Papers.arxiv_2102_01137.criticalExpReal_shift`
  - ``: `Papers.arxiv_2102_01137.criticalExp_zero`
  - ``: `Papers.arxiv_2102_01137.criticalExp`
  - ``: `Papers.arxiv_2102_01137.scaleFun`
  - ``: `Papers.arxiv_2102_01137.classicalWaveEq_rescaled_iff`
  - ``, ``: `Papers.arxiv_2102_01137.WeakEq`,
    `Papers.arxiv_2102_01137.IsEnergySolution`
  - ``: `Papers.arxiv_2102_01137.IntegratedWeakEq`
  - ``: `Papers.arxiv_2102_01137.HasCompactPropagation`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_01137

open MeasureTheory Set Filter TopologicalSpace Metric Laplacian Gradient
open scoped Distributions ContDiff InnerProductSpace Topology

/-! ### Canonical spatial Sobolev spaces and time intervals -/

/-- The real Hilbert space `L²(ℝ^N)` with respect to Lebesgue measure. -/
abbrev L2Space (N : ℕ) :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))

/-- The first-order Sobolev space `H¹(ℝ^N) = W^{1,2}(ℝ^N)` with respect to Lebesgue measure. -/
abbrev H1Space (N : ℕ) :=
  TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤ 2

private theorem volume_restrict_top_eq (N : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem eLpNorm_congr_measure {α E : Type*} {m0 : MeasurableSpace α}
    [NormedAddCommGroup E] {f : α → E} {p : ENNReal} {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    eLpNorm f p μ₁ = eLpNorm f p μ₂ := by
  subst h
  rfl

private theorem norm_toLp_value_eq {N : ℕ} (w : H1Space N) :
    ‖(TauCeti.W1p.memLp_value w).toLp (TauCeti.W1p.value w)‖ = ‖TauCeti.W1p.value w‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_measure (volume_restrict_top_eq N).symm)

private theorem toLp_value_add {N : ℕ} (u v : H1Space N) :
    (TauCeti.W1p.memLp_value (u + v)).toLp (TauCeti.W1p.value (u + v)) =
      (TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u) +
        (TauCeti.W1p.memLp_value v).toLp (TauCeti.W1p.value v) := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  exact (TauCeti.W1p.value_add_ae u v).filter_mono
    (ae_mono (volume_restrict_top_eq N).ge)

private theorem toLp_value_smul {N : ℕ} (c : ℝ) (u : H1Space N) :
    (TauCeti.W1p.memLp_value (c • u)).toLp (TauCeti.W1p.value (c • u)) =
      c • (TauCeti.W1p.memLp_value u).toLp (TauCeti.W1p.value u) := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ ?_
  exact (TauCeti.W1p.value_smul_ae c u).filter_mono
    (ae_mono (volume_restrict_top_eq N).ge)

private def h1ValueToL2Linear (N : ℕ) : H1Space N →ₗ[ℝ] L2Space N where
  toFun := fun w ↦ (TauCeti.W1p.memLp_value w).toLp (TauCeti.W1p.value w)
  map_add' := toLp_value_add
  map_smul' := fun c u ↦ by rw [RingHom.id_apply]; exact toLp_value_smul c u

private theorem h1ValueToL2Linear_bound (N : ℕ) (w : H1Space N) :
    ‖h1ValueToL2Linear N w‖ ≤ 1 * ‖w‖ := by
  have h0 : ‖h1ValueToL2Linear N w‖ =
      ‖(TauCeti.W1p.memLp_value w).toLp (TauCeti.W1p.value w)‖ := by
    rfl
  rw [one_mul, h0]
  exact (norm_toLp_value_eq w).trans_le (TauCeti.W1p.norm_value_le w)

/-- The continuous linear value inclusion `H¹(ℝ^N) →L[ℝ] L²(ℝ^N)`. -/
def h1ValueToL2 (N : ℕ) : H1Space N →L[ℝ] L2Space N :=
  LinearMap.mkContinuous (h1ValueToL2Linear N) 1 (h1ValueToL2Linear_bound N)

/-- Defining formula for `h1ValueToL2`. -/
theorem h1ValueToL2_def (N : ℕ) (w : H1Space N) :
    h1ValueToL2 N w = (TauCeti.W1p.memLp_value w).toLp (TauCeti.W1p.value w) := by
  rfl

/-- Almost-everywhere evaluation of `h1ValueToL2` against `W1p.value`. -/
theorem h1ValueToL2_apply_ae {N : ℕ} (w : H1Space N) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      h1ValueToL2 N w x = TauCeti.W1p.value w x :=
  (TauCeti.W1p.memLp_value w).coeFn_toLp

/-- Norm bound `‖h1ValueToL2 N w‖ ≤ ‖w‖`. -/
theorem norm_h1ValueToL2_le {N : ℕ} (w : H1Space N) :
    ‖h1ValueToL2 N w‖ ≤ ‖w‖ := by
  rw [h1ValueToL2_def, norm_toLp_value_eq w]
  exact TauCeti.W1p.norm_value_le w

/-- Injectivity of the inclusion `H¹(ℝ^N) → L²(ℝ^N)`. -/
theorem h1ValueToL2_injective (N : ℕ) : Function.Injective (h1ValueToL2 N) := by
  intro u v huv
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have hae : (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      TauCeti.W1p.value v := by
    filter_upwards [h1ValueToL2_apply_ae u, h1ValueToL2_apply_ae v] with x hu hv
    rw [← hu, ← hv, huv]
  exact hae.filter_mono (ae_mono (volume_restrict_top_eq N).le)

/-- `L²` inner product with `h1ValueToL2 N w` written as a spatial integral. -/
theorem inner_h1ValueToL2_eq_integral {N : ℕ} (g : L2Space N) (w : H1Space N) :
    ⟪g, h1ValueToL2 N w⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin N), g x * TauCeti.W1p.value w x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1ValueToL2_apply_ae w] with x hx
  simp [RCLike.inner_apply, hx, mul_comm]

/-- The half-open existence time interval `[1, T)` in `ℝ` for `T : WithTop ℝ`. -/
def timeInterval (T : WithTop ℝ) : Set ℝ :=
  {t : ℝ | 1 ≤ t ∧ (t : WithTop ℝ) < T}

/-- Definitional unfolding of `timeInterval`. -/
theorem timeInterval_def (T : WithTop ℝ) :
    timeInterval T = {t : ℝ | 1 ≤ t ∧ (t : WithTop ℝ) < T} := by
  rfl

/-- Membership characterization for `timeInterval`. -/
@[simp, grind =]
theorem mem_timeInterval {T : WithTop ℝ} {t : ℝ} :
    t ∈ timeInterval T ↔ 1 ≤ t ∧ (t : WithTop ℝ) < T := by
  rfl

/-- Left endpoint membership `1 ∈ timeInterval T` whenever `1 < T`. -/
theorem one_mem_timeInterval {T : WithTop ℝ} (hT : (1 : WithTop ℝ) < T) :
    (1 : ℝ) ∈ timeInterval T :=
  ⟨le_rfl, by simpa using hT⟩

/-- Every `t ∈ timeInterval T` satisfies `0 < t`. -/
theorem pos_of_mem_timeInterval {T : WithTop ℝ} {t : ℝ} (ht : t ∈ timeInterval T) :
    0 < t :=
  zero_lt_one.trans_le ht.1

/-- Subinterval `[1, t]` lies in `timeInterval T` whenever `t ∈ timeInterval T`. -/
theorem Icc_subset_timeInterval {T : WithTop ℝ} {t : ℝ} (ht : t ∈ timeInterval T) :
    Icc (1 : ℝ) t ⊆ timeInterval T := fun _ hs ↦
  ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht.2⟩

/-- Unique differentiability on `timeInterval T` when `1 < T`. -/
theorem uniqueDiffOn_timeInterval {T : WithTop ℝ} (hT : (1 : WithTop ℝ) < T) :
    UniqueDiffOn ℝ (timeInterval T) := by
  cases T with
  | top =>
      have hEq : timeInterval (⊤ : WithTop ℝ) = Ici (1 : ℝ) := by
        ext t; simp [timeInterval]
      rw [hEq]
      exact uniqueDiffOn_Ici 1
  | coe b =>
      have hEq : timeInterval (b : WithTop ℝ) = Ico (1 : ℝ) b := by
        ext t; simp [timeInterval, WithTop.coe_lt_coe]
      rw [hEq]
      exact uniqueDiffOn_Ico 1 b

/-- The open space-time region `ℝ^N × (-∞, T)` supporting test functions on `ℝ^N × [1, T)`. -/
def timeSliceOpen (N : ℕ) (T : WithTop ℝ) : Opens (EuclideanSpace ℝ (Fin N) × ℝ) where
  carrier := {q : EuclideanSpace ℝ (Fin N) × ℝ | (q.2 : WithTop ℝ) < T}
  is_open' := by
    cases T with
    | top =>
        have hEq : {q : EuclideanSpace ℝ (Fin N) × ℝ | (q.2 : WithTop ℝ) < ⊤} = univ := by
          ext q; simp
        rw [hEq]
        exact isOpen_univ
    | coe b =>
        have hEq : {q : EuclideanSpace ℝ (Fin N) × ℝ | (q.2 : WithTop ℝ) < (b : WithTop ℝ)} =
            Prod.snd ⁻¹' Iio b := by
          ext q; simp [WithTop.coe_lt_coe]
        rw [hEq]
        exact isOpen_Iio.preimage continuous_snd

/-- Definitional unfolding of `timeSliceOpen`. -/
theorem timeSliceOpen_def (N : ℕ) (T : WithTop ℝ) :
    (timeSliceOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) =
      {q : EuclideanSpace ℝ (Fin N) × ℝ | (q.2 : WithTop ℝ) < T} := by
  rfl

/-- Membership characterization for `timeSliceOpen`. -/
@[simp, grind =]
theorem mem_timeSliceOpen {N : ℕ} {T : WithTop ℝ} {q : EuclideanSpace ℝ (Fin N) × ℝ} :
    q ∈ timeSliceOpen N T ↔ (q.2 : WithTop ℝ) < T := by
  rfl

/-- The open space-time cylinder `ℝ^N × (1, T)`. -/
def openTimeSlice (N : ℕ) (T : WithTop ℝ) : Opens (EuclideanSpace ℝ (Fin N) × ℝ) where
  carrier := {q : EuclideanSpace ℝ (Fin N) × ℝ | 1 < q.2 ∧ (q.2 : WithTop ℝ) < T}
  is_open' := by
    have hEq : {q : EuclideanSpace ℝ (Fin N) × ℝ | 1 < q.2 ∧ (q.2 : WithTop ℝ) < T} =
        (Prod.snd ⁻¹' Ioi (1 : ℝ)) ∩ (timeSliceOpen N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) := by
      ext q; rfl
    rw [hEq]
    exact (isOpen_Ioi.preimage continuous_snd).inter (timeSliceOpen N T).isOpen

/-- Definitional unfolding of `openTimeSlice`. -/
theorem openTimeSlice_def (N : ℕ) (T : WithTop ℝ) :
    (openTimeSlice N T : Set (EuclideanSpace ℝ (Fin N) × ℝ)) =
      {q : EuclideanSpace ℝ (Fin N) × ℝ | 1 < q.2 ∧ (q.2 : WithTop ℝ) < T} := by
  rfl

/-- Membership characterization for `openTimeSlice`. -/
@[simp, grind =]
theorem mem_openTimeSlice {N : ℕ} {T : WithTop ℝ} {q : EuclideanSpace ℝ (Fin N) × ℝ} :
    q ∈ openTimeSlice N T ↔ 1 < q.2 ∧ (q.2 : WithTop ℝ) < T := by
  rfl

/-! ### Space-time differential operators and spatial test-function slices -/

/-- Partial derivative with respect to time `∂_t F (x, t)`. -/
def timeDeriv {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  deriv (fun t ↦ F (q.1, t)) q.2

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) :
    timeDeriv F q = deriv (fun t ↦ F (q.1, t)) q.2 := by
  rfl

/-- Time derivative of a separated product `(x, t) ↦ a x * b t`. -/
theorem timeDeriv_mul_fst_snd {N : ℕ} (a : EuclideanSpace ℝ (Fin N) → ℝ) (b : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    timeDeriv (fun q ↦ a q.1 * b q.2) (x, t) = a x * deriv b t := by
  rw [timeDeriv_def]
  dsimp only
  exact deriv_const_mul_field (a x)

/-- Spatial gradient `∇_x F (x, t)`. -/
def spatialGrad {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∇ (fun x ↦ F (x, q.2)) q.1

/-- Definitional unfolding of `spatialGrad`. -/
theorem spatialGrad_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) :
    spatialGrad F q = ∇ (fun x ↦ F (x, q.2)) q.1 := by
  rfl

/-- Spatial gradient of a separated product `(x, t) ↦ a x * b t`. -/
theorem spatialGrad_mul_fst_snd {N : ℕ} (a : EuclideanSpace ℝ (Fin N) → ℝ) (b : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    spatialGrad (fun q ↦ a q.1 * b q.2) (x, t) = b t • ∇ a x := by
  rw [spatialGrad_def]
  dsimp only
  have hfun : (fun y ↦ a y * b t) = b t • a := funext fun y ↦ mul_comm _ _
  rw [hfun]
  simpa using TauCeti.gradient_const_smul (f := a) (x := x) (b t)

/-- Spatial Laplacian `Δ_x F (x, t)`. -/
def spatialLaplacian {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  Δ (fun x ↦ F (x, q.2)) q.1

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) × ℝ) :
    spatialLaplacian F q = Δ (fun x ↦ F (x, q.2)) q.1 := by
  rfl

/-- Spatial Laplacian of a separated product `(x, t) ↦ a x * b t`. -/
theorem spatialLaplacian_mul_fst_snd {N : ℕ} {a : EuclideanSpace ℝ (Fin N) → ℝ} (b : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (ha : ContDiffAt ℝ 2 a x) (t : ℝ) :
    spatialLaplacian (fun q ↦ a q.1 * b q.2) (x, t) = b t * Δ a x := by
  rw [spatialLaplacian_def]
  dsimp only
  have hfun : (fun y ↦ a y * b t) = fun y ↦ b t * a y := funext fun y ↦ mul_comm _ _
  have hmul := (ContDiffAt.laplacian_fun_mul (contDiffAt_const (c := b t)) ha)
  rw [hfun]
  simpa using hmul

/-- Spatial slice `x ↦ Φ (x, t)` of a space-time test function on `timeSliceOpen N T`. -/
def testFunctionSpatialSlice {N : ℕ} {T : WithTop ℝ} (Φ : 𝓓(timeSliceOpen N T, ℝ))
    (t : ℝ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) where
  toFun := fun x ↦ Φ (x, t)
  contDiff' := Φ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  hasCompactSupport' := by
    refine (Φ.hasCompactSupport.image continuous_fst).of_isClosed_subset
      (isClosed_tsupport _) ?_
    refine (tsupport_comp_subset_preimage (f := fun x ↦ (x, t)) Φ (by fun_prop)).trans ?_
    intro x hx
    exact ⟨(x, t), hx, rfl⟩
  tsupport_subset' := subset_univ _

/-- Pointwise evaluation of `testFunctionSpatialSlice`. -/
@[simp]
theorem testFunctionSpatialSlice_apply {N : ℕ} {T : WithTop ℝ} (Φ : 𝓓(timeSliceOpen N T, ℝ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    testFunctionSpatialSlice Φ t x = Φ (x, t) := by
  rfl

/-! ### Critical exponents, time rescaling, and lifespan formulas -/

/-- The Glassey critical exponent `p_G(N) := 1 + 2 / (N - 1)`. -/
def glasseyExp (N : ℕ) : ℝ :=
  1 + 2 / ((N : ℝ) - 1)

/-- Definitional unfolding of `glasseyExp`. -/
theorem glasseyExp_def (N : ℕ) : glasseyExp N = 1 + 2 / ((N : ℝ) - 1) := by
  rfl

/-- The Tricomi-type critical exponent `p_T(N, k) := 1 + 2 / ((1 - k)(N - 1) + k)`. -/
def tricomiExp (N : ℕ) (k : ℝ) : ℝ :=
  1 + 2 / ((1 - k) * ((N : ℝ) - 1) + k)

/-- Definitional unfolding of `tricomiExp`. -/
theorem tricomiExp_def (N : ℕ) (k : ℝ) :
    tricomiExp N k = 1 + 2 / ((1 - k) * ((N : ℝ) - 1) + k) := by
  rfl

/-- Real-dimensional extension of the Einstein–de Sitter critical exponent `p_E(d, k, μ)`. -/
def criticalExpReal (d k μ : ℝ) : ℝ :=
  1 + 2 / ((1 - k) * (d - 1) + k + μ)

/-- Definitional unfolding of `criticalExpReal`. -/
theorem criticalExpReal_def (d k μ : ℝ) :
    criticalExpReal d k μ = 1 + 2 / ((1 - k) * (d - 1) + k + μ) := by
  rfl

/-- The Einstein–de Sitter critical exponent `p_E(N, k, μ) := 1 + 2 / ((1 - k)(N - 1) + k + μ)`. -/
def criticalExp (N : ℕ) (k μ : ℝ) : ℝ :=
  criticalExpReal N k μ

/-- Definitional unfolding of `criticalExp`. -/
theorem criticalExp_def (N : ℕ) (k μ : ℝ) :
    criticalExp N k μ = 1 + 2 / ((1 - k) * ((N : ℝ) - 1) + k + μ) := by
  rfl

/-- Dimensional shift relation `p_E(d, k, μ) = p_E(d + μ / (1 - k), k, 0)`. -/
theorem criticalExpReal_shift {d k μ : ℝ} (hk : k ≠ 1) :
    criticalExpReal d k μ = criticalExpReal (d + μ / (1 - k)) k 0 := by
  have hk1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  simp only [criticalExpReal_def, add_zero]
  congr 2
  field_simp [hk1]
  ring

/-- Zero-damping specialization `p_E(N, k, 0) = p_T(N, k)`. -/
@[simp]
theorem criticalExp_zero (N : ℕ) (k : ℝ) :
    criticalExp N k 0 = tricomiExp N k := by
  rw [criticalExp_def, tricomiExp_def, add_zero]

/-- Combined dimensional shift and zero-damping identity
`p_E(N, k, μ) = p_E(N + μ / (1 - k), k, 0)`. -/
theorem criticalExp_eq_shifted_zero {N : ℕ} {k μ : ℝ} (hk : k ≠ 1) :
    criticalExp N k μ = criticalExpReal ((N : ℝ) + μ / (1 - k)) k 0 :=
  criticalExpReal_shift hk

/-- Recovery of the Glassey exponent from `tricomiExp` at `k = 0`. -/
@[simp]
theorem tricomiExp_zero (N : ℕ) : tricomiExp N 0 = glasseyExp N := by
  rw [tricomiExp_def, glasseyExp_def]
  ring_nf

/-- Recovery of the Glassey exponent at `k = 0, μ = 0`. -/
theorem criticalExp_zero_zero (N : ℕ) :
    criticalExp N 0 0 = glasseyExp N := by
  rw [criticalExp_zero, tricomiExp_zero]

/-- Positivity of the effective dimension `(1 - k)(N - 1) + k + μ` for `N ≥ 1`, `k < 1`,
`0 ≤ k`, and `0 < μ`. -/
theorem effectiveDim_pos {N : ℕ} (hN : 1 ≤ N) {k μ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : 0 < μ) :
    0 < (1 - k) * ((N : ℝ) - 1) + k + μ := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  nlinarith

/-- Strict inequality `1 < p_E(N, k, μ)` for `N ≥ 1`, `k ∈ [0, 1)`, `μ > 0`. -/
theorem one_lt_criticalExp {N : ℕ} (hN : 1 ≤ N) {k μ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : 0 < μ) :
    1 < criticalExp N k μ := by
  rw [criticalExp_def]
  have hden := effectiveDim_pos hN hk0 hk1 hμ
  linarith [div_pos zero_lt_two hden]

/-- Subcriticality characterization in terms of the lifespan denominator
`2 - ((1 - k)(N - 1) + k + μ)(p - 1)`. -/
theorem lifespanDenom_pos_iff {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : 0 < μ) :
    0 < 2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) ↔ pExp < criticalExp N k μ := by
  have hden := effectiveDim_pos hN hk0 hk1 hμ
  rw [criticalExp_def]
  constructor
  · intro h
    have hlt : ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) < 2 := by linarith
    have hdiv := (lt_div_iff₀' hden).mpr hlt
    linarith
  · intro h
    have hlt : pExp - 1 < 2 / ((1 - k) * ((N : ℝ) - 1) + k + μ) := by linarith
    have hmul := (lt_div_iff₀' hden).mp hlt
    linarith

/-- Criticality characterization `2 - ((1 - k)(N - 1) + k + μ)(p - 1) = 0 ↔ p = p_E(N, k, μ)`. -/
theorem lifespanDenom_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {k μ pExp : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hμ : 0 < μ) :
    2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1) = 0 ↔ pExp = criticalExp N k μ := by
  have hden := effectiveDim_pos hN hk0 hk1 hμ
  rw [criticalExp_def]
  constructor
  · intro h
    have hdiv : pExp - 1 = 2 / ((1 - k) * ((N : ℝ) - 1) + k + μ) :=
      (eq_div_iff hden.ne').mpr (by linarith)
    linarith
  · intro h
    have hmul := (eq_div_iff hden.ne').mp
      (by linarith : pExp - 1 = 2 / ((1 - k) * ((N : ℝ) - 1) + k + μ))
    linarith

/-- Time rescaling function `φ_k(t) := t^{1 - k} / (1 - k)`. -/
def scaleFun (k t : ℝ) : ℝ :=
  t ^ (1 - k) / (1 - k)

/-- Definitional unfolding of `scaleFun`. -/
theorem scaleFun_def (k t : ℝ) : scaleFun k t = t ^ (1 - k) / (1 - k) := by
  rfl

/-- At `k = 0`, `φ_0(t) = t` for all `t : ℝ`. -/
@[simp]
theorem scaleFun_zero (t : ℝ) : scaleFun 0 t = t := by
  simp [scaleFun_def]

/-- Positivity `0 < φ_k(t)` for `k < 1` and `0 < t`. -/
theorem scaleFun_pos {k t : ℝ} (hk : k < 1) (ht : 0 < t) : 0 < scaleFun k t :=
  div_pos (Real.rpow_pos_of_pos ht _) (sub_pos.mpr hk)

/-- Lower bound `1 ≤ φ_k(t)` for `0 ≤ k < 1` and `1 ≤ t`. -/
theorem one_le_scaleFun {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht : 1 ≤ t) :
    1 ≤ scaleFun k t := by
  rw [scaleFun_def, one_le_div (sub_pos.mpr hk1)]
  have h1 : (1 : ℝ) ≤ t ^ (1 - k) := Real.one_le_rpow ht (sub_pos.mpr hk1).le
  linarith

/-- Continuity of `scaleFun k` on `(0, ∞)`. -/
theorem continuousOn_scaleFun (k : ℝ) : ContinuousOn (scaleFun k) (Ioi 0) := by
  refine ContinuousOn.div_const ?_ (1 - k)
  exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)

/-- Derivative of `scaleFun k` on `(0, ∞)`: `φ_k'(t) = t^{-k}`. -/
theorem hasDerivAt_scaleFun {k t : ℝ} (hk : k ≠ 1) (ht : 0 < t) :
    HasDerivAt (scaleFun k) (t ^ (-k)) t := by
  have hk1 : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  have hr : HasDerivAt (fun s : ℝ ↦ s ^ (1 - k)) ((1 - k) * t ^ (1 - k - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine (hr.div_const (1 - k)).congr_deriv ?_
  have hexp : 1 - k - 1 = -k := by ring
  rw [hexp, mul_div_cancel_left₀ _ hk1]

/-- Explicit derivative formula `deriv (scaleFun k) t = t^{-k}` for `k ≠ 1`, `0 < t`. -/
theorem deriv_scaleFun {k t : ℝ} (hk : k ≠ 1) (ht : 0 < t) :
    deriv (scaleFun k) t = t ^ (-k) :=
  (hasDerivAt_scaleFun hk ht).deriv

/-- Strict monotonicity of `scaleFun k` on `(0, ∞)` for `k < 1`. -/
theorem strictMonoOn_scaleFun {k : ℝ} (hk : k < 1) :
    StrictMonoOn (scaleFun k) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_scaleFun k) fun t ht ↦ ?_
  have htp : 0 < t := by simpa [interior_Ioi] using ht
  rw [deriv_scaleFun hk.ne htp]
  exact Real.rpow_pos_of_pos htp (-k)

/-- Unbounded growth `φ_k(t) → ∞` as `t → ∞` for `k < 1`. -/
theorem tendsto_scaleFun_atTop {k : ℝ} (hk : k < 1) :
    Tendsto (scaleFun k) atTop atTop := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have hr : Tendsto (fun t : ℝ ↦ t ^ (1 - k)) atTop atTop := tendsto_rpow_atTop h1k
  exact hr.atTop_div_const h1k

/-- Inverse time rescaling function `φ_k^{-1}(τ) := ((1 - k) τ)^{1 / (1 - k)}`. -/
def invScaleFun (k τ : ℝ) : ℝ :=
  ((1 - k) * τ) ^ ((1 - k)⁻¹)

/-- Definitional unfolding of `invScaleFun`. -/
theorem invScaleFun_def (k τ : ℝ) :
    invScaleFun k τ = ((1 - k) * τ) ^ ((1 - k)⁻¹) := by
  rfl

/-- Left inverse identity `invScaleFun k (scaleFun k t) = t` for `k < 1`, `0 < t`. -/
theorem invScaleFun_scaleFun {k t : ℝ} (hk : k < 1) (ht : 0 < t) :
    invScaleFun k (scaleFun k t) = t := by
  have hk1 : 1 - k ≠ 0 := (sub_pos.mpr hk).ne'
  rw [invScaleFun_def, scaleFun_def, mul_div_cancel₀ _ hk1, ← Real.rpow_mul ht.le,
    mul_inv_cancel₀ hk1, Real.rpow_one]

/-- Right inverse identity `scaleFun k (invScaleFun k τ) = τ` for `k < 1`, `0 < τ`. -/
theorem scaleFun_invScaleFun {k τ : ℝ} (hk : k < 1) (hτ : 0 < τ) :
    scaleFun k (invScaleFun k τ) = τ := by
  have hk1 : 0 < 1 - k := sub_pos.mpr hk
  have hmul : 0 < (1 - k) * τ := mul_pos hk1 hτ
  rw [scaleFun_def, invScaleFun_def, ← Real.rpow_mul hmul.le,
    inv_mul_cancel₀ hk1.ne', Real.rpow_one, mul_div_cancel_left₀ _ hk1.ne']

/-- Positivity of `invScaleFun k τ` for `k < 1` and `0 < τ`. -/
theorem invScaleFun_pos {k τ : ℝ} (hk : k < 1) (hτ : 0 < τ) :
    0 < invScaleFun k τ :=
  Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hk) hτ) _

/-- Derivative of `invScaleFun k` on `(0, ∞)`: `(φ_k^{-1})'(τ) = ((1 - k) τ)^{k / (1 - k)}`. -/
theorem hasDerivAt_invScaleFun {k τ : ℝ} (hk : k < 1) (hτ : 0 < τ) :
    HasDerivAt (invScaleFun k) (((1 - k) * τ) ^ (k / (1 - k))) τ := by
  have hk1 : 0 < 1 - k := sub_pos.mpr hk
  have hmul : 0 < (1 - k) * τ := mul_pos hk1 hτ
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 - k) * s) (1 - k) τ := by
    simpa using (hasDerivAt_id τ).const_mul (1 - k)
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ ((1 - k)⁻¹))
      ((1 - k)⁻¹ * ((1 - k) * τ) ^ ((1 - k)⁻¹ - 1)) ((1 - k) * τ) :=
    Real.hasDerivAt_rpow_const (Or.inl hmul.ne')
  refine (hpow.comp τ hlin).congr_deriv ?_
  have hexp : (1 - k)⁻¹ - 1 = k / (1 - k) := by
    field_simp [hk1.ne']
    ring
  rw [hexp, mul_right_comm, inv_mul_cancel₀ hk1.ne', one_mul]

/-- Scaling exponent `μ_k := -k / (1 - k)` from the rescaled equation. -/
def scaleExponent (k : ℝ) : ℝ :=
  -k / (1 - k)

/-- Definitional unfolding of `scaleExponent`. -/
theorem scaleExponent_def (k : ℝ) : scaleExponent k = -k / (1 - k) := by
  rfl

/-- Constant coefficient `C_{k,p} := (1 - k)^{μ_k (p - 2)}` in the rescaled PDE. -/
def scaleConstant (k pExp : ℝ) : ℝ :=
  (1 - k) ^ (scaleExponent k * (pExp - 2))

/-- Definitional unfolding of `scaleConstant`. -/
theorem scaleConstant_def (k pExp : ℝ) :
    scaleConstant k pExp = (1 - k) ^ (scaleExponent k * (pExp - 2)) := by
  rfl

/-- **Classical PDE rescaling equivalence**: Under `v(x, τ) = u(x, φ_k^{-1}(τ))` with `τ = φ_k(t)`,
the damped wave PDE `u_{tt} - t^{-2k} Δu + (μ/t) u_t = |u_t|^p` holds at `(x, t)` iff
`v_{ττ} - Δv + ((μ - k) / ((1 - k) τ)) v_τ = C_{k,p} τ^{μ_k (p - 2)} |v_τ|^p` holds at `(x, τ)`. -/
theorem classicalWaveEq_rescaled_iff {N : ℕ} {k μ pExp : ℝ} (hk : k < 1)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (openTimeSlice N ⊤))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 1 < t) :
    let v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun q ↦ u (q.1, invScaleFun k q.2)
    let τ := scaleFun k t
    (timeDeriv (timeDeriv u) (x, t) - t ^ (-2 * k) * spatialLaplacian u (x, t) +
        (μ / t) * timeDeriv u (x, t) = |timeDeriv u (x, t)| ^ pExp) ↔
      (timeDeriv (timeDeriv v) (x, τ) - spatialLaplacian v (x, τ) +
          ((μ - k) / ((1 - k) * τ)) * timeDeriv v (x, τ) =
        scaleConstant k pExp * τ ^ (scaleExponent k * (pExp - 2)) *
          |timeDeriv v (x, τ)| ^ pExp) := by
  intro v τ
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hτ_pos : 0 < τ := scaleFun_pos hk ht_pos
  have hinv_t : invScaleFun k τ = t := invScaleFun_scaleFun hk ht_pos
  have hτ_mem : 1 / (1 - k) < τ := by
    dsimp [τ]
    rw [scaleFun_def]
    exact div_lt_div_of_pos_right (Real.one_lt_rpow ht h1k) h1k
  -- Local `C²` regularity of `s ↦ u (x, s)` near `t`
  have hu_at : ContDiffAt ℝ 2 u (x, t) :=
    hu.contDiffAt ((openTimeSlice N ⊤).isOpen.mem_nhds ⟨ht, WithTop.coe_lt_top t⟩)
  have hus : ContDiffAt ℝ 2 (fun s ↦ u (x, s)) t :=
    hu_at.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hφinv_cd : ContDiffAt ℝ 2 (invScaleFun k) τ := by
    have hmul : 0 < (1 - k) * τ := mul_pos h1k hτ_pos
    have hlin : ContDiffAt ℝ 2 (fun r ↦ (1 - k) * r) τ :=
      (contDiff_const.mul contDiff_id).contDiffAt
    exact (Real.contDiffAt_rpow_const_of_ne hmul.ne').comp τ hlin
  -- Spatial Laplacian coincides: `Δ_x v (x, τ) = Δ_x u (x, t)`
  have hΔ : spatialLaplacian v (x, τ) = spatialLaplacian u (x, t) := by
    simp only [spatialLaplacian_def, v, hinv_t]
  -- First and second derivative identities relating `v_τ`, `v_{ττ}` and `u_t`, `u_{tt}`
  have hφinv_d1 : HasDerivAt (invScaleFun k) (t ^ k) τ := by
    have h1 := hasDerivAt_invScaleFun hk hτ_pos
    have hpow : ((1 - k) * τ) ^ (k / (1 - k)) = t ^ k := by
      have hmul : (1 - k) * τ = t ^ (1 - k) := by
        dsimp [τ]
        rw [scaleFun_def, mul_div_cancel₀ _ h1k.ne']
      rw [hmul, ← Real.rpow_mul ht_pos.le]
      congr 1
      field_simp [h1k.ne']
    exact hpow ▸ h1
  have hv1_eq : timeDeriv v (x, τ) = t ^ k * timeDeriv u (x, t) := by
    have hu_d : HasDerivAt (fun s ↦ u (x, s))
        (deriv (fun s ↦ u (x, s)) t) (invScaleFun k τ) := by
      simpa [hinv_t] using (hus.differentiableAt (by norm_num)).hasDerivAt
    have hd := hu_d.comp τ hφinv_d1
    rw [timeDeriv_def]
    simpa [v, timeDeriv_def, Function.comp_def, mul_comm] using hd.deriv
  -- Near `τ`, express `timeDeriv v (x, r)` for differentiating once more
  have hev_t : ∀ᶠ r in 𝓝 τ, 1 < invScaleFun k r ∧ 0 < r := by
    have hcont : ContinuousAt (invScaleFun k) τ := hφinv_cd.continuousAt
    exact (hcont.eventually (Ioi_mem_nhds (hinv_t.symm ▸ ht))).and (eventually_gt_nhds hτ_pos)
  have hev_vd : (fun r ↦ timeDeriv v (x, r)) =ᶠ[𝓝 τ]
      fun r ↦ timeDeriv u (x, invScaleFun k r) * ((1 - k) * r) ^ (k / (1 - k)) := by
    filter_upwards [hev_t] with r ⟨hr1, hr0⟩
    have hur : DifferentiableAt ℝ (fun s ↦ u (x, s)) (invScaleFun k r) := by
      have hua : ContDiffAt ℝ 2 u (x, invScaleFun k r) :=
        hu.contDiffAt ((openTimeSlice N ⊤).isOpen.mem_nhds ⟨hr1, WithTop.coe_lt_top _⟩)
      exact (hua.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    have hcomp := (hur.hasDerivAt).comp r (hasDerivAt_invScaleFun hk hr0)
    rw [timeDeriv_def, timeDeriv_def]
    exact hcomp.deriv
  have hd_u1 : HasDerivAt (fun r ↦ timeDeriv u (x, invScaleFun k r))
      (timeDeriv (timeDeriv u) (x, t) * t ^ k) τ := by
    have hu1_cd : ContDiffAt ℝ 1 (fun s ↦ timeDeriv u (x, s)) t :=
      hus.derivWithin (by norm_num)
    have hu1_d : HasDerivAt (fun s ↦ timeDeriv u (x, s))
        (timeDeriv (timeDeriv u) (x, t)) (invScaleFun k τ) := by
      simpa [hinv_t, timeDeriv_def] using (hu1_cd.differentiableAt one_ne_zero).hasDerivAt
    exact hu1_d.comp τ hφinv_d1
  have hd_pow : HasDerivAt (fun r ↦ ((1 - k) * r) ^ (k / (1 - k)))
      (k * t ^ (2 * k - 1)) τ := by
    have hmul : 0 < (1 - k) * τ := mul_pos h1k hτ_pos
    have hlin : HasDerivAt (fun r ↦ (1 - k) * r) (1 - k) τ := by
      simpa using (hasDerivAt_id τ).const_mul (1 - k)
    have hpr : HasDerivAt (fun y : ℝ ↦ y ^ (k / (1 - k)))
        ((k / (1 - k)) * ((1 - k) * τ) ^ (k / (1 - k) - 1)) ((1 - k) * τ) :=
      Real.hasDerivAt_rpow_const (Or.inl hmul.ne')
    refine (hpr.comp τ hlin).congr_deriv ?_
    have hmul_t : (1 - k) * τ = t ^ (1 - k) := by
      dsimp [τ]
      rw [scaleFun_def, mul_div_cancel₀ _ h1k.ne']
    rw [hmul_t, ← Real.rpow_mul ht_pos.le]
    have hmulk : k / (1 - k) * (1 - k) = k := div_mul_cancel₀ k h1k.ne'
    have hexp : (1 - k) * (k / (1 - k) - 1) = 2 * k - 1 := by
      field_simp [h1k.ne']; ring
    rw [hexp, mul_right_comm, hmulk]
  have hv2_eq : timeDeriv (timeDeriv v) (x, τ) =
      t ^ (2 * k) * timeDeriv (timeDeriv u) (x, t) +
        k * t ^ (2 * k - 1) * timeDeriv u (x, t) := by
    have hpow_tau : ((1 - k) * τ) ^ (k / (1 - k)) = t ^ k := by
      have hmul_t : (1 - k) * τ = t ^ (1 - k) := by
        dsimp [τ]; rw [scaleFun_def, mul_div_cancel₀ _ h1k.ne']
      rw [hmul_t, ← Real.rpow_mul ht_pos.le]
      congr 1; field_simp [h1k.ne']
    have hprod := (hd_u1.mul hd_pow).congr_of_eventuallyEq hev_vd
    have hderiv_eq : timeDeriv (timeDeriv v) (x, τ) =
        deriv (fun r ↦ timeDeriv v (x, r)) τ := by
      rfl
    rw [hderiv_eq, hprod.deriv, hinv_t, hpow_tau]
    have hkk : t ^ k * t ^ k = t ^ (2 * k) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    linear_combination timeDeriv (timeDeriv u) (x, t) * hkk
  -- Express coefficients in terms of `t`
  have h_tau_t : (1 - k) * τ = t ^ (1 - k) := by
    dsimp [τ]; rw [scaleFun_def, mul_div_cancel₀ _ h1k.ne']
  have hdamp : ((μ - k) / ((1 - k) * τ)) * timeDeriv v (x, τ) =
      (μ - k) * t ^ (2 * k - 1) * timeDeriv u (x, t) := by
    rw [hv1_eq, h_tau_t]
    have hpow : t ^ (-(1 - k)) * t ^ k = t ^ (2 * k - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
    linear_combination (μ - k) * timeDeriv u (x, t) * hpow
  have hlhs : timeDeriv (timeDeriv v) (x, τ) - spatialLaplacian v (x, τ) +
        ((μ - k) / ((1 - k) * τ)) * timeDeriv v (x, τ) =
      t ^ (2 * k) * (timeDeriv (timeDeriv u) (x, t) -
        t ^ (-2 * k) * spatialLaplacian u (x, t) + (μ / t) * timeDeriv u (x, t)) := by
    rw [hv2_eq, hΔ, hdamp]
    have h2k_neg : (1 : ℝ) = t ^ (2 * k) * t ^ (-2 * k) := by
      rw [← Real.rpow_add ht_pos, show 2 * k + -2 * k = 0 by ring, Real.rpow_zero]
    have h2k_inv : t ^ (2 * k - 1) = t ^ (2 * k) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, ← sub_eq_add_neg]
    rw [h2k_inv]
    conv_lhs => rw [← one_mul (spatialLaplacian u (x, t)), h2k_neg]
    ring
  have hrhs : scaleConstant k pExp * τ ^ (scaleExponent k * (pExp - 2)) *
        |timeDeriv v (x, τ)| ^ pExp =
      t ^ (2 * k) * |timeDeriv u (x, t)| ^ pExp := by
    rw [hv1_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos k),
      Real.mul_rpow (Real.rpow_nonneg ht_pos.le k) (abs_nonneg _),
      scaleConstant_def, ← Real.mul_rpow h1k.le hτ_pos.le, h_tau_t,
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le]
    have hscale : (1 - k) * (scaleExponent k * (pExp - 2)) + k * pExp = 2 * k := by
      rw [scaleExponent_def]
      field_simp [h1k.ne']
      ring
    rw [← mul_assoc, ← Real.rpow_add ht_pos, hscale]
  rw [hlhs, hrhs]
  have ht2k_pos : (0 : ℝ) < t ^ (2 * k) := Real.rpow_pos_of_pos ht_pos (2 * k)
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ ht2k_pos.ne' h⟩

/-- Subcritical lifespan exponent `- 2(p - 1) / (2 - ((1 - k)(N - 1) + k + μ)(p - 1))`. -/
def lifespanExponent (k μ : ℝ) (N : ℕ) (pExp : ℝ) : ℝ :=
  -(2 * (pExp - 1)) / (2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1))

/-- Definitional unfolding of `lifespanExponent`. -/
theorem lifespanExponent_def (k μ : ℝ) (N : ℕ) (pExp : ℝ) :
    lifespanExponent k μ N pExp =
      -(2 * (pExp - 1)) / (2 - ((1 - k) * ((N : ℝ) - 1) + k + μ) * (pExp - 1)) := by
  rfl

/-- Lifespan upper bound: `C ε^{lifespanExponent}` for `p < p_E`, and
`exp(C ε^{-(p - 1)})` for `p = p_E`. -/
def lifespanBound (k μ : ℝ) (N : ℕ) (pExp C ε : ℝ) : ℝ :=
  if pExp < criticalExp N k μ then
    C * ε ^ (lifespanExponent k μ N pExp)
  else
    Real.exp (C * ε ^ (-(pExp - 1)))

/-- Definitional unfolding of `lifespanBound`. -/
theorem lifespanBound_def (k μ : ℝ) (N : ℕ) (pExp C ε : ℝ) :
    lifespanBound k μ N pExp C ε =
      if pExp < criticalExp N k μ then
        C * ε ^ (lifespanExponent k μ N pExp)
      else
        Real.exp (C * ε ^ (-(pExp - 1))) := by
  rfl

/-- Lifespan upper bound in the subcritical range `p < p_E`. -/
@[simp]
theorem lifespanBound_of_lt {k μ : ℝ} {N : ℕ} {pExp C ε : ℝ} (h : pExp < criticalExp N k μ) :
    lifespanBound k μ N pExp C ε = C * ε ^ (lifespanExponent k μ N pExp) := by
  simp [lifespanBound_def, h]

/-- Lifespan upper bound at the critical threshold `p = p_E`. -/
@[simp]
theorem lifespanBound_of_eq {k μ : ℝ} {N : ℕ} {pExp C ε : ℝ} (h : pExp = criticalExp N k μ) :
    lifespanBound k μ N pExp C ε = Real.exp (C * ε ^ (-(pExp - 1))) := by
  simp [lifespanBound_def, h]

/-- Positivity of `lifespanBound` for `C > 0` and `ε > 0`. -/
theorem lifespanBound_pos {k μ : ℝ} {N : ℕ} {pExp C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    0 < lifespanBound k μ N pExp C ε := by
  rw [lifespanBound_def]
  split_ifs
  · exact mul_pos hC (Real.rpow_pos_of_pos hε _)
  · exact Real.exp_pos _

/-! ### Weak formulations and energy solutions -/

/-- Weak formulation of the damped semilinear wave equation for a curve
`u : ℝ → H¹(ℝ^N)`, `u_t : ℝ → L²(ℝ^N)`, and jointly measurable representative `utJoint` of `u_t`. -/
def WeakEq (N : ℕ) (k μ pExp : ℝ) (g : L2Space N) (ε : ℝ) (T : WithTop ℝ)
    (u : ℝ → H1Space N) (ut : ℝ → L2Space N) (utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    Prop :=
  ∀ (Φ : 𝓓(timeSliceOpen N T, ℝ)) (t : ℝ), t ∈ timeInterval T →
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |utJoint q| ^ pExp * Φ q)
      (univ ×ˢ Icc 1 t) ∧
    (∫ x : EuclideanSpace ℝ (Fin N), ut t x * Φ (x, t)) -
      ε * (∫ x : EuclideanSpace ℝ (Fin N), g x * Φ (x, 1)) -
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), ut s x * timeDeriv Φ (x, s)) +
      (∫ s in (1 : ℝ)..t, s ^ (-2 * k) *
        ∫ x : EuclideanSpace ℝ (Fin N), ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ) +
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * ut s x * Φ (x, s)) =
    ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * Φ (x, s)

/-- Unfolding of `WeakEq`. -/
theorem weakEq_iff {N : ℕ} {k μ pExp : ℝ} {g : L2Space N} {ε : ℝ} {T : WithTop ℝ}
    {u : ℝ → H1Space N} {ut : ℝ → L2Space N} {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} :
    WeakEq N k μ pExp g ε T u ut utJoint ↔
      ∀ (Φ : 𝓓(timeSliceOpen N T, ℝ)) (t : ℝ), t ∈ timeInterval T →
        IntegrableOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |utJoint q| ^ pExp * Φ q)
          (univ ×ˢ Icc 1 t) ∧
        (∫ x : EuclideanSpace ℝ (Fin N), ut t x * Φ (x, t)) -
          ε * (∫ x : EuclideanSpace ℝ (Fin N), g x * Φ (x, 1)) -
          (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), ut s x * timeDeriv Φ (x, s)) +
          (∫ s in (1 : ℝ)..t, s ^ (-2 * k) *
            ∫ x : EuclideanSpace ℝ (Fin N),
              ⟪TauCeti.W1p.gradient (u s) x, spatialGrad Φ (x, s)⟫_ℝ) +
          (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), (μ / s) * ut s x * Φ (x, s)) =
        ∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
          |utJoint (x, s)| ^ pExp * Φ (x, s) := by
  rfl

/-- Integrated-by-parts weak identity with the adjoint wave operator acting on the test function
`Φ(x, s)`. -/
def IntegratedWeakEq (N : ℕ) (k μ pExp : ℝ) (f : H1Space N) (g : L2Space N) (ε : ℝ)
    (T : WithTop ℝ) (u : ℝ → H1Space N) (ut : ℝ → L2Space N)
    (utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ (Φ : 𝓓(timeSliceOpen N T, ℝ)) (t : ℝ), t ∈ timeInterval T →
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |utJoint q| ^ pExp * Φ q)
      (univ ×ˢ Icc 1 t) ∧
    (∫ x : EuclideanSpace ℝ (Fin N),
      (ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
        (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) +
      (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.W1p.value (u s) x *
          (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
            timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
    (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * Φ (x, s)) +
      ε * ∫ x : EuclideanSpace ℝ (Fin N),
        (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
          (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1))

/-- Unfolding of `IntegratedWeakEq`. -/
theorem integratedWeakEq_iff {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    {utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} :
    IntegratedWeakEq N k μ pExp f g ε T u ut utJoint ↔
      ∀ (Φ : 𝓓(timeSliceOpen N T, ℝ)) (t : ℝ), t ∈ timeInterval T →
        IntegrableOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ |utJoint q| ^ pExp * Φ q)
          (univ ×ˢ Icc 1 t) ∧
        (∫ x : EuclideanSpace ℝ (Fin N),
          (ut t x * Φ (x, t) - TauCeti.W1p.value (u t) x * timeDeriv Φ (x, t) +
            (μ / t) * TauCeti.W1p.value (u t) x * Φ (x, t))) +
          (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N),
            TauCeti.W1p.value (u s) x *
              (timeDeriv (timeDeriv Φ) (x, s) - s ^ (-2 * k) * spatialLaplacian Φ (x, s) -
                timeDeriv (fun q ↦ (μ / q.2) * Φ q) (x, s))) =
        (∫ s in (1 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin N), |utJoint (x, s)| ^ pExp * Φ (x, s)) +
          ε * ∫ x : EuclideanSpace ℝ (Fin N),
            (-TauCeti.W1p.value f x * timeDeriv Φ (x, 1) +
              (μ * TauCeti.W1p.value f x + g x) * Φ (x, 1)) := by
  rfl

/-- Predicate asserting that `(u, ut)` is an **energy solution** of the generalized Einstein–de
Sitter damped wave equation on `[1, T)` with initial data `(ε f, ε g)`.

Specifically, `1 < T`, `u ∈ C([1, T), H¹(ℝ^N))`, `ut ∈ C([1, T), L²(ℝ^N))` is the `L²`-valued time
derivative of `u` on `[1, T)`, `u` admits a space-time measurable velocity representative
`utJoint ∈ L^p_{loc}((1, T) × ℝ^N)` matching `ut s` almost everywhere at each `s ∈ [1, T)`,
`(u, ut, utJoint)` satisfies the weak equation `WeakEq` (including Lebesgue integrability of the
nonlinear pairing against test functions), and `u 1 = ε • f`. -/
def IsEnergySolution (N : ℕ) (k μ pExp : ℝ) (f : H1Space N) (g : L2Space N) (ε : ℝ)
    (T : WithTop ℝ) (u : ℝ → H1Space N) (ut : ℝ → L2Space N) : Prop :=
  (1 : WithTop ℝ) < T ∧
    ContinuousOn u (timeInterval T) ∧
    ContinuousOn ut (timeInterval T) ∧
    (∀ t ∈ timeInterval T,
      HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t) ∧
    (∃ utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      AEStronglyMeasurable utJoint (volume.restrict (timeSliceOpen N T)) ∧
      (∀ s ∈ timeInterval T,
        (fun x ↦ utJoint (x, s)) =ᵐ[volume] ut s) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → ∀ a b : ℝ, 1 < a → a ≤ b →
        (b : WithTop ℝ) < T → IntegrableOn (fun q ↦ |utJoint q| ^ pExp) (K ×ˢ Icc a b)) ∧
      WeakEq N k μ pExp g ε T u ut utJoint) ∧
    u 1 = ε • f

/-- Characterization of `IsEnergySolution`. -/
theorem isEnergySolution_iff {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ}
    {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N} :
    IsEnergySolution N k μ pExp f g ε T u ut ↔
      (1 : WithTop ℝ) < T ∧
        ContinuousOn u (timeInterval T) ∧
        ContinuousOn ut (timeInterval T) ∧
        (∀ t ∈ timeInterval T,
          HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t) ∧
        (∃ utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
          AEStronglyMeasurable utJoint (volume.restrict (timeSliceOpen N T)) ∧
          (∀ s ∈ timeInterval T, (fun x ↦ utJoint (x, s)) =ᵐ[volume] ut s) ∧
          (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → ∀ a b : ℝ, 1 < a → a ≤ b →
            (b : WithTop ℝ) < T → IntegrableOn (fun q ↦ |utJoint q| ^ pExp) (K ×ˢ Icc a b)) ∧
          WeakEq N k μ pExp g ε T u ut utJoint) ∧
        u 1 = ε • f := by
  rfl

/-- Projection: `1 < T` for an energy solution. -/
theorem IsEnergySolution.one_lt_T {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ}
    {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) : (1 : WithTop ℝ) < T :=
  h.1

/-- Projection: `u` is continuous on `[1, T)` into `H¹(ℝ^N)`. -/
theorem IsEnergySolution.continuousOn_u {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) : ContinuousOn u (timeInterval T) :=
  h.2.1

/-- Projection: `u_t` is continuous on `[1, T)` into `L²(ℝ^N)`. -/
theorem IsEnergySolution.continuousOn_ut {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) : ContinuousOn ut (timeInterval T) :=
  h.2.2.1

/-- Projection: `u_t(t)` is the `L²`-valued time derivative of `u` within `[1, T)`. -/
theorem IsEnergySolution.hasDerivWithinAt {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) {t : ℝ} (ht : t ∈ timeInterval T) :
    HasDerivWithinAt (fun s ↦ h1ValueToL2 N (u s)) (ut t) (timeInterval T) t :=
  h.2.2.2.1 t ht

/-- Projection: initial condition `u(1) = ε • f` in `H¹(ℝ^N)`. -/
theorem IsEnergySolution.u_one {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N} {ε : ℝ}
    {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) : u 1 = ε • f :=
  h.2.2.2.2.2

/-- Projection: recovery of the space-time measurable representative `utJoint` and `WeakEq`. -/
theorem IsEnergySolution.exists_utJoint {N : ℕ} {k μ pExp : ℝ} {f : H1Space N} {g : L2Space N}
    {ε : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} {ut : ℝ → L2Space N}
    (h : IsEnergySolution N k μ pExp f g ε T u ut) :
    ∃ utJoint : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      AEStronglyMeasurable utJoint (volume.restrict (timeSliceOpen N T)) ∧
      (∀ s ∈ timeInterval T, (fun x ↦ utJoint (x, s)) =ᵐ[volume] ut s) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → ∀ a b : ℝ, 1 < a → a ≤ b →
        (b : WithTop ℝ) < T → IntegrableOn (fun q ↦ |utJoint q| ^ pExp) (K ×ˢ Icc a b)) ∧
      WeakEq N k μ pExp g ε T u ut utJoint :=
  h.2.2.2.2.1

/-- The finite-speed propagation support condition:
`supp(u) ⊂ {(x, t) ∈ ℝ^N × [1, T) : ‖x‖ ≤ φ_k(t) + R}`. -/
def HasCompactPropagation (N : ℕ) (k R : ℝ) (T : WithTop ℝ) (u : ℝ → H1Space N) : Prop :=
  ∀ t ∈ timeInterval T, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
    scaleFun k t + R < ‖x‖ → TauCeti.W1p.value (u t) x = 0

/-- Characterization of `HasCompactPropagation`. -/
theorem hasCompactPropagation_iff {N : ℕ} {k R : ℝ} {T : WithTop ℝ} {u : ℝ → H1Space N} :
    HasCompactPropagation N k R T u ↔
      ∀ t ∈ timeInterval T, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
        scaleFun k t + R < ‖x‖ → TauCeti.W1p.value (u t) x = 0 := by
  rfl

end Papers.arxiv_2102_01137

end
