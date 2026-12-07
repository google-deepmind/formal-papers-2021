module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Generalized Brownian Motion Space `C_{a,b}[0, T]` and Lebesgue--Stieltjes Measures

This module formalizes the standing generalized Brownian motion space `C_{a,b}[0, T]`, its Borel
probability measure `μ` and complete measure `(C_{a,b}[0, T], \mathcal{W}(C_{a,b}[0, T]), μ)`,
and the Lebesgue--Stieltjes measures `db`, `d|a|`, `d(b + |a|)` and Hilbert space
`L²_{a,b}[0, T]` from Section 1 of Jae Gil Choi, *Cameron--Storvick theorem associated with
Gaussian paths on function space* (`arXiv:2104.06542v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams`: standing drift/variance parameters `(T, a, b)` on
  `[0, T]` satisfying `\eqref{eq:new-cc2}` (`a` absolutely continuous with `a(0) = 0`,
  `a' ∈ L²[0, T]`, `∫_0^T |a'(t)|² d|a|(t) < ∞`, and `b` `C¹` with `b(0) = 0` and
  `b'(t) > 0` on `[0, T]`).
* `Papers.«arxiv-2104.06542».PathSpace`, `Papers.«arxiv-2104.06542».gbmpMeasure`,
  `Papers.«arxiv-2104.06542».gbmpCompleteMeasure`: the continuous path space `C_{a,b}[0, T]`, its
  generalized Brownian motion Borel probability measure `μ`, and its completion.
* `Papers.«arxiv-2104.06542».bMeasure`, `Papers.«arxiv-2104.06542».varAMeasure`,
  `Papers.«arxiv-2104.06542».abMeasure`, `Papers.«arxiv-2104.06542».IsMemL2ab`,
  `Papers.«arxiv-2104.06542».L2ab`: Lebesgue--Stieltjes measures `db`, `d|a|`, `d(b + |a|)` and
  the separable Hilbert space `L²_{a,b}[0, T]`.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 1 (`\label{sec:intro}`,
  lines 247--332, `\label{eq:new-cc2}`).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Standing GBMP drift and variance parameters on `[0, T]` -/

/-- Standing parameters `(T, a, b)` for the generalized Brownian motion space `C_{a,b}[0, T]`:
`0 < T`, `a` is absolutely continuous on `[0, T]` with `a(0) = 0`, `a' ∈ L²[0, T]`, and
`∫_0^T |a'(t)|² |a'(t)| dt = ∫_0^T |a'(t)|² d|a|(t) < ∞`, while `b` is continuously
differentiable on `[0, T]` with `b(0) = 0` and `b'(t) > 0` for all `t ∈ [0, T]`. -/
structure GBMPParams where
  /-- Positive terminal time horizon `T > 0`. -/
  T : ℝ
  /-- Positivity of the time horizon `T`. -/
  hT : 0 < T
  /-- Drift function `a : ℝ → ℝ`. -/
  a : ℝ → ℝ
  /-- Variance function `b : ℝ → ℝ`. -/
  b : ℝ → ℝ
  /-- Absolute continuity of `a` on `[0, T]`. -/
  ha_ac : AbsolutelyContinuousOnInterval a 0 T
  /-- Initial condition `a(0) = 0`. -/
  ha_zero : a 0 = 0
  /-- Square-integrability `a' ∈ L²[0, T]`. -/
  ha_L2 : MemLp (deriv a) 2 (volume.restrict (Icc 0 T))
  /-- Integrability condition `∫_0^T |a'(t)|² d|a|(t) < +∞` (`\eqref{eq:new-cc2}`). -/
  ha_var : IntegrableOn (fun t ↦ (deriv a t) ^ 2 * |deriv a t|) (Icc 0 T) volume
  /-- Continuous differentiability of `b` on `[0, T]`. -/
  hb_c1 : ContDiffOn ℝ 1 b (Icc 0 T)
  /-- Initial condition `b(0) = 0`. -/
  hb_zero : b 0 = 0
  /-- Strict positivity of `b'(t)` on `[0, T]`. -/
  hb_deriv_pos : ∀ t ∈ Icc 0 T, 0 < derivWithin b (Icc 0 T) t

namespace GBMPParams

variable (P : GBMPParams)

/-- Compact time interval `[0, T]` attached to `P : GBMPParams`. -/
abbrev TimeInterval : Type := Icc (0 : ℝ) P.T

/-- Zero endpoint `0 ∈ [0, T]`. -/
def zeroTime : P.TimeInterval := ⟨0, left_mem_Icc.mpr P.hT.le⟩

@[simp, grind =]
theorem coe_zeroTime : (P.zeroTime : ℝ) = 0 := by
  rfl

/-- Terminal endpoint `T ∈ [0, T]`. -/
def endTime : P.TimeInterval := ⟨P.T, right_mem_Icc.mpr P.hT.le⟩

@[simp, grind =]
theorem coe_endTime : (P.endTime : ℝ) = P.T := by
  rfl

/-- `b` is continuous on `[0, T]`. -/
theorem continuousOn_b : ContinuousOn P.b (Icc 0 P.T) :=
  P.hb_c1.continuousOn

/-- `a` is continuous on `[0, T]`. -/
theorem continuousOn_a : ContinuousOn P.a (Icc 0 P.T) := by
  simpa [uIcc_of_le P.hT.le] using P.ha_ac.continuousOn

/-- The canonical continuous derivative `t ↦ derivWithin b (Icc 0 T) t` of `b` on `[0, T]`. -/
noncomputable def bDeriv (t : ℝ) : ℝ :=
  derivWithin P.b (Icc 0 P.T) t

theorem bDeriv_def : P.bDeriv = fun t ↦ derivWithin P.b (Icc 0 P.T) t := by
  rfl

@[simp, grind =]
theorem bDeriv_apply (t : ℝ) : P.bDeriv t = derivWithin P.b (Icc 0 P.T) t := by
  rfl

/-- Continuity of `b'` on `[0, T]`. -/
theorem continuousOn_bDeriv : ContinuousOn P.bDeriv (Icc 0 P.T) :=
  P.hb_c1.continuousOn_derivWithin (uniqueDiffOn_Icc P.hT) le_rfl

/-- Measurability of `bDeriv` restricted to `[0, T]`. -/
theorem aemeasurable_bDeriv : AEMeasurable P.bDeriv (volume.restrict (Icc 0 P.T)) :=
  P.continuousOn_bDeriv.aestronglyMeasurable measurableSet_Icc |>.aemeasurable

/-- Strict positivity of `bDeriv` at every `t ∈ [0, T]`. -/
theorem bDeriv_pos {t : ℝ} (ht : t ∈ Icc 0 P.T) : 0 < P.bDeriv t :=
  P.hb_deriv_pos t ht

/-- On `(0, T)`, `bDeriv t` agrees with the two-sided derivative `deriv P.b t`. -/
theorem bDeriv_eq_deriv {t : ℝ} (ht : t ∈ Ioo 0 P.T) : P.bDeriv t = deriv P.b t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- Almost everywhere on `[0, T]`, `bDeriv` equals `deriv b`. -/
theorem bDeriv_ae_eq_deriv :
    P.bDeriv =ᵐ[volume.restrict (Icc 0 P.T)] deriv P.b := by
  have hIoo : volume.restrict (Ioo 0 P.T) = volume.restrict (Icc 0 P.T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← hIoo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact P.bDeriv_eq_deriv ht

/-- For every `t ∈ (0, T)`, `P.b` has derivative `P.bDeriv t` at `t`. -/
theorem hasDerivAt_b {t : ℝ} (ht : t ∈ Ioo 0 P.T) : HasDerivAt P.b (P.bDeriv t) t := by
  have hd : DifferentiableAt ℝ P.b t :=
    (P.hb_c1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  rw [P.bDeriv_eq_deriv ht]
  exact hd.hasDerivAt

/-- `b` is strictly increasing on `[0, T]`. -/
theorem strictMonoOn_b : StrictMonoOn P.b (Icc 0 P.T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 P.T) P.continuousOn_b fun t ht ↦ ?_
  have hit : t ∈ Ioo 0 P.T := by simpa [interior_Icc] using ht
  rw [← P.bDeriv_eq_deriv hit]
  exact P.bDeriv_pos (Ioo_subset_Icc_self hit)

/-- Monotonicity of `b` on `[0, T]`. -/
theorem monotoneOn_b : MonotoneOn P.b (Icc 0 P.T) :=
  P.strictMonoOn_b.monotoneOn

/-- Nonnegativity `0 ≤ b(t)` on `[0, T]`. -/
theorem b_nonneg {t : ℝ} (ht : t ∈ Icc 0 P.T) : 0 ≤ P.b t := by
  simpa [P.hb_zero] using P.monotoneOn_b (left_mem_Icc.mpr P.hT.le) ht ht.1

/-- Strict positivity `0 < b(T)`. -/
theorem b_end_pos : 0 < P.b P.T := by
  simpa [P.hb_zero] using
    P.strictMonoOn_b (left_mem_Icc.mpr P.hT.le) (right_mem_Icc.mpr P.hT.le) P.hT

/-- `b` as an `ℝ≥0`-valued continuous function on `[0, T]`. -/
noncomputable def bNNReal (t : P.TimeInterval) : ℝ≥0 :=
  ⟨P.b t.1, P.b_nonneg t.2⟩

@[simp, grind =]
theorem coe_bNNReal (t : P.TimeInterval) : (P.bNNReal t : ℝ) = P.b t.1 := by
  rfl

@[simp, grind =]
theorem bNNReal_zero : P.bNNReal P.zeroTime = 0 := by
  ext; simp [P.hb_zero]

/-- Continuity of `bNNReal` on `[0, T]`. -/
theorem continuous_bNNReal : Continuous P.bNNReal :=
  Continuous.subtype_mk (P.continuousOn_b.comp_continuous continuous_subtype_val Subtype.prop) _

/-- Uniform positive lower and upper bounds for `b'` on the compact interval `[0, T]`. -/
theorem exists_bDeriv_bounds :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ Icc 0 P.T, c ≤ P.bDeriv t ∧ P.bDeriv t ≤ C := by
  have hne : (Icc 0 P.T).Nonempty := nonempty_Icc.mpr P.hT.le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne P.continuousOn_bDeriv
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne P.continuousOn_bDeriv
  refine ⟨P.bDeriv t₀, P.bDeriv t₁, P.bDeriv_pos ht₀, hmin ht₁, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

/-- Fundamental theorem of calculus for `b`: `∫_s^t b'(u) du = b(t) - b(s)` on `[0, T]`. -/
theorem integral_bDeriv {s t : ℝ} (hs : s ∈ Icc 0 P.T) (ht : t ∈ Icc 0 P.T) (hst : s ≤ t) :
    (∫ u in s..t, P.bDeriv u) = P.b t - P.b s := by
  have hsub : Icc s t ⊆ Icc 0 P.T := Icc_subset_Icc hs.1 ht.2
  have hcont : ContinuousOn P.b (Icc s t) := P.continuousOn_b.mono hsub
  have hd : ∀ u ∈ Ioo s t, HasDerivWithinAt P.b (P.bDeriv u) (Ioi u) u := fun u hu ↦
    (P.hasDerivAt_b ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩).hasDerivWithinAt
  have hint : IntervalIntegrable P.bDeriv volume s t :=
    (P.continuousOn_bDeriv.mono (by simpa [uIcc_of_le hst] using hsub)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont hd hint

/-- Fundamental theorem of calculus for `a`: `∫_s^t a'(u) du = a(t) - a(s)` on `[0, T]`. -/
theorem integral_deriv_a {s t : ℝ} (hs : s ∈ Icc 0 P.T) (ht : t ∈ Icc 0 P.T) :
    (∫ u in s..t, deriv P.a u) = P.a t - P.a s := by
  have hsub : uIcc s t ⊆ uIcc 0 P.T := by
    rw [uIcc_of_le P.hT.le]
    exact uIcc_subset_Icc hs ht
  exact (P.ha_ac.mono hsub).integral_deriv_eq_sub

/-- Total variation function `|a|(t) = V_0^t(a)` of `a` on `[0, T]`. -/
noncomputable def totalVarA (t : ℝ) : ℝ :=
  (eVariationOn P.a (Icc 0 t)).toReal

theorem totalVarA_def : P.totalVarA = fun t ↦ (eVariationOn P.a (Icc 0 t)).toReal := by
  rfl

@[simp, grind =]
theorem totalVarA_apply (t : ℝ) : P.totalVarA t = (eVariationOn P.a (Icc 0 t)).toReal := by
  rfl

/-- On `[0, T]`, the total variation function satisfies `|a|(t) = ∫_0^t |a'(s)| ds`. -/
theorem totalVarA_eq_integral {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.totalVarA t = ∫ s in (0 : ℝ)..t, |deriv P.a s| := by
  have hsub : uIcc 0 t ⊆ uIcc 0 P.T := by
    rw [uIcc_of_le ht.1, uIcc_of_le P.hT.le]
    exact Icc_subset_Icc_right ht.2
  have hac : AbsolutelyContinuousOnInterval P.a 0 t := P.ha_ac.mono hsub
  have hvar := hac.integral_norm_deriv_eq_eVariationOn_toReal ht.1
  rw [uIcc_of_le ht.1] at hvar
  simpa [totalVarA_apply, Real.norm_eq_abs] using hvar.symm

end GBMPParams

/-! ### 2. Continuous path space `C_{a,b}[0, T]` and GBMP probability measure `μ` -/

section PathSpace

variable (P : GBMPParams)

/-- The continuous function space `C_{a,b}[0, T]` of real-valued continuous paths on `[0, T]`
vanishing at `0`. -/
structure PathSpace : Type where
  /-- Underlying continuous function on `[0, T]`. -/
  toContinuousMap : C(P.TimeInterval, ℝ)
  /-- Zero initial condition `x(0) = 0`. -/
  map_zero' : toContinuousMap P.zeroTime = 0

namespace PathSpace

variable {P}

/-- Pointwise evaluation `x(t)` of a path `x ∈ C_{a,b}[0, T]` at `t : [0, T]`. -/
def eval (t : P.TimeInterval) (x : PathSpace P) : ℝ :=
  x.toContinuousMap t

@[grind =]
theorem eval_apply (t : P.TimeInterval) (x : PathSpace P) : eval t x = x.toContinuousMap t := by
  rfl

@[simp, grind =]
theorem eval_zero (x : PathSpace P) : eval P.zeroTime x = 0 :=
  x.map_zero'

@[ext]
theorem ext {x y : PathSpace P} (h : ∀ t : P.TimeInterval, eval t x = eval t y) : x = y := by
  cases x
  cases y
  congr 1
  exact ContinuousMap.ext h

theorem toContinuousMap_injective : Function.Injective (toContinuousMap (P := P)) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  cases h
  rfl

instance instTopologicalSpace : TopologicalSpace (PathSpace P) :=
  TopologicalSpace.induced toContinuousMap inferInstance

instance instMeasurableSpace : MeasurableSpace (PathSpace P) :=
  MeasurableSpace.comap toContinuousMap inferInstance

instance instBorelSpace : BorelSpace (PathSpace P) :=
  ⟨by borelize C(P.TimeInterval, ℝ); symm; apply borel_comap⟩

theorem continuous_toContinuousMap : Continuous (toContinuousMap (P := P)) :=
  continuous_induced_dom

theorem measurable_toContinuousMap : Measurable (toContinuousMap (P := P)) :=
  measurable_iff_comap_le.mpr le_rfl

theorem measurable_mk {α : Type*} [MeasurableSpace α] {f : α → C(P.TimeInterval, ℝ)}
    (hf : Measurable f) (hf₀ : ∀ a, f a P.zeroTime = 0) :
    Measurable (fun a ↦ (⟨f a, hf₀ a⟩ : PathSpace P)) := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap _ (MeasurableSpace.comap toContinuousMap inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact hf.comap_le

theorem measurable_of_toContinuousMap {α : Type*} [MeasurableSpace α] {g : α → PathSpace P}
    (hg : Measurable (fun a ↦ (g a).toContinuousMap)) : Measurable g := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap _ (MeasurableSpace.comap toContinuousMap inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact hg.comap_le

/-- Continuity of coordinate evaluation `x ↦ x(t)` on `C_{a,b}[0, T]`. -/
theorem continuous_eval (t : P.TimeInterval) : Continuous (eval (P := P) t) :=
  (continuous_eval_const t).comp continuous_toContinuousMap

/-- Measurability of coordinate evaluation `x ↦ x(t)` on `C_{a,b}[0, T]`. -/
theorem measurable_eval (t : P.TimeInterval) : Measurable (eval (P := P) t) :=
  (ContinuousMap.measurable_eval t).comp measurable_toContinuousMap

/-- Pointwise zero path in `C_{a,b}[0, T]`. -/
instance instZero : Zero (PathSpace P) where
  zero := ⟨0, rfl⟩

theorem toContinuousMap_zero : (0 : PathSpace P).toContinuousMap = 0 := by
  rfl

@[simp, grind =]
theorem eval_zero_path (t : P.TimeInterval) : eval t (0 : PathSpace P) = 0 := by
  rfl

/-- Pointwise addition on `C_{a,b}[0, T]`. -/
instance instAdd : Add (PathSpace P) where
  add x y := ⟨x.toContinuousMap + y.toContinuousMap, by simp [x.map_zero', y.map_zero']⟩

theorem toContinuousMap_add (x y : PathSpace P) :
    (x + y).toContinuousMap = x.toContinuousMap + y.toContinuousMap := by
  rfl

@[simp, grind =]
theorem eval_add (t : P.TimeInterval) (x y : PathSpace P) :
    eval t (x + y) = eval t x + eval t y := by
  rfl

/-- Pointwise negation on `C_{a,b}[0, T]`. -/
instance instNeg : Neg (PathSpace P) where
  neg x := ⟨-x.toContinuousMap, by simp [x.map_zero']⟩

theorem toContinuousMap_neg (x : PathSpace P) : (-x).toContinuousMap = -x.toContinuousMap := by
  rfl

@[simp, grind =]
theorem eval_neg (t : P.TimeInterval) (x : PathSpace P) :
    eval t (-x) = -eval t x := by
  rfl

/-- Pointwise subtraction on `C_{a,b}[0, T]`. -/
instance instSub : Sub (PathSpace P) where
  sub x y := ⟨x.toContinuousMap - y.toContinuousMap, by simp [x.map_zero', y.map_zero']⟩

theorem toContinuousMap_sub (x y : PathSpace P) :
    (x - y).toContinuousMap = x.toContinuousMap - y.toContinuousMap := by
  rfl

@[simp, grind =]
theorem eval_sub (t : P.TimeInterval) (x y : PathSpace P) :
    eval t (x - y) = eval t x - eval t y := by
  rfl

/-- Real scalar multiplication on `C_{a,b}[0, T]`. -/
instance instSMul : SMul ℝ (PathSpace P) where
  smul c x := ⟨c • x.toContinuousMap, by simp [x.map_zero']⟩

theorem toContinuousMap_smul (c : ℝ) (x : PathSpace P) :
    (c • x).toContinuousMap = c • x.toContinuousMap := by
  rfl

@[simp, grind =]
theorem eval_smul (t : P.TimeInterval) (c : ℝ) (x : PathSpace P) :
    eval t (c • x) = c * eval t x := by
  rfl

instance instAddCommGroup : AddCommGroup (PathSpace P) where
  add_assoc x y z := PathSpace.ext fun t ↦ by simp only [eval_add]; ring
  zero_add x := PathSpace.ext fun t ↦ by simp only [eval_add, eval_zero_path, zero_add]
  add_zero x := PathSpace.ext fun t ↦ by simp only [eval_add, eval_zero_path, add_zero]
  nsmul n x := (n : ℝ) • x
  nsmul_zero x := PathSpace.ext fun t ↦ by
    change eval t (((0 : ℕ) : ℝ) • x) = eval t 0
    simp only [eval_smul, eval_zero_path, Nat.cast_zero, zero_mul]
  nsmul_succ n x := PathSpace.ext fun t ↦ by
    change eval t (((n + 1 : ℕ) : ℝ) • x) = eval t (((n : ℝ) • x) + x)
    simp only [eval_smul, eval_add, Nat.cast_add, Nat.cast_one]; ring
  zsmul n x := (n : ℝ) • x
  zsmul_zero' x := PathSpace.ext fun t ↦ by
    change eval t (((0 : ℤ) : ℝ) • x) = eval t 0
    simp only [eval_smul, eval_zero_path, Int.cast_zero, zero_mul]
  zsmul_succ' n x := PathSpace.ext fun t ↦ by
    change eval t ((((n + 1 : ℕ) : ℤ) : ℝ) • x) = eval t ((((n : ℤ) : ℝ) • x) + x)
    simp only [eval_smul, eval_add]; push_cast; ring
  zsmul_neg' n x := PathSpace.ext fun t ↦ by
    change eval t (((Int.negSucc n : ℤ) : ℝ) • x) = eval t (-((((n + 1 : ℕ) : ℤ) : ℝ) • x))
    simp only [eval_smul, eval_neg]; push_cast; ring
  neg_add_cancel x := PathSpace.ext fun t ↦ by
    simp only [eval_add, eval_neg, eval_zero_path, neg_add_cancel]
  add_comm x y := PathSpace.ext fun t ↦ by simp only [eval_add, add_comm]
  sub_eq_add_neg x y := PathSpace.ext fun t ↦ by
    simp only [eval_sub, eval_add, eval_neg, sub_eq_add_neg]

instance instModule : Module ℝ (PathSpace P) where
  one_smul x := PathSpace.ext fun t ↦ by simp only [eval_smul, one_mul]
  mul_smul r s x := PathSpace.ext fun t ↦ by simp only [eval_smul, mul_assoc]
  smul_zero r := PathSpace.ext fun t ↦ by simp only [eval_smul, eval_zero_path, mul_zero]
  smul_add r x y := PathSpace.ext fun t ↦ by simp only [eval_smul, eval_add, mul_add]
  add_smul r s x := PathSpace.ext fun t ↦ by simp only [eval_smul, eval_add, add_mul]
  zero_smul x := PathSpace.ext fun t ↦ by simp only [eval_smul, eval_zero_path, zero_mul]

/-- Drift path `t ↦ a(t)` as an element of `C_{a,b}[0, T]`. -/
def driftPath (P : GBMPParams) : PathSpace P :=
  ⟨⟨fun t ↦ P.a t.1, P.continuousOn_a.comp_continuous continuous_subtype_val Subtype.prop⟩,
    by simp [P.ha_zero]⟩

@[simp, grind =]
theorem eval_driftPath (t : P.TimeInterval) : eval t (driftPath P) = P.a t.1 := by
  rfl

/-- Variance path `t ↦ b(t)` as an element of `C_{a,b}[0, T]`. -/
def varPath (P : GBMPParams) : PathSpace P :=
  ⟨⟨fun t ↦ P.b t.1, P.continuousOn_b.comp_continuous continuous_subtype_val Subtype.prop⟩,
    by simp [P.hb_zero]⟩

@[simp, grind =]
theorem eval_varPath (t : P.TimeInterval) : eval t (varPath P) = P.b t.1 := by
  rfl

end PathSpace

namespace GBMPParams

variable (P : GBMPParams)

/-- Continuous time-change and drift map sending a path `ω ∈ C(ℝ≥0, ℝ)` to the path
`t ↦ (ω (b(t)) - ω(0)) + a(t)` in `C_{a,b}[0, T]`. -/
noncomputable def gbmpFromWiener (ω : C(ℝ≥0, ℝ)) : PathSpace P :=
  ⟨⟨fun t ↦ (ω (P.bNNReal t) - ω 0) + P.a t.1,
      ((ω.continuous.comp P.continuous_bNNReal).sub continuous_const).add
        (P.continuousOn_a.comp_continuous continuous_subtype_val Subtype.prop)⟩,
    by simp [P.ha_zero]⟩

theorem gbmpFromWiener_def (ω : C(ℝ≥0, ℝ)) :
    gbmpFromWiener P ω =
      ⟨⟨fun t ↦ (ω (P.bNNReal t) - ω 0) + P.a t.1,
          ((ω.continuous.comp P.continuous_bNNReal).sub continuous_const).add
            (P.continuousOn_a.comp_continuous continuous_subtype_val Subtype.prop)⟩,
        by simp [P.ha_zero]⟩ := by
  rfl

@[simp, grind =]
theorem eval_gbmpFromWiener (ω : C(ℝ≥0, ℝ)) (t : P.TimeInterval) :
    PathSpace.eval t (gbmpFromWiener P ω) = (ω (P.bNNReal t) - ω 0) + P.a t.1 := by
  rfl

/-- Measurability of `gbmpFromWiener : C(ℝ≥0, ℝ) → C_{a,b}[0, T]`. -/
theorem measurable_gbmpFromWiener : Measurable (gbmpFromWiener P) := by
  refine PathSpace.measurable_mk (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_) _
  exact ((ContinuousMap.measurable_eval (P.bNNReal t)).sub
    (ContinuousMap.measurable_eval 0)).add measurable_const

/-- The generalized Brownian motion Borel probability measure `μ` on `C_{a,b}[0, T]`, realized as
the pushforward of `ProbabilityTheory.canonicalWienerMeasure` along `gbmpFromWiener`. -/
noncomputable def gbmpMeasure : Measure (PathSpace P) :=
  canonicalWienerMeasure.map (gbmpFromWiener P)

theorem gbmpMeasure_def : P.gbmpMeasure = canonicalWienerMeasure.map (gbmpFromWiener P) := by
  rfl

/-- `gbmpMeasure` is a probability measure on `C_{a,b}[0, T]`. -/
instance instIsProbabilityMeasureGbmpMeasure : IsProbabilityMeasure P.gbmpMeasure :=
  ⟨by
    rw [gbmpMeasure_def, Measure.map_apply (measurable_gbmpFromWiener P) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- The complete probability measure `(C_{a,b}[0, T], \mathcal{W}(C_{a,b}[0, T]), μ)` obtained by
completing `gbmpMeasure` on `MeasureTheory.NullMeasurableSpace`. -/
noncomputable def gbmpCompleteMeasure :
    Measure (NullMeasurableSpace (PathSpace P) P.gbmpMeasure) :=
  P.gbmpMeasure.completion

theorem gbmpCompleteMeasure_def : P.gbmpCompleteMeasure = P.gbmpMeasure.completion := by
  rfl

instance instIsProbabilityMeasureGbmpCompleteMeasure :
    IsProbabilityMeasure P.gbmpCompleteMeasure :=
  ⟨(Measure.completion_apply P.gbmpMeasure univ).trans measure_univ⟩

/-- Under `gbmpMeasure`, the coordinate process `X_t(x) = x(t)` is a Gaussian process on
`[0, T]`. -/
theorem isGaussianProcess_eval_gbmpMeasure :
    IsGaussianProcess (fun (t : P.TimeInterval) (x : PathSpace P) ↦ PathSpace.eval t x)
      P.gbmpMeasure := by
  have hBM := isBrownianReal_eval_canonicalWienerMeasure.isGaussianProcess
  refine ⟨fun I ↦ ?_⟩
  have hmeas_res : Measurable (fun x : PathSpace P ↦ I.restrict (fun t ↦ PathSpace.eval t x)) :=
    measurable_pi_iff.mpr fun (i : I) ↦ PathSpace.measurable_eval i.1
  have hmap :
      P.gbmpMeasure.map (fun x : PathSpace P ↦ I.restrict (fun t ↦ PathSpace.eval t x)) =
        canonicalWienerMeasure.map
          (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ (ω (P.bNNReal t) - ω 0) + P.a t.1)) := by
    rw [gbmpMeasure_def, Measure.map_map hmeas_res (measurable_gbmpFromWiener P)]
    rfl
  refine ⟨hmeas_res.aemeasurable, ?_⟩
  let L : ((I.image P.bNNReal ∪ {0} : Finset ℝ≥0) → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i : I ↦
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (I.image P.bNNReal ∪ {0} : Finset ℝ≥0) ↦ ℝ)
        (⟨P.bNNReal i.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)⟩ :
          (I.image P.bNNReal ∪ {0} : Finset ℝ≥0)) -
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (I.image P.bNNReal ∪ {0} : Finset ℝ≥0) ↦ ℝ)
        (⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩ :
          (I.image P.bNNReal ∪ {0} : Finset ℝ≥0))
  have hgauss_base :
      HasGaussianLaw
        (fun ω : C(ℝ≥0, ℝ) ↦
          (I.image P.bNNReal ∪ {0}).restrict (fun s ↦ ω s))
        canonicalWienerMeasure :=
    hBM.hasGaussianLaw (I.image P.bNNReal ∪ {0})
  have hgauss_lin :
      HasGaussianLaw
        (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ ω (P.bNNReal t) - ω 0))
        canonicalWienerMeasure := by
    have heq :
        (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ ω (P.bNNReal t) - ω 0)) =
          L ∘ (fun ω : C(ℝ≥0, ℝ) ↦ (I.image P.bNNReal ∪ {0}).restrict (fun s ↦ ω s)) := by
      ext ω i
      simp [L, Finset.restrict]
    rw [heq]
    exact hgauss_base.map L
  have : IsGaussian (canonicalWienerMeasure.map
      (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ ω (P.bNNReal t) - ω 0))) :=
    hgauss_lin.isGaussian_map
  have hshift_eq :
      canonicalWienerMeasure.map
          (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ (ω (P.bNNReal t) - ω 0) + P.a t.1)) =
        (canonicalWienerMeasure.map
            (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ ω (P.bNNReal t) - ω 0))).map
          (fun y : I → ℝ ↦ y + I.restrict (fun t ↦ P.a t.1)) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.add_const _).aemeasurable
      hgauss_lin.aemeasurable).symm
  rw [hmap, hshift_eq]
  infer_instance

/-- For `s ≤ t` in `[0, T]`, the increment `(x(t) - a(t)) - (x(s) - a(s))` has Gaussian law
`\mathcal{N}(0, b(t) - b(s))` under `gbmpMeasure`. -/
theorem hasLaw_increment_gbmpMeasure {s t : P.TimeInterval} (hst : s ≤ t) :
    HasLaw (fun x : PathSpace P ↦ (PathSpace.eval t x - P.a t.1) - (PathSpace.eval s x - P.a s.1))
      (gaussianReal 0 ⟨P.b t.1 - P.b s.1,
        sub_nonneg.mpr (P.monotoneOn_b s.2 t.2 hst)⟩)
      P.gbmpMeasure := by
  have hBM := isBrownianReal_eval_canonicalWienerMeasure
  have hbs : P.b s.1 ≤ P.b t.1 := P.monotoneOn_b s.2 t.2 hst
  have hlaw_bm :
      HasLaw (fun ω : C(ℝ≥0, ℝ) ↦ ω (P.bNNReal t) - ω (P.bNNReal s))
        (gaussianReal 0 (nndist (P.bNNReal t : ℝ) (P.bNNReal s : ℝ))) canonicalWienerMeasure :=
    hBM.toIsPreBrownianReal.hasLaw_sub (P.bNNReal t) (P.bNNReal s)
  have hmeas :
      Measurable (fun x : PathSpace P ↦
        (PathSpace.eval t x - P.a t.1) - (PathSpace.eval s x - P.a s.1)) :=
    ((PathSpace.measurable_eval t).sub measurable_const).sub
      ((PathSpace.measurable_eval s).sub measurable_const)
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [gbmpMeasure_def, Measure.map_map hmeas (measurable_gbmpFromWiener P)]
  have hcomp :
      ((fun x : PathSpace P ↦ (PathSpace.eval t x - P.a t.1) - (PathSpace.eval s x - P.a s.1)) ∘
          gbmpFromWiener P) =
        fun ω : C(ℝ≥0, ℝ) ↦ ω (P.bNNReal t) - ω (P.bNNReal s) := by
    ext ω
    simp only [Function.comp_apply, eval_gbmpFromWiener]
    ring
  rw [hcomp, hlaw_bm.map_eq]
  congr 1
  ext
  simp only [coe_nndist, GBMPParams.coe_bNNReal, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbs)]
  rfl

/-- One-dimensional marginal of `gbmpMeasure`: `x ↦ x(t)` has Gaussian law
`\mathcal{N}(a(t), b(t))`. -/
theorem hasLaw_eval_gbmpMeasure (t : P.TimeInterval) :
    HasLaw (PathSpace.eval t) (gaussianReal (P.a t.1) (P.bNNReal t)) P.gbmpMeasure := by
  have hinc := hasLaw_increment_gbmpMeasure P (s := P.zeroTime) (t := t) t.2.1
  have hsub :
      (fun x : PathSpace P ↦
          (PathSpace.eval t x - P.a t.1) - (PathSpace.eval P.zeroTime x - P.a P.zeroTime.1)) =
        fun x ↦ PathSpace.eval t x - P.a t.1 := by
    ext x
    simp [P.ha_zero]
  rw [hsub] at hinc
  have hb0 : (⟨P.b t.1 - P.b P.zeroTime.1,
      sub_nonneg.mpr (P.monotoneOn_b P.zeroTime.2 t.2 t.2.1)⟩ : ℝ≥0) = P.bNNReal t := by
    ext; simp [P.hb_zero]
  rw [hb0] at hinc
  have hshift := gaussianReal_add_const hinc (P.a t.1)
  have hfn : (fun x : PathSpace P ↦ PathSpace.eval t x - P.a t.1 + P.a t.1) = PathSpace.eval t :=
    funext fun x ↦ sub_add_cancel _ _
  rw [hfn, zero_add] at hshift
  exact hshift

end GBMPParams

end PathSpace

/-! ### 3. Lebesgue--Stieltjes measures and `L²_{a,b}[0, T]` -/

namespace GBMPParams

variable (P : GBMPParams)

/-- The Lebesgue--Stieltjes measure `db` on `ℝ` supported on `[0, T]`, with density `b'(t)` with
respect to Lebesgue measure on `[0, T]`. -/
noncomputable def bMeasure : Measure ℝ :=
  (volume.restrict (Icc 0 P.T)).withDensity (fun t ↦ ENNReal.ofReal (P.bDeriv t))

theorem bMeasure_def :
    P.bMeasure =
      (volume.restrict (Icc 0 P.T)).withDensity (fun t ↦ ENNReal.ofReal (P.bDeriv t)) := by
  rfl

/-- The total-variation Lebesgue--Stieltjes measure `d|a|` on `ℝ` supported on `[0, T]`, with
density `|a'(t)|` with respect to Lebesgue measure on `[0, T]`. -/
noncomputable def varAMeasure : Measure ℝ :=
  (volume.restrict (Icc 0 P.T)).withDensity (fun t ↦ ENNReal.ofReal |deriv P.a t|)

theorem varAMeasure_def :
    P.varAMeasure =
      (volume.restrict (Icc 0 P.T)).withDensity (fun t ↦ ENNReal.ofReal |deriv P.a t|) := by
  rfl

/-- Combined Lebesgue--Stieltjes measure `m_{|a|,b} = db + d|a|` on `[0, T]`. -/
noncomputable def abMeasure : Measure ℝ :=
  P.bMeasure + P.varAMeasure

theorem abMeasure_def : P.abMeasure = P.bMeasure + P.varAMeasure := by
  rfl

/-- `bMeasure` is a finite measure on `[0, T]`. -/
instance instIsFiniteMeasureBMeasure : IsFiniteMeasure P.bMeasure := by
  constructor
  rw [bMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨_, C, _, _, hbd⟩ := P.exists_bDeriv_bounds
  calc ∫⁻ t in Icc 0 P.T, ENNReal.ofReal (P.bDeriv t)
      ≤ ∫⁻ _ in Icc 0 P.T, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun t ht ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hbd t ht).2
    _ = ENNReal.ofReal C * volume (Icc 0 P.T) := setLIntegral_const _ _
    _ < ∞ := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `varAMeasure` is a finite measure on `[0, T]`. -/
instance instIsFiniteMeasureVarAMeasure : IsFiniteMeasure P.varAMeasure := by
  constructor
  rw [varAMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 P.T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun t ↦ |deriv P.a t|) (volume.restrict (Icc 0 P.T)) :=
    (P.ha_L2.integrable one_le_two).norm
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ abs_nonneg _)) ▸ ENNReal.ofReal_lt_top

instance instIsFiniteMeasureAbMeasure : IsFiniteMeasure P.abMeasure := by
  rw [abMeasure_def]
  infer_instance

/-- Exact Lebesgue--Stieltjes evaluation of `bMeasure` on `(s, t] ⊆ [0, T]`:
`bMeasure (Ioc s t) = b(t) - b(s)`. -/
theorem bMeasure_Ioc {s t : ℝ} (hs : s ∈ Icc 0 P.T) (ht : t ∈ Icc 0 P.T) (hst : s ≤ t) :
    P.bMeasure (Ioc s t) = ENNReal.ofReal (P.b t - P.b s) := by
  have hsub : Ioc s t ⊆ Icc 0 P.T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
  rw [bMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub]
  have hint : IntegrableOn P.bDeriv (Ioc s t) volume :=
    (P.continuousOn_bDeriv.mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ (P.bDeriv_pos (hsub hu)).le),
    ← intervalIntegral.integral_of_le hst, P.integral_bDeriv hs ht hst]

/-- Bochner integral with respect to `bMeasure` equals `∫_0^T f(t) b'(t) dt`. -/
theorem integral_bMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂P.bMeasure = ∫ t in Icc 0 P.T, P.bDeriv t • f t := by
  rw [bMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ P.aemeasurable_bDeriv.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (P.bDeriv_pos ht).le]

/-- Bochner integral with respect to `varAMeasure` equals `∫_0^T |a'(t)| f(t) dt`. -/
theorem integral_varAMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂P.varAMeasure = ∫ t in Icc 0 P.T, |deriv P.a t| • f t := by
  have hm : AEMeasurable (fun t ↦ ENNReal.ofReal |deriv P.a t|) (volume.restrict (Icc 0 P.T)) :=
    P.ha_L2.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
  rw [varAMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Membership predicate for functions `v : ℝ → ℝ` in `L²_{a,b}[0, T]`:
`∫_0^T v(s)² db(s) < ∞` and `∫_0^T v(s)² d|a|(s) < ∞`. -/
def IsMemL2ab (v : ℝ → ℝ) : Prop :=
  MemLp v 2 P.bMeasure ∧ MemLp v 2 P.varAMeasure

theorem isMemL2ab_def (v : ℝ → ℝ) :
    P.IsMemL2ab v = (MemLp v 2 P.bMeasure ∧ MemLp v 2 P.varAMeasure) := by
  rfl

@[simp, grind =]
theorem isMemL2ab_iff {v : ℝ → ℝ} :
    P.IsMemL2ab v ↔ MemLp v 2 P.bMeasure ∧ MemLp v 2 P.varAMeasure := by
  rfl

/-- The separable Hilbert space `L²_{a,b}[0, T] = L²(m_{|a|,b})` with inner product
`(u, v)_{a,b} = ∫_0^T u(t) v(t) d(b(t) + |a|(t))`. -/
abbrev L2ab : Type :=
  Lp ℝ 2 P.abMeasure

/-- Any bounded Borel-measurable function on `[0, T]` belongs to `L²_{a,b}[0, T]`. -/
theorem isMemL2ab_of_bdd {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 P.T)))
    {M : ℝ} (hM : ∀ t ∈ Icc 0 P.T, |v t| ≤ M) :
    P.IsMemL2ab v := by
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) :=
    withDensity_absolutelyContinuous _ _
  have ha_ac : P.varAMeasure ≪ volume.restrict (Icc 0 P.T) :=
    withDensity_absolutelyContinuous _ _
  have h_ae : ∀ᵐ t ∂volume.restrict (Icc 0 P.T), v t ∈ Icc (-M) M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact abs_le.mp (hM t ht)
  have h_ae_b : ∀ᵐ t ∂P.bMeasure, v t ∈ Icc (-M) M :=
    ae_iff.mpr (hb_ac (ae_iff.mp h_ae))
  have h_ae_a : ∀ᵐ t ∂P.varAMeasure, v t ∈ Icc (-M) M :=
    ae_iff.mpr (ha_ac (ae_iff.mp h_ae))
  have hb_mem : MemLp v 2 P.bMeasure := memLp_of_bounded h_ae_b (hv_meas.mono_ac hb_ac) 2
  have ha_mem : MemLp v 2 P.varAMeasure := memLp_of_bounded h_ae_a (hv_meas.mono_ac ha_ac) 2
  exact ⟨hb_mem, ha_mem⟩

/-- Every `v` satisfying `IsMemL2ab P v` is `bMeasure`-integrable on `[0, T]`, hence `v · b'` is
Lebesgue integrable on `[0, T]`. -/
theorem integrableOn_mul_bDeriv_of_isMemL2ab {v : ℝ → ℝ} (hv : P.IsMemL2ab v) :
    IntegrableOn (fun s ↦ v s * P.bDeriv s) (Icc 0 P.T) volume := by
  have hint : Integrable (fun s ↦ Real.toNNReal (P.bDeriv s) • v s) (volume.restrict (Icc 0 P.T)) :=
    (integrable_withDensity_iff_integrable_smul₀ P.aemeasurable_bDeriv.real_toNNReal).mp
      (hv.1.integrable one_le_two)
  refine hint.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (P.bDeriv_pos hs).le, smul_eq_mul, mul_comm]

/-- If `v₁, v₂` satisfy `IsMemL2ab P`, then `s ↦ v₁(s) v₂(s) b'(s)` is integrable on `[0, T]`. -/
theorem integrableOn_mul_mul_bDeriv_of_isMemL2ab {v₁ v₂ : ℝ → ℝ}
    (hv₁ : P.IsMemL2ab v₁) (hv₂ : P.IsMemL2ab v₂) :
    IntegrableOn (fun s ↦ v₁ s * v₂ s * P.bDeriv s) (Icc 0 P.T) volume := by
  have hprod :
      Integrable (fun s ↦ Real.toNNReal (P.bDeriv s) • (v₁ s * v₂ s))
        (volume.restrict (Icc 0 P.T)) :=
    (integrable_withDensity_iff_integrable_smul₀ P.aemeasurable_bDeriv.real_toNNReal).mp
      (hv₁.1.integrable_mul hv₂.1)
  refine hprod.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (P.bDeriv_pos hs).le, smul_eq_mul]
  ring

private theorem memLp_deriv_a_div_bDeriv_bMeasure :
    MemLp (fun t ↦ deriv P.a t / P.bDeriv t) 2 P.bMeasure := by
  obtain ⟨c, _, hc_pos, _, hbd⟩ := P.exists_bDeriv_bounds
  have hm_a : AEStronglyMeasurable (deriv P.a) (volume.restrict (Icc 0 P.T)) :=
    P.ha_L2.aestronglyMeasurable
  have hm_b : AEStronglyMeasurable P.bDeriv (volume.restrict (Icc 0 P.T)) :=
    P.continuousOn_bDeriv.aestronglyMeasurable measurableSet_Icc
  have hm_q : AEStronglyMeasurable (fun t ↦ deriv P.a t / P.bDeriv t)
      (volume.restrict (Icc 0 P.T)) :=
    (hm_a.aemeasurable.div hm_b.aemeasurable).aestronglyMeasurable
  have hb_ac : P.bMeasure ≪ volume.restrict (Icc 0 P.T) :=
    withDensity_absolutelyContinuous _ _
  refine (memLp_two_iff_integrable_sq (hm_q.mono_ac hb_ac)).mpr ?_
  refine (integrable_withDensity_iff_integrable_smul₀ P.aemeasurable_bDeriv.real_toNNReal).mpr ?_
  have hdom : Integrable (fun t ↦ c⁻¹ * (deriv P.a t) ^ 2) (volume.restrict (Icc 0 P.T)) :=
    P.ha_L2.integrable_sq.const_mul c⁻¹
  have hm_lhs :
      AEStronglyMeasurable (fun t ↦ Real.toNNReal (P.bDeriv t) • (deriv P.a t / P.bDeriv t) ^ 2)
        (volume.restrict (Icc 0 P.T)) :=
    ((P.aemeasurable_bDeriv.real_toNNReal.coe_nnreal_real).mul
      (hm_q.pow 2).aemeasurable).aestronglyMeasurable
  refine hdom.mono' hm_lhs ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hbt_pos : 0 < P.bDeriv t := P.bDeriv_pos ht
  have hbt_ge : c ≤ P.bDeriv t := (hbd t ht).1
  rw [NNReal.smul_def, Real.coe_toNNReal _ hbt_pos.le, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hbt_pos.le (sq_nonneg _)), div_pow, mul_div_assoc',
    sq (P.bDeriv t), mul_div_mul_left _ _ hbt_pos.ne', div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hbt_ge) (sq_nonneg _)

private theorem memLp_deriv_a_div_bDeriv_varAMeasure :
    MemLp (fun t ↦ deriv P.a t / P.bDeriv t) 2 P.varAMeasure := by
  obtain ⟨c, _, hc_pos, _, hbd⟩ := P.exists_bDeriv_bounds
  have hm_a : AEStronglyMeasurable (deriv P.a) (volume.restrict (Icc 0 P.T)) :=
    P.ha_L2.aestronglyMeasurable
  have hm_b : AEStronglyMeasurable P.bDeriv (volume.restrict (Icc 0 P.T)) :=
    P.continuousOn_bDeriv.aestronglyMeasurable measurableSet_Icc
  have hm_q : AEStronglyMeasurable (fun t ↦ deriv P.a t / P.bDeriv t)
      (volume.restrict (Icc 0 P.T)) :=
    (hm_a.aemeasurable.div hm_b.aemeasurable).aestronglyMeasurable
  have ha_ac : P.varAMeasure ≪ volume.restrict (Icc 0 P.T) :=
    withDensity_absolutelyContinuous _ _
  refine (memLp_two_iff_integrable_sq (hm_q.mono_ac ha_ac)).mpr ?_
  have hvar_eq : P.varAMeasure =
      (volume.restrict (Icc 0 P.T)).withDensity (fun t ↦ (Real.toNNReal ‖deriv P.a t‖ : ℝ≥0∞)) := by
    rw [varAMeasure_def]
    congr 1
  rw [hvar_eq]
  refine (integrable_withDensity_iff_integrable_smul₀
    hm_a.norm.aemeasurable.real_toNNReal).mpr ?_
  have hdom : Integrable (fun t ↦ (c ^ 2)⁻¹ * ((deriv P.a t) ^ 2 * |deriv P.a t|))
      (volume.restrict (Icc 0 P.T)) :=
    P.ha_var.integrable.const_mul (c ^ 2)⁻¹
  have hm_lhs :
      AEStronglyMeasurable (fun t ↦ Real.toNNReal ‖deriv P.a t‖ • (deriv P.a t / P.bDeriv t) ^ 2)
        (volume.restrict (Icc 0 P.T)) :=
    ((hm_a.norm.aemeasurable.real_toNNReal.coe_nnreal_real).mul
      (hm_q.pow 2).aemeasurable).aestronglyMeasurable
  refine hdom.mono' hm_lhs ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hbt_pos : 0 < P.bDeriv t := P.bDeriv_pos ht
  have hbt_ge : c ≤ P.bDeriv t := (hbd t ht).1
  rw [NNReal.smul_def, Real.coe_toNNReal _ (norm_nonneg _), smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), div_pow]
  have hsq_le : ((P.bDeriv t) ^ 2)⁻¹ ≤ (c ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hc_pos) (pow_le_pow_left₀ hc_pos.le hbt_ge 2)
  calc |deriv P.a t| * ((deriv P.a t) ^ 2 / (P.bDeriv t) ^ 2)
      = ((P.bDeriv t) ^ 2)⁻¹ * ((deriv P.a t) ^ 2 * |deriv P.a t|) := by ring
    _ ≤ (c ^ 2)⁻¹ * ((deriv P.a t) ^ 2 * |deriv P.a t|) :=
      mul_le_mul_of_nonneg_right hsq_le (mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- Standing integrability `\eqref{eq:new-cc2}` implies `Da(t) = a'(t) / b'(t) ∈ L²_{a,b}[0, T]`. -/
theorem isMemL2ab_deriv_a_div_bDeriv :
    P.IsMemL2ab (fun t ↦ deriv P.a t / P.bDeriv t) :=
  ⟨P.memLp_deriv_a_div_bDeriv_bMeasure, P.memLp_deriv_a_div_bDeriv_varAMeasure⟩

end GBMPParams

end Papers.arxiv_2104_06542
