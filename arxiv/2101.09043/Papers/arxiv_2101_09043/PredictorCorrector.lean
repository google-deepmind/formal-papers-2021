module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09043.Discretization
public import Papers.arxiv_2101_09043.Homotopy1D
public import Papers.arxiv_2101_09043.Homotopy2DRegularity

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predictor-Corrector Continuation Method and Benchmark Instantiations

This module formalizes Section 4 of Xuping Zhang and Haimei Huo, *Homotopy Methods for
Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`), under standard Lean
axioms:

* Algorithm 1: Euler predictor step with `t = 1` landing truncation (`effectiveStepSize`,
  `predictorStep`), hyperplane normal selection (`correctorNormal`), and nonsingularity of the
  tangent-bordered Newton corrector Jacobian (`bijective_correctorAugmentedLinearMap_of_surjective`,
  `bijective_correctorAugmentedLinearMap_at_one`).
* Section 4.2 numerical benchmark discretizations on `[-2, 2]` (`n = 999`) in 1D and `[0, 1]^2`
  (`m = n = 29`) in 2D (`benchmark1D_isIrreducibleStieltjes`,
  `benchmark2D_isIrreducibleStieltjes`).

## Main declarations

* `Papers.«arxiv-2101.09043».PredictorCorrectorState`
* `Papers.«arxiv-2101.09043».IsTangentVector`
* `Papers.«arxiv-2101.09043».effectiveStepSize`
* `Papers.«arxiv-2101.09043».predictorStep`
* `Papers.«arxiv-2101.09043».correctorNormal`
* `Papers.«arxiv-2101.09043».correctorAugmentedLinearMap`
* `Papers.«arxiv-2101.09043».bijective_correctorAugmentedLinearMap_of_surjective`
* `Papers.«arxiv-2101.09043».bijective_correctorAugmentedLinearMap_at_one`
* `Papers.«arxiv-2101.09043».benchmark1D_isIrreducibleStieltjes`
* `Papers.«arxiv-2101.09043».benchmark2D_isIrreducibleStieltjes`

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Algorithm 1 (`nonlinear_eigenvalue_problem.tex:1417-1472`): `PredictorCorrectorState`,
    `IsTangentVector`, `effectiveStepSize`, `predictorStep`, `correctorNormal`,
    `correctorAugmentedLinearMap`, `bijective_correctorAugmentedLinearMap_of_surjective`,
    `bijective_correctorAugmentedLinearMap_at_one`
  * Section 4.2 numerical examples: `benchmark1D_isIrreducibleStieltjes`,
    `benchmark2D_isIrreducibleStieltjes`

## Formalization notes

None.
-/

public section

open Function

namespace Papers.arxiv_2101_09043

/-! ### 1. Algorithm 1: Predictor-Corrector Path-Following Step -/

/-- State of the predictor-corrector path-following algorithm (Algorithm 1): current iterate
`(x, t)`, oriented tangent vector `(xdot, tdot)`, step size `ds`, minimum step size `dsMin`, and
orientation sign `ori`. -/
structure PredictorCorrectorState (E : Type*) where
  /-- Current state component `x_k = (\varphi_k, \lambda_k)`. -/
  x : E
  /-- Current homotopy parameter `t_k \in [0, 1]`. -/
  t : ℝ
  /-- State component `\dot{x}_k` of the unit tangent vector. -/
  xdot : E
  /-- Homotopy-parameter component `\dot{t}_k` of the unit tangent vector. -/
  tdot : ℝ
  /-- Current predictor arc-length step size `\Delta s`. -/
  ds : ℝ
  /-- Minimum allowable step size `\Delta s_{\min}` before reporting failure. -/
  dsMin : ℝ
  /-- Curve orientation sign (`+1` or `-1`). -/
  ori : ℝ

/-- Tangent-vector condition `H_x \dot{x} + H_t \dot{t} = 0` at a homotopy point. -/
def IsTangentVector {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Hx : E →ₗ[ℝ] E) (Ht : E) (v : E) (τ : ℝ) : Prop :=
  Hx v + τ • Ht = 0

theorem isTangentVector_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Hx : E →ₗ[ℝ] E) (Ht : E) (v : E) (τ : ℝ) :
    IsTangentVector Hx Ht v τ ↔ Hx v + τ • Ht = 0 :=
  Iff.rfl

/-- Effective Euler predictor step size in Algorithm 1: truncated to `(1 - t) / tdot` whenever
the raw predictor `t + ds * tdot` overshoots `1` with `tdot > 0`. -/
@[expose] noncomputable def effectiveStepSize {E : Type*} (st : PredictorCorrectorState E) : ℝ :=
  if 1 < st.t + st.ds * st.tdot ∧ 0 < st.tdot then (1 - st.t) / st.tdot else st.ds

theorem effectiveStepSize_def {E : Type*} (st : PredictorCorrectorState E) :
    effectiveStepSize st =
      if 1 < st.t + st.ds * st.tdot ∧ 0 < st.tdot then (1 - st.t) / st.tdot else st.ds :=
  rfl

/-- Euler predictor step
`(\bar{x}_{k+1}, \bar{t}_{k+1}) = (x_k, t_k) + ds_{eff} (\dot{x}_k, \dot{t}_k)` from Algorithm 1.
-/
@[expose] noncomputable def predictorStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (st : PredictorCorrectorState E) : E × ℝ :=
  (st.x + effectiveStepSize st • st.xdot, st.t + effectiveStepSize st * st.tdot)

theorem predictorStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (st : PredictorCorrectorState E) :
    predictorStep st =
      (st.x + effectiveStepSize st • st.xdot, st.t + effectiveStepSize st * st.tdot) :=
  rfl

theorem predictorStep_snd_eq_one_of_gt_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (st : PredictorCorrectorState E) (hgt : 1 < st.t + st.ds * st.tdot) (htdot : 0 < st.tdot) :
    (predictorStep st).2 = 1 := by
  dsimp only [predictorStep, effectiveStepSize]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hgt, htdot⟩).elim)]
  field_simp [htdot.ne']
  ring

/-- Hyperplane normal `(v, \tau)` in the Newton corrector step: `(0, 1)` when `\bar{t}_{k+1} = 1`
and `(\dot{x}_k, \dot{t}_k)` otherwise. -/
@[expose] noncomputable def correctorNormal {E : Type*} [Zero E]
    (st : PredictorCorrectorState E) (tPred : ℝ) : E × ℝ :=
  if tPred = 1 then (0, 1) else (st.xdot, st.tdot)

theorem correctorNormal_def {E : Type*} [Zero E]
    (st : PredictorCorrectorState E) (tPred : ℝ) :
    correctorNormal st tPred = if tPred = 1 then (0, 1) else (st.xdot, st.tdot) :=
  rfl

/-- Linearized Newton corrector operator
`(dx, dt) \mapsto (DH(dx, dt), \langle v, dx\rangle + \tau dt)` for the tangent-bordered system
in Algorithm 1. -/
@[expose] noncomputable def correctorAugmentedLinearMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (DH : (E × ℝ) →ₗ[ℝ] E) (v : E) (τ : ℝ) : (E × ℝ) →ₗ[ℝ] (E × ℝ) where
  toFun p := (DH p, inner ℝ v p.1 + τ * p.2)
  map_add' p q := by
    ext
    · simp [map_add]
    · simp [inner_add_right]; ring
  map_smul' c p := by
    ext
    · simp [map_smul]
    · simp [inner_smul_right]; ring

@[simp, grind =]
theorem correctorAugmentedLinearMap_apply {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (DH : (E × ℝ) →ₗ[ℝ] E) (v : E) (τ : ℝ) (p : E × ℝ) :
    correctorAugmentedLinearMap DH v τ p = (DH p, inner ℝ v p.1 + τ * p.2) :=
  rfl

/-- **Algorithm 1 corrector nonsingularity**: along a regular homotopy curve (`DH` surjective),
bordering `DH` by any nonzero tangent vector `(v, \tau) \in \ker DH` yields a bijective linear
operator `(E \times \mathbb{R}) \to (E \times \mathbb{R})`. -/
theorem bijective_correctorAugmentedLinearMap_of_surjective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (DH : (E × ℝ) →ₗ[ℝ] E) (hDH : Surjective DH)
    {v : E} {τ : ℝ} (htan : DH (v, τ) = 0) (hne : (v, τ) ≠ 0) :
    Bijective (correctorAugmentedLinearMap DH v τ) := by
  rw [Bijective, ← LinearMap.injective_iff_surjective, and_self]
  have hker_dim : Module.finrank ℝ (LinearMap.ker DH) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker DH
    rw [LinearMap.range_eq_top.mpr hDH, finrank_top, Module.finrank_prod,
      Module.finrank_self] at hrk
    omega
  rw [injective_iff_map_eq_zero]
  rintro ⟨dx, dt⟩ hmap
  simp only [correctorAugmentedLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hmap
  have hspan : ∃ c : ℝ, (dx, dt) = c • (v, τ) := by
    by_contra hnot; push Not at hnot
    let u₀ : LinearMap.ker DH := ⟨(v, τ), htan⟩
    let u₁ : LinearMap.ker DH := ⟨(dx, dt), hmap.1⟩
    have hli : LinearIndependent ℝ (fun b : Bool ↦ cond b u₁ u₀) := by
      rw [Fintype.linearIndependent_iff]; intro c hsum
      have h0 : c true • (dx, dt) + c false • (v, τ) = 0 := by
        simpa [u₀, u₁] using congrArg Subtype.val hsum
      have hct : c true = 0 := by
        by_contra hct_ne
        apply hnot (-(c true)⁻¹ * c false)
        calc (dx, dt) = (c true)⁻¹ • (c true • (dx, dt)) := by
              rw [smul_smul, inv_mul_cancel₀ hct_ne, one_smul]
          _ = (c true)⁻¹ • (-(c false • (v, τ))) := by
              rw [eq_neg_of_add_eq_zero_left h0]
          _ = (-(c true)⁻¹ * c false) • (v, τ) := by
              rw [smul_neg, ← neg_smul, smul_smul, neg_mul]
      have hcf : c false = 0 := by
        rw [hct, zero_smul, zero_add, smul_eq_zero] at h0
        exact h0.resolve_right hne
      intro b; cases b <;> assumption
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_bool, hker_dim] at hcard
    omega
  obtain ⟨c, hc⟩ := hspan
  have hdx : dx = c • v := congrArg Prod.fst hc
  have hdt : dt = c * τ := congrArg Prod.snd hc
  have hnorm_pos : 0 < inner ℝ v v + τ * τ := by
    by_cases hv0 : v = 0
    · have hτ0 : τ ≠ 0 := fun h ↦ hne (Prod.ext hv0 h)
      rw [hv0, inner_zero_left, zero_add]; exact mul_self_pos.mpr hτ0
    · linarith [real_inner_self_pos.mpr hv0, mul_self_nonneg τ]
  have hinner := hmap.2
  rw [hdx, hdt, inner_smul_right] at hinner
  have hc0 : c = 0 := by
    have hmul : c * (inner ℝ v v + τ * τ) = 0 := by linear_combination hinner
    exact (mul_eq_zero.mp hmul).resolve_right hnorm_pos.ne'
  rw [hc, hc0, zero_smul]

/-- At `t = 1` where `(v, \tau) = (0, 1)`, the bordered corrector map is bijective whenever
`H_x` (`dx \mapsto DH(dx, 0)`) is bijective. -/
theorem bijective_correctorAugmentedLinearMap_at_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (DH : (E × ℝ) →ₗ[ℝ] E) (hHx : Bijective (fun dx : E ↦ DH (dx, 0))) :
    Bijective (correctorAugmentedLinearMap DH 0 1) := by
  rw [Bijective, ← LinearMap.injective_iff_surjective, and_self, injective_iff_map_eq_zero]
  rintro ⟨dx, dt⟩ hmap
  simp only [correctorAugmentedLinearMap, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_left,
    zero_add, one_mul, Prod.mk_eq_zero] at hmap
  obtain ⟨h1, rfl⟩ := hmap
  have hdx0 : DH (dx, 0) = DH (0, 0) := by rw [h1, Prod.mk_zero_zero, map_zero]
  exact Prod.ext (hHx.1 hdx0) rfl

/-! ### 2. Section 4.2: Numerical Benchmark Discretizations -/

/-- **Section 4.2 (1D benchmark instantiation)**: for `n = 999` on `\Omega = [-2, 2]` with
harmonic potential `V(x) = x^2 / 2`, the 1D stiffness matrix `stiffness1D` is an irreducible
Stieltjes matrix. -/
theorem benchmark1D_isIrreducibleStieltjes :
    IsIrreducibleStieltjes
      (stiffness1D (stepSize1D (-2) 2 999)
        (fun j : Fin 999 ↦ (1 / 2 : ℝ) * (gridPoint1D (-2) 2 999 j) ^ 2)) :=
  isIrreducibleStieltjes_stiffness1D
    (stepSize1D_pos (by norm_num : (-2 : ℝ) < 2) 999).ne'
    (fun _ ↦ by positivity)

/-- **Section 4.2 (2D benchmark instantiation)**: for `m = n = 29` on `\Omega = [0, 1]^2` with
harmonic potential `V(x_1, x_2) = (x_1^2 + x_2^2) / 2`, the 2D stiffness matrix `stiffness2D`
is an irreducible Stieltjes matrix. -/
theorem benchmark2D_isIrreducibleStieltjes :
    IsIrreducibleStieltjes
      (stiffness2D (stepSize1D 0 1 29) (stepSize1D 0 1 29)
        (fun p : Fin 29 × Fin 29 ↦
          (1 / 2 : ℝ) *
            ((gridPoint2D 0 1 0 1 29 29 p).1 ^ 2 + (gridPoint2D 0 1 0 1 29 29 p).2 ^ 2))) :=
  isIrreducibleStieltjes_stiffness2D (by decide) (by decide)
    (stepSize1D_pos (by norm_num : (0 : ℝ) < 1) 29).ne'
    (stepSize1D_pos (by norm_num : (0 : ℝ) < 1) 29).ne'
    (fun _ ↦ by positivity)

end Papers.arxiv_2101_09043
