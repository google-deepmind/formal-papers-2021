/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2108_06627.SturmLiouville

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# General Linear Boundary Conditions for the 1D Sturm–Liouville BVP

Formalization of general linear boundary conditions (Dirichlet, Neumann, Robin, mixed, and
inhomogeneous) for Sections 1–2 of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627):

* `EndpointBC`: endpoint boundary condition at `x_l` or `x_r` (`dirichlet val` or `robin α g`,
  with `neumann g := robin 0 g`).
* `bvpTestSubmodule`: closed `H¹(x_l, x_r)` test space enforcing homogeneous Dirichlet conditions
  at Dirichlet endpoints (equal to `H¹₀(x_l, x_r)` when both endpoints are Dirichlet).
* `bvpBoundaryBilin` (`R₁(u, v)`) and `bvpBoundaryLoad` (`R₂(v)`): boundary contributions to the
  weak formulation `a(u, v) = L(v)` (Section 2, lines 165–170).
* `IsWellPosedSLBC`, `isCoercive_sturmLiouvilleBVPBilinTest`,
  `existsUnique_isSturmLiouvilleBVPWeakSol`, `exists_wkp_two_of_isSturmLiouvilleBVPWeakSol`,
  and `isSturmLiouvilleBVPWeakSol_of_contDiffOn`: Lax–Milgram well-posedness, uniform `H²`
  elliptic regularity for homogeneous linear BCs, and the classical-to-weak bridge.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`):
  * Section 1 (lines 133–143): linear boundary conditions (Dirichlet, Neumann,
    Robin) at the interval endpoints.
  * Section 2 (lines 163–171): boundary terms `R₁(u, v)` and `R₂(v)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval NNReal Topology

section GeneralLinearBC

/-- Linear boundary condition at an interval endpoint `x_l` or `x_r`:
* `.dirichlet val` specifies `u(end) = val`;
* `.robin α g` specifies `-β(x_l) u'(x_l) + α u(x_l) = g` at `x_l`, or
  `β(x_r) u'(x_r) + α u(x_r) = g` at `x_r` (with Neumann as `α = 0`). -/
inductive EndpointBC : Type
  | dirichlet (val : ℝ)
  | robin (α g : ℝ)
  deriving DecidableEq

/-- Pure Neumann boundary condition (`α = 0`) with flux data `g`. -/
@[expose] def EndpointBC.neumann (g : ℝ) : EndpointBC := .robin 0 g

/-- Whether an endpoint condition is of Dirichlet type. -/
@[expose] def EndpointBC.isDirichlet : EndpointBC → Bool
  | .dirichlet _ => true
  | .robin _ _ => false

/-- Prescribed Dirichlet value (or `0` for Robin/Neumann). -/
@[expose] def EndpointBC.dirichletVal : EndpointBC → ℝ
  | .dirichlet val => val
  | .robin _ _ => 0

/-- Robin penalty coefficient `α` (or `0` for Dirichlet). -/
@[expose] def EndpointBC.robinCoeff : EndpointBC → ℝ
  | .dirichlet _ => 0
  | .robin α _ => α

/-- Robin/Neumann boundary right-hand side `g` (or `0` for Dirichlet). -/
@[expose] def EndpointBC.robinRhs : EndpointBC → ℝ
  | .dirichlet _ => 0
  | .robin _ g => g

/-- Homogeneous counterpart of an endpoint condition (zeroing Dirichlet and Neumann/Robin data). -/
@[expose] def EndpointBC.homogenize : EndpointBC → EndpointBC
  | .dirichlet _ => .dirichlet 0
  | .robin α _ => .robin α 0

theorem EndpointBC.neumann_def (g : ℝ) :
    EndpointBC.neumann g = .robin 0 g := by rfl

@[simp] theorem EndpointBC.isDirichlet_dirichlet (val : ℝ) :
    (EndpointBC.dirichlet val).isDirichlet = true := by rfl

@[simp] theorem EndpointBC.isDirichlet_robin (α g : ℝ) :
    (EndpointBC.robin α g).isDirichlet = false := by rfl

@[simp] theorem EndpointBC.dirichletVal_dirichlet (val : ℝ) :
    (EndpointBC.dirichlet val).dirichletVal = val := by rfl

@[simp] theorem EndpointBC.dirichletVal_robin (α g : ℝ) :
    (EndpointBC.dirichletVal (.robin α g)) = 0 := by rfl

@[simp] theorem EndpointBC.robinCoeff_dirichlet (val : ℝ) :
    (EndpointBC.dirichlet val).robinCoeff = 0 := by rfl

@[simp] theorem EndpointBC.robinCoeff_robin (α g : ℝ) :
    (EndpointBC.robin α g).robinCoeff = α := by rfl

@[simp] theorem EndpointBC.robinRhs_dirichlet (val : ℝ) :
    (EndpointBC.dirichlet val).robinRhs = 0 := by rfl

@[simp] theorem EndpointBC.robinRhs_robin (α g : ℝ) :
    (EndpointBC.robin α g).robinRhs = g := by rfl

@[simp] theorem EndpointBC.homogenize_dirichlet (val : ℝ) :
    (EndpointBC.dirichlet val).homogenize = .dirichlet 0 := by rfl

@[simp] theorem EndpointBC.homogenize_robin (α g : ℝ) :
    (EndpointBC.robin α g).homogenize = .robin α 0 := by rfl

@[simp] theorem EndpointBC.isDirichlet_homogenize (bc : EndpointBC) :
    bc.homogenize.isDirichlet = bc.isDirichlet := by cases bc <;> rfl

@[simp] theorem EndpointBC.robinCoeff_homogenize (bc : EndpointBC) :
    bc.homogenize.robinCoeff = bc.robinCoeff := by cases bc <;> rfl

@[simp] theorem EndpointBC.dirichletVal_homogenize (bc : EndpointBC) :
    bc.homogenize.dirichletVal = 0 := by cases bc <;> rfl

@[simp] theorem EndpointBC.robinRhs_homogenize (bc : EndpointBC) :
    bc.homogenize.robinRhs = 0 := by cases bc <;> rfl

/-- Bounded left-endpoint trace functional `u ↦ u(x_l)` on `H¹(x_l, x_r)`. -/
def leftTraceCLM {xl xr : ℝ} (hlr : xl < xr) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨xl, left_mem_Icc.2 hlr.le⟩ : Icc xl xr)).comp
    (W1p.intervalRepresentativeL hlr)

/-- Bounded right-endpoint trace functional `u ↦ u(x_r)` on `H¹(x_l, x_r)`. -/
def rightTraceCLM {xl xr : ℝ} (hlr : xl < xr) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨xr, right_mem_Icc.2 hlr.le⟩ : Icc xl xr)).comp
    (W1p.intervalRepresentativeL hlr)

theorem leftTraceCLM_apply {xl xr : ℝ} (hlr : xl < xr)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    leftTraceCLM hlr u = W1p.intervalRepresentativeL hlr u ⟨xl, left_mem_Icc.2 hlr.le⟩ := by
  rfl

theorem rightTraceCLM_apply {xl xr : ℝ} (hlr : xl < xr)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    rightTraceCLM hlr u = W1p.intervalRepresentativeL hlr u ⟨xr, right_mem_Icc.2 hlr.le⟩ := by
  rfl

/-- Explicit operator norm bound `|leftTraceCLM hlr u| ≤ C_tr * ‖u‖`. -/
theorem abs_leftTraceCLM_le {xl xr : ℝ} (hlr : xl < xr)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    |leftTraceCLM hlr u| ≤ ‖leftTraceCLM hlr‖ * ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Explicit operator norm bound `|rightTraceCLM hlr u| ≤ C_tr * ‖u‖`. -/
theorem abs_rightTraceCLM_le {xl xr : ℝ} (hlr : xl < xr)
    (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    |rightTraceCLM hlr u| ≤ ‖rightTraceCLM hlr‖ * ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Closed test subspace `V ⊂ H¹(x_l, x_r)` enforcing zero trace at Dirichlet endpoints. -/
def bvpTestSubmodule {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    Submodule ℝ (W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) where
  carrier :=
    {v | (bcL.isDirichlet = true → leftTraceCLM hlr v = 0) ∧
         (bcR.isDirichlet = true → rightTraceCLM hlr v = 0)}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' ha hb :=
    ⟨fun hL ↦ by simp [map_add, ha.1 hL, hb.1 hL],
     fun hR ↦ by simp [map_add, ha.2 hR, hb.2 hR]⟩
  smul_mem' c _ ha :=
    ⟨fun hL ↦ by simp [map_smul, ha.1 hL],
     fun hR ↦ by simp [map_smul, ha.2 hR]⟩

theorem mem_bvpTestSubmodule_iff {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2} :
    v ∈ bvpTestSubmodule hlr bcL bcR ↔
      (bcL.isDirichlet = true → leftTraceCLM hlr v = 0) ∧
      (bcR.isDirichlet = true → rightTraceCLM hlr v = 0) :=
  Iff.rfl

/-- `bvpTestSubmodule` depends only on the `isDirichlet` flags of `bcL` and `bcR`. -/
theorem bvpTestSubmodule_homogenize {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    bvpTestSubmodule hlr bcL.homogenize bcR.homogenize = bvpTestSubmodule hlr bcL bcR := by
  ext v
  simp only [mem_bvpTestSubmodule_iff, EndpointBC.isDirichlet_homogenize]

/-- Every element of `H¹₀(x_l, x_r)` belongs to `bvpTestSubmodule` for any linear BCs. -/
theorem w1p0Submodule_le_bvpTestSubmodule {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    (w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2).toSubmodule ≤
      bvpTestSubmodule hlr bcL bcR := by
  intro v hv
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hv
  rw [W1p.intervalTraceL_apply] at htr
  exact ⟨fun _ ↦ congrArg Prod.fst htr, fun _ ↦ congrArg Prod.snd htr⟩

/-- When both endpoints are Dirichlet, `bvpTestSubmodule` coincides with `H¹₀(x_l, x_r)`. -/
theorem bvpTestSubmodule_eq_w1p0_of_dirichlet {xl xr : ℝ} (hlr : xl < xr)
    {bcL bcR : EndpointBC} (hL : bcL.isDirichlet = true) (hR : bcR.isDirichlet = true) :
    bvpTestSubmodule hlr bcL bcR =
      (w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2).toSubmodule := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ w1p0Submodule_le_bvpTestSubmodule hlr bcL bcR hv⟩
  change v ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hlr,
    W1p.intervalTraceL_apply]
  exact Prod.ext (hv.1 hL) (hv.2 hR)

/-- `bvpTestSubmodule` is closed in `H¹(x_l, x_r)`. -/
theorem isClosed_bvpTestSubmodule {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    IsClosed (bvpTestSubmodule hlr bcL bcR : Set (W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) := by
  have h1 : IsClosed {v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 |
      bcL.isDirichlet = true → leftTraceCLM hlr v = 0} := by
    by_cases hL : bcL.isDirichlet = true
    · simp only [hL, true_implies]
      exact isClosed_eq (leftTraceCLM hlr).continuous continuous_const
    · have : {v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 |
          bcL.isDirichlet = true → leftTraceCLM hlr v = 0} = Set.univ :=
        Set.eq_univ_of_forall fun _ h ↦ False.elim (hL h)
      rw [this]; exact isClosed_univ
  have h2 : IsClosed {v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 |
      bcR.isDirichlet = true → rightTraceCLM hlr v = 0} := by
    by_cases hR : bcR.isDirichlet = true
    · simp only [hR, true_implies]
      exact isClosed_eq (rightTraceCLM hlr).continuous continuous_const
    · have : {v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 |
          bcR.isDirichlet = true → rightTraceCLM hlr v = 0} = Set.univ :=
        Set.eq_univ_of_forall fun _ h ↦ False.elim (hR h)
      rw [this]; exact isClosed_univ
  exact h1.inter h2

/-- Completeness of `bvpTestSubmodule` as a closed subspace of the Hilbert space `H¹(x_l, x_r)`. -/
theorem completeSpace_bvpTestSubmodule {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    CompleteSpace (bvpTestSubmodule hlr bcL bcR) :=
  (isClosed_bvpTestSubmodule hlr bcL bcR).completeSpace_coe

/-- Boundary bilinear form `R₁(u, v) = α_l u(x_l) v(x_l) + α_r u(x_r) v(x_r)`
(Section 2, line 166). -/
def bvpBoundaryBilin {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ↦
        bcL.robinCoeff * (leftTraceCLM hlr u * leftTraceCLM hlr v) +
          bcR.robinCoeff * (rightTraceCLM hlr u * rightTraceCLM hlr v))
      (fun u₁ u₂ v ↦ by simp only [map_add]; ring)
      (fun c u v ↦ by simp only [map_smul, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [map_add]; ring)
      (fun c u v ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (|bcL.robinCoeff| * ‖leftTraceCLM hlr‖ ^ 2 + |bcR.robinCoeff| * ‖rightTraceCLM hlr‖ ^ 2)
    (fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 : |bcL.robinCoeff * (leftTraceCLM hlr u * leftTraceCLM hlr v)| ≤
          |bcL.robinCoeff| * ‖leftTraceCLM hlr‖ ^ 2 * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul]
        have hm := mul_le_mul (abs_leftTraceCLM_le hlr u) (abs_leftTraceCLM_le hlr v)
          (abs_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
      have h2 : |bcR.robinCoeff * (rightTraceCLM hlr u * rightTraceCLM hlr v)| ≤
          |bcR.robinCoeff| * ‖rightTraceCLM hlr‖ ^ 2 * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul]
        have hm := mul_le_mul (abs_rightTraceCLM_le hlr u) (abs_rightTraceCLM_le hlr v)
          (abs_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))

theorem bvpBoundaryBilin_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    bvpBoundaryBilin hlr bcL bcR u v =
      bcL.robinCoeff * (leftTraceCLM hlr u * leftTraceCLM hlr v) +
        bcR.robinCoeff * (rightTraceCLM hlr u * rightTraceCLM hlr v) := by
  rfl

theorem bvpBoundaryBilin_comm {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    bvpBoundaryBilin hlr bcL bcR u v = bvpBoundaryBilin hlr bcL bcR v u := by
  simp only [bvpBoundaryBilin_apply]
  ring

/-- Boundary load functional `R₂(v) = g_l v(x_l) + g_r v(x_r)` (Section 2, line 167). -/
def bvpBoundaryLoad {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    StrongDual ℝ (W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  bcL.robinRhs • leftTraceCLM hlr + bcR.robinRhs • rightTraceCLM hlr

theorem bvpBoundaryLoad_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    bvpBoundaryLoad hlr bcL bcR v =
      bcL.robinRhs * leftTraceCLM hlr v + bcR.robinRhs * rightTraceCLM hlr v := by
  rfl

/-- Full Sturm–Liouville BVP bilinear form `a(u, v) = ∫ (β u' v' + q u v) + R₁(u, v)` on
`H¹(x_l, x_r)` (Section 2, lines 164–170). -/
def sturmLiouvilleBVPBilin {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  sturmLiouvilleBilin hβ hq + bvpBoundaryBilin hlr bcL bcR

theorem sturmLiouvilleBVPBilin_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u v =
      sturmLiouvilleBilin hβ hq u v + bvpBoundaryBilin hlr bcL bcR u v := by
  rfl

theorem sturmLiouvilleBVPBilin_comm {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u v =
      sturmLiouvilleBVPBilin hlr bcL bcR hβ hq v u := by
  simp only [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_comm, bvpBoundaryBilin_comm]

/-- Restriction of `sturmLiouvilleBVPBilin` to `bvpTestSubmodule hlr bcL bcR`. -/
def sturmLiouvilleBVPBilinTest {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr))) :
    bvpTestSubmodule hlr bcL bcR →L[ℝ] bvpTestSubmodule hlr bcL bcR →L[ℝ] ℝ :=
  ((sturmLiouvilleBVPBilin hlr bcL bcR hβ hq).comp
    (bvpTestSubmodule hlr bcL bcR).subtypeL).flip.comp
    (bvpTestSubmodule hlr bcL bcR).subtypeL |>.flip

theorem sturmLiouvilleBVPBilinTest_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : bvpTestSubmodule hlr bcL bcR) :
    sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq u v =
      sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u.1 v.1 := by
  rfl

theorem sturmLiouvilleBVPBilinTest_comm {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (u v : bvpTestSubmodule hlr bcL bcR) :
    sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq u v =
      sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq v u :=
  sturmLiouvilleBVPBilin_comm hlr bcL bcR hβ hq u.1 v.1

/-- Full Sturm–Liouville BVP load functional `L(v) = ∫ f v + R₂(v)` on `H¹(x_l, x_r)`. -/
def sturmLiouvilleBVPLoad {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    StrongDual ℝ (W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  (innerSL ℝ (hf.toLp f)).comp W1p.valueL + bvpBoundaryLoad hlr bcL bcR

theorem sturmLiouvilleBVPLoad_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPLoad hlr bcL bcR hf v =
      (∫ x in Ioo xl xr, f x * W1p.value v x) + bvpBoundaryLoad hlr bcL bcR v := by
  have h1 : ((innerSL ℝ (hf.toLp f)).comp W1p.valueL) v =
      ∫ x in Ioo xl xr, f x * W1p.value v x := by
    rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  rw [sturmLiouvilleBVPLoad, add_apply, h1]

/-- Restriction of `sturmLiouvilleBVPLoad` to `bvpTestSubmodule hlr bcL bcR`. -/
def sturmLiouvilleBVPLoadTest {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    StrongDual ℝ (bvpTestSubmodule hlr bcL bcR) :=
  (sturmLiouvilleBVPLoad hlr bcL bcR hf).comp (bvpTestSubmodule hlr bcL bcR).subtypeL

theorem sturmLiouvilleBVPLoadTest_apply {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (v : bvpTestSubmodule hlr bcL bcR) :
    sturmLiouvilleBVPLoadTest hlr bcL bcR hf v =
      sturmLiouvilleBVPLoad hlr bcL bcR hf v.1 := by
  rfl

/-- Energy norm `‖w‖_e = √(∫ (β w'² + q w²) + α_l w(x_l)² + α_r w(x_r)²)` for general linear BCs.
When both endpoints are Dirichlet (`α_l = α_r = 0`), this reduces to `sturmLiouvilleEnergyNorm`. -/
def sturmLiouvilleBVPEnergyNorm {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (β q : ℝ → ℝ) (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : ℝ :=
  Real.sqrt
    ((∫ x in Ioo xl xr, (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2)) +
      (bcL.robinCoeff * (leftTraceCLM hlr w) ^ 2 + bcR.robinCoeff * (rightTraceCLM hlr w) ^ 2))

theorem sturmLiouvilleBVPEnergyNorm_def {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (β q : ℝ → ℝ) (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w =
      Real.sqrt
        ((∫ x in Ioo xl xr, (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2)) +
          (bcL.robinCoeff * (leftTraceCLM hlr w) ^ 2 +
            bcR.robinCoeff * (rightTraceCLM hlr w) ^ 2)) := by
  rfl

theorem sturmLiouvilleBVPEnergyNorm_nonneg {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (β q : ℝ → ℝ) (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    0 ≤ sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w :=
  Real.sqrt_nonneg _

theorem sturmLiouvilleBVPEnergyNorm_eq_of_dirichlet {xl xr : ℝ} (hlr : xl < xr)
    {bcL bcR : EndpointBC} (hL : bcL.isDirichlet = true) (hR : bcR.isDirichlet = true)
    (β q : ℝ → ℝ) (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w = sturmLiouvilleEnergyNorm xl xr β q w := by
  have hαL : bcL.robinCoeff = 0 := by cases bcL <;> simp_all
  have hαR : bcR.robinCoeff = 0 := by cases bcR <;> simp_all
  simp [sturmLiouvilleBVPEnergyNorm_def, sturmLiouvilleEnergyNorm_def, hαL, hαR]

private lemma integrable_mul_l2_top_bvp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℝ} (hc : MemLp c ∞ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c x * (f x * g x)) μ := by
  let hmul := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hc.toLp c) f
  refine (L2.integrable_inner (𝕜 := ℝ) hmul g).congr ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hc.toLp c) f,
    hc.coeFn_toLp] with x h1 h2
  dsimp only [hmul]
  rw [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.holderL_apply_apply, h1, h2,
    ContinuousLinearMap.mul_apply']
  ring

theorem sturmLiouvilleBVPEnergyNorm_sq_eq {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    {β q : ℝ → ℝ} (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ0 : ∀ x ∈ Ioo xl xr, 0 ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hαL0 : 0 ≤ bcL.robinCoeff) (hαR0 : 0 ≤ bcR.robinCoeff)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w ^ 2 =
      sturmLiouvilleBVPBilin hlr bcL bcR hβ hq w w := by
  have hint : 0 ≤ ∫ x in Ioo xl xr,
      (β x * (W1p.gradient w x) ^ 2 + q x * (W1p.value w x) ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    exact add_nonneg (mul_nonneg (hβ0 x hx) (sq_nonneg _)) (mul_nonneg (hq0 x hx) (sq_nonneg _))
  have hbdy : 0 ≤ bcL.robinCoeff * (leftTraceCLM hlr w) ^ 2 +
      bcR.robinCoeff * (rightTraceCLM hlr w) ^ 2 := by positivity
  rw [sturmLiouvilleBVPEnergyNorm_def, Real.sq_sqrt (add_nonneg hint hbdy),
    sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply]
  simp only [sq]

/-- Well-posedness conditions for linear Sturm–Liouville boundary conditions
(Section 1, lines 134–143): nonnegative Robin penalties `α_l, α_r ≥ 0` together with either at least
one Dirichlet endpoint ("specified at `x_l` or `x_r`", line 142), a strictly positive Robin penalty
`α_l > 0` or `α_r > 0`, or uniformly positive reaction `q ≥ q₀ > 0`. -/
def IsWellPosedSLBC (xl xr : ℝ) (q : ℝ → ℝ) (bcL bcR : EndpointBC) : Prop :=
  0 ≤ bcL.robinCoeff ∧ 0 ≤ bcR.robinCoeff ∧
    (bcL.isDirichlet = true ∨ bcR.isDirichlet = true ∨
      0 < bcL.robinCoeff ∨ 0 < bcR.robinCoeff ∨
      ∃ q₀ > 0, ∀ x ∈ Ioo xl xr, q₀ ≤ q x)

theorem isWellPosedSLBC_def (xl xr : ℝ) (q : ℝ → ℝ) (bcL bcR : EndpointBC) :
    IsWellPosedSLBC xl xr q bcL bcR ↔
      0 ≤ bcL.robinCoeff ∧ 0 ≤ bcR.robinCoeff ∧
        (bcL.isDirichlet = true ∨ bcR.isDirichlet = true ∨
          0 < bcL.robinCoeff ∨ 0 < bcR.robinCoeff ∨
          ∃ q₀ > 0, ∀ x ∈ Ioo xl xr, q₀ ≤ q x) :=
  Iff.rfl

theorem isWellPosedSLBC_dirichlet (xl xr : ℝ) (q : ℝ → ℝ) (valL valR : ℝ) :
    IsWellPosedSLBC xl xr q (.dirichlet valL) (.dirichlet valR) :=
  ⟨le_rfl, le_rfl, Or.inl rfl⟩

theorem isWellPosedSLBC_left_dirichlet {xl xr : ℝ} (q : ℝ → ℝ) (valL : ℝ) {bcR : EndpointBC}
    (hαR : 0 ≤ bcR.robinCoeff) : IsWellPosedSLBC xl xr q (.dirichlet valL) bcR :=
  ⟨le_rfl, hαR, Or.inl rfl⟩

theorem isWellPosedSLBC_right_dirichlet {xl xr : ℝ} (q : ℝ → ℝ) {bcL : EndpointBC}
    (hαL : 0 ≤ bcL.robinCoeff) (valR : ℝ) : IsWellPosedSLBC xl xr q bcL (.dirichlet valR) :=
  ⟨hαL, le_rfl, Or.inr (Or.inl rfl)⟩

theorem isWellPosedSLBC_homogenize_iff (xl xr : ℝ) (q : ℝ → ℝ) (bcL bcR : EndpointBC) :
    IsWellPosedSLBC xl xr q bcL.homogenize bcR.homogenize ↔ IsWellPosedSLBC xl xr q bcL bcR := by
  simp [IsWellPosedSLBC]

private lemma sq_setIntegral_Ioo_le_bvp {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    (∫ r in Ioo a b, f r) ^ 2 ≤ (b - a) * ∫ r in Ioo a b, (f r) ^ 2 := by
  have hint_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
    exact memLp_const 1
  have h1 : ∫ r in Ioo a b, f r = ⟪hint_one.toLp _, hf.toLp f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hint_one.coeFn_toLp, hf.coeFn_toLp] with r h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_one]
  have hcs := abs_real_inner_le_norm (hint_one.toLp _) (hf.toLp f)
  rw [← h1] at hcs
  have hsq : (∫ r in Ioo a b, f r) ^ 2 ≤ ‖hint_one.toLp (fun _ ↦ 1)‖ ^ 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hn1 : ‖hint_one.toLp (fun _ ↦ (1 : ℝ))‖ ^ 2 = b - a := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ r in Ioo a b,
        (hint_one.toLp (fun _ ↦ (1 : ℝ)) r) * (hint_one.toLp (fun _ ↦ (1 : ℝ)) r) =
        ∫ _ in Ioo a b, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_one.coeFn_toLp] with r hr using by rw [hr, mul_one]
    have hi : (∫ r in Ioo a b,
        inner ℝ (hint_one.toLp (fun _ ↦ (1 : ℝ)) r) (hint_one.toLp (fun _ ↦ (1 : ℝ)) r)) =
        ∫ _ in Ioo a b, (1 : ℝ) := by
      simpa only [RCLike.inner_apply, conj_trivial] using hcongr
    rw [hi, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab, mul_one]
  have hn2 : ‖hf.toLp f‖ ^ 2 = ∫ r in Ioo a b, (f r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with r hr
    rw [RCLike.inner_apply, conj_trivial, hr, sq]
  rw [hn1, hn2] at hsq
  exact hsq

private lemma norm_value_sq_le_of_left_or_right_trace {xl xr : ℝ} (hlr : xl < xr)
    (v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    (‖W1p.value v‖ ^ 2 ≤
        2 * (xr - xl) * (leftTraceCLM hlr v) ^ 2 +
          2 * (xr - xl) ^ 2 * ‖W1p.gradient v‖ ^ 2) ∧
      (‖W1p.value v‖ ^ 2 ≤
        2 * (xr - xl) * (rightTraceCLM hlr v) ^ 2 +
          2 * (xr - xl) ^ 2 * ‖W1p.gradient v‖ ^ 2) := by
  set rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr v (projIcc xl xr hlr.le x)
  have hv_ae : (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] rep :=
    W1p.value_ae_eq_intervalRepresentativeL hlr v
  have hv_sq : ‖W1p.value v‖ ^ 2 = ∫ x in Ioo xl xr, (rep x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, sq]
  have hg_sq : ‖W1p.gradient v‖ ^ 2 = ∫ x in Ioo xl xr, (W1p.gradient v x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with x
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have hrep_cont : Continuous rep :=
    (W1p.intervalRepresentativeL hlr v).continuous.comp continuous_projIcc
  have hrep_int : IntegrableOn (fun x ↦ (rep x) ^ 2) (Ioo xl xr) volume :=
    (hrep_cont.continuousOn.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hptL : ∀ x ∈ Ioo xl xr,
      (rep x) ^ 2 ≤ 2 * (leftTraceCLM hlr v) ^ 2 + 2 * (xr - xl) * ‖W1p.gradient v‖ ^ 2 := by
    intro x hx
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr v
      ⟨xl, left_mem_Icc.2 hlr.le⟩ ⟨x, Ioo_subset_Icc_self hx⟩
    have hrep_x : rep x = W1p.intervalRepresentativeL hlr v ⟨x, Ioo_subset_Icc_self hx⟩ := by
      simp [rep, projIcc_of_mem hlr.le (Ioo_subset_Icc_self hx)]
    have hsub : Ioo xl x ⊆ Ioo xl xr := Ioo_subset_Ioo le_rfl hx.2.le
    have hcs := sq_setIntegral_Ioo_le_bvp hx.1.le
      ((Lp.memLp (W1p.gradient v)).mono_measure (Measure.restrict_mono hsub le_rfl))
    have hmono : ∫ r in Ioo xl x, (W1p.gradient v r) ^ 2 ≤
        ∫ r in Ioo xl xr, (W1p.gradient v r) ^ 2 :=
      setIntegral_mono_set (Lp.memLp (W1p.gradient v)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hi_eq : ∫ r in xl..x, W1p.gradient v r = ∫ r in Ioo xl x, W1p.gradient v r := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    rw [hi_eq] at hftc
    have hdiff_sq : (rep x - leftTraceCLM hlr v) ^ 2 ≤ (xr - xl) * ‖W1p.gradient v‖ ^ 2 := by
      rw [hrep_x, leftTraceCLM_apply, ← hftc]
      exact hcs.trans (mul_le_mul (by linarith [hx.2]) (hmono.trans_eq hg_sq.symm)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (sub_nonneg.2 hlr.le))
    nlinarith [sq_nonneg (rep x - 2 * leftTraceCLM hlr v)]
  have hptR : ∀ x ∈ Ioo xl xr,
      (rep x) ^ 2 ≤ 2 * (rightTraceCLM hlr v) ^ 2 + 2 * (xr - xl) * ‖W1p.gradient v‖ ^ 2 := by
    intro x hx
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr v
      ⟨x, Ioo_subset_Icc_self hx⟩ ⟨xr, right_mem_Icc.2 hlr.le⟩
    have hrep_x : rep x = W1p.intervalRepresentativeL hlr v ⟨x, Ioo_subset_Icc_self hx⟩ := by
      simp [rep, projIcc_of_mem hlr.le (Ioo_subset_Icc_self hx)]
    have hsub : Ioo x xr ⊆ Ioo xl xr := Ioo_subset_Ioo hx.1.le le_rfl
    have hcs := sq_setIntegral_Ioo_le_bvp hx.2.le
      ((Lp.memLp (W1p.gradient v)).mono_measure (Measure.restrict_mono hsub le_rfl))
    have hmono : ∫ r in Ioo x xr, (W1p.gradient v r) ^ 2 ≤
        ∫ r in Ioo xl xr, (W1p.gradient v r) ^ 2 :=
      setIntegral_mono_set (Lp.memLp (W1p.gradient v)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hi_eq : ∫ r in x..xr, W1p.gradient v r = ∫ r in Ioo x xr, W1p.gradient v r := by
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
    rw [hi_eq] at hftc
    have hdiff_sq : (rightTraceCLM hlr v - rep x) ^ 2 ≤ (xr - xl) * ‖W1p.gradient v‖ ^ 2 := by
      rw [hrep_x, rightTraceCLM_apply, ← hftc]
      exact hcs.trans (mul_le_mul (by linarith [hx.1]) (hmono.trans_eq hg_sq.symm)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (sub_nonneg.2 hlr.le))
    nlinarith [sq_nonneg (rep x - 2 * rightTraceCLM hlr v)]
  have hint_constL : IntegrableOn
      (fun _ : ℝ ↦ 2 * (leftTraceCLM hlr v) ^ 2 + 2 * (xr - xl) * ‖W1p.gradient v‖ ^ 2)
      (Ioo xl xr) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_constR : IntegrableOn
      (fun _ : ℝ ↦ 2 * (rightTraceCLM hlr v) ^ 2 + 2 * (xr - xl) * ‖W1p.gradient v‖ ^ 2)
      (Ioo xl xr) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  constructor
  · rw [hv_sq]
    have hmono := setIntegral_mono_on hrep_int hint_constL measurableSet_Ioo hptL
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlr.le] at hmono
    exact hmono.trans_eq (by ring)
  · rw [hv_sq]
    have hmono := setIntegral_mono_on hrep_int hint_constR measurableSet_Ioo hptR
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlr.le] at hmono
    exact hmono.trans_eq (by ring)

/-- Quantitative coercivity of `sturmLiouvilleBVPBilin` on `bvpTestSubmodule` under
`IsWellPosedSLBC`. -/
theorem exists_coercive_const_sturmLiouvilleBVPBilin {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    ∃ α_coer > 0, ∀ v ∈ bvpTestSubmodule hlr bcL bcR,
      α_coer * ‖v‖ ^ 2 ≤ sturmLiouvilleBVPBilin hlr bcL bcR hβ hq v v := by
  obtain ⟨hαL0, hαR0, hcase⟩ := hbc
  have hdiag : ∀ v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      β₀ * ‖W1p.gradient v‖ ^ 2 +
          bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 +
          bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 ≤
        sturmLiouvilleBVPBilin hlr bcL bcR hβ hq v v := by
    intro v
    have h1 := mul_norm_gradient_sq_le_sturmLiouvilleBilin hβ hq hβ_ge hq0 v
    rw [sturmLiouvilleBVPBilin_apply, bvpBoundaryBilin_apply]
    linarith
  have hnorm_sq : ∀ v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      ‖v‖ ^ 2 ≤ ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2 := by
    intro v
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hden_pos : 0 < 1 + 2 * (xr - xl) ^ 2 := by positivity
  rcases hcase with hD_L | hD_R | hαL_pos | hαR_pos | ⟨q₀, hq₀_pos, hq₀_ge⟩
  · refine ⟨β₀ / (1 + 2 * (xr - xl) ^ 2), by positivity, fun v hv ↦ ?_⟩
    have hv_val := (norm_value_sq_le_of_left_or_right_trace hlr v).1
    rw [hv.1 hD_L, zero_pow two_ne_zero, mul_zero, zero_add] at hv_val
    have hv_full : ‖v‖ ^ 2 ≤ (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2 := by
      linarith [hnorm_sq v, hv_val]
    have hbdy : 0 ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 +
        bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hv_full (div_nonneg hβ₀.le hden_pos.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith [hdiag v, hbdy, hmul]
  · refine ⟨β₀ / (1 + 2 * (xr - xl) ^ 2), by positivity, fun v hv ↦ ?_⟩
    have hv_val := (norm_value_sq_le_of_left_or_right_trace hlr v).2
    rw [hv.2 hD_R, zero_pow two_ne_zero, mul_zero, zero_add] at hv_val
    have hv_full : ‖v‖ ^ 2 ≤ (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2 := by
      linarith [hnorm_sq v, hv_val]
    have hbdy : 0 ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 +
        bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hv_full (div_nonneg hβ₀.le hden_pos.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith [hdiag v, hbdy, hmul]
  · set c₁ : ℝ := bcL.robinCoeff / (2 * (xr - xl))
    set c₂ : ℝ := β₀ / (1 + 2 * (xr - xl) ^ 2)
    set α_coer : ℝ := min c₁ c₂
    have hL_pos : 0 < xr - xl := sub_pos.2 hlr
    have hα_pos : 0 < α_coer := lt_min (by positivity) (by positivity)
    refine ⟨α_coer, hα_pos, fun v _ ↦ ?_⟩
    have hv_val := (norm_value_sq_le_of_left_or_right_trace hlr v).1
    have h1 : α_coer * (2 * (xr - xl)) ≤ bcL.robinCoeff :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h2 : α_coer * (1 + 2 * (xr - xl) ^ 2) ≤ β₀ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
        (div_mul_cancel₀ _ hden_pos.ne')
    have hv_full : ‖v‖ ^ 2 ≤ 2 * (xr - xl) * (leftTraceCLM hlr v) ^ 2 +
        (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2 := by linarith [hnorm_sq v, hv_val]
    have hmul : α_coer * ‖v‖ ^ 2 ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 +
        β₀ * ‖W1p.gradient v‖ ^ 2 := by
      calc α_coer * ‖v‖ ^ 2
          ≤ α_coer * (2 * (xr - xl) * (leftTraceCLM hlr v) ^ 2 +
              (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hv_full hα_pos.le
        _ = (α_coer * (2 * (xr - xl))) * (leftTraceCLM hlr v) ^ 2 +
              (α_coer * (1 + 2 * (xr - xl) ^ 2)) * ‖W1p.gradient v‖ ^ 2 := by ring
        _ ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 + β₀ * ‖W1p.gradient v‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hR0 : 0 ≤ bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 := by positivity
    linarith [hdiag v, hmul, hR0]
  · set c₁ : ℝ := bcR.robinCoeff / (2 * (xr - xl))
    set c₂ : ℝ := β₀ / (1 + 2 * (xr - xl) ^ 2)
    set α_coer : ℝ := min c₁ c₂
    have hL_pos : 0 < xr - xl := sub_pos.2 hlr
    have hα_pos : 0 < α_coer := lt_min (by positivity) (by positivity)
    refine ⟨α_coer, hα_pos, fun v _ ↦ ?_⟩
    have hv_val := (norm_value_sq_le_of_left_or_right_trace hlr v).2
    have h1 : α_coer * (2 * (xr - xl)) ≤ bcR.robinCoeff :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h2 : α_coer * (1 + 2 * (xr - xl) ^ 2) ≤ β₀ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le).trans_eq
        (div_mul_cancel₀ _ hden_pos.ne')
    have hv_full : ‖v‖ ^ 2 ≤ 2 * (xr - xl) * (rightTraceCLM hlr v) ^ 2 +
        (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2 := by linarith [hnorm_sq v, hv_val]
    have hmul : α_coer * ‖v‖ ^ 2 ≤ bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 +
        β₀ * ‖W1p.gradient v‖ ^ 2 := by
      calc α_coer * ‖v‖ ^ 2
          ≤ α_coer * (2 * (xr - xl) * (rightTraceCLM hlr v) ^ 2 +
              (1 + 2 * (xr - xl) ^ 2) * ‖W1p.gradient v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hv_full hα_pos.le
        _ = (α_coer * (2 * (xr - xl))) * (rightTraceCLM hlr v) ^ 2 +
              (α_coer * (1 + 2 * (xr - xl) ^ 2)) * ‖W1p.gradient v‖ ^ 2 := by ring
        _ ≤ bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 + β₀ * ‖W1p.gradient v‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hL0 : 0 ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 := by positivity
    linarith [hdiag v, hmul, hL0]
  · refine ⟨min β₀ q₀, lt_min hβ₀ hq₀_pos, fun v _ ↦ ?_⟩
    have hbil_ge : β₀ * ‖W1p.gradient v‖ ^ 2 + q₀ * ‖W1p.value v‖ ^ 2 ≤
        sturmLiouvilleBilin hβ hq v v := by
      have hsq_g : ‖W1p.gradient v‖ ^ 2 = ∫ x in Ioo xl xr, (W1p.gradient v x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards with x
        simp only [RCLike.inner_apply, conj_trivial, sq]
      have hsq_v : ‖W1p.value v‖ ^ 2 = ∫ x in Ioo xl xr, (W1p.value v x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards with x
        simp only [RCLike.inner_apply, conj_trivial, sq]
      have hg_int : IntegrableOn (fun x ↦ β₀ * (W1p.gradient v x) ^ 2) (Ioo xl xr) volume :=
        ((Lp.memLp (W1p.gradient v)).integrable_sq).const_mul β₀
      have hv_int : IntegrableOn (fun x ↦ q₀ * (W1p.value v x) ^ 2) (Ioo xl xr) volume :=
        ((Lp.memLp (W1p.value v)).integrable_sq).const_mul q₀
      have hsum_int : IntegrableOn (fun x ↦
          β x * (W1p.gradient v x * W1p.gradient v x) +
            q x * (W1p.value v x * W1p.value v x)) (Ioo xl xr) volume :=
        (integrable_mul_l2_top_bvp hβ (W1p.gradient v) (W1p.gradient v)).add
          (integrable_mul_l2_top_bvp hq (W1p.value v) (W1p.value v))
      have hmono := setIntegral_mono_on (hg_int.add hv_int) hsum_int measurableSet_Ioo
        fun x hx ↦ by
          have hg1 := mul_le_mul_of_nonneg_right (hβ_ge x hx) (sq_nonneg (W1p.gradient v x))
          have hq1 := mul_le_mul_of_nonneg_right (hq₀_ge x hx) (sq_nonneg (W1p.value v x))
          simpa [sq] using add_le_add hg1 hq1
      have hadd : (∫ x in Ioo xl xr, ((fun x ↦ β₀ * (W1p.gradient v x) ^ 2) +
          fun x ↦ q₀ * (W1p.value v x) ^ 2) x) =
          β₀ * ‖W1p.gradient v‖ ^ 2 + q₀ * ‖W1p.value v‖ ^ 2 := by
        rw [Pi.add_def, integral_add hg_int hv_int, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, ← hsq_g, ← hsq_v]
      rw [← sturmLiouvilleBilin_apply hβ hq] at hmono
      linarith [hadd, hmono]
    have hmul : min β₀ q₀ * ‖v‖ ^ 2 ≤
        β₀ * ‖W1p.gradient v‖ ^ 2 + q₀ * ‖W1p.value v‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hnorm_sq v) (lt_min hβ₀ hq₀_pos).le
      have h2 : min β₀ q₀ * ‖W1p.value v‖ ^ 2 ≤ q₀ * ‖W1p.value v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h3 : min β₀ q₀ * ‖W1p.gradient v‖ ^ 2 ≤ β₀ * ‖W1p.gradient v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      linarith
    have hbdy : 0 ≤ bcL.robinCoeff * (leftTraceCLM hlr v) ^ 2 +
        bcR.robinCoeff * (rightTraceCLM hlr v) ^ 2 := by positivity
    rw [sturmLiouvilleBVPBilin_apply, bvpBoundaryBilin_apply]
    linarith

/-- **Coercivity of `sturmLiouvilleBVPBilinTest`** on `bvpTestSubmodule` under `IsWellPosedSLBC`. -/
theorem isCoercive_sturmLiouvilleBVPBilinTest {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    IsCoercive (sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq) := by
  obtain ⟨α_coer, hα, hcoer⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ hβ₀ hβ_ge hq hq0 hbc
  refine ⟨α_coer, hα, fun v ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact hcoer v.1 v.2

/-- Two-sided norm equivalence between `sturmLiouvilleBVPEnergyNorm` and the `H¹` norm on
`bvpTestSubmodule`. -/
theorem sturmLiouvilleBVPEnergyNorm_equiv_of_mem_test {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ w ∈ bvpTestSubmodule hlr bcL bcR,
      c_lo * ‖w‖ ≤ sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w ∧
        sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w ≤ c_hi * ‖w‖ := by
  obtain ⟨α_coer, hα, hcoer⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ hβ₀ hβ_ge hq hq0 hbc
  set M_bvp : ℝ :=
    ‖sturmLiouvilleBVPBilin hlr bcL bcR hβ hq‖ + 1
  have hM_pos : 0 < M_bvp := by positivity
  refine ⟨Real.sqrt α_coer, Real.sqrt_pos.2 hα, Real.sqrt M_bvp, Real.sqrt_pos.2 hM_pos,
    fun w hw ↦ ?_⟩
  have hβ0 : ∀ x ∈ Ioo xl xr, 0 ≤ β x := fun x hx ↦ hβ₀.le.trans (hβ_ge x hx)
  have hsq_eq := sturmLiouvilleBVPEnergyNorm_sq_eq hlr bcL bcR hβ hq hβ0 hq0 hbc.1 hbc.2.1 w
  constructor
  · have h1 : (Real.sqrt α_coer * ‖w‖) ^ 2 ≤ sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le, hsq_eq]
      exact hcoer w hw
    exact le_of_sq_le_sq h1 (sturmLiouvilleBVPEnergyNorm_nonneg hlr bcL bcR β q w)
  · have hbdd : sturmLiouvilleBVPBilin hlr bcL bcR hβ hq w w ≤ M_bvp * ‖w‖ ^ 2 := by
      have h0 : |sturmLiouvilleBVPBilin hlr bcL bcR hβ hq w w| ≤
          ‖sturmLiouvilleBVPBilin hlr bcL bcR hβ hq‖ * ‖w‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm₂ (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq) w w
      have h1 := (le_abs_self _).trans h0
      have h2 : ‖sturmLiouvilleBVPBilin hlr bcL bcR hβ hq‖ * ‖w‖ * ‖w‖ ≤ M_bvp * ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg ‖w‖]
      exact h1.trans h2
    have h2 : sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q w ^ 2 ≤ (Real.sqrt M_bvp * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le, hsq_eq]
      exact hbdd
    exact le_of_sq_le_sq h2 (by positivity)

/-- Affine Dirichlet boundary lift `u_D ∈ H¹(x_l, x_r)` attaining `bcL.dirichletVal` at `x_l` and
`bcR.dirichletVal` at `x_r`. -/
def bvpDirichletLift {xl xr : ℝ} (bcL bcR : EndpointBC) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  W1p.intervalLiftL (p := 2) xl xr (bcL.dirichletVal, bcR.dirichletVal)

theorem leftTraceCLM_bvpDirichletLift {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    leftTraceCLM hlr (bvpDirichletLift bcL bcR) = bcL.dirichletVal := by
  rw [leftTraceCLM_apply, bvpDirichletLift, W1p.intervalRepresentativeL_intervalLiftL hlr]
  simp

theorem rightTraceCLM_bvpDirichletLift {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC) :
    rightTraceCLM hlr (bvpDirichletLift bcL bcR) = bcR.dirichletVal := by
  rw [rightTraceCLM_apply, bvpDirichletLift, W1p.intervalRepresentativeL_intervalLiftL hlr]
  have hne : xr - xl ≠ 0 := (sub_pos.2 hlr).ne'
  field_simp [hne]
  ring

/-- Weak solution predicate for the 1D Sturm–Liouville BVP `-(β u')' + q u = f` with general linear
boundary conditions `bcL, bcR` (Dirichlet, Neumann, or Robin) at `x_l` and `x_r`
(Sections 1–2, lines 134–171). -/
def IsSturmLiouvilleBVPWeakSol {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (β q f : ℝ → ℝ) (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) : Prop :=
  (bcL.isDirichlet = true → leftTraceCLM hlr u = bcL.dirichletVal) ∧
    (bcR.isDirichlet = true → rightTraceCLM hlr u = bcR.dirichletVal) ∧
    ∀ v ∈ bvpTestSubmodule hlr bcL bcR,
      (∫ x in Ioo xl xr,
        (β x * (W1p.gradient u x * W1p.gradient v x) +
          q x * (W1p.value u x * W1p.value v x))) +
        (bcL.robinCoeff * (leftTraceCLM hlr u * leftTraceCLM hlr v) +
          bcR.robinCoeff * (rightTraceCLM hlr u * rightTraceCLM hlr v)) =
      (∫ x in Ioo xl xr, f x * W1p.value v x) +
        (bcL.robinRhs * leftTraceCLM hlr v + bcR.robinRhs * rightTraceCLM hlr v)

theorem isSturmLiouvilleBVPWeakSol_def {xl xr : ℝ} (hlr : xl < xr) (bcL bcR : EndpointBC)
    (β q f : ℝ → ℝ) (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u =
      ((bcL.isDirichlet = true → leftTraceCLM hlr u = bcL.dirichletVal) ∧
        (bcR.isDirichlet = true → rightTraceCLM hlr u = bcR.dirichletVal) ∧
        ∀ v ∈ bvpTestSubmodule hlr bcL bcR,
          (∫ x in Ioo xl xr,
            (β x * (W1p.gradient u x * W1p.gradient v x) +
              q x * (W1p.value u x * W1p.value v x))) +
            (bcL.robinCoeff * (leftTraceCLM hlr u * leftTraceCLM hlr v) +
              bcR.robinCoeff * (rightTraceCLM hlr u * rightTraceCLM hlr v)) =
          (∫ x in Ioo xl xr, f x * W1p.value v x) +
            (bcL.robinRhs * leftTraceCLM hlr v + bcR.robinRhs * rightTraceCLM hlr v)) := by
  rfl

/-- Specialization check: for homogeneous Dirichlet boundary conditions at both endpoints,
`IsSturmLiouvilleBVPWeakSol` coincides with `IsSturmLiouvilleWeakSol`. -/
theorem isSturmLiouvilleBVPWeakSol_homogeneous_dirichlet_iff {xl xr : ℝ} (hlr : xl < xr)
    {β q f : ℝ → ℝ} {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2} :
    IsSturmLiouvilleBVPWeakSol hlr (.dirichlet 0) (.dirichlet 0) β q f u ↔
      IsSturmLiouvilleWeakSol xl xr β q f u := by
  have hbvp : bvpTestSubmodule hlr (.dirichlet 0) (.dirichlet 0) =
      (w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2).toSubmodule :=
    bvpTestSubmodule_eq_w1p0_of_dirichlet hlr rfl rfl
  constructor
  · intro ⟨hL, hR, hvar⟩
    rw [isSturmLiouvilleWeakSol_iff]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hlr,
        W1p.intervalTraceL_apply]
      exact Prod.ext (hL rfl) (hR rfl)
    · have hv_mem : v ∈ bvpTestSubmodule hlr (.dirichlet 0) (.dirichlet 0) := by
        rw [hbvp]; exact hv
      simpa [EndpointBC.robinCoeff, EndpointBC.robinRhs] using hvar v hv_mem
  · intro hu
    rw [isSturmLiouvilleWeakSol_iff] at hu
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hu.1
    rw [W1p.intervalTraceL_apply] at htr
    refine ⟨fun _ ↦ congrArg Prod.fst htr, fun _ ↦ congrArg Prod.snd htr, fun v hv ↦ ?_⟩
    rw [hbvp] at hv
    simpa [EndpointBC.robinCoeff, EndpointBC.robinRhs] using hu.2 v hv

private lemma sturmLiouvilleBVPLoadTest_sub_lift_apply {xl xr : ℝ} (hlr : xl < xr)
    (bcL bcR : EndpointBC) {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    (u₀ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) (v : bvpTestSubmodule hlr bcL bcR) :
    (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
        (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u₀).comp
          (bvpTestSubmodule hlr bcL bcR).subtypeL) v =
      sturmLiouvilleBVPLoad hlr bcL bcR hf v.1 -
        sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u₀ v.1 := by
  rw [sub_apply _ _ v, sturmLiouvilleBVPLoadTest_apply]
  rfl

/-- Characterization of `IsSturmLiouvilleBVPWeakSol` in terms of `bvpDirichletLift`,
`sturmLiouvilleBVPBilinTest`, and `sturmLiouvilleBVPLoadTest`. -/
theorem isSturmLiouvilleBVPWeakSol_iff_bilinTest {xl xr : ℝ} (hlr : xl < xr)
    (bcL bcR : EndpointBC) {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2} :
    IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u ↔
      ∃ hu : u - bvpDirichletLift bcL bcR ∈ bvpTestSubmodule hlr bcL bcR,
        ∀ v : bvpTestSubmodule hlr bcL bcR,
          sturmLiouvilleBVPBilinTest hlr bcL bcR hβ hq ⟨u - bvpDirichletLift bcL bcR, hu⟩ v =
            ((sturmLiouvilleBVPLoadTest hlr bcL bcR hf) -
              ((sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (bvpDirichletLift bcL bcR)).comp
                (bvpTestSubmodule hlr bcL bcR).subtypeL)) v := by
  constructor
  · intro ⟨hL, hR, hvar⟩
    have hmem : u - bvpDirichletLift bcL bcR ∈ bvpTestSubmodule hlr bcL bcR := by
      refine ⟨fun hL' ↦ ?_, fun hR' ↦ ?_⟩
      · rw [map_sub, leftTraceCLM_bvpDirichletLift hlr, hL hL', sub_self]
      · rw [map_sub, rightTraceCLM_bvpDirichletLift hlr, hR hR', sub_self]
    refine ⟨hmem, fun v ↦ ?_⟩
    rw [sturmLiouvilleBVPBilinTest_apply,
      sturmLiouvilleBVPLoadTest_sub_lift_apply hlr bcL bcR hβ hq hf (bvpDirichletLift bcL bcR) v]
    have hadd := congrArg (fun (L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ) ↦ L v.1)
      (map_add (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq)
        (u - bvpDirichletLift bcL bcR) (bvpDirichletLift bcL bcR))
    rw [sub_add_cancel, add_apply] at hadd
    have hcongr : sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u v.1 =
        sturmLiouvilleBVPLoad hlr bcL bcR hf v.1 := by
      rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
        sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply]
      exact hvar v.1 v.2
    linarith [hadd, hcongr]
  · intro ⟨hu, hvar⟩
    have hL : bcL.isDirichlet = true → leftTraceCLM hlr u = bcL.dirichletVal := fun hL' ↦ by
      have h0 := hu.1 hL'
      rw [map_sub, leftTraceCLM_bvpDirichletLift hlr, sub_eq_zero] at h0
      exact h0
    have hR : bcR.isDirichlet = true → rightTraceCLM hlr u = bcR.dirichletVal := fun hR' ↦ by
      have h0 := hu.2 hR'
      rw [map_sub, rightTraceCLM_bvpDirichletLift hlr, sub_eq_zero] at h0
      exact h0
    refine ⟨hL, hR, fun v hv ↦ ?_⟩
    have hve := hvar ⟨v, hv⟩
    rw [sturmLiouvilleBVPBilinTest_apply, sturmLiouvilleBVPLoadTest_sub_lift_apply hlr bcL bcR hβ
      hq hf (bvpDirichletLift bcL bcR) ⟨v, hv⟩] at hve
    have hadd := congrArg (fun (L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ) ↦ L v)
      (map_add (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq)
        (u - bvpDirichletLift bcL bcR) (bvpDirichletLift bcL bcR))
    rw [sub_add_cancel, add_apply] at hadd
    have hu_eq : sturmLiouvilleBVPBilin hlr bcL bcR hβ hq u v =
        sturmLiouvilleBVPLoad hlr bcL bcR hf v := by
      linarith [hadd, hve]
    rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
      sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply] at hu_eq
    exact hu_eq

/-- **Lax–Milgram existence and uniqueness** for the Sturm–Liouville BVP under general well-posed
linear boundary conditions (Dirichlet, Neumann, Robin, mixed, inhomogeneous). -/
theorem existsUnique_isSturmLiouvilleBVPWeakSol {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr))) :
    ∃! u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u := by
  have : CompleteSpace (bvpTestSubmodule hlr bcL bcR) :=
    completeSpace_bvpTestSubmodule hlr bcL bcR
  have hcoer := isCoercive_sturmLiouvilleBVPBilinTest hlr hβ hβ₀ hβ_ge hq hq0 hbc
  set L_shift : StrongDual ℝ (bvpTestSubmodule hlr bcL bcR) :=
    sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ hq (bvpDirichletLift bcL bcR)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL
  obtain ⟨u₀, hu₀, huniq⟩ := hcoer.existsUnique_forall_eq L_shift
  refine ⟨bvpDirichletLift bcL bcR + u₀.1, ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [isSturmLiouvilleBVPWeakSol_iff_bilinTest hlr bcL bcR hβ hq hf]
    refine ⟨by simp [add_sub_cancel_left], fun v ↦ ?_⟩
    have hv := hu₀ v
    dsimp only [L_shift] at hv
    simpa [add_sub_cancel_left] using hv
  · dsimp only at hu
    rw [isSturmLiouvilleBVPWeakSol_iff_bilinTest hlr bcL bcR hβ hq hf] at hu
    obtain ⟨hmem, hvar⟩ := hu
    have heq := huniq ⟨u - bvpDirichletLift bcL bcR, hmem⟩ hvar
    have hval : u - bvpDirichletLift bcL bcR = u₀.1 := congrArg Subtype.val heq
    rw [← sub_add_cancel u (bvpDirichletLift bcL bcR), hval, add_comm]

/-- A priori `H¹` stability bound for homogeneous linear BCs (`bcL.homogenize`, `bcR.homogenize`).
-/
theorem norm_le_of_isSturmLiouvilleBVPWeakSol_homogenize {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    ∃ C_stab > 0, ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleBVPWeakSol hlr bcL.homogenize bcR.homogenize β q g z →
      ‖z‖ ≤ C_stab * ‖hg.toLp g‖ := by
  obtain ⟨α_coer, hα, hcoer⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ hβ₀ hβ_ge hq hq0
      ((isWellPosedSLBC_homogenize_iff xl xr q bcL bcR).2 hbc)
  refine ⟨α_coer⁻¹, inv_pos.2 hα, fun g hg z hz ↦ ?_⟩
  have hmem : z ∈ bvpTestSubmodule hlr bcL.homogenize bcR.homogenize :=
    ⟨fun h ↦ (hz.1 h).trans (by simp), fun h ↦ (hz.2.1 h).trans (by simp)⟩
  have hbil : sturmLiouvilleBVPBilin hlr bcL.homogenize bcR.homogenize hβ hq z z =
      ∫ x in Ioo xl xr, g x * W1p.value z x := by
    have h0 := hz.2.2 z hmem
    rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply]
    simpa [EndpointBC.robinRhs_homogenize] using h0
  have hrhs : ∫ x in Ioo xl xr, g x * W1p.value z x = ⟪hg.toLp g, W1p.value z⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hcs : ∫ x in Ioo xl xr, g x * W1p.value z x ≤ ‖hg.toLp g‖ * ‖z‖ := by
    rw [hrhs]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le z) (norm_nonneg _)))
  have hle : α_coer * ‖z‖ ^ 2 ≤ ‖hg.toLp g‖ * ‖z‖ :=
    (hcoer z hmem).trans (hbil.symm ▸ hcs)
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0]; positivity
  · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    have hmul : α_coer * ‖z‖ ≤ ‖hg.toLp g‖ := by
      nlinarith
    calc
      ‖z‖ = α_coer⁻¹ * (α_coer * ‖z‖) := by field_simp [hα.ne']
      _ ≤ α_coer⁻¹ * ‖hg.toLp g‖ := mul_le_mul_of_nonneg_left hmul (by positivity)

private theorem hasWeakLineDerivOn_flux_of_isSturmLiouvilleBVPWeakSol {xl xr : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q f : ℝ → ℝ}
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u) :
    HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (fun x ↦ β x * W1p.gradient u x) (fun x ↦ q x * W1p.value u x - f x) 1 := by
  let Ω : Opens ℝ := ⟨Ioo xl xr, isOpen_Ioo⟩
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hflux_lp : MemLp (fun x ↦ β x * W1p.gradient u x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hβ (Lp.memLp (W1p.gradient u))
  have hqu_lp : MemLp (fun x ↦ q x * W1p.value u x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hq (Lp.memLp (W1p.value u))
  have hflux_int : IntegrableOn (fun x ↦ β x * W1p.gradient u x) (Ioo xl xr) volume :=
    hflux_lp.integrable one_le_two
  have hrhs_int : IntegrableOn (fun x ↦ q x * W1p.value u x - f x) (Ioo xl xr) volume :=
    (hqu_lp.sub hf).integrable one_le_two
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hflux_int.locallyIntegrableOn, hrhs_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  let v := W1p.ofTestFunctionₗ volume Ω 2 φ
  have hv_w1p0 : v ∈ w1p0Submodule volume Ω 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have hv_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hv_w1p0
  rw [W1p.intervalTraceL_apply] at hv_tr
  have hv_L : leftTraceCLM hlr v = 0 := congrArg Prod.fst hv_tr
  have hv_R : rightTraceCLM hlr v = 0 := congrArg Prod.snd hv_tr
  have hweak_eq := hu.2.2 v (w1p0Submodule_le_bvpTestSubmodule hlr bcL bcR hv_w1p0)
  rw [hv_L, hv_R] at hweak_eq
  simp only [mul_zero, add_zero] at hweak_eq
  have hv_val : (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] φ :=
    W1p.value_ofTestFunctionₗ_ae φ
  have hv_grad : (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    rw [W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left (𝕜 := ℝ) (f := (φ : ℝ → ℝ)) (x := x) (y := (1 : ℝ))]
    simp [RCLike.inner_apply]
  have eL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (β x * W1p.gradient u x) =
      ∫ x in Ioo xl xr, β x * (W1p.gradient u x * W1p.gradient v x) := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with x hx using by simp only [smul_eq_mul, hx]; ring
  have eR : ∫ x, (φ : ℝ → ℝ) x • (q x * W1p.value u x - f x) =
      (∫ x in Ioo xl xr, q x * (W1p.value u x * W1p.value v x)) -
        ∫ x in Ioo xl xr, f x * W1p.value v x := by
    rw [← setIntegral_smul_eq_integral_smul]
    have hq_int := integrable_mul_l2_top_bvp hq (W1p.value u) (W1p.value v)
    have hf_int : IntegrableOn (fun x ↦ f x * W1p.value v x) (Ioo xl xr) volume := by
      refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (W1p.value v)).congr ?_
      filter_upwards [hf.coeFn_toLp] with x hx using by
        simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    rw [← integral_sub hq_int hf_int]
    refine integral_congr_ae ?_
    filter_upwards [hv_val] with x hx using by simp only [smul_eq_mul, hx]; ring
  rw [eL, eR]
  have hsplit := integral_add
    (integrable_mul_l2_top_bvp hβ (W1p.gradient u) (W1p.gradient v))
    (integrable_mul_l2_top_bvp hq (W1p.value u) (W1p.value v))
  linarith [hweak_eq, hsplit]

/-- **Solved second-derivative ODE identity** almost everywhere on `(xl, xr)` for an `H³(xl, xr)`
weak solution of the Sturm–Liouville BVP with general linear boundary conditions. -/
theorem h3Deriv2Rep_ae_eq_of_isSturmLiouvilleBVPWeakSol {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q f : ℝ → ℝ}
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hβ : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.firstOrder 2 u)) :
    ∀ᵐ x ∂volume.restrict (Ioo xl xr),
      h3Deriv2Rep hlr u x =
        -(deriv β x / β x) * h3Deriv1Rep hlr u x +
          (q x / β x) * h3Rep hlr u x - f x / β x := by
  have hfo : Wkp.firstOrder 2 u = Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
    rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]
  set u₂ : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2 := Wkp.lowerOrder 2 u
  have hu₂ : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.lowerOrder 1 u₂) := by
    rwa [← hfo]
  have hdβ_cont : ContinuousOn (deriv β) (Ioo xl xr) :=
    hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hw_β : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ β (deriv β) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hβ_cd.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hdβ_cont.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hβ_cd x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt
        one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hu''_lp : MemLp (fun x ↦ Wkp.iteratedGradient 1 u₂ x 1) 2 (volume.restrict (Ioo xl xr)) :=
    (Lp.memLp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Ioo xl xr))
      (Wkp.iteratedGradient 1 u₂))).ae_eq
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
        (μ := volume.restrict (Ioo xl xr)) (p := 2) (Wkp.iteratedGradient 1 u₂))
  have hw_prod : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (fun x ↦ β x * W1p.gradient (Wkp.lowerOrder 1 u₂) x)
      (fun x ↦ deriv β x * W1p.gradient (Wkp.lowerOrder 1 u₂) x +
        β x * Wkp.iteratedGradient 1 u₂ x 1) 1 := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hw_β.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
        ENNReal.inv_two_add_inv_two.le (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u₂)
        (fun K hK hKΩ ↦ (hβ_cd.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact
          hK hK.isClosed.measurableSet subset_rfl 2)
        (fun K hK hKΩ ↦ (hdβ_cont.mono hKΩ).memLp_restrict_of_subset_isCompact
          hK hK.isClosed.measurableSet subset_rfl 2)
        (fun _ _ hKΩ ↦ (Lp.memLp (W1p.gradient (Wkp.lowerOrder 1 u₂))).mono_measure
          (Measure.restrict_mono hKΩ le_rfl))
        (fun _ _ hKΩ ↦ hu''_lp.mono_measure (Measure.restrict_mono hKΩ le_rfl))
  have hode := hw_prod.ae_eq
    (hasWeakLineDerivOn_flux_of_isSturmLiouvilleBVPWeakSol hlr hβ hq hf hu₂)
  have hu0 : (Wkp.value 2 u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] h3Rep hlr u := by
    dsimp [u₂]; rw [← Wkp.value_succ 2 u]; exact value_ae_eq_h3Rep hlr u
  have hu1 : (W1p.gradient (Wkp.lowerOrder 1 u₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      h3Deriv1Rep hlr u := by
    dsimp [u₂]; rw [← hfo]; exact gradient_firstOrder_ae_eq_h3Deriv1Rep hlr u
  have hu2 := (value_wkpThreeSecondDerivW1p_ae u).symm.trans
    (value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep hlr u)
  rw [Wkp.value_lowerOrder_one] at hode
  filter_upwards [hode, hu0, hu1, hu2, ae_restrict_mem measurableSet_Ioo]
    with x hx h0 h1 h2 hxI
  have hβ_ne : β x ≠ 0 := (hβ₀.trans_le (hβ_ge x hxI)).ne'
  rw [h0, h1, h2] at hx
  field_simp [hβ_ne]
  linarith

/-- **One-dimensional `H²` elliptic regularity** for homogeneous general linear BCs
(`bcL.homogenize`, `bcR.homogenize`) with a uniform constant `C_reg > 0`. -/
theorem exists_wkp_two_of_isSturmLiouvilleBVPWeakSol {xl xr β₀ : ℝ}
    (hlr : xl < xr) {bcL bcR : EndpointBC} {β q : ℝ → ℝ}
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    ∃ C_reg > 0, ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo xl xr)))
      (z : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      IsSturmLiouvilleBVPWeakSol hlr bcL.homogenize bcR.homogenize β q g z →
      ∃ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z = z ∧ ‖Z‖ ≤ C_reg * ‖hg.toLp g‖ := by
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨Md, hMd0, hMd⟩ := exists_abs_deriv_le_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  obtain ⟨B, hB_ae⟩ := hB
  have hB_low : W1p.value (Wkp.lowerOrder 1 B) =ᵐ[volume.restrict (Ioo xl xr)] β := by
    rwa [Wkp.value_lowerOrder_one]
  have hdβ_eq := eqOn_deriv_wkp_two_of_contDiffOn hlr hβ_cd hB_ae
  have hB_grad : (W1p.gradient (Wkp.lowerOrder 1 B) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      deriv β := by
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr B,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI using hx.trans (hdβ_eq hxI).symm
  obtain ⟨C₁, hC₁, hstab⟩ := norm_le_of_isSturmLiouvilleBVPWeakSol_homogenize
    hlr hβ_inf hβ₀ hβ_ge hq hq0 hbc
  set Mq : ℝ := ‖hq.toLp q‖
  have hMq0 : 0 ≤ Mq := norm_nonneg _
  set C_reg : ℝ := C₁ + β₀⁻¹ * (1 + (Mq + Md) * C₁)
  refine ⟨C_reg, by positivity, fun g hg z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ C₁ * ‖hg.toLp g‖ := hstab g hg z hz
  have hflux_lp : MemLp (fun x ↦ β x * W1p.gradient z x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hβ_inf (Lp.memLp (W1p.gradient z))
  have hqu_lp : MemLp (fun x ↦ q x * W1p.value z x) 2 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hq (Lp.memLp (W1p.value z))
  obtain ⟨W_flux, hWf_val, hWf_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hflux_lp (hqu_lp.sub hg)
    (hasWeakLineDerivOn_flux_of_isSturmLiouvilleBVPWeakSol hlr hβ_inf hq hg hz)
  obtain ⟨W_z', hWz'_val, hWz'_grad⟩ := exists_w1p_div_of_le hlr hβ₀ hWf_val hB_low hβ_ge
  have hval_eq : W1p.value W_z' = W1p.gradient z := by
    apply Lp.ext
    filter_upwards [hWz'_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, mul_div_cancel_left₀ _ (hβ₀.trans_le (hβ_ge x hxI)).ne']
  let D : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo xl xr)) :=
    (innerSL ℝ (E := ℝ)).compLpL 2 (volume.restrict (Ioo xl xr)) (W1p.gradient W_z')
  have hF₂ : HasWeakFDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (Wkp.iteratedGradient 0 (z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1)) D := by
    rw [Wkp.iteratedGradient_zero (z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 1), ← hval_eq]
    refine (W1p.hasWeakFDerivOn W_z').congr_ae_deriv ?_
    change (fun x ↦ (innerSL ℝ (E := ℝ)) (W1p.gradient W_z' x)) =ᵐ[
        volume.restrict (Ioo xl xr)] D
    exact ((innerSL ℝ (E := ℝ)).coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
      (W1p.gradient W_z')).symm
  let Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2 := Wkp.mk 0 z D hF₂
  have hD_norm : ‖D‖ ≤ ‖W1p.gradient W_z'‖ := by
    have hinner : ‖(innerSL ℝ (E := ℝ))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul, innerSL_apply_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo xl xr))
          (L := innerSL ℝ (E := ℝ))).trans hinner) (norm_nonneg _)).trans_eq (one_mul _)
  have hWz'_norm : ‖W1p.gradient W_z'‖ ≤ β₀⁻¹ * (1 + (Mq + Md) * C₁) * ‖hg.toLp g‖ := by
    let G₀ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (hg.toLp g)).norm.toLp _
    let H₁ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value z)).norm.toLp _
    let H₂ : Lp ℝ 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.gradient z)).norm.toLp _
    have hG₀_n : ‖G₀‖ = ‖hg.toLp g‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hH₁_n : ‖H₁‖ = ‖W1p.value z‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hH₂_n : ‖H₂‖ = ‖W1p.gradient z‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    let Bnd : Lp ℝ 2 (volume.restrict (Ioo xl xr)) :=
      β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁ + (β₀⁻¹ * Md) • H₂
    have hae_le : ∀ᵐ x ∂volume.restrict (Ioo xl xr), ‖W1p.gradient W_z' x‖ ≤ ‖Bnd x‖ := by
      have hq_ae : ∀ᵐ x ∂volume.restrict (Ioo xl xr), ‖q x‖ ≤ ‖hq.toLp q‖ := by
        filter_upwards [hq.coeFn_toLp, Lp.ae_norm_le_norm_top (hq.toLp q)] with x hx hle
        rwa [← hx]
      filter_upwards [hWz'_grad, hWf_grad, hB_grad, hg.coeFn_toLp, hq_ae,
        (Lp.memLp (hg.toLp g)).norm.coeFn_toLp, (Lp.memLp (W1p.value z)).norm.coeFn_toLp,
        (Lp.memLp (W1p.gradient z)).norm.coeFn_toLp,
        Lp.coeFn_add (β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) ((β₀⁻¹ * Md) • H₂),
        Lp.coeFn_add (β₀⁻¹ • G₀) ((β₀⁻¹ * Mq) • H₁),
        Lp.coeFn_smul β₀⁻¹ G₀, Lp.coeFn_smul (β₀⁻¹ * Mq) H₁, Lp.coeFn_smul (β₀⁻¹ * Md) H₂,
        ae_restrict_mem measurableSet_Ioo] with
        x h1 h2 h3 hg_ae hq_ae cG cH1 cH2 ca1 ca2 cs0 cs1 cs2 hxI
      have hβ_pos : 0 < β x := hβ₀.trans_le (hβ_ge x hxI)
      have hsimp : W1p.gradient W_z' x =
          (q x * W1p.value z x - g x - deriv β x * W1p.gradient z x) / β x := by
        rw [h1, h2, Pi.sub_apply, h3]; field_simp [hβ_pos.ne']
      have hq_abs : |q x| ≤ Mq := by rwa [← Real.norm_eq_abs]
      have hnum : |q x * W1p.value z x - g x - deriv β x * W1p.gradient z x| ≤
          |g x| + Mq * |W1p.value z x| + Md * |W1p.gradient z x| := by
        have hq_mul : |q x * W1p.value z x| ≤ Mq * |W1p.value z x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq_abs (abs_nonneg _)
        have hd_mul : |deriv β x * W1p.gradient z x| ≤ Md * |W1p.gradient z x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMd x hxI) (abs_nonneg _)
        have ht1 := abs_sub (q x * W1p.value z x - g x) (deriv β x * W1p.gradient z x)
        have ht2 := abs_sub (q x * W1p.value z x) (g x)
        linarith
      have hdiv : ‖W1p.gradient W_z' x‖ ≤
          β₀⁻¹ * |g x| + (β₀⁻¹ * Mq) * |W1p.value z x| + (β₀⁻¹ * Md) * |W1p.gradient z x| := by
        rw [hsimp, Real.norm_eq_abs, abs_div, abs_of_pos hβ_pos]
        exact (div_le_div₀ (by positivity) hnum hβ₀ (hβ_ge x hxI)).trans_eq (by ring)
      have hBnd_eq : Bnd x =
          β₀⁻¹ * |g x| + (β₀⁻¹ * Mq) * |W1p.value z x| + (β₀⁻¹ * Md) * |W1p.gradient z x| := by
        change ((β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) + (β₀⁻¹ * Md) • H₂) x = _
        rw [ca1, Pi.add_apply, ca2, Pi.add_apply, cs0, cs1, cs2, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, cG, cH1, cH2, hg_ae,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hBnd_nn : 0 ≤ Bnd x := by rw [hBnd_eq]; positivity
      rw [Real.norm_of_nonneg hBnd_nn, hBnd_eq]
      exact hdiv
    have h1 := Lp.norm_le_norm_of_ae_le hae_le
    have h2 : ‖Bnd‖ ≤ β₀⁻¹ * ‖hg.toLp g‖ + (β₀⁻¹ * Mq) * ‖W1p.value z‖ +
        (β₀⁻¹ * Md) * ‖W1p.gradient z‖ := by
      have ht1 := norm_add_le (β₀⁻¹ • G₀ + (β₀⁻¹ * Mq) • H₁) ((β₀⁻¹ * Md) • H₂)
      have ht2 := norm_add_le (β₀⁻¹ • G₀) ((β₀⁻¹ * Mq) • H₁)
      have hs0 : ‖β₀⁻¹ • G₀‖ = β₀⁻¹ * ‖hg.toLp g‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hG₀_n]
      have hs1 : ‖(β₀⁻¹ * Mq) • H₁‖ = (β₀⁻¹ * Mq) * ‖W1p.value z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hH₁_n]
      have hs2 : ‖(β₀⁻¹ * Md) • H₂‖ = (β₀⁻¹ * Md) * ‖W1p.gradient z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hH₂_n]
      linarith
    have hvz' := mul_le_mul_of_nonneg_left ((W1p.norm_value_le z).trans hz_norm)
      (by positivity : 0 ≤ β₀⁻¹ * Mq)
    have hgz' := mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le z).trans hz_norm)
      (by positivity : 0 ≤ β₀⁻¹ * Md)
    linarith
  refine ⟨Z, Wkp.lowerOrder_mk 0 z D hF₂, ?_⟩
  have hZ_le := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 Z
  rw [Wkp.lowerOrder_mk 0 z D hF₂, Wkp.iteratedGradient_mk 0 z D hF₂] at hZ_le
  exact (hZ_le.trans (add_le_add hz_norm (hD_norm.trans hWz'_norm))).trans_eq (by ring)

/-- Classical-to-weak bridge for general linear boundary conditions (Dirichlet, Neumann, Robin,
mixed, inhomogeneous) on `C²([x_l, x_r])`. -/
theorem isSturmLiouvilleBVPWeakSol_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr)
    {bcL bcR : EndpointBC} {u β q f : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc xl xr))
    (hbcL : match bcL with
      | .dirichlet val => u xl = val
      | .robin α g => -β xl * derivWithin u (Icc xl xr) xl + α * u xl = g)
    (hbcR : match bcR with
      | .dirichlet val => u xr = val
      | .robin α g => β xr * derivWithin u (Icc xl xr) xr + α * u xr = g)
    (hβ : ContDiffOn ℝ 1 β (Icc xl xr)) (hq : ContinuousOn q (Icc xl xr))
    (hf : ∀ x ∈ Ioo xl xr, f x = -deriv (fun t ↦ β t * deriv u t) x + q x * u x)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu_ae : (W1p.value u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] u) :
    IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u_w1p := by
  have huniq_Icc := uniqueDiffOn_Icc hlr
  have hu1 : ContDiffOn ℝ 1 u (Icc xl xr) := hu.of_le (by norm_num)
  have hrep_u : W1p.intervalRepresentativeL hlr u_w1p =
      ⟨fun t : Icc xl xr ↦ u t, hu.continuousOn.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr _ _).2
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  have huL : leftTraceCLM hlr u_w1p = u xl := by rw [leftTraceCLM_apply, hrep_u]; rfl
  have huR : rightTraceCLM hlr u_w1p = u xr := by rw [rightTraceCLM_apply, hrep_u]; rfl
  have hdu_eq : EqOn (derivWithin u (Icc xl xr)) (deriv u) (Ioo xl xr) := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hw_u : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ u (deriv u) 1 := by
    have hdu_cont : ContinuousOn (deriv u) (Ioo xl xr) :=
      (hu1.continuousOn_derivWithin huniq_Icc le_rfl).mono Ioo_subset_Icc_self |>.congr hdu_eq.symm
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (hdu_cont.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hu1 x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
        one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hgrad_u_ae : (W1p.gradient u_w1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] deriv u := by
    have hw1 : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
        (W1p.value u_w1p) (W1p.gradient u_w1p) 1 := by
      simpa using (W1p.hasWeakFDerivOn u_w1p).hasWeakLineDerivOn (1 : ℝ)
    exact (hw1.congr_ae hu_ae).ae_eq hw_u
  let flux : ℝ → ℝ := fun t ↦ β t * derivWithin u (Icc xl xr) t
  have hflux_cd : ContDiffOn ℝ 1 flux (Icc xl xr) :=
    hβ.mul (hu.derivWithin huniq_Icc (m := 1) (by norm_num))
  have hflux_eq : EqOn flux (fun t ↦ β t * deriv u t) (Ioo xl xr) := fun x hx ↦ by
    simp only [flux, hdu_eq hx]
  have hdflux_eq : EqOn (derivWithin flux (Icc xl xr))
      (deriv fun t ↦ β t * deriv u t) (Ioo xl xr) := fun x hx ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hflux_eq ht).deriv_eq
  have hflux_lp : MemLp flux 2 (volume.restrict (Ioo xl xr)) :=
    hflux_cd.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hdflux_lp : MemLp (derivWithin flux (Icc xl xr)) 2 (volume.restrict (Ioo xl xr)) :=
    (hflux_cd.continuousOn_derivWithin huniq_Icc le_rfl).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hw_flux : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      flux (derivWithin flux (Icc xl xr)) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hflux_cd.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      (((hflux_cd.continuousOn_derivWithin huniq_Icc le_rfl).mono
        Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((hflux_cd x (Ioo_subset_Icc_self hx)).contDiffAt
        (Icc_mem_nhds hx.1 hx.2)).differentiableAt
          one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨W_flux, hWf_val, hWf_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hflux_lp hdflux_lp hw_flux
  have hrep_flux : W1p.intervalRepresentativeL hlr W_flux =
      ⟨fun t : Icc xl xr ↦ flux t, hflux_cd.continuousOn.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr _ _).2
    filter_upwards [hWf_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  have hdirL : bcL.isDirichlet = true → leftTraceCLM hlr u_w1p = bcL.dirichletVal := by
    cases bcL with
    | dirichlet val => intro _; simpa [huL] using hbcL
    | robin _ _ => intro h; contradiction
  have hdirR : bcR.isDirichlet = true → rightTraceCLM hlr u_w1p = bcR.dirichletVal := by
    cases bcR with
    | dirichlet val => intro _; simpa [huR] using hbcR
    | robin _ _ => intro h; contradiction
  refine ⟨hdirL, hdirR, fun v hv ↦ ?_⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlr W_flux v
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hlr.le, integral_Ioc_eq_integral_Ioo] at hibp
  have hL_eq : (∫ x in Ioo xl xr, β x * (W1p.gradient u_w1p x * W1p.gradient v x)) =
      ∫ t in Ioo xl xr, W1p.intervalRepresentativeL hlr W_flux (projIcc xl xr hlr.le t) *
        W1p.gradient v t := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_u_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hrep_flux, projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
    change β x * (W1p.gradient u_w1p x * W1p.gradient v x) = flux x * W1p.gradient v x
    rw [hx, hflux_eq hxI]; ring
  have hR_eq : (∫ t in Ioo xl xr, W1p.gradient W_flux t *
      W1p.intervalRepresentativeL hlr v (projIcc xl xr hlr.le t)) =
      ∫ x in Ioo xl xr, deriv (fun t ↦ β t * deriv u t) x * W1p.value v x := by
    refine integral_congr_ae ?_
    filter_upwards [hWf_grad, W1p.value_ae_eq_intervalRepresentativeL hlr v,
      ae_restrict_mem measurableSet_Ioo] with x hx hvx hxI
    rw [hx, hdflux_eq hxI, hvx]
  have hQ_eq : (∫ x in Ioo xl xr, q x * (W1p.value u_w1p x * W1p.value v x)) =
      ∫ x in Ioo xl xr, q x * u x * W1p.value v x := by
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with x hx using by rw [hx]; ring
  have hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ.continuousOn
    refine memLp_top_of_bound
      ((hβ.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hq_inf : MemLp q ∞ (volume.restrict (Ioo xl xr)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
    refine memLp_top_of_bound
      ((hq.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hd_int : IntegrableOn (fun x ↦ deriv (fun t ↦ β t * deriv u t) x * W1p.value v x)
      (Ioo xl xr) volume := by
    have h1 : MemLp (deriv fun t ↦ β t * deriv u t) 2 (volume.restrict (Ioo xl xr)) :=
      hdflux_lp.ae_eq (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                          exact hdflux_eq hx)
    refine (L2.integrable_inner (𝕜 := ℝ) (h1.toLp _) (W1p.value v)).congr ?_
    filter_upwards [h1.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hqu_int : IntegrableOn (fun x ↦ q x * u x * W1p.value v x) (Ioo xl xr) volume := by
    refine (integrable_mul_l2_top_bvp hq_inf (W1p.value u_w1p) (W1p.value v)).congr ?_
    filter_upwards [hu_ae] with x hx
    rw [hx]; ring
  have hnd_int : IntegrableOn (fun x ↦ -(deriv (fun t ↦ β t * deriv u t) x * W1p.value v x))
      (Ioo xl xr) volume := hd_int.neg
  have hvol_eq : (∫ x in Ioo xl xr,
      (β x * (W1p.gradient u_w1p x * W1p.gradient v x) +
        q x * (W1p.value u_w1p x * W1p.value v x))) =
      (flux xr * rightTraceCLM hlr v - flux xl * leftTraceCLM hlr v) +
        ∫ x in Ioo xl xr, f x * W1p.value v x := by
    rw [integral_add (integrable_mul_l2_top_bvp hβ_inf (W1p.gradient u_w1p) (W1p.gradient v))
      (integrable_mul_l2_top_bvp hq_inf (W1p.value u_w1p) (W1p.value v)),
      hL_eq, hibp, hR_eq, hQ_eq]
    have hf_int_eq : (∫ x in Ioo xl xr, f x * W1p.value v x) =
        -(∫ x in Ioo xl xr, deriv (fun t ↦ β t * deriv u t) x * W1p.value v x) +
          ∫ x in Ioo xl xr, q x * u x * W1p.value v x := by
      rw [← MeasureTheory.integral_neg, ← integral_add hnd_int hqu_int]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hf x hx]; ring
    have hfl : W1p.intervalRepresentativeL hlr W_flux ⟨xl, left_mem_Icc.2 hlr.le⟩ = flux xl := by
      rw [hrep_flux]; rfl
    have hfr : W1p.intervalRepresentativeL hlr W_flux ⟨xr, right_mem_Icc.2 hlr.le⟩ = flux xr := by
      rw [hrep_flux]; rfl
    dsimp only
    rw [hf_int_eq, hfl, hfr, leftTraceCLM_apply, rightTraceCLM_apply]
    ring
  have hbL_eq : -flux xl * leftTraceCLM hlr v +
      bcL.robinCoeff * (leftTraceCLM hlr u_w1p * leftTraceCLM hlr v) =
      bcL.robinRhs * leftTraceCLM hlr v := by
    cases bcL with
    | dirichlet val =>
      have hv0 := hv.1 rfl
      simp [hv0]
    | robin α g =>
      dsimp only [EndpointBC.robinCoeff, EndpointBC.robinRhs] at *
      rw [huL]
      calc
        -(β xl * derivWithin u (Icc xl xr) xl) * leftTraceCLM hlr v +
            α * (u xl * leftTraceCLM hlr v)
          = (-β xl * derivWithin u (Icc xl xr) xl + α * u xl) * leftTraceCLM hlr v := by ring
        _ = g * leftTraceCLM hlr v := by rw [hbcL]
  have hbR_eq : flux xr * rightTraceCLM hlr v +
      bcR.robinCoeff * (rightTraceCLM hlr u_w1p * rightTraceCLM hlr v) =
      bcR.robinRhs * rightTraceCLM hlr v := by
    cases bcR with
    | dirichlet val =>
      have hv0 := hv.2 rfl
      simp [hv0]
    | robin α g =>
      dsimp only [EndpointBC.robinCoeff, EndpointBC.robinRhs] at *
      rw [huR]
      calc
        (β xr * derivWithin u (Icc xl xr) xr) * rightTraceCLM hlr v +
            α * (u xr * rightTraceCLM hlr v)
          = (β xr * derivWithin u (Icc xl xr) xr + α * u xr) * rightTraceCLM hlr v := by ring
        _ = g * rightTraceCLM hlr v := by rw [hbcR]
  linarith [hvol_eq, hbL_eq, hbR_eq]

end GeneralLinearBC

end Papers.arxiv_2108_06627

end
