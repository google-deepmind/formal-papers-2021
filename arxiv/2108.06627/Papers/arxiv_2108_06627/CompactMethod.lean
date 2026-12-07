module

public import Papers.arxiv_2108_06627.ClassicalFEM
public import Papers.arxiv_2108_06627.Interpolation
public import Papers.arxiv_2108_06627.SturmLiouville

import Papers.arxiv_2108_06627.IntervalBridges
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Compact Third-Order Variable-Coefficient Finite Element Method (`V_h^{new}` and Theorem 2)

Formalization of Section 4 (lines 254–303) of
Baiying Dong and Zhilin Li, *A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627), building on the global `P¹` Galerkin
framework in `Papers.arxiv_2108_06627.ClassicalFEM`:

* Piecewise quadratic bubble derivative (`subdivisionCellBubbleDeriv`) and homogeneous modified
  basis functions (`modifiedHatBasisFun` / `modifiedBasisH10`) spanning an `N`-dimensional
  conforming subspace `modifiedDirichletSubmodule ⊂ H¹₀(x_l, x_r)` with tridiagonal stiffness
  matrix (`modifiedStiffnessMatrix_eq_zero_of_far`).
* Particular source bubble (`sourceBubbleFun` / `sourceBubbleH10`) and compact third-order FEM
  solution `compactFemSol = ψ_f + \tilde{u}_h` satisfying Galerkin orthogonality on
  `modifiedDirichletSubmodule` (`compactFemSol_galerkin_orthogonality`).
* Comparison interpolant `compactComparisonInterpH10` (`v_h^{new}`) with `O(h²)` `H¹` and
  `O(h³)` `L²` approximation estimates, and optimal third-order `L²` / second-order `H¹` and
  energy convergence (`compact_fem_third_order_convergence`, Theorem 2).

## Main declarations

* `subdivisionCellBubbleDeriv`, `modifiedHatBasisFun`, `modifiedBasisH10`,
  `modifiedDirichletSubmodule`, `linearIndependent_modifiedBasisH10`,
  `finrank_modifiedDirichletSubmodule`, `completeSpace_modifiedDirichletSubmodule`,
  `modifiedStiffnessMatrix_eq_zero_of_far`, `sourceBubbleFun`, `sourceBubbleH10`,
  `compactFemSol`, `compactFemSol_sub_sourceBubbleH10_mem`,
  `compactFemSol_galerkin_orthogonality`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 4
  (Section 4, lines 254–303).

## Formalization notes

* Section 4 (lines 284–287) includes the inhomogeneous `-(1/2)(f/\beta) b_h`
  term inside every basis function `\phi_i^{new}`, which would make `V_h^{new}` affine rather than
  linear when `f ≠ 0`; separating the source bubble `\psi_f` from the homogeneous modified basis
  functions `\tilde{\phi}_i` preserves the `N`-dimensional linear test/trial space `V_h^{new}` and
  reproduces the exact ansatz `u_h^{new} = \psi_f + \sum_i c_i \tilde{\phi}_i` in Section 4
  (lines 269–272).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval Matrix NNReal
  Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Modified Basis `V_h^{new}`, Source Bubble `\psi_f`, and Compact FEM Solution -/

section CompactFEM

private lemma integrable_mul_l2_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : α → ℝ}
    (hc : MemLp c ∞ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c x * (f x * g x)) μ := by
  let M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hc.toLp c)
  refine (L2.integrable_inner (𝕜 := ℝ) (M f) g).congr ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hc.toLp c) f,
    hc.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.holderL_apply_apply, h1, h2,
    ContinuousLinearMap.mul_apply']
  ring

/-- Piecewise derivative of `subdivisionCellBubble mesh` on open cells
`(mesh k.castSucc, mesh k.succ)`, equal to `2 * x - mesh k.castSucc - mesh k.succ` on open cells
and `0` elsewhere. -/
def subdivisionCellBubbleDeriv {N : ℕ} (mesh : Fin (N + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (N + 1),
    if x ∈ Ioo (mesh k.castSucc) (mesh k.succ) then
      2 * x - mesh k.castSucc - mesh k.succ
    else 0

/-- Definitional unfolding of `subdivisionCellBubbleDeriv`. -/
theorem subdivisionCellBubbleDeriv_def {N : ℕ} (mesh : Fin (N + 2) → ℝ) (x : ℝ) :
    subdivisionCellBubbleDeriv mesh x =
      ∑ k : Fin (N + 1),
        if x ∈ Ioo (mesh k.castSucc) (mesh k.succ) then
          2 * x - mesh k.castSucc - mesh k.succ
        else 0 := by
  rfl

/-- Cellwise formula for `subdivisionCellBubbleDeriv` on open cell `k`. -/
theorem subdivisionCellBubbleDeriv_eq_of_mem_Ioo {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    subdivisionCellBubbleDeriv mesh x = 2 * x - mesh k.castSucc - mesh k.succ := by
  rw [subdivisionCellBubbleDeriv_def, Finset.sum_eq_single k]
  · exact ite_eq_left hx
  · intro k' _ hne
    exact ite_eq_right (notMem_cell_Ioo_of_ne hmono hne hx)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Classical differentiability of `subdivisionCellBubble mesh` with derivative
`subdivisionCellBubbleDeriv mesh` on every open cell `(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_subdivisionCellBubble_of_mem_cell {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (subdivisionCellBubble mesh) (subdivisionCellBubbleDeriv mesh x) x := by
  rw [subdivisionCellBubbleDeriv_eq_of_mem_Ioo hmono k hx]
  exact hasDerivAt_subdivisionCellBubble hmono k hx

/-- Global uniform bound `|subdivisionCellBubbleDeriv mesh x| ≤ subdivisionMeshSize mesh`. -/
theorem abs_subdivisionCellBubbleDeriv_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (x : ℝ) :
    |subdivisionCellBubbleDeriv mesh x| ≤ subdivisionMeshSize mesh := by
  by_cases hx : ∃ k : Fin (N + 1), x ∈ Ioo (mesh k.castSucc) (mesh k.succ)
  · obtain ⟨k, hk⟩ := hx
    rw [subdivisionCellBubbleDeriv_eq_of_mem_Ioo hmono k hk]
    exact (abs_deriv_subdivisionCellBubble_le k hk).trans
      (cell_sub_le_subdivisionMeshSize mesh k)
  · push Not at hx
    have hzero : subdivisionCellBubbleDeriv mesh x = 0 := by
      rw [subdivisionCellBubbleDeriv_def]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hx k)
    rw [hzero, abs_zero]
    exact subdivisionMeshSize_nonneg hmono.monotone

/-- Square-integrability `MemLp (subdivisionCellBubbleDeriv mesh) 2 (volume.restrict (Ioo xl xr))`.
-/
theorem memLp_subdivisionCellBubbleDeriv {N : ℕ} (xl xr : ℝ) {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) :
    MemLp (subdivisionCellBubbleDeriv mesh) 2 (volume.restrict (Ioo xl xr)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hmeas : AEStronglyMeasurable (subdivisionCellBubbleDeriv mesh)
      (volume.restrict (Ioo xl xr)) := by
    have hfun : subdivisionCellBubbleDeriv mesh = fun x ↦ ∑ k : Fin (N + 1),
        (Ioo (mesh k.castSucc) (mesh k.succ)).indicator
          (fun y ↦ 2 * y - mesh k.castSucc - mesh k.succ) x := by
      ext x
      simp [subdivisionCellBubbleDeriv_def, Set.indicator]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    exact (((continuous_const.mul continuous_id).sub continuous_const).sub
      continuous_const).aestronglyMeasurable.indicator measurableSet_Ioo
  exact MemLp.of_bound hmeas (subdivisionMeshSize mesh)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_subdivisionCellBubbleDeriv_le hmono x)

private lemma continuousOn_mul_zero_endpoints {xl xr M : ℝ} (hlr : xl < xr) {g p : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo xl xr)) (hg_bdd : ∀ x ∈ Ioo xl xr, |g x| ≤ M)
    (hp_cont : ContinuousOn p (Icc xl xr)) (hpxl : p xl = 0) (hpxr : p xr = 0) :
    ContinuousOn (fun x ↦ g x * p x) (Icc xl xr) := by
  have hM0 : 0 ≤ M := by
    have hmid : (xl + xr) / 2 ∈ Ioo xl xr := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hg_bdd _ hmid)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hxl_eq | hxl
  · rw [ContinuousWithinAt, ← hxl_eq, hpxl, mul_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hp0 : ContinuousWithinAt p (Icc xl xr) xl := hp_cont xl (left_mem_Icc.2 hlr.le)
    rw [ContinuousWithinAt, hpxl, Metric.tendsto_nhdsWithin_nhds] at hp0
    obtain ⟨δ, hδ, hδp⟩ := hp0 (ε / (M + 1)) (by positivity)
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    rcases eq_or_lt_of_le hy.1 with rfl | hxy
    · simpa [hpxl] using hε
    · rcases eq_or_lt_of_le hy.2 with rfl | hyr
      · simpa [hpxr] using hε
      · have hpy := hδp hy hyd
        rw [Real.dist_eq, sub_zero] at hpy
        calc
          |g y * p y| = |g y| * |p y| := abs_mul _ _
          _ ≤ M * |p y| := mul_le_mul_of_nonneg_right (hg_bdd y ⟨hxy, hyr⟩) (abs_nonneg _)
          _ ≤ (M + 1) * |p y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hpy (by positivity)
          _ = ε := by field_simp [(by positivity : M + 1 ≠ 0)]
  · rcases eq_or_lt_of_le hx.2 with hxr_eq | hxr
    · rw [ContinuousWithinAt, hxr_eq, hpxr, mul_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hp0 : ContinuousWithinAt p (Icc xl xr) xr := hp_cont xr (right_mem_Icc.2 hlr.le)
      rw [ContinuousWithinAt, hpxr, Metric.tendsto_nhdsWithin_nhds] at hp0
      obtain ⟨δ, hδ, hδp⟩ := hp0 (ε / (M + 1)) (by positivity)
      refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hy.1 with rfl | hly
      · simpa [hpxl] using hε
      · rcases eq_or_lt_of_le hy.2 with rfl | hyx
        · simpa [hpxr] using hε
        · have hpy := hδp hy hyd
          rw [Real.dist_eq, sub_zero] at hpy
          calc
            |g y * p y| = |g y| * |p y| := abs_mul _ _
            _ ≤ M * |p y| := mul_le_mul_of_nonneg_right (hg_bdd y ⟨hly, hyx⟩) (abs_nonneg _)
            _ ≤ (M + 1) * |p y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hpy (by positivity)
            _ = ε := by field_simp [(by positivity : M + 1 ≠ 0)]
    · exact ((hg_cont.mul (hp_cont.mono Ioo_subset_Icc_self)).continuousAt
        (Ioo_mem_nhds hxl hxr)).continuousWithinAt

private lemma exists_w1p0_mul_subdivision_piecewise {N : ℕ} {xl xr M Mp : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo xl xr)) (hg_bdd : ∀ x ∈ Ioo xl xr, |g x| ≤ M)
    (G : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hG : W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g)
    {p p' : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc xl xr)) (hpxl : p xl = 0) (hpxr : p xr = 0)
    (hp'_lp : MemLp p' 2 (volume.restrict (Ioo xl xr)))
    (hp'_bdd : ∀ x ∈ Ioo xl xr, |p' x| ≤ Mp)
    (hp_cell : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (mesh k.castSucc) (mesh k.succ),
      HasDerivAt p (p' x) x) :
    ∃ w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        (fun x ↦ g x * p x) ∧
      W1p.gradient (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ W1p.gradient G x * p x + g x * p' x := by
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hM0 : 0 ≤ M := by
    have hmid : (xl + xr) / 2 ∈ Ioo xl xr := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hg_bdd _ hmid)
  have hMp0 : 0 ≤ Mp := by
    have hmid : (xl + xr) / 2 ∈ Ioo xl xr := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hp'_bdd _ hmid)
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hCp0 : 0 ≤ Cp := by
    have hmid : xl ∈ Icc xl xr := left_mem_Icc.2 hlr.le
    exact (norm_nonneg _).trans (hCp _ hmid)
  have hg_top : MemLp g ∞ (volume.restrict (Ioo xl xr)) :=
    memLp_top_of_bound (hg_cont.aestronglyMeasurable measurableSet_Ioo) M
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hg_bdd x hx)
  have hp_top : MemLp p ∞ (volume.restrict (Ioo xl xr)) :=
    memLp_top_of_bound ((hp_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      Cp ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hCp x (Ioo_subset_Icc_self hx))
  have hgrad_lp : MemLp (fun x ↦ W1p.gradient G x * p x + g x * p' x) 2
      (volume.restrict (Ioo xl xr)) := by
    have h1 : MemLp (fun x ↦ W1p.gradient G x * p x) 2 (volume.restrict (Ioo xl xr)) := by
      simpa only [mul_comm] using
        MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hp_top (Lp.memLp (W1p.gradient G))
    have h2 : MemLp (fun x ↦ g x * p' x) 2 (volume.restrict (Ioo xl xr)) :=
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hg_top hp'_lp
    exact h1.add h2
  have hprod_cont : ContinuousOn (fun x ↦ g x * p x) (Icc xl xr) :=
    continuousOn_mul_zero_endpoints hlr hg_cont hg_bdd hp_cont hpxl hpxr
  have hG_weak : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ g (W1p.gradient G) 1 := by
    have h0 : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
        (W1p.value G) (W1p.gradient G) 1 := by
      simpa using (W1p.hasWeakFDerivOn G).hasWeakLineDerivOn (1 : ℝ)
    exact h0.congr_ae hG
  have hp_weak : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ p p' 1 := by
    obtain ⟨P, hPv, hPg, _, _⟩ :=
      exists_w1p_of_subdivision_hasDerivAt hlr hmesh hp_cont hp'_lp hp_cell
    have h0 : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
        (W1p.value P) (W1p.gradient P) 1 := by
      simpa using (W1p.hasWeakFDerivOn P).hasWeakLineDerivOn (1 : ℝ)
    exact (h0.congr_ae hPv).congr_ae_deriv hPg
  have hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩
        (fun x ↦ g x * p x) (fun x ↦ W1p.gradient G x * p x + g x * p' x) 1 := by
    intro k
    have hk_sub : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
      Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    have hGk : HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩
        g (W1p.gradient G) 1 :=
      hG_weak.mono hk_sub
    have hpk : HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩
        p p' 1 :=
      hp_weak.mono hk_sub
    simpa only [ContinuousLinearMap.mul_apply'] using
      hGk.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
        ENNReal.inv_two_add_inv_two.le hpk
        (fun _ _ hK ↦ (hg_top.mono_exponent (by norm_num)).mono_measure
          (Measure.restrict_mono (hK.trans hk_sub) le_rfl))
        (fun _ _ hK ↦ (Lp.memLp (W1p.gradient G)).mono_measure
          (Measure.restrict_mono (hK.trans hk_sub) le_rfl))
        (fun _ _ hK ↦ (hp_top.mono_exponent (by norm_num)).mono_measure
          (Measure.restrict_mono (hK.trans hk_sub) le_rfl))
        (fun _ _ hK ↦ hp'_lp.mono_measure (Measure.restrict_mono (hK.trans hk_sub) le_rfl))
  refine ⟨liftSubdivisionH10 hlr hmesh hprod_cont hgrad_lp hcell
    (by simp [hpxl]) (by simp [hpxr]), ?_, ?_⟩
  · exact value_liftSubdivisionH10_ae hlr hmesh hprod_cont hgrad_lp hcell _ _
  · exact gradient_liftSubdivisionH10_ae hlr hmesh hprod_cont hgrad_lp hcell _ _

/-- Homogeneous modified basis function `\tilde{\phi}_i` (Section 4, lines 284–287, without the
source term):
`\tilde{\phi}_i(x) = \phi_i(x) - \frac{1}{2} \frac{\beta'(x)}{\beta(x)} b_h(x) \phi'_i(x)`
`+ \frac{1}{2} \frac{q(x)}{\beta(x)} b_h(x) \phi_i(x)`. -/
def modifiedHatBasisFun {N : ℕ} (β q : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  globalHatBasis mesh i.succ.castSucc x -
    (1 / 2) * (deriv β x / β x) * subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x +
    (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
      globalHatBasis mesh i.succ.castSucc x

/-- Definitional unfolding of `modifiedHatBasisFun`. -/
theorem modifiedHatBasisFun_def {N : ℕ} (β q : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ)
    (i : Fin N) (x : ℝ) :
    modifiedHatBasisFun β q mesh i x =
      globalHatBasis mesh i.succ.castSucc x -
        (1 / 2) * (deriv β x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x +
        (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x := by
  rfl

/-- At every mesh node `mesh m`, `modifiedHatBasisFun` agrees with the Kronecker delta
`globalHatBasis mesh i.succ.castSucc (mesh m)`. -/
@[simp]
theorem modifiedHatBasisFun_node {N : ℕ} (β q : ℝ → ℝ) {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (i : Fin N) (m : Fin (N + 2)) :
    modifiedHatBasisFun β q mesh i (mesh m) = if i.succ.castSucc = m then 1 else 0 := by
  rw [modifiedHatBasisFun_def, subdivisionCellBubble_node hmono m,
    globalHatBasis_knot hmono i.succ.castSucc m]
  ring

private lemma continuous_bubble_mul_hatDeriv {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (i : Fin N) :
    Continuous (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) := by
  rw [← continuousOn_univ]
  have hcov : (Iic (mesh 0) ∪ Icc (mesh 0) (mesh (Fin.last (N + 1)))) ∪
      Ici (mesh (Fin.last (N + 1))) = (univ : Set ℝ) := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x (mesh 0) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total x (mesh (Fin.last (N + 1))) with h' | h'
      exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']
  have hL : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) (Iic (mesh 0)) :=
    continuousOn_const.congr fun x hx ↦ by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · rw [subdivisionCellBubble_eq_zero_of_notMem_Icc hmono.monotone
            (fun hm ↦ not_le_of_gt hlt hm.1), zero_mul]
      · rw [subdivisionCellBubble_node hmono 0, zero_mul]
  have hR : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) (Ici (mesh (Fin.last (N + 1)))) :=
    continuousOn_const.congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · rw [subdivisionCellBubble_node hmono (Fin.last (N + 1)), zero_mul]
      · rw [subdivisionCellBubble_eq_zero_of_notMem_Icc hmono.monotone
            (fun hm ↦ not_le_of_gt hgt hm.2), zero_mul]
  have hsub : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
  have hM : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) (Icc (mesh 0) (mesh (Fin.last (N + 1)))) := by
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]
    have aux : ∀ s : Finset (Fin (N + 1)),
        ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x)
          (⋃ k ∈ s, Icc (mesh k.castSucc) (mesh k.succ)) ∧
        IsClosed (⋃ k ∈ s, Icc (mesh k.castSucc) (mesh k.succ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.set_biUnion_insert]
        set c : ℝ :=
          if i.succ.castSucc = k.castSucc then
            linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
          else if i.succ.castSucc = k.succ then
            linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
          else 0
        have hk_cont : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x)
            (Icc (mesh k.castSucc) (mesh k.succ)) :=
          ((continuous_subdivisionCellBubble mesh).mul
            (continuous_const (y := c))).continuousOn.congr fun x hx ↦ by
              rcases eq_or_lt_of_le hx.1 with rfl | hxl
              · simp [subdivisionCellBubble_node hmono k.castSucc]
              · rcases eq_or_lt_of_le hx.2 with rfl | hxr
                · simp [subdivisionCellBubble_node hmono k.succ]
                · rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono i.succ.castSucc ⟨hxl, hxr⟩]
                  rfl
        exact ⟨hk_cont.union_of_isClosed ih.1 isClosed_Icc ih.2, isClosed_Icc.union ih.2⟩
    simpa only [Finset.mem_univ, iUnion_true] using (aux Finset.univ).1
  rw [← hcov]
  exact (hL.union_of_isClosed hM isClosed_Iic isClosed_Icc).union_of_isClosed
    hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma hasDerivAt_bubble_mul_hatDeriv {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (i : Fin N) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (fun y ↦ subdivisionCellBubble mesh y *
      globalHatBasisDeriv mesh i.succ.castSucc y)
      (subdivisionCellBubbleDeriv mesh x * globalHatBasisDeriv mesh i.succ.castSucc x) x := by
  set c : ℝ := globalHatBasisDeriv mesh i.succ.castSucc x
  have hd : HasDerivAt (fun y ↦ subdivisionCellBubble mesh y * c)
      (subdivisionCellBubbleDeriv mesh x * c) x :=
    (hasDerivAt_subdivisionCellBubble_of_mem_cell hmono k hx).mul_const c
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have h1 := globalHatBasisDeriv_eq_of_mem_Ioo hmono i.succ.castSucc hy
  have h2 := globalHatBasisDeriv_eq_of_mem_Ioo hmono i.succ.castSucc hx
  dsimp only [c]
  rw [h1, h2]

/-- Existence and weak-gradient specification of the `i`-th modified basis function in `H¹₀`. -/
theorem exists_modifiedBasis_terms {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) :
    ∃ (w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      (Rβ Rq : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      W1p.value Rβ =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ deriv β x / β x) ∧
      W1p.value Rq =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ q x / β x) ∧
      W1p.value (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        modifiedHatBasisFun β q mesh i ∧
      W1p.gradient (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        (fun x ↦ globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2) * W1p.gradient Rβ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x -
          (1 / 2) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x +
          (1 / 2) * W1p.gradient Rq x * subdivisionCellBubble mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh i.succ.castSucc x +
          (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh i.succ.castSucc x) := by
  obtain ⟨⟨Rβ, hRβ⟩, _, Mβ, hMβ0, hMβ⟩ :=
    exists_w1p_and_memLp_top_deriv_div_self hlr hβ₀ hβ_cd hB hβ_ge
  obtain ⟨Mq, hMq0, hMq⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  obtain ⟨Rq, hRq⟩ := exists_w1p_div_of_contDiffOn_of_exists_wkp_two hlr hβ₀ hB hβ_ge hQ
  have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
    (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
      fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
    hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hqβ_bdd : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq / β₀ := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMq0 (hMq x hx) hβ₀ (hβ_ge x hx)
  obtain ⟨Md_hat, hMd_hat⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_globalHatBasis hmesh i.succ.castSucc)
  have hcell_min : ∃ δ > 0, ∀ k : Fin (N + 1), δ ≤ mesh k.succ - mesh k.castSucc :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun k : Fin (N + 1) ↦ mesh k.succ - mesh k.castSucc,
      (Finset.lt_inf'_iff _).2 fun k _ ↦ sub_pos.2 (hmesh.apply_castSucc_lt_succ k),
      fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)⟩
  obtain ⟨δ, hδ0, hδ⟩ := hcell_min
  have hderiv_bdd : ∀ x : ℝ, |globalHatBasisDeriv mesh i.succ.castSucc x| ≤ 1 / δ := by
    intro x
    by_cases hx : ∃ k : Fin (N + 1), x ∈ Ioo (mesh k.castSucc) (mesh k.succ)
    · obtain ⟨k, hk⟩ := hx
      rw [globalHatBasisDeriv_eq_of_mem_Ioo hmesh.strictMono i.succ.castSucc hk]
      have hk_pos : 0 < mesh k.succ - mesh k.castSucc := sub_pos.2 (hmesh.apply_castSucc_lt_succ k)
      split_ifs
      · rw [linearLagrangeShapeDeriv_zero, abs_neg, abs_inv, abs_of_pos hk_pos, one_div]
        exact inv_anti₀ hδ0 (hδ k)
      · rw [linearLagrangeShapeDeriv_one, abs_inv, abs_of_pos hk_pos, one_div]
        exact inv_anti₀ hδ0 (hδ k)
      · rw [abs_zero]; positivity
    · push Not at hx
      have hz : globalHatBasisDeriv mesh i.succ.castSucc x = 0 := by
        rw [globalHatBasisDeriv_def]
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hx k)
      rw [hz, abs_zero]; positivity
  have hp1_lp : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) 2 (volume.restrict (Ioo xl xr)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
    have htop : MemLp (globalHatBasisDeriv mesh i.succ.castSucc) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (memLp_globalHatBasisDeriv xl xr mesh i.succ.castSucc).aestronglyMeasurable
        (1 / δ) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hderiv_bdd x)
    simpa only [mul_comm] using
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) htop
        (memLp_subdivisionCellBubbleDeriv xl xr hmesh.strictMono)
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ := exists_w1p0_mul_subdivision_piecewise hlr hmesh
    hβ_cont hMβ Rβ hRβ
    (continuous_bubble_mul_hatDeriv hmesh.strictMono i).continuousOn
    (by rw [← hmesh.isIntervalSubdivision.apply_zero,
      subdivisionCellBubble_node hmesh.strictMono 0, zero_mul])
    (by rw [← hmesh.isIntervalSubdivision.apply_last,
      subdivisionCellBubble_node hmesh.strictMono (Fin.last (N + 1)), zero_mul])
    hp1_lp
    (fun x _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_subdivisionCellBubbleDeriv_le hmesh.strictMono x) (hderiv_bdd x)
        (abs_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))
    (hasDerivAt_bubble_mul_hatDeriv hmesh.strictMono i)
  have hp2_cont : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasis mesh i.succ.castSucc x) (Icc xl xr) :=
    (continuous_subdivisionCellBubble mesh).continuousOn.mul
      (continuousOn_globalHatBasis hmesh i.succ.castSucc)
  have hp2'_lp : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
      globalHatBasis mesh i.succ.castSucc x + subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh i.succ.castSucc x) 2 (volume.restrict (Ioo xl xr)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
    have hhat_top : MemLp (globalHatBasis mesh i.succ.castSucc) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (((continuousOn_globalHatBasis hmesh i.succ.castSucc).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Md_hat
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hMd_hat x (Ioo_subset_Icc_self hx))
    have hbub_top : MemLp (subdivisionCellBubble mesh) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (continuous_subdivisionCellBubble mesh).aestronglyMeasurable
        (subdivisionMeshSize mesh ^ 2 / 4)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_subdivisionCellBubble_le hmesh.strictMono x)
    have h1 : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
        globalHatBasis mesh i.succ.castSucc x) 2 (volume.restrict (Ioo xl xr)) := by
      simpa only [mul_comm] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hhat_top
        (memLp_subdivisionCellBubbleDeriv xl xr hmesh.strictMono)
    have h2 : MemLp (fun x ↦ subdivisionCellBubble mesh x *
        globalHatBasisDeriv mesh i.succ.castSucc x) 2 (volume.restrict (Ioo xl xr)) :=
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hbub_top
        (memLp_globalHatBasisDeriv xl xr mesh i.succ.castSucc)
    exact h1.add h2
  obtain ⟨u₂, hu₂_val, hu₂_grad⟩ := exists_w1p0_mul_subdivision_piecewise hlr hmesh
    hqβ_cont hqβ_bdd Rq hRq hp2_cont
    (by rw [← hmesh.isIntervalSubdivision.apply_zero,
      subdivisionCellBubble_node hmesh.strictMono 0, zero_mul])
    (by rw [← hmesh.isIntervalSubdivision.apply_last,
      subdivisionCellBubble_node hmesh.strictMono (Fin.last (N + 1)), zero_mul])
    hp2'_lp
    (fun x hx ↦ by
      have hMd0 : 0 ≤ Md_hat := (norm_nonneg _).trans (hMd_hat x (Ioo_subset_Icc_self hx))
      have h1 : |subdivisionCellBubbleDeriv mesh x * globalHatBasis mesh i.succ.castSucc x| ≤
          subdivisionMeshSize mesh * Md_hat := by
        rw [abs_mul]
        exact mul_le_mul (abs_subdivisionCellBubbleDeriv_le hmesh.strictMono x)
          (by simpa [Real.norm_eq_abs] using hMd_hat x (Ioo_subset_Icc_self hx))
          (abs_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)
      have h2 : |subdivisionCellBubble mesh x * globalHatBasisDeriv mesh i.succ.castSucc x| ≤
          (subdivisionMeshSize mesh ^ 2 / 4) * (1 / δ) := by
        rw [abs_mul]
        exact mul_le_mul (abs_subdivisionCellBubble_le hmesh.strictMono x) (hderiv_bdd x)
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    (fun k x hx ↦
      (hasDerivAt_subdivisionCellBubble_of_mem_cell hmesh.strictMono k hx).mul
        (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono i.succ.castSucc k hx))
  let w := hatBasisH10 hlr hmesh i + (-(1 / 2 : ℝ)) • u₁ + (1 / 2 : ℝ) • u₂
  refine ⟨w, Rβ, Rq, hRβ, hRq, ?_, ?_⟩
  · have hv_eq : W1p.value (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
        W1p.value (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
          (-(1 / 2 : ℝ)) • W1p.value u₁.1 + (1 / 2 : ℝ) • W1p.value u₂.1 := by
      simp only [w, ← W1p.valueL_apply, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
    rw [hv_eq]
    filter_upwards [Lp.coeFn_add (W1p.value (hatBasisH10 hlr hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) + (-(1 / 2 : ℝ)) • W1p.value u₁.1)
        ((1 / 2 : ℝ) • W1p.value u₂.1),
      Lp.coeFn_add (W1p.value (hatBasisH10 hlr hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) ((-(1 / 2 : ℝ)) • W1p.value u₁.1),
      Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.value u₁.1),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.value u₂.1),
      value_hatBasisH10_ae hlr hmesh i, hu₁_val, hu₂_val] with x ha1 ha2 hs1 hs2 h0 h1 h2
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h0, h1, h2, modifiedHatBasisFun_def]
    ring
  · have hg_eq : W1p.gradient (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
        W1p.gradient (hatBasisH10 hlr hmesh i : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
          (-(1 / 2 : ℝ)) • W1p.gradient u₁.1 + (1 / 2 : ℝ) • W1p.gradient u₂.1 := by
      simp only [w, ← W1p.gradientL_apply, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul]
    rw [hg_eq]
    filter_upwards [Lp.coeFn_add (W1p.gradient (hatBasisH10 hlr hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) + (-(1 / 2 : ℝ)) • W1p.gradient u₁.1)
        ((1 / 2 : ℝ) • W1p.gradient u₂.1),
      Lp.coeFn_add (W1p.gradient (hatBasisH10 hlr hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) ((-(1 / 2 : ℝ)) • W1p.gradient u₁.1),
      Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.gradient u₁.1),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u₂.1),
      gradient_hatBasisH10_ae hlr hmesh i, hu₁_grad, hu₂_grad] with x ha1 ha2 hs1 hs2 h0 h1 h2
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h0, h1, h2]
    ring

/-- Homogeneous modified basis function `\tilde{\phi}_i` lifted into
`H¹₀(xl, xr) = W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2`. -/
@[expose] def modifiedBasisH10 {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i).choose

/-- Almost-everywhere value formula for `modifiedBasisH10`. -/
theorem value_modifiedBasisH10_ae {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) :
    W1p.value (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
      modifiedHatBasisFun β q mesh i :=
  (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB
    hq_cont hQ hmesh i).choose_spec.choose_spec.choose_spec.2.2.1

/-- Pointwise interior-node evaluation of `W1p.intervalRepresentativeL` for `modifiedBasisH10`. -/
theorem intervalRepresentativeL_modifiedBasisH10_node {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i j : Fin N) :
    W1p.intervalRepresentativeL hlr
      (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ =
      if i = j then 1 else 0 := by
  have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
    (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
      fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
    hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hmod_cont : ContinuousOn (modifiedHatBasisFun β q mesh i) (Ioo xl xr) := by
    have h1 : ContinuousOn (fun x ↦ globalHatBasis mesh i.succ.castSucc x) (Ioo xl xr) :=
      (continuousOn_globalHatBasis hmesh i.succ.castSucc).mono Ioo_subset_Icc_self
    have h2 : ContinuousOn (fun x ↦
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x) (Ioo xl xr) := by
      have ha : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (deriv β x / β x)) (Ioo xl xr) :=
        continuousOn_const.mul hβ_cont
      have hb : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh i.succ.castSucc x) (Ioo xl xr) :=
        (continuous_bubble_mul_hatDeriv hmesh.strictMono i).continuousOn
      exact (ha.mul hb).congr fun x _ ↦ by dsimp only [Pi.mul_apply]; ring
    have h3 : ContinuousOn (fun x ↦
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x) (Ioo xl xr) := by
      have ha : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (q x / β x)) (Ioo xl xr) :=
        continuousOn_const.mul hqβ_cont
      have hb : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
          globalHatBasis mesh i.succ.castSucc x) (Ioo xl xr) :=
        ((continuous_subdivisionCellBubble mesh).continuousOn.mono Ioo_subset_Icc_self).mul h1
      exact (ha.mul hb).congr fun x _ ↦ by dsimp only [Pi.mul_apply]; ring
    exact (h1.sub h2).add h3
  have heqOn := eqOn_intervalRepresentativeL_of_continuousOn hlr hmod_cont
    (value_modifiedBasisH10_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i)
  have hj_mem : mesh j.succ.castSucc ∈ Ioo xl xr := by
    rw [← hmesh.isIntervalSubdivision.apply_zero, ← hmesh.isIntervalSubdivision.apply_last]
    exact ⟨hmesh.strictMono (Fin.lt_def.mpr (by simp)),
      hmesh.strictMono (Fin.lt_def.mpr (by simp [Fin.val_last]))⟩
  have h1 := heqOn hj_mem
  dsimp only at h1
  rw [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hj_mem)] at h1
  rw [← h1, modifiedHatBasisFun_node β q hmesh.strictMono i j.succ.castSucc]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.succ.castSucc ≠ j.succ.castSucc := fun h ↦
      hij (Fin.succ_injective _ (Fin.castSucc_injective _ h))
    simp [hij]

/-- Compact modified finite element subspace `V_h^{new} ⊂ H¹₀(xl, xr)`
(Section 4, lines 289–292). -/
@[expose] def modifiedDirichletSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Submodule ℝ (W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  Submodule.span ℝ (Set.range (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh))

/-- Definitional unfolding of `modifiedDirichletSubmodule`. -/
theorem modifiedDirichletSubmodule_def {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh =
      Submodule.span ℝ (Set.range (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)) := by
  rfl

/-- Linear independence of `{modifiedBasisH10 ... i}_{i : Fin N}` via nodal Kronecker property. -/
theorem linearIndependent_modifiedBasisH10 {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    LinearIndependent ℝ (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrArg
    (fun u : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 ↦
      W1p.intervalRepresentativeL hlr (u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
        ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, intervalRepresentativeL_modifiedBasisH10_node, Submodule.coe_zero, map_zero,
    ContinuousMap.zero_apply] at hval
  rw [Finset.sum_eq_single j] at hval
  · simpa using hval
  · intro i _ hij
    simp [hij]
  · exact fun hj_mem ↦ absurd (Finset.mem_univ j) hj_mem

/-- Canonical basis of `modifiedDirichletSubmodule` indexed by `Fin N`. -/
def modifiedDirichletBasis {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Module.Basis (Fin N) ℝ
      (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) :=
  Module.Basis.span
    (linearIndependent_modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)

/-- `modifiedDirichletSubmodule` has dimension `N` (the same degrees of freedom as `V_h`). -/
theorem finrank_modifiedDirichletSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    Module.finrank ℝ
      (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) = N := by
  rw [Module.finrank_eq_card_basis
    (modifiedDirichletBasis hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh), Fintype.card_fin]

/-- Completeness of `modifiedDirichletSubmodule`. -/
theorem completeSpace_modifiedDirichletSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    CompleteSpace (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) := by
  have _ : FiniteDimensional ℝ
      (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) :=
    Module.Finite.of_basis
      (modifiedDirichletBasis hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
  exact FiniteDimensional.completeSpace ℝ _

private lemma modifiedBasis_ae_zero_on_cell_of_ne {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) (k : Fin (N + 1))
    (hi0 : i.succ.castSucc ≠ k.castSucc) (hi1 : i.succ.castSucc ≠ k.succ) :
    ∀ᵐ x ∂volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ)),
      W1p.value (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = 0 ∧
      W1p.gradient (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = 0 := by
  have hk_sub : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  obtain ⟨_, _, _, _, hv_ae, hg_ae⟩ :=
    (exists_modifiedBasis_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i).choose_spec
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_sub hv_ae,
    ae_restrict_of_ae_restrict_of_subset hk_sub hg_ae,
    ae_restrict_mem measurableSet_Ioo] with x hv hg hx
  have hvx : W1p.value (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = modifiedHatBasisFun β q mesh i x := hv
  have hgx : W1p.gradient (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = _ := hg
  rw [hvx, hgx, modifiedHatBasisFun_def,
    globalHatBasis_eq_zero_of_ne hmesh.strictMono hi0 hi1 (Ioo_subset_Icc_self hx),
    globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hi0 hi1 hx]
  exact ⟨by ring, by ring⟩

/-- Tridiagonal stiffness matrix sparsity for the compact modified basis `modifiedBasisH10`:
`a(\tilde{\phi}_i, \tilde{\phi}_j) = 0` whenever `|i - j| ≥ 2`. -/
theorem modifiedStiffnessMatrix_eq_zero_of_far {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {i j : Fin N} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
    sturmLiouvilleBilinH10 hβ_inf hq_inf
      (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i)
      (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) = 0 := by
  dsimp only
  set hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  set hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set φi := modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i
  set φj := modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
  rw [sturmLiouvilleBilinH10_apply]
  have hint : IntegrableOn (fun x ↦
      β x * (W1p.gradient φi.1 x * W1p.gradient φj.1 x) +
        q x * (W1p.value φi.1 x * W1p.value φj.1 x)) (Ioo xl xr) volume :=
    (integrable_mul_l2_top hβ_inf (W1p.gradient φi.1) (W1p.gradient φj.1)).add
      (integrable_mul_l2_top hq_inf (W1p.value φi.1) (W1p.value φj.1))
  rw [setIntegral_Ioo_eq_sum_cell_integral hmesh hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hae : (fun x ↦
      β x * (W1p.gradient φi.1 x * W1p.gradient φj.1 x) +
        q x * (W1p.value φi.1 x * W1p.value φj.1 x)) =ᵐ[
      volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ))] fun _ ↦ (0 : ℝ) := by
    rcases cell_disjoint_of_far hfar k with ⟨hi0, hi1⟩ | ⟨hj0, hj1⟩
    · filter_upwards [modifiedBasis_ae_zero_on_cell_of_ne hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
        i k hi0 hi1] with x ⟨hv, hg⟩
      rw [hv, hg]; ring
    · filter_upwards [modifiedBasis_ae_zero_on_cell_of_ne hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
        j k hj0 hj1] with x ⟨hv, hg⟩
      rw [hv, hg]; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

/-- Particular source bubble function `\psi_f(x) = -\frac{1}{2} \frac{f(x)}{\beta(x)} b_h(x)`
(Section 4, lines 269–274). -/
def sourceBubbleFun {N : ℕ} (β f : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) * (f x / β x) * subdivisionCellBubble mesh x

/-- Definitional unfolding of `sourceBubbleFun`. -/
theorem sourceBubbleFun_def {N : ℕ} (β f : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ) (x : ℝ) :
    sourceBubbleFun β f mesh x = -(1 / 2) * (f x / β x) * subdivisionCellBubble mesh x := by
  rfl

/-- Existence and weak-gradient specification of the particular source bubble `\psi_f` in `H¹₀`. -/
theorem exists_sourceBubble_data {N : ℕ} {xl xr β₀ : ℝ} {β : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    let fRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr F (projIcc xl xr hlr.le x)
    ∃ (w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      (Rf : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      W1p.value Rf =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ fRep x / β x) ∧
      W1p.value (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        sourceBubbleFun β fRep mesh ∧
      W1p.gradient (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ -(1 / 2) * W1p.gradient Rf x * subdivisionCellBubble mesh x -
          (1 / 2) * (fRep x / β x) * subdivisionCellBubbleDeriv mesh x := by
  dsimp only
  set fRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr F (projIcc xl xr hlr.le x)
  have hf_cont : ContinuousOn fRep (Ioo xl xr) :=
    ((W1p.intervalRepresentativeL hlr F).continuous.comp continuous_projIcc).continuousOn
  have hf_w1p : ∃ F' : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value F' =ᵐ[volume.restrict (Ioo xl xr)] fRep :=
    ⟨F, W1p.value_ae_eq_intervalRepresentativeL hlr F⟩
  obtain ⟨Mf, hMf0, hMf⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hf_cont hf_w1p
  obtain ⟨Rf, hRf⟩ := exists_w1p_div_of_contDiffOn_of_exists_wkp_two hlr hβ₀ hB hβ_ge hf_w1p
  have hfβ_cont : ContinuousOn (fun x ↦ fRep x / β x) (Ioo xl xr) :=
    hf_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hfβ_bdd : ∀ x ∈ Ioo xl xr, |fRep x / β x| ≤ Mf / β₀ := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMf0 (hMf x hx) hβ₀ (hβ_ge x hx)
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p0_mul_subdivision_piecewise hlr hmesh
    hfβ_cont hfβ_bdd Rf hRf
    (continuous_subdivisionCellBubble mesh).continuousOn
    (by rw [← hmesh.isIntervalSubdivision.apply_zero,
      subdivisionCellBubble_node hmesh.strictMono 0])
    (by rw [← hmesh.isIntervalSubdivision.apply_last,
      subdivisionCellBubble_node hmesh.strictMono (Fin.last (N + 1))])
    (memLp_subdivisionCellBubbleDeriv xl xr hmesh.strictMono)
    (fun x _ ↦ abs_subdivisionCellBubbleDeriv_le hmesh.strictMono x)
    (fun k x hx ↦ hasDerivAt_subdivisionCellBubble_of_mem_cell hmesh.strictMono k hx)
  refine ⟨-(1 / 2 : ℝ) • u, Rf, hRf, ?_, ?_⟩
  · have hv_eq : W1p.value ((-(1 / 2 : ℝ) • u : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) = -(1 / 2 : ℝ) • W1p.value u.1 := by
      rw [← W1p.valueL_apply, Submodule.coe_smul, map_smul, W1p.valueL_apply]
    rw [hv_eq]
    filter_upwards [Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.value u.1), hu_val] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, sourceBubbleFun_def]
    ring
  · have hg_eq : W1p.gradient ((-(1 / 2 : ℝ) • u : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) = -(1 / 2 : ℝ) • W1p.gradient u.1 := by
      rw [← W1p.gradientL_apply, Submodule.coe_smul, map_smul, W1p.gradientL_apply]
    rw [hg_eq]
    filter_upwards [Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.gradient u.1), hu_grad] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    ring

/-- Particular source bubble `\psi_f` lifted into `H¹₀(xl, xr)` for `F ∈ H¹(xl, xr)`. -/
@[expose] def sourceBubbleH10 {N : ℕ} {xl xr β₀ : ℝ} {β : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F hmesh).choose

/-- Almost-everywhere value formula for `sourceBubbleH10` in terms of `f` when `W1p.value F =ᵐ f`.
-/
theorem value_sourceBubbleH10_ae {N : ℕ} {xl xr β₀ : ℝ} {β f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    {F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p.value (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
      sourceBubbleFun β f mesh := by
  have hex := (exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F hmesh).choose_spec.choose_spec
  have hf_ae : (fun x ↦ W1p.intervalRepresentativeL hlr F (projIcc xl xr hlr.le x)) =ᵐ[
      volume.restrict (Ioo xl xr)] f :=
    (W1p.value_ae_eq_intervalRepresentativeL hlr F).symm.trans hF
  filter_upwards [hex.2.1, hf_ae] with x h1 h2
  change W1p.value ((exists_sourceBubble_data hlr hβ₀ hβ_ge hβ_cd hB F hmesh).choose :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) x = _
  rw [h1, sourceBubbleFun_def, sourceBubbleFun_def, h2]

/-- Compact third-order FEM solution `u_h^{new} = \psi_f + \tilde{u}_h ∈ \psi_f + V_h^{new}`
(Section 4, lines 269–274). -/
@[expose] def compactFemSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  let ψf := sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh
  ψf + (@IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10 hβ_inf hq_inf hβ₀ hβ_ge hq0)
    (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
    (completeSpace_modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
    (sturmLiouvilleLoad hf - sturmLiouvilleBilinH10 hβ_inf hq_inf ψf) :
      modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)

/-- `compactFemSol - sourceBubbleH10` lies in `modifiedDirichletSubmodule`. -/
theorem compactFemSol_sub_sourceBubbleH10_mem {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    compactFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 F hf hmesh -
      sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh ∈
      modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh := by
  dsimp only [compactFemSol]
  rw [add_sub_cancel_left]
  exact (@IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10
      (memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB)
      (memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ) hβ₀ hβ_ge hq0)
    (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
    (completeSpace_modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) _).2

private theorem compactFemSol_galerkin_orthogonality_aux {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq_inf : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f u_w1p)
    {w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) :
    sturmLiouvilleBilinH10 hβ_inf hq_inf
      (⟨u_w1p, (isSturmLiouvilleWeakSol_iff.1 hu).1⟩ -
        (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh +
          (@IsCoercive.galerkinSolution _ _ _ _
            (isCoercive_sturmLiouvilleBilinH10 hβ_inf hq_inf hβ₀ hβ_ge hq0)
            (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
            (completeSpace_modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
            (sturmLiouvilleLoad hf - sturmLiouvilleBilinH10 hβ_inf hq_inf
              (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh)) :
              modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh))) w = 0 := by
  have hu_eq := ((isSturmLiouvilleWeakSol_iff_bilinH10 hβ_inf hq_inf hf).1 hu).2 w
  have hgal := @IsCoercive.apply_galerkinSolution_eq _ _ _ _
    (isCoercive_sturmLiouvilleBilinH10 hβ_inf hq_inf hβ₀ hβ_ge hq0)
    (modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
    (completeSpace_modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)
    (sturmLiouvilleLoad hf - sturmLiouvilleBilinH10 hβ_inf hq_inf
      (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh)) w hw
  rw [(sturmLiouvilleBilinH10 hβ_inf hq_inf).map_sub,
    (sturmLiouvilleBilinH10 hβ_inf hq_inf).map_add,
    sub_apply _ _ w, add_apply _ _ w]
  have hgal' : sturmLiouvilleBilinH10 hβ_inf hq_inf _ w =
      sturmLiouvilleLoad hf w - sturmLiouvilleBilinH10 hβ_inf hq_inf
        (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh) w := hgal
  linarith [hu_eq, hgal']

/-- Galerkin orthogonality of `u - u_h^{new}` against the modified finite element subspace
`modifiedDirichletSubmodule`. -/
theorem compactFemSol_galerkin_orthogonality {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr β q f u_w1p)
    {w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hw : w ∈ modifiedDirichletSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
    sturmLiouvilleBilinH10 hβ_inf hq_inf
      (⟨u_w1p, (isSturmLiouvilleWeakSol_iff.1 hu).1⟩ -
        compactFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 F hf hmesh) w = 0 :=
  compactFemSol_galerkin_orthogonality_aux hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 F hf hmesh
    _ _ hu hw

end CompactFEM

end Papers.arxiv_2108_06627

end
