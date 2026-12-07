/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2108_06627.CompactMethod
public import Papers.arxiv_2108_06627.GeneralBVP
public import Papers.arxiv_2108_06627.GeneralClassicalFEM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Compact Third-Order Variable-Coefficient FEM for General Linear BCs

Formalization of the general linear boundary condition formulation of Section 4
(lines 254–303) of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627), complementing the homogeneous Dirichlet
specialization in `Papers.arxiv_2108_06627.CompactMethod`:

* All-node homogeneous modified basis functions `modifiedHatBasisFunAll` / `modifiedBasisW1p`
  (`j : Fin (N + 2)`) in `H¹(x_l, x_r)` preserving exact nodal Kronecker deltas and boundary
  traces (`u₁, u₂ ∈ H¹₀(x_l, x_r)`).
* Free-node conforming modified subspace `modifiedBVPTestSubmodule ⊂ bvpTestSubmodule` of
  dimension `M = freeNodeCount bcL bcR N ∈ {N, N + 1, N + 2}` with symmetric positive-definite
  tridiagonal stiffness matrix `modifiedBVPStiffnessMatrixSL`.
* Compact discrete Dirichlet lift `compactBVPDirichletLift`, source bubble `sourceBubbleH10`, and
  compact third-order FEM solution `compactBVPFemSol = ψ_f + u_{D,h}^{new} + \tilde{u}_h`
  satisfying Galerkin orthogonality on `modifiedBVPTestSubmodule`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 4
  (Section 4, lines 254–303).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval Matrix NNReal
  Topology

section GeneralCompactFEM

private lemma integrable_mul_l2_top_cm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℝ} (hc : MemLp c ∞ μ) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c x * (f x * g x)) μ := by
  let M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hc.toLp c)
  refine (L2.integrable_inner (𝕜 := ℝ) (M f) g).congr ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hc.toLp c) f,
    hc.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.holderL_apply_apply, h1, h2,
    ContinuousLinearMap.mul_apply']
  ring

/-! ### 1. All-Node Modified Basis Functions in `H¹(xl, xr)` -/

private lemma continuousOn_mul_zero_endpoints_gen {xl xr M : ℝ} (hlr : xl < xr) {g p : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo xl xr)) (hg_bdd : ∀ x ∈ Ioo xl xr, |g x| ≤ M)
    (hp_cont : ContinuousOn p (Icc xl xr)) (hpxl : p xl = 0) (hpxr : p xr = 0) :
    ContinuousOn (fun x ↦ g x * p x) (Icc xl xr) := by
  have hM0 : 0 ≤ M := by
    have hmid : (xl + xr) / 2 ∈ Ioo xl xr := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hg_bdd _ hmid)
  have hMp : 0 < M + 1 := by linarith
  intro x hx
  by_cases hxl : x = xl
  · rw [ContinuousWithinAt, hxl, hpxl, mul_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hp0 : ContinuousWithinAt p (Icc xl xr) xl := hp_cont xl (left_mem_Icc.2 hlr.le)
    rw [ContinuousWithinAt, hpxl, Metric.tendsto_nhdsWithin_nhds] at hp0
    obtain ⟨δ, hδ0, hδ⟩ := hp0 (ε / (M + 1)) (div_pos hε hMp)
    refine ⟨min δ (xr - xl), lt_min hδ0 (sub_pos.2 hlr), fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    rcases eq_or_lt_of_le hy.1 with rfl | hyl
    · simpa [hpxl] using hε
    · have hyr : y < xr := by
        have h1 : |y - xl| < xr - xl := hyd.trans_le (min_le_right _ _)
        rw [abs_of_pos (sub_pos.2 hyl)] at h1
        linarith
      have hp_small : |p y| < ε / (M + 1) := by
        simpa [Real.dist_eq, hpxl, sub_zero] using hδ hy (hyd.trans_le (min_le_left _ _))
      calc
        |g y * p y| = |g y| * |p y| := abs_mul _ _
        _ ≤ M * |p y| := mul_le_mul_of_nonneg_right (hg_bdd y ⟨hyl, hyr⟩) (abs_nonneg _)
        _ ≤ (M + 1) * |p y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hp_small hMp
        _ = ε := mul_div_cancel₀ _ hMp.ne'
  · by_cases hxr : x = xr
    · rw [ContinuousWithinAt, hxr, hpxr, mul_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hp0 : ContinuousWithinAt p (Icc xl xr) xr := hp_cont xr (right_mem_Icc.2 hlr.le)
      rw [ContinuousWithinAt, hpxr, Metric.tendsto_nhdsWithin_nhds] at hp0
      obtain ⟨δ, hδ0, hδ⟩ := hp0 (ε / (M + 1)) (div_pos hε hMp)
      refine ⟨min δ (xr - xl), lt_min hδ0 (sub_pos.2 hlr), fun y hy hyd ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hy.2 with rfl | hyr
      · simpa [hpxr] using hε
      · have hyl : xl < y := by
          have h1 : |y - xr| < xr - xl := hyd.trans_le (min_le_right _ _)
          rw [abs_of_neg (sub_neg.2 hyr)] at h1
          linarith
        have hp_small : |p y| < ε / (M + 1) := by
          simpa [Real.dist_eq, hpxr, sub_zero] using hδ hy (hyd.trans_le (min_le_left _ _))
        calc
          |g y * p y| = |g y| * |p y| := abs_mul _ _
          _ ≤ M * |p y| := mul_le_mul_of_nonneg_right (hg_bdd y ⟨hyl, hyr⟩) (abs_nonneg _)
          _ ≤ (M + 1) * |p y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hp_small hMp
          _ = ε := mul_div_cancel₀ _ hMp.ne'
    · have hxIoo : x ∈ Ioo xl xr := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxl), lt_of_le_of_ne hx.2 hxr⟩
      exact (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hxIoo)).continuousWithinAt.mul
        (hp_cont x hx)

private lemma exists_w1p0_mul_subdivision_piecewise_gen {N : ℕ} {xl xr M Mp : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo xl xr)) (hg_bdd : ∀ x ∈ Ioo xl xr, |g x| ≤ M)
    (G : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hG : W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g)
    {p p' : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc xl xr)) (hpxl : p xl = 0) (hpxr : p xr = 0)
    (hp'_lp : MemLp p' 2 (volume.restrict (Ioo xl xr)))
    (_hp'_bdd : ∀ x ∈ Ioo xl xr, |p' x| ≤ Mp)
    (hp_cell : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (mesh k.castSucc) (mesh k.succ),
      HasDerivAt p (p' x) x) :
    ∃ w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        (fun x ↦ g x * p x) ∧
      W1p.gradient (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ W1p.gradient G x * p x + g x * p' x := by
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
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
    exact h1.add (MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hg_top hp'_lp)
  have hprod_cont : ContinuousOn (fun x ↦ g x * p x) (Icc xl xr) :=
    continuousOn_mul_zero_endpoints_gen hlr hg_cont hg_bdd hp_cont hpxl hpxr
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
    simpa only [ContinuousLinearMap.mul_apply'] using
      (hG_weak.mono hk_sub).bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ)
        (p := 2) (p' := 2) (q := 2) (q' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
        ENNReal.inv_two_add_inv_two.le (hp_weak.mono hk_sub)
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

/-- All-node homogeneous modified basis function `\tilde{\phi}_j` (`j : Fin (N + 2)`, covering both
interior and boundary nodes):
`\tilde{\phi}_j(x) = \phi_j(x) - \frac{1}{2} \frac{\beta'(x)}{\beta(x)} b_h(x) \phi'_j(x)`
`+ \frac{1}{2} \frac{q(x)}{\beta(x)} b_h(x) \phi_j(x)`. -/
def modifiedHatBasisFunAll {N : ℕ} (β q : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ)
    (j : Fin (N + 2)) (x : ℝ) : ℝ :=
  globalHatBasis mesh j x -
    (1 / 2) * (deriv β x / β x) * subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh j x +
    (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
      globalHatBasis mesh j x

theorem modifiedHatBasisFunAll_def {N : ℕ} (β q : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ)
    (j : Fin (N + 2)) (x : ℝ) :
    modifiedHatBasisFunAll β q mesh j x =
      globalHatBasis mesh j x -
        (1 / 2) * (deriv β x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x := by
  rfl

theorem modifiedHatBasisFunAll_interior_eq {N : ℕ} (β q : ℝ → ℝ) (mesh : Fin (N + 2) → ℝ)
    (i : Fin N) (x : ℝ) :
    modifiedHatBasisFunAll β q mesh i.succ.castSucc x = modifiedHatBasisFun β q mesh i x := by
  rw [modifiedHatBasisFunAll_def, modifiedHatBasisFun_def]

@[simp]
theorem modifiedHatBasisFunAll_node {N : ℕ} (β q : ℝ → ℝ) {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (j m : Fin (N + 2)) :
    modifiedHatBasisFunAll β q mesh j (mesh m) = if j = m then 1 else 0 := by
  simp [modifiedHatBasisFunAll_def, subdivisionCellBubble_node hmono m,
    globalHatBasis_knot hmono]

private lemma continuous_bubble_mul_hatDeriv_all {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (j : Fin (N + 2)) :
    Continuous (fun x ↦ subdivisionCellBubble mesh x * globalHatBasisDeriv mesh j x) := by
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
      globalHatBasisDeriv mesh j x) (Iic (mesh 0)) :=
    continuousOn_const.congr fun x hx ↦ by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · rw [subdivisionCellBubble_eq_zero_of_notMem_Icc hmono.monotone
            (fun hm ↦ not_le_of_gt hlt hm.1), zero_mul]
      · rw [subdivisionCellBubble_node hmono 0, zero_mul]
  have hR : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh j x) (Ici (mesh (Fin.last (N + 1)))) :=
    continuousOn_const.congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hgt
      · rw [subdivisionCellBubble_node hmono (Fin.last (N + 1)), zero_mul]
      · rw [subdivisionCellBubble_eq_zero_of_notMem_Icc hmono.monotone
            (fun hm ↦ not_le_of_gt hgt hm.2), zero_mul]
  have hsub : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
  have hM : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh j x) (Icc (mesh 0) (mesh (Fin.last (N + 1)))) := by
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]
    have aux : ∀ s : Finset (Fin (N + 1)),
        ContinuousOn (fun x ↦ subdivisionCellBubble mesh x * globalHatBasisDeriv mesh j x)
          (⋃ k ∈ s, Icc (mesh k.castSucc) (mesh k.succ)) ∧
        IsClosed (⋃ k ∈ s, Icc (mesh k.castSucc) (mesh k.succ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.set_biUnion_insert]
        set c : ℝ :=
          if j = k.castSucc then
            linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
          else if j = k.succ then
            linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
          else 0
        have hk_cont : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh j x) (Icc (mesh k.castSucc) (mesh k.succ)) :=
          ((continuous_subdivisionCellBubble mesh).mul
            (continuous_const (y := c))).continuousOn.congr fun x hx ↦ by
              rcases eq_or_lt_of_le hx.1 with rfl | hxl
              · simp [subdivisionCellBubble_node hmono k.castSucc]
              · rcases eq_or_lt_of_le hx.2 with rfl | hxr
                · simp [subdivisionCellBubble_node hmono k.succ]
                · rw [globalHatBasisDeriv_eq_of_mem_Ioo hmono j ⟨hxl, hxr⟩]
                  rfl
        exact ⟨hk_cont.union_of_isClosed ih.1 isClosed_Icc ih.2, isClosed_Icc.union ih.2⟩
    simpa only [Finset.mem_univ, iUnion_true] using (aux Finset.univ).1
  rw [← hcov]
  exact (hL.union_of_isClosed hM isClosed_Iic isClosed_Icc).union_of_isClosed
    hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma hasDerivAt_bubble_mul_hatDeriv_all {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (j : Fin (N + 2)) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (fun y ↦ subdivisionCellBubble mesh y * globalHatBasisDeriv mesh j y)
      (subdivisionCellBubbleDeriv mesh x * globalHatBasisDeriv mesh j x) x := by
  set c : ℝ := globalHatBasisDeriv mesh j x
  have hd : HasDerivAt (fun y ↦ subdivisionCellBubble mesh y * c)
      (subdivisionCellBubbleDeriv mesh x * c) x :=
    (hasDerivAt_subdivisionCellBubble_of_mem_cell hmono k hx).mul_const c
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have h1 := globalHatBasisDeriv_eq_of_mem_Ioo hmono j hy
  have h2 := globalHatBasisDeriv_eq_of_mem_Ioo hmono j hx
  dsimp only [c]
  rw [h1, h2]

/-- Existence and weak-gradient specification of the `j`-th all-node modified basis function in
`H¹(xl, xr)` (`j : Fin (N + 2)`). -/
theorem exists_modifiedBasisW1p_terms {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    ∃ (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      (Rβ Rq : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2),
      W1p.value Rβ =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ deriv β x / β x) ∧
      W1p.value Rq =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ q x / β x) ∧
      W1p.value w =ᵐ[volume.restrict (Ioo xl xr)] modifiedHatBasisFunAll β q mesh j ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo xl xr)]
        (fun x ↦ globalHatBasisDeriv mesh j x -
          (1 / 2) * W1p.gradient Rβ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh j x -
          (1 / 2) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh j x +
          (1 / 2) * W1p.gradient Rq x * subdivisionCellBubble mesh x *
            globalHatBasis mesh j x +
          (1 / 2) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh j x +
          (1 / 2) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh j x) ∧
      (leftTraceCLM hlr w = if j = 0 then 1 else 0) ∧
      (rightTraceCLM hlr w = if j = Fin.last (N + 1) then 1 else 0) := by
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
    (continuousOn_globalHatBasis hmesh j)
  have hcell_min : ∃ δ > 0, ∀ k : Fin (N + 1), δ ≤ mesh k.succ - mesh k.castSucc :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun k : Fin (N + 1) ↦ mesh k.succ - mesh k.castSucc,
      (Finset.lt_inf'_iff _).2 fun k _ ↦ sub_pos.2 (hmesh.apply_castSucc_lt_succ k),
      fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)⟩
  obtain ⟨δ, hδ0, hδ⟩ := hcell_min
  have hderiv_bdd : ∀ x : ℝ, |globalHatBasisDeriv mesh j x| ≤ 1 / δ := by
    intro x
    by_cases hx : ∃ k : Fin (N + 1), x ∈ Ioo (mesh k.castSucc) (mesh k.succ)
    · obtain ⟨k, hk⟩ := hx
      rw [globalHatBasisDeriv_eq_of_mem_Ioo hmesh.strictMono j hk]
      have hk_pos : 0 < mesh k.succ - mesh k.castSucc := sub_pos.2 (hmesh.apply_castSucc_lt_succ k)
      split_ifs
      · rw [linearLagrangeShapeDeriv_zero, abs_neg, abs_inv, abs_of_pos hk_pos, one_div]
        exact inv_anti₀ hδ0 (hδ k)
      · rw [linearLagrangeShapeDeriv_one, abs_inv, abs_of_pos hk_pos, one_div]
        exact inv_anti₀ hδ0 (hδ k)
      · rw [abs_zero]; positivity
    · push Not at hx
      have hz : globalHatBasisDeriv mesh j x = 0 := by
        rw [globalHatBasisDeriv_def]
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hx k)
      rw [hz, abs_zero]; positivity
  have hp1_lp : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
      globalHatBasisDeriv mesh j x) 2 (volume.restrict (Ioo xl xr)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
    have htop : MemLp (globalHatBasisDeriv mesh j) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (memLp_globalHatBasisDeriv xl xr mesh j).aestronglyMeasurable
        (1 / δ) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hderiv_bdd x)
    simpa only [mul_comm] using
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) htop
        (memLp_subdivisionCellBubbleDeriv xl xr hmesh.strictMono)
  obtain ⟨u₁, hu₁_val, hu₁_grad⟩ := exists_w1p0_mul_subdivision_piecewise_gen hlr hmesh
    hβ_cont hMβ Rβ hRβ
    (continuous_bubble_mul_hatDeriv_all hmesh.strictMono j).continuousOn
    (by rw [← hmesh.isIntervalSubdivision.apply_zero,
      subdivisionCellBubble_node hmesh.strictMono 0, zero_mul])
    (by rw [← hmesh.isIntervalSubdivision.apply_last,
      subdivisionCellBubble_node hmesh.strictMono (Fin.last (N + 1)), zero_mul])
    hp1_lp
    (fun x _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_subdivisionCellBubbleDeriv_le hmesh.strictMono x) (hderiv_bdd x)
        (abs_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))
    (hasDerivAt_bubble_mul_hatDeriv_all hmesh.strictMono j)
  have hp2_cont : ContinuousOn (fun x ↦ subdivisionCellBubble mesh x *
      globalHatBasis mesh j x) (Icc xl xr) :=
    (continuous_subdivisionCellBubble mesh).continuousOn.mul
      (continuousOn_globalHatBasis hmesh j)
  have hp2'_lp : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
      globalHatBasis mesh j x + subdivisionCellBubble mesh x *
      globalHatBasisDeriv mesh j x) 2 (volume.restrict (Ioo xl xr)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
    have hhat_top : MemLp (globalHatBasis mesh j) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (((continuousOn_globalHatBasis hmesh j).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Md_hat
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hMd_hat x (Ioo_subset_Icc_self hx))
    have hbub_top : MemLp (subdivisionCellBubble mesh) ∞ (volume.restrict (Ioo xl xr)) :=
      memLp_top_of_bound (continuous_subdivisionCellBubble mesh).aestronglyMeasurable
        (subdivisionMeshSize mesh ^ 2 / 4)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_subdivisionCellBubble_le hmesh.strictMono x)
    have h1 : MemLp (fun x ↦ subdivisionCellBubbleDeriv mesh x *
        globalHatBasis mesh j x) 2 (volume.restrict (Ioo xl xr)) := by
      simpa only [mul_comm] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hhat_top
        (memLp_subdivisionCellBubbleDeriv xl xr hmesh.strictMono)
    have h2 : MemLp (fun x ↦ subdivisionCellBubble mesh x *
        globalHatBasisDeriv mesh j x) 2 (volume.restrict (Ioo xl xr)) :=
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hbub_top
        (memLp_globalHatBasisDeriv xl xr mesh j)
    exact h1.add h2
  obtain ⟨u₂, hu₂_val, hu₂_grad⟩ := exists_w1p0_mul_subdivision_piecewise_gen hlr hmesh
    hqβ_cont hqβ_bdd Rq hRq hp2_cont
    (by rw [← hmesh.isIntervalSubdivision.apply_zero,
      subdivisionCellBubble_node hmesh.strictMono 0, zero_mul])
    (by rw [← hmesh.isIntervalSubdivision.apply_last,
      subdivisionCellBubble_node hmesh.strictMono (Fin.last (N + 1)), zero_mul])
    hp2'_lp
    (fun x hx ↦ by
      have hMd0 : 0 ≤ Md_hat := (norm_nonneg _).trans (hMd_hat x (Ioo_subset_Icc_self hx))
      have h1 : |subdivisionCellBubbleDeriv mesh x * globalHatBasis mesh j x| ≤
          subdivisionMeshSize mesh * Md_hat := by
        rw [abs_mul]
        exact mul_le_mul (abs_subdivisionCellBubbleDeriv_le hmesh.strictMono x)
          (by simpa [Real.norm_eq_abs] using hMd_hat x (Ioo_subset_Icc_self hx))
          (abs_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)
      have h2 : |subdivisionCellBubble mesh x * globalHatBasisDeriv mesh j x| ≤
          (subdivisionMeshSize mesh ^ 2 / 4) * (1 / δ) := by
        rw [abs_mul]
        exact mul_le_mul (abs_subdivisionCellBubble_le hmesh.strictMono x) (hderiv_bdd x)
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    (fun k x hx ↦
      (hasDerivAt_subdivisionCellBubble_of_mem_cell hmesh.strictMono k hx).mul
        (hasDerivAt_globalHatBasis_of_mem_cell hmesh.strictMono j k hx))
  let w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    hatBasisW1p hlr hmesh j + (-(1 / 2 : ℝ)) • u₁.1 + (1 / 2 : ℝ) • u₂.1
  refine ⟨w, Rβ, Rq, hRβ, hRq, ?_, ?_, ?_, ?_⟩
  · have hv_eq : W1p.value w =
        W1p.value (hatBasisW1p hlr hmesh j) + (-(1 / 2 : ℝ)) • W1p.value u₁.1 +
          (1 / 2 : ℝ) • W1p.value u₂.1 := by
      simp only [w, ← W1p.valueL_apply, map_add, map_smul]
    rw [hv_eq]
    filter_upwards [Lp.coeFn_add (W1p.value (hatBasisW1p hlr hmesh j) +
        (-(1 / 2 : ℝ)) • W1p.value u₁.1) ((1 / 2 : ℝ) • W1p.value u₂.1),
      Lp.coeFn_add (W1p.value (hatBasisW1p hlr hmesh j)) ((-(1 / 2 : ℝ)) • W1p.value u₁.1),
      Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.value u₁.1),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.value u₂.1),
      value_hatBasisW1p_ae hlr hmesh j, hu₁_val, hu₂_val] with x ha1 ha2 hs1 hs2 h0 h1 h2
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h0, h1, h2, modifiedHatBasisFunAll_def]
    ring
  · have hg_eq : W1p.gradient w =
        W1p.gradient (hatBasisW1p hlr hmesh j) + (-(1 / 2 : ℝ)) • W1p.gradient u₁.1 +
          (1 / 2 : ℝ) • W1p.gradient u₂.1 := by
      simp only [w, ← W1p.gradientL_apply, map_add, map_smul]
    rw [hg_eq]
    filter_upwards [Lp.coeFn_add (W1p.gradient (hatBasisW1p hlr hmesh j) +
        (-(1 / 2 : ℝ)) • W1p.gradient u₁.1) ((1 / 2 : ℝ) • W1p.gradient u₂.1),
      Lp.coeFn_add (W1p.gradient (hatBasisW1p hlr hmesh j)) ((-(1 / 2 : ℝ)) • W1p.gradient u₁.1),
      Lp.coeFn_smul (-(1 / 2 : ℝ)) (W1p.gradient u₁.1),
      Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u₂.1),
      gradient_hatBasisW1p_ae hlr hmesh j, hu₁_grad, hu₂_grad] with x ha1 ha2 hs1 hs2 h0 h1 h2
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h0, h1, h2]
    ring
  · have hu₁_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr u₁.2
    have hu₂_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr u₂.2
    rw [W1p.intervalTraceL_apply] at hu₁_tr hu₂_tr
    have hu₁_l : leftTraceCLM hlr u₁.1 = 0 := by
      rw [leftTraceCLM_apply]; exact congrArg Prod.fst hu₁_tr
    have hu₂_l : leftTraceCLM hlr u₂.1 = 0 := by
      rw [leftTraceCLM_apply]; exact congrArg Prod.fst hu₂_tr
    rw [show w = hatBasisW1p hlr hmesh j + (-(1 / 2 : ℝ)) • u₁.1 + (1 / 2 : ℝ) • u₂.1 from rfl,
      map_add, map_add, map_smul, map_smul, leftTraceCLM_hatBasisW1p hlr hmesh j,
      hu₁_l, hu₂_l, smul_zero, smul_zero, add_zero, add_zero]
  · have hu₁_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr u₁.2
    have hu₂_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr u₂.2
    rw [W1p.intervalTraceL_apply] at hu₁_tr hu₂_tr
    have hu₁_r : rightTraceCLM hlr u₁.1 = 0 := by
      rw [rightTraceCLM_apply]; exact congrArg Prod.snd hu₁_tr
    have hu₂_r : rightTraceCLM hlr u₂.1 = 0 := by
      rw [rightTraceCLM_apply]; exact congrArg Prod.snd hu₂_tr
    rw [show w = hatBasisW1p hlr hmesh j + (-(1 / 2 : ℝ)) • u₁.1 + (1 / 2 : ℝ) • u₂.1 from rfl,
      map_add, map_add, map_smul, map_smul, rightTraceCLM_hatBasisW1p hlr hmesh j,
      hu₁_r, hu₂_r, smul_zero, smul_zero, add_zero, add_zero]

/-- All-node homogeneous modified basis function `\tilde{\phi}_j` (`j : Fin (N + 2)`) lifted into
`H¹(xl, xr)`. -/
def modifiedBasisW1p {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j).choose

theorem value_modifiedBasisW1p_ae {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    (W1p.value (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo xl xr)]
      modifiedHatBasisFunAll β q mesh j :=
  (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
    hmesh j).choose_spec.choose_spec.choose_spec.2.2.1

theorem gradient_modifiedBasisW1p_ae {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {Rβ₀ Rq₀ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hRβ₀ : (W1p.value Rβ₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] fun x ↦ deriv β x / β x)
    (hRq₀ : (W1p.value Rq₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] fun x ↦ q x / β x)
    (j : Fin (N + 2)) :
    (W1p.gradient (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo xl xr)]
      fun x ↦ globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x +
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x := by
  have hex := (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
    hmesh j).choose_spec.choose_spec.choose_spec
  have hRβ_eq : W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
      hmesh j).choose_spec.choose = W1p.gradient Rβ₀ :=
    congrArg W1p.gradient (W1p.ext_value (Lp.ext (hex.1.trans hRβ₀.symm)))
  have hRq_eq : W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
      hmesh j).choose_spec.choose_spec.choose = W1p.gradient Rq₀ :=
    congrArg W1p.gradient (W1p.ext_value (Lp.ext (hex.2.1.trans hRq₀.symm)))
  filter_upwards [hex.2.2.2.1] with x hx
  have hRβ_x : W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
      hmesh j).choose_spec.choose x = W1p.gradient Rβ₀ x :=
    congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) ↦ (g : ℝ → ℝ)) hRβ_eq) x
  have hRq_x : W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
      hmesh j).choose_spec.choose_spec.choose x = W1p.gradient Rq₀ x :=
    congrFun (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ioo xl xr)) ↦ (g : ℝ → ℝ)) hRq_eq) x
  dsimp only [modifiedBasisW1p]
  change W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
    j).choose x = _
  rw [hx, hRβ_x, hRq_x]

theorem leftTraceCLM_modifiedBasisW1p {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    leftTraceCLM hlr (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) =
      if j = 0 then 1 else 0 :=
  (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
    hmesh j).choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem rightTraceCLM_modifiedBasisW1p {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) :
    rightTraceCLM hlr (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) =
      if j = Fin.last (N + 1) then 1 else 0 :=
  (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
    hmesh j).choose_spec.choose_spec.choose_spec.2.2.2.2.2

theorem intervalRepresentativeL_modifiedBasisW1p_node {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr
      (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = if j = m then 1 else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : (⟨mesh 0, hmesh.isIntervalSubdivision.mem_Icc 0⟩ : Icc xl xr) =
        ⟨xl, left_mem_Icc.2 hlr.le⟩ := Subtype.ext hmesh.isIntervalSubdivision.apply_zero
    rw [h0, ← leftTraceCLM_apply]
    exact leftTraceCLM_modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
  · by_cases hml : m = Fin.last (N + 1)
    · subst hml
      have hl : (⟨mesh (Fin.last (N + 1)),
          hmesh.isIntervalSubdivision.mem_Icc (Fin.last (N + 1))⟩ : Icc xl xr) =
          ⟨xr, right_mem_Icc.2 hlr.le⟩ := Subtype.ext hmesh.isIntervalSubdivision.apply_last
      rw [hl, ← rightTraceCLM_apply]
      exact rightTraceCLM_modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
    · have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
        (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
          fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
      have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
        hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
      have hmod_cont : ContinuousOn (modifiedHatBasisFunAll β q mesh j) (Ioo xl xr) := by
        have h1 : ContinuousOn (fun x ↦ globalHatBasis mesh j x) (Ioo xl xr) :=
          (continuousOn_globalHatBasis hmesh j).mono Ioo_subset_Icc_self
        have h2 : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (deriv β x / β x) *
            subdivisionCellBubble mesh x * globalHatBasisDeriv mesh j x) (Ioo xl xr) :=
          (((continuousOn_const (c := (1 / 2 : ℝ))).mul hβ_cont).mul
            (continuous_bubble_mul_hatDeriv_all hmesh.strictMono j).continuousOn).congr
            fun x _ ↦ by dsimp only [Pi.mul_apply]; ring
        have h3 : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (q x / β x) *
            subdivisionCellBubble mesh x * globalHatBasis mesh j x) (Ioo xl xr) :=
          (((continuousOn_const (c := (1 / 2 : ℝ))).mul hqβ_cont).mul
            (((continuous_subdivisionCellBubble mesh).continuousOn.mono
              Ioo_subset_Icc_self).mul h1)).congr
            fun x _ ↦ by dsimp only [Pi.mul_apply]; ring
        exact (h1.sub h2).add h3
      have heqOn := eqOn_intervalRepresentativeL_of_continuousOn hlr hmod_cont
        (value_modifiedBasisW1p_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j)
      have hm_lt0 : (0 : Fin (N + 2)) < m :=
        Fin.pos_iff_ne_zero.2 hm0
      have hm_ltl : m < Fin.last (N + 1) :=
        lt_of_le_of_ne (Fin.le_last m) hml
      have hm_mem : mesh m ∈ Ioo xl xr := by
        rw [← hmesh.isIntervalSubdivision.apply_zero, ← hmesh.isIntervalSubdivision.apply_last]
        exact ⟨hmesh.strictMono hm_lt0, hmesh.strictMono hm_ltl⟩
      have h1 := heqOn hm_mem
      dsimp only at h1
      rw [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hm_mem)] at h1
      rw [← h1, modifiedHatBasisFunAll_node β q hmesh.strictMono j m]

theorem modifiedBasisW1p_interior_eq {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (i : Fin N) :
    modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i.succ.castSucc =
      (modifiedBasisH10 hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  apply W1p.ext_value
  exact Lp.ext (((value_modifiedBasisW1p_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
    i.succ.castSucc).trans (EventuallyEq.of_eq (funext fun x ↦
      modifiedHatBasisFunAll_interior_eq β q mesh i x))).trans
    (value_modifiedBasisH10_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh i).symm)

/-! ### 2. Free-Node Modified Test Space, Tridiagonal Stiffness Matrix, and Solution -/

theorem modifiedBasisW1p_free_mem_bvpTestSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (freeNodeIndex bcL bcR i) ∈
      bvpTestSubmodule hlr bcL bcR := by
  rw [mem_bvpTestSubmodule_iff]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · rw [leftTraceCLM_modifiedBasisW1p, ite_eq_right]
    exact freeNodeIndex_ne_zero_of_isDirichlet hL i
  · rw [rightTraceCLM_modifiedBasisW1p, ite_eq_right]
    exact freeNodeIndex_ne_last_of_isDirichlet hR i

/-- Free modified basis function `i : Fin (freeNodeCount bcL bcR N)` inside `bvpTestSubmodule`. -/
def modifiedBasisBVP {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    bvpTestSubmodule hlr bcL bcR :=
  ⟨modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (freeNodeIndex bcL bcR i),
    modifiedBasisW1p_free_mem_bvpTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i⟩

theorem modifiedBasisBVP_coe {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (freeNodeIndex bcL bcR i) := by
  rfl

/-- Conforming compact modified test space `V_h^{new} ⊂ bvpTestSubmodule` of dimension
`M = freeNodeCount bcL bcR N ∈ {N, N + 1, N + 2}`. -/
def modifiedBVPTestSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Submodule ℝ (bvpTestSubmodule hlr bcL bcR) :=
  Submodule.span ℝ
    (Set.range (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR))

theorem modifiedBVPTestSubmodule_def {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR =
      Submodule.span ℝ
        (Set.range (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)) := by
  rfl

theorem modifiedBasisBVP_mem_modifiedBVPTestSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (i : Fin (freeNodeCount bcL bcR N)) :
    modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i ∈
      modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Linear independence of `{modifiedBasisBVP ... i}` via nodal evaluation at free nodes. -/
theorem linearIndependent_modifiedBasisBVP {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    LinearIndependent ℝ
      (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hc_w1p : (∑ i : Fin (freeNodeCount bcL bcR N),
      c i • (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) = 0 := by
    have h0 := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using h0
  have hev := congrArg (fun u ↦ W1p.intervalRepresentativeL hlr u
    ⟨mesh (freeNodeIndex bcL bcR j),
      hmesh.isIntervalSubdivision.mem_Icc (freeNodeIndex bcL bcR j)⟩) hc_w1p
  simp only [map_sum, ContinuousMap.sum_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    modifiedBasisBVP_coe, intervalRepresentativeL_modifiedBasisW1p_node, map_zero,
    ContinuousMap.zero_apply] at hev
  rw [Finset.sum_eq_single j] at hev
  · simpa only [↓reduceIte, mul_one] using hev
  · intro i _ hij
    have hne : freeNodeIndex bcL bcR i ≠ freeNodeIndex bcL bcR j :=
      fun h ↦ hij (freeNodeIndex_injective bcL bcR N h)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hj_mem
    exact absurd (Finset.mem_univ j) hj_mem

/-- Canonical basis of `modifiedBVPTestSubmodule`. -/
def modifiedBVPTestBasis {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Module.Basis (Fin (freeNodeCount bcL bcR N)) ℝ
      (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) :=
  Module.Basis.span
    (linearIndependent_modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)

theorem finrank_modifiedBVPTestSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Module.finrank ℝ
      (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) =
      freeNodeCount bcL bcR N := by
  rw [Module.finrank_eq_card_basis
    (modifiedBVPTestBasis hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR), Fintype.card_fin]

theorem completeSpace_modifiedBVPTestSubmodule {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    CompleteSpace
      (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) := by
  have : FiniteDimensional ℝ
      (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) :=
    (modifiedBVPTestBasis hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL
      bcR).finiteDimensional_of_finite
  exact FiniteDimensional.completeSpace ℝ _

/-- Compact modified stiffness matrix `A_{ij}^{new} = a(\tilde{\phi}_i, \tilde{\phi}_j)`. -/
def modifiedBVPStiffnessMatrixSL {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    Matrix (Fin (freeNodeCount bcL bcR N)) (Fin (freeNodeCount bcL bcR N)) ℝ :=
  let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  Matrix.of fun i j ↦
    sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf
      (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i)
      (modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR j)

theorem modifiedBVPStiffnessMatrixSL_isSymm {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    (modifiedBVPStiffnessMatrixSL hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR).IsSymm := by
  ext i j
  exact sturmLiouvilleBVPBilinTest_comm hlr bcL bcR
    (memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB)
    (memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ) _ _

private lemma cell_disjoint_of_far_gen {N : ℕ} {p q : Fin (N + 2)}
    (hfar : p.val + 1 < q.val ∨ q.val + 1 < p.val) (k : Fin (N + 1)) :
    (p ≠ k.castSucc ∧ p ≠ k.succ) ∨ (q ≠ k.castSucc ∧ q ≠ k.succ) := by
  by_cases hp : p = k.castSucc ∨ p = k.succ
  · right
    rcases hp with rfl | rfl <;>
      refine ⟨fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv hfar; omega,
        fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv hfar; omega⟩
  · push Not at hp
    exact Or.inl hp

private lemma modifiedBasisW1p_ae_zero_on_cell_of_ne {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin (N + 2)) (k : Fin (N + 1))
    (hj0 : j ≠ k.castSucc) (hj1 : j ≠ k.succ) :
    ∀ᵐ x ∂volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ)),
      W1p.value (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) x = 0 ∧
      W1p.gradient (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) x = 0 := by
  have hk_sub : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  obtain ⟨_, _, _, _, hv_ae, hg_ae, _, _⟩ :=
    (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j).choose_spec
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_sub hv_ae,
    ae_restrict_of_ae_restrict_of_subset hk_sub hg_ae,
    ae_restrict_mem measurableSet_Ioo] with x hv hg hx
  dsimp only [modifiedBasisW1p]
  have hvx : W1p.value (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
      j).choose x = modifiedHatBasisFunAll β q mesh j x := hv
  have hgx : W1p.gradient (exists_modifiedBasisW1p_terms hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
      j).choose x = _ := hg
  rw [hvx, hgx, modifiedHatBasisFunAll_def,
    globalHatBasis_eq_zero_of_ne hmesh.strictMono hj0 hj1 (Ioo_subset_Icc_self hx),
    globalHatBasisDeriv_eq_zero_of_ne hmesh.strictMono hj0 hj1 hx]
  exact ⟨by ring, by ring⟩

private lemma dotProduct_modifiedBVPStiffnessMatrixSL_mulVec {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (c : Fin (freeNodeCount bcL bcR N) → ℝ) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
    c ⬝ᵥ (modifiedBVPStiffnessMatrixSL hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR *ᵥ c) =
      sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf
        (∑ i : Fin (freeNodeCount bcL bcR N),
          c i • modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i)
        (∑ j : Fin (freeNodeCount bcL bcR N),
          c j • modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR j) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, modifiedBVPStiffnessMatrixSL, Matrix.of_apply, map_sum,
    map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sturmLiouvilleBVPBilinTest_comm]; ring

/-- Positive definiteness of `modifiedBVPStiffnessMatrixSL` under `IsWellPosedSLBC`. -/
theorem posDef_modifiedBVPStiffnessMatrixSL {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr q bcL bcR) :
    (modifiedBVPStiffnessMatrixSL hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨modifiedBVPStiffnessMatrixSL_isSymm hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR,
    fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_modifiedBVPStiffnessMatrixSL_mulVec]
  set hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  set hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  obtain ⟨α_coer, hα, hcoer⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ_inf hβ₀ hβ_ge hq_inf hq0 hbc
  have hne : ∑ i : Fin (freeNodeCount bcL bcR N),
      c i • modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i ≠ 0 :=
    fun h0 ↦ hc (funext (Fintype.linearIndependent_iff.1
      (linearIndependent_modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) c h0))
  have hpos : 0 < α_coer * ‖(∑ i : Fin (freeNodeCount bcL bcR N),
      c i • modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i).1‖ ^ 2 := by
    have hn : 0 < ‖(∑ i : Fin (freeNodeCount bcL bcR N),
        c i • modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i).1‖ :=
      norm_pos_iff.mpr fun hv ↦ hne (Subtype.ext hv)
    positivity
  rw [sturmLiouvilleBVPBilinTest_apply]
  exact lt_of_lt_of_le hpos (hcoer _ (Submodule.coe_mem _))

/-- Tridiagonal sparsity of `modifiedBVPStiffnessMatrixSL`: `A_{ij}^{new} = 0` when
`|i - j| ≥ 2`. -/
theorem modifiedBVPStiffnessMatrixSL_eq_zero_of_far {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) {i j : Fin (freeNodeCount bcL bcR N)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    modifiedBVPStiffnessMatrixSL hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i j = 0 := by
  set hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  set hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set p := freeNodeIndex bcL bcR i
  set r := freeNodeIndex bcL bcR j
  set φp := modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh p
  set φr := modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh r
  have hfar_pr : p.val + 1 < r.val ∨ r.val + 1 < p.val := by
    change (freeNodeIndex bcL bcR i).1 + 1 < (freeNodeIndex bcL bcR j).1 ∨
      (freeNodeIndex bcL bcR j).1 + 1 < (freeNodeIndex bcL bcR i).1
    simp only [freeNodeIndex_val]; omega
  have hbdy : bcL.robinCoeff * (leftTraceCLM hlr φp * leftTraceCLM hlr φr) +
      bcR.robinCoeff * (rightTraceCLM hlr φp * rightTraceCLM hlr φr) = 0 := by
    simp only [φp, φr, leftTraceCLM_modifiedBasisW1p, rightTraceCLM_modifiedBasisW1p]
    have hp_or_r_0 : p ≠ 0 ∨ r ≠ 0 := by
      rcases hfar_pr with h | h <;>
        [right; left] <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        simp only [Fin.val_zero] at this <;> omega
    have hp_or_r_last : p ≠ Fin.last (N + 1) ∨ r ≠ Fin.last (N + 1) := by
      rcases hfar_pr with h | h <;>
        [left; right] <;> intro h0 <;> have := congrArg Fin.val h0 <;>
        simp only [Fin.val_last] at this <;> omega
    have hL : (if p = 0 then (1 : ℝ) else 0) * (if r = 0 then 1 else 0) = 0 := by
      rcases hp_or_r_0 with h | h <;> simp [h]
    have hR : (if p = Fin.last (N + 1) then (1 : ℝ) else 0) *
        (if r = Fin.last (N + 1) then 1 else 0) = 0 := by
      rcases hp_or_r_last with h | h <;> simp [h]
    rw [hL, hR]; ring
  rw [modifiedBVPStiffnessMatrixSL, Matrix.of_apply, sturmLiouvilleBVPBilinTest_apply,
    sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
    modifiedBasisBVP_coe, modifiedBasisBVP_coe]
  change (∫ x in Ioo xl xr, β x * (W1p.gradient φp x * W1p.gradient φr x) +
      q x * (W1p.value φp x * W1p.value φr x)) +
      (bcL.robinCoeff * (leftTraceCLM hlr φp * leftTraceCLM hlr φr) +
        bcR.robinCoeff * (rightTraceCLM hlr φp * rightTraceCLM hlr φr)) = 0
  rw [hbdy, add_zero]
  have hint : IntegrableOn (fun x ↦ β x * (W1p.gradient φp x * W1p.gradient φr x) +
      q x * (W1p.value φp x * W1p.value φr x)) (Ioo xl xr) volume :=
    (integrable_mul_l2_top_cm hβ_inf (W1p.gradient φp) (W1p.gradient φr)).add
      (integrable_mul_l2_top_cm hq_inf (W1p.value φp) (W1p.value φr))
  rw [setIntegral_Ioo_eq_sum_cell_integral hmesh hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hae : (fun x ↦ β x * (W1p.gradient φp x * W1p.gradient φr x) +
      q x * (W1p.value φp x * W1p.value φr x)) =ᵐ[
      volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ))] fun _ ↦ (0 : ℝ) := by
    rcases cell_disjoint_of_far_gen hfar_pr k with ⟨hp0, hp1⟩ | ⟨hr0, hr1⟩
    · filter_upwards [modifiedBasisW1p_ae_zero_on_cell_of_ne hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh p k hp0 hp1] with x ⟨hv, hg⟩
      rw [hv, hg]; ring
    · filter_upwards [modifiedBasisW1p_ae_zero_on_cell_of_ne hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
        hmesh r k hr0 hr1] with x ⟨hv, hg⟩
      rw [hv, hg]; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

/-- Compact modified discrete Dirichlet lift `u_{D,h}^{new} ∈ H¹(x_l, x_r)`. -/
def compactBVPDirichletLift {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (if bcL.isDirichlet = true then
    bcL.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh 0 else 0) +
  (if bcR.isDirichlet = true then
    bcR.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (Fin.last (N + 1))
    else 0)

theorem compactBVPDirichletLift_def {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR =
      (if bcL.isDirichlet = true then
        bcL.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh 0 else 0) +
      (if bcR.isDirichlet = true then
        bcR.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
          (Fin.last (N + 1)) else 0) := by
  rfl

theorem leftTraceCLM_compactBVPDirichletLift {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    leftTraceCLM hlr
      (compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) =
      bcL.dirichletVal := by
  have hne : Fin.last (N + 1) ≠ (0 : Fin (N + 2)) := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  rw [compactBVPDirichletLift, map_add]
  have hR : leftTraceCLM hlr (if bcR.isDirichlet = true then
      bcR.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
        (Fin.last (N + 1)) else 0) = 0 := by
    split_ifs
    · rw [map_smul, leftTraceCLM_modifiedBasisW1p, ite_eq_right (fun h ↦ absurd h hne), smul_zero]
    · exact map_zero _
  rw [hR, add_zero]
  cases bcL
  · simp only [EndpointBC.isDirichlet_dirichlet, ↓reduceIte, map_smul,
      EndpointBC.dirichletVal_dirichlet, smul_eq_mul]
    rw [leftTraceCLM_modifiedBasisW1p]
    simp
  · simp

theorem rightTraceCLM_compactBVPDirichletLift {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) :
    rightTraceCLM hlr
      (compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) =
      bcR.dirichletVal := by
  have hne : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_last] at hv
  rw [compactBVPDirichletLift, map_add]
  have hL : rightTraceCLM hlr (if bcL.isDirichlet = true then
      bcL.dirichletVal • modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh 0 else 0) =
      0 := by
    split_ifs
    · rw [map_smul, rightTraceCLM_modifiedBasisW1p,
        ite_eq_right (fun h ↦ absurd h hne), smul_zero]
    · exact map_zero _
  rw [hL, zero_add]
  cases bcR
  · simp only [EndpointBC.isDirichlet_dirichlet, ↓reduceIte, map_smul,
      EndpointBC.dirichletVal_dirichlet, smul_eq_mul]
    rw [rightTraceCLM_modifiedBasisW1p]
    simp
  · simp

/-- Homogeneous test component of the compact third-order FEM solution in
`modifiedBVPTestSubmodule`. -/
def compactBVPFemTestSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (bcL bcR : EndpointBC)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR :=
  let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  let ψf : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
  let lift : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR
  @IsCoercive.galerkinSolution _ _ _ _
    (isCoercive_sturmLiouvilleBVPBilinTest hlr hβ_inf hβ₀ hβ_ge hq_inf hq0 hbc)
    (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)
    (completeSpace_modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)
    (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (ψf + lift)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL)

/-- Compact third-order FEM solution `u_h^{new} = \psi_f + u_{D,h}^{new} + \tilde{u}_h` in
`H¹(x_l, x_r)` for general well-posed linear boundary conditions (Section 4, lines 269–274). -/
def compactBVPFemSol {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (bcL bcR : EndpointBC)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
    compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR +
    (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).1.1

theorem compactBVPFemSol_galerkin_eq {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (bcL bcR : EndpointBC)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {w : bvpTestSubmodule hlr bcL bcR}
    (hw : w ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
    sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf
      (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh) w.1 =
      sturmLiouvilleBVPLoad hlr bcL bcR hf w.1 := by
  dsimp only
  set hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  set hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set ψf : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
  set lift := compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR
  let _ := completeSpace_bvpTestSubmodule hlr bcL bcR
  have hgal := @IsCoercive.apply_galerkinSolution_eq _ _ _ _
    (isCoercive_sturmLiouvilleBVPBilinTest hlr hβ_inf hβ₀ hβ_ge hq_inf hq0 hbc)
    (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)
    (completeSpace_modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR)
    (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
      (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (ψf + lift)).comp
        (bvpTestSubmodule hlr bcL bcR).subtypeL) w hw
  change sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf
      (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).1
      w = _ at hgal
  rw [sturmLiouvilleBVPBilinTest_apply,
    show (sturmLiouvilleBVPLoadTest hlr bcL bcR hf -
        (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (ψf + lift)).comp
          (bvpTestSubmodule hlr bcL bcR).subtypeL) w =
      sturmLiouvilleBVPLoad hlr bcL bcR hf w.1 -
        sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (ψf + lift) w.1 from by
      rw [sub_apply _ _ w, sturmLiouvilleBVPLoadTest_apply]; rfl] at hgal
  have hadd := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
    (map_add (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf) (ψf + lift)
      (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).1.1)
  rw [add_apply] at hadd
  change sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf
      (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh) w.1 = _
    at hadd
  linarith [hgal, hadd]

theorem compactBVPFemSol_galerkin_orthogonality {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (bcL bcR : EndpointBC)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f u_w1p)
    {w : bvpTestSubmodule hlr bcL bcR}
    (hw : w ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) :
    let hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
    let hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
    sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf
      (u_w1p - compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh)
      w.1 = 0 := by
  dsimp only
  set hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  set hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  have hsub := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
    (map_sub (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf) u_w1p
      (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh))
  rw [sub_apply] at hsub
  have hu_eq : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf u_w1p w.1 =
      sturmLiouvilleBVPLoad hlr bcL bcR hf w.1 := by
    rw [isSturmLiouvilleBVPWeakSol_def] at hu
    rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
      sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply]
    exact hu.2.2 w.1 w.2
  have hf_eq := compactBVPFemSol_galerkin_eq hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
    hf hmesh hw
  dsimp only at hf_eq
  linarith [hsub, hu_eq, hf_eq]

theorem compactBVPFemSol_sub_sourceBubble_lift_mem {N : ℕ} {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (bcL bcR : EndpointBC)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    ∃ hmem : compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh -
        ((sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
          compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) ∈
        bvpTestSubmodule hlr bcL bcR,
      ⟨_, hmem⟩ ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR := by
  have h1 := (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).1.2
  have h2 := (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).2
  have heq : compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh -
      ((sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
        compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) =
      (compactBVPFemTestSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf hmesh).1.1 := by
    simp only [compactBVPFemSol, add_sub_cancel_left]
  refine ⟨by rwa [heq], ?_⟩
  convert h2 using 1
  exact Subtype.ext heq

/-- All-node comparison interpolant `v_h^{new} = \psi_f + \sum_{j=0}^{N+1} u(x_j) \tilde{\phi}_j`
for `u ∈ H³(x_l, x_r)`. -/
def compactComparisonInterpW1p {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
    ∑ j : Fin (N + 2), h3Rep hlr u (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j

theorem compactComparisonInterpW1p_def {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u =
      (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
        ∑ j : Fin (N + 2), h3Rep hlr u (mesh j) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j := by
  rfl

theorem compactComparisonInterpW1p_sub_sourceBubble_lift_mem {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (bcL bcR : EndpointBC) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (huL : bcL.isDirichlet = true → h3Rep hlr u xl = bcL.dirichletVal)
    (huR : bcR.isDirichlet = true → h3Rep hlr u xr = bcR.dirichletVal) :
    ∃ hmem : compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u -
        ((sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
          compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) ∈
        bvpTestSubmodule hlr bcL bcR,
      ⟨_, hmem⟩ ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR := by
  let s : bvpTestSubmodule hlr bcL bcR := ∑ i : Fin (freeNodeCount bcL bcR N),
    h3Rep hlr u (mesh (freeNodeIndex bcL bcR i)) •
      modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i
  have hs_mem : s ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (modifiedBasisBVP_mem_modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
        bcL bcR i)
  have hs_eq : s.1 = compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u -
      ((sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh :
          W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) +
        compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) := by
    have hs_coe : s.1 = ∑ i : Fin (freeNodeCount bcL bcR N),
        h3Rep hlr u (mesh (freeNodeIndex bcL bcR i)) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
            (freeNodeIndex bcL bcR i) := by
      simp [s, modifiedBasisBVP_coe]
    have hsum : (∑ j : Fin (N + 2), h3Rep hlr u (mesh j) •
        modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) =
        s.1 + compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR := by
      rw [sum_all_eq_sum_freeNodeIndex_add_bdy bcL bcR, ← hs_coe, compactBVPDirichletLift,
        add_assoc]
      congr 1; congr 1
      · split_ifs with hL
        · rw [hmesh.isIntervalSubdivision.apply_zero, huL hL]
        · rfl
      · split_ifs with hR
        · rw [hmesh.isIntervalSubdivision.apply_last, huR hR]
        · rfl
    rw [compactComparisonInterpW1p_def, hsum]; abel
  refine ⟨by rw [← hs_eq]; exact s.2, ?_⟩
  convert hs_mem using 1
  exact Subtype.ext hs_eq.symm

end GeneralCompactFEM

end Papers.arxiv_2108_06627

end
