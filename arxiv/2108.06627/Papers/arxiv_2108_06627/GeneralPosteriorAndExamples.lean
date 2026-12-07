/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2108_06627.GeneralCompactMethod
public import Papers.arxiv_2108_06627.PosteriorAndExamples

import Papers.arxiv_2108_06627.GeneralCompactConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# General-BC A Posteriori Method (Theorem 1), Remark 1, and General-BC Witnesses

Formalization of the general linear boundary condition formulation (`EndpointBC`,
`IsWellPosedSLBC`) of Section 3 (lines 218–248) and Remark 1
(lines 304–307) of Baiying Dong and Zhilin Li, *A simple third order compact finite element
method for 1D BVP* (`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627), complementing the
homogeneous Dirichlet specialization in `Papers.arxiv_2108_06627.PosteriorAndExamples`:

* **Section 3 nodal exactness (`p1BVPGalerkinSol_eq_nodalP1InterpW1p_of_const_coeff`,
  `intervalRepresentativeL_p1BVPGalerkinSol_node_of_const_coeff`)**: when `\beta(x) = \beta_0 > 0`
  and `q(x) = 0`, the classical `P¹` Galerkin solution `u_h` equals the nodal interpolant `u_h^I`
  for any well-posed linear boundary condition (`Dirichlet`, `Neumann`, `Robin`, mixed,
  inhomogeneous).
* **A posteriori third-order solution (`constCoeffBVPPosteriorSol`,
  `intervalRepresentativeL_constCoeffBVPPosteriorSol_node`, Theorem 1
  `const_coeff_bvp_posterior_third_order_convergence`)**: `u_h^{new} = u_h + \psi_f` preserves all
  nodal values and attains `O(h³)` `L²` and `O(h²)` `H¹`/energy convergence.
* **Remark 1 (`constCoeffBVPPosteriorSol_eq_compactBVPFemSol`)**: exact identity with the Section 4
  variable-coefficient compact FEM solution `compactBVPFemSol` when `\beta \equiv \beta_0` and
  `q \equiv 0`.
* **General-BC joint non-vacuity witnesses**:
  * `example_general_bc_mixed_dirichlet_neumann_posterior`: mixed Dirichlet–Neumann witness for
    Theorem 1 (`u(x) = \sin(\pi x / 2)` on `(0, 1)`).
  * `example_general_bc_inhomogeneous_robin_compact`: variable-coefficient inhomogeneous
    Robin–Robin witness for Theorem 2 (`u(x) = e^x`, `\beta(x) = 1 + x`, `q(x) = 1` on `(0, 1)`).

## Main declarations

* `p1BVPGalerkinSol_eq_nodalP1InterpW1p_of_const_coeff`,
  `intervalRepresentativeL_p1BVPGalerkinSol_node_of_const_coeff`,
  `constCoeffBVPPosteriorSol`, `intervalRepresentativeL_constCoeffBVPPosteriorSol_node`,
  `constCoeffBVPPosteriorSol_eq_compactBVPFemSol`,
  `const_coeff_bvp_posterior_third_order_convergence`,
  `example_general_bc_mixed_dirichlet_neumann_posterior`,
  `example_general_bc_inhomogeneous_robin_compact`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 3 (
  lines 218–248) and Remark 1 (lines 304–307).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval NNReal Topology

/-! ### 1. General-BC Nodal Exactness, A Posteriori Method (Theorem 1), and Remark 1 -/

section GeneralConstantCoeffPosterior

private lemma integrable_mul_l2_top_gp {xl xr : ℝ} {c : ℝ → ℝ}
    (hc : MemLp c ∞ (volume.restrict (Ioo xl xr)))
    (u v : Lp ℝ 2 (volume.restrict (Ioo xl xr))) :
    IntegrableOn (fun x ↦ c x * (u x * v x)) (Ioo xl xr) volume := by
  have huv : MemLp (fun x ↦ u x * v x) 1 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := 2) (q := 2) (r := 1) (Lp.memLp u) (Lp.memLp v)
  have hcuv : MemLp (fun x ↦ c x * (u x * v x)) 1 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 1) (r := 1) hc huv
  exact memLp_one_iff_integrable.mp hcuv

private lemma const_coeff_bvp_bilin_hat_eq_zero_of_zero_nodes {N : ℕ} {xl xr β₀ : ℝ}
    (hlr : xl < xr) (bcL bcR : EndpointBC) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hw_nodes : ∀ m : Fin (N + 2),
      W1p.intervalRepresentativeL hlr w ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0)
    (j : Fin (N + 2)) :
    sturmLiouvilleBVPBilin hlr bcL bcR (const_memLp_top (xl := xl) (xr := xr) β₀)
      (const_memLp_top (xl := xl) (xr := xr) 0) w (hatBasisW1p hlr hmesh j) = 0 := by
  have hwL : leftTraceCLM hlr w = 0 := by
    have h0 : (⟨xl, left_mem_Icc.2 hlr.le⟩ : Icc xl xr) =
        ⟨mesh 0, hmesh.isIntervalSubdivision.mem_Icc 0⟩ :=
      Subtype.ext hmesh.isIntervalSubdivision.apply_zero.symm
    rw [leftTraceCLM_apply, h0]; exact hw_nodes 0
  have hwR : rightTraceCLM hlr w = 0 := by
    have hl : (⟨xr, right_mem_Icc.2 hlr.le⟩ : Icc xl xr) =
        ⟨mesh (Fin.last (N + 1)), hmesh.isIntervalSubdivision.mem_Icc (Fin.last (N + 1))⟩ :=
      Subtype.ext hmesh.isIntervalSubdivision.apply_last.symm
    rw [rightTraceCLM_apply, hl]; exact hw_nodes (Fin.last (N + 1))
  rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply]
  rw [hwL, hwR]
  have hbdy : bcL.robinCoeff * (0 * leftTraceCLM hlr (hatBasisW1p hlr hmesh j)) +
      bcR.robinCoeff * (0 * rightTraceCLM hlr (hatBasisW1p hlr hmesh j)) = 0 := by ring
  rw [hbdy, add_zero]
  have hint : IntegrableOn (fun x ↦
      β₀ * (W1p.gradient w x * W1p.gradient (hatBasisW1p hlr hmesh j) x) +
        0 * (W1p.value w x * W1p.value (hatBasisW1p hlr hmesh j) x)) (Ioo xl xr) volume :=
    (integrable_mul_l2_top_gp (const_memLp_top β₀) (W1p.gradient w)
      (W1p.gradient (hatBasisW1p hlr hmesh j))).add
      (integrable_mul_l2_top_gp (const_memLp_top 0) (W1p.value w)
        (W1p.value (hatBasisW1p hlr hmesh j)))
  rw [setIntegral_Ioo_eq_sum_cell_integral hmesh hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk_lt := hmesh.apply_castSucc_lt_succ k
  have hk_Ioo : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  set c_jk : ℝ :=
    if j = k.castSucc then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
    else if j = k.succ then linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
    else 0
  have hae : (fun x ↦
      β₀ * (W1p.gradient w x * W1p.gradient (hatBasisW1p hlr hmesh j) x) +
        0 * (W1p.value w x * W1p.value (hatBasisW1p hlr hmesh j) x)) =ᵐ[
      volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ))]
      fun x ↦ (β₀ * c_jk) * W1p.gradient w x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_Ioo
        (gradient_hatBasisW1p_ae hlr hmesh j),
      ae_restrict_mem measurableSet_Ioo] with x hg hx
    rw [hg, globalHatBasisDeriv_eq_of_mem_Ioo hmesh.strictMono j hx]
    dsimp only [c_jk]; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hk_lt.le,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr w
      ⟨mesh k.castSucc, hmesh.isIntervalSubdivision.mem_Icc k.castSucc⟩
      ⟨mesh k.succ, hmesh.isIntervalSubdivision.mem_Icc k.succ⟩,
    hw_nodes k.succ, hw_nodes k.castSucc, sub_self, mul_zero]

/-- **Exact nodal coincidence `u_h = u_h^I` for constant coefficients and general linear BCs**
(`\beta(x) = \beta_0 > 0`, `q(x) = 0`, Section 3, line 226): the classical `P¹` Galerkin solution
`p1BVPGalerkinSol` equals the nodal `P¹` interpolant `nodalP1InterpW1p` of `u`. -/
theorem p1BVPGalerkinSol_eq_nodalP1InterpW1p_of_const_coeff {N : ℕ} {xl xr β₀ : ℝ}
    {f : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p) :
    let hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
    let hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
    let u_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le x)
    p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ (fun _ _ ↦ le_rfl) hq_inf (fun _ _ ↦ le_rfl)
        hbc hf =
      nodalP1InterpW1p hlr hmesh u_rep := by
  dsimp only
  set hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
  set hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
  set u_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le x)
  set uI := nodalP1InterpW1p hlr hmesh u_rep
  set uh := p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ (fun _ _ ↦ le_rfl)
    hq_inf (fun _ _ ↦ le_rfl) hbc hf
  set lift := p1BVPDirichletLift hlr hmesh bcL bcR
  have hu_def := (isSturmLiouvilleBVPWeakSol_def hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0) f
    u_w1p).mp hu
  have huL : bcL.isDirichlet = true → u_rep xl = bcL.dirichletVal := fun hL ↦ by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le), ← leftTraceCLM_apply]
    exact hu_def.1 hL
  have huR : bcR.isDirichlet = true → u_rep xr = bcR.dirichletVal := fun hR ↦ by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le), ← rightTraceCLM_apply]
    exact hu_def.2.1 hR
  obtain ⟨hmem_i, hi_in⟩ := nodalP1InterpW1p_sub_lift_mem hlr hmesh bcL bcR huL huR
  obtain ⟨hmem_g, hg_in⟩ := p1BVPGalerkinSol_sub_lift_mem hlr hmesh bcL bcR hβ_inf hβ₀
    (fun _ _ ↦ le_rfl) hq_inf (fun _ _ ↦ le_rfl) hbc hf
  have hd_bvp : uI - uh ∈ bvpTestSubmodule hlr bcL bcR := by
    rw [show uI - uh = (uI - lift) - (uh - lift) by abel]
    exact Submodule.sub_mem _ hmem_i hmem_g
  have hd_in : (⟨uI - uh, hd_bvp⟩ : bvpTestSubmodule hlr bcL bcR) ∈
      p1BVPTestSubmodule hlr hmesh bcL bcR := by
    have hsub_eq : (⟨uI - uh, hd_bvp⟩ : bvpTestSubmodule hlr bcL bcR) =
        ⟨uI - lift, hmem_i⟩ - ⟨uh - lift, hmem_g⟩ := by
      ext1; simp only [Submodule.coe_sub]; abel
    rw [hsub_eq]
    exact Submodule.sub_mem _ hi_in hg_in
  have hdiff_nodes : ∀ m : Fin (N + 2),
      W1p.intervalRepresentativeL hlr (u_w1p - uI)
        ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0 := fun m ↦ by
    rw [map_sub, ContinuousMap.sub_apply, intervalRepresentativeL_nodalP1InterpW1p_knot hlr hmesh]
    have hm : u_rep (mesh m) = W1p.intervalRepresentativeL hlr u_w1p
        ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
      dsimp only [u_rep]; rw [projIcc_of_mem hlr.le (hmesh.isIntervalSubdivision.mem_Icc m)]
    rw [← hm, sub_self]
  have horth_basis : ∀ i : Fin (freeNodeCount bcL bcR N),
      sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (uI - uh)
        (hatBasisBVP hlr hmesh bcL bcR i).1 = 0 := by
    intro i
    have hdiff_zero := const_coeff_bvp_bilin_hat_eq_zero_of_zero_nodes (β₀ := β₀) hlr bcL bcR
      hmesh (u_w1p - uI) hdiff_nodes (freeNodeIndex bcL bcR i)
    rw [← hatBasisBVP_coe hlr hmesh bcL bcR i] at hdiff_zero
    have hsub_ui := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦
        L (hatBasisBVP hlr hmesh bcL bcR i).1)
      (map_sub (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf) u_w1p uI)
    rw [sub_apply] at hsub_ui
    have hu_eq : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf u_w1p
        (hatBasisBVP hlr hmesh bcL bcR i).1 =
        sturmLiouvilleBVPLoad hlr bcL bcR hf (hatBasisBVP hlr hmesh bcL bcR i).1 := by
      rw [sturmLiouvilleBVPBilin_apply, sturmLiouvilleBilin_apply, bvpBoundaryBilin_apply,
        sturmLiouvilleBVPLoad_apply, bvpBoundaryLoad_apply]
      exact hu_def.2.2 _ (hatBasisBVP hlr hmesh bcL bcR i).2
    have hgal_i := p1BVPGalerkinSol_galerkin_eq hlr hmesh bcL bcR hβ_inf hβ₀ (fun _ _ ↦ le_rfl)
      hq_inf (fun _ _ ↦ le_rfl) hbc hf (hatBasisBVP_mem_p1BVPTestSubmodule hlr hmesh bcL bcR i)
    have hsub_d := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦
        L (hatBasisBVP hlr hmesh bcL bcR i).1)
      (map_sub (sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf) uI uh)
    rw [sub_apply] at hsub_d
    linarith [hdiff_zero, hsub_ui, hu_eq, hgal_i, hsub_d]
  rw [p1BVPTestSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hd_in
  obtain ⟨c, hc⟩ := hd_in
  have hc_w1p : uI - uh = ∑ i : Fin (freeNodeCount bcL bcR N),
      c i • (hatBasisBVP hlr hmesh bcL bcR i).1 := by
    have hc' := congrArg Subtype.val hc
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc'.symm
  have hbil_zero : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (uI - uh) (uI - uh) = 0 := by
    conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ :
      Finset (Fin (freeNodeCount bcL bcR N))))]
    nth_rw 2 [hc_w1p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, horth_basis i, mul_zero]
  obtain ⟨α_coer, hα, hcoer⟩ := exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ_inf hβ₀
    (fun _ _ ↦ le_rfl) hq_inf (fun _ _ ↦ le_rfl) hbc
  have hle := hcoer (uI - uh) hd_bvp
  rw [hbil_zero] at hle
  have hd0 : uI - uh = 0 := by
    by_contra hne
    have hpos : 0 < α_coer * ‖uI - uh‖ ^ 2 :=
      mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hne))
    linarith
  exact (sub_eq_zero.1 hd0).symm

/-- **Nodal exactness `u_h(x_m) = u(x_m)` for constant coefficients and general linear BCs**
(Section 3, line 221): at all mesh nodes `0 ≤ m ≤ N + 1`. -/
theorem intervalRepresentativeL_p1BVPGalerkinSol_node_of_const_coeff {N : ℕ} {xl xr β₀ : ℝ}
    {f : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p)
    (m : Fin (N + 2)) :
    let hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
    let hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
    W1p.intervalRepresentativeL hlr
      (p1BVPGalerkinSol hlr hmesh bcL bcR hβ_inf hβ₀ (fun _ _ ↦ le_rfl) hq_inf
        (fun _ _ ↦ le_rfl) hbc hf)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ =
    W1p.intervalRepresentativeL hlr u_w1p
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
  dsimp only
  rw [p1BVPGalerkinSol_eq_nodalP1InterpW1p_of_const_coeff hlr hβ₀ bcL bcR hbc hf hmesh hu,
    intervalRepresentativeL_nodalP1InterpW1p_knot hlr hmesh,
    projIcc_of_mem hlr.le (hmesh.isIntervalSubdivision.mem_Icc m)]

/-- **A posteriori third-order finite element solution `u_h^{new} = u_h + \psi_f`** for constant
coefficient `\beta(x) = \beta_0 > 0`, `q(x) = 0`, and general linear BCs (Section 3,
line 240). -/
def constCoeffBVPPosteriorSol {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  p1BVPGalerkinSol hlr hmesh bcL bcR (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl)
      (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc hf +
    (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)

/-- Definitional unfolding of `constCoeffBVPPosteriorSol`. -/
theorem constCoeffBVPPosteriorSol_def {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf hmesh =
      p1BVPGalerkinSol hlr hmesh bcL bcR (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl)
        (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc hf +
      (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  rfl

private lemma intervalRepresentativeL_sourceBubbleH10_const_knot {N : ℕ} {xl xr β₀ : ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr
      (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0 := by
  set ψf := sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
    (exists_wkp_two_const hlr β₀) F hmesh
  by_cases hm0 : m = 0
  · subst hm0
    have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr ψf.2
    rw [W1p.intervalTraceL_apply] at htr
    have h0 : (⟨mesh 0, hmesh.isIntervalSubdivision.mem_Icc 0⟩ : Icc xl xr) =
        ⟨xl, left_mem_Icc.2 hlr.le⟩ := Subtype.ext hmesh.isIntervalSubdivision.apply_zero
    rw [h0]
    exact congrArg Prod.fst htr
  · by_cases hml : m = Fin.last (N + 1)
    · subst hml
      have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr ψf.2
      rw [W1p.intervalTraceL_apply] at htr
      have hl : (⟨mesh (Fin.last (N + 1)),
          hmesh.isIntervalSubdivision.mem_Icc (Fin.last (N + 1))⟩ : Icc xl xr) =
          ⟨xr, right_mem_Icc.2 hlr.le⟩ := Subtype.ext hmesh.isIntervalSubdivision.apply_last
      rw [hl]
      exact congrArg Prod.snd htr
    · have hlt0 : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
      have hltl : m.val < N + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) fun h ↦ hml (Fin.ext h)
      let k : Fin N := ⟨m.val - 1, by omega⟩
      have hk : k.succ.castSucc = m := Fin.ext (by simp [k]; omega)
      simp only [← hk]
      exact intervalRepresentativeL_sourceBubbleH10_const_node hlr hβ₀ F hmesh k

/-- **Nodal preservation `u_h^{new}(x_m) = u(x_m)` for the Section 3 a posteriori solution**
under general linear boundary conditions (`0 ≤ m ≤ N + 1`, Theorem 1, line 246). -/
theorem intervalRepresentativeL_constCoeffBVPPosteriorSol_node {N : ℕ} {xl xr β₀ : ℝ}
    {f : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p)
    (m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr
      (constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf hmesh)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ =
    W1p.intervalRepresentativeL hlr u_w1p
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
  rw [constCoeffBVPPosteriorSol_def, map_add, ContinuousMap.add_apply,
    intervalRepresentativeL_p1BVPGalerkinSol_node_of_const_coeff hlr hβ₀ bcL bcR hbc hf hmesh hu m,
    intervalRepresentativeL_sourceBubbleH10_const_knot hlr hβ₀ F hmesh m, add_zero]

/-- **Remark 1 equivalence for general linear BCs (lines 304–307)**: when `\beta(x) = \beta_0 > 0`
is constant and `q(x) = 0`, `constCoeffBVPPosteriorSol` coincides identically with
`compactBVPFemSol`. -/
theorem constCoeffBVPPosteriorSol_eq_compactBVPFemSol {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf hmesh =
      compactBVPFemSol hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
        (fun _ _ ↦ le_rfl) bcL bcR hbc F hf hmesh := by
  have hbasis_w1p_eq : ∀ j : Fin (N + 2),
      modifiedBasisW1p hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh j =
      hatBasisW1p hlr hmesh j := by
    intro j
    apply W1p.ext_value
    apply Lp.ext
    have hderiv0 : deriv (fun _ : ℝ ↦ β₀) = fun _ ↦ (0 : ℝ) := deriv_const' β₀
    filter_upwards [value_modifiedBasisW1p_ae hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh j,
      value_hatBasisW1p_ae hlr hmesh j] with x h1 h2
    rw [h1, h2, modifiedHatBasisFunAll_def, hderiv0]
    ring
  have hbasis_eq : ∀ i : Fin (freeNodeCount bcL bcR N),
      modifiedBasisBVP hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh bcL bcR i =
      hatBasisBVP hlr hmesh bcL bcR i := fun i ↦
    Subtype.ext (by
      rw [modifiedBasisBVP_coe, hatBasisBVP_coe]; exact hbasis_w1p_eq (freeNodeIndex bcL bcR i))
  have hsub_eq :
      modifiedBVPTestSubmodule hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
        hmesh bcL bcR =
      p1BVPTestSubmodule hlr hmesh bcL bcR := by
    rw [modifiedBVPTestSubmodule_def, p1BVPTestSubmodule_def]
    congr 1
    ext v
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hbasis_eq i ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hbasis_eq i).symm ▸ hi⟩⟩
  have hlift_eq :
      compactBVPDirichletLift hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
        hmesh bcL bcR =
      p1BVPDirichletLift hlr hmesh bcL bcR := by
    rw [compactBVPDirichletLift_def, p1BVPDirichletLift_def, hbasis_w1p_eq 0,
      hbasis_w1p_eq (Fin.last (N + 1))]
  set ψf : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
  set uh_p1 := p1BVPGalerkinSol hlr hmesh bcL bcR (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl)
    (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc hf
  set uh_post := constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf hmesh
  set uh_comp := compactBVPFemSol hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
    (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
    (fun _ _ ↦ le_rfl) bcL bcR hbc F hf hmesh
  have hpost_eq : uh_post = uh_p1 + ψf :=
    constCoeffBVPPosteriorSol_def hlr hβ₀ bcL bcR hbc F hf hmesh
  have hψf_orth : ∀ w ∈ p1BVPTestSubmodule hlr hmesh bcL bcR,
      sturmLiouvilleBVPBilin hlr bcL bcR (const_memLp_top β₀) (const_memLp_top 0) ψf w.1 = 0 := by
    intro w hw
    rw [p1BVPTestSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, smul_eq_mul, hatBasisBVP_coe,
      const_coeff_bvp_bilin_hat_eq_zero_of_zero_nodes (β₀ := β₀) hlr bcL bcR hmesh ψf
        (intervalRepresentativeL_sourceBubbleH10_const_knot hlr hβ₀ F hmesh)
        (freeNodeIndex bcL bcR i),
      mul_zero]
  obtain ⟨hmem_g, hg_in⟩ := p1BVPGalerkinSol_sub_lift_mem hlr hmesh bcL bcR
    (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl) (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc hf
  obtain ⟨hmem_c, hc_in⟩ := compactBVPFemSol_sub_sourceBubble_lift_mem hlr hβ₀ (fun _ _ ↦ le_rfl)
    contDiffOn_const (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
    (fun _ _ ↦ le_rfl) bcL bcR hbc F hf hmesh
  have hc_in' : (⟨_, hmem_c⟩ : bvpTestSubmodule hlr bcL bcR) ∈
      p1BVPTestSubmodule hlr hmesh bcL bcR := hsub_eq ▸ hc_in
  have hd_eq : uh_post - uh_comp =
      (uh_p1 - p1BVPDirichletLift hlr hmesh bcL bcR) -
        (uh_comp - (ψf + compactBVPDirichletLift hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
          (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
          hmesh bcL bcR)) := by
    rw [hpost_eq, hlift_eq]; abel
  have hd_bvp : uh_post - uh_comp ∈ bvpTestSubmodule hlr bcL bcR := by
    rw [hd_eq]; exact Submodule.sub_mem _ hmem_g hmem_c
  have hd_in : (⟨uh_post - uh_comp, hd_bvp⟩ : bvpTestSubmodule hlr bcL bcR) ∈
      p1BVPTestSubmodule hlr hmesh bcL bcR := by
    have hsub_sub : (⟨uh_post - uh_comp, hd_bvp⟩ : bvpTestSubmodule hlr bcL bcR) =
        ⟨_, hmem_g⟩ - ⟨_, hmem_c⟩ := by
      ext1; simp only [Submodule.coe_sub]; exact hd_eq
    rw [hsub_sub]
    exact Submodule.sub_mem _ hg_in hc_in'
  have horth_d : ∀ w ∈ p1BVPTestSubmodule hlr hmesh bcL bcR,
      sturmLiouvilleBVPBilin hlr bcL bcR (const_memLp_top β₀) (const_memLp_top 0)
        (uh_post - uh_comp) w.1 = 0 := by
    intro w hw
    have hw_mod : w ∈ modifiedBVPTestSubmodule hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh bcL bcR :=
      hsub_eq.symm ▸ hw
    have hgal_p1 := p1BVPGalerkinSol_galerkin_eq hlr hmesh bcL bcR (const_memLp_top β₀) hβ₀
      (fun _ _ ↦ le_rfl) (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc hf hw
    have hgal_c := compactBVPFemSol_galerkin_eq hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
      (fun _ _ ↦ le_rfl) bcL bcR hbc F hf hmesh hw_mod
    dsimp only at hgal_c
    have hadd_post := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
      (map_add (sturmLiouvilleBVPBilin hlr bcL bcR (const_memLp_top β₀) (const_memLp_top 0))
        uh_p1 ψf)
    rw [add_apply, ← hpost_eq] at hadd_post
    have hsub_d := congrArg (fun L : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 →L[ℝ] ℝ ↦ L w.1)
      (map_sub (sturmLiouvilleBVPBilin hlr bcL bcR (const_memLp_top β₀) (const_memLp_top 0))
        uh_post uh_comp)
    rw [sub_apply] at hsub_d
    have hψw := hψf_orth w hw
    linarith [hgal_p1, hgal_c, hadd_post, hsub_d, hψw]
  have hbil_zero := horth_d ⟨uh_post - uh_comp, hd_bvp⟩ hd_in
  obtain ⟨α_coer, hα, hcoer⟩ := exists_coercive_const_sturmLiouvilleBVPBilin hlr
    (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl) (const_memLp_top 0) (fun _ _ ↦ le_rfl) hbc
  have hle := hcoer (uh_post - uh_comp) hd_bvp
  rw [hbil_zero] at hle
  have hd0 : uh_post - uh_comp = 0 := by
    by_contra hne
    have hpos : 0 < α_coer * ‖uh_post - uh_comp‖ ^ 2 :=
      mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hne))
    linarith
  exact sub_eq_zero.1 hd0

/-- **Third-order convergence of the Section 3 a posteriori FEM for general linear BCs**
(Theorem 1, lines 237–248): for `\beta(x) = \beta_0 > 0`, `q(x) = 0`, `f \in H^1(x_l, x_r)`, and
`u \in H^3(x_l, x_r)` solving `-\beta_0 u'' = f` under any well-posed linear boundary conditions
`bcL`, `bcR`, `u_h^{new}` satisfies `‖u - u_h^{new}‖_{H¹} ≤ C_{H¹} h²`,
`‖u - u_h^{new}‖_e ≤ C_e h²`, and `‖u - u_h^{new}‖_{L²} ≤ C_{L²} h³`, plus exact nodal values
`u_h^{new}(x_m) = u(x_m)` at all mesh nodes `0 ≤ m ≤ N + 1`. -/
theorem const_coeff_bvp_posterior_third_order_convergence {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (bcL bcR : EndpointBC) (hbc : IsWellPosedSLBC xl xr (fun _ ↦ 0) bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0) f
      (Wkp.firstOrder 2 u)) :
    let hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
    ∃ C_H1 > 0, ∃ C_e > 0, ∃ C_L2 > 0,
      ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
        (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
        ‖Wkp.firstOrder 2 u - constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh‖ ≤
          C_H1 * subdivisionMeshSize mesh ^ 2 ∧
        sturmLiouvilleBVPEnergyNorm hlr bcL bcR (fun _ ↦ β₀) (fun _ ↦ 0)
          (Wkp.firstOrder 2 u - constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh) ≤
          C_e * subdivisionMeshSize mesh ^ 2 ∧
        ‖Wkp.value 3 u -
            W1p.value (constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh)‖ ≤
          C_L2 * subdivisionMeshSize mesh ^ 3 ∧
        ∀ m : Fin (N + 2),
          W1p.intervalRepresentativeL hlr
            (constCoeffBVPPosteriorSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh)
            ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ =
          W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 u)
            ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
  dsimp only
  have hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    compact_bvp_fem_third_order_convergence hlr bcL bcR hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
      (fun _ _ ↦ le_rfl) hbc F hF u hu
  refine ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, fun {N} {mesh} hmesh ↦ ?_⟩
  rw [constCoeffBVPPosteriorSol_eq_compactBVPFemSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh]
  obtain ⟨h1, h2, h3⟩ := hconv hmesh
  refine ⟨h1, h2, h3, fun m ↦ ?_⟩
  rw [← constCoeffBVPPosteriorSol_eq_compactBVPFemSol hlr hβ₀ bcL bcR hbc F hf_lp hmesh]
  exact intervalRepresentativeL_constCoeffBVPPosteriorSol_node hlr hβ₀ bcL bcR hbc F hf_lp hmesh
    hu m

end GeneralConstantCoeffPosterior

/-! ### 2. Non-Vacuity Witnesses for Mixed Dirichlet–Neumann & Inhomogeneous Robin–Robin BCs -/

section GeneralBCExamples

private lemma exists_wkp_three_of_contDiff_gp {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3,
      Wkp.value 3 G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG, -⟩ := exists_wkp_three_of_contDiffOn hlr (hg.contDiffOn.of_le (by norm_num))
  exact ⟨G, hG⟩

private lemma exists_wkp_two_of_contDiff_gp {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG⟩ := exists_wkp_three_of_contDiff_gp hlr hg
  refine ⟨Wkp.lowerOrder 2 G, ?_⟩
  rw [← Wkp.value_lowerOrder_one, ← Wkp.firstOrder_one, ← Wkp.firstOrder_succ, Wkp.value_firstOrder]
  exact hG

private lemma exists_w1p_of_contDiff_gp {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG⟩ := exists_wkp_three_of_contDiff_gp hlr hg
  refine ⟨Wkp.firstOrder 2 G, ?_⟩
  rw [Wkp.value_firstOrder]
  exact hG

/-- **Mixed Dirichlet–Neumann joint witness for Theorem 1**
(`const_coeff_bvp_posterior_third_order_convergence`):
On `(0, 1)` with `\beta(x) = 1`, `q(x) = 0`, `bcL = .dirichlet 0` (`u(0) = 0`),
`bcR = .robin 0 0` (`u'(1) = 0`), and `u(x) = \sin(\pi x / 2)`, all hypotheses hold jointly,
yielding `O(h³)` `L²`, `O(h²)` `H¹`/energy convergence, and exact nodal values. -/
theorem example_general_bc_mixed_dirichlet_neumann_posterior :
    let uFun : ℝ → ℝ := fun x ↦ Real.sin ((Real.pi / 2) * x)
    let fFun : ℝ → ℝ := fun x ↦ (Real.pi / 2) ^ 2 * Real.sin ((Real.pi / 2) * x)
    let bcL : EndpointBC := .dirichlet 0
    let bcR : EndpointBC := .robin 0 0
    ∃ (hbc : IsWellPosedSLBC 0 1 (fun _ ↦ 0) bcL bcR)
      (U : Wkp volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2 3)
      (F : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
      (C_H1 C_e C_L2 : ℝ),
      0 < C_H1 ∧ 0 < C_e ∧ 0 < C_L2 ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0) ∧
      Wkp.value 3 U =ᵐ[volume.restrict (Ioo 0 1)] uFun ∧
      ∃ (hF_val : W1p.value F =ᵐ[volume.restrict (Ioo 0 1)] fFun),
        IsSturmLiouvilleBVPWeakSol (by norm_num : (0 : ℝ) < 1) bcL bcR (fun _ ↦ 1) (fun _ ↦ 0)
          fFun (Wkp.firstOrder 2 U) ∧
        ∀ N : ℕ,
          let mesh := uniformSubdivision 0 1 N
          let hmesh : Order.IsStrictIntervalSubdivision mesh 0 1 :=
            isStrictIntervalSubdivision_uniformSubdivision (by norm_num : (0 : ℝ) < 1) N
          let hf_lp : MemLp fFun 2 (volume.restrict (Ioo 0 1)) :=
            (Lp.memLp (W1p.value F)).ae_eq hF_val
          ‖Wkp.firstOrder 2 U -
              constCoeffBVPPosteriorSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                bcL bcR hbc F hf_lp hmesh‖ ≤
            C_H1 * subdivisionMeshSize mesh ^ 2 ∧
          sturmLiouvilleBVPEnergyNorm (by norm_num : (0 : ℝ) < 1) bcL bcR (fun _ ↦ 1) (fun _ ↦ 0)
            (Wkp.firstOrder 2 U -
              constCoeffBVPPosteriorSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                bcL bcR hbc F hf_lp hmesh) ≤
            C_e * subdivisionMeshSize mesh ^ 2 ∧
          ‖Wkp.value 3 U -
              W1p.value (constCoeffBVPPosteriorSol (by norm_num : (0 : ℝ) < 1)
                (by norm_num : (0 : ℝ) < 1) bcL bcR hbc F hf_lp hmesh)‖ ≤
            C_L2 * subdivisionMeshSize mesh ^ 3 := by
  dsimp only
  have h01 : (0 : ℝ) < 1 := by norm_num
  let uFun : ℝ → ℝ := fun x ↦ Real.sin ((Real.pi / 2) * x)
  let fFun : ℝ → ℝ := fun x ↦ (Real.pi / 2) ^ 2 * Real.sin ((Real.pi / 2) * x)
  let bcL : EndpointBC := .dirichlet 0
  let bcR : EndpointBC := .robin 0 0
  have hbc : IsWellPosedSLBC 0 1 (fun _ ↦ 0) bcL bcR := by
    rw [isWellPosedSLBC_def]
    exact ⟨le_rfl, le_rfl, Or.inl rfl⟩
  have hu_nontriv : ∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [uFun]
    have hpos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have harg : (Real.pi / 2) * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    rw [harg]; exact hpos.ne'
  have hu_cd : ContDiff ℝ ⊤ uFun :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf_cd : ContDiff ℝ ⊤ fFun :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  obtain ⟨U, hU_val, _⟩ :=
    exists_wkp_three_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
  obtain ⟨F, hF_val⟩ := exists_w1p_of_contDiff_gp h01 hf_cd
  have hdu_formula : ∀ x : ℝ, HasDerivAt uFun (Real.cos ((Real.pi / 2) * x) * (Real.pi / 2)) x :=
    fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
      have hcomp := (Real.hasDerivAt_sin ((Real.pi / 2) * x)).comp x hlin
      rw [show Real.sin ∘ (fun t ↦ (Real.pi / 2) * t) = uFun from rfl] at hcomp
      exact hcomp
  have hbcL : uFun 0 = 0 := by simp [uFun]
  have hbcR : (1 : ℝ) * derivWithin uFun (Icc 0 1) 1 + 0 * uFun 1 = 0 := by
    have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 h01.le
    have huniq := uniqueDiffOn_Icc h01 1 hmem
    have hdw : derivWithin uFun (Icc 0 1) 1 = (Real.pi / 2) * Real.cos (Real.pi / 2) := by
      rw [(hdu_formula 1).hasDerivWithinAt.derivWithin huniq, mul_one]; ring
    rw [hdw, Real.cos_pi_div_two]; ring
  have hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      fFun x = -deriv (fun t ↦ (1 : ℝ) * deriv uFun t) x + (0 : ℝ) * uFun x := by
    intro x _
    have hd1 : deriv uFun = fun t ↦ Real.cos ((Real.pi / 2) * t) * (Real.pi / 2) :=
      funext fun t ↦ (hdu_formula t).deriv
    have hd2 : deriv (fun t ↦ (1 : ℝ) * deriv uFun t) x =
        -Real.sin ((Real.pi / 2) * x) * (Real.pi / 2) ^ 2 := by
      rw [hd1]
      have hlin : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
      have hcos := (Real.hasDerivAt_cos ((Real.pi / 2) * x)).comp x hlin
      rw [show Real.cos ∘ (fun t ↦ (Real.pi / 2) * t) =
          fun t ↦ Real.cos ((Real.pi / 2) * t) from rfl] at hcos
      have h1 : HasDerivAt (fun t ↦ (1 : ℝ) * (Real.cos ((Real.pi / 2) * t) * (Real.pi / 2)))
          (1 * ((-Real.sin ((Real.pi / 2) * x) * (Real.pi / 2)) * (Real.pi / 2))) x :=
        (hcos.mul_const (Real.pi / 2)).const_mul 1
      rw [h1.deriv]; ring
    rw [hd2]; dsimp only [fFun, uFun]; ring
  have hu_weak : IsSturmLiouvilleBVPWeakSol h01 bcL bcR (fun _ ↦ 1) (fun _ ↦ 0)
      fFun (Wkp.firstOrder 2 U) :=
    isSturmLiouvilleBVPWeakSol_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
      hbcL hbcR contDiffOn_const continuousOn_const hode (by rwa [Wkp.value_firstOrder])
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    const_coeff_bvp_posterior_third_order_convergence h01 h01 bcL bcR hbc F hF_val U hu_weak
  refine ⟨hbc, U, F, C_H1, C_e, C_L2, hC_H1, hC_e, hC_L2, hu_nontriv,
    hU_val, hF_val, hu_weak, fun N ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hconv (isStrictIntervalSubdivision_uniformSubdivision h01 N)
  exact ⟨h1, h2, h3⟩

/-- **Inhomogeneous Robin–Robin variable-coefficient joint witness for Theorem 2**
(`compact_bvp_fem_third_order_convergence`):
On `(0, 1)` with `\beta(x) = 1 + x` (`\beta(x) \ge 1 > 0`), `q(x) = 1`, `bcL = .robin 1 0`
(`-\beta(0) u'(0) + u(0) = 0`), `bcR = .robin 1 (3 e)` (`\beta(1) u'(1) + u(1) = 3 e`),
exact solution `u(x) = e^x`, and `f(x) = -(1 + x) e^x`, all hypotheses hold jointly, yielding
`O(h³)` `L²` and `O(h²)` `H¹`/energy convergence. -/
theorem example_general_bc_inhomogeneous_robin_compact :
    let βFun : ℝ → ℝ := fun x ↦ 1 + x
    let qFun : ℝ → ℝ := fun _ ↦ 1
    let uFun : ℝ → ℝ := fun x ↦ Real.exp x
    let fFun : ℝ → ℝ := fun x ↦ -(1 + x) * Real.exp x
    let bcL : EndpointBC := .robin 1 0
    let bcR : EndpointBC := .robin 1 (3 * Real.exp 1)
    ∃ (hbc : IsWellPosedSLBC 0 1 qFun bcL bcR)
      (B : Wkp volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2 2)
      (Q : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
      (F : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
      (U : Wkp volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2 3)
      (C_H1 C_e C_L2 : ℝ),
      0 < C_H1 ∧ 0 < C_e ∧ 0 < C_L2 ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0) ∧
      ∃ (hB_val : Wkp.value 2 B =ᵐ[volume.restrict (Ioo 0 1)] βFun)
        (hQ_val : W1p.value Q =ᵐ[volume.restrict (Ioo 0 1)] qFun)
        (hF_val : W1p.value F =ᵐ[volume.restrict (Ioo 0 1)] fFun),
        Wkp.value 3 U =ᵐ[volume.restrict (Ioo 0 1)] uFun ∧
        IsSturmLiouvilleBVPWeakSol (by norm_num : (0 : ℝ) < 1) bcL bcR βFun qFun fFun
          (Wkp.firstOrder 2 U) ∧
        ∀ N : ℕ,
          let mesh := uniformSubdivision 0 1 N
          let hmesh : Order.IsStrictIntervalSubdivision mesh 0 1 :=
            isStrictIntervalSubdivision_uniformSubdivision (by norm_num : (0 : ℝ) < 1) N
          let hf_lp : MemLp fFun 2 (volume.restrict (Ioo 0 1)) :=
            (Lp.memLp (W1p.value F)).ae_eq hF_val
          let sol := compactBVPFemSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
            (fun x hx ↦ show (1 : ℝ) ≤ βFun x from by dsimp only [βFun]; linarith [hx.1])
            ((contDiff_const.add contDiff_id : ContDiff ℝ ⊤ βFun).contDiffOn.of_le le_top)
            ⟨B, hB_val⟩ continuousOn_const ⟨Q, hQ_val⟩ (fun _ _ ↦ zero_le_one)
            bcL bcR hbc F hf_lp hmesh
          ‖Wkp.firstOrder 2 U - sol‖ ≤ C_H1 * subdivisionMeshSize mesh ^ 2 ∧
          sturmLiouvilleBVPEnergyNorm (by norm_num : (0 : ℝ) < 1) bcL bcR βFun qFun
            (Wkp.firstOrder 2 U - sol) ≤ C_e * subdivisionMeshSize mesh ^ 2 ∧
          ‖Wkp.value 3 U - W1p.value sol‖ ≤ C_L2 * subdivisionMeshSize mesh ^ 3 := by
  dsimp only
  have h01 : (0 : ℝ) < 1 := by norm_num
  let βFun : ℝ → ℝ := fun x ↦ 1 + x
  let qFun : ℝ → ℝ := fun _ ↦ 1
  let uFun : ℝ → ℝ := fun x ↦ Real.exp x
  let fFun : ℝ → ℝ := fun x ↦ -(1 + x) * Real.exp x
  let bcL : EndpointBC := .robin 1 0
  let bcR : EndpointBC := .robin 1 (3 * Real.exp 1)
  have hbc : IsWellPosedSLBC 0 1 qFun bcL bcR := by
    rw [isWellPosedSLBC_def]
    exact ⟨zero_le_one, zero_le_one, Or.inr (Or.inr (Or.inl zero_lt_one))⟩
  have hu_nontriv : ∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0 :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (Real.exp_pos _).ne'⟩
  have hβ_cd : ContDiff ℝ ⊤ βFun := contDiff_const.add contDiff_id
  have hq_cd : ContDiff ℝ ⊤ qFun := contDiff_const
  have hu_cd : ContDiff ℝ ⊤ uFun := Real.contDiff_exp
  have hf_cd : ContDiff ℝ ⊤ fFun :=
    ((contDiff_const.add contDiff_id).neg).mul Real.contDiff_exp
  obtain ⟨B, hB_val⟩ := exists_wkp_two_of_contDiff_gp h01 hβ_cd
  obtain ⟨Q, hQ_val⟩ := exists_w1p_of_contDiff_gp h01 hq_cd
  obtain ⟨F, hF_val⟩ := exists_w1p_of_contDiff_gp h01 hf_cd
  obtain ⟨U, hU_val, _⟩ :=
    exists_wkp_three_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
  have hbcL : -βFun 0 * derivWithin uFun (Icc 0 1) 0 + 1 * uFun 0 = 0 := by
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 h01.le
    have huniq := uniqueDiffOn_Icc h01 0 hmem
    have hdw : derivWithin uFun (Icc 0 1) 0 = Real.exp 0 :=
      (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin huniq
    simp only [βFun, uFun, hdw, Real.exp_zero]; ring
  have hbcR : βFun 1 * derivWithin uFun (Icc 0 1) 1 + 1 * uFun 1 = 3 * Real.exp 1 := by
    have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 h01.le
    have huniq := uniqueDiffOn_Icc h01 1 hmem
    have hdw : derivWithin uFun (Icc 0 1) 1 = Real.exp 1 :=
      (Real.hasDerivAt_exp 1).hasDerivWithinAt.derivWithin huniq
    simp only [βFun, uFun, hdw]; ring
  have hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      fFun x = -deriv (fun t ↦ βFun t * deriv uFun t) x + qFun x * uFun x := by
    intro x _
    have hdu : deriv uFun = Real.exp := funext fun t ↦ (Real.hasDerivAt_exp t).deriv
    have hprod : HasDerivAt (fun t ↦ (1 + t) * Real.exp t)
        (1 * Real.exp x + (1 + x) * Real.exp x) x :=
      ((hasDerivAt_id x).const_add 1).mul (Real.hasDerivAt_exp x)
    have hd_flux : deriv (fun t ↦ βFun t * deriv uFun t) x =
        Real.exp x + (1 + x) * Real.exp x := by
      rw [hdu]; dsimp only [βFun]; simpa only [one_mul] using hprod.deriv
    rw [hd_flux]
    dsimp only [fFun, qFun, uFun]; ring
  have hu_weak : IsSturmLiouvilleBVPWeakSol h01 bcL bcR βFun qFun fFun (Wkp.firstOrder 2 U) :=
    isSturmLiouvilleBVPWeakSol_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
      hbcL hbcR (hβ_cd.contDiffOn.of_le le_top) continuousOn_const hode
      (by rwa [Wkp.value_firstOrder])
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    compact_bvp_fem_third_order_convergence h01 bcL bcR (by norm_num : (0 : ℝ) < 1)
      (fun x hx ↦ by dsimp only [βFun]; linarith [hx.1]) (hβ_cd.contDiffOn.of_le le_top)
      ⟨B, hB_val⟩ continuousOn_const ⟨Q, hQ_val⟩ (fun _ _ ↦ zero_le_one) hbc F hF_val U hu_weak
  refine ⟨hbc, B, Q, F, U, C_H1, C_e, C_L2, hC_H1, hC_e, hC_L2, hu_nontriv,
    hB_val, hQ_val, hF_val, hU_val, hu_weak, fun N ↦ ?_⟩
  exact hconv (isStrictIntervalSubdivision_uniformSubdivision h01 N)

end GeneralBCExamples

end Papers.arxiv_2108_06627

end
