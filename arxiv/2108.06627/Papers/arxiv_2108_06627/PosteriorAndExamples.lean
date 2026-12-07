module

public import Papers.arxiv_2108_06627.ClassicalFEM
public import Papers.arxiv_2108_06627.CompactMethod
public import Papers.arxiv_2108_06627.SturmLiouville

import Papers.arxiv_2108_06627.CompactConvergence
import Papers.arxiv_2108_06627.Interpolation
import Papers.arxiv_2108_06627.IntervalBridges
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Constant-Coefficient A Posteriori Method (Theorem 1), Remark 1, and Numerical Examples

Formalization of Sections 3 and 5 and Remark 1 of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627):

* **Section 3 (lines 218–248)**:
  * Nodal exactness of the classical `P¹` Galerkin FEM solution when `\beta(x) = \beta_0 > 0`
    is constant and `q(x) = 0` (`p1GalerkinSol_eq_nodalP1InterpH10_of_const_coeff`,
    `intervalRepresentativeL_p1GalerkinSol_node_of_const_coeff`).
  * A posteriori third-order correction `constCoeffPosteriorSol` (`u_h^{new} = u_h + \psi_f`,
    line 240) preserving exact nodal values (`intervalRepresentativeL_constCoeffPosteriorSol_node`)
    and achieving `O(h^3)` `L^2` and `O(h^2)` `H^1`/energy accuracy
    (`const_coeff_posterior_third_order_convergence`, Theorem 1).
* **Section 4 Remark 1 (lines 304–307)**:
  * Exact coincidence `constCoeffPosteriorSol_eq_compactFemSol` between the Section 3 a posteriori
    corrected solution and the Section 4 variable-coefficient compact FEM solution when
    `\beta(x) = \beta_0` and `q(x) = 0`.
* **Section 5 (Examples 5.1 & 5.2, lines 421–559)**:
  * Joint intended-domain witnesses verifying all standing and theorem hypotheses simultaneously
    on Example 5.1 (`u(x) = \sin(k x)`, `\beta = 1`, `q = 0`, `k = m\pi`, covering `5\pi, 50\pi`)
    and Example 5.2 (`u(x) = \sin(k_1 x)\cos(k_2 x)`, `\beta(x) = e^x`, `q(x) = x^2`,
    covering `(5\pi, 0), (50\pi, 0), (5\pi, 5\pi), (50\pi, 50\pi)`).
* **Compiled formalization notes witnesses (`README.md#formalization-notes`)**:
  * Counterexample `erratum_section2_global_h_hat_not_continuous` showing that dividing by global
    `h` on a non-uniform mesh (Section 2, lines 180–185) produces a jump `1/3 \neq 1`.
  * Counterexample `erratum_section3_raw_l2_source_not_continuous` showing that raw
    `f \in L^2 \setminus H^1` in Theorem 1 (line 238) produces a jump `1/8 \neq 0` at `x = 1/2`.
  * Counterexample `erratum_section4_inhomogeneous_basis_not_linear` showing that including the
    inhomogeneous `-(1/2)(f/\beta)b_h` term inside `\phi_i^{new}` in Section 4 (line 286) scales
    the source bubble `\psi_f` by `c` rather than `1` and therefore fails to represent `\psi_f`
    when `f \equiv 1`.

## Main declarations

* `constCoeffPosteriorSol`, `p1GalerkinSol_eq_nodalP1InterpH10_of_const_coeff`,
  `intervalRepresentativeL_p1GalerkinSol_node_of_const_coeff`,
  `intervalRepresentativeL_constCoeffPosteriorSol_node`,
  `constCoeffPosteriorSol_eq_compactFemSol`, `const_coeff_posterior_third_order_convergence`,
  `example_5_1_poisson_sine`, `example_5_2_variable_coeff_sincos`,
  `erratum_section2_global_h_hat_not_continuous`,
  `erratum_section3_raw_l2_source_not_continuous`,
  `erratum_section4_inhomogeneous_basis_not_linear`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 3
  (lines 218–248), Remark 1 (lines 304–307), and Section 5 (lines 421–559).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Section 3 Nodal Exactness, A Posteriori Correction, Remark 1, and Theorem 1 -/

section ConstantCoeffPosterior

/-- Constant functions on `(xl, xr)` lie in `L^∞(xl, xr)`. -/
lemma const_memLp_top {xl xr : ℝ} (c : ℝ) :
    MemLp (fun _ : ℝ ↦ c) ∞ (volume.restrict (Ioo xl xr)) :=
  memLp_const c

/-- Constant functions on `(xl, xr)` admit an `H^2(xl, xr)` representative. -/
lemma exists_wkp_two_const {xl xr : ℝ} (hlr : xl < xr) (c : ℝ) :
    ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] fun _ ↦ c := by
  obtain ⟨U, hU, -⟩ := exists_wkp_three_of_contDiffOn hlr (contDiffOn_const (c := c))
  refine ⟨Wkp.lowerOrder 2 U, ?_⟩
  rw [← Wkp.value_lowerOrder_one, ← Wkp.firstOrder_one, ← Wkp.firstOrder_succ, Wkp.value_firstOrder]
  exact hU

/-- Constant functions on `(xl, xr)` admit an `H^1(xl, xr)` representative. -/
lemma exists_w1p_const {xl xr : ℝ} (hlr : xl < xr) (c : ℝ) :
    ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] fun _ ↦ c := by
  obtain ⟨U, hU, -⟩ := exists_wkp_three_of_contDiffOn hlr (contDiffOn_const (c := c))
  refine ⟨Wkp.firstOrder 2 U, ?_⟩
  rw [Wkp.value_firstOrder]
  exact hU

private lemma integrable_mul_l2_top {xl xr : ℝ} {c : ℝ → ℝ}
    (hc : MemLp c ∞ (volume.restrict (Ioo xl xr)))
    (u v : Lp ℝ 2 (volume.restrict (Ioo xl xr))) :
    IntegrableOn (fun x ↦ c x * (u x * v x)) (Ioo xl xr) volume := by
  have huv : MemLp (fun x ↦ u x * v x) 1 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := 2) (q := 2) (r := 1) (Lp.memLp u) (Lp.memLp v)
  have hcuv : MemLp (fun x ↦ c x * (u x * v x)) 1 (volume.restrict (Ioo xl xr)) :=
    MemLp.fun_mul (p := ∞) (q := 1) (r := 1) hc huv
  exact memLp_one_iff_integrable.mp hcuv

private lemma const_coeff_bilin_hat_eq_zero_of_zero_nodes {N : ℕ} {xl xr β₀ : ℝ}
    (hlr : xl < xr) {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hw_nodes : ∀ m : Fin (N + 2),
      W1p.intervalRepresentativeL hlr w.1 ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0)
    (i : Fin N) :
    sturmLiouvilleBilinH10 (const_memLp_top (xl := xl) (xr := xr) β₀)
      (const_memLp_top (xl := xl) (xr := xr) 0) w (hatBasisH10 hlr hmesh i) = 0 := by
  rw [sturmLiouvilleBilinH10_apply]
  have hint : IntegrableOn (fun x ↦
      β₀ * (W1p.gradient w.1 x * W1p.gradient (hatBasisH10 hlr hmesh i).1 x) +
        0 * (W1p.value w.1 x * W1p.value (hatBasisH10 hlr hmesh i).1 x)) (Ioo xl xr) volume :=
    (integrable_mul_l2_top (const_memLp_top β₀) (W1p.gradient w.1)
      (W1p.gradient (hatBasisH10 hlr hmesh i).1)).add
      (integrable_mul_l2_top (const_memLp_top 0) (W1p.value w.1)
        (W1p.value (hatBasisH10 hlr hmesh i).1))
  rw [setIntegral_Ioo_eq_sum_cell_integral hmesh hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk_lt := hmesh.apply_castSucc_lt_succ k
  have hk_Ioo : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  set c_ik : ℝ :=
    if i.succ.castSucc = k.castSucc then
      linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 0
    else if i.succ.castSucc = k.succ then
      linearLagrangeShapeDeriv (mesh k.castSucc) (mesh k.succ) 1
    else 0
  have hae : (fun x ↦
      β₀ * (W1p.gradient w.1 x * W1p.gradient (hatBasisH10 hlr hmesh i).1 x) +
        0 * (W1p.value w.1 x * W1p.value (hatBasisH10 hlr hmesh i).1 x)) =ᵐ[
      volume.restrict (Ioo (mesh k.castSucc) (mesh k.succ))]
      fun x ↦ (β₀ * c_ik) * W1p.gradient w.1 x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_Ioo
      (gradient_hatBasisH10_ae hlr hmesh i),
      ae_restrict_mem measurableSet_Ioo] with x hg hx
    rw [hg, globalHatBasisDeriv_eq_of_mem_Ioo hmesh.strictMono i.succ.castSucc hx]
    dsimp only [c_ik]; ring
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hk_lt.le,
    W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr w.1
      ⟨mesh k.castSucc, hmesh.isIntervalSubdivision.mem_Icc k.castSucc⟩
      ⟨mesh k.succ, hmesh.isIntervalSubdivision.mem_Icc k.succ⟩,
    hw_nodes k.succ, hw_nodes k.castSucc, sub_self, mul_zero]

private lemma intervalRepresentativeL_nodalP1InterpH10_knot {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {w : ℝ → ℝ} (hwxl : w xl = 0) (hwxr : w xr = 0) (m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr
      (nodalP1InterpH10 hlr hmesh w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = w (mesh m) := by
  rw [nodalP1InterpH10_def, Submodule.coe_sum, map_sum, ContinuousMap.sum_apply]
  simp only [Submodule.coe_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    intervalRepresentativeL_hatBasisH10, globalHatBasis_knot hmesh.strictMono]
  by_cases hm0 : m = 0
  · subst hm0
    rw [hmesh.isIntervalSubdivision.apply_zero, hwxl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.succ.castSucc ≠ (0 : Fin (N + 2)) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
  · by_cases hml : m = Fin.last (N + 1)
    · subst hml
      rw [hmesh.isIntervalSubdivision.apply_last, hwxr]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.succ.castSucc ≠ Fin.last (N + 1) := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv
        omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero]
    · have hlt0 : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
      have hltl : m.val < N + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) fun h ↦ hml (Fin.ext h)
      let i0 : Fin N := ⟨m.val - 1, by omega⟩
      have hi0 : i0.succ.castSucc = m := Fin.ext (by simp [i0]; omega)
      rw [Finset.sum_eq_single i0]
      · simp only [hi0, ↓reduceIte, mul_one]
      · intro i _ hne
        have hne' : i.succ.castSucc ≠ m := fun h ↦
          hne (Fin.succ_injective _ (Fin.castSucc_injective _ (h.trans hi0.symm)))
        rw [ite_eq_right (fun h ↦ absurd h hne'), mul_zero]
      · intro hi_mem
        exact absurd (Finset.mem_univ i0) hi_mem

/-- **Exact nodal coincidence `u_h = u_h^I` for constant coefficients** (`\beta(x) = \beta_0 > 0`,
`q(x) = 0`, Section 3, line 226): the classical `P¹` Galerkin solution equals the nodal `P¹`
interpolant of the exact solution `u`. -/
theorem p1GalerkinSol_eq_nodalP1InterpH10_of_const_coeff {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p) :
    let hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
    let hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
    let u_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le x)
    p1GalerkinSol hlr hmesh hβ_inf hβ₀ (fun _ _ ↦ le_rfl) hq_inf (fun _ _ ↦ le_rfl) hf =
      nodalP1InterpH10 hlr hmesh u_rep := by
  dsimp only
  set hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
  set hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
  set u_rep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le x)
  let hcoer := isCoercive_sturmLiouvilleBilinH10 hβ_inf hq_inf hβ₀ (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
  let _ := completeSpace_p1DirichletSubmodule hlr hmesh
  let u₀ : W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 := ⟨u_w1p, (isSturmLiouvilleWeakSol_iff.1 hu).1⟩
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
    (isSturmLiouvilleWeakSol_iff.1 hu).1
  rw [W1p.intervalTraceL_apply] at htr
  have huxl : u_rep xl = 0 := by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le)]
    exact congrArg Prod.fst htr
  have huxr : u_rep xr = 0 := by
    dsimp only [u_rep]
    rw [projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le)]
    exact congrArg Prod.snd htr
  have hdiff_nodes : ∀ m : Fin (N + 2),
      W1p.intervalRepresentativeL hlr (u₀ - nodalP1InterpH10 hlr hmesh u_rep).1
        ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0 := by
    intro m
    rw [Submodule.coe_sub, map_sub, ContinuousMap.sub_apply,
      intervalRepresentativeL_nodalP1InterpH10_knot hlr hmesh huxl huxr m]
    have hm : u_rep (mesh m) = W1p.intervalRepresentativeL hlr u_w1p
        ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
      dsimp only [u_rep]
      rw [projIcc_of_mem hlr.le (hmesh.isIntervalSubdivision.mem_Icc m)]
    rw [← hm, sub_self]
  have horth_basis : ∀ i : Fin N,
      sturmLiouvilleBilinH10 hβ_inf hq_inf (nodalP1InterpH10 hlr hmesh u_rep)
        (hatBasisH10 hlr hmesh i) = sturmLiouvilleLoad hf (hatBasisH10 hlr hmesh i) := by
    intro i
    have hdiff_zero := const_coeff_bilin_hat_eq_zero_of_zero_nodes (β₀ := β₀) hlr hmesh
      (u₀ - nodalP1InterpH10 hlr hmesh u_rep) hdiff_nodes i
    have hu_eq := ((isSturmLiouvilleWeakSol_iff_bilinH10 hβ_inf hq_inf hf).1 hu).2
      (hatBasisH10 hlr hmesh i)
    rw [map_sub, sub_apply, sub_eq_zero] at hdiff_zero
    exact hdiff_zero.symm.trans hu_eq
  have horth_all : ∀ w ∈ p1DirichletSubmodule hlr hmesh,
      sturmLiouvilleBilinH10 hβ_inf hq_inf (nodalP1InterpH10 hlr hmesh u_rep) w =
        sturmLiouvilleLoad hf w := by
    intro w hw
    rw [p1DirichletSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (horth_basis i)
  have hgal := hcoer.eq_galerkinSolution (p1DirichletSubmodule hlr hmesh)
    (u_W := ⟨nodalP1InterpH10 hlr hmesh u_rep,
      nodalP1InterpH10_mem_p1DirichletSubmodule hlr hmesh u_rep⟩) horth_all
  exact (congrArg Subtype.val hgal).symm

/-- **Nodal exactness `u_h(x_j) = u(x_j)` for constant coefficients** (`\beta(x) = \beta_0 > 0`,
`q(x) = 0`, Section 3, line 221): the continuous representative of `p1GalerkinSol` equals the
continuous representative of the exact solution `u` at every interior node `x_j`. -/
theorem intervalRepresentativeL_p1GalerkinSol_node_of_const_coeff {N : ℕ} {xl xr β₀ : ℝ}
    {f : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p)
    (j : Fin N) :
    let hβ_inf : MemLp (fun _ : ℝ ↦ β₀) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top β₀
    let hq_inf : MemLp (fun _ : ℝ ↦ (0 : ℝ)) ∞ (volume.restrict (Ioo xl xr)) := const_memLp_top 0
    W1p.intervalRepresentativeL hlr
      (p1GalerkinSol hlr hmesh hβ_inf hβ₀ (fun _ _ ↦ le_rfl) hq_inf (fun _ _ ↦ le_rfl) hf :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ =
    W1p.intervalRepresentativeL hlr u_w1p
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ := by
  dsimp only
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
    (isSturmLiouvilleWeakSol_iff.1 hu).1
  rw [W1p.intervalTraceL_apply] at htr
  have huxl : W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le xl) = 0 := by
    rw [projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le)]
    exact congrArg Prod.fst htr
  have huxr : W1p.intervalRepresentativeL hlr u_w1p (projIcc xl xr hlr.le xr) = 0 := by
    rw [projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le)]
    exact congrArg Prod.snd htr
  rw [p1GalerkinSol_eq_nodalP1InterpH10_of_const_coeff hlr hβ₀ hf hmesh hu,
    intervalRepresentativeL_nodalP1InterpH10_knot hlr hmesh huxl huxr j.succ.castSucc,
    projIcc_of_mem hlr.le (hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc)]

/-- **A posteriori third-order finite element solution** `u_h^{new} = u_h + \psi_f` for constant
coefficient `\beta(x) = \beta_0 > 0` and `q(x) = 0` (Section 3, line 240). -/
@[expose] def constCoeffPosteriorSol {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  p1GalerkinSol hlr hmesh (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl)
      (const_memLp_top 0) (fun _ _ ↦ le_rfl) hf +
    sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) F hmesh

/-- Definitional unfolding of `constCoeffPosteriorSol`. -/
theorem constCoeffPosteriorSol_def {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    constCoeffPosteriorSol hlr hβ₀ F hf hmesh =
      p1GalerkinSol hlr hmesh (const_memLp_top β₀) hβ₀ (fun _ _ ↦ le_rfl)
        (const_memLp_top 0) (fun _ _ ↦ le_rfl) hf +
      sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) F hmesh :=
  rfl

/-- At every interior node `x_j = mesh j.succ.castSucc`, the continuous representative of
`sourceBubbleH10` vanishes when `\beta(x) = \beta_0 > 0`. -/
theorem intervalRepresentativeL_sourceBubbleH10_const_node {N : ℕ} {xl xr β₀ : ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (j : Fin N) :
    W1p.intervalRepresentativeL hlr
      (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) F hmesh :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ = 0 := by
  set fRep : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hlr F (projIcc xl xr hlr.le x)
  have hf_cont : ContinuousOn fRep (Ioo xl xr) :=
    ((W1p.intervalRepresentativeL hlr F).continuous.comp continuous_projIcc).continuousOn
  have hsb_cont : ContinuousOn (sourceBubbleFun (fun _ ↦ β₀) fRep mesh) (Ioo xl xr) := by
    have hfun : sourceBubbleFun (fun _ ↦ β₀) fRep mesh =
        fun x ↦ -(1 / 2) * (fRep x / β₀) * subdivisionCellBubble mesh x :=
      funext fun x ↦ sourceBubbleFun_def _ _ _ x
    rw [hfun]
    exact ((continuousOn_const.mul (hf_cont.div_const β₀)).mul
      ((continuous_subdivisionCellBubble mesh).continuousOn))
  have hae : W1p.value (sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) F hmesh :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)]
      sourceBubbleFun (fun _ ↦ β₀) fRep mesh :=
    value_sourceBubbleH10_ae hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) (W1p.value_ae_eq_intervalRepresentativeL hlr F) hmesh
  have heq_Ioo := eqOn_intervalRepresentativeL_of_continuousOn hlr hsb_cont hae
  have hj_mem : mesh j.succ.castSucc ∈ Ioo xl xr := by
    rw [← hmesh.isIntervalSubdivision.apply_zero, ← hmesh.isIntervalSubdivision.apply_last]
    exact ⟨hmesh.strictMono (Fin.lt_def.mpr (by simp)),
      hmesh.strictMono (Fin.lt_def.mpr (by simp [Fin.val_last]))⟩
  have h1 := heq_Ioo hj_mem
  dsimp only at h1
  rw [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hj_mem)] at h1
  rw [← h1, sourceBubbleFun_def, subdivisionCellBubble_node hmesh.strictMono j.succ.castSucc]
  ring

/-- **Nodal preservation `u_h^{new}(x_j) = u(x_j)` for the Section 3 a posteriori solution**
(Theorem 1, line 246): adding the bubble correction `-(1/(2\beta_0)) b_h(x) f(x)` preserves every
nodal value `u_h^{new}(x_j) = u_h(x_j) = u(x_j)`. -/
theorem intervalRepresentativeL_constCoeffPosteriorSol_node {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p)
    (j : Fin N) :
    W1p.intervalRepresentativeL hlr
      (constCoeffPosteriorSol hlr hβ₀ F hf hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ =
    W1p.intervalRepresentativeL hlr u_w1p
      ⟨mesh j.succ.castSucc, hmesh.isIntervalSubdivision.mem_Icc j.succ.castSucc⟩ := by
  rw [constCoeffPosteriorSol_def, Submodule.coe_add, map_add, ContinuousMap.add_apply,
    intervalRepresentativeL_p1GalerkinSol_node_of_const_coeff hlr hβ₀ hf hmesh hu j,
    intervalRepresentativeL_sourceBubbleH10_const_node hlr hβ₀ F hmesh j, add_zero]

private lemma galerkinSolution_val_eq_of_submodule_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₁ W₂ : Submodule ℝ H) [CompleteSpace W₁] [CompleteSpace W₂]
    (hW : W₂ = W₁) (L₁ L₂ : StrongDual ℝ H)
    (hL : ∀ w ∈ W₁, L₂ w = L₁ w) :
    ((hB.galerkinSolution W₂ L₂ : W₂) : H) = (hB.galerkinSolution W₁ L₁ : W₁) := by
  have hmem : ((hB.galerkinSolution W₁ L₁ : W₁) : H) ∈ W₂ :=
    hW ▸ (hB.galerkinSolution W₁ L₁).2
  refine (congrArg Subtype.val (hB.eq_galerkinSolution W₂ (ℓ := L₂)
    (u_W := ⟨(hB.galerkinSolution W₁ L₁ : W₁), hmem⟩) fun w hw ↦ ?_)).symm
  have hw1 : w ∈ W₁ := hW ▸ hw
  rw [hL w hw1]
  exact hB.apply_galerkinSolution_eq W₁ L₁ hw1

/-- **Remark 1 equivalence (lines 304–307)**: when `\beta(x) = \beta_0 > 0` is constant and
`q(x) = 0`, the Section 3 a posteriori solution `constCoeffPosteriorSol` coincides identically
with the Section 4 compact variable-coefficient FEM solution `compactFemSol`. -/
theorem constCoeffPosteriorSol_eq_compactFemSol {N : ℕ} {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) :
    constCoeffPosteriorSol hlr hβ₀ F hf hmesh =
      compactFemSol hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
        (fun _ _ ↦ le_rfl) F hf hmesh := by
  have hbasis_eq : ∀ i : Fin N,
      modifiedBasisH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh i =
      hatBasisH10 hlr hmesh i := by
    intro i
    apply Subtype.ext
    apply W1p.ext_value
    apply Lp.ext
    have hderiv0 : deriv (fun _ : ℝ ↦ β₀) = fun _ ↦ (0 : ℝ) := deriv_const' β₀
    filter_upwards [value_modifiedBasisH10_ae hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh i,
      value_hatBasisH10_ae hlr hmesh i] with x h1 h2
    rw [h1, h2, modifiedHatBasisFun_def, hderiv0]
    ring
  have hsub_eq :
      modifiedDirichletSubmodule hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
        (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh =
      p1DirichletSubmodule hlr hmesh := by
    rw [modifiedDirichletSubmodule_def, p1DirichletSubmodule_def]
    congr 1
    ext v
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hbasis_eq i ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hbasis_eq i).symm ▸ hi⟩⟩
  set ψf := sourceBubbleH10 hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
    (exists_wkp_two_const hlr β₀) F hmesh
  have hψf_orth : ∀ w ∈ p1DirichletSubmodule hlr hmesh,
      sturmLiouvilleBilinH10 (const_memLp_top β₀) (const_memLp_top 0) ψf w = 0 := by
    intro w hw
    rw [p1DirichletSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnodal : ∀ m : Fin (N + 2),
        W1p.intervalRepresentativeL hlr ψf.1
          ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ = 0 := by
      intro m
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
              ⟨xr, right_mem_Icc.2 hlr.le⟩ :=
            Subtype.ext hmesh.isIntervalSubdivision.apply_last
          rw [hl]
          exact congrArg Prod.snd htr
        · have hlt0 : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
          have hltl : m.val < N + 1 :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) fun h ↦ hml (Fin.ext h)
          let k : Fin N := ⟨m.val - 1, by omega⟩
          have hk : k.succ.castSucc = m := Fin.ext (by simp [k]; omega)
          simp only [← hk]
          exact intervalRepresentativeL_sourceBubbleH10_const_node hlr hβ₀ F hmesh k
    rw [const_coeff_bilin_hat_eq_zero_of_zero_nodes (β₀ := β₀) hlr hmesh ψf hnodal i, mul_zero]
  set hcoer := isCoercive_sturmLiouvilleBilinH10 (const_memLp_top (xl := xl) (xr := xr) β₀)
    (const_memLp_top (xl := xl) (xr := xr) 0) hβ₀ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  let _ := completeSpace_p1DirichletSubmodule hlr hmesh
  let _ := completeSpace_modifiedDirichletSubmodule hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
    (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh
  have hgal_eq := galerkinSolution_val_eq_of_submodule_eq hcoer
    (p1DirichletSubmodule hlr hmesh)
    (modifiedDirichletSubmodule hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0) hmesh)
    hsub_eq
    (sturmLiouvilleLoad hf)
    (sturmLiouvilleLoad hf - sturmLiouvilleBilinH10 (const_memLp_top β₀) (const_memLp_top 0) ψf)
    (fun w hw ↦ by rw [sub_apply, hψf_orth w hw, sub_zero])
  rw [constCoeffPosteriorSol_def, add_comm]
  exact congrArg (ψf + ·) hgal_eq.symm

private lemma intervalRepresentativeL_constCoeffPosteriorSol_knot {N : ℕ} {xl xr β₀ : ℝ}
    {f : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hf : MemLp f 2 (volume.restrict (Ioo xl xr)))
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {u_w1p : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : IsSturmLiouvilleWeakSol xl xr (fun _ ↦ β₀) (fun _ ↦ 0) f u_w1p)
    (m : Fin (N + 2)) :
    W1p.intervalRepresentativeL hlr
      (constCoeffPosteriorSol hlr hβ₀ F hf hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ =
    W1p.intervalRepresentativeL hlr u_w1p
      ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
  by_cases hm0 : m = 0
  · subst hm0
    have htr1 := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
      (constCoeffPosteriorSol hlr hβ₀ F hf hmesh).2
    have htr2 := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
      (isSturmLiouvilleWeakSol_iff.1 hu).1
    rw [W1p.intervalTraceL_apply] at htr1 htr2
    have h0 : (⟨mesh 0, hmesh.isIntervalSubdivision.mem_Icc 0⟩ : Icc xl xr) =
        ⟨xl, left_mem_Icc.2 hlr.le⟩ := Subtype.ext hmesh.isIntervalSubdivision.apply_zero
    rw [h0]
    exact (congrArg Prod.fst htr1).trans (congrArg Prod.fst htr2).symm
  · by_cases hml : m = Fin.last (N + 1)
    · subst hml
      have htr1 := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
        (constCoeffPosteriorSol hlr hβ₀ F hf hmesh).2
      have htr2 := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
        (isSturmLiouvilleWeakSol_iff.1 hu).1
      rw [W1p.intervalTraceL_apply] at htr1 htr2
      have hl : (⟨mesh (Fin.last (N + 1)),
          hmesh.isIntervalSubdivision.mem_Icc (Fin.last (N + 1))⟩ : Icc xl xr) =
          ⟨xr, right_mem_Icc.2 hlr.le⟩ :=
        Subtype.ext hmesh.isIntervalSubdivision.apply_last
      rw [hl]
      exact (congrArg Prod.snd htr1).trans (congrArg Prod.snd htr2).symm
    · have hlt0 : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
      have hltl : m.val < N + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) fun h ↦ hml (Fin.ext h)
      let k : Fin N := ⟨m.val - 1, by omega⟩
      have hk : k.succ.castSucc = m := Fin.ext (by simp [k]; omega)
      simp only [← hk]
      exact intervalRepresentativeL_constCoeffPosteriorSol_node hlr hβ₀ F hf hmesh hu k

/-- **Third-order convergence of the Section 3 a posteriori FEM** (Theorem 1, lines 237–248):
for `\beta(x) = \beta_0 > 0`, `q(x) = 0`, `f \in H^1(x_l, x_r)`, and `u \in H^3(x_l, x_r)` solving
`-\beta_0 u'' = f` with `u(x_l) = u(x_r) = 0`, `u_h^{new}` satisfies
`‖u - u_h^{new}‖_{H¹} ≤ C_{H¹} h²`, `‖u - u_h^{new}‖_e ≤ C_e h²`, and
`‖u - u_h^{new}‖_{L²} ≤ C_{L²} h³`, plus exact nodal values `u_h^{new}(x_k) = u(x_k)` at all
mesh nodes `0 ≤ k ≤ N + 1`. -/
theorem const_coeff_posterior_third_order_convergence {xl xr β₀ : ℝ} {f : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleWeakSol xl xr (fun _ ↦ β₀) (fun _ ↦ 0) f (Wkp.firstOrder 2 u)) :
    let hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
    ∃ C_H1 > 0, ∃ C_e > 0, ∃ C_L2 > 0,
      ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
        (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
        ‖Wkp.firstOrder 2 u -
            (constCoeffPosteriorSol hlr hβ₀ F hf_lp hmesh :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
          C_H1 * subdivisionMeshSize mesh ^ 2 ∧
        sturmLiouvilleEnergyNorm xl xr (fun _ ↦ β₀) (fun _ ↦ 0)
          (Wkp.firstOrder 2 u -
            (constCoeffPosteriorSol hlr hβ₀ F hf_lp hmesh :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)) ≤
          C_e * subdivisionMeshSize mesh ^ 2 ∧
        ‖Wkp.value 3 u -
            W1p.value (constCoeffPosteriorSol hlr hβ₀ F hf_lp hmesh :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)‖ ≤
          C_L2 * subdivisionMeshSize mesh ^ 3 ∧
        ∀ m : Fin (N + 2),
          W1p.intervalRepresentativeL hlr
            (constCoeffPosteriorSol hlr hβ₀ F hf_lp hmesh :
              W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
            ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ =
          W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 u)
            ⟨mesh m, hmesh.isIntervalSubdivision.mem_Icc m⟩ := by
  dsimp only
  have hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    compact_fem_third_order_convergence hlr hβ₀ (fun _ _ ↦ le_rfl) contDiffOn_const
      (exists_wkp_two_const hlr β₀) continuousOn_const (exists_w1p_const hlr 0)
      (fun _ _ ↦ le_rfl) F hF u hu
  refine ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, fun {N} {mesh} hmesh ↦ ?_⟩
  rw [constCoeffPosteriorSol_eq_compactFemSol hlr hβ₀ F hf_lp hmesh]
  obtain ⟨h1, h2, h3⟩ := hconv hmesh
  refine ⟨h1, h2, h3, fun m ↦ ?_⟩
  rw [← constCoeffPosteriorSol_eq_compactFemSol hlr hβ₀ F hf_lp hmesh]
  exact intervalRepresentativeL_constCoeffPosteriorSol_knot hlr hβ₀ F hf_lp hmesh hu m

end ConstantCoeffPosterior

/-! ### 2. Section 5 Intended-Domain Witnesses (Examples 5.1 and 5.2) -/

section Section5Examples

private lemma exists_wkp_three_of_contDiff {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3,
      Wkp.value 3 G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG, -⟩ := exists_wkp_three_of_contDiffOn hlr (hg.contDiffOn.of_le (by norm_num))
  exact ⟨G, hG⟩

private lemma exists_wkp_two_of_contDiff {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG⟩ := exists_wkp_three_of_contDiff hlr hg
  refine ⟨Wkp.lowerOrder 2 G, ?_⟩
  rw [← Wkp.value_lowerOrder_one, ← Wkp.firstOrder_one, ← Wkp.firstOrder_succ, Wkp.value_firstOrder]
  exact hG

private lemma exists_w1p_of_contDiff {xl xr : ℝ} (hlr : xl < xr) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) :
    ∃ G : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g := by
  obtain ⟨G, hG⟩ := exists_wkp_three_of_contDiff hlr hg
  refine ⟨Wkp.firstOrder 2 G, ?_⟩
  rw [Wkp.value_firstOrder]
  exact hG

/-- **Section 5 Example 5.1 (Tables 1–2, lines 421–466)**:
On `(0, 1)` with `\beta(x) = 1`, `q(x) = 0`, `u(x) = \sin(k x)`
(`k = m\pi`, `m \in \mathbb{Z} \setminus \{0\}`, covering `k = 5\pi` in Table 1 and
`k = 50\pi` in Table 2), and `f(x) = k^2 \sin(k x)`, all
hypotheses of Theorem 1 (`const_coeff_posterior_third_order_convergence`) and Theorem 2
(`compact_fem_third_order_convergence`) hold jointly, yielding `O(h^3)` `L^2` and `O(h^2)`
`H^1`/energy convergence on uniform meshes `uniformSubdivision 0 1 N`. -/
theorem example_5_1_poisson_sine (m : ℤ) (hm : m ≠ 0) :
    let k : ℝ := (m : ℝ) * Real.pi
    let uFun : ℝ → ℝ := fun x ↦ Real.sin (k * x)
    let fFun : ℝ → ℝ := fun x ↦ k ^ 2 * Real.sin (k * x)
    ∃ (U : Wkp volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2 3)
      (F : W1p volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2)
      (C_H1 C_e C_L2 : ℝ),
      0 < C_H1 ∧ 0 < C_e ∧ 0 < C_L2 ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0) ∧
      Wkp.value 3 U =ᵐ[volume.restrict (Ioo 0 1)] uFun ∧
      ∃ (hF_val : W1p.value F =ᵐ[volume.restrict (Ioo 0 1)] fFun),
        IsSturmLiouvilleWeakSol 0 1 (fun _ ↦ 1) (fun _ ↦ 0) fFun (Wkp.firstOrder 2 U) ∧
        ∀ N : ℕ,
          let mesh := uniformSubdivision 0 1 N
          let hmesh : Order.IsStrictIntervalSubdivision mesh 0 1 :=
            isStrictIntervalSubdivision_uniformSubdivision (by norm_num : (0 : ℝ) < 1) N
          let hf_lp : MemLp fFun 2 (volume.restrict (Ioo 0 1)) :=
            (Lp.memLp (W1p.value F)).ae_eq hF_val
          ‖Wkp.firstOrder 2 U -
              (constCoeffPosteriorSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                F hf_lp hmesh : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ≤
            C_H1 * subdivisionMeshSize mesh ^ 2 ∧
          sturmLiouvilleEnergyNorm 0 1 (fun _ ↦ 1) (fun _ ↦ 0)
            (Wkp.firstOrder 2 U -
              (constCoeffPosteriorSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                F hf_lp hmesh : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) ≤
            C_e * subdivisionMeshSize mesh ^ 2 ∧
          ‖Wkp.value 3 U -
              W1p.value (constCoeffPosteriorSol (by norm_num : (0 : ℝ) < 1)
                (by norm_num : (0 : ℝ) < 1) F hf_lp hmesh :
                W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ≤
            C_L2 * subdivisionMeshSize mesh ^ 3 := by
  dsimp only
  have h01 : (0 : ℝ) < 1 := by norm_num
  set k : ℝ := (m : ℝ) * Real.pi
  let uFun : ℝ → ℝ := fun x ↦ Real.sin (k * x)
  let fFun : ℝ → ℝ := fun x ↦ k ^ 2 * Real.sin (k * x)
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hu_nontriv : ∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0 := by
    refine ⟨1 / (2 * |(m : ℝ)|), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · dsimp only [uFun, k]
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have harg : (m : ℝ) * Real.pi * (1 / (2 * |(m : ℝ)|)) = -(Real.pi / 2) := by
          rw [abs_of_neg hm_neg]; field_simp [hm_ne]
        rw [harg, Real.sin_neg, Real.sin_pi_div_two]; norm_num
      · have harg : (m : ℝ) * Real.pi * (1 / (2 * |(m : ℝ)|)) = Real.pi / 2 := by
          rw [abs_of_pos hm_pos]; field_simp [hm_ne]
        rw [harg, Real.sin_pi_div_two]; norm_num
  have hu_cd : ContDiff ℝ ⊤ uFun :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf_cd : ContDiff ℝ ⊤ fFun :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have huxl : uFun 0 = 0 := by simp [uFun]
  have huxr : uFun 1 = 0 := by
    simp only [uFun, mul_one, k]
    exact Real.sin_int_mul_pi m
  obtain ⟨U, hU_val, _⟩ :=
    exists_wkp_three_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
  obtain ⟨F, hF_val⟩ := exists_w1p_of_contDiff h01 hf_cd
  have hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      fFun x = -deriv (fun t ↦ (1 : ℝ) * deriv uFun t) x + (0 : ℝ) * uFun x := by
    intro x _
    have hd1 : deriv uFun = fun t ↦ Real.cos (k * t) * k := by
      ext t
      have h1 : HasDerivAt (fun s ↦ Real.sin (k * s)) (Real.cos (k * t) * (k * 1)) t :=
        (Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)
      change deriv (fun s ↦ Real.sin (k * s)) t = Real.cos (k * t) * k
      rw [h1.deriv]; ring
    have hd2 : deriv (fun t ↦ (1 : ℝ) * deriv uFun t) x = -Real.sin (k * x) * k * k := by
      rw [hd1]
      have h1 : HasDerivAt (fun t ↦ (1 : ℝ) * (Real.cos (k * t) * k))
          (1 * ((-Real.sin (k * x) * (k * 1)) * k)) x :=
        (((Real.hasDerivAt_cos (k * x)).comp x
          ((hasDerivAt_id x).const_mul k)).mul_const k).const_mul 1
      rw [h1.deriv]; ring
    rw [hd2]; dsimp only [fFun, uFun]; ring
  have hu_weak : IsSturmLiouvilleWeakSol 0 1 (fun _ ↦ 1) (fun _ ↦ 0) fFun (Wkp.firstOrder 2 U) :=
    isSturmLiouvilleWeakSol_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
      huxl huxr contDiffOn_const continuousOn_const hode (by rwa [Wkp.value_firstOrder])
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    const_coeff_posterior_third_order_convergence h01 h01 F hF_val U hu_weak
  refine ⟨U, F, C_H1, C_e, C_L2, hC_H1, hC_e, hC_L2, hu_nontriv,
    hU_val, hF_val, hu_weak, fun N ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hconv (isStrictIntervalSubdivision_uniformSubdivision h01 N)
  exact ⟨h1, h2, h3⟩

/-- **Section 5 Example 5.2 (Tables 3–6, lines 469–559)**:
On `(0, 1)` with variable coefficients `\beta(x) = e^x` (`\beta(x) \ge 1 > 0`) and
`q(x) = x^2 \ge 0`, exact solution `u(x) = \sin(k_1 x)\cos(k_2 x)` (`k_1 = m_1 \pi`,
`m_1 \neq 0`, `k_2 = m_2 \pi`,
covering `(5\pi, 0)`, `(50\pi, 0)`, `(5\pi, 5\pi)`, and `(50\pi, 50\pi)` in Tables 3–6), and
`f(x) = -(e^x u'(x))' + x^2 u(x)`, all hypotheses of Theorem 2
(`compact_fem_third_order_convergence`) hold jointly, yielding `O(h^3)` `L^2` and `O(h^2)`
`H^1`/energy convergence on uniform meshes. -/
theorem example_5_2_variable_coeff_sincos (m₁ m₂ : ℤ) (hm₁ : m₁ ≠ 0) :
    let k₁ : ℝ := (m₁ : ℝ) * Real.pi
    let k₂ : ℝ := (m₂ : ℝ) * Real.pi
    let βFun : ℝ → ℝ := fun x ↦ Real.exp x
    let qFun : ℝ → ℝ := fun x ↦ x ^ 2
    let uFun : ℝ → ℝ := fun x ↦ Real.sin (k₁ * x) * Real.cos (k₂ * x)
    let fFun : ℝ → ℝ := fun x ↦ -deriv (fun t ↦ βFun t * deriv uFun t) x + qFun x * uFun x
    ∃ (B : Wkp volume ⟨Ioo 0 1, isOpen_Ioo⟩ 2 2)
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
        IsSturmLiouvilleWeakSol 0 1 βFun qFun fFun (Wkp.firstOrder 2 U) ∧
        ∀ N : ℕ,
          let mesh := uniformSubdivision 0 1 N
          let hmesh : Order.IsStrictIntervalSubdivision mesh 0 1 :=
            isStrictIntervalSubdivision_uniformSubdivision (by norm_num : (0 : ℝ) < 1) N
          let hf_lp : MemLp fFun 2 (volume.restrict (Ioo 0 1)) :=
            (Lp.memLp (W1p.value F)).ae_eq hF_val
          ‖Wkp.firstOrder 2 U -
              (compactFemSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                (fun x hx ↦ Real.one_le_exp hx.1.le)
                (ContDiffOn.of_le (ContDiff.contDiffOn Real.contDiff_exp) le_top)
                ⟨B, hB_val⟩
                (continuous_pow 2).continuousOn
                ⟨Q, hQ_val⟩
                (fun x _ ↦ sq_nonneg x) F hf_lp hmesh :
                W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ≤
            C_H1 * subdivisionMeshSize mesh ^ 2 ∧
          sturmLiouvilleEnergyNorm 0 1 βFun qFun
            (Wkp.firstOrder 2 U -
              (compactFemSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                (fun x hx ↦ Real.one_le_exp hx.1.le)
                (ContDiffOn.of_le (ContDiff.contDiffOn Real.contDiff_exp) le_top)
                ⟨B, hB_val⟩
                (continuous_pow 2).continuousOn
                ⟨Q, hQ_val⟩
                (fun x _ ↦ sq_nonneg x) F hf_lp hmesh :
                W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) ≤
            C_e * subdivisionMeshSize mesh ^ 2 ∧
          ‖Wkp.value 3 U -
              W1p.value (compactFemSol (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
                (fun x hx ↦ Real.one_le_exp hx.1.le)
                (ContDiffOn.of_le (ContDiff.contDiffOn Real.contDiff_exp) le_top)
                ⟨B, hB_val⟩
                (continuous_pow 2).continuousOn
                ⟨Q, hQ_val⟩
                (fun x _ ↦ sq_nonneg x) F hf_lp hmesh :
                W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)‖ ≤
            C_L2 * subdivisionMeshSize mesh ^ 3 := by
  dsimp only
  have h01 : (0 : ℝ) < 1 := by norm_num
  set k₁ : ℝ := (m₁ : ℝ) * Real.pi
  set k₂ : ℝ := (m₂ : ℝ) * Real.pi
  let βFun : ℝ → ℝ := fun x ↦ Real.exp x
  let qFun : ℝ → ℝ := fun x ↦ x ^ 2
  let uFun : ℝ → ℝ := fun x ↦ Real.sin (k₁ * x) * Real.cos (k₂ * x)
  have hm₁_ne : (m₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₁
  have hm₁_abs : (1 : ℝ) ≤ |(m₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hm₁
  have hu_nontriv : ∃ x ∈ Ioo (0 : ℝ) 1, uFun x ≠ 0 := by
    let x₁ : ℝ := 1 / (4 * |(m₁ : ℝ)|)
    let x₂ : ℝ := 1 / (2 * |(m₁ : ℝ)|)
    have hx₁_mem : x₁ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp only [x₁]; rw [div_lt_one (by positivity)]; linarith
    have hx₂_mem : x₂ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp only [x₂]; rw [div_lt_one (by positivity)]; linarith
    have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hsin₁ : Real.sin (k₁ * x₁) ≠ 0 := by
      dsimp only [k₁, x₁]
      rcases lt_or_gt_of_ne hm₁_ne with hm_neg | hm_pos
      · have harg : (m₁ : ℝ) * Real.pi * (1 / (4 * |(m₁ : ℝ)|)) = -(Real.pi / 4) := by
          rw [abs_of_neg hm_neg]; field_simp [hm₁_ne]
        rw [harg, Real.sin_neg, Real.sin_pi_div_four]; linarith
      · have harg : (m₁ : ℝ) * Real.pi * (1 / (4 * |(m₁ : ℝ)|)) = Real.pi / 4 := by
          rw [abs_of_pos hm_pos]; field_simp [hm₁_ne]
        rw [harg, Real.sin_pi_div_four]; linarith
    have hsin₂ : Real.sin (k₁ * x₂) ≠ 0 := by
      dsimp only [k₁, x₂]
      rcases lt_or_gt_of_ne hm₁_ne with hm_neg | hm_pos
      · have harg : (m₁ : ℝ) * Real.pi * (1 / (2 * |(m₁ : ℝ)|)) = -(Real.pi / 2) := by
          rw [abs_of_neg hm_neg]; field_simp [hm₁_ne]
        rw [harg, Real.sin_neg, Real.sin_pi_div_two]; norm_num
      · have harg : (m₁ : ℝ) * Real.pi * (1 / (2 * |(m₁ : ℝ)|)) = Real.pi / 2 := by
          rw [abs_of_pos hm_pos]; field_simp [hm₁_ne]
        rw [harg, Real.sin_pi_div_two]; norm_num
    by_cases hcos₁ : Real.cos (k₂ * x₁) = 0
    · refine ⟨x₂, hx₂_mem, mul_ne_zero hsin₂ ?_⟩
      have h2x : k₂ * x₂ = 2 * (k₂ * x₁) := by dsimp only [x₁, x₂]; ring
      rw [h2x, Real.cos_two_mul, hcos₁]; norm_num
    · exact ⟨x₁, hx₁_mem, mul_ne_zero hsin₁ hcos₁⟩
  have hu_cd : ContDiff ℝ ⊤ uFun :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hdu_formula : deriv uFun = fun t ↦
      (Real.cos (k₁ * t) * k₁) * Real.cos (k₂ * t) +
        Real.sin (k₁ * t) * (-Real.sin (k₂ * t) * k₂) := by
    ext t
    have h1 : HasDerivAt (fun s ↦ Real.sin (k₁ * s)) (Real.cos (k₁ * t) * (k₁ * 1)) t :=
      (Real.hasDerivAt_sin (k₁ * t)).comp t ((hasDerivAt_id t).const_mul k₁)
    have h2 : HasDerivAt (fun s ↦ Real.cos (k₂ * s)) (-Real.sin (k₂ * t) * (k₂ * 1)) t :=
      (Real.hasDerivAt_cos (k₂ * t)).comp t ((hasDerivAt_id t).const_mul k₂)
    have hmul : deriv uFun t =
        (Real.cos (k₁ * t) * (k₁ * 1)) * Real.cos (k₂ * t) +
          Real.sin (k₁ * t) * (-Real.sin (k₂ * t) * (k₂ * 1)) :=
      (h1.mul h2).deriv
    rw [hmul]; ring
  have hflux_deriv : deriv (fun t ↦ βFun t * deriv uFun t) = fun t ↦
      Real.exp t * ((Real.cos (k₁ * t) * k₁) * Real.cos (k₂ * t) +
        Real.sin (k₁ * t) * (-Real.sin (k₂ * t) * k₂)) +
      Real.exp t * (((-Real.sin (k₁ * t) * k₁) * k₁) * Real.cos (k₂ * t) +
        (Real.cos (k₁ * t) * k₁) * (-Real.sin (k₂ * t) * k₂) +
        ((Real.cos (k₁ * t) * k₁) * (-Real.sin (k₂ * t) * k₂) +
          Real.sin (k₁ * t) * ((-Real.cos (k₂ * t) * k₂) * k₂))) := by
    rw [hdu_formula]
    ext t
    have hc1 : HasDerivAt (fun s ↦ Real.cos (k₁ * s) * k₁)
        ((-Real.sin (k₁ * t) * (k₁ * 1)) * k₁) t :=
      ((Real.hasDerivAt_cos (k₁ * t)).comp t ((hasDerivAt_id t).const_mul k₁)).mul_const k₁
    have hc2 : HasDerivAt (fun s ↦ Real.cos (k₂ * s)) (-Real.sin (k₂ * t) * (k₂ * 1)) t :=
      (Real.hasDerivAt_cos (k₂ * t)).comp t ((hasDerivAt_id t).const_mul k₂)
    have hs1 : HasDerivAt (fun s ↦ Real.sin (k₁ * s)) (Real.cos (k₁ * t) * (k₁ * 1)) t :=
      (Real.hasDerivAt_sin (k₁ * t)).comp t ((hasDerivAt_id t).const_mul k₁)
    have hs2 : HasDerivAt (fun s ↦ -Real.sin (k₂ * s) * k₂)
        ((-(Real.cos (k₂ * t) * (k₂ * 1))) * k₂) t :=
      (((Real.hasDerivAt_sin (k₂ * t)).comp t ((hasDerivAt_id t).const_mul k₂)).neg).mul_const k₂
    have hprod : HasDerivAt
        (fun s ↦ Real.exp s * ((Real.cos (k₁ * s) * k₁) * Real.cos (k₂ * s) +
          Real.sin (k₁ * s) * (-Real.sin (k₂ * s) * k₂)))
        (Real.exp t * ((Real.cos (k₁ * t) * k₁) * Real.cos (k₂ * t) +
          Real.sin (k₁ * t) * (-Real.sin (k₂ * t) * k₂)) +
          Real.exp t * ((((-Real.sin (k₁ * t) * (k₁ * 1)) * k₁) * Real.cos (k₂ * t) +
            (Real.cos (k₁ * t) * k₁) * (-Real.sin (k₂ * t) * (k₂ * 1))) +
            ((Real.cos (k₁ * t) * (k₁ * 1)) * (-Real.sin (k₂ * t) * k₂) +
              Real.sin (k₁ * t) * ((-(Real.cos (k₂ * t) * (k₂ * 1))) * k₂)))) t :=
      (Real.hasDerivAt_exp t).mul ((hc1.mul hc2).add (hs1.mul hs2))
    have hderiv_eq : deriv (fun s ↦ Real.exp s * ((Real.cos (k₁ * s) * k₁) * Real.cos (k₂ * s) +
        Real.sin (k₁ * s) * (-Real.sin (k₂ * s) * k₂))) t = _ := hprod.deriv
    rw [hderiv_eq]; ring
  let fFun : ℝ → ℝ := fun x ↦ -deriv (fun t ↦ βFun t * deriv uFun t) x + qFun x * uFun x
  have hf_cd : ContDiff ℝ ⊤ fFun := by
    have hcd_eq : fFun = fun x ↦
        -(Real.exp x * ((Real.cos (k₁ * x) * k₁) * Real.cos (k₂ * x) +
          Real.sin (k₁ * x) * (-Real.sin (k₂ * x) * k₂)) +
        Real.exp x * (((-Real.sin (k₁ * x) * k₁) * k₁) * Real.cos (k₂ * x) +
          (Real.cos (k₁ * x) * k₁) * (-Real.sin (k₂ * x) * k₂) +
          ((Real.cos (k₁ * x) * k₁) * (-Real.sin (k₂ * x) * k₂) +
            Real.sin (k₁ * x) * ((-Real.cos (k₂ * x) * k₂) * k₂)))) + x ^ 2 * uFun x := by
      ext x; dsimp only [fFun, qFun]; rw [hflux_deriv]
    rw [hcd_eq]
    have hcos1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cos (k₁ * x)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hcos2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cos (k₂ * x)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hsin1 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin (k₁ * x)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hsin2 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sin (k₂ * x)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact ((Real.contDiff_exp.mul
        (((hcos1.mul contDiff_const).mul hcos2).add
          (hsin1.mul (hsin2.neg.mul contDiff_const)))).add
      (Real.contDiff_exp.mul
        (((((hsin1.neg.mul contDiff_const).mul contDiff_const).mul hcos2).add
          ((hcos1.mul contDiff_const).mul (hsin2.neg.mul contDiff_const))).add
          (((hcos1.mul contDiff_const).mul (hsin2.neg.mul contDiff_const)).add
            (hsin1.mul ((hcos2.neg.mul contDiff_const).mul contDiff_const)))))).neg.add
      ((contDiff_id.pow 2).mul hu_cd)
  have huxl : uFun 0 = 0 := by simp [uFun]
  have huxr : uFun 1 = 0 := by
    simp only [uFun, mul_one, k₁, Real.sin_int_mul_pi m₁, zero_mul]
  obtain ⟨B, hB_val⟩ := exists_wkp_two_of_contDiff h01 Real.contDiff_exp
  obtain ⟨Q, hQ_val⟩ := exists_w1p_of_contDiff h01 (contDiff_id.pow 2)
  obtain ⟨F, hF_val⟩ := exists_w1p_of_contDiff h01 hf_cd
  obtain ⟨U, hU_val, _⟩ :=
    exists_wkp_three_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
  have hu_weak : IsSturmLiouvilleWeakSol 0 1 βFun qFun fFun (Wkp.firstOrder 2 U) :=
    isSturmLiouvilleWeakSol_of_contDiffOn h01 (hu_cd.contDiffOn.of_le le_top)
      huxl huxr (ContDiffOn.of_le (ContDiff.contDiffOn Real.contDiff_exp) le_top)
      ((continuous_pow 2).continuousOn) (fun _ _ ↦ rfl) (by rwa [Wkp.value_firstOrder])
  obtain ⟨C_H1, hC_H1, C_e, hC_e, C_L2, hC_L2, hconv⟩ :=
    compact_fem_third_order_convergence h01 h01
      (fun x hx ↦ Real.one_le_exp hx.1.le)
      (ContDiffOn.of_le (ContDiff.contDiffOn Real.contDiff_exp) le_top) ⟨B, hB_val⟩
      ((continuous_pow 2).continuousOn) ⟨Q, hQ_val⟩
      (fun x _ ↦ sq_nonneg x) F hF_val U hu_weak
  refine ⟨B, Q, F, U, C_H1, C_e, C_L2, hC_H1, hC_e, hC_L2, hu_nontriv,
    hB_val, hQ_val, hF_val, hU_val, hu_weak, fun N ↦ ?_⟩
  exact hconv (isStrictIntervalSubdivision_uniformSubdivision h01 N)

end Section5Examples

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Counterexample for `README.md#formalization-notes` Item 1 (Section 2, lines 180–185)**:
On a non-uniform mesh `0 = x_0 < x_1 = 1/4 < x_2 = 1` with global maximum mesh size
`h = \max(1/4, 3/4) = 3/4`, dividing the piecewise linear hat formula by `h` instead of the
local cell widths `x_1 - x_0 = 1/4` and `x_2 - x_1 = 3/4` produces a jump discontinuity at
`x_1 = 1/4` (`\lim_{x \to (1/4)^-} \phi_1^{raw}(x) = 1/3 \neq 1 = \phi_1^{raw}(1/4)`). -/
theorem erratum_section2_global_h_hat_not_continuous :
    let h : ℝ := 3 / 4
    let phi1Raw : ℝ → ℝ := fun x ↦
      if 0 ≤ x ∧ x < 1 / 4 then (x - 0) / h
      else if 1 / 4 ≤ x ∧ x < 1 then (1 - x) / h
      else 0
    Tendsto phi1Raw (𝓝[<] (1 / 4)) (𝓝 (1 / 3)) ∧
    phi1Raw (1 / 4) = 1 ∧
    (1 / 3 : ℝ) ≠ 1 := by
  dsimp only
  set h : ℝ := 3 / 4
  set phi1Raw : ℝ → ℝ := fun x ↦
    if 0 ≤ x ∧ x < 1 / 4 then (x - 0) / h
    else if 1 / 4 ≤ x ∧ x < 1 then (1 - x) / h
    else 0
  refine ⟨?_, ?_, by norm_num⟩
  · have hev : phi1Raw =ᶠ[𝓝[<] (1 / 4)] fun x ↦ (x - 0) / h := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      simp only [phi1Raw, hx.1.le, hx.2, and_self, ↓reduceIte]
    rw [tendsto_congr' hev]
    have hcont : Continuous (fun x : ℝ ↦ (x - 0) / h) := by fun_prop
    have hval : ((1 / 4 : ℝ) - 0) / h = 1 / 3 := by dsimp only [h]; norm_num
    rw [← hval]
    exact (hcont.tendsto (1 / 4)).mono_left nhdsWithin_le_nhds
  · dsimp only [phi1Raw, h]
    norm_num

/-- **Counterexample for `README.md#formalization-notes` Item 2 (Section 3, Theorem 1, line 238)**:
Theorem 1 states `f(x) \in L^2(x_l, x_r)` rather than `f \in H^1(x_l, x_r)`. On `(0, 1)` with
`\beta = 1`, `q = 0`, single-cell mesh `0 < 1` (`N = 0` interior nodes, so `u_h = 0`), and step
source `f = \mathbf{1}_{(0, 1/2)} \in L^2(0, 1)`, the raw pointwise formula
`u_h^{raw}(x) = u_h(x) - (1/(2\beta))(x - 0)(x - 1) f(x)` equals `-(1/2)x(x - 1)` on `(0, 1/2)`
and `0` on `[1/2, 1)`, having a jump discontinuity of `1/8 \neq 0` at `x = 1/2` and thus no
continuous representative in `H^1(0, 1)`. -/
theorem erratum_section3_raw_l2_source_not_continuous :
    let f : ℝ → ℝ := Set.indicator (Ioo 0 (1 / 2)) (fun _ ↦ (1 : ℝ))
    let uRaw : ℝ → ℝ := fun x ↦ 0 - (1 / (2 * (1 : ℝ))) * (x - 0) * (x - 1) * f x
    MemLp f 2 (volume.restrict (Ioo 0 1)) ∧
    Tendsto uRaw (𝓝[<] (1 / 2)) (𝓝 (1 / 8)) ∧
    Tendsto uRaw (𝓝[>] (1 / 2)) (𝓝 0) ∧
    (1 / 8 : ℝ) ≠ 0 := by
  dsimp only
  set f : ℝ → ℝ := Set.indicator (Ioo 0 (1 / 2)) (fun _ ↦ (1 : ℝ))
  set uRaw : ℝ → ℝ := fun x ↦ 0 - (1 / (2 * (1 : ℝ))) * (x - 0) * (x - 1) * f x
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 1)) := memLp_const 1
    exact h1.indicator measurableSet_Ioo.nullMeasurableSet
  · have hev : uRaw =ᶠ[𝓝[<] (1 / 2)] fun x ↦ -(1 / 2 : ℝ) * x * (x - 1) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      dsimp only [uRaw, f]
      rw [Set.indicator_of_mem hx]
      ring
    rw [tendsto_congr' hev]
    have hcont : Continuous (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * (x - 1)) := by fun_prop
    have hval : -(1 / 2 : ℝ) * (1 / 2) * (1 / 2 - 1) = 1 / 8 := by norm_num
    rw [← hval]
    exact (hcont.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
  · have hev : uRaw =ᶠ[𝓝[>] (1 / 2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
      dsimp only [uRaw, f]
      rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.2])]
      ring
    rw [tendsto_congr' hev]
    exact tendsto_const_nhds

/-- **Counterexample for `README.md#formalization-notes` Item 3 (Section 4, lines 284–291)**:
Section 4 (lines 284–291) includes the inhomogeneous source term
`-(1/2)(f/\beta)(x - x_k)(x - x_{k+1})` inside every basis function `\phi_i^{new}` and defines
`V_h^{new} = \{\sum_{j=1}^M c_j \phi_j^{new}\}`.
On `(0, 1)` with `\beta = 1`, `q = 0`, `f = 1`, and uniform 2-cell mesh `0 < 1/2 < 1` (`N = 1`
interior node `x_1 = 1/2`), any linear combination `c \phi_1^{new}` scales the source bubble
`\psi_f` by `c` rather than `1`; consequently, `\psi_f` (which has zero nodal values and
satisfies `\psi_f(1/4) = 1/32 \neq 0`) cannot lie in `V_h^{new}`. -/
theorem erratum_section4_inhomogeneous_basis_not_linear :
    let mesh : Fin 3 → ℝ := uniformSubdivision 0 1 1
    let psiF : ℝ → ℝ := sourceBubbleFun (fun _ ↦ 1) (fun _ ↦ 1) mesh
    let phiNew : ℝ → ℝ := fun x ↦
      modifiedHatBasisFun (fun _ ↦ 1) (fun _ ↦ 0) mesh 0 x + psiF x
    (∀ c x : ℝ, c * phiNew x =
      c * modifiedHatBasisFun (fun _ ↦ 1) (fun _ ↦ 0) mesh 0 x + c * psiF x) ∧
    psiF (1 / 4) = 1 / 32 ∧
    ∀ c : ℝ, (fun x ↦ c * phiNew x) ≠ psiF := by
  dsimp only
  have hmono : StrictMono (uniformSubdivision 0 1 1) :=
    (isStrictIntervalSubdivision_uniformSubdivision (by norm_num : (0 : ℝ) < 1) 1).strictMono
  have hx_mem : (1 / 4 : ℝ) ∈ Icc (uniformSubdivision 0 1 1 (0 : Fin 2).castSucc)
      (uniformSubdivision 0 1 1 (0 : Fin 2).succ) := by
    simp only [uniformSubdivision_apply, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have hbub : subdivisionCellBubble (uniformSubdivision 0 1 1) (1 / 4) = -1 / 16 := by
    rw [subdivisionCellBubble_eq_on_cell hmono 0 hx_mem]
    simp only [uniformSubdivision_apply, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have hpsi_val :
      sourceBubbleFun (fun _ ↦ 1) (fun _ ↦ 1) (uniformSubdivision 0 1 1) (1 / 4) = 1 / 32 := by
    rw [sourceBubbleFun_def, hbub]
    norm_num
  have hnode : uniformSubdivision 0 1 1 (1 : Fin 3) = 1 / 2 := by
    simp only [uniformSubdivision_apply, Fin.val_one, Nat.cast_one]
    norm_num
  have hpsi_node :
      sourceBubbleFun (fun _ ↦ 1) (fun _ ↦ 1) (uniformSubdivision 0 1 1) (1 / 2) = 0 := by
    rw [sourceBubbleFun_def, ← hnode, subdivisionCellBubble_node hmono 1]
    ring
  have hmod_node :
      modifiedHatBasisFun (fun _ ↦ 1) (fun _ ↦ 0) (uniformSubdivision 0 1 1) 0 (1 / 2) = 1 := by
    rw [← hnode, modifiedHatBasisFun_node _ _ hmono 0 1]
    simp
  refine ⟨fun c x ↦ by ring, hpsi_val, fun c hc ↦ ?_⟩
  have hc0 : c = 0 := by
    have h1 := congrFun hc (1 / 2)
    rw [hmod_node, hpsi_node] at h1
    linarith
  have h2 := congrFun hc (1 / 4)
  rw [hc0, zero_mul, hpsi_val] at h2
  norm_num at h2

end ErrataCounterexamples

end Papers.arxiv_2108_06627

end
