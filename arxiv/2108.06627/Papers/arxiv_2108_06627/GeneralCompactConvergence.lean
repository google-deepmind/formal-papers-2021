/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2108_06627.GeneralCompactMethod

import Papers.arxiv_2108_06627.GeneralCompactInterpolation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Third-Order Convergence of the General-BC Compact Variable-Coefficient FEM

Formalization of Theorem 2 (Section 4, lines 275–303) of Baiying Dong and Zhilin Li,
*A simple third order compact finite element method for 1D BVP* (`arXiv:2108.06627v1`,
https://arxiv.org/abs/2108.06627) under arbitrary well-posed linear boundary conditions
(`EndpointBC`, `IsWellPosedSLBC`: Dirichlet, Neumann, Robin, mixed, inhomogeneous),
complementing the homogeneous Dirichlet specialization in
`Papers.arxiv_2108_06627.CompactConvergence`:

* Adjoint `O(h)` `H¹`-approximation in `modifiedBVPTestSubmodule` on `H²(x_l, x_r)` functions
  satisfying the homogeneous Dirichlet portion of the boundary conditions
  (`exists_modifiedBVP_h1_approx`).
* **Theorem 2 (`compact_bvp_fem_third_order_convergence`)**: for `u ∈ H³(x_l, x_r)` solving the
  general-BC Sturm–Liouville BVP, `‖u - u_h^{new}‖_{H¹} ≤ C_{H¹} h²`,
  `‖u - u_h^{new}‖_e ≤ C_e h²`, and `‖u - u_h^{new}‖_{L²} ≤ C_{L²} h³` with constants
  independent of the mesh.

## Main declarations

* `compact_bvp_fem_third_order_convergence`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`), Section 4
  (Section 4, lines 254–303).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_06627

open FiniteElement Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Interval NNReal Topology

section GeneralCompactConvergence

private lemma memLp_two_of_integrableOn_sq {s : Set ℝ} {g : ℝ → ℝ}
    (hg_aesm : AEStronglyMeasurable g (volume.restrict s))
    (hg_sq : IntegrableOn (fun x ↦ (g x) ^ 2) s volume) :
    MemLp g 2 (volume.restrict s) :=
  (memLp_two_iff_integrable_sq hg_aesm).2 hg_sq

private lemma integral_sq_le_five_of_ae {s : Set ℝ} {f g₁ g₂ g₃ g₄ g₅ : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ (f x) ^ 2) s volume)
    (hg₁ : IntegrableOn (fun x ↦ (g₁ x) ^ 2) s volume)
    (hg₂ : IntegrableOn (fun x ↦ (g₂ x) ^ 2) s volume)
    (hg₃ : IntegrableOn (fun x ↦ (g₃ x) ^ 2) s volume)
    (hg₄ : IntegrableOn (fun x ↦ (g₄ x) ^ 2) s volume)
    (hg₅ : IntegrableOn (fun x ↦ (g₅ x) ^ 2) s volume)
    (hae : f =ᵐ[volume.restrict s] fun x ↦ g₁ x + g₂ x + g₃ x + g₄ x + g₅ x) :
    ∫ x in s, (f x) ^ 2 ≤
      5 * (∫ x in s, (g₁ x) ^ 2) + 5 * (∫ x in s, (g₂ x) ^ 2) +
      5 * (∫ x in s, (g₃ x) ^ 2) + 5 * (∫ x in s, (g₄ x) ^ 2) +
      5 * (∫ x in s, (g₅ x) ^ 2) := by
  have hint_rhs : IntegrableOn (fun x ↦
      5 * (g₁ x) ^ 2 + 5 * (g₂ x) ^ 2 + 5 * (g₃ x) ^ 2 + 5 * (g₄ x) ^ 2 + 5 * (g₅ x) ^ 2)
      s volume :=
    ((((hg₁.const_mul 5).add (hg₂.const_mul 5)).add (hg₃.const_mul 5)).add
      (hg₄.const_mul 5)).add (hg₅.const_mul 5)
  have hmono := integral_mono_ae hf hint_rhs (hae.mono fun x hx ↦ by
    dsimp only; rw [hx]
    nlinarith [sq_nonneg (g₁ x - g₂ x), sq_nonneg (g₁ x - g₃ x), sq_nonneg (g₁ x - g₄ x),
      sq_nonneg (g₁ x - g₅ x), sq_nonneg (g₂ x - g₃ x), sq_nonneg (g₂ x - g₄ x),
      sq_nonneg (g₂ x - g₅ x), sq_nonneg (g₃ x - g₄ x), sq_nonneg (g₃ x - g₅ x),
      sq_nonneg (g₄ x - g₅ x)])
  rw [MeasureTheory.integral_add, MeasureTheory.integral_add, MeasureTheory.integral_add,
    MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  · exact hmono
  · exact hg₁.const_mul 5
  · exact hg₂.const_mul 5
  · exact (hg₁.const_mul 5).add (hg₂.const_mul 5)
  · exact hg₃.const_mul 5
  · exact ((hg₁.const_mul 5).add (hg₂.const_mul 5)).add (hg₃.const_mul 5)
  · exact hg₄.const_mul 5
  · exact (((hg₁.const_mul 5).add (hg₂.const_mul 5)).add (hg₃.const_mul 5)).add
      (hg₄.const_mul 5)
  · exact hg₅.const_mul 5

private lemma sq_setIntegral_Ioo_le {c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo c d))) :
    (∫ r in Ioo c d, f r) ^ 2 ≤ (d - c) * ∫ r in Ioo c d, (f r) ^ 2 := by
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo c d) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hint_mul : Integrable f (volume.restrict (Ioo c d)) := by
    simpa [one_mul] using (memLp_one_iff_integrable).1 (MemLp.fun_mul (p := 2) (q := 2) (r := 1)
      (memLp_const (1 : ℝ)) hf)
  have hint_sq : Integrable (fun r ↦ (f r) ^ 2) (volume.restrict (Ioo c d)) := hf.integrable_sq
  have hdiscr : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ _ in Ioo c d, (1 : ℝ)) +
      2 * t * (∫ r in Ioo c d, f r) + ∫ r in Ioo c d, (f r) ^ 2 := fun t ↦ by
    have hnn : 0 ≤ ∫ r in Ioo c d, (t * 1 + f r) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hfun : (fun r ↦ (t * 1 + f r) ^ 2) =
        fun r ↦ (t ^ 2 * 1 + (2 * t) * f r) + (f r) ^ 2 := funext fun r ↦ by ring
    have hint1 : Integrable (fun r ↦ t ^ 2 * 1 + (2 * t) * f r) (volume.restrict (Ioo c d)) :=
      (hint_const.const_mul _).add (hint_mul.const_mul (2 * t))
    have hmul1 : (∫ r in Ioo c d, (2 * t) * f r) = 2 * t * ∫ r in Ioo c d, f r :=
      MeasureTheory.integral_const_mul (2 * t) f
    have hmul2 : (∫ r in Ioo c d, t ^ 2 * (1 : ℝ)) = t ^ 2 * ∫ _ in Ioo c d, (1 : ℝ) :=
      MeasureTheory.integral_const_mul (t ^ 2) (fun _ ↦ (1 : ℝ))
    have heq : (∫ r in Ioo c d, (t * 1 + f r) ^ 2) =
        t ^ 2 * (∫ _ in Ioo c d, (1 : ℝ)) + 2 * t * (∫ r in Ioo c d, f r) +
          ∫ r in Ioo c d, (f r) ^ 2 := by
      rw [hfun, MeasureTheory.integral_add hint1 hint_sq,
        MeasureTheory.integral_add (hint_const.const_mul _) (hint_mul.const_mul (2 * t)),
        hmul1, hmul2]
    linarith [hnn, heq]
  have h1 : (∫ _ in Ioo c d, (1 : ℝ)) = d - c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hcd), smul_eq_mul, mul_one]
  rw [h1] at hdiscr
  rcases eq_or_lt_of_le (sub_nonneg.2 hcd) with h0 | hpos
  · have heq : c = d := by linarith
    subst heq; simp
  · have h := hdiscr (-(∫ r in Ioo c d, f r) / (d - c))
    have hid : (-(∫ r in Ioo c d, f r) / (d - c)) ^ 2 * (d - c) +
        2 * (-(∫ r in Ioo c d, f r) / (d - c)) * (∫ r in Ioo c d, f r) +
        (∫ r in Ioo c d, (f r) ^ 2) =
        (∫ r in Ioo c d, (f r) ^ 2) - (∫ r in Ioo c d, f r) ^ 2 / (d - c) := by
      field_simp [hpos.ne']; ring
    rw [hid] at h
    have hdiv : (∫ r in Ioo c d, f r) ^ 2 / (d - c) ≤ ∫ r in Ioo c d, (f r) ^ 2 := by linarith
    exact (div_le_iff₀' hpos).1 hdiv

private lemma integral_mul_sq_le_of_ae_bound {s : Set ℝ} {M : ℝ} {c g : ℝ → ℝ}
    (hg : IntegrableOn (fun x ↦ (g x) ^ 2) s volume)
    (hcg : IntegrableOn (fun x ↦ (c x * g x) ^ 2) s volume)
    (hc : ∀ᵐ x ∂volume.restrict s, |c x| ≤ M) :
    ∫ x in s, (c x * g x) ^ 2 ≤ M ^ 2 * ∫ x in s, (g x) ^ 2 := by
  have hmono := integral_mono_ae hcg (hg.const_mul (M ^ 2)) (hc.mono fun x hx ↦ by
    dsimp only
    have hsq : (c x) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc
      (c x * g x) ^ 2 = (c x) ^ 2 * (g x) ^ 2 := by ring
      _ ≤ M ^ 2 * (g x) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
  rwa [MeasureTheory.integral_const_mul] at hmono

private lemma abs_half_bubble_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    |(1 / 2 : ℝ) * ((x - mesh k.castSucc) * (x - mesh k.succ))| ≤
      subdivisionMeshSize mesh ^ 2 := by
  have hnonpos : (x - mesh k.castSucc) * (x - mesh k.succ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.1.le) (sub_nonpos.2 hx.2.le)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonpos hnonpos]
  have hba_nn : 0 ≤ mesh k.succ - mesh k.castSucc :=
    sub_nonneg.2 (hmono.monotone k.castSucc_le_succ)
  have hba_le := cell_sub_le_subdivisionMeshSize mesh k
  have hnn := subdivisionMeshSize_nonneg hmono.monotone
  nlinarith [sq_nonneg (2 * x - mesh k.castSucc - mesh k.succ),
    sq_nonneg (mesh k.succ - mesh k.castSucc)]

private lemma abs_half_bubbleDeriv_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    |(1 / 2 : ℝ) * (2 * x - mesh k.castSucc - mesh k.succ)| ≤ subdivisionMeshSize mesh := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := abs_deriv_subdivisionCellBubble_le k hx
  have h2 := cell_sub_le_subdivisionMeshSize mesh k
  have hnn := subdivisionMeshSize_nonneg hmono.monotone
  linarith

private lemma abs_endpointLinearInterp_le_of_bound {a b M : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hwa : |w a| ≤ M) (hwb : |w b| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |Real.endpointLinearInterp a b w x| ≤ M := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1; subst hxa
    simpa [Real.endpointLinearInterp_def] using hwa
  · have hba : 0 < b - a := sub_pos.2 hlt
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.2 hx.2) hba.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.2 hx.1) hba.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have heq : Real.endpointLinearInterp a b w x =
        ((b - x) / (b - a)) * w a + ((x - a) / (b - a)) * w b := by
      simp only [Real.endpointLinearInterp_def]; field_simp [hba.ne']; ring
    rw [heq]
    calc
      |((b - x) / (b - a)) * w a + ((x - a) / (b - a)) * w b|
          ≤ |((b - x) / (b - a)) * w a| + |((x - a) / (b - a)) * w b| := abs_add_le _ _
      _ = ((b - x) / (b - a)) * |w a| + ((x - a) / (b - a)) * |w b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ ((b - x) / (b - a)) * M + ((x - a) / (b - a)) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hwa h1) (mul_le_mul_of_nonneg_left hwb h2)
      _ = M := by rw [← add_mul, hsum, one_mul]

private lemma abs_slope_le_of_ftc {a b M : ℝ} (hab : a < b) {w w₁ : ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Icc a b))
    (hftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₁_bdd : ∀ r ∈ Icc a b, |w₁ r| ≤ M) :
    |(w b - w a) / (b - a)| ≤ M := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [hftc a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le), abs_div, abs_of_pos hba]
  have hint : |∫ r in a..b, w₁ r| ≤ ∫ r in a..b, |w₁ r| :=
    intervalIntegral.abs_integral_le_integral_abs hab.le
  have hmono : ∫ r in a..b, |w₁ r| ≤ ∫ _ in a..b, M :=
    intervalIntegral.integral_mono_on hab.le
      (((hw₁_cont.mono (uIcc_of_le hab.le).subset).norm.congr
        fun r _ ↦ Real.norm_eq_abs _).intervalIntegrable)
      intervalIntegrable_const hw₁_bdd
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (div_le_div_of_nonneg_right (hint.trans hmono) hba.le).trans_eq (by field_simp [hba.ne'])

private lemma z_rep_bounds_gen {xl xr : ℝ} (hlr : xl < xr)
    (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2) :
    let z_rep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
    let z₁ : ℝ → ℝ := fun x ↦
      Wkp.derivIntervalRepresentativeL hlr Z (projIcc xl xr hlr.le x)
    (∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, z_rep t - z_rep s = ∫ r in s..t, z₁ r) ∧
    MemLp z₁ 2 (volume.restrict (Ioo xl xr)) ∧
    (∫ r in Ioo xl xr, (z₁ r) ^ 2 ≤ ‖Z‖ ^ 2) ∧
    (∀ r ∈ Icc xl xr, |z₁ r| ≤ ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖ * ‖Z‖) ∧
    (∀ x ∈ Icc xl xr, |z_rep x| ≤ ‖W1p.intervalRepresentativeL (p := 2) hlr‖ * ‖Z‖) := by
  dsimp only
  set z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  set z₁ : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hlr Z (projIcc xl xr hlr.le x)
  have hftc_z : ∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr, z_rep t - z_rep s = ∫ r in s..t, z₁ r := by
    intro s hs t ht
    rw [show z_rep t = W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) ⟨t, ht⟩ by
        simp [z_rep, projIcc_of_mem hlr.le ht],
      show z_rep s = W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) ⟨s, hs⟩ by
        simp [z_rep, projIcc_of_mem hlr.le hs],
      ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr
        (Wkp.lowerOrder 1 Z) ⟨s, hs⟩ ⟨t, ht⟩]
    have hae_Icc :
        (W1p.gradient (Wkp.lowerOrder 1 Z) : ℝ → ℝ) =ᵐ[volume.restrict (Icc xl xr)] z₁ := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr Z
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae_Icc] with r hr hrI
    exact hr ((uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hrI)
  have hz1_cont : Continuous z₁ :=
    (Wkp.derivIntervalRepresentativeL hlr Z).continuous.comp continuous_projIcc
  have hz1_lp : MemLp z₁ 2 (volume.restrict (Ioo xl xr)) :=
    memLp_two_of_integrableOn_sq
      ((hz1_cont.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((hz1_cont.continuousOn.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hz1_norm : ∫ r in Ioo xl xr, (z₁ r) ^ 2 ≤ ‖Z‖ ^ 2 := by
    have hsq : ∫ r in Ioo xl xr, (z₁ r) ^ 2 = ‖W1p.gradient (Wkp.lowerOrder 1 Z)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr
        Z).mono fun x hx ↦ ?_)
      dsimp only [z₁]; rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [hsq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((W1p.norm_gradient_le _).trans (Wkp.norm_lowerOrder_le 1 Z)) 2
  have hz1_sup : ∀ r ∈ Icc xl xr,
      |z₁ r| ≤ ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖ * ‖Z‖ := fun r hr ↦ by
    have heq : z₁ r = Wkp.derivIntervalRepresentativeL (p := 2) hlr Z ⟨r, hr⟩ := by
      simp [z₁, projIcc_of_mem hlr.le hr]
    rw [heq, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (ContinuousLinearMap.le_opNorm _ Z)
  have hz_sup : ∀ x ∈ Icc xl xr,
      |z_rep x| ≤ ‖W1p.intervalRepresentativeL (p := 2) hlr‖ * ‖Z‖ := fun x hx ↦ by
    have heq : z_rep x =
        W1p.intervalRepresentativeL (p := 2) hlr (Wkp.lowerOrder 1 Z) ⟨x, hx⟩ := by
      simp [z_rep, projIcc_of_mem hlr.le hx]
    rw [heq, ← Real.norm_eq_abs]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans
      (ContinuousLinearMap.le_opNorm _ _)).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 Z) (norm_nonneg _))
  exact ⟨hftc_z, hz1_lp, hz1_norm, hz1_sup, hz_sup⟩

private lemma value_nodalP1InterpW1p_ae_loc {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.value (nodalP1InterpW1p hlr hmesh w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), w (mesh j) * globalHatBasis mesh j x := by
  have hval : W1p.value (nodalP1InterpW1p hlr hmesh w) =
      ∑ j : Fin (N + 2), w (mesh j) • W1p.value (hatBasisW1p hlr hmesh j) := by
    rw [nodalP1InterpW1p_def, ← W1p.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.valueL_apply]
  rw [hval]
  exact coeFn_sum_smul_ae _ _ _ (value_hatBasisW1p_ae hlr hmesh)

private lemma gradient_nodalP1InterpW1p_ae_loc {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (w : ℝ → ℝ) :
    (W1p.gradient (nodalP1InterpW1p hlr hmesh w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), w (mesh j) * globalHatBasisDeriv mesh j x := by
  have hgrad : W1p.gradient (nodalP1InterpW1p hlr hmesh w) =
      ∑ j : Fin (N + 2), w (mesh j) • W1p.gradient (hatBasisW1p hlr hmesh j) := by
    rw [nodalP1InterpW1p_def, ← W1p.gradientL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.gradientL_apply]
  rw [hgrad]
  exact coeFn_sum_smul_ae _ _ _ (gradient_hatBasisW1p_ae hlr hmesh)

private lemma nodalP1InterpW1p_sub_modified_value_ae {N : ℕ} {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (z_rep : ℝ → ℝ) :
    ((W1p.value (nodalP1InterpW1p hlr hmesh z_rep) -
      W1p.value (∑ j : Fin (N + 2), z_rep (mesh j) •
        modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), z_rep (mesh j) *
        (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x) := by
  have hv2 : W1p.value (∑ j : Fin (N + 2), z_rep (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) =
      ∑ j : Fin (N + 2), z_rep (mesh j) •
        W1p.value (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) := by
    rw [← W1p.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.valueL_apply]
  rw [hv2]
  filter_upwards [Lp.coeFn_sub (W1p.value (nodalP1InterpW1p hlr hmesh z_rep))
      (∑ j : Fin (N + 2), z_rep (mesh j) •
        W1p.value (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j)),
    value_nodalP1InterpW1p_ae_loc hlr hmesh z_rep,
    coeFn_sum_smul_ae _ _ _ (value_modifiedBasisW1p_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh)]
    with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_value_nodalP1InterpW1p_sub_modified_le {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    ∃ C_v2 > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
      (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2),
      let z_rep : ℝ → ℝ := fun x ↦
        W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
      let w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
        ∑ j : Fin (N + 2), z_rep (mesh j) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
      ‖W1p.value (nodalP1InterpW1p hlr hmesh z_rep) - W1p.value w_star‖ ^ 2 ≤
        C_v2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by
  obtain ⟨_, _, Mβ, hMβ0, hMβ⟩ := exists_w1p_and_memLp_top_deriv_div_self hlr hβ₀ hβ_cd hB hβ_ge
  obtain ⟨Mq, hMq0, hMq⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set Mq' : ℝ := Mq / β₀
  have hMq'0 : 0 ≤ Mq' := div_nonneg hMq0 hβ₀.le
  have hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq' := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMq0 (hMq x hx) hβ₀ (hβ_ge x hx)
  set L : ℝ := xr - xl
  have hL : 0 < L := sub_pos.2 hlr
  set Mv : ℝ := ‖W1p.intervalRepresentativeL (p := 2) hlr‖
  have hMv : 0 ≤ Mv := norm_nonneg _
  set C_v2 : ℝ := 2 * (L ^ 2 * Mβ ^ 2 + L ^ 3 * Mv ^ 2 * Mq' ^ 2) + 1
  refine ⟨C_v2, by positivity, fun {N} {mesh} hmesh Z ↦ ?_⟩
  dsimp only
  set z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  set z₁ : ℝ → ℝ := fun x ↦
    Wkp.derivIntervalRepresentativeL hlr Z (projIcc xl xr hlr.le x)
  set w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    ∑ j : Fin (N + 2), z_rep (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
  obtain ⟨hftc_z, hz1_lp, hz1_norm, _, hz_sup⟩ := z_rep_bounds_gen hlr Z
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
  have hcell_slope : ∀ k : Fin (N + 1),
      ((z_rep (mesh k.succ) - z_rep (mesh k.castSucc)) / (mesh k.succ - mesh k.castSucc)) ^ 2 ≤
        (mesh k.succ - mesh k.castSucc)⁻¹ *
          ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (z₁ r) ^ 2 := by
    intro k
    set a := mesh k.castSucc
    set b := mesh k.succ
    have hk_lt : a < b := hmesh.apply_castSucc_lt_succ k
    have hba : 0 < b - a := sub_pos.2 hk_lt
    have hk_Ioo : Ioo a b ⊆ Ioo xl xr :=
      Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    have heq : z_rep b - z_rep a = ∫ r in Ioo a b, z₁ r := by
      linarith [hftc_z a (hmesh.isIntervalSubdivision.mem_Icc k.castSucc)
        b (hmesh.isIntervalSubdivision.mem_Icc k.succ),
        intervalIntegral.integral_of_le (f := z₁) (μ := volume) hk_lt.le,
        integral_Ioc_eq_integral_Ioo (f := z₁) (μ := volume) (x := a) (y := b)]
    have hcs := sq_setIntegral_Ioo_le hk_lt.le
      (hz1_lp.mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
    rw [heq]
    calc
      ((∫ r in Ioo a b, z₁ r) / (b - a)) ^ 2 = (∫ r in Ioo a b, z₁ r) ^ 2 / (b - a) ^ 2 :=
        div_pow _ _ _
      _ ≤ ((b - a) * ∫ r in Ioo a b, (z₁ r) ^ 2) / (b - a) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (b - a)⁻¹ * ∫ r in Ioo a b, (z₁ r) ^ 2 := by field_simp [hba.ne']
  have hv_ae := nodalP1InterpW1p_sub_modified_value_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh z_rep
  have hlen_sum : (∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) = L := by
    have hint := setIntegral_Ioo_eq_sum_cell_integral hmesh
      (integrableOn_const (hs := by simp [Real.volume_Ioo]) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo xl xr) volume)
    simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (sub_nonneg.2 hlr.le)] at hint
    refine (Finset.sum_congr rfl fun k _ ↦
      (ENNReal.toReal_ofReal (sub_nonneg.2 (hmesh.apply_castSucc_lt_succ k).le)).symm).trans ?_
    exact hint.symm
  rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hv_ae]
  have hcell_v : ∀ k : Fin (N + 1),
      (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (∑ j : Fin (N + 2), z_rep (mesh j) *
          (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x)) ^ 2) ≤
      2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 *
        (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (z₁ r) ^ 2) +
      2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
        (mesh k.succ - mesh k.castSucc) := by
    intro k
    set a := mesh k.castSucc
    set b := mesh k.succ
    have hk_lt : a < b := hmesh.apply_castSucc_lt_succ k
    have hk_Ioo : Ioo a b ⊆ Ioo xl xr :=
      Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    set zI := Real.endpointLinearInterp a b z_rep
    set zI' := (z_rep b - z_rep a) / (b - a)
    have h_int_v : IntegrableOn (fun x ↦
        (∑ j : Fin (N + 2), z_rep (mesh j) *
          (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x)) ^ 2)
        (Ioo a b) volume := by
      have hall : IntegrableOn (fun x ↦
          ((W1p.value (nodalP1InterpW1p hlr hmesh z_rep) - W1p.value w_star :
            Lp ℝ 2 (volume.restrict (Ioo xl xr))) x) ^ 2) (Ioo xl xr) volume :=
        (Lp.memLp _).integrable_sq
      refine (hall.mono_set hk_Ioo).congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_Ioo hv_ae] with x hx
      exact congrArg (· ^ 2) hx
    have hpt : ∀ᵐ x ∂volume.restrict (Ioo a b),
        (∑ j : Fin (N + 2), z_rep (mesh j) *
          (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x)) ^ 2 ≤
        2 * (subdivisionMeshSize mesh ^ 2 * Mβ * zI') ^ 2 +
        2 * (subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxIcc := Ioo_subset_Icc_self hx
      have hbub := subdivisionCellBubble_eq_on_cell hmesh.strictMono k hxIcc
      have hhat := sum_all_hatBasis_eq_endpointLinearInterp hmesh z_rep k hxIcc
      have hdhat := sum_all_hatBasisDeriv_eq_slope hmesh z_rep k hx
      have hsum : (∑ j : Fin (N + 2), z_rep (mesh j) *
          (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x)) =
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI' -
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x := by
        have h1 : ∀ j : Fin (N + 2), z_rep (mesh j) *
            (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x) =
            ((1 / 2 : ℝ) * (deriv β x / β x) * ((x - a) * (x - b))) *
              (z_rep (mesh j) * globalHatBasisDeriv mesh j x) -
            ((1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b))) *
              (z_rep (mesh j) * globalHatBasis mesh j x) := by
          intro j; simp only [modifiedHatBasisFunAll_def, hbub]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [zI, zI']; rw [hhat, hdhat]; ring
      rw [hsum]
      have hzI_le : |zI x| ≤ Mv * ‖Z‖ :=
        abs_endpointLinearInterp_le_of_bound hk_lt.le
          (hz_sup a (hmesh.isIntervalSubdivision.mem_Icc k.castSucc))
          (hz_sup b (hmesh.isIntervalSubdivision.mem_Icc k.succ)) hxIcc
      have ht1 : (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI') ^ 2 ≤
          (subdivisionMeshSize mesh ^ 2 * Mβ * zI') ^ 2 := by
        have h1 : |((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI'| ≤
            subdivisionMeshSize mesh ^ 2 * Mβ * |zI'| := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
              (abs_nonneg _) (sq_nonneg _)) (abs_nonneg _)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by rw [mul_pow, sq_abs, ← mul_pow])
      have ht2 : (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 ≤
          (subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖) ^ 2 := by
        have h1 : |((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x| ≤
            subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖ := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul
            (mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) (hMq' x (hk_Ioo hx))
              (abs_nonneg _) (sq_nonneg _))
            hzI_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq_id : (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI' -
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 ≤
          2 * (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI') ^ 2 +
          2 * (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 := by
        have hnn := sq_nonneg (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI' +
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x)
        linarith [show (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI' -
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 +
          (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI' +
          ((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 =
          2 * (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (deriv β x / β x)) * zI') ^ 2 +
          2 * (((1 / 2 : ℝ) * ((x - a) * (x - b)) * (q x / β x)) * zI x) ^ 2 by ring]
      linarith [hsq_id, ht1, ht2]
    have hmono := integral_mono_ae h_int_v
      (integrableOn_const (hs := by simp [Real.volume_Ioo]) :
        IntegrableOn (fun _ : ℝ ↦ 2 * (subdivisionMeshSize mesh ^ 2 * Mβ * zI') ^ 2 +
          2 * (subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖) ^ 2) (Ioo a b) volume) hpt
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hk_lt.le), smul_eq_mul] at hmono
    have hba : 0 < b - a := sub_pos.2 hk_lt
    have hh4 : subdivisionMeshSize mesh ^ 4 ≤ L ^ 2 * subdivisionMeshSize mesh ^ 2 := by
      calc
        subdivisionMeshSize mesh ^ 4 =
            subdivisionMeshSize mesh ^ 2 * subdivisionMeshSize mesh ^ 2 := by ring
        _ ≤ L ^ 2 * subdivisionMeshSize mesh ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh_nn hh_le 2) (sq_nonneg _)
    have hterm1 : (b - a) * (2 * (subdivisionMeshSize mesh ^ 2 * Mβ * zI') ^ 2) ≤
        2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 * ∫ r in Ioo a b, (z₁ r) ^ 2 := by
      have h1 : (b - a) * (zI' ^ 2) ≤ ∫ r in Ioo a b, (z₁ r) ^ 2 := by
        calc
          (b - a) * (zI' ^ 2) ≤ (b - a) * ((b - a)⁻¹ * ∫ r in Ioo a b, (z₁ r) ^ 2) :=
            mul_le_mul_of_nonneg_left (hcell_slope k) hba.le
          _ = ∫ r in Ioo a b, (z₁ r) ^ 2 := by field_simp [hba.ne']
      calc
        (b - a) * (2 * (subdivisionMeshSize mesh ^ 2 * Mβ * zI') ^ 2) =
            2 * subdivisionMeshSize mesh ^ 4 * Mβ ^ 2 * ((b - a) * (zI' ^ 2)) := by ring
        _ ≤ 2 * (L ^ 2 * subdivisionMeshSize mesh ^ 2) * Mβ ^ 2 *
              ∫ r in Ioo a b, (z₁ r) ^ 2 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hh4 (by norm_num)) (sq_nonneg _))
              h1 (mul_nonneg hba.le (sq_nonneg _)) (by positivity)
        _ = 2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 *
              ∫ r in Ioo a b, (z₁ r) ^ 2 := by ring
    have hterm2 : (b - a) * (2 * (subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖) ^ 2) ≤
        2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * (b - a) := by
      calc
        (b - a) * (2 * (subdivisionMeshSize mesh ^ 2 * Mq' * Mv * ‖Z‖) ^ 2) =
            2 * subdivisionMeshSize mesh ^ 4 * Mv ^ 2 * Mq' ^ 2 * ‖Z‖ ^ 2 * (b - a) := by ring
        _ ≤ 2 * (L ^ 2 * subdivisionMeshSize mesh ^ 2) * Mv ^ 2 * Mq' ^ 2 * ‖Z‖ ^ 2 *
              (b - a) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hh4 (by norm_num)) (sq_nonneg _)) (sq_nonneg _))
                (sq_nonneg _)) hba.le
        _ = 2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
              (b - a) := by ring
    exact hmono.trans ((mul_add _ _ _).trans_le (add_le_add hterm1 hterm2))
  have hz1_int_sum : (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (z₁ r) ^ 2) ≤
      ‖Z‖ ^ 2 := by
    rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh hz1_lp.integrable_sq]
    exact hz1_norm
  have hc_nn : 0 ≤ 2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg L)) (sq_nonneg Mβ)) (sq_nonneg _)
  calc
    (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (∑ j : Fin (N + 2), z_rep (mesh j) *
          (globalHatBasis mesh j x - modifiedHatBasisFunAll β q mesh j x)) ^ 2)
        ≤ ∑ k : Fin (N + 1), (2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 *
            (∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (z₁ r) ^ 2) +
          2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            (mesh k.succ - mesh k.castSucc)) := Finset.sum_le_sum fun k _ ↦ hcell_v k
    _ = 2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 *
          (∑ k : Fin (N + 1), ∫ r in Ioo (mesh k.castSucc) (mesh k.succ), (z₁ r) ^ 2) +
        2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          (∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 +
          2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * L := by
      rw [hlen_sum]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hz1_int_sum hc_nn) _
    _ ≤ C_v2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by
      have hle : 2 * (L ^ 2 * Mβ ^ 2 + L ^ 3 * Mv ^ 2 * Mq' ^ 2) ≤ C_v2 := by
        simp only [C_v2]; linarith
      calc
        2 * L ^ 2 * Mβ ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 +
            2 * L ^ 2 * Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * L
            = (2 * (L ^ 2 * Mβ ^ 2 + L ^ 3 * Mv ^ 2 * Mq' ^ 2)) *
                (subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2) := by ring
        _ ≤ C_v2 * (subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = C_v2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by ring

private lemma norm_gradient_cell_sub_modified_le_gen {N : ℕ} {xl xr β₀ Mβ Mq' L Mv Md : ℝ}
    {β q : ℝ → ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr)) (hq_cont : ContinuousOn q (Ioo xl xr))
    (hMβ0 : 0 ≤ Mβ) (hMβ : ∀ x ∈ Ioo xl xr, |deriv β x / β x| ≤ Mβ)
    (hMq'0 : 0 ≤ Mq') (hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq')
    (hL : L = xr - xl) (hL_pos : 0 < L)
    (hMv : Mv = ‖W1p.intervalRepresentativeL (p := 2) hlr‖) (hMv0 : 0 ≤ Mv)
    (hMd : Md = ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖) (hMd0 : 0 ≤ Md)
    {Rβ₀ Rq₀ : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2)
    (hftc_z : ∀ s ∈ Icc xl xr, ∀ t ∈ Icc xl xr,
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le t) -
        W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le s) =
      ∫ r in s..t, Wkp.derivIntervalRepresentativeL hlr Z (projIcc xl xr hlr.le r))
    (hz1_sup : ∀ r ∈ Icc xl xr,
      |Wkp.derivIntervalRepresentativeL hlr Z (projIcc xl xr hlr.le r)| ≤
        ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖ * ‖Z‖)
    (hz_sup : ∀ x ∈ Icc xl xr,
      |W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)| ≤
        ‖W1p.intervalRepresentativeL (p := 2) hlr‖ * ‖Z‖)
    (h_int_g : ∀ k : Fin (N + 1), IntegrableOn (fun x ↦
      (∑ j : Fin (N + 2),
        W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le (mesh j)) * (
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x)) ^ 2)
      (Ioo (mesh k.castSucc) (mesh k.succ)) volume)
    (k : Fin (N + 1)) :
    let z_rep : ℝ → ℝ := fun x ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
    (∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
      (∑ j : Fin (N + 2), z_rep (mesh j) * (
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x)) ^ 2) ≤
    5 * (L ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
      ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), (W1p.gradient Rβ₀ x) ^ 2) +
    5 * (Mβ ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
      (mesh k.succ - mesh k.castSucc)) +
    5 * (L ^ 2 * Mv ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
      ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), (W1p.gradient Rq₀ x) ^ 2) +
    5 * (Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
      (mesh k.succ - mesh k.castSucc)) +
    5 * (L ^ 2 * Mq' ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
      (mesh k.succ - mesh k.castSucc)) := by
  dsimp only
  subst hL hMv hMd
  set L : ℝ := xr - xl
  set Mv : ℝ := ‖W1p.intervalRepresentativeL (p := 2) hlr‖
  set Md : ℝ := ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖
  set z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
  have hh_le := subdivisionMeshSize_le_length hmesh.isIntervalSubdivision
  have hβ_cont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
    (hβ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ_cd.continuousOn
      fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  have hqβ_cont : ContinuousOn (fun x ↦ q x / β x) (Ioo xl xr) :=
    hq_cont.div hβ_cd.continuousOn fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  set a := mesh k.castSucc
  set b := mesh k.succ
  have hk_lt : a < b := hmesh.apply_castSucc_lt_succ k
  have hk_sub : Icc a b ⊆ Icc xl xr :=
    Icc_subset_Icc (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  have hk_Ioo : Ioo a b ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
  set zI := Real.endpointLinearInterp a b z_rep
  set zI' := (z_rep b - z_rep a) / (b - a)
  have hzI_le : ∀ x ∈ Icc a b, |zI x| ≤ Mv * ‖Z‖ := fun x hx ↦
    abs_endpointLinearInterp_le_of_bound hk_lt.le
      (hz_sup a (hmesh.isIntervalSubdivision.mem_Icc k.castSucc))
      (hz_sup b (hmesh.isIntervalSubdivision.mem_Icc k.succ)) hx
  have hzI'_le : |zI'| ≤ Md * ‖Z‖ :=
    abs_slope_le_of_ftc hk_lt
      (((Wkp.derivIntervalRepresentativeL hlr Z).continuous.comp continuous_projIcc
        ).continuousOn.mono hk_sub)
      (fun s hs t ht ↦ hftc_z s (hk_sub hs) t (hk_sub ht))
      (fun r hr ↦ hz1_sup r (hk_sub hr))
  let J1 : ℝ → ℝ := fun x ↦ ((1 / 2 : ℝ) * ((x - a) * (x - b)) * zI') * W1p.gradient Rβ₀ x
  let J2 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b) * zI'
  let J3 : ℝ → ℝ := fun x ↦ (-(1 / 2 : ℝ) * ((x - a) * (x - b)) * zI x) * W1p.gradient Rq₀ x
  let J4 : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b) * zI x
  let J5 : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b)) * zI'
  have hid_g : (fun x ↦ ∑ j : Fin (N + 2), z_rep (mesh j) * (
      (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
        globalHatBasisDeriv mesh j x +
      (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
        globalHatBasisDeriv mesh j x -
      (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
        globalHatBasis mesh j x -
      (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
        globalHatBasis mesh j x -
      (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
        globalHatBasisDeriv mesh j x)) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ J1 x + J2 x + J3 x + J4 x + J5 x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc := Ioo_subset_Icc_self hx
    have hbub := subdivisionCellBubble_eq_on_cell hmesh.strictMono k hxIcc
    have hdbub := subdivisionCellBubbleDeriv_eq_of_mem_Ioo hmesh.strictMono k hx
    have hhat := sum_all_hatBasis_eq_endpointLinearInterp hmesh z_rep k hxIcc
    have hdhat := sum_all_hatBasisDeriv_eq_slope hmesh z_rep k hx
    have h1 : ∀ j : Fin (N + 2), z_rep (mesh j) * (
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x) =
        ((1 / 2 : ℝ) * ((x - a) * (x - b)) * W1p.gradient Rβ₀ x) *
          (z_rep (mesh j) * globalHatBasisDeriv mesh j x) +
        ((1 / 2 : ℝ) * (deriv β x / β x) * (2 * x - a - b)) *
          (z_rep (mesh j) * globalHatBasisDeriv mesh j x) -
        ((1 / 2 : ℝ) * ((x - a) * (x - b)) * W1p.gradient Rq₀ x) *
          (z_rep (mesh j) * globalHatBasis mesh j x) -
        ((1 / 2 : ℝ) * (q x / β x) * (2 * x - a - b)) *
          (z_rep (mesh j) * globalHatBasis mesh j x) -
        ((1 / 2 : ℝ) * (q x / β x) * ((x - a) * (x - b))) *
          (z_rep (mesh j) * globalHatBasisDeriv mesh j x) := by
      intro j; rw [hbub, hdbub]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [zI, zI', J1, J2, J3, J4, J5]; rw [hhat, hdhat]; ring
  have hc1_bdd : ∀ x ∈ Ioo a b,
      |((1 / 2 : ℝ) * ((x - a) * (x - b)) * zI')| ≤ L * Md * subdivisionMeshSize mesh * ‖Z‖ :=
    fun x hx ↦ by
      rw [abs_mul]
      have h1 := mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx) hzI'_le
        (abs_nonneg _) (sq_nonneg _)
      have h2 : subdivisionMeshSize mesh ^ 2 * (Md * ‖Z‖) ≤
          L * Md * subdivisionMeshSize mesh * ‖Z‖ := by
        calc
          subdivisionMeshSize mesh ^ 2 * (Md * ‖Z‖) =
              subdivisionMeshSize mesh * (Md * subdivisionMeshSize mesh * ‖Z‖) := by ring
          _ ≤ L * (Md * subdivisionMeshSize mesh * ‖Z‖) :=
            mul_le_mul_of_nonneg_right hh_le (by positivity)
          _ = L * Md * subdivisionMeshSize mesh * ‖Z‖ := by ring
      exact h1.trans h2
  have hc3_bdd : ∀ x ∈ Ioo a b,
      |(-(1 / 2 : ℝ) * ((x - a) * (x - b)) * zI x)| ≤
        L * Mv * subdivisionMeshSize mesh * ‖Z‖ :=
    fun x hx ↦ by
      have habs : |-(1 / 2 : ℝ) * ((x - a) * (x - b)) * zI x| =
          |(1 / 2 : ℝ) * ((x - a) * (x - b))| * |zI x| := by
        rw [abs_mul, show -(1 / 2 : ℝ) * ((x - a) * (x - b)) =
          -((1 / 2 : ℝ) * ((x - a) * (x - b))) by ring, abs_neg]
      rw [habs]
      have h1 := mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx)
        (hzI_le x (Ioo_subset_Icc_self hx)) (abs_nonneg _) (sq_nonneg _)
      have h2 : subdivisionMeshSize mesh ^ 2 * (Mv * ‖Z‖) ≤
          L * Mv * subdivisionMeshSize mesh * ‖Z‖ := by
        calc
          subdivisionMeshSize mesh ^ 2 * (Mv * ‖Z‖) =
              subdivisionMeshSize mesh * (Mv * subdivisionMeshSize mesh * ‖Z‖) := by ring
          _ ≤ L * (Mv * subdivisionMeshSize mesh * ‖Z‖) :=
            mul_le_mul_of_nonneg_right hh_le (by positivity)
          _ = L * Mv * subdivisionMeshSize mesh * ‖Z‖ := by ring
      exact h1.trans h2
  have hJ1_lp : MemLp J1 2 (volume.restrict (Ioo a b)) := by
    have hc : MemLp (fun x ↦ (1 / 2 : ℝ) * ((x - a) * (x - b)) * zI') ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo) (L * Md * subdivisionMeshSize mesh * ‖Z‖)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hc1_bdd x hx)
    exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
      ((Lp.memLp (W1p.gradient Rβ₀)).mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
  have hJ3_lp : MemLp J3 2 (volume.restrict (Ioo a b)) := by
    have hc : MemLp (fun x ↦ -(1 / 2 : ℝ) * ((x - a) * (x - b)) * zI x) ∞
        (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).mul
        (Real.continuous_endpointLinearInterp a b z_rep).continuousOn).aestronglyMeasurable
        measurableSet_Ioo) (L * Mv * subdivisionMeshSize mesh * ‖Z‖)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hc3_bdd x hx)
    exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc
      ((Lp.memLp (W1p.gradient Rq₀)).mono_measure (Measure.restrict_mono hk_Ioo le_rfl))
  have hJ2_bdd : ∀ x ∈ Ioo a b, |J2 x| ≤ Mβ * Md * subdivisionMeshSize mesh * ‖Z‖ :=
    fun x hx ↦ by
      have habs : |J2 x| = |(1 / 2 : ℝ) * (2 * x - a - b)| * |deriv β x / β x| * |zI'| := by
        rw [← abs_mul, ← abs_mul]; exact congrArg abs (by dsimp only [J2]; ring)
      rw [habs]
      exact (mul_le_mul
        (mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx) (hMβ x (hk_Ioo hx))
          (abs_nonneg _) hh_nn)
        hzI'_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hJ4_bdd : ∀ x ∈ Ioo a b,
      |J4 x| ≤ Mq' * Mv * subdivisionMeshSize mesh * ‖Z‖ :=
    fun x hx ↦ by
      have habs : |J4 x| = |(1 / 2 : ℝ) * (2 * x - a - b)| * |q x / β x| * |zI x| := by
        rw [← abs_mul, ← abs_mul, ← abs_neg]; exact congrArg abs (by dsimp only [J4]; ring)
      rw [habs]
      exact (mul_le_mul (mul_le_mul (abs_half_bubbleDeriv_le hmesh.strictMono k hx)
        (hMq' x (hk_Ioo hx)) (abs_nonneg _) hh_nn) (hzI_le x (Ioo_subset_Icc_self hx))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hJ5_bdd : ∀ x ∈ Ioo a b,
      |J5 x| ≤ L * Mq' * Md * subdivisionMeshSize mesh * ‖Z‖ :=
    fun x hx ↦ by
      have habs : |J5 x| = |(1 / 2 : ℝ) * ((x - a) * (x - b))| * |q x / β x| * |zI'| := by
        rw [← abs_mul, ← abs_mul, ← abs_neg]; exact congrArg abs (by dsimp only [J5]; ring)
      rw [habs]
      have h1 := mul_le_mul (mul_le_mul (abs_half_bubble_le hmesh.strictMono k hx)
        (hMq' x (hk_Ioo hx)) (abs_nonneg _) (sq_nonneg _)) hzI'_le (abs_nonneg _) (by positivity)
      have h2 : subdivisionMeshSize mesh ^ 2 * Mq' * (Md * ‖Z‖) ≤
          L * Mq' * Md * subdivisionMeshSize mesh * ‖Z‖ := by
        calc
          subdivisionMeshSize mesh ^ 2 * Mq' * (Md * ‖Z‖) =
              subdivisionMeshSize mesh * (Mq' * Md * subdivisionMeshSize mesh * ‖Z‖) := by ring
          _ ≤ L * (Mq' * Md * subdivisionMeshSize mesh * ‖Z‖) :=
            mul_le_mul_of_nonneg_right hh_le (by positivity)
          _ = L * Mq' * Md * subdivisionMeshSize mesh * ‖Z‖ := by ring
      exact h1.trans h2
  have hJ2_int : IntegrableOn (fun x ↦ (J2 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp J2 ∞ (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound ((((continuousOn_const.mul (hβ_cont.mono hk_Ioo)).mul
        (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub
          continuousOn_const)).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
        (Mβ * Md * subdivisionMeshSize mesh * ‖Z‖)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hJ2_bdd x hx)
    have hm : MemLp J2 2 (volume.restrict (Ioo a b)) := by
      simpa only [mul_one] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc (memLp_const (1 : ℝ))
    exact hm.integrable_sq
  have hJ4_int : IntegrableOn (fun x ↦ (J4 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp J4 ∞ (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound ((((continuousOn_const.mul (hqβ_cont.mono hk_Ioo)).mul
        (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub
          continuousOn_const)).mul
        (Real.continuous_endpointLinearInterp a b z_rep).continuousOn).aestronglyMeasurable
        measurableSet_Ioo) (Mq' * Mv * subdivisionMeshSize mesh * ‖Z‖)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hJ4_bdd x hx)
    have hm : MemLp J4 2 (volume.restrict (Ioo a b)) := by
      simpa only [mul_one] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc (memLp_const (1 : ℝ))
    exact hm.integrable_sq
  have hJ5_int : IntegrableOn (fun x ↦ (J5 x) ^ 2) (Ioo a b) volume := by
    have hc : MemLp J5 ∞ (volume.restrict (Ioo a b)) :=
      memLp_top_of_bound ((((continuousOn_const.mul (hqβ_cont.mono hk_Ioo)).mul
        ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_id.sub continuousOn_const))).mul continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo) (L * Mq' * Md * subdivisionMeshSize mesh * ‖Z‖)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
          rw [Real.norm_eq_abs]; exact hJ5_bdd x hx)
    have hm : MemLp J5 2 (volume.restrict (Ioo a b)) := by
      simpa only [mul_one] using MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hc (memLp_const (1 : ℝ))
    exact hm.integrable_sq
  have hsum5 := integral_sq_le_five_of_ae (h_int_g k) hJ1_lp.integrable_sq hJ2_int
    hJ3_lp.integrable_sq hJ4_int hJ5_int hid_g
  have hb1 : ∫ x in Ioo a b, (J1 x) ^ 2 ≤
      L ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
        ∫ x in Ioo a b, (W1p.gradient Rβ₀ x) ^ 2 := by
    have hm := integral_mul_sq_le_of_ae_bound
      (((Lp.memLp (W1p.gradient Rβ₀)).mono_measure
        (Measure.restrict_mono hk_Ioo le_rfl)).integrable_sq)
      hJ1_lp.integrable_sq ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hc1_bdd x hx)
    exact hm.trans_eq (by ring)
  have hb3 : ∫ x in Ioo a b, (J3 x) ^ 2 ≤
      L ^ 2 * Mv ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
        ∫ x in Ioo a b, (W1p.gradient Rq₀ x) ^ 2 := by
    have hm := integral_mul_sq_le_of_ae_bound
      (((Lp.memLp (W1p.gradient Rq₀)).mono_measure
        (Measure.restrict_mono hk_Ioo le_rfl)).integrable_sq)
      hJ3_lp.integrable_sq ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hc3_bdd x hx)
    exact hm.trans_eq (by ring)
  have hb2 : ∫ x in Ioo a b, (J2 x) ^ 2 ≤
      Mβ ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * (b - a) := by
    have hm := integral_mono_ae hJ2_int
      (integrableOn_const (C := (Mβ * Md * subdivisionMeshSize mesh * ‖Z‖) ^ 2)
        (hs := by simp [Real.volume_Ioo]))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hJ2_bdd x hx) 2)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hk_lt.le), smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  have hb4 : ∫ x in Ioo a b, (J4 x) ^ 2 ≤
      Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * (b - a) := by
    have hm := integral_mono_ae hJ4_int
      (integrableOn_const (C := (Mq' * Mv * subdivisionMeshSize mesh * ‖Z‖) ^ 2)
        (hs := by simp [Real.volume_Ioo]))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hJ4_bdd x hx) 2)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hk_lt.le), smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  have hb5 : ∫ x in Ioo a b, (J5 x) ^ 2 ≤
      L ^ 2 * Mq' ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * (b - a) := by
    have hm := integral_mono_ae hJ5_int
      (integrableOn_const (C := (L * Mq' * Md * subdivisionMeshSize mesh * ‖Z‖) ^ 2)
        (hs := by simp [Real.volume_Ioo]))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hJ5_bdd x hx) 2)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hk_lt.le), smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  linarith [hsum5, hb1, hb2, hb3, hb4, hb5]

private lemma norm_gradient_nodalP1InterpW1p_sub_modified_le {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    ∃ C_g2 > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
      (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2),
      let z_rep : ℝ → ℝ := fun x ↦
        W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
      let w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
        ∑ j : Fin (N + 2), z_rep (mesh j) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
      ‖W1p.gradient (nodalP1InterpW1p hlr hmesh z_rep) - W1p.gradient w_star‖ ^ 2 ≤
        C_g2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by
  obtain ⟨hRβ₀_ex, _, Mβ, hMβ0, hMβ⟩ :=
    exists_w1p_and_memLp_top_deriv_div_self hlr hβ₀ hβ_cd hB hβ_ge
  obtain ⟨Mq, hMq0, hMq⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  set Mq' : ℝ := Mq / β₀
  have hMq'0 : 0 ≤ Mq' := div_nonneg hMq0 hβ₀.le
  have hMq' : ∀ x ∈ Ioo xl xr, |q x / β x| ≤ Mq' := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMq0 (hMq x hx) hβ₀ (hβ_ge x hx)
  let Rβ₀ := hRβ₀_ex.choose
  have hRβ₀ := hRβ₀_ex.choose_spec
  have hRq₀_ex := exists_w1p_div_of_contDiffOn_of_exists_wkp_two hlr hβ₀ hB hβ_ge hQ
  let Rq₀ := hRq₀_ex.choose
  have hRq₀ := hRq₀_ex.choose_spec
  set L : ℝ := xr - xl
  have hL : 0 < L := sub_pos.2 hlr
  set Mv : ℝ := ‖W1p.intervalRepresentativeL (p := 2) hlr‖
  have hMv : 0 ≤ Mv := norm_nonneg _
  set Md : ℝ := ‖Wkp.derivIntervalRepresentativeL (p := 2) hlr‖
  have hMd : 0 ≤ Md := norm_nonneg _
  set C_g2 : ℝ := 5 * (L ^ 2 * Md ^ 2 * ‖W1p.gradient Rβ₀‖ ^ 2 + L * Mβ ^ 2 * Md ^ 2 +
    L ^ 2 * Mv ^ 2 * ‖W1p.gradient Rq₀‖ ^ 2 + L * Mv ^ 2 * Mq' ^ 2 +
    L ^ 3 * Mq' ^ 2 * Md ^ 2) + 1
  refine ⟨C_g2, by positivity, fun {N} {mesh} hmesh Z ↦ ?_⟩
  dsimp only
  set z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  set w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    ∑ j : Fin (N + 2), z_rep (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
  obtain ⟨hftc_z, _, _, hz1_sup, hz_sup⟩ := z_rep_bounds_gen hlr Z
  have hmb_grad :=
    gradient_modifiedBasisW1p_ae hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh hRβ₀ hRq₀
  have hg_ae : ((W1p.gradient (nodalP1InterpW1p hlr hmesh z_rep) - W1p.gradient w_star :
      Lp ℝ 2 (volume.restrict (Ioo xl xr))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ ∑ j : Fin (N + 2), z_rep (mesh j) * (
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x) := by
    have hg2 : W1p.gradient w_star =
        ∑ j : Fin (N + 2), z_rep (mesh j) •
          W1p.gradient (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j) := by
      dsimp only [w_star]
      rw [← W1p.gradientL_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, W1p.gradientL_apply]
    rw [hg2]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (nodalP1InterpW1p hlr hmesh z_rep))
        (∑ j : Fin (N + 2), z_rep (mesh j) •
          W1p.gradient (modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j)),
      gradient_nodalP1InterpW1p_ae_loc hlr hmesh z_rep,
      coeFn_sum_smul_ae _ _ _ hmb_grad] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlen_sum : (∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) = L := by
    have hint := setIntegral_Ioo_eq_sum_cell_integral hmesh
      (integrableOn_const (hs := by simp [Real.volume_Ioo]) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo xl xr) volume)
    simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (sub_nonneg.2 hlr.le)] at hint
    refine (Finset.sum_congr rfl fun k _ ↦
      (ENNReal.toReal_ofReal (sub_nonneg.2 (hmesh.apply_castSucc_lt_succ k).le)).symm).trans ?_
    exact hint.symm
  have h_int_g : ∀ k : Fin (N + 1), IntegrableOn (fun x ↦
      (∑ j : Fin (N + 2), z_rep (mesh j) * (
        (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x +
        (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasisDeriv mesh j x -
        (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
          globalHatBasis mesh j x -
        (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
          globalHatBasisDeriv mesh j x)) ^ 2)
      (Ioo (mesh k.castSucc) (mesh k.succ)) volume := fun k ↦ by
    have hk_Ioo : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
      Ioo_subset_Ioo (hmesh.isIntervalSubdivision.mem_Icc k.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc k.succ).2
    have hall : IntegrableOn (fun x ↦
        ((W1p.gradient (nodalP1InterpW1p hlr hmesh z_rep) - W1p.gradient w_star :
          Lp ℝ 2 (volume.restrict (Ioo xl xr))) x) ^ 2) (Ioo xl xr) volume :=
      (Lp.memLp _).integrable_sq
    refine (hall.mono_set hk_Ioo).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk_Ioo hg_ae] with x hx
    exact congrArg (· ^ 2) hx
  rw [norm_lp_two_sq_eq_sum_cell_integral hmesh hg_ae]
  have hcell_g := norm_gradient_cell_sub_modified_le_gen hlr hβ₀ hβ_ge hβ_cd hq_cont
    hMβ0 hMβ hMq'0 hMq' rfl hL rfl hMv rfl hMd hmesh Z hftc_z hz1_sup hz_sup h_int_g
  have hRβ_norm : ∫ x in Ioo xl xr, (W1p.gradient Rβ₀ x) ^ 2 = ‖W1p.gradient Rβ₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hRq_norm : ∫ x in Ioo xl xr, (W1p.gradient Rq₀ x) ^ 2 = ‖W1p.gradient Rq₀‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  calc
    (∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
        (∑ j : Fin (N + 2), z_rep (mesh j) * (
          (1 / 2 : ℝ) * W1p.gradient Rβ₀ x * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh j x +
          (1 / 2 : ℝ) * (deriv β x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasisDeriv mesh j x -
          (1 / 2 : ℝ) * W1p.gradient Rq₀ x * subdivisionCellBubble mesh x *
            globalHatBasis mesh j x -
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubbleDeriv mesh x *
            globalHatBasis mesh j x -
          (1 / 2 : ℝ) * (q x / β x) * subdivisionCellBubble mesh x *
            globalHatBasisDeriv mesh j x)) ^ 2)
        ≤ ∑ k : Fin (N + 1), (
          5 * (L ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), (W1p.gradient Rβ₀ x) ^ 2) +
          5 * (Mβ ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            (mesh k.succ - mesh k.castSucc)) +
          5 * (L ^ 2 * Mv ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), (W1p.gradient Rq₀ x) ^ 2) +
          5 * (Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            (mesh k.succ - mesh k.castSucc)) +
          5 * (L ^ 2 * Mq' ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
            (mesh k.succ - mesh k.castSucc))) := Finset.sum_le_sum fun k _ ↦ hcell_g k
    _ = 5 * (L ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          ∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (W1p.gradient Rβ₀ x) ^ 2) +
        5 * (Mβ ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          ∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) +
        5 * (L ^ 2 * Mv ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          ∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ),
            (W1p.gradient Rq₀ x) ^ 2) +
        5 * (Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          ∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) +
        5 * (L ^ 2 * Mq' ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 *
          ∑ k : Fin (N + 1), (mesh k.succ - mesh k.castSucc)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ C_g2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by
      rw [← setIntegral_Ioo_eq_sum_cell_integral hmesh (Lp.memLp (W1p.gradient Rβ₀)).integrable_sq,
        ← setIntegral_Ioo_eq_sum_cell_integral hmesh (Lp.memLp (W1p.gradient Rq₀)).integrable_sq,
        hRβ_norm, hRq_norm, hlen_sum]
      have hle : 5 * (L ^ 2 * Md ^ 2 * ‖W1p.gradient Rβ₀‖ ^ 2 + L * Mβ ^ 2 * Md ^ 2 +
          L ^ 2 * Mv ^ 2 * ‖W1p.gradient Rq₀‖ ^ 2 + L * Mv ^ 2 * Mq' ^ 2 +
          L ^ 3 * Mq' ^ 2 * Md ^ 2) ≤ C_g2 := by
        simp only [C_g2]; linarith
      calc
        5 * (L ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * ‖W1p.gradient Rβ₀‖ ^ 2) +
            5 * (Mβ ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * L) +
            5 * (L ^ 2 * Mv ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * ‖W1p.gradient Rq₀‖ ^ 2) +
            5 * (Mv ^ 2 * Mq' ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * L) +
            5 * (L ^ 2 * Mq' ^ 2 * Md ^ 2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 * L)
            = (5 * (L ^ 2 * Md ^ 2 * ‖W1p.gradient Rβ₀‖ ^ 2 + L * Mβ ^ 2 * Md ^ 2 +
                L ^ 2 * Mv ^ 2 * ‖W1p.gradient Rq₀‖ ^ 2 + L * Mv ^ 2 * Mq' ^ 2 +
                L ^ 3 * Mq' ^ 2 * Md ^ 2)) *
              (subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2) := by ring
        _ ≤ C_g2 * (subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = C_g2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := by ring

private lemma norm_nodalP1InterpW1p_sub_modified_le {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    ∃ C_diff > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
      (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2),
      let z_rep : ℝ → ℝ := fun x ↦
        W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
      let w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
        ∑ j : Fin (N + 2), z_rep (mesh j) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
      ‖nodalP1InterpW1p hlr hmesh z_rep - w_star‖ ≤
        C_diff * subdivisionMeshSize mesh * ‖Z‖ := by
  obtain ⟨C_v2, hCv, hv⟩ :=
    norm_value_nodalP1InterpW1p_sub_modified_le hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
  obtain ⟨C_g2, hCg, hg⟩ :=
    norm_gradient_nodalP1InterpW1p_sub_modified_le hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
  set C_diff : ℝ := Real.sqrt (C_v2 + C_g2)
  have hC_diff : 0 < C_diff := by positivity
  refine ⟨C_diff, hC_diff, fun {N} {mesh} hmesh Z ↦ ?_⟩
  dsimp only
  set z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  set w_star : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    ∑ j : Fin (N + 2), z_rep (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j
  have hv_sq := hv hmesh Z
  have hg_sq := hg hmesh Z
  dsimp only at hv_sq hg_sq
  have hsq : ‖nodalP1InterpW1p hlr hmesh z_rep - w_star‖ ^ 2 ≤
      (C_diff * subdivisionMeshSize mesh * ‖Z‖) ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply,
      ← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    calc
      ‖W1p.value (nodalP1InterpW1p hlr hmesh z_rep) - W1p.value w_star‖ ^ 2 +
          ‖W1p.gradient (nodalP1InterpW1p hlr hmesh z_rep) - W1p.gradient w_star‖ ^ 2
          ≤ C_v2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 +
              C_g2 * subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2 := add_le_add hv_sq hg_sq
      _ = C_diff ^ 2 * (subdivisionMeshSize mesh ^ 2 * ‖Z‖ ^ 2) := by
        simp only [C_diff]; rw [Real.sq_sqrt (by positivity)]; ring
      _ = (C_diff * subdivisionMeshSize mesh * ‖Z‖) ^ 2 := by ring
  have hnn : 0 ≤ C_diff * subdivisionMeshSize mesh * ‖Z‖ :=
    mul_nonneg (mul_nonneg hC_diff.le (subdivisionMeshSize_nonneg hmesh.strictMono.monotone))
      (norm_nonneg _)
  rwa [← sq_le_sq₀ (norm_nonneg _) hnn]

private lemma exists_modifiedBVP_h1_approx {xl xr β₀ : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (bcL bcR : EndpointBC)
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    ∃ C_adj > 0, ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
      (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
      (Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2),
      Wkp.lowerOrder 1 Z ∈ bvpTestSubmodule hlr bcL bcR →
      ∃ w_star ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR,
        ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) - w_star.1.1‖ ≤
          C_adj * subdivisionMeshSize mesh * ‖Z‖ := by
  obtain ⟨C_diff, hC_diff, hdiff⟩ :=
    norm_nodalP1InterpW1p_sub_modified_le hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ
  set C_adj : ℝ := Real.sqrt (1 + (xr - xl) ^ 2) + C_diff
  refine ⟨C_adj, by positivity, fun {N} {mesh} hmesh Z hZb ↦ ?_⟩
  let z_rep : ℝ → ℝ := fun x ↦
    W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 Z) (projIcc xl xr hlr.le x)
  let w_star : bvpTestSubmodule hlr bcL bcR :=
    ∑ i : Fin (freeNodeCount bcL bcR N),
      z_rep (mesh (freeNodeIndex bcL bcR i)) •
        modifiedBasisBVP hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR i
  have hw_mem :
      w_star ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (modifiedBasisBVP_mem_modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh
        bcL bcR i)
  have hw_eq : w_star.1 = ∑ j : Fin (N + 2), z_rep (mesh j) •
      modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j := by
    have hcoe : w_star.1 = ∑ i : Fin (freeNodeCount bcL bcR N),
        z_rep (mesh (freeNodeIndex bcL bcR i)) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (freeNodeIndex bcL bcR i) := by
      simp [w_star, modifiedBasisBVP_coe]
    have hZb' := (mem_bvpTestSubmodule_iff hlr bcL bcR).1 hZb
    rw [sum_all_eq_sum_freeNodeIndex_add_bdy bcL bcR, ← hcoe]
    have h0 : (if bcL.isDirichlet = true then
        z_rep (mesh 0) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh 0 else 0) = 0 := by
      split_ifs with hL
      · have hz0 : z_rep (mesh 0) = 0 := by
          dsimp only [z_rep]
          rw [hmesh.isIntervalSubdivision.apply_zero,
            projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le)]
          change W1p.intervalRepresentativeL hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))
            ⟨xl, left_mem_Icc.2 hlr.le⟩ = 0
          rw [← leftTraceCLM_apply hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))]
          exact hZb'.1 hL
        rw [hz0, zero_smul]
      · rfl
    have hl : (if bcR.isDirichlet = true then
        z_rep (mesh (Fin.last (N + 1))) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh (Fin.last (N + 1)) else 0) =
        0 := by
      split_ifs with hR
      · have hzr : z_rep (mesh (Fin.last (N + 1))) = 0 := by
          dsimp only [z_rep]
          rw [hmesh.isIntervalSubdivision.apply_last,
            projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le)]
          change W1p.intervalRepresentativeL hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))
            ⟨xr, right_mem_Icc.2 hlr.le⟩ = 0
          rw [← rightTraceCLM_apply hlr (wkpOneToW1p (Wkp.lowerOrder 1 Z))]
          exact hZb'.2 hR
        rw [hzr, zero_smul]
      · rfl
    rw [h0, hl, add_zero, add_zero]
  refine ⟨w_star, hw_mem, ?_⟩
  have h1 := norm_sub_nodalP1InterpW1p_le hlr hmesh Z
  dsimp only at h1
  have h1' : ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) - nodalP1InterpW1p hlr hmesh z_rep‖ ≤
      Real.sqrt (1 + (xr - xl) ^ 2) * subdivisionMeshSize mesh * ‖Z‖ :=
    h1.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 Z)
      (mul_nonneg (Real.sqrt_nonneg _) (subdivisionMeshSize_nonneg hmesh.strictMono.monotone)))
  have h2 := hdiff hmesh Z
  dsimp only at h2
  have hdiff_coe : ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) - w_star.1.1‖ =
      ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) -
        ∑ j : Fin (N + 2), z_rep (mesh j) •
          modifiedBasisW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh j‖ := by
    rw [← hw_eq]; rfl
  rw [hdiff_coe]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1' h2).trans_eq (by simp only [C_adj]; ring))

private lemma bvp_bilin_cea_bound
    {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hsymm : ∀ u v : H, B u v = B v u)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hcoer_bd : ∀ v : H, α * ‖v‖ ^ 2 ≤ B v v)
    (hbdd : ∀ x y : H, |B x y| ≤ M * ‖x‖ * ‖y‖)
    {e e_cmp w : H} (he_eq : e_cmp = e - w) (horth : B e w = 0) :
    ‖e‖ ≤ Real.sqrt (M / α) * ‖e_cmp‖ := by
  have horth_we : B w e = 0 := by rw [hsymm, horth]
  have hbilin_cmp : B e_cmp e_cmp = B e e + B w w := by
    rw [he_eq, map_sub, map_sub, sub_apply, sub_apply, horth, horth_we]
    ring
  have hw_nn : 0 ≤ B w w := (mul_nonneg hα.le (sq_nonneg ‖w‖)).trans (hcoer_bd w)
  have hsq_le : α * ‖e‖ ^ 2 ≤ M * ‖e_cmp‖ ^ 2 := by
    have h1 : α * ‖e‖ ^ 2 ≤ B e e := hcoer_bd e
    have h2 : B e e ≤ B e_cmp e_cmp := by linarith
    have h3 : B e_cmp e_cmp ≤ M * ‖e_cmp‖ ^ 2 :=
      (le_abs_self _).trans ((hbdd e_cmp e_cmp).trans_eq (by ring))
    exact h1.trans (h2.trans h3)
  have hnorm_sq : ‖e‖ ^ 2 ≤ (Real.sqrt (M / α) * ‖e_cmp‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hM.le hα.le), div_mul_eq_mul_div, le_div_iff₀' hα]
    exact hsq_le
  exact le_of_sq_le_sq hnorm_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma compact_bvp_fem_h1_bound {xl xr M α_coer : ℝ} {β q : ℝ → ℝ}
    (hlr : xl < xr) (bcL bcR : EndpointBC)
    (hβ_inf : MemLp β ∞ (volume.restrict (Ioo xl xr)))
    (hq_inf : MemLp q ∞ (volume.restrict (Ioo xl xr)))
    (hM : 0 < M)
    (hbdd : ∀ x y : bvpTestSubmodule hlr bcL bcR,
      |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf x y| ≤ M * ‖x‖ * ‖y‖)
    (hα : 0 < α_coer)
    (hcoer_bd : ∀ v : bvpTestSubmodule hlr bcL bcR,
      α_coer * ‖v‖ ^ 2 ≤ sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf v v)
    (u_w1p u_h v_cmp : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (he_mem : u_w1p - u_h ∈ bvpTestSubmodule hlr bcL bcR)
    (he_cmp_mem : u_w1p - v_cmp ∈ bvpTestSubmodule hlr bcL bcR)
    (w_diff : bvpTestSubmodule hlr bcL bcR)
    (hw_eq : w_diff.1 = v_cmp - u_h)
    (horth : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf (u_w1p - u_h) w_diff.1 = 0) :
    ‖u_w1p - u_h‖ ≤ Real.sqrt (M / α_coer) * ‖u_w1p - v_cmp‖ := by
  let e : bvpTestSubmodule hlr bcL bcR := ⟨u_w1p - u_h, he_mem⟩
  let e_cmp : bvpTestSubmodule hlr bcL bcR := ⟨u_w1p - v_cmp, he_cmp_mem⟩
  have he_eq : e_cmp = e - w_diff := by
    ext1
    change u_w1p - v_cmp = (u_w1p - u_h) - w_diff.1
    rw [hw_eq]; abel
  have horth_ew : sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf e w_diff = 0 := by
    rw [sturmLiouvilleBVPBilinTest_apply]; exact horth
  have hcea := bvp_bilin_cea_bound (sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf)
    (sturmLiouvilleBVPBilinTest_comm hlr bcL bcR hβ_inf hq_inf) hM hα hcoer_bd hbdd he_eq
    horth_ew
  have he_norm : ‖e‖ = ‖u_w1p - u_h‖ := rfl
  have hcmp_norm : ‖e_cmp‖ = ‖u_w1p - v_cmp‖ := rfl
  rwa [he_norm, hcmp_norm] at hcea

/-- **Third-order convergence of the compact variable-coefficient FEM for general linear BCs**
(Theorem 2, lines 275–281): for `u ∈ H³(xl, xr)` solving the Sturm–Liouville BVP under any
well-posed linear boundary conditions (`IsWellPosedSLBC`: Dirichlet, Neumann, Robin, mixed,
inhomogeneous), `‖u - u_h^{new}‖_{H¹} ≤ C_{H¹} h²`, `‖u - u_h^{new}‖_e ≤ C_e h²`, and
`‖u - u_h^{new}‖_{L²} ≤ C_{L²} h³` with constants independent of the mesh. -/
theorem compact_bvp_fem_third_order_convergence {xl xr β₀ : ℝ} {β q f : ℝ → ℝ}
    (hlr : xl < xr) (bcL bcR : EndpointBC)
    (hβ₀ : 0 < β₀) (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hβ_cd : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hq_cont : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q)
    (hq0 : ∀ x ∈ Ioo xl xr, 0 ≤ q x)
    (hbc : IsWellPosedSLBC xl xr q bcL bcR)
    (F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
    (hF : W1p.value F =ᵐ[volume.restrict (Ioo xl xr)] f)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (hu : IsSturmLiouvilleBVPWeakSol hlr bcL bcR β q f (Wkp.firstOrder 2 u)) :
    ∃ C_H1 > 0, ∃ C_e > 0, ∃ C_L2 > 0,
      ∀ {N : ℕ} {mesh : Fin (N + 2) → ℝ}
        (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr),
        ‖Wkp.firstOrder 2 u -
            compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
              ((Lp.memLp (W1p.value F)).ae_eq hF) hmesh‖ ≤
          C_H1 * subdivisionMeshSize mesh ^ 2 ∧
        sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q
          (Wkp.firstOrder 2 u -
            compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
              ((Lp.memLp (W1p.value F)).ae_eq hF) hmesh) ≤
          C_e * subdivisionMeshSize mesh ^ 2 ∧
        ‖Wkp.value 3 u -
            W1p.value (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
              ((Lp.memLp (W1p.value F)).ae_eq hF) hmesh)‖ ≤
          C_L2 * subdivisionMeshSize mesh ^ 3 := by
  have hf_lp : MemLp f 2 (volume.restrict (Ioo xl xr)) := (Lp.memLp (W1p.value F)).ae_eq hF
  have hβ_inf := memLp_top_of_contDiffOn_of_exists_wkp_two hlr hβ_cd hB
  have hq_inf := memLp_top_of_continuousOn_of_exists_w1p hlr hq_cont hQ
  obtain ⟨C_reg, hC_reg, hreg⟩ :=
    exists_wkp_two_of_isSturmLiouvilleBVPWeakSol hlr hβ₀ hβ_ge hβ_cd hB hq_inf hq0 hbc
  obtain ⟨C_int, hC_int, hint⟩ :=
    norm_sub_compactComparisonInterpW1p_le hlr bcL bcR hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hF u hu
  obtain ⟨C_adj, hC_adj, hadj⟩ :=
    exists_modifiedBVP_h1_approx hlr bcL bcR hβ₀ hβ_ge hβ_cd hB hq_cont hQ
  obtain ⟨α_coer, hα, hcoer_raw⟩ :=
    exists_coercive_const_sturmLiouvilleBVPBilin hlr hβ_inf hβ₀ hβ_ge hq_inf hq0 hbc
  have hcoer_bd : ∀ v : bvpTestSubmodule hlr bcL bcR,
      α_coer * ‖v‖ ^ 2 ≤ sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf v v := fun v ↦ by
    rw [sturmLiouvilleBVPBilinTest_apply]; exact hcoer_raw v.1 v.2
  obtain ⟨M, hM, hM_le, hbdd⟩ : ∃ M > 0,
      ‖sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf‖ ≤ M ∧
      ∀ x y : bvpTestSubmodule hlr bcL bcR,
        |sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf x y| ≤ M * ‖x‖ * ‖y‖ := by
    refine ⟨‖sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf‖ + 1, by positivity,
      le_add_of_nonneg_right zero_le_one, fun x y ↦ ?_⟩
    rw [sturmLiouvilleBVPBilinTest_apply]
    exact ((sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf).le_opNorm₂ x.1 y.1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
        (norm_nonneg _))
  let C_H1 : ℝ := Real.sqrt (M / α_coer) * C_int
  let C_e : ℝ := Real.sqrt M * C_H1
  let C_L2 : ℝ := M * C_adj * C_reg * C_H1
  refine ⟨C_H1, by positivity, C_e, by positivity, C_L2, by positivity, fun {N} {mesh} hmesh ↦ ?_⟩
  have hu_def := (isSturmLiouvilleBVPWeakSol_def hlr bcL bcR β q f (Wkp.firstOrder 2 u)).mp hu
  let ψf : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2)
  let lift : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
    compactBVPDirichletLift hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR
  have hψ_tr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr
    (sourceBubbleH10 hlr hβ₀ hβ_ge hβ_cd hB F hmesh).2
  rw [W1p.intervalTraceL_apply] at hψ_tr
  have hψ_l : leftTraceCLM hlr ψf = 0 := by rw [leftTraceCLM_apply]; exact congrArg Prod.fst hψ_tr
  have hψ_r : rightTraceCLM hlr ψf = 0 := by rw [rightTraceCLM_apply]; exact congrArg Prod.snd hψ_tr
  have huL : bcL.isDirichlet = true → h3Rep hlr u xl = bcL.dirichletVal := fun hL ↦ by
    rw [h3Rep_def, projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le), ← leftTraceCLM_apply]
    exact hu_def.1 hL
  have huR : bcR.isDirichlet = true → h3Rep hlr u xr = bcR.dirichletVal := fun hR ↦ by
    rw [h3Rep_def, projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le), ← rightTraceCLM_apply]
    exact hu_def.2.1 hR
  obtain ⟨hmem_cmp, hcmp_mod⟩ := compactComparisonInterpW1p_sub_sourceBubble_lift_mem hlr hβ₀
    hβ_ge hβ_cd hB hq_cont hQ F hmesh bcL bcR u huL huR
  obtain ⟨hmem_sub, hsol_mod⟩ := compactBVPFemSol_sub_sourceBubble_lift_mem hlr hβ₀ hβ_ge hβ_cd hB
    hq_cont hQ hq0 bcL bcR hbc F hf_lp hmesh
  have he_mem : Wkp.firstOrder 2 u - compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0
      bcL bcR hbc F hf_lp hmesh ∈ bvpTestSubmodule hlr bcL bcR := by
    rw [mem_bvpTestSubmodule_iff]
    refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
    · have ht := (mem_bvpTestSubmodule_iff hlr bcL bcR).1 hmem_sub
      have htL := ht.1 hL
      rw [map_sub, map_add, hψ_l, leftTraceCLM_compactBVPDirichletLift, zero_add] at htL
      rw [map_sub, hu_def.1 hL]; linarith
    · have ht := (mem_bvpTestSubmodule_iff hlr bcL bcR).1 hmem_sub
      have htR := ht.2 hR
      rw [map_sub, map_add, hψ_r, rightTraceCLM_compactBVPDirichletLift, zero_add] at htR
      rw [map_sub, hu_def.2.1 hR]; linarith
  have he_cmp_mem : Wkp.firstOrder 2 u - compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB
      hq_cont hQ F hmesh u ∈ bvpTestSubmodule hlr bcL bcR := by
    rw [mem_bvpTestSubmodule_iff]
    refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
    · have ht := (mem_bvpTestSubmodule_iff hlr bcL bcR).1 hmem_cmp
      have htL := ht.1 hL
      rw [map_sub, map_add, hψ_l, leftTraceCLM_compactBVPDirichletLift, zero_add] at htL
      rw [map_sub, hu_def.1 hL]; linarith
    · have ht := (mem_bvpTestSubmodule_iff hlr bcL bcR).1 hmem_cmp
      have htR := ht.2 hR
      rw [map_sub, map_add, hψ_r, rightTraceCLM_compactBVPDirichletLift, zero_add] at htR
      rw [map_sub, hu_def.2.1 hR]; linarith
  let w_diff : bvpTestSubmodule hlr bcL bcR :=
    ⟨compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u - (ψf + lift),
      hmem_cmp⟩ -
    ⟨compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf_lp hmesh -
      (ψf + lift), hmem_sub⟩
  have hw_eq : w_diff.1 =
      compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u -
      compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf_lp hmesh := by
    change (_ - (ψf + lift)) - (_ - (ψf + lift)) = _
    abel
  have hw_mod :
      w_diff ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR :=
    (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR).sub_mem
      hcmp_mod hsol_mod
  have horth_diff : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf
      (Wkp.firstOrder 2 u - compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
        hf_lp hmesh) w_diff.1 = 0 :=
    compactBVPFemSol_galerkin_orthogonality hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
      hf_lp hmesh hu hw_mod
  have hH1_bound : ‖Wkp.firstOrder 2 u - compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0
      bcL bcR hbc F hf_lp hmesh‖ ≤ C_H1 * subdivisionMeshSize mesh ^ 2 := by
    have hcea := compact_bvp_fem_h1_bound hlr bcL bcR hβ_inf hq_inf hM hbdd hα hcoer_bd
      (Wkp.firstOrder 2 u)
      (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F hf_lp hmesh)
      (compactComparisonInterpW1p hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ F hmesh u)
      he_mem he_cmp_mem w_diff hw_eq horth_diff
    exact hcea.trans ((mul_le_mul_of_nonneg_left (hint hmesh) (Real.sqrt_nonneg _)).trans_eq
      (by simp only [C_H1]; ring))
  let e : bvpTestSubmodule hlr bcL bcR :=
    ⟨Wkp.firstOrder 2 u - compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR hbc F
      hf_lp hmesh, he_mem⟩
  refine ⟨hH1_bound, ?_, ?_⟩
  · have hbc_un := (isWellPosedSLBC_def xl xr q bcL bcR).1 hbc
    have hsq := sturmLiouvilleBVPEnergyNorm_sq_eq hlr bcL bcR hβ_inf hq_inf
      (fun x hx ↦ hβ₀.le.trans (hβ_ge x hx)) hq0 hbc_un.1 hbc_un.2.1 e.1
    have hbdd_e : sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf e.1 e.1 ≤ M * ‖e.1‖ ^ 2 :=
      (le_abs_self _).trans (((sturmLiouvilleBVPBilin hlr bcL bcR hβ_inf hq_inf).le_opNorm₂ e.1
        e.1).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)))
    have he_le : sturmLiouvilleBVPEnergyNorm hlr bcL bcR β q e.1 ≤ Real.sqrt M * ‖e.1‖ :=
      le_of_sq_le_sq (by rw [hsq, mul_pow, Real.sq_sqrt hM.le]; exact hbdd_e) (by positivity)
    exact he_le.trans ((mul_le_mul_of_nonneg_left hH1_bound (Real.sqrt_nonneg _)).trans_eq
      (by simp only [C_e]; ring))
  · have hh_nn := subdivisionMeshSize_nonneg hmesh.strictMono.monotone
    have hadj' : ∀ Z : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 Z ∈ bvpTestSubmodule hlr bcL bcR →
        ∃ w_star ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR,
          ‖wkpOneToW1p (Wkp.lowerOrder 1 Z) - w_star.1.1‖ ≤
            (C_adj * subdivisionMeshSize mesh) * ‖Z‖ := fun Z hZb ↦ by
      obtain ⟨w, hw_mem, hw_le⟩ := hadj hmesh Z hZb
      exact ⟨w, hw_mem, hw_le.trans_eq (by ring)⟩
    have horth : ∀ w ∈ modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR,
        sturmLiouvilleBVPBilinTest hlr bcL bcR hβ_inf hq_inf e w = 0 := fun w hw ↦ by
      rw [sturmLiouvilleBVPBilinTest_apply]
      exact compactBVPFemSol_galerkin_orthogonality hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hq0 bcL bcR
        hbc F hf_lp hmesh hu hw
    have hAN := aubin_nitsche_sturmLiouvilleBVP_le hlr hβ_inf hβ₀ hβ_ge hq_inf hq0 hbc hM.le hbdd
      (mul_nonneg hC_adj.le hh_nn) hC_reg.le hreg
      (modifiedBVPTestSubmodule hlr hβ₀ hβ_ge hβ_cd hB hq_cont hQ hmesh bcL bcR) hadj' e horth
    have hval_eq : W1p.value e.1 = Wkp.value 3 u - W1p.value (compactBVPFemSol hlr hβ₀ hβ_ge hβ_cd
        hB hq_cont hQ hq0 bcL bcR hbc F hf_lp hmesh) := by
      dsimp only [e]
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, Wkp.value_firstOrder]
    rw [hval_eq] at hAN
    have hcoeff_nn : 0 ≤ M * (C_adj * subdivisionMeshSize mesh) * C_reg :=
      mul_nonneg (mul_nonneg hM.le (mul_nonneg hC_adj.le hh_nn)) hC_reg.le
    exact hAN.trans ((mul_le_mul_of_nonneg_left hH1_bound hcoeff_nn).trans_eq
      (by simp only [C_L2]; ring))

end GeneralCompactConvergence

end Papers.arxiv_2108_06627

end
