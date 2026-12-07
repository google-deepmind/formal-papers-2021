module

/- Source paper attribution (adapted work):
Title: L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method
Authors: Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban
Source: arXiv:2108.09365 (arXiv:2108.09365v2), https://arxiv.org/abs/2108.09365
Copyright: Copyright (c) 2021 the author(s)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2108_09365.EpochsAndDelays
public import Papers.arxiv_2108_09365.QuasiNewtonUpdates

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Global Linear Convergence of L-DQN

Global linear convergence analysis for the Limited-Memory Distributed Quasi-Newton (L-DQN)
algorithm over `EuclideanSpace ℝ (Fin d)`, proving smooth strong convexity Hessian bounds,
preconditioned average-Hessian Loewner sandwiches, spectral operator-norm contraction estimates
for the master iterate residual, equivalence between the Hessian-accuracy threshold and
nonemptiness of the stepsize interval, epoch-indexed global linear convergence for both single
delays `delay` and penultimate double delays `doubleDelay`, and a non-degenerate non-commuting
`n = 2, d = 2` intended-domain witness.

## Main declarations

* **Assumptions and Hessian bounds**: `Papers.arxiv_2108_09365.IsSmoothStronglyConvex`,
  `Papers.arxiv_2108_09365.isSmoothStronglyConvex_def`,
  `Papers.arxiv_2108_09365.isSmoothStronglyConvex_iff`,
  `Papers.arxiv_2108_09365.hessianMatrix_mem_Icc_of_isSmoothStronglyConvex`,
  `Papers.arxiv_2108_09365.avgHessian_mem_Icc_of_isSmoothStronglyConvex`,
  `Papers.arxiv_2108_09365.HasPreconditionedHessianBounds`,
  `Papers.arxiv_2108_09365.hasPreconditionedHessianBounds_def`,
  `Papers.arxiv_2108_09365.hasPreconditionedHessianBounds_iff`,
  `Papers.arxiv_2108_09365.avgHessian_preconditioned_mem_Icc`.
* **Matrix contraction estimates**: `Papers.arxiv_2108_09365.preconditioner_mem_Icc`,
  `Papers.arxiv_2108_09365.sum_preconditioner_posDef`,
  `Papers.arxiv_2108_09365.inv_sum_preconditioner_l2_opNorm_le`,
  `Papers.arxiv_2108_09365.rpow_half_l2_opNorm_sq_le`,
  `Papers.arxiv_2108_09365.l2_opNorm_one_sub_smul_le_of_mem_Icc`,
  `Papers.arxiv_2108_09365.l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le`,
  `Papers.arxiv_2108_09365.ldqn_step_norm_le`.
* **Condition equivalence and global linear convergence**:
  `Papers.arxiv_2108_09365.cond_epsilon_wo_n_iff_interval_nonempty`,
  `Papers.arxiv_2108_09365.stepsize_bounds_of_mem_Ioo`,
  `Papers.arxiv_2108_09365.ldqn_linear_convergence_explicit`,
  `Papers.arxiv_2108_09365.ldqn_linear_convergence`,
  `Papers.arxiv_2108_09365.ldqn_linear_convergence_doubleDelay`,
  `Papers.arxiv_2108_09365.ldqn_nonvacuity_witness`.

## Source correspondence

Anchored to `arXiv:2108.09365v2`:

* `LDQN.tex` (``): `IsSmoothStronglyConvex`,
  `hessianMatrix_mem_Icc_of_isSmoothStronglyConvex`,
  `avgHessian_mem_Icc_of_isSmoothStronglyConvex`.
* `LDQN.tex` (``, ``): `HasPreconditionedHessianBounds`,
  `avgHessian_preconditioned_mem_Icc`.
* `LDQN.tex` (``, ``):
  `cond_epsilon_wo_n_iff_interval_nonempty`, `stepsize_bounds_of_mem_Ioo`,
  `ldqn_linear_convergence_explicit`, `ldqn_linear_convergence`,
  `ldqn_linear_convergence_doubleDelay`.
* `Appendix.tex`: `preconditioner_mem_Icc`, `sum_preconditioner_posDef`,
  `inv_sum_preconditioner_l2_opNorm_le`, `rpow_half_l2_opNorm_sq_le`,
  `l2_opNorm_one_sub_smul_le_of_mem_Icc`,
  `l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le`, `ldqn_step_norm_le`.

## Formalization Notes

In `arXiv:2108.09365v2`:

* `LDQN.tex:252` states Assumption `\ref{Assump 2}` only for `t > 0`, whereas Theorem
  `\ref{thm: L_DAveQN Convergence}` applies on `[E_1, E_2)` starting at `E_1 = 0`, so `t = 0` must
  also satisfy the preconditioned Hessian bounds; `LDQN.tex:246` writes `\mathbb{R}^p` for
  `\mathbb{R}^d` and `0 < \mu < L` (here `0 < \mu \le L`).
* `Appendix.tex:5–50` introduces undefined constants `\lambda_d, \lambda_u, \tilde{\kappa}` in
  place of `\epsilon_d, \epsilon_u, \epsilon` and invokes an invalid Loewner-maximum claim for
  `A \mapsto A (\Gamma^t)^2 A`; the proof is repaired via the symmetric square-root factorization
  `B_i^t - \eta \bar{G}_i^t = (B_i^t)^{1/2} (I - \eta H_i^t) (B_i^t)^{1/2}` with
  `H_i^t = (B_i^t)^{-1/2} \bar{G}_i^t (B_i^t)^{-1/2}` and the spectral sandwich
  `(\mu / \epsilon_u) I_d \preceq B_i^t \preceq (L / \epsilon_d) I_d`.
* `Appendix.tex:50` writes `z_i^{t - D_i^t}` for the delayed iterate, whereas
  `z_i^t = x^{t - d_i^t}` yields rate `\rho^m` on `[E_m, E_{m+1})` (`ldqn_linear_convergence`)
  and `z_i^t = x^{t - D_i^t}` yields `\rho^{(m+1)/2}` (`ldqn_linear_convergence_doubleDelay`).
-/

@[expose] public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2108_09365

/-! ### 1. Assumptions and Hessian Bounds -/

section Assumptions

/-- Smoothness and strong convexity assumption (`LDQN.tex`, Assumption 1): every component
`f i : EuclideanSpace ℝ (Fin d) → ℝ` is `L`-smooth and `μ`-strongly convex with `0 < μ ≤ L`. -/
def IsSmoothStronglyConvex {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ L : ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ ∀ i x y,
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
      ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2108_09365.IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ L : ℝ) :
    IsSmoothStronglyConvex f μ L =
      (0 < μ ∧ μ ≤ L ∧ ∀ i x y,
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
          ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2) := rfl

/-- Logical characterization of `Papers.arxiv_2108_09365.IsSmoothStronglyConvex`. -/
@[simp, grind =]
theorem isSmoothStronglyConvex_iff {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ L : ℝ) :
    IsSmoothStronglyConvex f μ L ↔
      0 < μ ∧ μ ≤ L ∧ ∀ i x y,
        μ * ‖x - y‖ ^ 2 ≤ ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ∧
          ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := Iff.rfl

private lemma dotProduct_self_eq_norm_sq_toLp {d : ℕ} (v : Fin d → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have h : ⟪WithLp.toLp 2 v,
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
        (WithLp.toLp 2 v)⟫_ℝ = v ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v :=
    Matrix.inner_toEuclideanCLM (1 : Matrix (Fin d) (Fin d) ℝ) (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [map_one, one_apply_eq_self, Matrix.one_mulVec, real_inner_self_eq_norm_sq] at h
  exact h.symm

private lemma mem_Icc_smul_one_of_quad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {a b : ℝ}
    (hquad : ∀ v : Fin d → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ v)) :
    A ∈ Set.Icc (a • (1 : Matrix (Fin d) (Fin d) ℝ)) (b • 1) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a))) fun v ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact (hquad v).1
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all b)).sub hA) fun v ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact (hquad v).2

/-- Pointwise Hessian Loewner bounds for `C²` smooth strongly convex functions:
`μ • 1 ≤ hessianMatrix (f i) x ≤ L • 1`. -/
theorem hessianMatrix_mem_Icc_of_isSmoothStronglyConvex {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L : ℝ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f i))
    (hconv : IsSmoothStronglyConvex f μ L) :
    hessianMatrix (f i) x ∈ Set.Icc (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) (L • 1) := by
  refine mem_Icc_smul_one_of_quad (isHermitian_hessianMatrix hf x) fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hgrad_diff : DifferentiableAt ℝ (gradient (f i)) x :=
    ((hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
  have hline : HasDerivAt (fun h : ℝ ↦ x + h • u) u 0 := by
    have hsm : HasDerivAt (fun h : ℝ ↦ h • u) u 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const u
    simpa only [zero_smul, add_zero] using hsm.const_add x
  have hcomp : HasDerivAt (fun h : ℝ ↦ gradient (f i) (x + h • u))
      (fderiv ℝ (gradient (f i)) x u) 0 := by
    have hgd : HasFDerivAt (gradient (f i)) (fderiv ℝ (gradient (f i)) x) (x + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hgrad_diff.hasFDerivAt
    exact hgd.comp_hasDerivAt 0 hline
  have hsub : HasDerivAt (fun h : ℝ ↦ gradient (f i) (x + h • u) - gradient (f i) x)
      (fderiv ℝ (gradient (f i)) x u) 0 :=
    hcomp.sub_const (gradient (f i) x)
  let φ : ℝ → ℝ := fun h ↦ ⟪gradient (f i) (x + h • u) - gradient (f i) x, u⟫_ℝ
  have hφ : HasDerivAt φ ⟪fderiv ℝ (gradient (f i)) x u, u⟫_ℝ 0 := by
    simpa only [inner_zero_right, zero_add] using
      hsub.inner ℝ (hasDerivAt_const (0 : ℝ) u)
  have htend : Filter.Tendsto (slope φ 0) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪fderiv ℝ (gradient (f i)) x u, u⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun h (hh : 0 < h) ↦ hh.ne')
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hbounds : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      μ * ‖u‖ ^ 2 ≤ slope φ 0 h ∧ slope φ 0 h ≤ L * ‖u‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hc := (isSmoothStronglyConvex_iff f μ L).mp hconv |>.2.2 i (x + h • u) x
    rw [add_sub_cancel_left] at hc
    have hnorm : ‖h • u‖ ^ 2 = h ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
    have hinner : ⟪gradient (f i) (x + h • u) - gradient (f i) x, h • u⟫_ℝ = h * φ h := by
      rw [inner_smul_right]
    rw [hnorm, hinner] at hc
    have hsl : slope φ 0 h = h⁻¹ * φ h := by
      rw [slope_def_field, hφ0, sub_zero, sub_zero, inv_mul_eq_div]
    rw [hsl]
    refine ⟨?_, ?_⟩
    · have h1 : h⁻¹ * (μ * (h ^ 2 * ‖u‖ ^ 2)) ≤ h⁻¹ * (h * φ h) :=
        mul_le_mul_of_nonneg_left hc.1 (inv_nonneg.mpr hh.le)
      have h_eq1 : h⁻¹ * (μ * (h ^ 2 * ‖u‖ ^ 2)) = h * (μ * ‖u‖ ^ 2) := by
        field_simp [hh.ne']
      have h_eq2 : h⁻¹ * (h * φ h) = φ h := by
        field_simp [hh.ne']
      rw [h_eq1, h_eq2] at h1
      have h2 : h⁻¹ * (h * (μ * ‖u‖ ^ 2)) ≤ h⁻¹ * φ h :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at h2
    · have h1 : h⁻¹ * (h * φ h) ≤ h⁻¹ * (L * (h ^ 2 * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hc.2 (inv_nonneg.mpr hh.le)
      have h_eq1 : h⁻¹ * (L * (h ^ 2 * ‖u‖ ^ 2)) = h * (L * ‖u‖ ^ 2) := by
        field_simp [hh.ne']
      have h_eq2 : h⁻¹ * (h * φ h) = φ h := by
        field_simp [hh.ne']
      rw [h_eq1, h_eq2] at h1
      have h2 : h⁻¹ * φ h ≤ h⁻¹ * (h * (L * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at h2
  have hlo : μ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (gradient (f i)) x u, u⟫_ℝ :=
    ge_of_tendsto htend (hbounds.mono fun _ h ↦ h.1)
  have hhi : ⟪fderiv ℝ (gradient (f i)) x u, u⟫_ℝ ≤ L * ‖u‖ ^ 2 :=
    le_of_tendsto htend (hbounds.mono fun _ h ↦ h.2)
  have hquad : v ⬝ᵥ (hessianMatrix (f i) x *ᵥ v) = ⟪fderiv ℝ (gradient (f i)) x u, u⟫_ℝ := by
    have h1 := Matrix.inner_toEuclideanCLM (hessianMatrix (f i) x) u u
    rw [toEuclideanCLM_hessianMatrix, real_inner_comm] at h1
    exact h1.symm
  rw [hquad, dotProduct_self_eq_norm_sq_toLp]
  exact ⟨hlo, hhi⟩

/-- Average Hessian Loewner bounds along a segment for `C²` smooth strongly convex functions:
`μ • 1 ≤ avgHessian (f i) x₀ x₁ ≤ L • 1`. -/
theorem avgHessian_mem_Icc_of_isSmoothStronglyConvex {n d : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L : ℝ} (i : Fin n)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f i))
    (hconv : IsSmoothStronglyConvex f μ L) :
    avgHessian (f i) x₀ x₁ ∈ Set.Icc (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) (L • 1) := by
  refine mem_Icc_smul_one_of_quad (isHermitian_avgHessian hf x₀ x₁) fun v ↦ ?_
  rw [dotProduct_avgHessian_mulVec hf x₀ x₁ v]
  have hcont : Continuous
      (fun τ : ℝ ↦ v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v)) := by
    have hpath : Continuous (fun τ : ℝ ↦ x₀ + τ • (x₁ - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmat : Continuous (fun τ : ℝ ↦ hessianMatrix (f i) (x₀ + τ • (x₁ - x₀))) :=
      (continuous_hessianMatrix hf).comp hpath
    fun_prop
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v))
      MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v) ∧
        v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v) ≤ L * (v ⬝ᵥ v) := by
    intro τ _
    obtain ⟨hlo_m, hhi_m⟩ :=
      hessianMatrix_mem_Icc_of_isSmoothStronglyConvex i (x₀ + τ • (x₁ - x₀)) hf hconv
    rw [Matrix.le_iff] at hlo_m hhi_m
    have h1 := hlo_m.dotProduct_mulVec_nonneg v
    have h2 := hhi_m.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h1 h2
    exact ⟨h1, h2⟩
  have hlo : μ * (v ⬝ᵥ v) ≤
      ∫ τ in (0 : ℝ)..1, v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
        fun τ hτ ↦ (hpt τ hτ).1
  have hhi :
      (∫ τ in (0 : ℝ)..1, v ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ v)) ≤
        L * (v ⬝ᵥ v) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        fun τ hτ ↦ (hpt τ hτ).2
  exact ⟨hlo, hhi⟩

/-- Preconditioned Hessian spectral bounds (`LDQN.tex`, Assumption 2): every Hessian
approximation `B i t` (`i : Fin n`, `t : ℕ`, including `t = 0`) is positive definite and
satisfies `ε_d • 1 ≤ (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2)`
and `(B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ≤ ε_u • 1`
for all `x`, with `0 < ε_d ≤ ε_u`. -/
def HasPreconditionedHessianBounds {n d : ℕ} (B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ε_d ε_u : ℝ) : Prop :=
  0 < ε_d ∧ ε_d ≤ ε_u ∧ ∀ i t, (B i t).PosDef ∧ ∀ x,
    ε_d • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ∧
    (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ≤
      ε_u • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `Papers.arxiv_2108_09365.HasPreconditionedHessianBounds`. -/
theorem hasPreconditionedHessianBounds_def {n d : ℕ}
    (B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ε_d ε_u : ℝ) :
    HasPreconditionedHessianBounds B f ε_d ε_u =
      (0 < ε_d ∧ ε_d ≤ ε_u ∧ ∀ i t, (B i t).PosDef ∧ ∀ x,
        ε_d • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
          (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ∧
        (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ≤
          ε_u • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Logical characterization of `Papers.arxiv_2108_09365.HasPreconditionedHessianBounds`. -/
@[simp, grind =]
theorem hasPreconditionedHessianBounds_iff {n d : ℕ}
    (B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ε_d ε_u : ℝ) :
    HasPreconditionedHessianBounds B f ε_d ε_u ↔
      0 < ε_d ∧ ε_d ≤ ε_u ∧ ∀ i t, (B i t).PosDef ∧ ∀ x,
        ε_d • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
          (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ∧
        (B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) x * (B i t) ^ (-(1 : ℝ) / 2) ≤
          ε_u • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- Preconditioned average Hessian bounds along a segment: under `ContDiff ℝ 2 (f i)` and
`HasPreconditionedHessianBounds B f ε_d ε_u`, the sandwiched average Hessian
`(B i t) ^ (-(1 : ℝ) / 2) * avgHessian (f i) x₀ x₁ * (B i t) ^ (-(1 : ℝ) / 2)` lies in
`Set.Icc (ε_d • 1) (ε_u • 1)`. -/
theorem avgHessian_preconditioned_mem_Icc {n d : ℕ}
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ε_d ε_u : ℝ} (i : Fin n) (t : ℕ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f i))
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) :
    (B i t) ^ (-(1 : ℝ) / 2) * avgHessian (f i) x₀ x₁ * (B i t) ^ (-(1 : ℝ) / 2) ∈
      Set.Icc (ε_d • (1 : Matrix (Fin d) (Fin d) ℝ)) (ε_u • 1) := by
  set M : Matrix (Fin d) (Fin d) ℝ := (B i t) ^ (-(1 : ℝ) / 2)
  have hBpd : (B i t).PosDef := (hprec.2.2 i t).1
  have hM_pd : M.PosDef := hBpd.rpow_posDef (-(1 : ℝ) / 2)
  have hM_symm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pd.isHermitian.eq
  have hherm : (M * avgHessian (f i) x₀ x₁ * M).IsHermitian := by
    have h1 := isHermitian_conjTranspose_mul_mul M (isHermitian_avgHessian hf x₀ x₁)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hM_symm] using h1
  refine mem_Icc_smul_one_of_quad hherm fun v ↦ ?_
  let w : Fin d → ℝ := M *ᵥ v
  have hquad_eq : ∀ A : Matrix (Fin d) (Fin d) ℝ, v ⬝ᵥ ((M * A * M) *ᵥ v) = w ⬝ᵥ (A *ᵥ w) := by
    intro A
    calc v ⬝ᵥ ((M * A * M) *ᵥ v)
        = v ⬝ᵥ (M *ᵥ (A *ᵥ w)) := by simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (v ᵥ* M) ⬝ᵥ (A *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
      _ = w ⬝ᵥ (A *ᵥ w) := by rw [← Matrix.mulVec_transpose, hM_symm]
  rw [hquad_eq (avgHessian (f i) x₀ x₁), dotProduct_avgHessian_mulVec hf x₀ x₁ w]
  have hcont : Continuous
      (fun τ : ℝ ↦ w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w)) := by
    have hpath : Continuous (fun τ : ℝ ↦ x₀ + τ • (x₁ - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmat : Continuous (fun τ : ℝ ↦ hessianMatrix (f i) (x₀ + τ • (x₁ - x₀))) :=
      (continuous_hessianMatrix hf).comp hpath
    fun_prop
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w))
      MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ε_d * (v ⬝ᵥ v) ≤ w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w) ∧
        w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w) ≤ ε_u * (v ⬝ᵥ v) := by
    intro τ _
    obtain ⟨hlo_m, hhi_m⟩ := (hprec.2.2 i t).2 (x₀ + τ • (x₁ - x₀))
    rw [Matrix.le_iff] at hlo_m hhi_m
    have h1 := hlo_m.dotProduct_mulVec_nonneg v
    have h2 := hhi_m.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg,
      hquad_eq (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)))] at h1 h2
    exact ⟨h1, h2⟩
  have hlo : ε_d * (v ⬝ᵥ v) ≤
      ∫ τ in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
        fun τ hτ ↦ (hpt τ hτ).1
  have hhi :
      (∫ τ in (0 : ℝ)..1, w ⬝ᵥ (hessianMatrix (f i) (x₀ + τ • (x₁ - x₀)) *ᵥ w)) ≤
        ε_u * (v ⬝ᵥ v) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using
      intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        fun τ hτ ↦ (hpt τ hτ).2
  exact ⟨hlo, hhi⟩

end Assumptions

/-! ### 2. Matrix Spectral Bounds and Single-Step Contraction -/

section MatrixContraction

private lemma conjugate_le_conjugate_herm {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHermitian) (hab : A ≤ B) : C * A * C ≤ C * B * C := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * C - C * A * C = C * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  simpa only [hC.eq] using hab.mul_mul_conjTranspose_same C

private lemma rpow_half_mul_neg_half {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    B ^ ((1 : ℝ) / 2) * B ^ (-(1 : ℝ) / 2) = 1 := by
  rw [neg_div]
  exact CFC.rpow_mul_rpow_neg ((1 : ℝ) / 2) hB.isStrictlyPositive

private lemma rpow_neg_half_mul_half {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    B ^ (-(1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) = 1 := by
  rw [neg_div]
  exact CFC.rpow_neg_mul_rpow ((1 : ℝ) / 2) hB.isStrictlyPositive

private lemma rpow_half_mul_rpow_half {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    B ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) = B := by
  rw [← CFC.rpow_add hB.isUnit, add_halves, CFC.rpow_one B hB.posSemidef.nonneg]

private lemma inv_smul_one_eq {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma posSemidef_l2_opNorm_le_of_le_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {b : ℝ} (hb : 0 < b) (hAb : A ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ‖A‖ ≤ b := by
  have hscaled : b⁻¹ • A ≤ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h := Matrix.PosSemidef.smul (Matrix.le_iff.mp hAb) (inv_nonneg.mpr hb.le)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at h
    exact Matrix.le_iff.mpr h
  have hnorm : ‖b⁻¹ • A‖ ≤ 1 :=
    (hA.smul (inv_nonneg.mpr hb.le)).l2_opNorm_le_one_iff.mpr hscaled
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_le_one₀ hb] at hnorm
  exact hnorm

/-- Spectral sandwich for the local preconditioner: combining smooth strong convexity
`μ • 1 ≤ hessianMatrix (f i) 0 ≤ L • 1` with `HasPreconditionedHessianBounds B f ε_d ε_u`
gives `(μ / ε_u) • 1 ≤ B i t ≤ (L / ε_d) • 1`. -/
theorem preconditioner_mem_Icc {n d : ℕ} {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L ε_d ε_u : ℝ} (i : Fin n) (t : ℕ)
    (hf : ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) :
    B i t ∈ Set.Icc ((μ / ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ)) ((L / ε_d) • 1) := by
  have hBpd : (B i t).PosDef := (hprec.2.2 i t).1
  have hP_pd : ((B i t) ^ ((1 : ℝ) / 2)).PosDef := hBpd.rpow_posDef ((1 : ℝ) / 2)
  obtain ⟨hH_lo, hH_hi⟩ := hessianMatrix_mem_Icc_of_isSmoothStronglyConvex i 0 hf hconv
  obtain ⟨hP_lo, hP_hi⟩ := (hprec.2.2 i t).2 0
  have hconj_mid : (B i t) ^ ((1 : ℝ) / 2) *
      ((B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) 0 * (B i t) ^ (-(1 : ℝ) / 2)) *
      (B i t) ^ ((1 : ℝ) / 2) = hessianMatrix (f i) 0 := by
    calc (B i t) ^ ((1 : ℝ) / 2) *
          ((B i t) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) 0 * (B i t) ^ (-(1 : ℝ) / 2)) *
          (B i t) ^ ((1 : ℝ) / 2)
        = ((B i t) ^ ((1 : ℝ) / 2) * (B i t) ^ (-(1 : ℝ) / 2)) * hessianMatrix (f i) 0 *
            ((B i t) ^ (-(1 : ℝ) / 2) * (B i t) ^ ((1 : ℝ) / 2)) := by
          simp only [Matrix.mul_assoc]
      _ = hessianMatrix (f i) 0 := by
          rw [rpow_half_mul_neg_half hBpd, rpow_neg_half_mul_half hBpd,
            Matrix.one_mul, Matrix.mul_one]
  have hconj_lo := conjugate_le_conjugate_herm hP_pd.isHermitian hP_lo
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rpow_half_mul_rpow_half hBpd,
    hconj_mid] at hconj_lo
  have hconj_hi := conjugate_le_conjugate_herm hP_pd.isHermitian hP_hi
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, rpow_half_mul_rpow_half hBpd,
    hconj_mid] at hconj_hi
  have hεd : 0 < ε_d := hprec.1
  have hεu : 0 < ε_u := hεd.trans_le hprec.2.1
  refine ⟨?_, ?_⟩
  · have hμB : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ ε_u • B i t := hH_lo.trans hconj_hi
    have hsm := Matrix.PosSemidef.smul (Matrix.le_iff.mp hμB) (inv_nonneg.mpr hεu.le)
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hεu.ne', one_smul,
      ← div_eq_inv_mul] at hsm
    exact Matrix.le_iff.mpr hsm
  · have hBL : ε_d • B i t ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) := hconj_lo.trans hH_hi
    have hsm := Matrix.PosSemidef.smul (Matrix.le_iff.mp hBL) (inv_nonneg.mpr hεd.le)
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hεd.ne', one_smul,
      ← div_eq_inv_mul] at hsm
    exact Matrix.le_iff.mpr hsm

/-- When `0 < n` and every `B i t` is positive definite, the aggregate master preconditioner
`∑ i : Fin n, B i t` is positive definite. -/
theorem sum_preconditioner_posDef {n d : ℕ} (hn : 0 < n)
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ε_d ε_u : ℝ} (t : ℕ)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) :
    (∑ i : Fin n, B i t).PosDef := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Matrix.PosDef.finset_sum hne fun i _ ↦ (hprec.2.2 i t).1

/-- Operator-norm upper bound on the inverse aggregate preconditioner:
`‖(∑ i : Fin n, B i t)⁻¹‖ ≤ ε_u / (n * μ)`. -/
theorem inv_sum_preconditioner_l2_opNorm_le {n d : ℕ} (hn : 0 < n)
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L ε_d ε_u : ℝ} (t : ℕ)
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) :
    ‖(∑ i : Fin n, B i t)⁻¹‖ ≤ ε_u / ((n : ℝ) * μ) := by
  have hμ : 0 < μ := hconv.1
  have hεu : 0 < ε_u := hprec.1.trans_le hprec.2.1
  have hc : 0 < (n : ℝ) * μ / ε_u := by positivity
  have hsum_ge : ((n : ℝ) * μ / ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ ∑ i : Fin n, B i t := by
    have hsum_le : ∑ _i : Fin n, ((μ / ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
        ∑ i : Fin n, B i t :=
      Finset.sum_le_sum fun i _ ↦ (preconditioner_mem_Icc i t (hf i) hconv hprec).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n ((μ / ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ)), smul_smul]
      at hsum_le
    rwa [show (n : ℝ) * (μ / ε_u) = (n : ℝ) * μ / ε_u by ring] at hsum_le
  have hBtot_pd : (∑ i : Fin n, B i t).PosDef := sum_preconditioner_posDef hn t hprec
  have hinv_le : (∑ i : Fin n, B i t)⁻¹ ≤
      (ε_u / ((n : ℝ) * μ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hle := ((Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul hc).inv_le_inv hsum_ge
    rwa [inv_smul_one_eq hc.ne', inv_div] at hle
  exact posSemidef_l2_opNorm_le_of_le_smul_one hBtot_pd.inv.posSemidef (by positivity) hinv_le

/-- Square of the Euclidean operator norm of `(B i t) ^ (1 / 2)` satisfies
`‖(B i t) ^ (1 / 2)‖ ^ 2 ≤ L / ε_d`. -/
theorem rpow_half_l2_opNorm_sq_le {n d : ℕ}
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L ε_d ε_u : ℝ} (i : Fin n) (t : ℕ)
    (hf : ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) :
    ‖(B i t) ^ ((1 : ℝ) / 2)‖ ^ 2 ≤ L / ε_d := by
  have hBpd : (B i t).PosDef := (hprec.2.2 i t).1
  have hL : 0 < L := hconv.1.trans_le hconv.2.1
  have hεd : 0 < ε_d := hprec.1
  have hsq : ‖(B i t) ^ ((1 : ℝ) / 2)‖ ^ 2 = ‖B i t‖ := by
    rw [hBpd.posSemidef.l2_opNorm_rpow (by norm_num : (0 : ℝ) < (1 : ℝ) / 2),
      ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      show ((1 : ℝ) / 2) * (2 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hsq]
  exact posSemidef_l2_opNorm_le_of_le_smul_one hBpd.posSemidef (div_pos hL hεd)
    (preconditioner_mem_Icc i t hf hconv hprec).2

/-- Spectral operator norm bound on the preconditioned contraction matrix `1 - η • H`:
when `ε_d • 1 ≤ H ≤ ε_u • 1`, `0 < η`, and `η < 2 / (ε_d + ε_u)`,
we have `‖1 - η • H‖ ≤ 1 - η * ε_d`. -/
theorem l2_opNorm_one_sub_smul_le_of_mem_Icc {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    {ε_d ε_u η : ℝ} (hεd : 0 < ε_d) (hεdu : ε_d ≤ ε_u) (hη0 : 0 < η)
    (hη_ub : η < 2 / (ε_d + ε_u))
    (hH : H ∈ Set.Icc (ε_d • (1 : Matrix (Fin d) (Fin d) ℝ)) (ε_u • 1)) :
    ‖1 - η • H‖ ≤ 1 - η * ε_d := by
  have hH_herm : H.IsHermitian := by
    have hdiff := (Matrix.le_iff.mp hH.1).isHermitian
    simpa only [sub_add_cancel] using
      hdiff.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ε_d))
  have hM_herm : (1 - η • H).IsHermitian :=
    Matrix.isHermitian_one.sub (hH_herm.smul (IsSelfAdjoint.all η))
  have hηεd_lt : η * ε_d < 1 := by
    have hsum_pos : 0 < ε_d + ε_u := by linarith
    have h1 : η * (ε_d + ε_u) < 2 := (lt_div_iff₀ hsum_pos).mp hη_ub
    have h2 : 2 * (η * ε_d) ≤ η * (ε_d + ε_u) := by nlinarith
    linarith
  have hr_nonneg : 0 ≤ 1 - η * ε_d := by linarith
  have hlo : -(1 - η * ε_d) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 - η • H := by
    have h1 : η • H ≤ (η * ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have h := Matrix.PosSemidef.smul (Matrix.le_iff.mp hH.2) hη0.le
      rw [smul_sub, smul_smul] at h
      exact Matrix.le_iff.mpr h
    have h2 : (1 - η * ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 - η • H := by
      have h := sub_le_sub_left h1 (1 : Matrix (Fin d) (Fin d) ℝ)
      nth_rewrite 1 [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ)] at h
      rwa [← sub_smul] at h
    have hsum_pos : 0 < ε_d + ε_u := by linarith
    have hη_sum : η * (ε_d + ε_u) < 2 := (lt_div_iff₀ hsum_pos).mp hη_ub
    have hcoeff : -(1 - η * ε_d) ≤ 1 - η * ε_u := by linarith
    have h3 : -(1 - η * ε_d) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        (1 - η * ε_u) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hcoeff)
    exact h3.trans h2
  have hhi : 1 - η • H ≤ (1 - η * ε_d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h1 : (η * ε_d) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ η • H := by
      have h := Matrix.PosSemidef.smul (Matrix.le_iff.mp hH.1) hη0.le
      rw [smul_sub, smul_smul] at h
      exact Matrix.le_iff.mpr h
    have h := sub_le_sub_left h1 (1 : Matrix (Fin d) (Fin d) ℝ)
    nth_rewrite 2 [← one_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ)] at h
    rwa [← sub_smul] at h
  rw [hM_herm.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hr_nonneg]
  intro k
  let v : Fin d → ℝ := ⇑(hM_herm.eigenvectorBasis k)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h := hM_herm.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪hM_herm.eigenvectorBasis k,
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
          (hM_herm.eigenvectorBasis k)⟫_ℝ = v ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v :=
      Matrix.inner_toEuclideanCLM (1 : Matrix (Fin d) (Fin d) ℝ)
        (hM_herm.eigenvectorBasis k) (hM_herm.eigenvectorBasis k)
    rw [map_one, one_apply_eq_self, Matrix.one_mulVec, real_inner_self_eq_norm_sq,
      h, one_pow] at h1
    exact h1.symm
  have heig : v ⬝ᵥ ((1 - η • H) *ᵥ v) = hM_herm.eigenvalues k := by
    have h := hM_herm.eigenvalues_eq k
    simpa only [star_trivial, RCLike.re_to_real] using h.symm
  have hlo_k : -(1 - η * ε_d) ≤ hM_herm.eigenvalues k := by
    have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, heig, sub_nonneg] at h
    exact h
  have hhi_k : hM_herm.eigenvalues k ≤ 1 - η * ε_d := by
    have h := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, heig, sub_nonneg] at h
    exact h
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlo_k, hhi_k⟩

/-- Per-worker contraction factor estimate in the repaired Appendix proof:
`‖(∑ j, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar z_i)‖` is bounded by
`(ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / n`. -/
theorem l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le {n d : ℕ} (hn : 0 < n)
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L ε_d ε_u η : ℝ} (i : Fin n) (t : ℕ)
    (xStar z_i : EuclideanSpace ℝ (Fin d))
    (hf : ∀ j : Fin n, ContDiff ℝ 2 (f j)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u) (hη0 : 0 < η)
    (hη_ub : η < 2 / (ε_d + ε_u)) :
    ‖(∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar z_i)‖ ≤
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / (n : ℝ) := by
  have hBpd : (B i t).PosDef := (hprec.2.2 i t).1
  set P : Matrix (Fin d) (Fin d) ℝ := (B i t) ^ ((1 : ℝ) / 2)
  set Q : Matrix (Fin d) (Fin d) ℝ := (B i t) ^ (-(1 : ℝ) / 2)
  set H : Matrix (Fin d) (Fin d) ℝ := Q * avgHessian (f i) xStar z_i * Q
  have hfac : B i t - η • avgHessian (f i) xStar z_i = P * (1 - η • H) * P := by
    have hP1P : P * (1 : Matrix (Fin d) (Fin d) ℝ) * P = B i t := by
      rw [Matrix.mul_one, rpow_half_mul_rpow_half hBpd]
    have hPHP : P * H * P = avgHessian (f i) xStar z_i := by
      calc P * H * P
          = (P * Q) * avgHessian (f i) xStar z_i * (Q * P) := by
            simp only [H, Matrix.mul_assoc]
        _ = avgHessian (f i) xStar z_i := by
            rw [rpow_half_mul_neg_half hBpd, rpow_neg_half_mul_half hBpd,
              Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hP1P, hPHP]
  have hH_mem : H ∈ Set.Icc (ε_d • (1 : Matrix (Fin d) (Fin d) ℝ)) (ε_u • 1) :=
    avgHessian_preconditioned_mem_Icc i t xStar z_i (hf i) hprec
  have hH_norm : ‖1 - η • H‖ ≤ 1 - η * ε_d :=
    l2_opNorm_one_sub_smul_le_of_mem_Icc hprec.1 hprec.2.1 hη0 hη_ub hH_mem
  have hinv_norm : ‖(∑ j : Fin n, B j t)⁻¹‖ ≤ ε_u / ((n : ℝ) * μ) :=
    inv_sum_preconditioner_l2_opNorm_le hn t hf hconv hprec
  have hP_norm : ‖P‖ ^ 2 ≤ L / ε_d :=
    rpow_half_l2_opNorm_sq_le i t (hf i) hconv hprec
  have hsubmult : ‖(∑ j : Fin n, B j t)⁻¹ * (P * (1 - η • H) * P)‖ ≤
      ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P‖ ^ 2 * ‖1 - η • H‖ := by
    calc ‖(∑ j : Fin n, B j t)⁻¹ * (P * (1 - η • H) * P)‖
        ≤ ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P * (1 - η • H) * P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(∑ j : Fin n, B j t)⁻¹‖ * (‖P * (1 - η • H)‖ * ‖P‖) := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(∑ j : Fin n, B j t)⁻¹‖ * ((‖P‖ * ‖1 - η • H‖) * ‖P‖) := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ = ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P‖ ^ 2 * ‖1 - η • H‖ := by ring
  have hnonneg_mid : 0 ≤ ‖1 - η • H‖ := norm_nonneg _
  have hnonneg_P2 : 0 ≤ ‖P‖ ^ 2 := sq_nonneg _
  have hμ : 0 < μ := hconv.1
  have hL : 0 < L := hμ.trans_le hconv.2.1
  have hεd : 0 < ε_d := hprec.1
  have hεu : 0 < ε_u := hεd.trans_le hprec.2.1
  have hbound : ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P‖ ^ 2 * ‖1 - η • H‖ ≤
      (ε_u / ((n : ℝ) * μ)) * (L / ε_d) * (1 - η * ε_d) := by
    have h1 : ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P‖ ^ 2 ≤ (ε_u / ((n : ℝ) * μ)) * (L / ε_d) :=
      mul_le_mul hinv_norm hP_norm hnonneg_P2 (by positivity)
    exact mul_le_mul h1 hH_norm hnonneg_mid (by positivity)
  rw [hfac]
  calc ‖(∑ j : Fin n, B j t)⁻¹ * (P * (1 - η • H) * P)‖
      ≤ ‖(∑ j : Fin n, B j t)⁻¹‖ * ‖P‖ ^ 2 * ‖1 - η • H‖ := hsubmult
    _ ≤ (ε_u / ((n : ℝ) * μ)) * (L / ε_d) * (1 - η * ε_d) := hbound
    _ = (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn_ne, hμ.ne', hεd.ne']

/-- Single-step residual contraction for `ldqnMasterStep`: if every worker residual satisfies
`‖z i - xStar‖ ≤ M`, then the master update satisfies
`‖ldqnMasterStep (fun i ↦ B i t) z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ≤`
`(ε_u / ε_d) * (L / μ) * (1 - η * ε_d) * M`. -/
theorem ldqn_step_norm_le {n d : ℕ} (hn : 0 < n)
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {μ L ε_d ε_u η M : ℝ} (t : ℕ)
    {z : Fin n → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar) (hη0 : 0 < η)
    (hη_ub : η < 2 / (ε_d + ε_u)) (hz : ∀ i : Fin n, ‖z i - xStar‖ ≤ M) :
    ‖ldqnMasterStep (fun i ↦ B i t) z (fun i ↦ gradient (f i) (z i)) η - xStar‖ ≤
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) * M := by
  have hBtot_pd : (∑ i : Fin n, B i t).PosDef := sum_preconditioner_posDef hn t hprec
  have hdet : (∑ i : Fin n, B i t).det ≠ 0 := hBtot_pd.det_pos.ne'
  rw [ldqnMasterStep_sub_eq_of_isMinOn hn hf hdet hmin]
  have hM_nonneg : 0 ≤ M := (norm_nonneg (z ⟨0, hn⟩ - xStar)).trans (hz ⟨0, hn⟩)
  have hsum_le :
      ‖∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
          (z i - xStar)‖ ≤
        ∑ i : Fin n, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
          (z i - xStar)‖ :=
    norm_sum_le _ _
  have hterm : ∀ i : Fin n,
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
          (z i - xStar)‖ ≤
        ((ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / (n : ℝ)) * M := by
    intro i
    have h1 := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i))))
      (z i - xStar)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
    have h2 := l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le hn i t xStar (z i) hf hconv hprec
      hη0 hη_ub
    exact h1.trans (mul_le_mul h2 (hz i) (norm_nonneg _) (by
      have := norm_nonneg ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
      linarith))
  calc ‖∑ i : Fin n, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
          (z i - xStar)‖
      ≤ ∑ i : Fin n, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((∑ j : Fin n, B j t)⁻¹ * (B i t - η • avgHessian (f i) xStar (z i)))
          (z i - xStar)‖ := hsum_le
    _ ≤ ∑ _i : Fin n, ((ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / (n : ℝ)) * M :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * (((ε_u / ε_d) * (L / μ) * (1 - η * ε_d) / (n : ℝ)) * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) * M := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn_ne]

end MatrixContraction

/-! ### 3. Condition Equivalence and Global Linear Convergence -/

section Convergence

/-- Equivalence between the Hessian-accuracy threshold `` (`LDQN.tex:313`)
and nonemptiness of the admissible stepsize interval
`((1 / ε_d) * (1 - 1 / (ε * κ)), 2 / (ε_d + ε_u))`. -/
theorem cond_epsilon_wo_n_iff_interval_nonempty {μ L ε_d ε_u : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hεd : 0 < ε_d) (hεu : 0 < ε_u) :
    ε_u / ε_d < (1 / 2) * (1 + 1 / (L / μ) +
        Real.sqrt ((1 + 1 / (L / μ)) ^ 2 + 4 / (L / μ))) ↔
      (1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ))) < 2 / (ε_d + ε_u) := by
  set κ : ℝ := L / μ
  set ε : ℝ := ε_u / ε_d
  have hκ : 0 < κ := div_pos hL hμ
  have hε : 0 < ε := div_pos hεu hεd
  have hquad_iff :
      (1 / ε_d) * (1 - 1 / (ε * κ)) < 2 / (ε_d + ε_u) ↔
        ε ^ 2 - (1 + 1 / κ) * ε - 1 / κ < 0 := by
    have h_lhs : (1 / ε_d) * (1 - 1 / (ε * κ)) = (ε * κ - 1) / (ε_d * (ε * κ)) := by
      field_simp [hεd.ne', hε.ne', hκ.ne']
    have h_rhs : 2 / (ε_d + ε_u) = 2 / (ε_d * (1 + ε)) := by
      have hεu_eq : ε_u = ε_d * ε := by
        dsimp only [ε]
        field_simp [hεd.ne']
      rw [hεu_eq]
      ring_nf
    rw [h_lhs, h_rhs, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hfac :
        ((ε * κ - 1) * (ε_d * (1 + ε)) < 2 * (ε_d * (ε * κ))) ↔
          ε_d * κ * (ε ^ 2 - (1 + 1 / κ) * ε - 1 / κ) < 0 := by
      have h_eq : (ε * κ - 1) * (ε_d * (1 + ε)) - 2 * (ε_d * (ε * κ)) =
          ε_d * κ * (ε ^ 2 - (1 + 1 / κ) * ε - 1 / κ) := by
        field_simp [hκ.ne']
        ring
      rw [← sub_lt_zero, h_eq]
    rw [hfac]
    exact mul_neg_iff.trans (by
      have hpos : 0 < ε_d * κ := mul_pos hεd hκ
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h2
        · linarith
      · intro h
        exact Or.inl ⟨hpos, h⟩)
  rw [hquad_iff]
  set b : ℝ := 1 + 1 / κ
  set D : ℝ := b ^ 2 + 4 / κ
  have hb_pos : 0 < b := by positivity
  have hD_pos : 0 < D := by positivity
  set s : ℝ := Real.sqrt D
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hbs_lt : b < s := by
    rw [← Real.sqrt_sq hb_pos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg b) ?_
    dsimp only [D]
    linarith [div_pos zero_lt_four hκ]
  have hfactor : ε ^ 2 - b * ε - 1 / κ = (ε - (b + s) / 2) * (ε + (s - b) / 2) := by
    have h1 : (ε - (b + s) / 2) * (ε + (s - b) / 2) =
        ε ^ 2 - b * ε + (b ^ 2 - s ^ 2) / 4 := by ring
    rw [h1, hs_sq]
    dsimp only [D]
    ring
  rw [hfactor]
  have hpos2 : 0 < ε + (s - b) / 2 := by linarith
  have hmul : (ε - (b + s) / 2) * (ε + (s - b) / 2) < 0 ↔ ε - (b + s) / 2 < 0 := by
    refine mul_neg_iff.trans ⟨?_, fun h ↦ Or.inr ⟨h, hpos2⟩⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact h1
  rw [hmul, sub_lt_zero]
  ring_nf

/-- Positivity, upper bound, and contractive rate bounds for any stepsize `η` in the
admissible interval `Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u))`. -/
theorem stepsize_bounds_of_mem_Ioo {μ L ε_d ε_u η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hεd : 0 < ε_d) (hεdu : ε_d ≤ ε_u)
    (hη : η ∈ Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u))) :
    0 < η ∧ η < 2 / (ε_d + ε_u) ∧
      0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) ∧
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hεu : 0 < ε_u := hεd.trans_le hεdu
  have hκ_ge : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hε_ge : 1 ≤ ε_u / ε_d := (one_le_div hεd).mpr hεdu
  have hprod_ge : 1 ≤ (ε_u / ε_d) * (L / μ) := by nlinarith
  have hprod_pos : 0 < (ε_u / ε_d) * (L / μ) := by positivity
  have hinv_le : 1 / ((ε_u / ε_d) * (L / μ)) ≤ 1 := (div_le_one hprod_pos).mpr hprod_ge
  have hlo_nonneg : 0 ≤ (1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ))) :=
    mul_nonneg (one_div_nonneg.mpr hεd.le) (sub_nonneg.mpr hinv_le)
  have hη0 : 0 < η := hlo_nonneg.trans_lt hη.1
  have hη_ub : η < 2 / (ε_d + ε_u) := hη.2
  have h1_sub : 0 ≤ 1 - η * ε_d := by
    have hsum_pos : 0 < ε_d + ε_u := by linarith
    have hη_sum : η * (ε_d + ε_u) < 2 := (lt_div_iff₀ hsum_pos).mp hη_ub
    have h2 : 2 * (η * ε_d) ≤ η * (ε_d + ε_u) := by nlinarith
    linarith
  have hρ_nonneg : 0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) :=
    mul_nonneg hprod_pos.le h1_sub
  have hρ_lt : (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 := by
    have h1 : 1 - 1 / ((ε_u / ε_d) * (L / μ)) < η * ε_d := by
      have h_div : (1 - 1 / ((ε_u / ε_d) * (L / μ))) / ε_d < η := by
        simpa only [one_div, mul_comm, ← div_eq_inv_mul] using hη.1
      exact (div_lt_iff₀ hεd).mp h_div
    have h2 : 1 - η * ε_d < 1 / ((ε_u / ε_d) * (L / μ)) := by linarith
    have h3 : (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) <
        (ε_u / ε_d) * (L / μ) * (1 / ((ε_u / ε_d) * (L / μ))) :=
      mul_lt_mul_of_pos_left h2 hprod_pos
    rwa [mul_one_div_cancel hprod_pos.ne'] at h3
  exact ⟨hη0, hη_ub, hρ_nonneg, hρ_lt⟩

private lemma stepsize_bounds_of_cond_and_mem_Ioo {μ L ε_d ε_u η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hεd : 0 < ε_d) (hεdu : ε_d ≤ ε_u)
    (heps : ε_u / ε_d < (1 / 2) * (1 + 1 / (L / μ) +
      Real.sqrt ((1 + 1 / (L / μ)) ^ 2 + 4 / (L / μ))))
    (hη : η ∈ Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u))) :
    0 < η ∧ η < 2 / (ε_d + ε_u) ∧
      0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) ∧
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hεu : 0 < ε_u := hεd.trans_le hεdu
  have hab : (1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ))) < 2 / (ε_d + ε_u) :=
    (cond_epsilon_wo_n_iff_interval_nonempty hμ hL hεd hεu).mp heps
  have hκ_ge : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hε_ge : 1 ≤ ε_u / ε_d := (one_le_div hεd).mpr hεdu
  have hprod_ge : 1 ≤ (ε_u / ε_d) * (L / μ) := by nlinarith
  have hprod_pos : 0 < (ε_u / ε_d) * (L / μ) := by positivity
  have hinv_le : 1 / ((ε_u / ε_d) * (L / μ)) ≤ 1 := (div_le_one hprod_pos).mpr hprod_ge
  have hlo_nonneg : 0 ≤ (1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ))) :=
    mul_nonneg (one_div_nonneg.mpr hεd.le) (sub_nonneg.mpr hinv_le)
  have hb_pos : 0 < 2 / (ε_d + ε_u) := hlo_nonneg.trans_lt hab
  have hη0 : 0 < η := hlo_nonneg.trans_lt hη.1
  have hη_ub : η < 2 / (ε_d + ε_u) := hη.2
  have hη_div_b : η / (2 / (ε_d + ε_u)) < 1 := (div_lt_one hb_pos).mpr hη_ub
  have hb_mul_le : (2 / (ε_d + ε_u)) * ε_d ≤ 1 := by
    have hsum_pos : 0 < ε_d + ε_u := by linarith
    rw [div_mul_eq_mul_div, div_le_one hsum_pos]
    linarith
  have hηεd_lt : η * ε_d < 1 := by
    have h_eq : η * ε_d = (η / (2 / (ε_d + ε_u))) * ((2 / (ε_d + ε_u)) * ε_d) := by
      field_simp [hb_pos.ne']
    rw [h_eq]
    have h_mul_lt : (η / (2 / (ε_d + ε_u))) * ((2 / (ε_d + ε_u)) * ε_d) ≤
        (η / (2 / (ε_d + ε_u))) * 1 :=
      mul_le_mul_of_nonneg_left hb_mul_le (div_nonneg hη0.le hb_pos.le)
    exact h_mul_lt.trans_lt (by simpa only [mul_one] using hη_div_b)
  have h1_sub : 0 ≤ 1 - η * ε_d := sub_nonneg.mpr hηεd_lt.le
  have hρ_nonneg : 0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) :=
    mul_nonneg hprod_pos.le h1_sub
  have hρ_lt : (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 := by
    have h1 : 1 - 1 / ((ε_u / ε_d) * (L / μ)) < η * ε_d := by
      have h_div : (1 - 1 / ((ε_u / ε_d) * (L / μ))) / ε_d < η := by
        simpa only [one_div, mul_comm, ← div_eq_inv_mul] using hη.1
      exact (div_lt_iff₀ hεd).mp h_div
    have h2 : 1 - η * ε_d < 1 / ((ε_u / ε_d) * (L / μ)) := by linarith
    have h3 : (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) <
        (ε_u / ε_d) * (L / μ) * (1 / ((ε_u / ε_d) * (L / μ))) :=
      mul_lt_mul_of_pos_left h2 hprod_pos
    rwa [mul_one_div_cancel hprod_pos.ne'] at h3
  exact ⟨hη0, hη_ub, hρ_nonneg, hρ_lt⟩

private lemma norm_sub_le_init_of_step {n d : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {del : Fin n → ℕ → ℕ} {ρ : ℝ} (hρ_le : ρ ≤ 1)
    (hstep : ∀ (t : ℕ) (M : ℝ), (∀ i, ‖x (t - del i t) - xStar‖ ≤ M) →
      ‖x (t + 1) - xStar‖ ≤ ρ * M) :
    ∀ s : ℕ, ‖x s - xStar‖ ≤ ‖x 0 - xStar‖ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | t
    · exact le_rfl
    · have hprev : ∀ i : Fin n, ‖x (t - del i t) - xStar‖ ≤ ‖x 0 - xStar‖ := fun i ↦
        ih (t - del i t) (Nat.lt_succ_of_le (Nat.sub_le t (del i t)))
      have h1 : ‖x (t + 1) - xStar‖ ≤ ρ * ‖x 0 - xStar‖ := hstep t ‖x 0 - xStar‖ hprev
      have h2 : ρ * ‖x 0 - xStar‖ ≤ 1 * ‖x 0 - xStar‖ :=
        mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)
      simpa only [one_mul] using h1.trans h2

/-- Explicit-rate global linear convergence of L-DQN (`LDQN.tex`, Theorem 1):
under Assumptions 1–2 (`IsSmoothStronglyConvex`, `HasPreconditionedHessianBounds`),
``, and admissible stepsize `η`, the L-DQN iterates with
`z_i^t = x (t - delay comm i t)` satisfy `‖x (t + 1) - xStar‖ ≤ ρ ^ m * ‖x 0 - xStar‖`
for all `m ≥ 1` and `t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1))`, with explicit
contraction factor `ρ = (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) ∈ [0, 1)`. -/
theorem ldqn_linear_convergence_explicit {n d : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {comm : Fin n → ℕ → Prop} {μ L ε_d ε_u η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar)
    (hcomm0 : ∀ i : Fin n, comm i 0) (hinf : HasInfiniteComm comm)
    (heps : ε_u / ε_d < (1 / 2) * (1 + 1 / (L / μ) +
      Real.sqrt ((1 + 1 / (L / μ)) ^ 2 + 4 / (L / μ))))
    (hη : η ∈ Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u)))
    (hx : ∀ t, x (t + 1) = ldqnMasterStep (fun i ↦ B i t)
      (fun i ↦ x (t - delay comm i t))
      (fun i ↦ gradient (f i) (x (t - delay comm i t))) η) :
    0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) ∧
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 ∧
      ∀ m ≥ 1, ∀ t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1)),
        ‖x (t + 1) - xStar‖ ≤ ((ε_u / ε_d) * (L / μ) * (1 - η * ε_d)) ^ m * ‖x 0 - xStar‖ := by
  obtain ⟨hη0, hη_ub, hρ_nonneg, hρ_lt⟩ := stepsize_bounds_of_cond_and_mem_Ioo
    hconv.1 hconv.2.1 hprec.1 hprec.2.1 heps hη
  set ρ : ℝ := (ε_u / ε_d) * (L / μ) * (1 - η * ε_d)
  have hstep : ∀ (t : ℕ) (M : ℝ), (∀ i, ‖x (t - delay comm i t) - xStar‖ ≤ M) →
      ‖x (t + 1) - xStar‖ ≤ ρ * M := by
    intro t M hM
    rw [hx t]
    exact ldqn_step_norm_le hn t hf hconv hprec hmin hη0 hη_ub hM
  have hle_init : ∀ s : ℕ, ‖x s - xStar‖ ≤ ‖x 0 - xStar‖ :=
    norm_sub_le_init_of_step hρ_lt.le hstep
  have hge_epoch : ∀ m ≥ 1, ∀ t ≥ epoch comm m,
      ‖x (t + 1) - xStar‖ ≤ ρ ^ m * ‖x 0 - xStar‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro t _
      rw [pow_one]
      exact hstep t ‖x 0 - xStar‖ fun i ↦ hle_init (t - delay comm i t)
    | succ k hk ih =>
      intro t ht
      have hdel_le : ∀ i : Fin n, ‖x (t - delay comm i t) - xStar‖ ≤ ρ ^ k * ‖x 0 - xStar‖ := by
        intro i
        have hsub := sub_delay_ge_epoch_add_one hcomm0 hinf hk ht i
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - delay comm i t ≠ 0)
        have hs_ge : epoch comm k ≤ s := by omega
        rw [hs]
        exact ih s hs_ge
      calc ‖x (t + 1) - xStar‖
          ≤ ρ * (ρ ^ k * ‖x 0 - xStar‖) := hstep t (ρ ^ k * ‖x 0 - xStar‖) hdel_le
        _ = ρ ^ (k + 1) * ‖x 0 - xStar‖ := by
            dsimp only [ρ]
            rw [← mul_assoc, ← pow_succ']
  exact ⟨hρ_nonneg, hρ_lt, fun m hm t ht ↦ hge_epoch m hm t ht.1⟩

/-- Global linear convergence of L-DQN (`LDQN.tex`, Theorem 1, ``):
there exists `0 ≤ ρ < 1` such that `‖x (t + 1) - xStar‖ ≤ ρ ^ m * ‖x 0 - xStar‖` for all
`m ≥ 1` and `t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1))`. -/
theorem ldqn_linear_convergence {n d : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {comm : Fin n → ℕ → Prop} {μ L ε_d ε_u η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar)
    (hcomm0 : ∀ i : Fin n, comm i 0) (hinf : HasInfiniteComm comm)
    (heps : ε_u / ε_d < (1 / 2) * (1 + 1 / (L / μ) +
      Real.sqrt ((1 + 1 / (L / μ)) ^ 2 + 4 / (L / μ))))
    (hη : η ∈ Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u)))
    (hx : ∀ t, x (t + 1) = ldqnMasterStep (fun i ↦ B i t)
      (fun i ↦ x (t - delay comm i t))
      (fun i ↦ gradient (f i) (x (t - delay comm i t))) η) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ m ≥ 1, ∀ t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1)),
      ‖x (t + 1) - xStar‖ ≤ ρ ^ m * ‖x 0 - xStar‖ := by
  obtain ⟨hρ_nonneg, hρ_lt, hconv_bound⟩ :=
    ldqn_linear_convergence_explicit hn hf hconv hprec hmin hcomm0 hinf heps hη hx
  exact ⟨(ε_u / ε_d) * (L / μ) * (1 - η * ε_d), hρ_lt, hρ_nonneg, hconv_bound⟩

/-- Global linear convergence of L-DQN under penultimate double delays `doubleDelay`
(`Appendix.tex:50`): when `z_i^t = x (t - doubleDelay comm i t)`, the iterates satisfy the sharp
epoch decay `‖x (t + 1) - xStar‖ ≤ ρ ^ ((m + 1) / 2) * ‖x 0 - xStar‖` for all `m ≥ 1` and
`t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1))`. -/
theorem ldqn_linear_convergence_doubleDelay {n d : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Fin n → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {comm : Fin n → ℕ → Prop} {μ L ε_d ε_u η : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin n, ContDiff ℝ 2 (f i)) (hconv : IsSmoothStronglyConvex f μ L)
    (hprec : HasPreconditionedHessianBounds B f ε_d ε_u)
    (hmin : IsMinOn (avgObjective f) Set.univ xStar)
    (hcomm0 : ∀ i : Fin n, comm i 0) (hinf : HasInfiniteComm comm)
    (heps : ε_u / ε_d < (1 / 2) * (1 + 1 / (L / μ) +
      Real.sqrt ((1 + 1 / (L / μ)) ^ 2 + 4 / (L / μ))))
    (hη : η ∈ Set.Ioo ((1 / ε_d) * (1 - 1 / ((ε_u / ε_d) * (L / μ)))) (2 / (ε_d + ε_u)))
    (hx : ∀ t, x (t + 1) = ldqnMasterStep (fun i ↦ B i t)
      (fun i ↦ x (t - doubleDelay comm i t))
      (fun i ↦ gradient (f i) (x (t - doubleDelay comm i t))) η) :
    0 ≤ (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) ∧
      (ε_u / ε_d) * (L / μ) * (1 - η * ε_d) < 1 ∧
      ∀ m ≥ 1, ∀ t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1)),
        ‖x (t + 1) - xStar‖ ≤
          ((ε_u / ε_d) * (L / μ) * (1 - η * ε_d)) ^ ((m + 1) / 2) * ‖x 0 - xStar‖ := by
  obtain ⟨hη0, hη_ub, hρ_nonneg, hρ_lt⟩ := stepsize_bounds_of_cond_and_mem_Ioo
    hconv.1 hconv.2.1 hprec.1 hprec.2.1 heps hη
  set ρ : ℝ := (ε_u / ε_d) * (L / μ) * (1 - η * ε_d)
  have hstep : ∀ (t : ℕ) (M : ℝ), (∀ i, ‖x (t - doubleDelay comm i t) - xStar‖ ≤ M) →
      ‖x (t + 1) - xStar‖ ≤ ρ * M := by
    intro t M hM
    rw [hx t]
    exact ldqn_step_norm_le hn t hf hconv hprec hmin hη0 hη_ub hM
  have hle_init : ∀ s : ℕ, ‖x s - xStar‖ ≤ ‖x 0 - xStar‖ :=
    norm_sub_le_init_of_step hρ_lt.le hstep
  have hodd : ∀ k : ℕ, ∀ t ≥ epoch comm (2 * k + 1),
      ‖x (t + 1) - xStar‖ ≤ ρ ^ (k + 1) * ‖x 0 - xStar‖ := by
    intro k
    induction k with
    | zero =>
      intro t _
      rw [zero_add, pow_one]
      exact hstep t ‖x 0 - xStar‖ fun i ↦ hle_init (t - doubleDelay comm i t)
    | succ k ih =>
      intro t ht
      have ht' : epoch comm ((2 * k + 2) + 1) ≤ t := by
        simpa only [Nat.mul_add, Nat.add_assoc] using ht
      have hdd_ge : ∀ i : Fin n, ‖x (t - doubleDelay comm i t) - xStar‖ ≤
          ρ ^ (k + 1) * ‖x 0 - xStar‖ := by
        intro i
        have hmem := (sub_doubleDelay_mem_Ico hcomm0 hinf (m := 2 * k + 2)
          (by omega) ht' i).2
        have hlt_ep : epoch comm (2 * k + 1) < epoch comm (2 * k + 2) :=
          strictMono_epoch_of_pos hn hcomm0 hinf (by omega)
        have hsub_ge : epoch comm (2 * k + 1) + 1 ≤ t - doubleDelay comm i t := by
          have h1 := hmem.1
          omega
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - doubleDelay comm i t ≠ 0)
        have hs_ge : epoch comm (2 * k + 1) ≤ s := by omega
        rw [hs]
        exact ih s hs_ge
      calc ‖x (t + 1) - xStar‖
          ≤ ρ * (ρ ^ (k + 1) * ‖x 0 - xStar‖) := hstep t (ρ ^ (k + 1) * ‖x 0 - xStar‖) hdd_ge
        _ = ρ ^ (k + 2) * ‖x 0 - xStar‖ := by
            dsimp only [ρ]
            rw [← mul_assoc, ← pow_succ']
  refine ⟨hρ_nonneg, hρ_lt, fun m hm t ht ↦ ?_⟩
  have hmono : epoch comm (2 * ((m - 1) / 2) + 1) ≤ epoch comm m :=
    monotone_epoch hcomm0 hinf (by omega)
  have hpow_eq : (m - 1) / 2 + 1 = (m + 1) / 2 := by omega
  simpa only [hpow_eq] using hodd ((m - 1) / 2) t (hmono.trans ht.1)

end Convergence

/-! ### 4. Non-Degenerate Intended-Domain Witness -/

section NonvacuityWitness

private noncomputable def witnessSeq (x₀ : EuclideanSpace ℝ (Fin 2))
    (B : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (comm : Fin 2 → ℕ → Prop) (η : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  match t with
  | 0 => x₀
  | t + 1 =>
    ldqnMasterStep (fun i ↦ B i t)
      (fun i ↦ witnessSeq x₀ B f comm η (t - delay comm i t))
      (fun i ↦ gradient (f i) (witnessSeq x₀ B f comm η (t - delay comm i t))) η
termination_by t
decreasing_by
  all_goals exact Nat.lt_succ_of_le (Nat.sub_le t (delay comm _ t))

private lemma witnessSeq_succ (x₀ : EuclideanSpace ℝ (Fin 2))
    (B : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (comm : Fin 2 → ℕ → Prop) (η : ℝ) (t : ℕ) :
    witnessSeq x₀ B f comm η (t + 1) =
      ldqnMasterStep (fun i ↦ B i t)
        (fun i ↦ witnessSeq x₀ B f comm η (t - delay comm i t))
        (fun i ↦ gradient (f i) (witnessSeq x₀ B f comm η (t - delay comm i t))) η := by
  rw [witnessSeq]

private lemma quad_gradient_and_hessian {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (a x : EuclideanSpace ℝ (Fin d)) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (1 / 2 : ℝ) * ⟪y - a, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q (y - a)⟫_ℝ
    ContDiff ℝ 2 g ∧
      gradient g x = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q (x - a) ∧
      hessianMatrix g x = Q := by
  intro g
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q
  have hcont : ContDiff ℝ 2 g := by
    have hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y - a) :=
      contDiff_id.sub contDiff_const
    exact contDiff_const.mul (hu.inner ℝ (T.contDiff.comp hu))
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
    intro u v
    have h1 := Matrix.inner_toEuclideanCLM Q u v
    have h2 := Matrix.inner_toEuclideanCLM Q v u
    rw [real_inner_comm] at h2
    rw [h1, h2, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ v ⬝ᵥ (M *ᵥ u)) hQ.eq
  have hgrad_at : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (T (y - a)) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have hy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - a)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_id y).sub_const a
    have hTy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ T (z - a)) T y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using T.hasFDerivAt.comp y hy
    have hinn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z - a, T (z - a)⟫_ℝ)
        (2 • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (T (y - a)))) y := by
      refine (hy.inner ℝ hTy).congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      change ⟪y - a, T h⟫_ℝ + ⟪h, T (y - a)⟫_ℝ = (2 • (InnerProductSpace.toDual ℝ _ (T (y - a)))) h
      rw [hT_symm (y - a) h, smul_apply, InnerProductSpace.toDual_apply_apply, two_smul,
        real_inner_comm (T (y - a)) h]
    refine (hinn.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hgrad_eq : gradient g = fun y ↦ T (y - a) := funext fun y ↦ (hgrad_at y).gradient
  have hfderiv : fderiv ℝ (gradient g) x = T := by
    rw [hgrad_eq]
    have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ T (z - a)) T x := by
      have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - a)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
        (hasFDerivAt_id x).sub_const a
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using T.hasFDerivAt.comp x hid
    exact h.fderiv
  have hhess : hessianMatrix g x = Q := by
    rw [hessianMatrix_def, hfderiv]
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm_apply_apply Q
  exact ⟨hcont, (hgrad_at x).gradient, hhess⟩

private lemma fin_two_quad_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ v0 v1 : ℝ, 0 ≤ v0 * (A 0 0 * v0 + A 0 1 * v1) + v1 * (A 1 0 * v0 + A 1 1 * v1)) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ ?_
  rw [star_trivial, dotProduct, Fin.sum_univ_two]
  have h2 : v 0 * (A *ᵥ v) 0 + v 1 * (A *ᵥ v) 1 =
      v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [h2]
  exact hnonneg (v 0) (v 1)

private lemma fin_two_posDef_of_diag_ge {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    (hpos : ∀ v0 v1 : ℝ, v0 ^ 2 + v1 ^ 2 ≤
      v0 * (A 0 0 * v0 + A 0 1 * v1) + v1 * (A 1 0 * v0 + A 1 1 * v1)) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun v hv ↦ ?_
  rw [star_trivial, dotProduct, Fin.sum_univ_two]
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤
      v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) :=
    hpos (v 0) (v 1)
  have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1])
  have h2 : v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) =
      v 0 * (A *ᵥ v) 0 + v 1 * (A *ᵥ v) 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  linarith

/-- Non-degenerate intended-domain witness for `Papers.arxiv_2108_09365.ldqn_linear_convergence`
and
`Papers.arxiv_2108_09365.ldqn_linear_convergence_explicit`: `n = 2` workers in `d = 2` dimensions
with
non-commuting Hessians `Q₁`, `Q₂`, distinct component minimizers `a₁`, `a₂`, positive-definite
preconditioners `B₀`, `B₁`, alternating asynchronous communication schedule `t = 0 ∨ t % 2 = i`,
and nontrivial initial residual `x 0 ≠ xStar`, achieving explicit contraction rate `529 / 2200 < 1`.
-/
theorem ldqn_nonvacuity_witness :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (23 : ℝ) / 20]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (43 : ℝ) / 40 else (3 : ℝ) / 40)
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then Q₁ else Q₂
    let a₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let a₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then a₁ else a₂
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      (1 / 2 : ℝ) * ⟪x - a i, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (x - a i)⟫_ℝ
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (11 : ℝ) / 10]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (21 : ℝ) / 20 else (1 : ℝ) / 20)
    let B : Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦ if i = 0 then B₀ else B₁
    let comm : Fin 2 → ℕ → Prop := fun i t ↦ t = 0 ∨ t % 2 = i.val
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1849 : ℝ) / 3689, (1720 : ℝ) / 3689]
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      Q₁ * Q₂ ≠ Q₂ * Q₁ ∧
      a₁ ≠ a₂ ∧
      x 0 ≠ xStar ∧
      (∀ i : Fin 2, ContDiff ℝ 2 (f i)) ∧
      IsSmoothStronglyConvex f 1 ((23 : ℝ) / 20) ∧
      HasPreconditionedHessianBounds B f 1 ((23 : ℝ) / 22) ∧
      IsMinOn (avgObjective f) Set.univ xStar ∧
      (∀ i : Fin 2, comm i 0) ∧
      HasInfiniteComm comm ∧
      ((23 : ℝ) / 22) / 1 < (1 / 2) * (1 + 1 / (((23 : ℝ) / 20) / 1) +
        Real.sqrt ((1 + 1 / (((23 : ℝ) / 20) / 1)) ^ 2 + 4 / (((23 : ℝ) / 20) / 1))) ∧
      ((4 : ℝ) / 5) ∈ Set.Ioo ((1 / 1) * (1 - 1 / (((23 : ℝ) / 22) / 1 * (((23 : ℝ) / 20) / 1))))
        (2 / (1 + (23 : ℝ) / 22)) ∧
      (∀ t, x (t + 1) = ldqnMasterStep (fun i ↦ B i t)
        (fun i ↦ x (t - delay comm i t))
        (fun i ↦ gradient (f i) (x (t - delay comm i t))) ((4 : ℝ) / 5)) ∧
      (529 : ℝ) / 2200 < 1 ∧
      ∀ m ≥ 1, ∀ t ∈ Set.Ico (epoch comm m) (epoch comm (m + 1)),
        ‖x (t + 1) - xStar‖ ≤ ((529 : ℝ) / 2200) ^ m * ‖x 0 - xStar‖ := by
  intro Q₁ Q₂ Q a₁ a₂ a f B₀ B₁ B comm xStar
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := witnessSeq 0 B f comm ((4 : ℝ) / 5)
  have hQ₁_herm : Q₁.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hQ₂_herm : Q₂.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Q₂])
  have hB₀_herm : B₀.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hB₁_herm : B₁.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [B₁])
  have hQ_herm : ∀ i : Fin 2, (Q i).IsHermitian := fun i ↦ by
    fin_cases i <;> assumption
  have hQ_noncomm : Q₁ * Q₂ ≠ Q₂ * Q₁ := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp only [Q₁, Q₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have ha_ne : a₁ ≠ a₂ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [a₁, a₂] at h0
  have hx0_ne : x 0 ≠ xStar := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hx0_eq : (x 0) 0 = 0 := by
      have hzero : x 0 = 0 := witnessSeq.eq_1 0 B f comm ((4 : ℝ) / 5)
      rw [hzero]
      simp
    simp only [hx0_eq, xStar, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hcalc : ∀ i : Fin 2, ∀ y : EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 (f i) ∧
        gradient (f i) y = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (y - a i) ∧
        hessianMatrix (f i) y = Q i :=
    fun i y ↦ quad_gradient_and_hessian (hQ_herm i) (a i) y
  have hf : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun i ↦ (hcalc i 0).1
  have hQ_Icc : ∀ i : Fin 2, Q i ∈ Set.Icc ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (((23 : ℝ) / 20) • 1) := by
    intro i
    fin_cases i
    · refine ⟨Matrix.le_iff.mpr (fin_two_quad_nonneg
          (hQ₁_herm.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all 1))) fun v0 v1 ↦ ?_),
        Matrix.le_iff.mpr (fin_two_quad_nonneg
          ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hQ₁_herm) fun v0 v1 ↦ ?_)⟩
      · simp only [Q, Q₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg v0, sq_nonneg v1]
      · simp only [Q, Q₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg v0, sq_nonneg v1]
    · refine ⟨Matrix.le_iff.mpr (fin_two_quad_nonneg
          (hQ₂_herm.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all 1))) fun v0 v1 ↦ ?_),
        Matrix.le_iff.mpr (fin_two_quad_nonneg
          ((Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub hQ₂_herm) fun v0 v1 ↦ ?_)⟩
      · simp only [Q₂, Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg (v0 + v1)]
      · simp only [Q₂, Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg (v0 - v1)]
  have hconv : IsSmoothStronglyConvex f 1 ((23 : ℝ) / 20) := by
    rw [isSmoothStronglyConvex_iff]
    refine ⟨by norm_num, by norm_num, fun i u w ↦ ?_⟩
    rw [(hcalc i u).2.1, (hcalc i w).2.1, ← map_sub,
      show (u - a i) - (w - a i) = u - w by abel]
    set z : EuclideanSpace ℝ (Fin 2) := u - w
    have hinner : ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) z, z⟫_ℝ =
        z.ofLp ⬝ᵥ (Q i *ᵥ z.ofLp) := by
      rw [real_inner_comm]
      exact Matrix.inner_toEuclideanCLM (Q i) z z
    have hnorm : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := (dotProduct_self_eq_norm_sq_toLp z.ofLp).symm
    obtain ⟨hlo_m, hhi_m⟩ := hQ_Icc i
    rw [Matrix.le_iff] at hlo_m hhi_m
    have h1 := hlo_m.dotProduct_mulVec_nonneg z.ofLp
    have h2 := hhi_m.dotProduct_mulVec_nonneg z.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, one_mul, sub_nonneg] at h1
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h2
    rw [hinner, hnorm, one_mul]
    exact ⟨h1, h2⟩
  have hB₀_pd : B₀.PosDef := by
    refine fin_two_posDef_of_diag_ge hB₀_herm fun v0 v1 ↦ ?_
    simp only [B₀, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg v0, sq_nonneg v1]
  have hB₁_pd : B₁.PosDef := by
    refine fin_two_posDef_of_diag_ge hB₁_herm fun v0 v1 ↦ ?_
    simp only [B₁, Matrix.of_apply]
    norm_num
    nlinarith [sq_nonneg (v0 + v1)]
  have hprec : HasPreconditionedHessianBounds B f 1 ((23 : ℝ) / 22) := by
    rw [hasPreconditionedHessianBounds_iff]
    refine ⟨by norm_num, by norm_num, fun i _ ↦ ?_⟩
    have hBi_pd : (B i 0).PosDef := by
      fin_cases i
      · exact hB₀_pd
      · exact hB₁_pd
    have hB_le_Q : B i 0 ≤ Q i := by
      fin_cases i
      · refine Matrix.le_iff.mpr (fin_two_quad_nonneg (hQ₁_herm.sub hB₀_herm) fun v0 v1 ↦ ?_)
        simp only [Q₁, B₀, B, Q, Matrix.sub_apply]
        norm_num
        nlinarith [sq_nonneg v0, sq_nonneg v1]
      · refine Matrix.le_iff.mpr (fin_two_quad_nonneg (hQ₂_herm.sub hB₁_herm) fun v0 v1 ↦ ?_)
        simp only [Q₂, B₁, B, Q, Matrix.sub_apply]
        norm_num
        nlinarith [sq_nonneg (v0 + v1)]
    have hQ_le_B : Q i ≤ ((23 : ℝ) / 22) • B i 0 := by
      fin_cases i
      · refine Matrix.le_iff.mpr (fin_two_quad_nonneg
          ((hB₀_herm.smul (IsSelfAdjoint.all _)).sub hQ₁_herm) fun v0 v1 ↦ ?_)
        simp only [Q₁, B₀, B, Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg v0, sq_nonneg v1]
      · refine Matrix.le_iff.mpr (fin_two_quad_nonneg
          ((hB₁_herm.smul (IsSelfAdjoint.all _)).sub hQ₂_herm) fun v0 v1 ↦ ?_)
        simp only [Q₂, B₁, B, Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        norm_num
        nlinarith [sq_nonneg (v0 - v1)]
    refine ⟨hBi_pd, fun y ↦ ?_⟩
    change (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (B i 0) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) y * (B i 0) ^ (-(1 : ℝ) / 2) ∧
      (B i 0) ^ (-(1 : ℝ) / 2) * hessianMatrix (f i) y * (B i 0) ^ (-(1 : ℝ) / 2) ≤
        ((23 : ℝ) / 22) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [(hcalc i y).2.2]
    have hM_herm : ((B i 0) ^ (-(1 : ℝ) / 2)).IsHermitian :=
      (hBi_pd.rpow_posDef (-(1 : ℝ) / 2)).isHermitian
    have hMBM : (B i 0) ^ (-(1 : ℝ) / 2) * B i 0 * (B i 0) ^ (-(1 : ℝ) / 2) = 1 := by
      calc (B i 0) ^ (-(1 : ℝ) / 2) * B i 0 * (B i 0) ^ (-(1 : ℝ) / 2)
          = (B i 0) ^ (-(1 : ℝ) / 2) * ((B i 0) ^ ((1 : ℝ) / 2) * (B i 0) ^ ((1 : ℝ) / 2)) *
              (B i 0) ^ (-(1 : ℝ) / 2) := by rw [rpow_half_mul_rpow_half hBi_pd]
        _ = ((B i 0) ^ (-(1 : ℝ) / 2) * (B i 0) ^ ((1 : ℝ) / 2)) *
              ((B i 0) ^ ((1 : ℝ) / 2) * (B i 0) ^ (-(1 : ℝ) / 2)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [rpow_neg_half_mul_half hBi_pd, rpow_half_mul_neg_half hBi_pd, Matrix.one_mul]
    have hc1 := conjugate_le_conjugate_herm hM_herm hB_le_Q
    rw [hMBM, ← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)] at hc1
    have hc2 := conjugate_le_conjugate_herm hM_herm hQ_le_B
    rw [Matrix.mul_smul, Matrix.smul_mul, hMBM] at hc2
    exact ⟨hc1, hc2⟩
  have hmin : IsMinOn (avgObjective f) Set.univ xStar := by
    intro y _
    have hgrad_sum : ∑ i : Fin 2, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i)
        (xStar - a i) = 0 := by
      ext j
      fin_cases j
      · simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.zero_apply,
          Matrix.toEuclideanCLM_apply_apply, Q, Q₁, Q₂, a, a₁, a₂, xStar,
          PiLp.sub_apply, EuclideanSpace.single, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
      · simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.zero_apply,
          Matrix.toEuclideanCLM_apply_apply, Q, Q₁, Q₂, a, a₁, a₂, xStar,
          PiLp.sub_apply, EuclideanSpace.single, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
    have h_ident : ∀ i : Fin 2,
        f i y - f i xStar =
          ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (xStar - a i), y - xStar⟫_ℝ +
          (1 / 2 : ℝ) * ⟪y - xStar,
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (y - xStar)⟫_ℝ := by
      intro i
      set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i)
      have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
        intro u v
        have h1 := Matrix.inner_toEuclideanCLM (Q i) u v
        have h2 := Matrix.inner_toEuclideanCLM (Q i) v u
        rw [real_inner_comm] at h2
        rw [h1, h2, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ v ⬝ᵥ (M *ᵥ u)) (hQ_herm i).eq
      have hsplit : y - a i = (xStar - a i) + (y - xStar) := by abel
      dsimp only [f]
      change (1 / 2 : ℝ) * ⟪y - a i, T (y - a i)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪xStar - a i, T (xStar - a i)⟫_ℝ = _
      rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
        hT_symm (xStar - a i) (y - xStar), real_inner_comm (y - xStar) (T (xStar - a i))]
      ring
    have hdiff_avg : avgObjective f y - avgObjective f xStar =
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, (1 / 2 : ℝ) * ⟪y - xStar,
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (y - xStar)⟫_ℝ := by
      rw [avgObjective_apply, avgObjective_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_eq : ∑ i : Fin 2, (f i y - f i xStar) =
          ⟪∑ i : Fin 2, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (xStar - a i),
            y - xStar⟫_ℝ +
          ∑ i : Fin 2, (1 / 2 : ℝ) * ⟪y - xStar,
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (y - xStar)⟫_ℝ := by
        simp_rw [h_ident, Finset.sum_add_distrib, sum_inner]
      rw [hsum_eq, hgrad_sum, inner_zero_left, zero_add]
      rfl
    have hnonneg_sum : 0 ≤ ∑ i : Fin 2, (1 / 2 : ℝ) * ⟪y - xStar,
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Q i) (y - xStar)⟫_ℝ := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) ?_
      rw [Matrix.inner_toEuclideanCLM]
      obtain ⟨hlo_m, _⟩ := hQ_Icc i
      have h1 := (Matrix.le_iff.mp hlo_m).dotProduct_mulVec_nonneg (y - xStar).ofLp
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, one_mul, sub_nonneg] at h1
      have hdot_nonneg : 0 ≤ (y - xStar).ofLp ⬝ᵥ (y - xStar).ofLp := by
        rw [dotProduct_self_eq_norm_sq_toLp]
        exact sq_nonneg _
      exact hdot_nonneg.trans h1
    change avgObjective f xStar ≤ avgObjective f y
    rw [← sub_nonneg, hdiff_avg]
    exact mul_nonneg (by norm_num) hnonneg_sum
  have hcomm0 : ∀ i : Fin 2, comm i 0 := fun _ ↦ Or.inl rfl
  have hinf : HasInfiniteComm comm := by
    rw [hasInfiniteComm_iff]
    intro t₀ i
    refine ⟨2 * (t₀ + 1) + i.val, by omega, Or.inr ?_⟩
    have hi : i.val < 2 := i.isLt
    omega
  have heps : ((23 : ℝ) / 22) / 1 < (1 / 2) * (1 + 1 / (((23 : ℝ) / 20) / 1) +
      Real.sqrt ((1 + 1 / (((23 : ℝ) / 20) / 1)) ^ 2 + 4 / (((23 : ℝ) / 20) / 1))) := by
    rw [cond_epsilon_wo_n_iff_interval_nonempty (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  have hη : ((4 : ℝ) / 5) ∈ Set.Ioo
      ((1 / 1) * (1 - 1 / (((23 : ℝ) / 22) / 1 * (((23 : ℝ) / 20) / 1))))
      (2 / (1 + (23 : ℝ) / 22)) := by
    constructor <;> norm_num
  have hx : ∀ t, x (t + 1) = ldqnMasterStep (fun i ↦ B i t)
      (fun i ↦ x (t - delay comm i t))
      (fun i ↦ gradient (f i) (x (t - delay comm i t))) ((4 : ℝ) / 5) :=
    fun t ↦ witnessSeq_succ 0 B f comm ((4 : ℝ) / 5) t
  have hconv_res := ldqn_linear_convergence_explicit (by norm_num : 0 < 2)
    hf hconv hprec hmin hcomm0 hinf heps hη hx
  have hrate_eq : (((23 : ℝ) / 22) / 1) * (((23 : ℝ) / 20) / 1) * (1 - (4 : ℝ) / 5 * 1) =
      (529 : ℝ) / 2200 := by
    norm_num
  refine ⟨x, hQ_noncomm, ha_ne, hx0_ne, hf, hconv, hprec, hmin, hcomm0, hinf, heps, hη, hx,
    by norm_num, fun m hm t ht ↦ ?_⟩
  simpa only [hrate_eq] using hconv_res.2.2 m hm t ht

end NonvacuityWitness

end Papers.arxiv_2108_09365

