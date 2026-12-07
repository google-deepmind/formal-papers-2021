module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terrence Alsup, Luca Venturi, Benjamin
   Peherstorfer, "Multilevel Stein variational gradient descent with applications to Bayesian
   inverse problems", arXiv:2104.01945, https://arxiv.org/abs/2104.01945. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2104_01945.Preliminaries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Forward PDE Models, Discretizations, and Smooth Beam Stiffness

This module formalizes the concrete partial differential equation forward models, finite-difference
discretization hierarchies, observation operators, prior parameters, Gaussian kernel gradient, and
smooth beam-stiffness parameterization from Section 5 and Appendix E of Alsup, Venturi, and
Peherstorfer (`arXiv:2104.01945v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.01945».reactionDiffusionForcing`,
  `Papers.«arxiv-2104.01945».reactionNonlinearity`,
  `Papers.«arxiv-2104.01945».reactionNonlinearity_zero`,
  `Papers.«arxiv-2104.01945».reactionNonlinearity_prefactor_pos`,
  `Papers.«arxiv-2104.01945».strictMono_reactionNonlinearity_of_pos`,
  `Papers.«arxiv-2104.01945».hasDerivAt_reactionNonlinearity`: forcing and exponential reaction
  nonlinearity for the 2D reaction–diffusion model.
* `Papers.«arxiv-2104.01945».IsReactionDiffusionSolution`,
  `Papers.«arxiv-2104.01945».unique_isReactionDiffusionSolution`: classical Dirichlet solution
  predicate on `(0, 1)^2` and maximum-principle uniqueness for nonnegative `θ 1`.
* `Papers.«arxiv-2104.01945».diffusionMeshWidth`,
  `Papers.«arxiv-2104.01945».diffusionGridIntervals`,
  `Papers.«arxiv-2104.01945».diffusionGridExtend`,
  `Papers.«arxiv-2104.01945».discreteNegLaplacian`,
  `Papers.«arxiv-2104.01945».IsDiscreteReactionDiffusionSolution`,
  `Papers.«arxiv-2104.01945».unique_isDiscreteReactionDiffusionSolution`: 5-point finite-difference
  discretization at level `l` and uniqueness via discrete summation by parts.
* `Papers.«arxiv-2104.01945».diffusionObservationMap`,
  `Papers.«arxiv-2104.01945».diffusionPriorMean`,
  `Papers.«arxiv-2104.01945».diffusionPriorCov`,
  `Papers.«arxiv-2104.01945».diffusionPriorCov_posDef`,
  `Papers.«arxiv-2104.01945».diffusionTrueParam`,
  `Papers.«arxiv-2104.01945».gaussianKernel`,
  `Papers.«arxiv-2104.01945».gaussianKernelGrad1`,
  `Papers.«arxiv-2104.01945».hasGradientAt_gaussianKernel`: 12-point bilinear observation operator,
  Gaussian prior parameters, true parameter, and Gaussian kernel gradient.
* `Papers.«arxiv-2104.01945».IsEulerBernoulliSolution`,
  `Papers.«arxiv-2104.01945».unique_isEulerBernoulliSolution`,
  `Papers.«arxiv-2104.01945».isEulerBernoulliSolution_uniformLoad`: classical cantilever
  Euler–Bernoulli beam PDE predicate on `(0, 1)`, uniqueness, and analytical polynomial witness.
* `Papers.«arxiv-2104.01945».beamTransitionWithScale`,
  `Papers.«arxiv-2104.01945».beamTransition`,
  `Papers.«arxiv-2104.01945».beamKnot`,
  `Papers.«arxiv-2104.01945».smoothedBeamStiffnessWithScale`,
  `Papers.«arxiv-2104.01945».smoothedBeamStiffness`,
  `Papers.«arxiv-2104.01945».rawMultiplicativeBeamStiffness`,
  `Papers.«arxiv-2104.01945».beamObservationMap`,
  `Papers.«arxiv-2104.01945».beamPriorMean`,
  `Papers.«arxiv-2104.01945».beamPriorCov`,
  `Papers.«arxiv-2104.01945».beamPriorCov_posDef`: smooth sigmoid stiffness parameterization,
  positivity, smoothness, asymptotic limits, 41-point observation operator, and prior covariance.

## Source correspondence

* `arXiv:2104.01945v1`, Section 5.1 (reaction–diffusion equation): 2D nonlinear
  reaction–diffusion PDE, 5-point finite-difference discretization with mesh width
  $h = 2^{-\ell - 2}$, 12-point observation map, Gaussian prior, and Gaussian kernel.
* `arXiv:2104.01945v1`, Section 5.2 (Euler–Bernoulli beam equation): Euler–Bernoulli
  cantilever beam PDE, 41-point observation map, and initial normal distribution.
* `arXiv:2104.01945v1`, Appendix E.3: smooth transition function $I(x, \alpha)$ and piecewise
  stiffness approximation $\hat{E}_d$.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2104_01945

/-! ### Private calculus and summation-by-parts helpers -/

section PrivateHelpers

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmax : IsLocalMax f x₀)
    (hf : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) x₀) : deriv (deriv f) x₀ ≤ 0 := by
  by_contra! hpos
  have hderiv0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hpos_ev : ∀ᶠ x in 𝓝[≠] x₀, 0 < (deriv f x - deriv f x₀) / (x - x₀) := by
    simpa [slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt).eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hpos_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hmax.and (hpos_ev.and (Ioo_mem_nhds hx₀.1 hx₀.2)))
  set y : ℝ := x₀ + δ / 2
  have hy_sub : y - x₀ = δ / 2 := add_sub_cancel_left x₀ (δ / 2)
  have hy_dist : dist y x₀ < δ := by
    rw [Real.dist_eq, hy_sub, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hy_prop := hδ hy_dist
  have hIcc_sub : Set.Icc x₀ y ⊆ Set.Ioo a b := fun z hz ↦ (hδ (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2, hy_sub])).2.2
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope f (by linarith : x₀ < y)
    (fun z hz ↦ (hf z (hIcc_sub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hf z (hIcc_sub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
  have hc_dist : dist c x₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2, hy_sub]
  have hc_deriv : 0 < deriv f c := by
    have hs := (hδ hc_dist).2.1 hc.1.ne'
    rw [hderiv0, sub_zero] at hs
    exact (div_pos_iff.mp hs).elim (fun h ↦ h.1) (fun h ↦ by linarith [hc.1])
  rw [hMVT] at hc_deriv
  have hfy : 0 < f y - f x₀ :=
    (div_pos_iff.mp hc_deriv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  linarith [hy_prop.1]

private lemma differentiableAt_interior_Icc {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x := by
  have hct : ContDiffAt ℝ 2 g x :=
    hg.contDiffAt (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hct.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv_eq : deriv g = fun y ↦ fderiv ℝ g y 1 := by ext y; simp
  exact ⟨hct.differentiableAt (by norm_num),
    hderiv_eq ▸ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hfderiv⟩

private lemma deriv_const_on_Ioo_of_second_deriv_eq_zero {g : ℝ → ℝ}
    (hg'_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) x)
    (hg'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) x = 0) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv g x = deriv g (1 / 2) := fun x hx ↦
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun z hz ↦ (hg'_diff z hz).differentiableWithinAt) hg'' hx (by norm_num)

private lemma eq_zero_on_Icc_of_second_deriv_eq_zero_right {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g x)
    (hg'_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) x)
    (hg'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) x = 0)
    (hg1 : g 1 = 0) (hg'1 : HasDerivAt g 0 1) : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  set c : ℝ := deriv g (1 / 2)
  have hc_eq := deriv_const_on_Ioo_of_second_deriv_eq_zero hg'_diff hg''
  have hslope_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (g x - g 1) / (x - 1) = c := fun x hx ↦ by
    obtain ⟨ξ, hξ, hMVT⟩ := exists_deriv_eq_slope g hx.2
      (hg_cont.mono fun z hz ↦ ⟨le_trans hx.1.le hz.1, hz.2⟩)
      (fun z hz ↦ (hg_diff z ⟨lt_trans hx.1 hz.1, hz.2⟩).differentiableWithinAt)
    rw [hc_eq ξ ⟨lt_trans hx.1 hξ.1, hξ.2⟩] at hMVT
    have hneg : (g x - g 1) / (x - 1) = (g 1 - g x) / (1 - x) := by
      rw [← neg_sub (g 1) (g x), ← neg_sub 1 x, neg_div_neg_eq]
    rw [hneg, ← hMVT]
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact ⟨by linarith [div_lt_one hn |>.mpr hn1], by dsimp [seq]; linarith [div_pos one_pos hn]⟩
  have hseq_tail : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hseq_tail
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      hseq_lim (Eventually.of_forall fun n ↦ (hseq_mem n).2.ne)
  have hc0 : c = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c)).congr'
      (Eventually.of_forall fun n ↦ (hslope_eq (seq n) (hseq_mem n)).symm))
    (by simpa [Function.comp_def, slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hg'1).comp hseq_tendsto)
  have hIoo_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = 0 := fun x hx ↦ by
    have hs := hslope_eq x hx
    rw [hc0, hg1, sub_zero, div_eq_zero_iff] at hs
    exact hs.resolve_right (sub_ne_zero.mpr hx.2.ne)
  exact Set.EqOn.of_subset_closure hIoo_zero hg_cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])

private lemma eq_zero_on_Icc_of_second_deriv_eq_zero_left {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g x)
    (hg'_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) x)
    (hg'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) x = 0)
    (hg0 : g 0 = 0) (hg'0 : HasDerivAt g 0 0) : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  set c : ℝ := deriv g (1 / 2)
  have hc_eq := deriv_const_on_Ioo_of_second_deriv_eq_zero hg'_diff hg''
  have hslope_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (g x - g 0) / (x - 0) = c := fun x hx ↦ by
    obtain ⟨ξ, hξ, hMVT⟩ := exists_deriv_eq_slope g hx.1
      (hg_cont.mono fun z hz ↦ ⟨hz.1, le_trans hz.2 hx.2.le⟩)
      (fun z hz ↦ (hg_diff z ⟨hz.1, lt_trans hz.2 hx.2⟩).differentiableWithinAt)
    rw [hc_eq ξ ⟨hξ.1, lt_trans hξ.2 hx.2⟩] at hMVT
    exact hMVT.symm
  let seq : ℕ → ℝ := fun n ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact ⟨div_pos one_pos hn, div_lt_one hn |>.mpr hn1⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun n ↦ (hseq_mem n).1.ne')
  have hc0 : c = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c)).congr'
      (Eventually.of_forall fun n ↦ (hslope_eq (seq n) (hseq_mem n)).symm))
    (by simpa [Function.comp_def, slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hg'0).comp hseq_tendsto)
  have hIoo_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = 0 := fun x hx ↦ by
    have hs := hslope_eq x hx
    rw [hc0, hg0, sub_zero, sub_zero, div_eq_zero_iff] at hs
    exact hs.resolve_right hx.1.ne'
  exact Set.EqOn.of_subset_closure hIoo_zero hg_cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])

private lemma sum_range_second_diff_mul {M : ℕ} (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hgM : g (M + 1) = 0) :
    ∑ k ∈ Finset.range M, g (k + 1) * (2 * g (k + 1) - g k - g (k + 2)) =
      ∑ k ∈ Finset.range (M + 1), (g (k + 1) - g k) ^ 2 := by
  have hsq : ∑ k ∈ Finset.range (M + 1), (g (k + 1) - g k) ^ 2 =
      ∑ k ∈ Finset.range (M + 1), g (k + 1) ^ 2 -
        2 * ∑ k ∈ Finset.range (M + 1), g (k + 1) * g k +
        ∑ k ∈ Finset.range (M + 1), g k ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (M + 1), g (k + 1) ^ 2 = ∑ k ∈ Finset.range M, g (k + 1) ^ 2 := by
    rw [Finset.sum_range_succ, hgM, sq, mul_zero, add_zero]
  have h2 : ∑ k ∈ Finset.range (M + 1), g k ^ 2 = ∑ k ∈ Finset.range M, g (k + 1) ^ 2 := by
    rw [Finset.sum_range_succ', hg0, sq, mul_zero, add_zero]
  have hcross1 : ∑ k ∈ Finset.range (M + 1), g (k + 1) * g k =
      ∑ k ∈ Finset.range M, g (k + 1) * g k := by
    rw [Finset.sum_range_succ, hgM, zero_mul, add_zero]
  have hcross2 : ∑ k ∈ Finset.range (M + 1), g (k + 1) * g k =
      ∑ k ∈ Finset.range M, g (k + 1) * g (k + 2) := by
    rw [Finset.sum_range_succ', hg0, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hLHS : ∑ k ∈ Finset.range M, g (k + 1) * (2 * g (k + 1) - g k - g (k + 2)) =
      2 * ∑ k ∈ Finset.range M, g (k + 1) ^ 2 - ∑ k ∈ Finset.range M, g (k + 1) * g k -
        ∑ k ∈ Finset.range M, g (k + 1) * g (k + 2) := by
    have hterm : ∀ k, g (k + 1) * (2 * g (k + 1) - g k - g (k + 2)) =
        2 * g (k + 1) ^ 2 - g (k + 1) * g k - g (k + 1) * g (k + 2) := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end PrivateHelpers

/-! ### Section 5.1: Reaction–diffusion PDE and finite-difference discretization -/

section ReactionDiffusion

/-- Source forcing term $f(x_1, x_2) = 100 \sin(2\pi x_1)\sin(2\pi x_2)$ for the 2D nonlinear
reaction–diffusion equation. -/
noncomputable def reactionDiffusionForcing (x₁ x₂ : ℝ) : ℝ :=
  100 * Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂)

/-- Definitional formula for `reactionDiffusionForcing`. -/
theorem reactionDiffusionForcing_def (x₁ x₂ : ℝ) : reactionDiffusionForcing x₁ x₂ =
    100 * Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂) := by rfl

/-- Evaluation of `reactionDiffusionForcing`. -/
@[simp, grind =]
theorem reactionDiffusionForcing_apply (x₁ x₂ : ℝ) : reactionDiffusionForcing x₁ x₂ =
    100 * Real.sin (2 * Real.pi * x₁) * Real.sin (2 * Real.pi * x₂) := by rfl

/-- Exponential reaction nonlinearity
$g(u, \theta) = (0.1\sin(\theta_0) + 2)\exp(-2.7\theta_0^2)(\exp(1.8\theta_1 u) - 1)$
with zero-based parameter indexing $\theta = (\theta_0, \theta_1) \in \mathbb{R}^2$. -/
noncomputable def reactionNonlinearity (u : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (0.1 * Real.sin (θ 0) + 2) * Real.exp (-2.7 * (θ 0) ^ 2) * (Real.exp (1.8 * θ 1 * u) - 1)

/-- Definitional formula for `reactionNonlinearity`. -/
theorem reactionNonlinearity_def (u : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reactionNonlinearity u θ = (0.1 * Real.sin (θ 0) + 2) *
      Real.exp (-2.7 * (θ 0) ^ 2) * (Real.exp (1.8 * θ 1 * u) - 1) := by rfl

/-- Evaluation of `reactionNonlinearity`. -/
@[simp, grind =]
theorem reactionNonlinearity_apply (u : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reactionNonlinearity u θ = (0.1 * Real.sin (θ 0) + 2) *
      Real.exp (-2.7 * (θ 0) ^ 2) * (Real.exp (1.8 * θ 1 * u) - 1) := by rfl

/-- The reaction nonlinearity vanishes at `u = 0`. -/
@[grind =]
theorem reactionNonlinearity_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    reactionNonlinearity 0 θ = 0 := by simp [reactionNonlinearity]

/-- Strict positivity of `(0.1 * Real.sin (θ 0) + 2) * Real.exp (-2.7 * (θ 0) ^ 2)`. -/
theorem reactionNonlinearity_prefactor_pos (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < (0.1 * Real.sin (θ 0) + 2) * Real.exp (-2.7 * (θ 0) ^ 2) :=
  mul_pos (by linarith [Real.neg_one_le_sin (θ 0)]) (Real.exp_pos _)

/-- When `0 < θ 1`, `u ↦ reactionNonlinearity u θ` is strictly increasing. -/
theorem strictMono_reactionNonlinearity_of_pos {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 1) : StrictMono (fun u ↦ reactionNonlinearity u θ) := fun _ _ hu ↦
  mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Real.exp_strictMono (mul_lt_mul_of_pos_left hu (by positivity))) 1)
    (reactionNonlinearity_prefactor_pos θ)

/-- When `0 ≤ θ 1`, `u ↦ reactionNonlinearity u θ` is monotone nondecreasing. -/
theorem monotone_reactionNonlinearity_of_nonneg {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 ≤ θ 1) : Monotone (fun u ↦ reactionNonlinearity u θ) := by
  rcases eq_or_lt_of_le hθ with h0 | hpos
  · intro _ _ _; simp [reactionNonlinearity, ← h0]
  · exact (strictMono_reactionNonlinearity_of_pos hpos).monotone

/-- Exact derivative of `u ↦ reactionNonlinearity u θ` with respect to `u`. -/
theorem hasDerivAt_reactionNonlinearity (u : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun v ↦ reactionNonlinearity v θ) (1.8 * θ 1 * (0.1 * Real.sin (θ 0) + 2) *
      Real.exp (-2.7 * (θ 0) ^ 2) * Real.exp (1.8 * θ 1 * u)) u := by
  have hlin : HasDerivAt (fun v ↦ 1.8 * θ 1 * v) (1.8 * θ 1) u := by
    simpa using (hasDerivAt_id u).const_mul (1.8 * θ 1)
  have hexp : HasDerivAt (fun v ↦ Real.exp (1.8 * θ 1 * v) - 1)
      (Real.exp (1.8 * θ 1 * u) * (1.8 * θ 1)) u :=
    (Real.hasDerivAt_exp _).comp u hlin |>.sub_const 1
  exact (hexp.const_mul ((0.1 * Real.sin (θ 0) + 2) * Real.exp (-2.7 * (θ 0) ^ 2))).congr_deriv
    (by ring)

/-- Classical Dirichlet solution predicate for the 2D reaction–diffusion PDE on `(0, 1)^2` with
homogeneous Dirichlet boundary conditions on all four edges of `[0, 1]^2`. -/
@[expose] def IsReactionDiffusionSolution (u : ℝ → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    (∀ x₂ ∈ Set.Icc (0 : ℝ) 1, u 0 x₂ = 0) ∧ (∀ x₂ ∈ Set.Icc (0 : ℝ) 1, u 1 x₂ = 0) ∧
    (∀ x₁ ∈ Set.Icc (0 : ℝ) 1, u x₁ 0 = 0) ∧ (∀ x₁ ∈ Set.Icc (0 : ℝ) 1, u x₁ 1 = 0) ∧
    (∀ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun x ↦ u x x₂) x₁ ∧ DifferentiableAt ℝ (deriv (fun x ↦ u x x₂)) x₁ ∧
      DifferentiableAt ℝ (fun y ↦ u x₁ y) x₂ ∧ DifferentiableAt ℝ (deriv (fun y ↦ u x₁ y)) x₂) ∧
    (∀ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ x₂ ∈ Set.Ioo (0 : ℝ) 1,
      -(deriv (deriv (fun x ↦ u x x₂)) x₁ + deriv (deriv (fun y ↦ u x₁ y)) x₂) +
        reactionNonlinearity (u x₁ x₂) θ = reactionDiffusionForcing x₁ x₂)

/-- Maximum-principle uniqueness of classical solutions to `IsReactionDiffusionSolution` on
`[0, 1]^2` when `0 ≤ θ 1`. -/
theorem unique_isReactionDiffusionSolution {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 ≤ θ 1)
    {u v : ℝ → ℝ → ℝ}
    (hu : IsReactionDiffusionSolution u θ) (hv : IsReactionDiffusionSolution v θ) :
    ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, u x₁ x₂ = v x₁ x₂ := by
  have hle : ∀ {a b : ℝ → ℝ → ℝ},
      IsReactionDiffusionSolution a θ → IsReactionDiffusionSolution b θ →
      ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, a x₁ x₂ ≤ b x₁ x₂ := by
    intro a b ha hb x₁ hx₁ x₂ hx₂
    rcases ha with ⟨ha_cont, ha0l, ha1l, ha0b, ha1b, ha_diff, ha_pde⟩
    rcases hb with ⟨hb_cont, hb0l, hb1l, hb0b, hb1b, hb_diff, hb_pde⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    let wε : ℝ × ℝ → ℝ := fun p ↦ a p.1 p.2 - b p.1 p.2 + ε * (p.1 ^ 2 + p.2 ^ 2)
    have hwε_cont : ContinuousOn wε K := (ha_cont.sub hb_cont).add
      ((continuous_fst.pow 2).add (continuous_snd.pow 2) |>.const_mul ε |>.continuousOn)
    obtain ⟨p, hpK, hpmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩ hwε_cont
    have hp_bound : wε p ≤ 2 * ε := by
      dsimp only [wε]
      have hp1_sq : p.1 ^ 2 ≤ 1 := by nlinarith [hpK.1.1, hpK.1.2]
      have hp2_sq : p.2 ^ 2 ≤ 1 := by nlinarith [hpK.2.1, hpK.2.2]
      by_cases hp1_0 : p.1 = 0
      · rw [hp1_0, ha0l p.2 hpK.2, hb0l p.2 hpK.2, sub_zero]; nlinarith [sq_nonneg p.1]
      · by_cases hp1_1 : p.1 = 1
        · rw [hp1_1, ha1l p.2 hpK.2, hb1l p.2 hpK.2, sub_zero]; nlinarith
        · by_cases hp2_0 : p.2 = 0
          · rw [hp2_0, ha0b p.1 hpK.1, hb0b p.1 hpK.1, sub_zero]; nlinarith [sq_nonneg p.2]
          · by_cases hp2_1 : p.2 = 1
            · rw [hp2_1, ha1b p.1 hpK.1, hb1b p.1 hpK.1, sub_zero]; nlinarith
            · have hp_int : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨⟨lt_of_le_of_ne hpK.1.1 (Ne.symm hp1_0), lt_of_le_of_ne hpK.1.2 hp1_1⟩,
                 ⟨lt_of_le_of_ne hpK.2.1 (Ne.symm hp2_0), lt_of_le_of_ne hpK.2.2 hp2_1⟩⟩
              have hmax_nhds : IsLocalMax wε p := hpmax.isLocalMax
                (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_int)
                  (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
              let fx : ℝ → ℝ := fun x ↦ a x p.2 - b x p.2 + ε * (x ^ 2 + p.2 ^ 2)
              let fy : ℝ → ℝ := fun y ↦ a p.1 y - b p.1 y + ε * (p.1 ^ 2 + y ^ 2)
              have hfx_diff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ fx x := fun x hx ↦
                ((ha_diff x hx p.2 hp_int.2).1.sub (hb_diff x hx p.2 hp_int.2).1).add
                  (((differentiableAt_pow 2).add_const (p.2 ^ 2)).const_mul ε)
              have hfy_diff : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ fy y := fun y hy ↦
                ((ha_diff p.1 hp_int.1 y hy).2.2.1.sub (hb_diff p.1 hp_int.1 y hy).2.2.1).add
                  (((differentiableAt_pow 2).const_add (p.1 ^ 2)).const_mul ε)
              have hfx'_has : HasDerivAt (deriv fx)
                  (deriv (deriv (fun z ↦ a z p.2)) p.1 -
                    deriv (deriv (fun z ↦ b z p.2)) p.1 + 2 * ε) p.1 := by
                have h3 : HasDerivAt (fun z : ℝ ↦ 2 * ε * z) (2 * ε) p.1 := by
                  simpa using (hasDerivAt_id p.1).const_mul (2 * ε)
                refine (((ha_diff p.1 hp_int.1 p.2 hp_int.2).2.1.hasDerivAt.sub
                  (hb_diff p.1 hp_int.1 p.2 hp_int.2).2.1.hasDerivAt).add h3).congr_of_eventuallyEq
                  (?_)
                filter_upwards [Ioo_mem_nhds hp_int.1.1 hp_int.1.2] with x hx
                have hq := (((hasDerivAt_pow 2 x).add_const (p.2 ^ 2)).const_mul ε).congr_deriv
                  (by ring : _ = 2 * ε * x)
                exact (((ha_diff x hx p.2 hp_int.2).1.hasDerivAt.sub
                  (hb_diff x hx p.2 hp_int.2).1.hasDerivAt).add hq).deriv
              have hfy'_has : HasDerivAt (deriv fy)
                  (deriv (deriv (fun z ↦ a p.1 z)) p.2 -
                    deriv (deriv (fun z ↦ b p.1 z)) p.2 + 2 * ε) p.2 := by
                have h3 : HasDerivAt (fun z : ℝ ↦ 2 * ε * z) (2 * ε) p.2 := by
                  simpa using (hasDerivAt_id p.2).const_mul (2 * ε)
                refine (((ha_diff p.1 hp_int.1 p.2 hp_int.2).2.2.2.hasDerivAt.sub
                  (hb_diff p.1 hp_int.1 p.2 hp_int.2).2.2.2.hasDerivAt).add
                  h3).congr_of_eventuallyEq (?_)
                filter_upwards [Ioo_mem_nhds hp_int.2.1 hp_int.2.2] with y hy
                have hq := (((hasDerivAt_pow 2 y).const_add (p.1 ^ 2)).const_mul ε).congr_deriv
                  (by ring : _ = 2 * ε * y)
                exact (((ha_diff p.1 hp_int.1 y hy).2.2.1.hasDerivAt.sub
                  (hb_diff p.1 hp_int.1 y hy).2.2.1.hasDerivAt).add hq).deriv
              have hxx : deriv (deriv fx) p.1 ≤ 0 := second_deriv_nonpos_of_isLocalMax hp_int.1
                ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hmax_nhds)
                hfx_diff hfx'_has.differentiableAt
              have hyy : deriv (deriv fy) p.2 ≤ 0 := second_deriv_nonpos_of_isLocalMax hp_int.2
                ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hmax_nhds)
                hfy_diff hfy'_has.differentiableAt
              rw [hfx'_has.deriv] at hxx; rw [hfy'_has.deriv] at hyy
              have hg_le : reactionNonlinearity (a p.1 p.2) θ -
                  reactionNonlinearity (b p.1 p.2) θ ≤ -4 * ε := by
                linarith [ha_pde p.1 hp_int.1 p.2 hp_int.2, hb_pde p.1 hp_int.1 p.2 hp_int.2]
              have hab : a p.1 p.2 ≤ b p.1 p.2 := by
                by_contra! hgt
                linarith [monotone_reactionNonlinearity_of_nonneg hθ hgt.le]
              nlinarith
    have hq_le : wε (x₁, x₂) ≤ wε p := hpmax ⟨hx₁, hx₂⟩
    have hsq_nonneg : 0 ≤ ε * (x₁ ^ 2 + x₂ ^ 2) := by positivity
    dsimp only [wε] at hp_bound hq_le
    have h2ε : 2 * ε = δ := by ring
    linarith
  exact fun x₁ hx₁ x₂ hx₂ ↦ le_antisymm (hle hu hv x₁ hx₁ x₂ hx₂) (hle hv hu x₁ hx₁ x₂ hx₂)

/-- Mesh width $h = 2^{-\ell - 2}$ of the finite-difference grid at discretization level `l`. -/
noncomputable def diffusionMeshWidth (l : ℕ) : ℝ := 2 ^ (-((l : ℤ) + 2))

/-- Definitional formula for `diffusionMeshWidth`. -/
theorem diffusionMeshWidth_def (l : ℕ) : diffusionMeshWidth l = 2 ^ (-((l : ℤ) + 2)) := by rfl

/-- Evaluation of `diffusionMeshWidth`. -/
@[simp, grind =]
theorem diffusionMeshWidth_apply (l : ℕ) : diffusionMeshWidth l = 2 ^ (-((l : ℤ) + 2)) := by rfl

/-- Positivity of the mesh width `diffusionMeshWidth l` at every level `l`. -/
theorem diffusionMeshWidth_pos (l : ℕ) : 0 < diffusionMeshWidth l := by
  rw [diffusionMeshWidth_def]; positivity

/-- Number of subintervals $N_\ell = 2^{\ell + 2}$ along each coordinate axis at level `l`. -/
def diffusionGridIntervals (l : ℕ) : ℕ := 2 ^ (l + 2)

/-- Definitional formula for `diffusionGridIntervals`. -/
theorem diffusionGridIntervals_def (l : ℕ) : diffusionGridIntervals l = 2 ^ (l + 2) := by rfl

/-- Evaluation of `diffusionGridIntervals`. -/
@[simp, grind =]
theorem diffusionGridIntervals_apply (l : ℕ) : diffusionGridIntervals l = 2 ^ (l + 2) := by rfl

/-- At every level `l`, there are at least `4` grid intervals per axis. -/
theorem four_le_diffusionGridIntervals (l : ℕ) : 4 ≤ diffusionGridIntervals l := by
  rw [diffusionGridIntervals_def, pow_add]
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  omega

/-- The product of `diffusionMeshWidth l` and `diffusionGridIntervals l` equals `1`. -/
theorem diffusionMeshWidth_mul_diffusionGridIntervals (l : ℕ) :
    diffusionMeshWidth l * (diffusionGridIntervals l : ℝ) = 1 := by
  rw [diffusionMeshWidth_def, diffusionGridIntervals_def]
  push_cast
  rw [← zpow_natCast (2 : ℝ) (l + 2), ← zpow_add₀ (by norm_num)]
  simp

/-- Zero-extended grid evaluation on `ℕ × ℕ` for an interior finite-difference vector
`U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ`. -/
def diffusionGridExtend (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (i j : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i < diffusionGridIntervals l then
    if hj : 1 ≤ j ∧ j < diffusionGridIntervals l then
      U ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
    else 0
  else 0

/-- Evaluation of `diffusionGridExtend` at an interior grid point `(p.val + 1, q.val + 1)`. -/
@[simp, grind =]
theorem diffusionGridExtend_interior (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (p q : Fin (diffusionGridIntervals l - 1)) :
    diffusionGridExtend l U (p.val + 1) (q.val + 1) = U p q := by
  have hN := four_le_diffusionGridIntervals l
  have hp : 1 ≤ p.val + 1 ∧ p.val + 1 < diffusionGridIntervals l := ⟨by omega, by omega⟩
  have hq : 1 ≤ q.val + 1 ∧ q.val + 1 < diffusionGridIntervals l := ⟨by omega, by omega⟩
  dsimp only [diffusionGridExtend]
  rw [dite_eq_left hp, dite_eq_left hq]
  rfl

/-- Evaluation of `diffusionGridExtend` on the left boundary `i = 0`. -/
@[simp, grind =]
theorem diffusionGridExtend_zero_left (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (j : ℕ) : diffusionGridExtend l U 0 j = 0 := by simp [diffusionGridExtend]

/-- Evaluation of `diffusionGridExtend` on the bottom boundary `j = 0`. -/
@[simp, grind =]
theorem diffusionGridExtend_zero_right (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (i : ℕ) : diffusionGridExtend l U i 0 = 0 := by simp [diffusionGridExtend]

/-- Evaluation of `diffusionGridExtend` on or beyond the right boundary
`diffusionGridIntervals l ≤ i`. -/
theorem diffusionGridExtend_eq_zero_of_le_left (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    {i : ℕ} (hi : diffusionGridIntervals l ≤ i) (j : ℕ) : diffusionGridExtend l U i j = 0 := by
  simp only [diffusionGridExtend]; split_ifs <;> first | omega | rfl

/-- Evaluation of `diffusionGridExtend` on or beyond the top boundary
`diffusionGridIntervals l ≤ j`. -/
theorem diffusionGridExtend_eq_zero_of_le_right (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (i : ℕ) {j : ℕ} (hj : diffusionGridIntervals l ≤ j) : diffusionGridExtend l U i j = 0 := by
  simp only [diffusionGridExtend]; split_ifs <;> first | omega | rfl

/-- Linearity of `diffusionGridExtend` under pointwise subtraction. -/
theorem diffusionGridExtend_sub (l : ℕ)
    (U V : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (i j : ℕ) : diffusionGridExtend l (fun p q ↦ U p q - V p q) i j =
      diffusionGridExtend l U i j - diffusionGridExtend l V i j := by
  simp only [diffusionGridExtend]; split_ifs <;> simp

/-- Standard 5-point finite-difference negative Laplacian at interior grid node `(p, q)` at level
`l` with homogeneous Dirichlet boundary conditions. -/
noncomputable def discreteNegLaplacian (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (p q : Fin (diffusionGridIntervals l - 1)) : ℝ :=
  (4 * diffusionGridExtend l U (p.val + 1) (q.val + 1) -
    diffusionGridExtend l U p.val (q.val + 1) -
    diffusionGridExtend l U (p.val + 2) (q.val + 1) -
    diffusionGridExtend l U (p.val + 1) q.val -
    diffusionGridExtend l U (p.val + 1) (q.val + 2)) / (diffusionMeshWidth l) ^ 2

/-- Definitional formula for `discreteNegLaplacian`. -/
theorem discreteNegLaplacian_def (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (p q : Fin (diffusionGridIntervals l - 1)) : discreteNegLaplacian l U p q =
      (4 * diffusionGridExtend l U (p.val + 1) (q.val + 1) -
        diffusionGridExtend l U p.val (q.val + 1) -
        diffusionGridExtend l U (p.val + 2) (q.val + 1) -
        diffusionGridExtend l U (p.val + 1) q.val -
        diffusionGridExtend l U (p.val + 1) (q.val + 2)) / (diffusionMeshWidth l) ^ 2 := by rfl

/-- Evaluation of `discreteNegLaplacian`. -/
@[simp, grind =]
theorem discreteNegLaplacian_apply (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (p q : Fin (diffusionGridIntervals l - 1)) : discreteNegLaplacian l U p q =
      (4 * diffusionGridExtend l U (p.val + 1) (q.val + 1) -
        diffusionGridExtend l U p.val (q.val + 1) -
        diffusionGridExtend l U (p.val + 2) (q.val + 1) -
        diffusionGridExtend l U (p.val + 1) q.val -
        diffusionGridExtend l U (p.val + 1) (q.val + 2)) / (diffusionMeshWidth l) ^ 2 := by rfl

/-- Linearity of `discreteNegLaplacian` under pointwise subtraction. -/
theorem discreteNegLaplacian_sub (l : ℕ)
    (U V : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (p q : Fin (diffusionGridIntervals l - 1)) :
    discreteNegLaplacian l (fun a b ↦ U a b - V a b) p q =
      discreteNegLaplacian l U p q - discreteNegLaplacian l V p q := by
  simp only [discreteNegLaplacian_def, diffusionGridExtend_sub]; ring

/-- Discrete summation-by-parts energy identity for the 5-point negative Laplacian with homogeneous
Dirichlet boundary conditions. -/
theorem sum_discreteNegLaplacian_mul_eq (l : ℕ)
    (W : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ) :
    (diffusionMeshWidth l) ^ 2 *
        ∑ p : Fin (diffusionGridIntervals l - 1), ∑ q : Fin (diffusionGridIntervals l - 1),
          W p q * discreteNegLaplacian l W p q =
      (∑ q : Fin (diffusionGridIntervals l - 1),
        ∑ k ∈ Finset.range (diffusionGridIntervals l),
          (diffusionGridExtend l W (k + 1) (q.val + 1) -
            diffusionGridExtend l W k (q.val + 1)) ^ 2) +
      (∑ p : Fin (diffusionGridIntervals l - 1),
        ∑ k ∈ Finset.range (diffusionGridIntervals l),
          (diffusionGridExtend l W (p.val + 1) (k + 1) -
            diffusionGridExtend l W (p.val + 1) k) ^ 2) := by
  have hN := four_le_diffusionGridIntervals l
  have hrange : Finset.range (diffusionGridIntervals l) =
      Finset.range ((diffusionGridIntervals l - 1) + 1) := by congr 1; omega
  have hh_ne : diffusionMeshWidth l ≠ 0 := (diffusionMeshWidth_pos l).ne'
  have hterm : ∀ p q : Fin (diffusionGridIntervals l - 1),
      (diffusionMeshWidth l) ^ 2 * (W p q * discreteNegLaplacian l W p q) =
        diffusionGridExtend l W (p.val + 1) (q.val + 1) *
          (2 * diffusionGridExtend l W (p.val + 1) (q.val + 1) -
            diffusionGridExtend l W p.val (q.val + 1) -
            diffusionGridExtend l W (p.val + 2) (q.val + 1)) +
        diffusionGridExtend l W (p.val + 1) (q.val + 1) *
          (2 * diffusionGridExtend l W (p.val + 1) (q.val + 1) -
            diffusionGridExtend l W (p.val + 1) q.val -
            diffusionGridExtend l W (p.val + 1) (q.val + 2)) := fun p q ↦ by
    rw [discreteNegLaplacian_def, diffusionGridExtend_interior]; field_simp [hh_ne]; ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ diffusionGridExtend l W (k + 1) (q.val + 1) *
      (2 * diffusionGridExtend l W (k + 1) (q.val + 1) - diffusionGridExtend l W k (q.val + 1) -
        diffusionGridExtend l W (k + 2) (q.val + 1))), hrange]
    exact sum_range_second_diff_mul (fun k ↦ diffusionGridExtend l W k (q.val + 1))
      (diffusionGridExtend_zero_left l W _)
      (diffusionGridExtend_eq_zero_of_le_left l W (by omega) _)
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ diffusionGridExtend l W (p.val + 1) (k + 1) *
      (2 * diffusionGridExtend l W (p.val + 1) (k + 1) - diffusionGridExtend l W (p.val + 1) k -
        diffusionGridExtend l W (p.val + 1) (k + 2))), hrange]
    exact sum_range_second_diff_mul (fun k ↦ diffusionGridExtend l W (p.val + 1) k)
      (diffusionGridExtend_zero_right l W _)
      (diffusionGridExtend_eq_zero_of_le_right l W _ (by omega))

/-- Discrete 5-point finite-difference nonlinear system for the reaction–diffusion PDE at level `l`.
-/
@[expose] def IsDiscreteReactionDiffusionSolution (l : ℕ) (θ : EuclideanSpace ℝ (Fin 2))
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ) : Prop :=
  ∀ p q : Fin (diffusionGridIntervals l - 1),
    discreteNegLaplacian l U p q + reactionNonlinearity (U p q) θ =
      reactionDiffusionForcing
        (((p.val : ℝ) + 1) * diffusionMeshWidth l)
        (((q.val : ℝ) + 1) * diffusionMeshWidth l)

/-- Uniqueness of solutions to the discrete finite-difference reaction–diffusion system at level `l`
whenever `0 ≤ θ 1`. -/
theorem unique_isDiscreteReactionDiffusionSolution {l : ℕ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 ≤ θ 1)
    {U V : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ}
    (hU : IsDiscreteReactionDiffusionSolution l θ U)
    (hV : IsDiscreteReactionDiffusionSolution l θ V) : U = V := by
  let W : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ :=
    fun p q ↦ U p q - V p q
  have hmono := monotone_reactionNonlinearity_of_nonneg hθ
  have hpoint : ∀ p q : Fin (diffusionGridIntervals l - 1),
      W p q * discreteNegLaplacian l W p q ≤ 0 := fun p q ↦ by
    have hdiff : discreteNegLaplacian l W p q =
        -(reactionNonlinearity (U p q) θ - reactionNonlinearity (V p q) θ) := by
      rw [discreteNegLaplacian_sub]; linarith [hU p q, hV p q]
    rw [hdiff, mul_neg, neg_nonpos]
    rcases le_total (U p q) (V p q) with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (sub_nonpos.mpr (hmono huv))
    · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (hmono hvu))
  have hsum_nonpos : (diffusionMeshWidth l) ^ 2 *
      ∑ p : Fin (diffusionGridIntervals l - 1), ∑ q : Fin (diffusionGridIntervals l - 1),
        W p q * discreteNegLaplacian l W p q ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (Finset.sum_nonpos fun p _ ↦ Finset.sum_nonpos fun q _ ↦ hpoint p q)
  rw [sum_discreteNegLaplacian_mul_eq] at hsum_nonpos
  have hx_nonneg : 0 ≤ ∑ q : Fin (diffusionGridIntervals l - 1),
      ∑ k ∈ Finset.range (diffusionGridIntervals l),
        (diffusionGridExtend l W (k + 1) (q.val + 1) -
          diffusionGridExtend l W k (q.val + 1)) ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hy_nonneg : 0 ≤ ∑ p : Fin (diffusionGridIntervals l - 1),
      ∑ k ∈ Finset.range (diffusionGridIntervals l),
        (diffusionGridExtend l W (p.val + 1) (k + 1) -
          diffusionGridExtend l W (p.val + 1) k) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hx_zero : ∑ q : Fin (diffusionGridIntervals l - 1),
      ∑ k ∈ Finset.range (diffusionGridIntervals l),
        (diffusionGridExtend l W (k + 1) (q.val + 1) -
          diffusionGridExtend l W k (q.val + 1)) ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
    at hx_zero
  ext p q
  have hq_zero := hx_zero q (Finset.mem_univ q)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)] at hq_zero
  have hstep : ∀ k ≤ diffusionGridIntervals l, diffusionGridExtend l W k (q.val + 1) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact diffusionGridExtend_zero_left l W (q.val + 1)
    | succ k ih =>
        intro hk
        have heq : diffusionGridExtend l W (k + 1) (q.val + 1) =
            diffusionGridExtend l W k (q.val + 1) :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp (hq_zero k (Finset.mem_range.mpr (by omega))))
        rw [heq, ih (by omega)]
  have hint := diffusionGridExtend_interior l W p q
  rw [hstep (p.val + 1) (by omega)] at hint
  exact sub_eq_zero.mp hint.symm

/-- Bilinear interpolation on `[0, 1]^2` of the zero-extended level-`l` grid function `U`. -/
noncomputable def diffusionBilinearInterp (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  let N := diffusionGridIntervals l
  let s₁ := x₁ * (N : ℝ)
  let s₂ := x₂ * (N : ℝ)
  let i₀ := min (Nat.floor s₁) (N - 1)
  let j₀ := min (Nat.floor s₂) (N - 1)
  let t₁ := s₁ - (i₀ : ℝ)
  let t₂ := s₂ - (j₀ : ℝ)
  (1 - t₁) * (1 - t₂) * diffusionGridExtend l U i₀ j₀ +
    t₁ * (1 - t₂) * diffusionGridExtend l U (i₀ + 1) j₀ +
    (1 - t₁) * t₂ * diffusionGridExtend l U i₀ (j₀ + 1) +
    t₁ * t₂ * diffusionGridExtend l U (i₀ + 1) (j₀ + 1)

/-- `diffusionBilinearInterp` reproduces `diffusionGridExtend` at every grid point
`(k * diffusionMeshWidth l, m * diffusionMeshWidth l)` with `k ≤ diffusionGridIntervals l` and
`m ≤ diffusionGridIntervals l`. -/
theorem diffusionBilinearInterp_gridPoint (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    {k m : ℕ} (hk : k ≤ diffusionGridIntervals l) (hm : m ≤ diffusionGridIntervals l) :
    diffusionBilinearInterp l U
      ((k : ℝ) * diffusionMeshWidth l) ((m : ℝ) * diffusionMeshWidth l) =
      diffusionGridExtend l U k m := by
  have hN := four_le_diffusionGridIntervals l
  have hprod := diffusionMeshWidth_mul_diffusionGridIntervals l
  have hs : ∀ c : ℕ, (c : ℝ) * diffusionMeshWidth l * (diffusionGridIntervals l : ℝ) = (c : ℝ) :=
    fun c ↦ by rw [mul_assoc, hprod, mul_one]
  have hlt_min : ∀ c < diffusionGridIntervals l,
      min (Nat.floor ((c : ℝ) * diffusionMeshWidth l * (diffusionGridIntervals l : ℝ)))
        (diffusionGridIntervals l - 1) = c := fun c hc ↦ by
    rw [hs c, Nat.floor_natCast]; exact Nat.min_eq_left (by omega)
  have heq_min :
      min (Nat.floor ((diffusionGridIntervals l : ℝ) * diffusionMeshWidth l *
        (diffusionGridIntervals l : ℝ))) (diffusionGridIntervals l - 1) =
      diffusionGridIntervals l - 1 := by
    rw [hs, Nat.floor_natCast]; exact Nat.min_eq_right (by omega)
  have hcast : ((diffusionGridIntervals l - 1 : ℕ) : ℝ) =
      (diffusionGridIntervals l : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsucc : (diffusionGridIntervals l - 1) + 1 = diffusionGridIntervals l := by omega
  dsimp only [diffusionBilinearInterp]
  rcases eq_or_lt_of_le hk with rfl | hk_lt <;> rcases eq_or_lt_of_le hm with rfl | hm_lt
  · rw [heq_min, hs, hcast, hsucc]
    simp only [sub_sub_cancel, sub_self, zero_mul, mul_zero, one_mul, zero_add,
      diffusionGridExtend_eq_zero_of_le_left l U le_rfl]
  · rw [heq_min, hlt_min m hm_lt, hs, hs m, hcast, hsucc]
    rw [diffusionGridExtend_eq_zero_of_le_left l U le_rfl m,
      diffusionGridExtend_eq_zero_of_le_left l U le_rfl (m + 1)]
    ring
  · rw [hlt_min k hk_lt, heq_min, hs k, hs, hcast, hsucc]
    rw [diffusionGridExtend_eq_zero_of_le_right l U k le_rfl,
      diffusionGridExtend_eq_zero_of_le_right l U (k + 1) le_rfl]
    ring
  · rw [hlt_min k hk_lt, hlt_min m hm_lt, hs k, hs m]
    ring

/-- 12-point observation map $G_\ell$ for the reaction–diffusion forward model, evaluating the
bilinear interpolant of the level-`l` finite-difference solution at
`(0.25 * (i + 1), 0.2 * (j + 1))` for `i : Fin 3`, `j : Fin 4`. -/
noncomputable def diffusionObservationMap (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ) :
    EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 fun k : Fin 12 ↦
    let ij : Fin 3 × Fin 4 := finProdFinEquiv.symm k
    diffusionBilinearInterp l U (0.25 * ((ij.1 : ℝ) + 1)) (0.2 * ((ij.2 : ℝ) + 1))

/-- Coordinate evaluation of `diffusionObservationMap` indexed by `i : Fin 3` and `j : Fin 4`. -/
@[simp]
theorem diffusionObservationMap_apply (l : ℕ)
    (U : Fin (diffusionGridIntervals l - 1) → Fin (diffusionGridIntervals l - 1) → ℝ)
    (i : Fin 3) (j : Fin 4) :
    diffusionObservationMap l U (finProdFinEquiv (i, j)) =
      diffusionBilinearInterp l U (0.25 * ((i : ℝ) + 1)) (0.2 * ((j : ℝ) + 1)) := by
  simp [diffusionObservationMap]

/-- Gaussian prior mean `[π / 2, 1.5]` for the reaction–diffusion Bayesian inverse problem. -/
noncomputable def diffusionPriorMean : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.pi / 2, 1.5]

/-- First coordinate of `diffusionPriorMean`. -/
@[simp] theorem diffusionPriorMean_zero : diffusionPriorMean 0 = Real.pi / 2 := by rfl

/-- Second coordinate of `diffusionPriorMean`. -/
@[simp] theorem diffusionPriorMean_one : diffusionPriorMean 1 = 1.5 := by rfl

/-- Gaussian prior diagonal covariance `Matrix.diagonal ![50, 0.5]` for the reaction–diffusion
Bayesian inverse problem. -/
def diffusionPriorCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![50, 0.5]

/-- Positive definiteness of `diffusionPriorCov`. -/
theorem diffusionPriorCov_posDef : diffusionPriorCov.PosDef := by
  rw [diffusionPriorCov]
  exact Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)

/-- True data-generating parameter `θ* = [-π / 4, 3]` for the reaction–diffusion experiment. -/
noncomputable def diffusionTrueParam : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.pi / 4, 3]

/-- First coordinate of `diffusionTrueParam`. -/
@[simp] theorem diffusionTrueParam_zero : diffusionTrueParam 0 = -Real.pi / 4 := by rfl

/-- Second coordinate of `diffusionTrueParam`. -/
@[simp] theorem diffusionTrueParam_one : diffusionTrueParam 1 = 3 := by rfl

/-- Radial Gaussian kernel $k(\theta, \theta') = \exp(-\|\theta - \theta'\|^2 / (2\sigma_k))$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianKernel {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖θ - θ'‖ ^ 2 / (2 * σk))

/-- Definitional formula for `gaussianKernel`. -/
theorem gaussianKernel_def {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σk θ θ' = Real.exp (-‖θ - θ'‖ ^ 2 / (2 * σk)) := by rfl

/-- Evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σk θ θ' = Real.exp (-‖θ - θ'‖ ^ 2 / (2 * σk)) := by rfl

/-- Strict positivity of `gaussianKernel`. -/
theorem gaussianKernel_pos {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernel σk θ θ' := Real.exp_pos _

/-- Symmetry of `gaussianKernel`. -/
theorem gaussianKernel_comm {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σk θ θ' = gaussianKernel σk θ' θ := by simp [norm_sub_rev]

/-- First-argument gradient
$\nabla_1 k(\theta, \theta') = -(k(\theta, \theta') / \sigma_k)(\theta - \theta')$
of `gaussianKernel`. -/
noncomputable def gaussianKernelGrad1 {d : ℕ} (σk : ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-gaussianKernel σk θ θ' / σk) • (θ - θ')

/-- Definitional formula for `gaussianKernelGrad1`. -/
theorem gaussianKernelGrad1_def {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gaussianKernelGrad1 σk θ θ' = (-gaussianKernel σk θ θ' / σk) • (θ - θ') := by rfl

/-- Evaluation of `gaussianKernelGrad1`. -/
@[simp, grind =]
theorem gaussianKernelGrad1_apply {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gaussianKernelGrad1 σk θ θ' = (-gaussianKernel σk θ θ' / σk) • (θ - θ') := by rfl

/-- Fréchet gradient of `θ ↦ gaussianKernel σk θ θ'` at `θ`. -/
theorem hasGradientAt_gaussianKernel {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun x ↦ gaussianKernel σk x θ') (gaussianKernelGrad1 σk θ θ') θ := by
  have hnorm : HasGradientAt (fun x ↦ ‖x - θ'‖ ^ 2) ((2 : ℝ) • (θ - θ')) θ :=
    TauCeti.hasGradientAt_norm_sq_sub θ' θ
  have hquad : HasGradientAt (fun x ↦ (-1 / (2 * σk)) * ‖x - θ'‖ ^ 2)
      ((-1 / (2 * σk)) • ((2 : ℝ) • (θ - θ'))) θ := by
    rw [hasGradientAt_iff_hasFDerivAt] at hnorm ⊢
    rw [map_smul]
    exact hnorm.const_mul (-1 / (2 * σk))
  have hexp : HasGradientAt (fun x ↦ Real.exp ((-1 / (2 * σk)) * ‖x - θ'‖ ^ 2))
      (Real.exp ((-1 / (2 * σk)) * ‖θ - θ'‖ ^ 2) •
        ((-1 / (2 * σk)) • ((2 : ℝ) • (θ - θ')))) θ :=
    (Real.hasDerivAt_exp _).comp_hasGradientAt hquad
  have hfun : (fun x ↦ gaussianKernel σk x θ') =
      fun x ↦ Real.exp ((-1 / (2 * σk)) * ‖x - θ'‖ ^ 2) := by
    ext x; rw [gaussianKernel_def]; congr 1; ring
  have hvec : Real.exp ((-1 / (2 * σk)) * ‖θ - θ'‖ ^ 2) •
      ((-1 / (2 * σk)) • ((2 : ℝ) • (θ - θ'))) = gaussianKernelGrad1 σk θ θ' := by
    have hexp_eq : (-1 / (2 * σk)) * ‖θ - θ'‖ ^ 2 = -‖θ - θ'‖ ^ 2 / (2 * σk) := by ring
    rw [gaussianKernelGrad1_def, gaussianKernel_def, hexp_eq, smul_smul, smul_smul]
    congr 1
    by_cases hσ : σk = 0
    · simp [hσ]
    · field_simp [hσ]
  rw [hfun, ← hvec]
  exact hexp

/-- Exact value of `gradient (fun x ↦ gaussianKernel σk x θ') θ`. -/
theorem gradient_gaussianKernel {d : ℕ} (σk : ℝ) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x ↦ gaussianKernel σk x θ') θ = gaussianKernelGrad1 σk θ θ' :=
  (hasGradientAt_gaussianKernel σk θ θ').gradient

end ReactionDiffusion

/-! ### Section 5.2 & Appendix E.3: Euler–Bernoulli cantilever beam and smooth stiffness -/

section EulerBernoulliBeam

/-- Classical solution predicate for the Euler–Bernoulli cantilever beam PDE
$\partial_x^2(E(x)\partial_x^2 u(x)) = f(x)$ on $(0, 1)$ with clamped left boundary
($u(0) = 0, u'(0) = 0$) and free right boundary ($u''(1) = 0, (E u'')'(1) = 0$). -/
@[expose] def IsEulerBernoulliSolution (E f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧ u 0 = 0 ∧ DifferentiableAt ℝ u 0 ∧ deriv u 0 = 0 ∧
    DifferentiableAt ℝ (deriv u) 1 ∧ deriv (deriv u) 1 = 0 ∧
    DifferentiableAt ℝ (fun x ↦ E x * deriv (deriv u) x) 1 ∧
    deriv (fun x ↦ E x * deriv (deriv u) x) 1 = 0 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun y ↦ E y * deriv (deriv u) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ E y * deriv (deriv u) y)) x) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (fun y ↦ E y * deriv (deriv u) y)) x = f x

/-- Uniqueness of classical solutions to the Euler–Bernoulli cantilever beam PDE on `[0, 1]`
when `E` is strictly positive and `C^1` on `[0, 1]` and the bending moments `E * uᵢ''` are `C^2`
on `[0, 1]`. -/
theorem unique_isEulerBernoulliSolution {E f u₁ u₂ : ℝ → ℝ}
    (hE_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < E x)
    (hE_smooth : ContDiffOn ℝ 1 E (Set.Icc 0 1))
    (hu₁ : IsEulerBernoulliSolution E f u₁) (hu₂ : IsEulerBernoulliSolution E f u₂)
    (hM₁ : ContDiffOn ℝ 2 (fun x ↦ E x * deriv (deriv u₁) x) (Set.Icc 0 1))
    (hM₂ : ContDiffOn ℝ 2 (fun x ↦ E x * deriv (deriv u₂) x) (Set.Icc 0 1)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ x = u₂ x := by
  rcases hu₁ with ⟨hu₁_c2, hu₁_0, hu₁_d0, hu₁_0', _, hu₁_1'', hu₁_dM1, hu₁_M1', _, hu₁_pde⟩
  rcases hu₂ with ⟨hu₂_c2, hu₂_0, hu₂_d0, hu₂_0', _, hu₂_1'', hu₂_dM1, hu₂_M1', _, hu₂_pde⟩
  let M₁ : ℝ → ℝ := fun x ↦ E x * deriv (deriv u₁) x
  let M₂ : ℝ → ℝ := fun x ↦ E x * deriv (deriv u₂) x
  let M : ℝ → ℝ := fun x ↦ M₁ x - M₂ x
  have hM_c2 : ContDiffOn ℝ 2 M (Set.Icc 0 1) := hM₁.sub hM₂
  have hM'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv M) x = 0 := fun x hx ↦ by
    have hsub : HasDerivAt (deriv M) (deriv (deriv M₁) x - deriv (deriv M₂) x) x := by
      refine ((differentiableAt_interior_Icc hM₁ hx).2.hasDerivAt.sub
        (differentiableAt_interior_Icc hM₂ hx).2.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact deriv_sub (differentiableAt_interior_Icc hM₁ hy).1
        (differentiableAt_interior_Icc hM₂ hy).1
    rw [hsub.deriv, hu₁_pde x hx, hu₂_pde x hx, sub_self]
  have hM'1_val : HasDerivAt M 0 1 := by
    have hsub := hu₁_dM1.hasDerivAt.sub hu₂_dM1.hasDerivAt
    rwa [hu₁_M1', hu₂_M1', sub_zero] at hsub
  have hM_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, M x = 0 :=
    eq_zero_on_Icc_of_second_deriv_eq_zero_right hM_c2.continuousOn
      (fun x hx ↦ (differentiableAt_interior_Icc hM_c2 hx).1)
      (fun x hx ↦ (differentiableAt_interior_Icc hM_c2 hx).2)
      hM'' (by simp [M, M₁, M₂, hu₁_1'', hu₂_1'']) hM'1_val
  let w : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  have hw_c2 : ContDiffOn ℝ 2 w (Set.Icc 0 1) := hu₁_c2.sub hu₂_c2
  have hinvEM_cont : ContinuousOn (fun x ↦ (E x)⁻¹ * M x) (Set.Icc 0 1) :=
    (hE_smooth.continuousOn.inv₀ fun x hx ↦ (hE_pos x hx).ne').mul hM_c2.continuousOn
  have hinvEM_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, (E x)⁻¹ * M x = 0 :=
    Set.EqOn.of_subset_closure (fun x hx ↦ by rw [hM_zero x (Ioo_subset_Icc_self hx), mul_zero])
      hinvEM_cont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hw'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) x = 0 := fun x hx ↦ by
    have hsub : HasDerivAt (deriv w) (deriv (deriv u₁) x - deriv (deriv u₂) x) x := by
      refine ((differentiableAt_interior_Icc hu₁_c2 hx).2.hasDerivAt.sub
        (differentiableAt_interior_Icc hu₂_c2 hx).2.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact deriv_sub (differentiableAt_interior_Icc hu₁_c2 hy).1
        (differentiableAt_interior_Icc hu₂_c2 hy).1
    have hE_ne : E x ≠ 0 := (hE_pos x (Ioo_subset_Icc_self hx)).ne'
    have hdiff_eq : deriv (deriv u₁) x - deriv (deriv u₂) x = (E x)⁻¹ * M x := by
      dsimp only [M, M₁, M₂]; field_simp [hE_ne]
    rw [hsub.deriv, hdiff_eq, hinvEM_zero x (Ioo_subset_Icc_self hx)]
  have hw'0_val : HasDerivAt w 0 0 := by
    have hsub := hu₁_d0.hasDerivAt.sub hu₂_d0.hasDerivAt
    rwa [hu₁_0', hu₂_0', sub_zero] at hsub
  have hw_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = 0 :=
    eq_zero_on_Icc_of_second_deriv_eq_zero_left hw_c2.continuousOn
      (fun x hx ↦ (differentiableAt_interior_Icc hw_c2 hx).1)
      (fun x hx ↦ (differentiableAt_interior_Icc hw_c2 hx).2)
      hw'' (by simp [w, hu₁_0, hu₂_0]) hw'0_val
  exact fun x hx ↦ sub_eq_zero.mp (hw_zero x hx)

/-- Benchmark analytical solution $u(x) = x^4 - 4x^3 + 6x^2$ to the cantilever Euler–Bernoulli
equation with unit stiffness $E(x) = 1$ and uniform load $f(x) = 24$. -/
theorem isEulerBernoulliSolution_uniformLoad :
    IsEulerBernoulliSolution (fun _ ↦ 1) (fun _ ↦ 24) (fun x ↦ x ^ 4 - 4 * x ^ 3 + 6 * x ^ 2) := by
  let u : ℝ → ℝ := fun x ↦ x ^ 4 - 4 * x ^ 3 + 6 * x ^ 2
  have hu_c : ContDiff ℝ ⊤ u :=
    ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 3))).add
      (contDiff_const.mul (contDiff_id.pow 2))
  have h1 : ∀ x : ℝ, HasDerivAt u (4 * x ^ 3 - 12 * x ^ 2 + 12 * x) x := fun x ↦
    (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 4)).add
      ((hasDerivAt_pow 2 x).const_mul 6)).congr_deriv (by simp; ring)
  have hderiv1 : deriv u = fun x ↦ 4 * x ^ 3 - 12 * x ^ 2 + 12 * x := funext fun x ↦ (h1 x).deriv
  have h2 : ∀ x : ℝ, HasDerivAt (deriv u) (12 * x ^ 2 - 24 * x + 12) x := fun x ↦ by
    rw [hderiv1]
    exact ((((hasDerivAt_pow 3 x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 12)).add
      ((hasDerivAt_id x).const_mul 12)).congr_deriv (by simp; ring)
  have hderiv2 : deriv (deriv u) = fun x ↦ 12 * x ^ 2 - 24 * x + 12 := funext fun x ↦ (h2 x).deriv
  have h3 : ∀ x : ℝ, HasDerivAt (fun y ↦ 1 * deriv (deriv u) y) (24 * x - 24) x := fun x ↦ by
    simp only [one_mul, hderiv2]
    exact ((((hasDerivAt_pow 2 x).const_mul 12).sub ((hasDerivAt_id x).const_mul 24)).add_const
      12).congr_deriv (by simp; ring)
  have hderiv3 : deriv (fun y ↦ 1 * deriv (deriv u) y) = fun x ↦ 24 * x - 24 :=
    funext fun x ↦ (h3 x).deriv
  have h4 : ∀ x : ℝ, HasDerivAt (deriv (fun y ↦ 1 * deriv (deriv u) y)) 24 x := fun x ↦ by
    rw [hderiv3]
    exact (((hasDerivAt_id x).const_mul 24).sub_const 24).congr_deriv (by simp)
  refine ⟨hu_c.contDiffOn.of_le le_top, by norm_num [u], (h1 0).differentiableAt,
    by rw [(h1 0).deriv]; norm_num, (h2 1).differentiableAt, by rw [(h2 1).deriv]; norm_num,
    (h3 1).differentiableAt, by rw [(h3 1).deriv]; norm_num,
    fun x _ ↦ ⟨(h3 x).differentiableAt, (h4 x).differentiableAt⟩, fun x _ ↦ (h4 x).deriv⟩

/-- Smooth sigmoid transition function $I_\tau(x, \alpha) = (1 + \exp(-(x - \alpha) / \tau))^{-1}$
with transition width parameter `τ`. -/
noncomputable def beamTransitionWithScale (τ x α : ℝ) : ℝ := (1 + Real.exp (-(x - α) / τ))⁻¹

/-- Definitional formula for `beamTransitionWithScale`. -/
theorem beamTransitionWithScale_def (τ x α : ℝ) :
    beamTransitionWithScale τ x α = (1 + Real.exp (-(x - α) / τ))⁻¹ := by rfl

/-- Evaluation of `beamTransitionWithScale`. -/
@[simp, grind =]
theorem beamTransitionWithScale_apply (τ x α : ℝ) :
    beamTransitionWithScale τ x α = (1 + Real.exp (-(x - α) / τ))⁻¹ := by rfl

/-- Canonical smooth transition function $I(x, \alpha) = (1 + \exp(-(x - \alpha) / 0.005))^{-1}$
from Appendix E.3. -/
noncomputable def beamTransition (x α : ℝ) : ℝ := beamTransitionWithScale 0.005 x α

/-- Definitional formula for `beamTransition`. -/
theorem beamTransition_def (x α : ℝ) :
    beamTransition x α = beamTransitionWithScale 0.005 x α := by rfl

/-- Evaluation of `beamTransition`. -/
@[simp, grind =]
theorem beamTransition_apply (x α : ℝ) :
    beamTransition x α = beamTransitionWithScale 0.005 x α := by rfl

/-- Strict positivity of `beamTransitionWithScale τ x α`. -/
theorem beamTransitionWithScale_pos (τ x α : ℝ) : 0 < beamTransitionWithScale τ x α := by
  rw [beamTransitionWithScale_def]; positivity

/-- Upper bound `beamTransitionWithScale τ x α < 1`. -/
theorem beamTransitionWithScale_lt_one (τ x α : ℝ) : beamTransitionWithScale τ x α < 1 := by
  rw [beamTransitionWithScale_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-(x - α) / τ)])

/-- Asymptotic limit `beamTransitionWithScale τ x α → 0` as `x → -∞` for `0 < τ`. -/
theorem tendsto_beamTransitionWithScale_atBot :
    ∀ {τ : ℝ}, 0 < τ → ∀ α : ℝ,
      Filter.Tendsto (fun x ↦ beamTransitionWithScale τ x α) Filter.atBot (𝓝 0) := by
  intro τ hτ α
  have hsub : Tendsto (fun x : ℝ ↦ x - α) atBot atBot :=
    tendsto_atBot_atBot.mpr fun b ↦ ⟨b + α, fun x hx ↦ by linarith⟩
  have h1 : Tendsto (fun x : ℝ ↦ -(x - α) / τ) atBot atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_neg_atBot_atTop.comp hsub).const_mul_atTop (inv_pos.mpr hτ)
  have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(x - α) / τ)) atBot atTop :=
    tendsto_const_nhds.add_atTop (tendsto_exp_atTop.comp h1)
  exact tendsto_inv_atTop_zero.comp h2

/-- Asymptotic limit `beamTransitionWithScale τ x α → 1` as `x → +∞` for `0 < τ`. -/
theorem tendsto_beamTransitionWithScale_atTop :
    ∀ {τ : ℝ}, 0 < τ → ∀ α : ℝ,
      Filter.Tendsto (fun x ↦ beamTransitionWithScale τ x α) Filter.atTop (𝓝 1) := by
  intro τ hτ α
  have hsub : Tendsto (fun x : ℝ ↦ x - α) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + α, fun x hx ↦ by linarith⟩
  have h1 : Tendsto (fun x : ℝ ↦ -(x - α) / τ) atTop atBot := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_neg_atTop_atBot.comp hsub).const_mul_atBot (inv_pos.mpr hτ)
  have h2 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(x - α) / τ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_exp_atBot.comp h1)
  simpa [beamTransitionWithScale_def] using h2.inv₀ (by norm_num)

/-- Smoothness (`ContDiff ℝ ⊤`) of `x ↦ beamTransitionWithScale τ x α` for `τ ≠ 0`. -/
theorem contDiff_beamTransitionWithScale {τ : ℝ} (hτ : τ ≠ 0) (α : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ beamTransitionWithScale τ x α) := by
  have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + Real.exp (-(x - α) / τ)) :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).neg).div contDiff_const fun _ ↦ hτ).exp
  exact hden.inv fun x ↦ by positivity

/-- Smoothness (`ContDiff ℝ ⊤`) of `x ↦ beamTransition x α`. -/
theorem contDiff_beamTransition (α : ℝ) : ContDiff ℝ ⊤ (fun x ↦ beamTransition x α) :=
  contDiff_beamTransitionWithScale (by norm_num) α

/-- Equidistant knot location $\alpha_i = i / d \in [0, 1]$ for `d` beam segments. -/
noncomputable def beamKnot (d : ℕ) (i : ℕ) : ℝ := (i : ℝ) / (d : ℝ)

/-- Definitional formula for `beamKnot`. -/
theorem beamKnot_def (d : ℕ) (i : ℕ) : beamKnot d i = (i : ℝ) / (d : ℝ) := by rfl

/-- Evaluation of `beamKnot`. -/
@[simp, grind =]
theorem beamKnot_apply (d : ℕ) (i : ℕ) : beamKnot d i = (i : ℝ) / (d : ℝ) := by rfl

/-- Repaired smooth affine stiffness recursion $\hat{E}_k(x; \theta)$ with transition width `τ`:
starts at `θ 0` (when `0 < d`) and smoothly blends across each knot `beamKnot d k` via convex
combinations `(1 - I_τ(x, α_k)) * E_k(x) + I_τ(x, α_k) * θ k`. -/
noncomputable def smoothedBeamStiffnessWithScale (τ : ℝ) {d : ℕ}
    (θ : Fin d → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => if h : 0 < d then θ ⟨0, h⟩ else 1
  | k + 1, x =>
      if hk : k < d then
        let w := beamTransitionWithScale τ x (beamKnot d k)
        (1 - w) * smoothedBeamStiffnessWithScale τ θ k x + w * θ ⟨k, hk⟩
      else
        smoothedBeamStiffnessWithScale τ θ k x

/-- Base case `k = 0` of `smoothedBeamStiffnessWithScale`. -/
@[simp, grind =]
theorem smoothedBeamStiffnessWithScale_zero (τ : ℝ) {d : ℕ} (θ : Fin d → ℝ) (x : ℝ) :
    smoothedBeamStiffnessWithScale τ θ 0 x = if h : 0 < d then θ ⟨0, h⟩ else 1 := by rfl

/-- Recursive step `k + 1` of `smoothedBeamStiffnessWithScale`. -/
@[simp, grind =]
theorem smoothedBeamStiffnessWithScale_succ (τ : ℝ) {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (x : ℝ) :
    smoothedBeamStiffnessWithScale τ θ (k + 1) x =
      if hk : k < d then
        let w := beamTransitionWithScale τ x (beamKnot d k)
        (1 - w) * smoothedBeamStiffnessWithScale τ θ k x + w * θ ⟨k, hk⟩
      else
        smoothedBeamStiffnessWithScale τ θ k x := by rfl

/-- Canonical smooth piecewise-constant beam stiffness approximation $\hat{E}_k(x; \theta)$ with
transition scale `τ = 0.005`. -/
noncomputable def smoothedBeamStiffness {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  smoothedBeamStiffnessWithScale 0.005 θ k x

/-- Definitional formula for `smoothedBeamStiffness`. -/
theorem smoothedBeamStiffness_def {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (x : ℝ) :
    smoothedBeamStiffness θ k x = smoothedBeamStiffnessWithScale 0.005 θ k x := by rfl

/-- Evaluation of `smoothedBeamStiffness`. -/
@[simp, grind =]
theorem smoothedBeamStiffness_apply {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (x : ℝ) :
    smoothedBeamStiffness θ k x = smoothedBeamStiffnessWithScale 0.005 θ k x := by rfl

/-- Literal un-repaired multiplicative stiffness recursion from Appendix E.3, which multiplies by
`1 - beamTransitionWithScale τ x (beamKnot d k)` at each step without the convex-combination term
`+ beamTransitionWithScale τ x (beamKnot d k) * θ k`. -/
noncomputable def rawMultiplicativeBeamStiffness (τ : ℝ) {d : ℕ}
    (θ : Fin d → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => if h : 0 < d then θ ⟨0, h⟩ else 1
  | k + 1, x =>
      if _hk : k < d then
        (1 - beamTransitionWithScale τ x (beamKnot d k)) *
          rawMultiplicativeBeamStiffness τ θ k x
      else
        rawMultiplicativeBeamStiffness τ θ k x

/-- Base case `k = 0` of `rawMultiplicativeBeamStiffness`. -/
@[simp, grind =]
theorem rawMultiplicativeBeamStiffness_zero (τ : ℝ) {d : ℕ} (θ : Fin d → ℝ) (x : ℝ) :
    rawMultiplicativeBeamStiffness τ θ 0 x = if h : 0 < d then θ ⟨0, h⟩ else 1 := by rfl

/-- Recursive step `k + 1` of `rawMultiplicativeBeamStiffness`. -/
@[simp, grind =]
theorem rawMultiplicativeBeamStiffness_succ (τ : ℝ) {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (x : ℝ) :
    rawMultiplicativeBeamStiffness τ θ (k + 1) x =
      if _hk : k < d then
        (1 - beamTransitionWithScale τ x (beamKnot d k)) *
          rawMultiplicativeBeamStiffness τ θ k x
      else
        rawMultiplicativeBeamStiffness τ θ k x := by rfl

/-- Strict positivity of `smoothedBeamStiffnessWithScale τ θ k x` whenever all segment stiffnesses
`θ i` are strictly positive. -/
theorem smoothedBeamStiffnessWithScale_pos (τ : ℝ) {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ i, 0 < θ i) (k : ℕ) (x : ℝ) : 0 < smoothedBeamStiffnessWithScale τ θ k x := by
  induction k with
  | zero =>
      rw [smoothedBeamStiffnessWithScale_zero]
      split_ifs with hd
      · exact hθ ⟨0, hd⟩
      · exact zero_lt_one
  | succ k ih =>
      rw [smoothedBeamStiffnessWithScale_succ]
      split_ifs with hk
      · exact add_pos
          (mul_pos (sub_pos.mpr (beamTransitionWithScale_lt_one τ x (beamKnot d k))) ih)
          (mul_pos (beamTransitionWithScale_pos τ x (beamKnot d k)) (hθ ⟨k, hk⟩))
      · exact ih

/-- Strict positivity of `smoothedBeamStiffness θ k x` whenever `∀ i, 0 < θ i`. -/
theorem smoothedBeamStiffness_pos {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ i, 0 < θ i) (k : ℕ) (x : ℝ) : 0 < smoothedBeamStiffness θ k x :=
  smoothedBeamStiffnessWithScale_pos 0.005 hθ k x

/-- Smoothness (`ContDiff ℝ ⊤`) of `smoothedBeamStiffnessWithScale τ θ k` for `τ ≠ 0`. -/
theorem contDiff_smoothedBeamStiffnessWithScale {τ : ℝ} (hτ : τ ≠ 0)
    {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) : ContDiff ℝ ⊤ (smoothedBeamStiffnessWithScale τ θ k) := by
  induction k with
  | zero =>
      exact (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ if h : 0 < d then θ ⟨0, h⟩ else 1))
  | succ k ih =>
      have hfun : smoothedBeamStiffnessWithScale τ θ (k + 1) =
          fun x ↦ if hk : k < d then
            (1 - beamTransitionWithScale τ x (beamKnot d k)) *
              smoothedBeamStiffnessWithScale τ θ k x +
              beamTransitionWithScale τ x (beamKnot d k) * θ ⟨k, hk⟩
          else
            smoothedBeamStiffnessWithScale τ θ k x := by
        ext x; exact smoothedBeamStiffnessWithScale_succ τ θ k x
      rw [hfun]
      split_ifs with hk
      · exact ((contDiff_const.sub (contDiff_beamTransitionWithScale hτ (beamKnot d k))).mul ih).add
          ((contDiff_beamTransitionWithScale hτ (beamKnot d k)).mul contDiff_const)
      · exact ih

/-- Smoothness (`ContDiff ℝ ⊤`) of `smoothedBeamStiffness θ k`. -/
theorem contDiff_smoothedBeamStiffness {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) :
    ContDiff ℝ ⊤ (smoothedBeamStiffness θ k) :=
  contDiff_smoothedBeamStiffnessWithScale (by norm_num) θ k

private lemma tendsto_beamRec_atTop {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (f : ℕ → ℝ → ℝ) (c : Fin (m + 1) → ℝ)
    (hf0 : ∃ L₀ : ℝ, Tendsto (f 0) atTop (𝓝 L₀))
    (hf_succ : ∀ k x, f (k + 1) x =
      if hk : k < m + 1 then
        (1 - beamTransitionWithScale τ x (beamKnot (m + 1) k)) * f k x +
          beamTransitionWithScale τ x (beamKnot (m + 1) k) * c ⟨k, hk⟩
      else f k x) :
    Tendsto (f (m + 1)) atTop (𝓝 (c ⟨m, Nat.lt_succ_self m⟩)) := by
  have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hex : ∀ k : ℕ, ∃ L : ℝ, Tendsto (f k) atTop (𝓝 L) := by
    intro k
    induction k with
    | zero => exact hf0
    | succ k ih =>
        obtain ⟨L, hL⟩ := ih
        by_cases hk : k < m + 1
        · refine ⟨c ⟨k, hk⟩, ?_⟩
          have hw := tendsto_beamTransitionWithScale_atTop hτ (beamKnot (m + 1) k)
          have hck : Tendsto (fun _ : ℝ ↦ c ⟨k, hk⟩) atTop (𝓝 (c ⟨k, hk⟩)) := tendsto_const_nhds
          have hlim := ((hone.sub hw).mul hL).add (hw.mul hck)
          rw [show (1 - 1) * L + 1 * c ⟨k, hk⟩ = c ⟨k, hk⟩ by ring] at hlim
          exact hlim.congr' (Eventually.of_forall fun x ↦ by rw [hf_succ]; split_ifs; rfl)
        · exact ⟨L, hL.congr' (Eventually.of_forall fun x ↦ by rw [hf_succ]; split_ifs; rfl)⟩
  obtain ⟨L, hL⟩ := hex m
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hw := tendsto_beamTransitionWithScale_atTop hτ (beamKnot (m + 1) m)
  have hcm : Tendsto (fun _ : ℝ ↦ c ⟨m, hm⟩) atTop (𝓝 (c ⟨m, hm⟩)) := tendsto_const_nhds
  have hlim := ((hone.sub hw).mul hL).add (hw.mul hcm)
  rw [show (1 - 1) * L + 1 * c ⟨m, hm⟩ = c ⟨m, hm⟩ by ring] at hlim
  exact hlim.congr' (Eventually.of_forall fun x ↦ by rw [hf_succ]; split_ifs; rfl)

/-- As `x → +∞`, the repaired stiffness `smoothedBeamStiffnessWithScale τ θ d` converges to the
final segment stiffness `θ ⟨d - 1, _⟩` for `0 < d` and `0 < τ`. -/
theorem tendsto_smoothedBeamStiffnessWithScale_atTop {τ : ℝ} (hτ : 0 < τ)
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ) :
    Filter.Tendsto (smoothedBeamStiffnessWithScale τ θ d) Filter.atTop
      (𝓝 (θ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩)) := by
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  subst hm_eq
  exact tendsto_beamRec_atTop hτ (smoothedBeamStiffnessWithScale τ θ) θ
    ⟨_, tendsto_const_nhds⟩ (fun k x ↦ smoothedBeamStiffnessWithScale_succ τ θ k x)

/-- As `x → +∞`, the un-repaired multiplicative recursion `rawMultiplicativeBeamStiffness τ θ d`
converges to `0` for `0 < d` and `0 < τ`. -/
theorem tendsto_rawMultiplicativeBeamStiffness_atTop {τ : ℝ} (hτ : 0 < τ)
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ) :
    Filter.Tendsto (rawMultiplicativeBeamStiffness τ θ d) Filter.atTop (𝓝 0) := by
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  subst hm_eq
  exact tendsto_beamRec_atTop hτ (rawMultiplicativeBeamStiffness τ θ) (fun _ ↦ 0)
    ⟨_, tendsto_const_nhds⟩ fun k x ↦ by
      rw [rawMultiplicativeBeamStiffness_succ]; split_ifs <;> simp

/-- 41-point equidistant observation operator for the Euler–Bernoulli beam deflection `u`,
evaluating `u` at `x_j = (j : ℝ) / 40` for `j : Fin 41`. -/
noncomputable def beamObservationMap (u : ℝ → ℝ) : EuclideanSpace ℝ (Fin 41) :=
  WithLp.toLp 2 fun j : Fin 41 ↦ u ((j : ℝ) / 40)

/-- Coordinate evaluation of `beamObservationMap`. -/
@[simp]
theorem beamObservationMap_apply (u : ℝ → ℝ) (j : Fin 41) :
    beamObservationMap u j = u ((j : ℝ) / 40) := by simp [beamObservationMap]

/-- Prior / initial particle mean `(1, ..., 1) ∈ ℝ^d` for the Euler–Bernoulli beam experiment. -/
noncomputable def beamPriorMean (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ 1

/-- Coordinate evaluation of `beamPriorMean`. -/
@[simp]
theorem beamPriorMean_apply (d : ℕ) (i : Fin d) :
    beamPriorMean d i = 1 := by simp [beamPriorMean]

/-- Prior / initial particle diagonal covariance `(4e-4 : ℝ) • 1` on `ℝ^d` for the
Euler–Bernoulli beam experiment. -/
noncomputable def beamPriorCov (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (4e-4 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional formula for `beamPriorCov`. -/
theorem beamPriorCov_def (d : ℕ) :
    beamPriorCov d = (4e-4 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Positive definiteness of `beamPriorCov d` for every dimension `d : ℕ`. -/
theorem beamPriorCov_posDef (d : ℕ) : (beamPriorCov d).PosDef := by
  rw [beamPriorCov_def]
  exact Matrix.PosDef.one.smul (by norm_num)

end EulerBernoulliBeam

end Papers.arxiv_2104_01945

end
