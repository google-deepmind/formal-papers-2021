module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, "An inexact restoration-nonsmooth algorithm
with variable accuracy for stochastic nonsmooth convex optimization problems in machine learning
and stochastic linear complementarity problems", arXiv:2103.13651 (v6),
https://arxiv.org/abs/2103.13651. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.EmpiricalProcess.ConvexUniformLaw
public import Papers.arxiv_2103_13651.Algorithm

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Basic

/-!
# Almost-Sure and Pathwise Convergence of IR-NS

Formalizes Lemma 3.1, Assumptions A4–A5, Shapiro's ULLN bridge (eq. (3.2)), and Theorems 3.1–3.3
from Section 3 of Krejic, Krklec Jerinkic, and Ostojic (`arXiv:2103.13651v6`).

## Main declarations

* `Papers.arxiv_2103_13651.add_abs_sub_le_sublevelError`,
  `Papers.arxiv_2103_13651.abs_sub_fIter_le_sublevelError`,
  `Papers.arxiv_2103_13651.sublevelError_nonneg_of_isIRNSTrajectory`,
  `Papers.arxiv_2103_13651.isCompact_sublevel_of_convexOn_isBounded`.
* `Papers.arxiv_2103_13651.iterates_mem_sublevel_of_unbiased`,
  `Papers.arxiv_2103_13651.ae_forall_iterates_mem_sublevel_of_unbiased`,
  `Papers.arxiv_2103_13651.ae_iterates_mem_sublevel_of_unbiased_of_prob`,
  `Papers.arxiv_2103_13651.ae_iterates_mem_sublevel_of_unbiased_of_F_le` (`Lemma 3.1`).
* `Papers.arxiv_2103_13651.ae_tendsto_sublevelError_of_convex_dominated` (`Assumptions A4–A5`).
* `Papers.arxiv_2103_13651.objective_descent_with_error`,
  `Papers.arxiv_2103_13651.isMinOn_of_cluster_subgrad_tendsto`.
* `Papers.arxiv_2103_13651.exists_cluster_point_isMinOn`,
  `Papers.arxiv_2103_13651.ae_exists_cluster_point_isMinOn`,
  `Papers.arxiv_2103_13651.ae_exists_cluster_point_isMinOn_of_assumptions`,
  `Papers.arxiv_2103_13651.ae_exists_cluster_point_isMinOn_cumulative` (`Theorem 3.1`).
* `Papers.arxiv_2103_13651.strictlyStrongCluster_isMinOn`,
  `Papers.arxiv_2103_13651.ae_strictlyStrongCluster_isMinOn`,
  `Papers.arxiv_2103_13651.ae_strictlyStrongCluster_isMinOn_of_assumptions`,
  `Papers.arxiv_2103_13651.ae_strictlyStrongCluster_isMinOn_cumulative` (`Theorem 3.2`).
* `Papers.arxiv_2103_13651.exists_cluster_point_isMinOn_of_summable`,
  `Papers.arxiv_2103_13651.ae_exists_cluster_point_isMinOn_of_summable`,
  `Papers.arxiv_2103_13651.ae_exists_cluster_point_isMinOn_of_summable_of_assumptions`
  (`Theorem 3.3`).
-/

public section

open Filter MeasureTheory Optimization Set Topology
open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2103_13651

section SublevelErrorAndCompactness

private lemma bddAbove_sublevelError_set {E : Type*} [TopologicalSpace E] {f g h : E → ℝ}
    {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    (hf : ContinuousOn f Dtilde) (hg : ContinuousOn g Dtilde) (hh : ContinuousOn h Dtilde) :
    BddAbove {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde, |f x - g x| + |f y - h y| = r} := by
  have hcont : ContinuousOn (fun p : E × E ↦ |f p.1 - g p.1| + |f p.2 - h p.2|)
      (Dtilde ×ˢ Dtilde) :=
    (continuous_abs.comp_continuousOn
      ((hf.comp continuousOn_fst (fun (p : E × E) (hp : p ∈ Dtilde ×ˢ Dtilde) ↦ hp.1)).sub
        (hg.comp continuousOn_fst (fun (p : E × E) (hp : p ∈ Dtilde ×ˢ Dtilde) ↦ hp.1)))).add
      (continuous_abs.comp_continuousOn
        ((hf.comp continuousOn_snd (fun (p : E × E) (hp : p ∈ Dtilde ×ˢ Dtilde) ↦ hp.2)).sub
          (hh.comp continuousOn_snd (fun (p : E × E) (hp : p ∈ Dtilde ×ˢ Dtilde) ↦ hp.2))))
  have himg : {r : ℝ | ∃ x ∈ Dtilde, ∃ y ∈ Dtilde, |f x - g x| + |f y - h y| = r} =
      (fun p : E × E ↦ |f p.1 - g p.1| + |f p.2 - h p.2|) '' (Dtilde ×ˢ Dtilde) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hxy⟩,
      fun ⟨x, y, ⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩⟩
  rw [himg]
  exact ((hDtilde.prod hDtilde).image_of_continuousOn hcont).bddAbove

private lemma IsIRNSTrajectory.continuous_f {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) : Continuous f :=
  continuousOn_univ.1 (hrun.convex_f.continuousOn isOpen_univ)

private lemma IsIRNSTrajectory.continuous_fIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) (k : ℕ) : Continuous (run.fIter k) :=
  continuousOn_univ.1 ((hrun.convex_fIter k).continuousOn isOpen_univ)

private lemma IsIRNSTrajectory.continuous_fTilde {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) (k : ℕ) : Continuous (run.fTilde k) :=
  continuousOn_univ.1 ((hrun.convex_fTilde k).continuousOn isOpen_univ)

/-- Pointwise domination by `Papers.arxiv_2103_13651.sublevelError` whenever `f`, `fIter (k+1)`,
and `fTilde k` are continuous on compact `Dtilde` and `x, y ∈ Dtilde`. -/
theorem add_abs_sub_le_sublevelError {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    {fIter fTilde : ℕ → E → ℝ} {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    (hf : ContinuousOn f Dtilde) {k : ℕ} (hfi : ContinuousOn (fIter (k + 1)) Dtilde)
    (hft : ContinuousOn (fTilde k) Dtilde) {x y : E} (hx : x ∈ Dtilde) (hy : y ∈ Dtilde) :
    |f x - fIter (k + 1) x| + |f y - fTilde k y| ≤ sublevelError f fIter fTilde Dtilde k := by
  rw [sublevelError_apply]
  exact le_csSup (bddAbove_sublevelError_set hDtilde hf hfi hft) ⟨x, hx, y, hy, rfl⟩

/-- `|f x - fIter (k + 1) x| ≤ Papers.arxiv_2103_13651.sublevelError` for any `x ∈ Dtilde`. -/
theorem abs_sub_fIter_le_sublevelError {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    {fIter fTilde : ℕ → E → ℝ} {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    (hf : ContinuousOn f Dtilde) {k : ℕ} (hfi : ContinuousOn (fIter (k + 1)) Dtilde)
    (hft : ContinuousOn (fTilde k) Dtilde) {x : E} (hx : x ∈ Dtilde) :
    |f x - fIter (k + 1) x| ≤ sublevelError f fIter fTilde Dtilde k := by
  have h1 := add_abs_sub_le_sublevelError hDtilde hf hfi hft hx hx
  linarith [abs_nonneg (f x - fTilde k x)]

/-- Nonnegativity of `Papers.arxiv_2103_13651.sublevelError` for any valid `IR-NS` trajectory on
a compact set containing a point `x₀`. -/
theorem sublevelError_nonneg_of_isIRNSTrajectory {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    {x₀ : E} (hx₀ : x₀ ∈ Dtilde) (k : ℕ) :
    0 ≤ sublevelError f run.fIter run.fTilde Dtilde k :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (add_abs_sub_le_sublevelError hDtilde hrun.continuous_f.continuousOn
      (hrun.continuous_fIter (k + 1)).continuousOn (hrun.continuous_fTilde k).continuousOn hx₀ hx₀)

/-- On a finite-dimensional real normed space, any bounded sublevel `{x | f x ≤ c}` of a globally
convex function `f : E → ℝ` is compact. -/
theorem isCompact_sublevel_of_convexOn_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {c : ℝ} (hbdd : Bornology.IsBounded {x : E | f x ≤ c}) : IsCompact {x : E | f x ≤ c} := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_le (continuousOn_univ.1 (hf.continuousOn isOpen_univ)) continuous_const) hR

end SublevelErrorAndCompactness

section Lemma31AndULLN

/-- **Lemma 3.1**: under initial sample boundedness `(run ω).fIter 0 ((run ω).x 0)
≤ C₀`, uniform infeasibility sum bound `∑' j, h ((run ω).N j) ≤ C₁`, and conditional
unbiasedness eq. (2.6), `f ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁` almost surely for all `k`. -/
theorem iterates_mem_sublevel_of_unbiased {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    {C₀ C₁ β₀ : ℝ} (hβ_const : ∀ ω : Ω, (run ω).β = β₀)
    (hrun : ∀ ω : Ω, IsIRNSTrajectory h f (run ω))
    (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hsum_le : ∀ ω : Ω, ∑' j : ℕ, h ((run ω).N j) ≤ C₁)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ] fun ω ↦ f ((run ω).x k)) :
    ∀ k : ℕ, ∀ᵐ ω ∂μ, f ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁ := by
  have hfIter_bdd : ∀ ω : Ω, ∀ k : ℕ, (run ω).fIter k ((run ω).x k) ≤ C₀ + β₀ * C₁ := by
    intro ω k
    have htel : ∀ m : ℕ, (run ω).fIter m ((run ω).x m) ≤
        (run ω).fIter 0 ((run ω).x 0) + β₀ * ∑ j ∈ Finset.range m, h ((run ω).N j) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hs := (hrun ω).armijo_step m; rw [← (hrun ω).x_succ_eq m] at hs
        have ha3 := (hrun ω).fTilde_sub_fIter_le m; rw [hβ_const ω] at ha3
        have hq : 0 ≤ (run ω).γ * (run ω).α m * ‖(run ω).p m‖ ^ 2 :=
          mul_nonneg (mul_nonneg (hrun ω).gamma_pos.le ((hrun ω).alpha_mem m).1.le) (sq_nonneg _)
        rw [Finset.sum_range_succ, mul_add]; linarith
    obtain ⟨_, _, hsumm, _, _⟩ := summable_and_tendsto_zero_h (hrun ω)
    have hpart := (hsumm.sum_le_tsum (Finset.range k) fun j _ ↦ (hrun ω).h_nonneg _).trans
      (hsum_le ω)
    have hβ_nn : 0 ≤ β₀ := (hβ_const ω) ▸ (hrun ω).beta_pos.le
    linarith [htel k, hinit ω, mul_le_mul_of_nonneg_left hpart hβ_nn]
  have hh_bdd : ∀ ω : Ω, ∀ k : ℕ, h ((run ω).N k) ≤ C₁ := fun ω k ↦ by
    obtain ⟨_, _, hsumm, _, _⟩ := summable_and_tendsto_zero_h (hrun ω)
    exact (hsumm.le_tsum k fun j _ ↦ (hrun ω).h_nonneg _).trans (hsum_le ω)
  intro k
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀⟩ := hne
    have hβ_nn : 0 ≤ β₀ := (hβ_const ω₀) ▸ (hrun ω₀).beta_pos.le
    have hmono_ae : μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] ≤ᵐ[μ]
        μ[fun ω ↦ (run ω).fIter k ((run ω).x k) + β₀ * h ((run ω).N k) | ℱ k] := by
      refine condExp_mono (hfTilde_int k) ((hfIter_int k).add ((hhN_int k).const_mul β₀)) ?_
      filter_upwards with ω
      have ha3 := (hrun ω).fTilde_sub_fIter_le k; rw [hβ_const ω] at ha3; linarith
    have hrhs_eq :
        μ[fun ω ↦ (run ω).fIter k ((run ω).x k) + β₀ * h ((run ω).N k) | ℱ k] =ᵐ[μ]
          fun ω ↦ (run ω).fIter k ((run ω).x k) + β₀ * h ((run ω).N k) :=
      (condExp_of_stronglyMeasurable (ℱ.le k) ((hfIter_meas k).add ((hhN_meas k).const_mul β₀))
        ((hfIter_int k).add ((hhN_int k).const_mul β₀))).eventuallyEq
    filter_upwards [hunbiased k, hmono_ae, hrhs_eq] with ω h1 h2 h3
    linarith [hfIter_bdd ω k, mul_le_mul_of_nonneg_left (hh_bdd ω k) hβ_nn]
  · rw [not_nonempty_iff] at hne
    exact Filter.Eventually.of_forall fun ω ↦ (hne.false ω).elim

/-- Simultaneous almost-sure iterate containment across all `k : ℕ` from Lemma 3.1. -/
theorem ae_forall_iterates_mem_sublevel_of_unbiased {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    {C₀ C₁ β₀ : ℝ} (hβ_const : ∀ ω : Ω, (run ω).β = β₀)
    (hrun : ∀ ω : Ω, IsIRNSTrajectory h f (run ω))
    (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hsum_le : ∀ ω : Ω, ∑' j : ℕ, h ((run ω).N j) ≤ C₁)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ] fun ω ↦ f ((run ω).x k)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, f ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁ :=
  ae_all_iff.2 (iterates_mem_sublevel_of_unbiased ℱ hβ_const hrun hinit hsum_le
    hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased)

private lemma ae_iterates_mem_sublevel_of_prob_bound {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ)
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E} {θ₀ r₀ β₀ C₀ hN₀ : ℝ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hhN0 : ∀ ω : Ω, prob.h ((run ω).N 0) ≤ hN₀)
    (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k)) :
    let C₁ : ℝ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound hN₀ (prob.h 0)
    ∀ᵐ ω ∂μ, ∀ k : ℕ, prob.objective ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁ := by
  let C₁ : ℝ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound hN₀ (prob.h 0)
  have hsum_le : ∀ ω : Ω, ∑' j : ℕ, prob.h ((run ω).N j) ≤ C₁ := fun ω ↦ by
    have hb := (summable_and_tendsto_zero_h_le_bound (hrun ω) (hinit ω) (hhN0 ω)).2.1
    simpa [C₁, hθ0 ω, hr0 ω, hβ0 ω, hC0 ω] using hb
  exact ae_forall_iterates_mem_sublevel_of_unbiased ℱ hβ0 hrun hinit hsum_le
    hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased

/-- **Lemma 3.1 with deterministic `C₁`**: derives the uniform summability bound
`C₁ = irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)` directly from
`Papers.arxiv_2103_13651.IsIRNSTrajectory`, fixed S0 parameters, and `fIter 0 (x 0) ≤ C₀`. -/
theorem ae_iterates_mem_sublevel_of_unbiased_of_prob {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ)
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E} {θ₀ r₀ β₀ C₀ : ℝ} {N₀ : ℕ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, (run ω).N 0 = N₀)
    (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k)) :
    let C₁ : ℝ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)
    ∀ᵐ ω ∂μ, ∀ k : ℕ, prob.objective ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁ :=
  ae_iterates_mem_sublevel_of_prob_bound prob ℱ hrun hθ0 hr0 hβ0 hC0
    (fun ω ↦ by rw [hN0 ω]) hinit hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased

/-- **Lemma 3.1 directly from `F(x_0, ξ) ≤ C₀`**: derives initial sample
boundedness `f_{N_0}(x_0) ≤ C₀` via `Papers.arxiv_2103_13651.saaObjective_le_of_pos` and
concludes `∀ᵐ ω ∂μ, ∀ k, prob.objective ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁`. -/
theorem ae_iterates_mem_sublevel_of_unbiased_of_F_le {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ)
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E} {sample : Ω → ℕ → Ξ} {θ₀ r₀ β₀ C₀ : ℝ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, 0 < (run ω).N 0)
    (hF0 : ∀ (ω : Ω) (ξval : Ξ), prob.F ((run ω).x 0) ξval ≤ C₀)
    (hfIter0 : ∀ ω : Ω,
      (run ω).fIter 0 ((run ω).x 0) = saaObjective prob.F (sample ω) ((run ω).N 0) ((run ω).x 0))
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k)) :
    let C₁ : ℝ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h 1) (prob.h 0)
    ∀ᵐ ω ∂μ, ∀ k : ℕ, prob.objective ((run ω).x k) ≤ C₀ + 2 * β₀ * C₁ :=
  ae_iterates_mem_sublevel_of_prob_bound prob ℱ hrun hθ0 hr0 hβ0 hC0
    (fun ω ↦ prob.h_anti (hN0 ω))
    (fun ω ↦ by rw [hfIter0 ω]; exact saaObjective_le_of_pos (hF0 ω) (sample ω) (hN0 ω))
    hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased

/-- **Assumptions A4–A5 and Convex ULLN Bridge**: along any pairwise independent sequence `X`
with law `P`, for sample sizes `N (k + 1) ω → ∞` and `Ntilde k ω → ∞` (`≥ 1`), the supremum
discrepancy `Papers.arxiv_2103_13651.sublevelError` (eq. (3.2)) over compact `Dtilde ⊆ U'`
vanishes almost surely. -/
theorem ae_tendsto_sublevelError_of_convex_dominated {E Ξ Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ξ} {μ : Measure Ω}
    {Dtilde U' : Set E} (hU' : IsOpen U') (hDtilde : IsCompact Dtilde)
    (hsub : Dtilde ⊆ U') (hne : Dtilde.Nonempty)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hconv : ∀ a : Ξ, ConvexOn ℝ U' (fun x ↦ F x a))
    (hmeas : ∀ x ∈ Dtilde, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ U', ∀ a : Ξ, |F x a| ≤ G a)
    {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    {N Ntilde : Ω → ℕ → ℕ}
    (hN_pos : ∀ ω k, 0 < N ω (k + 1)) (hNt_pos : ∀ ω k, 0 < Ntilde ω k)
    (hN_tend : ∀ ω : Ω, Tendsto (fun k ↦ N ω (k + 1)) atTop atTop)
    (hNt_tend : ∀ ω : Ω, Tendsto (fun k ↦ Ntilde ω k) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun k : ℕ ↦ sublevelError (fun x ↦ ∫ a, F x a ∂P)
        (fun j x ↦ saaObjective F (fun i ↦ X i ω) (N ω j) x)
        (fun j x ↦ saaObjective F (fun i ↦ X i ω) (Ntilde ω j) x) Dtilde k)
      atTop (𝓝 0) := by
  have hulln := ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_of_convex_dominated
    hU' hDtilde hne hsub hG_int hconv hmeas hdom hX hmap hindep
  obtain ⟨L, hL, hlip⟩ :=
    ProbabilityTheory.exists_convex_lipschitz_envelope hU' hDtilde hsub hconv hdom
  obtain ⟨x₀, hx₀⟩ := hne
  have hG_nn : ∀ a : Ξ, 0 ≤ G a := fun a ↦ (abs_nonneg _).trans (hdom x₀ (hsub hx₀) a)
  let fExp : E → ℝ := fun x ↦ ∫ a, F x a ∂P
  have hhint : ∀ x ∈ Dtilde, Integrable (fun a ↦ F x a) P := fun x hx ↦
    hG_int.mono' (hmeas x hx).aestronglyMeasurable
      (ae_of_all P fun a ↦ by simpa only [Real.norm_eq_abs] using hdom x (hsub hx) a)
  have hcont_fExp : ContinuousOn fExp Dtilde := by
    refine Metric.continuousOn_iff.2 fun x hx ε hε ↦ ?_
    let M : ℝ := L * ∫ a, G a ∂P
    have hM_nn : 0 ≤ M := mul_nonneg hL.le (integral_nonneg hG_nn)
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq, show fExp y - fExp x = ∫ a, (F y a - F x a) ∂P from
      (integral_sub (hhint y hy) (hhint x hx)).symm]
    have hdiff_int : Integrable (fun a ↦ ‖F y a - F x a‖) P := by
      simpa only [Pi.sub_apply] using ((hhint y hy).sub (hhint x hx)).norm
    have h2 : ∫ a, ‖F y a - F x a‖ ∂P ≤ M * dist y x := by
      have hmono : ∫ a, ‖F y a - F x a‖ ∂P ≤ ∫ a, (L * G a) * dist y x ∂P :=
        integral_mono hdiff_int ((hG_int.const_mul L).mul_const _) fun a ↦ by
          simpa only [Real.norm_eq_abs] using hlip y hy x hx a
      rwa [integral_mul_const, integral_const_mul] at hmono
    have h4 : M * dist y x < ε :=
      (mul_le_mul_of_nonneg_left hxy.le hM_nn).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by positivity))).trans_eq
          (mul_div_cancel₀ ε (by positivity)))
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm _).trans_lt (h2.trans_lt h4)
  filter_upwards [hulln] with ω hω
  let empErr : ℕ → ℝ := fun n ↦ sSup ((fun x : E ↦
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) - fExp x|) '' Dtilde)
  have hcont_saa : ∀ m : ℕ, ContinuousOn (saaObjective F (fun i ↦ X i ω) m) Dtilde := fun m ↦ by
    refine Metric.continuousOn_iff.2 fun x hx ε hε ↦ ?_
    let Mm : ℝ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, L * G (X i ω)
    have hMm_nn : 0 ≤ Mm := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg hL.le (hG_nn _))
    refine ⟨ε / (Mm + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq, saaObjective_apply, saaObjective_apply, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)]
    have hsum_abs : |∑ i ∈ Finset.range m, (F y (X i ω) - F x (X i ω))| ≤
        (∑ i ∈ Finset.range m, L * G (X i ω)) * dist y x := by
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hlip y hy x hx (X i ω))
    have hmul : (m : ℝ)⁻¹ * |∑ i ∈ Finset.range m, (F y (X i ω) - F x (X i ω))| ≤
      Mm * dist y x := by
      simpa only [Mm, mul_assoc] using
        mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ (m : ℝ)⁻¹)
    exact hmul.trans_lt ((mul_le_mul_of_nonneg_left hxy.le hMm_nn).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one Mm) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))))
  have hbdd_n : ∀ n : ℕ, BddAbove ((fun z : E ↦
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), F z (X i ω) - fExp z|) '' Dtilde) :=
    fun n ↦ (hDtilde.image_of_continuousOn ((continuous_abs.comp_continuousOn
      (((hcont_saa (n + 1)).congr fun z _ ↦ by simp [saaObjective_apply]).sub
        hcont_fExp)))).bddAbove
  have hpoint : ∀ (m : ℕ), 0 < m → ∀ {z : E}, z ∈ Dtilde →
      |fExp z - saaObjective F (fun i ↦ X i ω) m z| ≤ empErr (m - 1) := by
    intro m hm z hz
    have hgoal : |fExp z - saaObjective F (fun i ↦ X i ω) m z| =
        |((m - 1 + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (m - 1 + 1), F z (X i ω) - fExp z| := by
      rw [Nat.sub_add_cancel hm, abs_sub_comm, saaObjective_apply]
    rw [hgoal]; exact le_csSup (hbdd_n (m - 1)) ⟨z, hz, rfl⟩
  have hle_err : ∀ k : ℕ,
      sublevelError fExp (fun j x ↦ saaObjective F (fun i ↦ X i ω) (N ω j) x)
        (fun j x ↦ saaObjective F (fun i ↦ X i ω) (Ntilde ω j) x) Dtilde k ≤
        empErr (N ω (k + 1) - 1) + empErr (Ntilde ω k - 1) := fun k ↦ by
    rw [sublevelError_apply]
    refine csSup_le ⟨|fExp x₀ - saaObjective F (fun i ↦ X i ω) (N ω (k + 1)) x₀| +
        |fExp x₀ - saaObjective F (fun i ↦ X i ω) (Ntilde ω k) x₀|, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact add_le_add (hpoint _ (hN_pos ω k) hx) (hpoint _ (hNt_pos ω k) hy)
  have hnn_err : ∀ k : ℕ, 0 ≤ sublevelError fExp
      (fun j x ↦ saaObjective F (fun i ↦ X i ω) (N ω j) x)
      (fun j x ↦ saaObjective F (fun i ↦ X i ω) (Ntilde ω j) x) Dtilde k := fun k ↦
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (add_abs_sub_le_sublevelError
        (fIter := fun j x ↦ saaObjective F (fun i ↦ X i ω) (N ω j) x)
        (fTilde := fun j x ↦ saaObjective F (fun i ↦ X i ω) (Ntilde ω j) x)
        hDtilde hcont_fExp (k := k) (hcont_saa (N ω (k + 1))) (hcont_saa (Ntilde ω k)) hx₀ hx₀)
  have hcomp : ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
      Tendsto (fun k ↦ empErr (M k - 1)) atTop (𝓝 0) := fun M hM ↦ by
    refine hω.comp (tendsto_atTop_atTop.2 fun b ↦ ?_)
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.1 hM) (b + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  have hsum_tend : Tendsto (fun k ↦ empErr (N ω (k + 1) - 1) + empErr (Ntilde ω k - 1))
      atTop (𝓝 0) := by simpa using (hcomp _ (hN_tend ω)).add (hcomp _ (hNt_tend ω))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend hnn_err hle_err

end Lemma31AndULLN

section ConvergenceTheorems

private lemma exists_subseq_tendsto_zero_of_sq_lt {E : Type*} [NormedAddCommGroup E] (g : ℕ → E)
    (hstep_idx : ∀ m kPrev : ℕ, ∃ k > kPrev, ‖g k‖ ^ 2 < (1 : ℝ) / ((m : ℝ) + 1)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun i ↦ g (ψ i)) atTop (𝓝 (0 : E)) := by
  choose step_k hstep_gt hstep_bd using hstep_idx
  let ψ : ℕ → ℕ := Nat.rec (step_k 0 0) fun n prev ↦ step_k (n + 1) prev
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (n + 1) (ψ n)
  have hψ_bd : ∀ n : ℕ, ‖g (ψ n)‖ ^ 2 < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    cases n with | zero => exact hstep_bd 0 0 | succ n => exact hstep_bd (n + 1) (ψ n)
  have hψ_tend_sq : Tendsto (fun n : ℕ ↦ ‖g (ψ n)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ sq_nonneg _) (fun n ↦ (hψ_bd n).le)
  have hrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖g (ψ n)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hψ_tend_sq
  have hψ_tend_norm : Tendsto (fun n : ℕ ↦ ‖g (ψ n)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  exact ⟨ψ, hψ_mono, tendsto_zero_iff_norm_tendsto_zero.2 hψ_tend_norm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Core descent inequality eq. (3.3) on compact enlargement `Dtilde`:
under Assumptions A1–A2 and Step S3 (eq. (2.2)), for `η = run.γ * run.m ^ 2`,
`f (x (k+1)) ≤ f (x k) - η * α_k * ‖gBar_k‖^2 + t_k` whenever `x k, x (k+1) ∈ Dtilde`. -/
lemma objective_descent_with_error {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    (hx_in : ∀ k : ℕ, run.x k ∈ Dtilde) (k : ℕ) :
    f (run.x (k + 1)) ≤
      f (run.x k) - (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2 +
        sublevelError f run.fIter run.fTilde Dtilde k := by
  have hp_sq : run.m ^ 2 * ‖run.gBar k‖ ^ 2 ≤ ‖run.p k‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (mul_nonneg hrun.m_pos.le (norm_nonneg _))
      (hrun.m_norm_gBar_le k)]
  have hS3_g : run.fIter (k + 1) (run.x (k + 1)) ≤
      run.fTilde k (run.x k) - (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2 := by
    have h1 := hrun.armijo_step k; rw [← hrun.x_succ_eq k] at h1
    have h2 : (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2 ≤
        run.γ * run.α k * ‖run.p k‖ ^ 2 := by
      calc (run.γ * run.m ^ 2) * run.α k * ‖run.gBar k‖ ^ 2
          = (run.γ * run.α k) * (run.m ^ 2 * ‖run.gBar k‖ ^ 2) := by ring
        _ ≤ (run.γ * run.α k) * ‖run.p k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hp_sq (mul_nonneg hrun.gamma_pos.le (hrun.alpha_mem k).1.le)
    linarith
  have herr := add_abs_sub_le_sublevelError hDtilde hrun.continuous_f.continuousOn
    (hrun.continuous_fIter (k + 1)).continuousOn (hrun.continuous_fTilde k).continuousOn
    (hx_in (k + 1)) (hx_in k)
  have habs2 : run.fTilde k (run.x k) - f (run.x k) ≤ |f (run.x k) - run.fTilde k (run.x k)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith [le_abs_self (f (run.x (k + 1)) - run.fIter (k + 1) (run.x (k + 1)))]

private lemma telescoping_objective_descent {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {Dtilde : Set E} (hDtilde : IsCompact Dtilde)
    (hx_in : ∀ k : ℕ, run.x k ∈ Dtilde) (k₀ m : ℕ) :
    f (run.x (k₀ + m)) +
        ∑ j ∈ Finset.range m, (run.γ * run.m ^ 2) * run.α (k₀ + j) * ‖run.gBar (k₀ + j)‖ ^ 2 ≤
      f (run.x k₀) + ∑ j ∈ Finset.range m, sublevelError f run.fIter run.fTilde Dtilde (k₀ +
        j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdesc := objective_descent_with_error hrun hDtilde hx_in (k₀ + m)
    rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ]; linarith

/-- Subdifferential optimality bridge (eqs. (3.5)–(3.6)):
if `D ⊆ interior Dtilde` (`D` compact, `Dtilde` compact), `run.x (φ k) ∈ D`,
`run.x (φ k) → xStar`, `run.gBar (φ k) → 0`, and `t_{φ k} → 0`, then `xStar ∈ D` is a
global minimizer of the convex function `f`. -/
lemma isMinOn_of_cluster_subgrad_tendsto {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {φ : ℕ → ℕ} {xStar : E} (hx_tend : Tendsto (fun i ↦ run.x (φ i)) atTop (𝓝 xStar))
    (hg_tend : Tendsto (fun i ↦ run.gBar (φ i)) atTop (𝓝 (0 : E)))
    (ht_tend : Tendsto (fun i ↦ sublevelError f run.fIter run.fTilde Dtilde (φ i)) atTop (𝓝 0)) :
    IsMinOn f Set.univ xStar := by
  have hxStar_mem : xStar ∈ D := hD_comp.isClosed.mem_of_tendsto hx_tend
    (Eventually.of_forall fun i ↦ hx_in_D (φ i))
  have hcont_f : Continuous f := continuousOn_univ.1 (hrun.convex_f.continuousOn isOpen_univ)
  have hlocal : IsLocalMin f xStar := by
    rw [IsLocalMin]
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds (hD_sub hxStar_mem)) fun x hx ↦ ?_
    have hbound : ∀ i : ℕ, f (run.x (φ i)) - ‖run.gBar (φ i)‖ * ‖x - run.x (φ i)‖ -
        2 * sublevelError f run.fIter run.fTilde Dtilde (φ i) ≤ f x := fun i ↦ by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E)
        (run.fIter (φ i + 1))).1 (hrun.gBar_mem (φ i)) x
      simp only [innerₗ_apply_apply] at hsub
      have hcs : -‖run.gBar (φ i)‖ * ‖x - run.x (φ i)‖ ≤
          inner ℝ (x - run.x (φ i)) (run.gBar (φ i)) := by
        have h2 := (abs_le.1 (abs_real_inner_le_norm (x - run.x (φ i)) (run.gBar (φ i)))).1
        linarith [mul_comm ‖x - run.x (φ i)‖ ‖run.gBar (φ i)‖]
      have herr_x := abs_sub_fIter_le_sublevelError hDtilde_comp hcont_f.continuousOn
        (hrun.continuous_fIter (φ i + 1)).continuousOn
        (hrun.continuous_fTilde (φ i)).continuousOn (interior_subset hx)
      have herr_xi := abs_sub_fIter_le_sublevelError hDtilde_comp hcont_f.continuousOn
        (hrun.continuous_fIter (φ i + 1)).continuousOn
        (hrun.continuous_fTilde (φ i)).continuousOn (interior_subset (hD_sub (hx_in_D (φ i))))
      have ha1 := (le_abs_self (f (run.x (φ i)) - run.fIter (φ i + 1) (run.x (φ i)))).trans herr_xi
      have ha2 : run.fIter (φ i + 1) x - f x ≤
        sublevelError f run.fIter run.fTilde Dtilde (φ i) := by
        rw [abs_sub_comm] at herr_x; exact (le_abs_self _).trans herr_x
      linarith
    have hg0 : Tendsto (fun i : ℕ ↦ ‖run.gBar (φ i)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using hg_tend.norm
    have hlhs_tend : Tendsto
        (fun i : ℕ ↦ f (run.x (φ i)) - ‖run.gBar (φ i)‖ * ‖x - run.x (φ i)‖ -
          2 * sublevelError f run.fIter run.fTilde Dtilde (φ i))
        atTop (𝓝 (f xStar - 0 * ‖x - xStar‖ - 2 * 0)) :=
      ((hcont_f.continuousAt.tendsto.comp hx_tend).sub
        (hg0.mul (tendsto_const_nhds.sub hx_tend).norm)).sub (tendsto_const_nhds.mul ht_tend)
    simpa using le_of_tendsto hlhs_tend (Eventually.of_forall hbound)
  intro y _
  by_cases hy : y = xStar
  · subst hy; exact le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hlocal
  have hnorm_pos : 0 < ‖y - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  let t : ℝ := min (1 / 2) (ε / (2 * ‖y - xStar‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z : E := (1 - t) • xStar + t • y
  have hz_dist : dist z xStar < ε := by
    have hz_eq : z - xStar = t • (y - xStar) := by
      dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hz_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y - xStar‖ ≤ (ε / (2 * ‖y - xStar‖)) * ‖y - xStar‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = ε / 2 := by field_simp [hnorm_pos.ne']
      _ < ε := half_lt_self hε
  have hconv_ineq : f z ≤ (1 - t) * f xStar + t * f y := by
    simpa only [smul_eq_mul] using hrun.convex_f.2 (mem_univ xStar) (mem_univ y)
      (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
  exact (mul_le_mul_iff_of_pos_left ht_pos).1 (by linarith [hball hz_dist, hconv_ineq])

/-- **Theorem 3.1** (pathwise statement): under Assumptions A1–A5, if `run` is a
valid `IR-NS` trajectory inside compact `D ⊆ interior Dtilde` with `α_k ≥ αBar > 0` and `t_k → 0`,
then there exists an accumulation point `x* ∈ D` of `run.x` which is a global minimizer of `f`. -/
theorem exists_cluster_point_isMinOn {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {αBar : ℝ} (hαBar : 0 < αBar) (hα_ge : ∀ k : ℕ, αBar ≤ run.α k)
    (ht_tend : Tendsto (fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k) atTop (𝓝 0)) :
    ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ run.x (φ i)) atTop (𝓝 xStar) ∧ IsMinOn f Set.univ xStar := by
  have hx_Dt : ∀ k : ℕ, run.x k ∈ Dtilde := fun k ↦ interior_subset (hD_sub (hx_in_D k))
  let η : ℝ := run.γ * run.m ^ 2
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  have hex_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i ↦ run.gBar (ψ i)) atTop (𝓝 (0 : E)) := by
    refine exists_subseq_tendsto_zero_of_sq_lt run.gBar fun m kPrev ↦ ?_
    by_contra hnone; push Not at hnone
    have hpos_step : 0 < η * αBar * ((1 : ℝ) / ((m : ℝ) + 1)) / 2 := by positivity
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (ht_tend.eventually (ge_mem_nhds hpos_step))
    let kBar : ℕ := max (kPrev + 1) k0
    obtain ⟨s, hs⟩ := exists_nat_gt ((f (run.x kBar) - run.lowerBound) /
      (η * αBar * ((1 : ℝ) / ((m : ℝ) + 1)) / 2))
    have htel := telescoping_objective_descent hrun hDtilde_comp hx_Dt kBar s
    have hsum_t : ∑ j ∈ Finset.range s, sublevelError f run.fIter run.fTilde Dtilde (kBar + j) ≤
        (s : ℝ) * (η * αBar * ((1 : ℝ) / ((m : ℝ) + 1)) / 2) := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range s) ↦
        hk0 (kBar + j) (le_trans (le_max_right _ _) (Nat.le_add_right kBar j))
    have hsum_g : (s : ℝ) * (η * αBar * ((1 : ℝ) / ((m : ℝ) + 1))) ≤
        ∑ j ∈ Finset.range s, η * run.α (kBar + j) * ‖run.gBar (kBar + j)‖ ^ 2 := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range s) ↦
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_ge _) hη_pos.le)
          (by positivity)).trans
          (mul_le_mul_of_nonneg_left (hnone (kBar + j) (by omega))
            (mul_nonneg hη_pos.le (hαBar.le.trans (hα_ge _))))
    have hbig := (div_lt_iff₀ hpos_step).1 hs
    linarith [hrun.bddBelow_f (run.x (kBar + s))]
  obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hex_sub
  obtain ⟨xStar, hxStar_mem, χ, hχ_mono, hx_tend⟩ := hD_comp.tendsto_subseq fun i ↦ hx_in_D (ψ i)
  exact ⟨xStar, hxStar_mem, ψ ∘ χ, hψ_mono.comp hχ_mono, hx_tend,
    isMinOn_of_cluster_subgrad_tendsto hrun hD_comp hDtilde_comp hD_sub hx_in_D
      hx_tend (hψ_tend.comp hχ_mono.tendsto_atTop)
      (ht_tend.comp (hψ_mono.comp hχ_mono).tendsto_atTop)⟩

/-- **Theorem 3.1** (almost-sure version): under the stochastic ULLN conditions
where `Papers.arxiv_2103_13651.sublevelError → 0` and `(run ω).x k ∈ D` hold `μ`-almost surely,
almost every `ω` has an accumulation point of `(run ω).x` in `X^*`. -/
theorem ae_exists_cluster_point_isMinOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    (hrun : ∀ᵐ ω ∂μ, IsIRNSTrajectory h f (run ω))
    {D Dtilde : Set E} (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde)
    (hx_in_D : ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ D)
    {αBar : ℝ} (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k)
    (ht_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ sublevelError f (run ω).fIter (run ω).fTilde Dtilde k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ (run ω).x (φ i)) atTop (𝓝 xStar) ∧ IsMinOn f Set.univ xStar := by
  filter_upwards [hrun, hx_in_D, hα_ge, ht_tend] with ω hω hDω hαω htω
  exact exists_cluster_point_isMinOn hω hD_comp hDtilde_comp hD_sub hDω hαBar hαω htω

/-- **Theorem 3.2** (pathwise statement): under Assumptions A1–A5, if `run`
is a valid `IR-NS` trajectory inside compact `D ⊆ interior Dtilde` with `α_k ≥ αBar > 0` and
`t_k → 0`, then every strictly strong accumulation point of `run.x` is a global minimizer of `f`. -/
theorem strictlyStrongCluster_isMinOn {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    {αBar : ℝ} (hαBar : 0 < αBar) (hα_ge : ∀ k : ℕ, αBar ≤ run.α k)
    (ht_tend : Tendsto (fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k) atTop (𝓝 0))
    {xStar : E} (hxStar : IsStrictlyStrongCluster run.x xStar) :
    IsMinOn f Set.univ xStar := by
  have hx_Dt : ∀ k : ℕ, run.x k ∈ Dtilde := fun k ↦ interior_subset (hD_sub (hx_in_D k))
  let η : ℝ := run.γ * run.m ^ 2
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  obtain ⟨φ, b, hφ_mono, hb, hx_tend⟩ := (isStrictlyStrongCluster_iff run.x xStar).1 hxStar
  have hcont_f : Continuous f := hrun.continuous_f
  have ht_nonneg := sublevelError_nonneg_of_isIRNSTrajectory hrun hDtilde_comp (hx_Dt 0)
  let ωSeq : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range b,
    sublevelError f run.fIter run.fTilde Dtilde (φ i + j)
  have hω_tend : Tendsto ωSeq atTop (𝓝 0) := by
    have hind : ∀ n : ℕ, Tendsto (fun i : ℕ ↦ ∑ j ∈ Finset.range n,
        sublevelError f run.fIter run.fTilde Dtilde (φ i + j)) atTop (𝓝 0) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        simpa using ih.add (ht_tend.comp ((tendsto_add_atTop_nat n).comp hφ_mono.tendsto_atTop))
    exact hind b
  have hgap_descent : ∀ i : ℕ,
      f (run.x (φ (i + 1))) ≤ f (run.x (φ i)) - η * αBar * ‖run.gBar (φ i)‖ ^ 2 + ωSeq i := by
    intro i
    let s : ℕ := φ (i + 1) - φ i
    have hs_pos : 0 < s := Nat.sub_pos_of_lt (hφ_mono (Nat.lt_succ_self i))
    have hphi_eq : φ (i + 1) = φ i + s := (Nat.add_sub_of_le (hφ_mono (Nat.lt_succ_self i)).le).symm
    have htel := telescoping_objective_descent hrun hDtilde_comp hx_Dt (φ i) s
    have h0_mem : 0 ∈ Finset.range s := Finset.mem_range.2 hs_pos
    have hsingle : η * αBar * ‖run.gBar (φ i)‖ ^ 2 ≤
        ∑ j ∈ Finset.range s, η * run.α (φ i + j) * ‖run.gBar (φ i + j)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_ge _) hη_pos.le)
        (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun j ↦ η * run.α (φ i + j) * ‖run.gBar (φ i + j)‖ ^ 2)
          (fun j _ ↦ mul_nonneg (mul_nonneg hη_pos.le (hrun.alpha_mem _).1.le) (sq_nonneg _))
          h0_mem)
    have hsum_le : ∑ j ∈ Finset.range s, sublevelError f run.fIter run.fTilde Dtilde (φ i + j) ≤
        ωSeq i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hb i))
      fun _ _ _ ↦ ht_nonneg _
    rw [hphi_eq]; linarith
  have hsub_grad : ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun j ↦ run.gBar (φ (χ j))) atTop (𝓝 (0 : E)) := by
    refine exists_subseq_tendsto_zero_of_sq_lt (fun i ↦ run.gBar (φ i)) fun m iPrev ↦ ?_
    by_contra hnone; push Not at hnone
    have hpos : 0 < η * αBar * ((1 : ℝ) / ((m : ℝ) + 1)) / 2 := by positivity
    obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hω_tend.eventually (ge_mem_nhds hpos))
    let iBar : ℕ := max (iPrev + 1) i0
    have hdrop : ∀ i ≥ iBar, f (run.x (φ (i + 1))) ≤
        f (run.x (φ i)) - η * αBar * ((1 : ℝ) / ((m : ℝ) + 1)) / 2 := fun i hi ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hnone i (by omega)) (mul_nonneg hη_pos.le hαBar.le)
      linarith [hgap_descent i, hi0 i (le_trans (le_max_right _ _) hi)]
    have hle_lim := le_of_tendsto_of_tendsto
      (hcont_f.continuousAt.tendsto.comp (hx_tend.comp (tendsto_add_atTop_nat 1)))
      ((hcont_f.continuousAt.tendsto.comp hx_tend).sub tendsto_const_nhds)
      (eventually_atTop.2 ⟨iBar, hdrop⟩)
    linarith
  obtain ⟨χ, hχ_mono, hg_tend⟩ := hsub_grad
  exact isMinOn_of_cluster_subgrad_tendsto hrun hD_comp hDtilde_comp hD_sub hx_in_D
    (hx_tend.comp hχ_mono.tendsto_atTop) hg_tend (ht_tend.comp (hφ_mono.comp hχ_mono).tendsto_atTop)

/-- **Theorem 3.2** (almost-sure version): under the stochastic ULLN
assumptions where `Papers.arxiv_2103_13651.sublevelError → 0` and `(run ω).x k ∈ D` hold
`μ`-almost surely, for almost every `ω`, every strictly strong accumulation point of `(run ω).x`
is a global minimizer. -/
theorem ae_strictlyStrongCluster_isMinOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    (hrun : ∀ᵐ ω ∂μ, IsIRNSTrajectory h f (run ω))
    {D Dtilde : Set E} (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde)
    (hx_in_D : ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ D)
    {αBar : ℝ} (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k)
    (ht_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ sublevelError f (run ω).fIter (run ω).fTilde Dtilde k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ xStar : E, IsStrictlyStrongCluster (run ω).x xStar → IsMinOn f Set.univ xStar := by
  filter_upwards [hrun, hx_in_D, hα_ge, ht_tend] with ω hω hDω hαω htω xStar hxStar
  exact strictlyStrongCluster_isMinOn hω hD_comp hDtilde_comp hD_sub hDω hαBar hαω htω hxStar

/-- **Theorem 3.3** (pathwise statement): if `run` is a valid `IR-NS` trajectory
inside compact `D ⊆ interior Dtilde`, `∑ α_k = ∞`, and `∑ t_k < ∞`, then there exists an
accumulation point `x* ∈ D` of `run.x` which is a global minimizer of `f`. -/
theorem exists_cluster_point_isMinOn_of_summable {h : ℕ → ℝ} {f : E → ℝ} {run : IRNSRun E}
    (hrun : IsIRNSTrajectory h f run) {D Dtilde : Set E}
    (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde) (hx_in_D : ∀ k : ℕ, run.x k ∈ D)
    (hα_div : ¬ Summable run.α)
    (ht_summ : Summable fun k ↦ sublevelError f run.fIter run.fTilde Dtilde k) :
    ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ run.x (φ i)) atTop (𝓝 xStar) ∧ IsMinOn f Set.univ xStar := by
  have hx_Dt : ∀ k : ℕ, run.x k ∈ Dtilde := fun k ↦ interior_subset (hD_sub (hx_in_D k))
  let η : ℝ := run.γ * run.m ^ 2
  have hη_pos : 0 < η := mul_pos hrun.gamma_pos (sq_pos_of_pos hrun.m_pos)
  have hweighted_summ : Summable fun k ↦ η * run.α k * ‖run.gBar k‖ ^ 2 := by
    have hbd : ∀ K : ℕ, ∑ k ∈ Finset.range K, η * run.α k * ‖run.gBar k‖ ^ 2 ≤
        f (run.x 0) - run.lowerBound + ∑' k, sublevelError f run.fIter run.fTilde Dtilde k := by
      intro K
      have htel := telescoping_objective_descent hrun hDtilde_comp hx_Dt 0 K
      simp only [zero_add] at htel
      have hsum_t := ht_summ.sum_le_tsum (Finset.range K) fun k _ ↦
        sublevelError_nonneg_of_isIRNSTrajectory hrun hDtilde_comp (hx_Dt 0) k
      linarith [hrun.bddBelow_f (run.x K)]
    exact summable_of_sum_range_le
      (fun k ↦ mul_nonneg (mul_nonneg hη_pos.le (hrun.alpha_mem k).1.le) (sq_nonneg _)) hbd
  have hex_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i ↦ run.gBar (ψ i)) atTop (𝓝 (0 : E)) := by
    refine exists_subseq_tendsto_zero_of_sq_lt run.gBar fun m kPrev ↦ ?_
    by_contra hnone; push Not at hnone
    have htail_summ : Summable fun k : ℕ ↦
        η * ((1 : ℝ) / ((m : ℝ) + 1)) * run.α (k + (kPrev + 1)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hrun.alpha_mem _).1.le)
        (fun k ↦ by
          calc η * ((1 : ℝ) / ((m : ℝ) + 1)) * run.α (k + (kPrev + 1))
              = (η * run.α (k + (kPrev + 1))) * ((1 : ℝ) / ((m : ℝ) + 1)) := by ring
            _ ≤ (η * run.α (k + (kPrev + 1))) * ‖run.gBar (k + (kPrev + 1))‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hnone (k + (kPrev + 1)) (by omega))
                  (mul_nonneg hη_pos.le (hrun.alpha_mem _).1.le))
        ((summable_nat_add_iff (kPrev + 1)).2 hweighted_summ)
    have hc_ne : η * ((1 : ℝ) / ((m : ℝ) + 1)) ≠ 0 := by positivity
    have halpha_tail : Summable fun k : ℕ ↦ run.α (k + (kPrev + 1)) := by
      refine (htail_summ.const_smul (η * ((1 : ℝ) / ((m : ℝ) + 1)))⁻¹).congr fun k ↦ ?_
      dsimp only [smul_eq_mul]; field_simp [hc_ne]
    exact hα_div ((summable_nat_add_iff (kPrev + 1)).1 halpha_tail)
  obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hex_sub
  obtain ⟨xStar, hxStar_mem, χ, hχ_mono, hx_tend⟩ := hD_comp.tendsto_subseq fun i ↦ hx_in_D (ψ i)
  exact ⟨xStar, hxStar_mem, ψ ∘ χ, hψ_mono.comp hχ_mono, hx_tend,
    isMinOn_of_cluster_subgrad_tendsto hrun hD_comp hDtilde_comp hD_sub hx_in_D
      hx_tend (hψ_tend.comp hχ_mono.tendsto_atTop)
      (ht_summ.tendsto_atTop_zero.comp (hψ_mono.comp hχ_mono).tendsto_atTop)⟩

/-- **Theorem 3.3** (almost-sure version): under the stochastic assumptions
where `∑ α_k = ∞`, `∑ t_k < ∞`, and `(run ω).x k ∈ D` hold `μ`-almost surely, almost every `ω`
has an accumulation point of `(run ω).x` in `X^*`. -/
theorem ae_exists_cluster_point_isMinOn_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : ℕ → ℝ} {f : E → ℝ} {run : Ω → IRNSRun E}
    (hrun : ∀ᵐ ω ∂μ, IsIRNSTrajectory h f (run ω))
    {D Dtilde : Set E} (hD_comp : IsCompact D) (hDtilde_comp : IsCompact Dtilde)
    (hD_sub : D ⊆ interior Dtilde)
    (hx_in_D : ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ D)
    (hα_div : ∀ᵐ ω ∂μ, ¬ Summable (run ω).α)
    (ht_summ : ∀ᵐ ω ∂μ,
      Summable fun k ↦ sublevelError f (run ω).fIter (run ω).fTilde Dtilde k) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ (run ω).x (φ i)) atTop (𝓝 xStar) ∧ IsMinOn f Set.univ xStar := by
  filter_upwards [hrun, hx_in_D, hα_div, ht_summ] with ω hω hDω hαω htω
  exact exists_cluster_point_isMinOn_of_summable hω hD_comp hDtilde_comp hD_sub hDω hαω htω

private lemma convex_thickening_of_convex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set F} (hD : Convex ℝ D) (δ : ℝ) : Convex ℝ (Metric.thickening δ D) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_thickening_iff] at hx hy ⊢
  obtain ⟨dx, hdx, hdistx⟩ := hx; obtain ⟨dy, hdy, hdisty⟩ := hy
  refine ⟨a • dx + b • dy, hD hdx hdy ha hb hab, ?_⟩
  rw [dist_eq_norm] at hdistx hdisty ⊢
  rw [show (a • x + b • y) - (a • dx + b • dy) = a • (x - dx) + b • (y - dy) by
    rw [smul_sub, smul_sub]; abel]
  calc ‖a • (x - dx) + b • (y - dy)‖ ≤ ‖a • (x - dx)‖ + ‖b • (y - dy)‖ := norm_add_le _ _
    _ = a * ‖x - dx‖ + b * ‖y - dy‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * δ + b * δ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hdisty
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hdistx ha_pos)
            (mul_le_mul_of_nonneg_left hdisty.le hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

private lemma exists_compact_enlargement_of_sublevel {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {C₂ : ℝ} (hA4 : Bornology.IsBounded {x : E | f x ≤ C₂}) (hne : {x : E | f x ≤ C₂}.Nonempty)
    {U' : Set E} (hU'_open : IsOpen U') (hDU' : {x : E | f x ≤ C₂} ⊆ U') :
    ∃ Dtilde : Set E, IsCompact Dtilde ∧ {x : E | f x ≤ C₂} ⊆ interior Dtilde ∧
      Dtilde ⊆ U' ∧ Dtilde.Nonempty ∧
      ∃ δ > 0, Dtilde ⊆ Metric.thickening δ {x : E | f x ≤ C₂} ∧
        Metric.thickening δ {x : E | f x ≤ C₂} ⊆ U' := by
  let D : Set E := {x : E | f x ≤ C₂}
  have hD_comp : IsCompact D := isCompact_sublevel_of_convexOn_isBounded hf hA4
  obtain ⟨δ, hδ_pos, hthick⟩ := hD_comp.exists_cthickening_subset_open hU'_open hDU'
  let Dtilde : Set E := Metric.cthickening (δ / 2) D
  have hD_sub : D ⊆ interior Dtilde := fun x hx ↦
    mem_interior.2 ⟨Metric.ball x (δ / 2), fun y hy ↦
      Metric.mem_cthickening_of_dist_le y x (δ / 2) D hx (Metric.mem_ball.1 hy).le,
      Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ_pos)⟩
  have hDt_thick : Dtilde ⊆ Metric.thickening δ D := by
    have hsub := Metric.cthickening_subset_thickening
      (δ₁ := Real.toNNReal (δ / 2)) (δ₂ := δ)
      (by rw [Real.coe_toNNReal _ (half_pos hδ_pos).le]; linarith) D
    rwa [Real.coe_toNNReal _ (half_pos hδ_pos).le] at hsub
  have hthick_U' : Metric.thickening δ D ⊆ U' :=
    (Metric.thickening_subset_cthickening (δ := δ) (E := D)).trans hthick
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨Dtilde, hD_comp.cthickening, hD_sub, hDt_thick.trans hthick_U',
    ⟨x₀, interior_subset (hD_sub hx₀)⟩, δ, hδ_pos, hDt_thick, hthick_U'⟩

private lemma exists_enlargement_of_prob_assumptions {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : StochasticOptProblem E Ξ) {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E}
    {θ₀ r₀ β₀ C₀ : ℝ} {N₀ : ℕ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, (run ω).N 0 = N₀) (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k))
    (hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c})
    {U' : Set E} (hU'_open : IsOpen U')
    (hDU' : {x : E | prob.objective x ≤ C₀ + 2 * β₀ *
      irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)} ⊆ U') :
    let C₁ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)
    let D : Set E := {x : E | prob.objective x ≤ C₀ + 2 * β₀ * C₁}
    ∃ Dtilde : Set E, IsCompact D ∧ IsCompact Dtilde ∧ D ⊆ interior Dtilde ∧
      Dtilde ⊆ U' ∧ Dtilde.Nonempty ∧ ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ D := by
  let C₁ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)
  let D : Set E := {x : E | prob.objective x ≤ C₀ + 2 * β₀ * C₁}
  have hD_in := ae_iterates_mem_sublevel_of_unbiased_of_prob prob ℱ hrun hθ0 hr0 hβ0 hC0 hN0 hinit
    hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨ω₀, hω₀⟩ := hD_in.exists
  obtain ⟨Dtilde, hDtilde_comp, hD_sub, hDt_U', hDt_ne, _⟩ :=
    exists_compact_enlargement_of_sublevel prob.convex_objective (hA4 _) ⟨(run ω₀).x 0, hω₀ 0⟩
      hU'_open hDU'
  exact ⟨Dtilde, isCompact_sublevel_of_convexOn_isBounded prob.convex_objective (hA4 _),
    hDtilde_comp, hD_sub, hDt_U', hDt_ne, hD_in⟩

/-- **Theorem 3.1 (end-to-end from Lemma 3.1 and Assumptions A1–A5)**:
connects `Papers.arxiv_2103_13651.StochasticOptProblem`,
`Papers.arxiv_2103_13651.IsIRNSTrajectory`, conditional unbiasedness eq. (2.6),
bounded level sets (`Assumption A4`), and uniform SAA error vanishing on compact enlargements
inside `U' ⊇ D` to deduce almost-sure subsequence convergence to `X^*`. -/
theorem ae_exists_cluster_point_isMinOn_of_assumptions {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : StochasticOptProblem E Ξ) {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E}
    {θ₀ r₀ β₀ C₀ αBar : ℝ} {N₀ : ℕ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, (run ω).N 0 = N₀) (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k))
    (hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c})
    {U' : Set E} (hU'_open : IsOpen U')
    (hDU' : {x : E | prob.objective x ≤ C₀ + 2 * β₀ *
      irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)} ⊆ U')
    (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k)
    (ht_tend_on : ∀ Dtilde : Set E, IsCompact Dtilde → Dtilde ⊆ U' → Dtilde.Nonempty →
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k) atTop (𝓝 0)) :
    let C₁ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)
    let D : Set E := {x : E | prob.objective x ≤ C₀ + 2 * β₀ * C₁}
    ∀ᵐ ω ∂μ, ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ (run ω).x (φ i)) atTop (𝓝 xStar) ∧
      IsMinOn prob.objective Set.univ xStar := by
  by_cases hμ : μ = 0
  · simp [hμ]
  obtain ⟨Dtilde, hD_comp, hDtilde_comp, hD_sub, hDt_U', hDt_ne, hD_in⟩ :=
    exists_enlargement_of_prob_assumptions prob hμ ℱ hrun hθ0 hr0 hβ0 hC0 hN0 hinit
      hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased hA4 hU'_open hDU'
  exact ae_exists_cluster_point_isMinOn (ae_of_all μ hrun) hD_comp hDtilde_comp hD_sub hD_in
    hαBar hα_ge (ht_tend_on Dtilde hDtilde_comp hDt_U' hDt_ne)

/-- **Theorem 3.2 (end-to-end from Lemma 3.1 and Assumptions A1–A5)**:
connects `Papers.arxiv_2103_13651.StochasticOptProblem`,
`Papers.arxiv_2103_13651.IsIRNSTrajectory`, conditional unbiasedness eq. (2.6),
bounded level sets (`Assumption A4`), and uniform SAA error vanishing on compact enlargements
inside `U' ⊇ D` to deduce that almost surely every strictly strong accumulation point is a
global minimizer. -/
theorem ae_strictlyStrongCluster_isMinOn_of_assumptions {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : StochasticOptProblem E Ξ) {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E}
    {θ₀ r₀ β₀ C₀ αBar : ℝ} {N₀ : ℕ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, (run ω).N 0 = N₀) (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k))
    (hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c})
    {U' : Set E} (hU'_open : IsOpen U')
    (hDU' : {x : E | prob.objective x ≤ C₀ + 2 * β₀ *
      irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)} ⊆ U')
    (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k)
    (ht_tend_on : ∀ Dtilde : Set E, IsCompact Dtilde → Dtilde ⊆ U' → Dtilde.Nonempty →
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ xStar : E, IsStrictlyStrongCluster (run ω).x xStar →
      IsMinOn prob.objective Set.univ xStar := by
  by_cases hμ : μ = 0
  · simp [hμ]
  obtain ⟨Dtilde, hD_comp, hDtilde_comp, hD_sub, hDt_U', hDt_ne, hD_in⟩ :=
    exists_enlargement_of_prob_assumptions prob hμ ℱ hrun hθ0 hr0 hβ0 hC0 hN0 hinit
      hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased hA4 hU'_open hDU'
  exact ae_strictlyStrongCluster_isMinOn (ae_of_all μ hrun) hD_comp hDtilde_comp hD_sub hD_in
    hαBar hα_ge (ht_tend_on Dtilde hDtilde_comp hDt_U' hDt_ne)

/-- **Theorem 3.3 (end-to-end from Lemma 3.1 and Assumptions A1–A5)**:
connects `Papers.arxiv_2103_13651.StochasticOptProblem`,
`Papers.arxiv_2103_13651.IsIRNSTrajectory`, conditional unbiasedness eq. (2.6),
bounded level sets (`Assumption A4`), `∑ α_k = ∞`, and `∑ t_k < ∞` on compact enlargements
inside `U' ⊇ D` to deduce almost-sure subsequence convergence to `X^*`. -/
theorem ae_exists_cluster_point_isMinOn_of_summable_of_assumptions {Ξ Ω : Type*}
    [MeasurableSpace Ξ] (prob : StochasticOptProblem E Ξ) {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) {run : Ω → IRNSRun E}
    {θ₀ r₀ β₀ C₀ : ℝ} {N₀ : ℕ}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hθ0 : ∀ ω : Ω, (run ω).θ 0 = θ₀) (hr0 : ∀ ω : Ω, (run ω).r = r₀)
    (hβ0 : ∀ ω : Ω, (run ω).β = β₀) (hC0 : ∀ ω : Ω, (run ω).lowerBound = prob.lowerBound)
    (hN0 : ∀ ω : Ω, (run ω).N 0 = N₀) (hinit : ∀ ω : Ω, (run ω).fIter 0 ((run ω).x 0) ≤ C₀)
    (hfIter_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fIter k ((run ω).x k)) μ)
    (hfIter_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ (run ω).fIter k ((run ω).x k)))
    (hhN_int : ∀ k : ℕ, Integrable (fun ω ↦ prob.h ((run ω).N k)) μ)
    (hhN_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun ω ↦ prob.h ((run ω).N k)))
    (hfTilde_int : ∀ k : ℕ, Integrable (fun ω ↦ (run ω).fTilde k ((run ω).x k)) μ)
    (hunbiased : ∀ k : ℕ,
      μ[fun ω ↦ (run ω).fTilde k ((run ω).x k) | ℱ k] =ᵐ[μ]
        fun ω ↦ prob.objective ((run ω).x k))
    (hA4 : ∀ c : ℝ, Bornology.IsBounded {x : E | prob.objective x ≤ c})
    {U' : Set E} (hU'_open : IsOpen U')
    (hDU' : {x : E | prob.objective x ≤ C₀ + 2 * β₀ *
      irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)} ⊆ U')
    (hα_div : ∀ᵐ ω ∂μ, ¬ Summable (run ω).α)
    (ht_summ_on : ∀ Dtilde : Set E, IsCompact Dtilde → Dtilde ⊆ U' → Dtilde.Nonempty →
      ∀ᵐ ω ∂μ, Summable fun k ↦
        sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k) :
    let C₁ := irnsSummabilityBound θ₀ r₀ β₀ C₀ prob.lowerBound (prob.h N₀) (prob.h 0)
    let D : Set E := {x : E | prob.objective x ≤ C₀ + 2 * β₀ * C₁}
    ∀ᵐ ω ∂μ, ∃ xStar ∈ D, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ (run ω).x (φ i)) atTop (𝓝 xStar) ∧
      IsMinOn prob.objective Set.univ xStar := by
  by_cases hμ : μ = 0
  · simp [hμ]
  obtain ⟨Dtilde, hD_comp, hDtilde_comp, hD_sub, hDt_U', hDt_ne, hD_in⟩ :=
    exists_enlargement_of_prob_assumptions prob hμ ℱ hrun hθ0 hr0 hβ0 hC0 hN0 hinit
      hfIter_int hfIter_meas hhN_int hhN_meas hfTilde_int hunbiased hA4 hU'_open hDU'
  exact ae_exists_cluster_point_isMinOn_of_summable (ae_of_all μ hrun) hD_comp hDtilde_comp
    hD_sub hD_in hα_div (ht_summ_on Dtilde hDtilde_comp hDt_U' hDt_ne)

private lemma ae_tendsto_sublevelError_of_cumulative {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (prob : StochasticOptProblem E Ξ) {μ : Measure Ω} {run : Ω → IRNSRun E}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hh_pos : ∀ N : ℕ, 0 < prob.h N)
    {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = prob.P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hN_pos : ∀ ω k, 0 < (run ω).N (k + 1)) (hNt_pos : ∀ ω k, 0 < (run ω).Ntilde k)
    (hfIter_saa : ∀ ω j, (run ω).fIter j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).N j))
    (hfTilde_saa : ∀ ω j,
      (run ω).fTilde j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).Ntilde j))
    {C₂ : ℝ} {U' : Set E} {G : Ξ → ℝ}
    (hA4 : Bornology.IsBounded {x : E | prob.objective x ≤ C₂})
    (hU'_open : IsOpen U') (hDU' : {x : E | prob.objective x ≤ C₂} ⊆ U')
    (hG_int : Integrable G prob.P) (hdom : ∀ x ∈ U', ∀ a : Ξ, |prob.F x a| ≤ G a)
    (hne : {x : E | prob.objective x ≤ C₂}.Nonempty) :
    ∃ Dtilde : Set E, IsCompact Dtilde ∧ {x : E | prob.objective x ≤ C₂} ⊆ interior Dtilde ∧
      ∀ᵐ ω ∂μ, Tendsto
        (fun k ↦ sublevelError prob.objective (run ω).fIter (run ω).fTilde Dtilde k)
        atTop (𝓝 0) := by
  let D : Set E := {x : E | prob.objective x ≤ C₂}
  obtain ⟨Dtilde, hDtilde_comp, hD_sub, _, hDt_ne, δ, _, hDt_thick, hthick_U'⟩ :=
    exists_compact_enlargement_of_sublevel prob.convex_objective hA4 hne hU'_open hDU'
  let V : Set E := Metric.thickening δ D
  have hD_conv : Convex ℝ D := by
    convert prob.convex_objective.convex_le C₂ using 1; ext x; simp [D]
  have hconv_V : ∀ a : Ξ, ConvexOn ℝ V (fun x ↦ prob.F x a) := fun a ↦
    ⟨convex_thickening_of_convex hD_conv δ,
      fun x _ y _ s t hs ht hst ↦ (prob.convex_F a).2 (mem_univ x) (mem_univ y) hs ht hst⟩
  have hN_tend : ∀ ω : Ω, Tendsto (fun k ↦ (run ω).N (k + 1)) atTop atTop := fun ω ↦
    (tendsto_N_atTop_of_pos (hrun ω) hh_pos).1.comp (tendsto_add_atTop_nat 1)
  have hNt_tend : ∀ ω : Ω, Tendsto (fun k ↦ (run ω).Ntilde k) atTop atTop := fun ω ↦
    (tendsto_N_atTop_of_pos (hrun ω) hh_pos).2
  have hulln := ae_tendsto_sublevelError_of_convex_dominated Metric.isOpen_thickening hDtilde_comp
    hDt_thick hDt_ne hG_int hconv_V (fun x _ ↦ (prob.integrable_F x).aemeasurable)
    (fun x hx a ↦ hdom x (hthick_U' hx) a) hX hmap hindep hN_pos hNt_pos hN_tend hNt_tend
  refine ⟨Dtilde, hDtilde_comp, hD_sub, ?_⟩
  filter_upwards [hulln] with ω hω
  refine hω.congr fun k ↦ ?_
  simp only [sublevelError_apply, StochasticOptProblem.objective_apply, hfIter_saa, hfTilde_saa]

/-- **Theorem 3.1 (closed cumulative-ULLN form)**: under
`Papers.arxiv_2103_13651.StochasticOptProblem` with strictly positive `prob.h`, cumulative SAA
samples from a pairwise independent sequence `X`, bounded level sets (`Assumption A4`),
integrable domination on an open superset `U' ⊇ D` (`Assumption A5`), and sublevel containment
`x_k ∈ D` a.s., Shapiro's Convex ULLN proves `Papers.arxiv_2103_13651.sublevelError → 0` a.s.
with no extra error-vanishing hypothesis. -/
theorem ae_exists_cluster_point_isMinOn_cumulative {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (prob : StochasticOptProblem E Ξ) {μ : Measure Ω} {run : Ω → IRNSRun E}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hh_pos : ∀ N : ℕ, 0 < prob.h N)
    {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = prob.P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hN_pos : ∀ ω k, 0 < (run ω).N (k + 1)) (hNt_pos : ∀ ω k, 0 < (run ω).Ntilde k)
    (hfIter_saa : ∀ ω j, (run ω).fIter j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).N j))
    (hfTilde_saa : ∀ ω j,
      (run ω).fTilde j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).Ntilde j))
    {C₂ αBar : ℝ} {U' : Set E} {G : Ξ → ℝ}
    (hA4 : Bornology.IsBounded {x : E | prob.objective x ≤ C₂})
    (hU'_open : IsOpen U') (hDU' : {x : E | prob.objective x ≤ C₂} ⊆ U')
    (hG_int : Integrable G prob.P) (hdom : ∀ x ∈ U', ∀ a : Ξ, |prob.F x a| ≤ G a)
    (hx_in_D : ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ {x : E | prob.objective x ≤ C₂})
    (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ {x : E | prob.objective x ≤ C₂}, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ (run ω).x (φ i)) atTop (𝓝 xStar) ∧
      IsMinOn prob.objective Set.univ xStar := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨ω₀, hω₀⟩ := hx_in_D.exists
  obtain ⟨Dtilde, hDtilde_comp, hD_sub, ht_tend⟩ :=
    ae_tendsto_sublevelError_of_cumulative prob hrun hh_pos hX hmap hindep hN_pos hNt_pos
      hfIter_saa hfTilde_saa hA4 hU'_open hDU' hG_int hdom ⟨(run ω₀).x 0, hω₀ 0⟩
  exact ae_exists_cluster_point_isMinOn (ae_of_all μ hrun)
    (isCompact_sublevel_of_convexOn_isBounded prob.convex_objective hA4)
    hDtilde_comp hD_sub hx_in_D hαBar hα_ge ht_tend

/-- **Theorem 3.2 (closed cumulative-ULLN form)**: under
`Papers.arxiv_2103_13651.StochasticOptProblem` with strictly positive `prob.h`, cumulative SAA
samples from a pairwise independent sequence `X`, bounded level sets (`Assumption A4`),
integrable domination on an open superset `U' ⊇ D` (`Assumption A5`), and sublevel containment
`x_k ∈ D` a.s., every strictly strong accumulation point is a global minimizer almost surely. -/
theorem ae_strictlyStrongCluster_isMinOn_cumulative {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (prob : StochasticOptProblem E Ξ) {μ : Measure Ω} {run : Ω → IRNSRun E}
    (hrun : ∀ ω : Ω, IsIRNSTrajectory prob.h prob.objective (run ω))
    (hh_pos : ∀ N : ℕ, 0 < prob.h N)
    {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = prob.P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hN_pos : ∀ ω k, 0 < (run ω).N (k + 1)) (hNt_pos : ∀ ω k, 0 < (run ω).Ntilde k)
    (hfIter_saa : ∀ ω j, (run ω).fIter j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).N j))
    (hfTilde_saa : ∀ ω j,
      (run ω).fTilde j = saaObjective prob.F (fun i ↦ X i ω) ((run ω).Ntilde j))
    {C₂ αBar : ℝ} {U' : Set E} {G : Ξ → ℝ}
    (hA4 : Bornology.IsBounded {x : E | prob.objective x ≤ C₂})
    (hU'_open : IsOpen U') (hDU' : {x : E | prob.objective x ≤ C₂} ⊆ U')
    (hG_int : Integrable G prob.P) (hdom : ∀ x ∈ U', ∀ a : Ξ, |prob.F x a| ≤ G a)
    (hx_in_D : ∀ᵐ ω ∂μ, ∀ k : ℕ, (run ω).x k ∈ {x : E | prob.objective x ≤ C₂})
    (hαBar : 0 < αBar) (hα_ge : ∀ᵐ ω ∂μ, ∀ k : ℕ, αBar ≤ (run ω).α k) :
    ∀ᵐ ω ∂μ, ∀ xStar : E, IsStrictlyStrongCluster (run ω).x xStar →
      IsMinOn prob.objective Set.univ xStar := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨ω₀, hω₀⟩ := hx_in_D.exists
  obtain ⟨Dtilde, hDtilde_comp, hD_sub, ht_tend⟩ :=
    ae_tendsto_sublevelError_of_cumulative prob hrun hh_pos hX hmap hindep hN_pos hNt_pos
      hfIter_saa hfTilde_saa hA4 hU'_open hDU' hG_int hdom ⟨(run ω₀).x 0, hω₀ 0⟩
  exact ae_strictlyStrongCluster_isMinOn (ae_of_all μ hrun)
    (isCompact_sublevel_of_convexOn_isBounded prob.convex_objective hA4)
    hDtilde_comp hD_sub hx_in_D hαBar hα_ge ht_tend

end ConvergenceTheorems

end Papers.arxiv_2103_13651
