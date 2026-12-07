module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2109_10846.AnalyticModel
public import Papers.arxiv_2109_10846.BoundedPointEvaluation
public import Papers.arxiv_2109_10846.Defs
public import Papers.arxiv_2109_10846.LeftInvertibleBpe

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2109_10846.ProjectionCharacterization
import Papers.arxiv_2109_10846.WeightedShiftBase
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Analytic Bounded Point Evaluations and Shimorin's Analytic Model

Formalization under standard Lean axioms of analytic bounded point evaluations $\mathrm{abpe}(T)$,
Theorems 3.4 and 3.5, Corollary 3.6, and Shimorin's analytic reproducing-kernel model from Section 3
of Shailesh Trivedi, *Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`), together with an explicit infinite-multiplicity counterexample on
$\ell^2(\mathbb{N} \times \mathbb{N})$ with nonempty $\mathrm{int}\,\mathrm{bpe}(T)$ showing the
necessity of the local Bessel bound in Theorem 3.4(iii).

## Main declarations

* `Papers.arxiv_2109_10846.abpe`, `Papers.arxiv_2109_10846.isOpen_abpe`,
  `Papers.arxiv_2109_10846.abpe_subset_bpe`, `Papers.arxiv_2109_10846.subset_abpe_iff`,
  `Papers.arxiv_2109_10846.subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval`,
  `Papers.arxiv_2109_10846.mem_abpe_iff_exists_conjAnalytic_adjoint_modelBpeEval`,
  `Papers.arxiv_2109_10846.mem_abpe_iff_exists_conjAnalytic_biorthogonal`,
  `Papers.arxiv_2109_10846.mem_abpe_iff_exists_conjAnalytic_biorthogonal_of_fintype`
* `Papers.arxiv_2109_10846.IsLeftInvertible`
  `.mem_abpe_iff_exists_open_bddAbove_iSup_norm_projCauchyDualPartialSum`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_abpe`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.eball_inv_spectralRadius_subset_abpe`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.hasSum_adjoint_modelBpeEval_apply`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.shimorinModelToOfKernelEquiv`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.shimorinDiscToOfKernelEquiv`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.inner_modelKernel_eq_of_isAnalyticOperator`,
  `Papers.arxiv_2109_10846.IsLeftInvertible`
  `.modelKernel_eq_orthogonalProjectionOnto_comp_ringInverse`,
  `Papers.arxiv_2109_10846.IsLeftInvertible.ringInverse_one_sub_smul_cauchyDual_notMem_ker`
* `Papers.arxiv_2109_10846.abpeCounterexampleOp`,
  `Papers.arxiv_2109_10846.isLeftInvertible_abpeCounterexampleOp`,
  `Papers.arxiv_2109_10846.hasWanderingSubspaceProperty_abpeCounterexampleOp`,
  `Papers.arxiv_2109_10846.interior_bpe_abpeCounterexampleOp_nonempty`,
  `Papers.arxiv_2109_10846.abpeCounterexampleKerBasis`,
  `Papers.arxiv_2109_10846.one_notMem_abpe_abpeCounterexampleOp`,
  `Papers.arxiv_2109_10846.exists_conjAnalytic_biorthogonal_and_notMem_abpe_abpeCounterexampleOp`

## Source correspondence

* Definition of $\mathrm{abpe}(T)$ (`arXiv:2109.10846v2`, `main.tex`, line 764):
  `abpe`, `isOpen_abpe`, `abpe_subset_bpe`, `subset_abpe_iff`, `mem_abpe_iff`.
* Theorem 3.4 (`arXiv:2109.10846v2`, `main.tex`, lines 768–775):
  `subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval`,
  `mem_abpe_iff_exists_conjAnalytic_adjoint_modelBpeEval`,
  `mem_abpe_iff_exists_conjAnalytic_biorthogonal`,
  `mem_abpe_iff_exists_conjAnalytic_biorthogonal_of_fintype`.
* Theorem 3.5 (`arXiv:2109.10846v2`, `main.tex`, lines 779–785):
  `IsLeftInvertible.mem_abpe_iff_exists_open_bddAbove_iSup_norm_projCauchyDualPartialSum`.
* Corollary 3.6 (`arXiv:2109.10846v2`, `main.tex`, lines 789–791) and
  Shimorin's analytic model (`main.tex`, lines 793–797):
  `IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_abpe`,
  `IsLeftInvertible.eball_inv_spectralRadius_subset_abpe`,
  `IsLeftInvertible.hasSum_adjoint_modelBpeEval_apply`,
  `IsLeftInvertible.shimorinModelToOfKernelEquiv`,
  `IsLeftInvertible.shimorinDiscToOfKernelEquiv`,
  `IsLeftInvertible.inner_modelKernel_eq_of_isAnalyticOperator`,
  `IsLeftInvertible.modelKernel_eq_orthogonalProjectionOnto_comp_ringInverse`.

## Formalization Notes

* Theorem 3.4(iii) (`main.tex`, line 773) requires a uniform local Bessel
  bound for $\{\psi_j(\lambda)\}_{j \in \iota}$ on compact subsets when $\dim \ker T^* = \infty$
  (`mem_abpe_iff_exists_conjAnalytic_biorthogonal`), which holds automatically when `[Finite ι]`
  (`mem_abpe_iff_exists_conjAnalytic_biorthogonal_of_fintype`); on
  $\ell^2(\mathbb{N} \times \mathbb{N})$,
  `exists_conjAnalytic_biorthogonal_and_notMem_abpe_abpeCounterexampleOp` exhibits a
  left-invertible operator with the wandering subspace property and nonempty
  $\mathrm{int}\,\mathrm{bpe}(T)$ admitting conjugate-analytic biorthogonal eigenvectors around
  $1 \notin \mathrm{abpe}(T)$.
* Shimorin's reproducing-kernel formula (`main.tex`, line 795) holds as a sesquilinear form on
  $\ker T^*$ (`IsLeftInvertible.inner_modelKernel_eq_of_isAnalyticOperator`) and at the operator
  level with orthogonal projection $P_{\ker T^*}$ on the left
  (`IsLeftInvertible.modelKernel_eq_orthogonalProjectionOnto_comp_ringInverse`, with
  `IsLeftInvertible.ringInverse_one_sub_smul_cauchyDual_notMem_ker` showing that
  $(I - 0 \cdot T'^*)^{-1} (I - \overline{w} T')^{-1} x \notin \ker T^*$ for $w \ne 0$, $x \ne 0$).
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

section AnalyticBpeDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The set $\mathrm{abpe}(T)$ of *analytic bounded point evaluations* for $T$, defined as the
largest open subset of $\mathrm{bpe}(T)$ on which $\hat{f}(w) = \mathscr{E}_w(f)$ is analytic
for every $f \in \mathscr{H}$ (`main.tex`, line 764). -/
noncomputable def abpe (T : H →L[ℂ] H) : Set ℂ :=
  ⋃₀ {O : Set ℂ | IsOpen O ∧ O ⊆ bpe T ∧
    ∀ f : BpeModelSpace T, AnalyticOnNhd ℂ (fun w ↦ modelBpeEval T w f) O}

/-- Unfolding identity for `abpe`. -/
theorem abpe_def (T : H →L[ℂ] H) :
    abpe T = ⋃₀ {O : Set ℂ | IsOpen O ∧ O ⊆ bpe T ∧
      ∀ f : BpeModelSpace T, AnalyticOnNhd ℂ (fun w ↦ modelBpeEval T w f) O} := by
  rw [abpe]

/-- $\mathrm{abpe}(T)$ is open in $\mathbb{C}$. -/
theorem isOpen_abpe (T : H →L[ℂ] H) : IsOpen (abpe T) := isOpen_sUnion fun _ hO ↦ hO.1

/-- Every analytic bounded point evaluation is a bounded point evaluation:
$\mathrm{abpe}(T) \subseteq \mathrm{bpe}(T)$. -/
theorem abpe_subset_bpe (T : H →L[ℂ] H) : abpe T ⊆ bpe T := sUnion_subset fun _ hO ↦ hO.2.1

/-- For every $f \in \mathscr{H}$, $w \mapsto \mathscr{E}_w(f)$ is analytic on
$\mathrm{abpe}(T)$. -/
theorem analyticOnNhd_modelBpeEval_abpe (T : H →L[ℂ] H) (f : BpeModelSpace T) :
    AnalyticOnNhd ℂ (fun w ↦ modelBpeEval T w f) (abpe T) := fun _ hw ↦ by
  rcases mem_sUnion.mp hw with ⟨O, hO, hwO⟩; exact hO.2.2 f _ hwO

/-- Maximality of $\mathrm{abpe}(T)$: an open set $O$ is contained in $\mathrm{abpe}(T)$ if and
only if $O \subseteq \mathrm{bpe}(T)$ and $w \mapsto \mathscr{E}_w(f)$ is analytic on $O$ for all
$f \in \mathscr{H}$. -/
theorem subset_abpe_iff {T : H →L[ℂ] H} {O : Set ℂ} (hO : IsOpen O) :
    O ⊆ abpe T ↔
      O ⊆ bpe T ∧ ∀ f : BpeModelSpace T, AnalyticOnNhd ℂ (fun w ↦ modelBpeEval T w f) O :=
  ⟨fun hsub ↦ ⟨hsub.trans (abpe_subset_bpe T), fun f w hw ↦
    analyticOnNhd_modelBpeEval_abpe T f w (hsub hw)⟩,
   fun ⟨hbpe, hana⟩ ↦ subset_sUnion_of_mem ⟨hO, hbpe, hana⟩⟩

/-- Neighborhood characterization of membership $w \in \mathrm{abpe}(T)$. -/
theorem mem_abpe_iff (T : H →L[ℂ] H) (w : ℂ) :
    w ∈ abpe T ↔ ∃ O : Set ℂ, IsOpen O ∧ w ∈ O ∧ O ⊆ bpe T ∧
      ∀ f : BpeModelSpace T, AnalyticOnNhd ℂ (fun z ↦ modelBpeEval T z f) O :=
  ⟨fun hw ↦ by rcases mem_sUnion.mp hw with ⟨O, hO, hwO⟩; exact ⟨O, hO.1, hwO, hO.2.1, hO.2.2⟩,
   fun ⟨O, hO, hwO, hbpe, hana⟩ ↦ mem_sUnion.mpr ⟨O, ⟨hO, hbpe, hana⟩, hwO⟩⟩

end AnalyticBpeDef

/-! ### 1. Complex-analytic helper lemmas on Hilbert spaces -/

section ComplexHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma differentiableOn_evalKerPoly
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) (s : Set ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ evalKerPoly T w p) s := by
  have heq : (fun w : ℂ ↦ evalKerPoly T w p) = fun w : ℂ ↦ ∑ n ∈ p.support, w ^ n • p n :=
    funext fun w ↦ by rw [evalKerPoly_def, Finsupp.sum]
  rw [heq]
  exact DifferentiableOn.fun_sum fun n _ ↦ (differentiableOn_id.pow n).smul_const (p n)

private lemma hasDerivAt_star_comp_star {h : ℂ → ℂ} {L z : ℂ} (hh : HasDerivAt h L (star z)) :
    HasDerivAt (fun ζ : ℂ ↦ star (h (star ζ))) (star L) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (star z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_star.tendsto z).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    simp only [mem_compl_iff, mem_singleton_iff] at hζ ⊢
    exact fun h0 ↦ hζ (star_injective h0)
  refine (Filter.Tendsto.comp (continuous_star.tendsto L)
    (Filter.Tendsto.comp hh hstar_tend)).congr fun ζ ↦ ?_
  simp only [Function.comp_apply, slope_def_field, star_div₀, star_sub, star_star]

private lemma analyticOnNhd_star_comp_star {h : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hh : AnalyticOnNhd ℂ h O) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ star (h (star z))) (star ⁻¹' O) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn (hO.preimage continuous_star)]
  exact fun z hz ↦ (hasDerivAt_star_comp_star
    (hh (star z) hz).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt

private lemma circleIntegrable_sub_inv_mul {z₀ c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : c ∈ Metric.ball z₀ ρ) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.sphere z₀ ρ)) :
    CircleIntegrable (fun z : ℂ ↦ (z - c)⁻¹ * φ z) z₀ ρ := by
  refine (ContinuousOn.mul ?_ hφ).circleIntegrable hρ
  refine continuousOn_inv₀.comp (continuousOn_id.sub continuousOn_const) fun z hz ↦ ?_
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_eq_norm] at hc
  intro h0
  rw [Set.mem_singleton_iff, sub_eq_zero] at h0
  subst h0
  linarith

private lemma differentiableAt_of_weak_differentiableOn_of_bdd
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} {z₀ : ℂ}
    (hweak : ∀ f : E, DifferentiableOn ℂ (fun z ↦ ⟪f, g z⟫_ℂ) U)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hball : Metric.closedBall z₀ (2 * R) ⊆ U)
    (hbdd : ∀ z ∈ Metric.closedBall z₀ (2 * R), ‖g z‖ ≤ M) :
    DifferentiableAt ℂ g z₀ := by
  have hcauchy_slope :
      ∀ h₁ ∈ Metric.ball (0 : ℂ) R \ {0}, ∀ h₂ ∈ Metric.ball (0 : ℂ) R \ {0},
        ‖h₁⁻¹ • (g (z₀ + h₁) - g z₀) - h₂⁻¹ • (g (z₀ + h₂) - g z₀)‖ ≤
          (M / R ^ 2) * ‖h₁ - h₂‖ := by
    intro h₁ hh₁ h₂ hh₂
    set d : E := h₁⁻¹ • (g (z₀ + h₁) - g z₀) - h₂⁻¹ • (g (z₀ + h₂) - g z₀)
    have hh₁' : ‖h₁‖ < R := by simpa [Metric.mem_ball] using hh₁.1
    have hh₂' : ‖h₂‖ < R := by simpa [Metric.mem_ball] using hh₂.1
    have hh₁0 : h₁ ≠ 0 := by simpa using hh₁.2
    have hh₂0 : h₂ ≠ 0 := by simpa using hh₂.2
    have hinner : ⟪d, d⟫_ℂ =
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(z₀, 2 * R),
            ⟪d, g z⟫_ℂ * ((h₁ - h₂) / ((z - (z₀ + h₁)) * (z - (z₀ + h₂)) * (z - z₀)))) := by
      have hcont : ContinuousOn (fun z ↦ ⟪d, g z⟫_ℂ) (Metric.closedBall z₀ (2 * R)) :=
        ((hweak d).mono hball).continuousOn
      have hcontS := hcont.mono Metric.sphere_subset_closedBall
      have hdiff : ∀ z ∈ Metric.ball z₀ (2 * R) \ (∅ : Set ℂ),
          DifferentiableAt ℂ (fun ζ ↦ ⟪d, g ζ⟫_ℂ) z := fun z hz ↦ by
        rw [Set.sdiff_empty] at hz
        exact (hweak d).differentiableAt (hU.mem_nhds (hball (Metric.ball_subset_closedBall hz)))
      have hz₀_mem : z₀ ∈ Metric.ball z₀ (2 * R) := by rw [Metric.mem_ball, dist_self]; positivity
      have hz₁_mem : z₀ + h₁ ∈ Metric.ball z₀ (2 * R) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      have hz₂_mem : z₀ + h₂ ∈ Metric.ball z₀ (2 * R) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      have hc₀ :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hz₀_mem hcont hdiff
      have hc₁ :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hz₁_mem hcont hdiff
      have hc₂ :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hz₂_mem hcont hdiff
      simp only [smul_eq_mul] at hc₀ hc₁ hc₂
      have hdd : ⟪d, d⟫_ℂ =
          h₁⁻¹ * (⟪d, g (z₀ + h₁)⟫_ℂ - ⟪d, g z₀⟫_ℂ) -
            h₂⁻¹ * (⟪d, g (z₀ + h₂)⟫_ℂ - ⟪d, g z₀⟫_ℂ) := by
        simp only [d, inner_sub_right, inner_smul_right]
      have hci0 := circleIntegrable_sub_inv_mul (by positivity) hz₀_mem hcontS
      have hci1 := circleIntegrable_sub_inv_mul (by positivity) hz₁_mem hcontS
      have hci2 := circleIntegrable_sub_inv_mul (by positivity) hz₂_mem hcontS
      have hci_diff₁ : CircleIntegrable
          (fun z ↦ h₁⁻¹ * ((z - (z₀ + h₁))⁻¹ * ⟪d, g z⟫_ℂ - (z - z₀)⁻¹ * ⟪d, g z⟫_ℂ))
          z₀ (2 * R) := (hci1.sub hci0).const_mul h₁⁻¹
      have hci_diff₂ : CircleIntegrable
          (fun z ↦ h₂⁻¹ * ((z - (z₀ + h₂))⁻¹ * ⟪d, g z⟫_ℂ - (z - z₀)⁻¹ * ⟪d, g z⟫_ℂ))
          z₀ (2 * R) := (hci2.sub hci0).const_mul h₂⁻¹
      rw [hdd, ← hc₀, ← hc₁, ← hc₂, ← mul_sub, ← circleIntegral.integral_sub hci1 hci0,
        ← mul_sub, ← circleIntegral.integral_sub hci2 hci0, mul_left_comm h₁⁻¹,
        mul_left_comm h₂⁻¹, ← mul_sub, ← circleIntegral.integral_const_mul,
        ← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hci_diff₁ hci_diff₂]
      congr 1
      refine circleIntegral.integral_congr (by positivity) fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hzz₀ : z - z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; linarith
      have hzz₁ : z - (z₀ + h₁) ≠ 0 := fun h0 ↦ by
        have heq : z - z₀ = h₁ := by linear_combination h0
        rw [← heq, hz] at hh₁'; linarith
      have hzz₂ : z - (z₀ + h₂) ≠ 0 := fun h0 ↦ by
        have heq : z - z₀ = h₂ := by linear_combination h0
        rw [← heq, hz] at hh₂'; linarith
      field_simp [hh₁0, hh₂0, hzz₀, hzz₁, hzz₂]; ring
    have hint_bound :
        ‖∮ z in C(z₀, 2 * R),
          ⟪d, g z⟫_ℂ * ((h₁ - h₂) / ((z - (z₀ + h₁)) * (z - (z₀ + h₂)) * (z - z₀)))‖ ≤
        2 * Real.pi * (2 * R) * ((‖d‖ * M) * (‖h₁ - h₂‖ / (R * R * (2 * R)))) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (by positivity) fun z hz ↦ ?_
      have hgz : ‖⟪d, g z⟫_ℂ‖ ≤ ‖d‖ * M := (norm_inner_le_norm d (g z)).trans
        (mul_le_mul_of_nonneg_left (hbdd z (Metric.sphere_subset_closedBall hz)) (norm_nonneg d))
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hz₁_ge : R ≤ ‖z - (z₀ + h₁)‖ := by
        have htri : ‖z - z₀‖ ≤ ‖z - (z₀ + h₁)‖ + ‖h₁‖ := by
          have heq : z - z₀ = z - (z₀ + h₁) + h₁ := by abel
          rw [heq]; exact norm_add_le _ _
        linarith
      have hz₂_ge : R ≤ ‖z - (z₀ + h₂)‖ := by
        have htri : ‖z - z₀‖ ≤ ‖z - (z₀ + h₂)‖ + ‖h₂‖ := by
          have heq : z - z₀ = z - (z₀ + h₂) + h₂ := by abel
          rw [heq]; exact norm_add_le _ _
        linarith
      rw [norm_mul, norm_div, norm_mul, norm_mul, hz]
      exact mul_le_mul hgz (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul (mul_le_mul hz₁_ge hz₂_ge (by positivity) (by positivity)) le_rfl
          (by positivity) (by positivity))) (by positivity) (by positivity)
    have hnorm_sq : ‖d‖ ^ 2 ≤ ‖d‖ * ((M / R ^ 2) * ‖h₁ - h₂‖) := by
      have h1 : ‖d‖ ^ 2 = ‖⟪d, d⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
      rw [h1, hinner, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_real, (by norm_num : ‖(2 : ℂ)‖ = 2),
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hR0 : R ≠ 0 := hR.ne'
      exact (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_eq
        (by field_simp [hpi, hR0])
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0); nlinarith
  let φ : ℂ → E := fun h ↦ h⁻¹ • (g (z₀ + h) - g z₀)
  have hcauchy : Cauchy (Filter.map φ (𝓝[≠] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let C : ℝ := max 1 (M / R ^ 2)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let δ : ℝ := min R (ε / (2 * C))
    have hδ_pos : 0 < δ := lt_min hR (div_pos hε (by positivity))
    refine ⟨φ '' (Metric.ball (0 : ℂ) δ \ {0}),
      Filter.image_mem_map (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) {0}),
      fun _ ⟨h₁, hh₁, h1eq⟩ _ ⟨h₂, hh₂, h2eq⟩ ↦ ?_⟩
    subst h1eq; subst h2eq
    have hh₁R : h₁ ∈ Metric.ball (0 : ℂ) R \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hh₁.1, hh₁.2⟩
    have hh₂R : h₂ ∈ Metric.ball (0 : ℂ) R \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hh₂.1, hh₂.2⟩
    have hh₁δ : ‖h₁‖ < ε / (2 * C) :=
      (by simpa [Metric.mem_ball] using hh₁.1 : ‖h₁‖ < δ).trans_le (min_le_right _ _)
    have hh₂δ : ‖h₂‖ < ε / (2 * C) :=
      (by simpa [Metric.mem_ball] using hh₂.1 : ‖h₂‖ < δ).trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    have hC0 : C ≠ 0 := hC_pos.ne'
    calc
      ‖φ h₁ - φ h₂‖ ≤ (M / R ^ 2) * ‖h₁ - h₂‖ := hcauchy_slope h₁ hh₁R h₂ hh₂R
      _ ≤ C * (‖h₁‖ + ‖h₂‖) :=
        mul_le_mul (le_max_right 1 _) (norm_sub_le h₁ h₂) (norm_nonneg _) hC_pos.le
      _ < C * (ε / (2 * C) + ε / (2 * C)) := by gcongr
      _ = ε := by field_simp [hC0]; ring
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have hsub_tend : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using (continuous_sub_right z₀).tendsto z₀ :
        Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [mem_compl_iff, mem_singleton_iff, sub_eq_zero] at hz ⊢; exact hz
  have hderiv : HasDerivAt g L z₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (Filter.Tendsto.comp hL hsub_tend).congr fun z ↦ ?_
    simp [φ, slope, vsub_eq_sub, add_sub_cancel]
  exact hderiv.differentiableAt

private lemma analyticOnNhd_of_weak_analyticOnNhd_of_bddAbove_compact
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E}
    (hweak : ∀ f : E, AnalyticOnNhd ℂ (fun z ↦ ⟪f, g z⟫_ℂ) U)
    (hbdd : ∀ K : Set ℂ, K ⊆ U → IsCompact K → BddAbove ((fun z ↦ ‖g z‖) '' K)) :
    AnalyticOnNhd ℂ g U := by
  rw [Complex.analyticOnNhd_iff_differentiableOn hU]
  intro z₀ hz₀
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hR : 0 < r / 4 := by positivity
  have hball : Metric.closedBall z₀ (2 * (r / 4)) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨M₀, hM₀⟩ :=
    hbdd (Metric.closedBall z₀ (2 * (r / 4))) hball (isCompact_closedBall z₀ (2 * (r / 4)))
  refine (differentiableAt_of_weak_differentiableOn_of_bdd hU
    (fun f ↦ (hweak f).differentiableOn) hR (le_max_left 0 M₀) hball fun z hz ↦
      (hM₀ ⟨z, hz, rfl⟩).trans (le_max_right 0 M₀)).differentiableWithinAt

end ComplexHelpers

/-! ### 2. Characterizations of $\mathrm{abpe}(T)$ (Theorem 3.4) -/

section AnalyticBpeChar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.4(i) (`arXiv:2109.10846v2`).** For an open set $O \subseteq \mathrm{bpe}(T)$,
$O \subseteq \mathrm{abpe}(T)$ if and only if $w \mapsto \|\mathscr{E}_w^*\|$ is bounded on
every compact subset of $O$. -/
theorem subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {O : Set ℂ} (hO : IsOpen O) (hObpe : O ⊆ bpe T) :
    O ⊆ abpe T ↔
      ∀ K : Set ℂ, K ⊆ O → IsCompact K →
        BddAbove ((fun w ↦ ‖(modelBpeEval T w).adjoint‖) '' K) := by
  rw [subset_abpe_iff hO]
  refine ⟨fun ⟨_, hana⟩ K hKO hK ↦ ?_, fun hbdd ↦ ⟨hObpe, fun f ↦ ?_⟩⟩
  · have hpt : ∀ f : BpeModelSpace T,
        BddAbove (Set.range fun w : K ↦ ‖modelBpeEval T w.1 f‖) := fun f ↦ by
      obtain ⟨C, hC⟩ := hK.bddAbove_image ((hana f).continuousOn.mono hKO).norm
      exact ⟨C, by rintro _ ⟨⟨w, hwK⟩, rfl⟩; exact hC ⟨w, hwK, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus fun f ↦ let ⟨C, hC⟩ := hpt f; ⟨C, fun w ↦ hC ⟨w, rfl⟩⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨w, hwK, rfl⟩
    dsimp only; rw [ContinuousLinearMap.adjoint.norm_map]; exact hC ⟨w, hwK⟩
  · rw [Complex.analyticOnNhd_iff_differentiableOn hO]
    have hdense : DenseRange
        (fun p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap) ↦
          UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T p)) := by
      have heq :
          (fun p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap) ↦
            UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T p)) =
          ⇑(bpeModelUnitary hT hint) ∘ evalOpKerPoly T := funext fun p ↦ by simp
      rw [heq]
      exact (bpeModelUnitary hT hint).surjective.denseRange.comp
        ((denseRange_evalOpKerPoly_iff T).mpr hT) (bpeModelUnitary hT hint).continuous
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense f)
    choose seq hseq_eq using hu_mem
    let g : ℕ → BpeModelSpace T := fun n ↦
      UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (KerPolyOnBpe.ofPoly T (seq n))
    have hseq : Tendsto g atTop (𝓝 f) := hu_tend.congr fun n ↦ (hseq_eq n).symm
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w ↦ modelBpeEval T w (g n)) O := fun n ↦
      (differentiableOn_evalKerPoly T (seq n) O).congr fun w hw ↦
        modelBpeEval_toCompl_ofPoly hint (by rw [modelBpe_eq_bpe hint]; exact hObpe hw) (seq n)
    have hunif : TendstoLocallyUniformlyOn (fun n w ↦ modelBpeEval T w (g n))
        (fun w ↦ modelBpeEval T w f) atTop O := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hO]
      intro K hKO hK
      obtain ⟨M₀, hM₀⟩ := hbdd K hKO hK
      let M : ℝ := max 1 M₀
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq (ε / M) (div_pos hε hM_pos)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn w hwK
      rw [dist_eq_norm, ← map_sub]
      have hnorm_w : ‖modelBpeEval T w‖ ≤ M := by
        rw [← ContinuousLinearMap.adjoint.norm_map]
        exact (hM₀ ⟨w, hwK, rfl⟩).trans (le_max_right 1 M₀)
      have hdist : ‖f - g n‖ < ε / M := by simpa [dist_eq_norm, norm_sub_rev] using hN n hn
      exact ((modelBpeEval T w).le_opNorm _).trans_lt
        ((mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left hdist hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')))
    exact hunif.differentiableOn (Eventually.of_forall hF_diff) hO

/-- **Theorem 3.4(ii) (`arXiv:2109.10846v2`).** $w \in \mathrm{abpe}(T)$ if and only if there
exists an open neighborhood $O \subseteq \mathrm{bpe}(T)$ of $w$ such that $\lambda \mapsto
\mathscr{E}_\lambda^* x$ is conjugate analytic on $O$ for every $x \in \ker T^*$. -/
theorem mem_abpe_iff_exists_conjAnalytic_adjoint_modelBpeEval
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    (w : ℂ) :
    w ∈ abpe T ↔ ∃ O : Set ℂ, IsOpen O ∧ w ∈ O ∧ O ⊆ bpe T ∧
      ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
        AnalyticOnNhd ℂ (fun z ↦ (modelBpeEval T (star z)).adjoint x) (star ⁻¹' O) := by
  constructor
  · intro hw
    refine ⟨abpe T, isOpen_abpe T, hw, abpe_subset_bpe T, fun x ↦ ?_⟩
    refine analyticOnNhd_of_weak_analyticOnNhd_of_bddAbove_compact
      (continuous_star.isOpen_preimage (abpe T) (isOpen_abpe T)) (fun f ↦ ?_)
      (fun K hK_star hK ↦ ?_)
    · have heq : (fun z : ℂ ↦ ⟪f, (modelBpeEval T (star z)).adjoint x⟫_ℂ) =
          fun z : ℂ ↦ star (⟪x, modelBpeEval T (star z) f⟫_ℂ) :=
        funext fun z ↦ by rw [adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]
      rw [heq]
      exact analyticOnNhd_star_comp_star (isOpen_abpe T) fun u hu ↦
        ((innerSL ℂ x).analyticAt _).comp ((analyticOnNhd_modelBpeEval_abpe T f) u hu)
    · have hK_img : star '' K ⊆ abpe T := by rintro _ ⟨z, hzK, rfl⟩; exact hK_star hzK
      obtain ⟨M₀, hM₀⟩ := ((subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint
        (isOpen_abpe T) (abpe_subset_bpe T)).mp (fun _ h ↦ h)) (star '' K) hK_img
        (hK.image continuous_star)
      refine ⟨M₀ * ‖x‖, ?_⟩
      rintro _ ⟨z, hzK, rfl⟩
      exact ((modelBpeEval T (star z)).adjoint.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hM₀ ⟨star z, ⟨z, hzK, rfl⟩, rfl⟩) (norm_nonneg x))
  · rintro ⟨O, hO, hwO, hObpe, hconj⟩
    refine (subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint hO hObpe).mpr
      (fun K hKO hK ↦ ?_) hwO
    have hpt : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
        BddAbove (Set.range fun u : K ↦ ‖(modelBpeEval T u.1).adjoint x‖) := fun x ↦ by
      have hK_star : star '' K ⊆ star ⁻¹' O := by
        rintro _ ⟨u, huK, rfl⟩; change star (star u) ∈ O; rw [star_star]; exact hKO huK
      obtain ⟨C, hC⟩ := (hK.image continuous_star).bddAbove_image
        (((hconj x).continuousOn.mono hK_star).norm)
      refine ⟨C, ?_⟩
      rintro _ ⟨⟨u, huK⟩, rfl⟩
      have hmem : ‖(modelBpeEval T (star (star u))).adjoint x‖ ≤ C :=
        hC ⟨star u, ⟨u, huK, rfl⟩, rfl⟩
      rwa [star_star] at hmem
    obtain ⟨C, hC⟩ := banach_steinhaus fun x ↦ let ⟨C, hC⟩ := hpt x; ⟨C, fun u ↦ hC ⟨u, rfl⟩⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨u, huK, rfl⟩; exact hC ⟨u, huK⟩

private lemma adjoint_modelShift_adjoint_modelBpeEval
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    (modelShift T).adjoint ((modelBpeEval T w).adjoint x) =
      star w • (modelBpeEval T w).adjoint x := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [adjoint_inner_left, adjoint_inner_left, modelBpeEval_modelShift_apply hT hint hw f,
    inner_smul_right, inner_smul_left, starRingEnd_apply, star_star, adjoint_inner_left]

private lemma hilbertBasis_inner_self {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] {ι : Type*}
    (b : HilbertBasis ι ℂ E₀) (i j : ι) :
    ⟪b j, b i⟫_ℂ = @ite _ (i = j) (Classical.propDecidable _) 1 0 := by
  classical
  rw [← HilbertBasis.repr_apply_apply, b.repr_self, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma hilbertBasis_norm_le_of_tsum_inner_sq_le {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] {ι : Type*}
    (b : HilbertBasis ι ℂ E₀) (y : E₀) {M : ℝ} (hM : 0 ≤ M)
    (h : (∑' j : ι, ‖⟪b j, y⟫_ℂ‖ ^ 2) ≤ M ^ 2) :
    ‖y‖ ≤ M := by
  have hsq : ‖y‖ ^ 2 ≤ M ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hlp
    rw [hlp, tsum_congr fun j ↦ by rw [HilbertBasis.repr_apply_apply]]
    exact h
  exact (Real.sqrt_sq (norm_nonneg y)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hM))

private lemma bessel_adjoint_modelBpeEval
    {T : H →L[ℂ] H} {ι : Type*}
    (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap))
    (lam : ℂ) {M : ℝ} (hnorm : ‖(modelBpeEval T lam).adjoint‖ ≤ M)
    (f : BpeModelSpace T) :
    Summable (fun j : ι ↦ ‖⟪f, (modelBpeEval T lam).adjoint (b j)⟫_ℂ‖ ^ 2) ∧
      (∑' j : ι, ‖⟪f, (modelBpeEval T lam).adjoint (b j)⟫_ℂ‖ ^ 2) ≤ M ^ 2 * ‖f‖ ^ 2 := by
  set y : ↥(LinearMap.ker T.adjoint.toLinearMap) := modelBpeEval T lam f
  have hterm : ∀ j : ι, ‖⟪f, (modelBpeEval T lam).adjoint (b j)⟫_ℂ‖ ^ 2 = ‖b.repr y j‖ ^ 2 :=
    fun j ↦ by rw [HilbertBasis.repr_apply_apply, adjoint_inner_right, ← inner_conj_symm,
      RCLike.norm_conj]
  refine ⟨?_, ?_⟩
  · rw [summable_congr hterm]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (b.repr y).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  · have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr y)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr.norm_map] at hlp
    rw [tsum_congr hterm, ← hlp]
    have hy_le : ‖y‖ ≤ M * ‖f‖ := ((modelBpeEval T lam).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map _).symm.trans_le hnorm) (norm_nonneg f))
    exact (pow_le_pow_left₀ (norm_nonneg _) hy_le 2).trans_eq (by ring)

private lemma eq_adjoint_modelBpeEval_of_inner_evalOpKerPoly
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {w : ℂ} (hw : w ∈ bpe T) (x : ↥(LinearMap.ker T.adjoint.toLinearMap))
    (φ : BpeModelSpace T)
    (h : ∀ p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap),
      ⟪φ, bpeModelUnitary hT hint (evalOpKerPoly T p)⟫_ℂ = ⟪x, evalKerPoly T w p⟫_ℂ) :
    φ = (modelBpeEval T w).adjoint x := by
  refine ext_inner_left ℂ fun f ↦ ?_
  have hdense : DenseRange (⇑(bpeModelUnitary hT hint) ∘ evalOpKerPoly T) :=
    (bpeModelUnitary hT hint).surjective.denseRange.comp
      ((denseRange_evalOpKerPoly_iff T).mpr hT) (bpeModelUnitary hT hint).continuous
  have heq : (fun y : BpeModelSpace T ↦ ⟪y, φ⟫_ℂ) =
      (fun y : BpeModelSpace T ↦ ⟪y, (modelBpeEval T w).adjoint x⟫_ℂ) := by
    refine hdense.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext fun p ↦ ?_)
    simp only [Function.comp_apply]
    rw [← inner_conj_symm, h p, ← hT.bpeEval_evalOpKerPoly hw p,
      ← modelBpeEval_bpeModelUnitary hT hint hw, ← adjoint_inner_left, ← inner_conj_symm]
    exact starRingEnd_self_apply _
  exact congr_fun heq f

/-- **Theorem 3.4(iii) (general orthonormal basis).** Given a Hilbert
basis $\{x_j\}_{j \in \iota}$ of $\ker T^*$, $w \in \mathrm{abpe}(T)$ if and only if there exist
an open neighborhood $O$ of $w$ and conjugate analytic maps $\psi_j : O \to \mathscr{H}$ satisfying
$\psi_j(\lambda) \in \ker(\mathscr{M}_z^* - \overline{\lambda} I)$,
$\langle \psi_j(\lambda), U x_i \rangle = \delta_{ij}$, and local Bessel boundedness on compact
subsets of $O$. -/
theorem mem_abpe_iff_exists_conjAnalytic_biorthogonal
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {ι : Type*} (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap)) (w : ℂ) :
    w ∈ abpe T ↔ ∃ (O : Set ℂ) (ψ : ι → ℂ → BpeModelSpace T),
      IsOpen O ∧ w ∈ O ∧
      (∀ j : ι, AnalyticOnNhd ℂ (fun z ↦ ψ j (star z)) (star ⁻¹' O)) ∧
      (∀ lam ∈ O, ∀ j : ι,
        ψ j lam ∈ LinearMap.ker
          ((modelShift T).adjoint - star lam • ContinuousLinearMap.id ℂ _).toLinearMap) ∧
      (∀ lam ∈ O, ∀ i j : ι,
        ⟪ψ j lam, bpeModelUnitary hT hint (b i : H)⟫_ℂ =
          @ite _ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ K : Set ℂ, K ⊆ O → IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ lam ∈ K, ∀ f : BpeModelSpace T,
          Summable (fun j : ι ↦ ‖⟪f, ψ j lam⟫_ℂ‖ ^ 2) ∧
          (∑' j : ι, ‖⟪f, ψ j lam⟫_ℂ‖ ^ 2) ≤ C * ‖f‖ ^ 2) := by
  classical
  constructor
  · intro hw
    rcases (mem_abpe_iff_exists_conjAnalytic_adjoint_modelBpeEval hT hint w).mp hw with
      ⟨O₀, hO₀, hwO₀, hO₀bpe, hconj⟩
    refine ⟨O₀, fun j lam ↦ (modelBpeEval T lam).adjoint (b j), hO₀, hwO₀,
      fun j ↦ by convert hconj (b j), fun lam hlam j ↦ ?_, fun lam hlam i j ↦ ?_,
      fun K hKO hK ↦ ?_⟩
    · rw [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply, id_apply, sub_eq_zero]
      exact adjoint_modelShift_adjoint_modelBpeEval hT hint (hO₀bpe hlam) (b j)
    · rw [adjoint_inner_left, modelBpeEval_bpeModelUnitary hT hint (hO₀bpe hlam) (b i : H),
        hT.bpeEval_coe_ker (hO₀bpe hlam) (b i)]
      exact hilbertBasis_inner_self b i j
    · have hO₀_abpe : O₀ ⊆ abpe T := fun lam hlam ↦
        (mem_abpe_iff_exists_conjAnalytic_adjoint_modelBpeEval hT hint lam).mpr
          ⟨O₀, hO₀, hlam, hO₀bpe, hconj⟩
      obtain ⟨M₀, hM₀⟩ := ((subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint hO₀
        hO₀bpe).mp hO₀_abpe) K hKO hK
      refine ⟨max 0 M₀ ^ 2, sq_nonneg _, fun lam hlam f ↦
        bessel_adjoint_modelBpeEval b lam ((hM₀ ⟨lam, hlam, rfl⟩).trans (le_max_right 0 M₀)) f⟩
  · rintro ⟨O, ψ, hO, hwO, _, hker, hbi, hbessel⟩
    have hpow_basis : ∀ lam ∈ O, ∀ (k : ℕ) (i j : ι),
        ⟪ψ j lam, bpeModelUnitary hT hint ((T ^ k) (b i : H))⟫_ℂ =
          lam ^ k * @ite _ (i = j) (Classical.propDecidable _) 1 0 := by
      intro lam hlam k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, one_apply_eq_self, hbi lam hlam i j]; exact (one_mul _).symm
      | succ k ih =>
        intro i j
        rw [pow_succ', mul_apply_eq_comp, ← modelShift_bpeModelUnitary hT hint,
          ← adjoint_inner_left]
        have h1 : (modelShift T).adjoint (ψ j lam) = star lam • ψ j lam := by
          have hk := hker lam hlam j
          rwa [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply, id_apply, sub_eq_zero] at hk
        rw [h1, inner_smul_left, starRingEnd_apply, star_star, ih i j, pow_succ', mul_assoc]
    have hpow_ker : ∀ lam ∈ O, ∀ (k : ℕ) (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) (j : ι),
        ⟪ψ j lam, bpeModelUnitary hT hint ((T ^ k) (x : H))⟫_ℂ = lam ^ k * ⟪b j, x⟫_ℂ := by
      intro lam hlam k x j
      let L : ↥(LinearMap.ker T.adjoint.toLinearMap) →L[ℂ] ℂ :=
        (innerSL ℂ (ψ j lam)).comp
          ((bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap.comp
            ((T ^ k).comp (LinearMap.ker T.adjoint.toLinearMap).subtypeL))
      have hhas' : HasSum
          (fun i : ι ↦ b.repr x i * (lam ^ k * @ite _ (i = j) (Classical.propDecidable _) 1 0))
          ⟪ψ j lam, bpeModelUnitary hT hint ((T ^ k) (x : H))⟫_ℂ :=
        (L.hasSum (b.hasSum_repr x)).congr_fun fun i ↦ by
          rw [map_smul, smul_eq_mul]; congr 1
          dsimp only [L, Function.comp_apply, comp_apply, Submodule.coe_subtypeL,
            Submodule.coe_subtype, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry]
          rw [innerSL_apply_apply, hpow_basis lam hlam k i j]
      have hgj : b.repr x j * (lam ^ k * @ite _ (j = j) (Classical.propDecidable _) 1 0) =
          lam ^ k * ⟪b j, x⟫_ℂ := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, HilbertBasis.repr_apply_apply,
          mul_comm]
      exact hhas'.unique (hgj ▸ hasSum_single j fun i hij ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero, mul_zero])
    have hpoly : ∀ lam ∈ O, ∀ (p : ℕ →₀ ↥(LinearMap.ker T.adjoint.toLinearMap)) (j : ι),
        ⟪ψ j lam, bpeModelUnitary hT hint (evalOpKerPoly T p)⟫_ℂ =
          ⟪b j, evalKerPoly T lam p⟫_ℂ := fun lam hlam p j ↦ by
      rw [evalOpKerPoly_def, evalKerPoly_def, Finsupp.sum, Finsupp.sum, map_sum,
        inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpow_ker lam hlam k (p k) j, inner_smul_right]
    have hObpe : O ⊆ bpe T := by
      intro lam hlam
      obtain ⟨C, hC0, hC⟩ := hbessel {lam} (singleton_subset_iff.mpr hlam) isCompact_singleton
      let M : ℝ := max 1 (Real.sqrt C)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      rw [mem_bpe_iff, isBoundedPointEvaluation_def]
      refine ⟨M, hM_pos, fun p ↦ hilbertBasis_norm_le_of_tsum_inner_sq_le b (evalKerPoly T lam p)
        (mul_nonneg hM_pos.le (norm_nonneg _)) ?_⟩
      have hterm1 : ∀ j : ι,
          ‖⟪b j, evalKerPoly T lam p⟫_ℂ‖ ^ 2 =
            ‖⟪bpeModelUnitary hT hint (evalOpKerPoly T p), ψ j lam⟫_ℂ‖ ^ 2 := fun j ↦ by
        rw [← hpoly lam hlam p j, ← inner_conj_symm, RCLike.norm_conj]
      rw [tsum_congr hterm1]
      have hCM : C ≤ M ^ 2 :=
        (Real.sq_sqrt hC0).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1 _) 2)
      exact (hC lam (mem_singleton lam) (bpeModelUnitary hT hint (evalOpKerPoly T p))).2.trans
        ((by rw [(bpeModelUnitary hT hint).norm_map]; gcongr :
          C * ‖bpeModelUnitary hT hint (evalOpKerPoly T p)‖ ^ 2 ≤ M ^ 2 * ‖evalOpKerPoly T p‖ ^ 2
          ).trans_eq (by ring))
    have hψ_eq : ∀ lam ∈ O, ∀ j : ι, ψ j lam = (modelBpeEval T lam).adjoint (b j) :=
      fun lam hlam j ↦ eq_adjoint_modelBpeEval_of_inner_evalOpKerPoly hT hint (hObpe hlam)
        (b j) (ψ j lam) fun p ↦ hpoly lam hlam p j
    refine (subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint hO hObpe).mpr
      (fun K hKO hK ↦ ?_) hwO
    obtain ⟨C, hC0, hC⟩ := hbessel K hKO hK
    refine ⟨Real.sqrt C, ?_⟩
    rintro _ ⟨lam, hlamK, rfl⟩
    dsimp only; rw [ContinuousLinearMap.adjoint.norm_map]
    refine opNorm_le_bound _ (Real.sqrt_nonneg C) fun f ↦
      hilbertBasis_norm_le_of_tsum_inner_sq_le b (modelBpeEval T lam f)
        (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f)) ?_
    have hterm2 : ∀ j : ι,
        ‖⟪b j, modelBpeEval T lam f⟫_ℂ‖ ^ 2 = ‖⟪f, ψ j lam⟫_ℂ‖ ^ 2 := fun j ↦ by
      rw [hψ_eq lam (hKO hlamK) j, adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
    rw [tsum_congr hterm2]
    exact (hC lam hlamK f).2.trans_eq (by rw [mul_pow, Real.sq_sqrt hC0])

/-- **Theorem 3.4(iii) (finite-dimensional $\ker T^*$).** When
$\ker T^*$ has a finite orthonormal basis $\{x_1, \dots, x_d\}$, the local Bessel bound is
automatic. -/
theorem mem_abpe_iff_exists_conjAnalytic_biorthogonal_of_fintype
    {T : H →L[ℂ] H} (hT : HasWanderingSubspaceProperty T) (hint : (interior (bpe T)).Nonempty)
    {ι : Type*} [Finite ι] (b : HilbertBasis ι ℂ ↥(LinearMap.ker T.adjoint.toLinearMap))
    (w : ℂ) :
    w ∈ abpe T ↔ ∃ (O : Set ℂ) (ψ : ι → ℂ → BpeModelSpace T),
      IsOpen O ∧ w ∈ O ∧
      (∀ j : ι, AnalyticOnNhd ℂ (fun z ↦ ψ j (star z)) (star ⁻¹' O)) ∧
      (∀ lam ∈ O, ∀ j : ι,
        ψ j lam ∈ LinearMap.ker
          ((modelShift T).adjoint - star lam • ContinuousLinearMap.id ℂ _).toLinearMap) ∧
      (∀ lam ∈ O, ∀ i j : ι,
        ⟪ψ j lam, bpeModelUnitary hT hint (b i : H)⟫_ℂ =
          @ite _ (i = j) (Classical.propDecidable _) 1 0) := by
  have := Fintype.ofFinite ι
  rw [mem_abpe_iff_exists_conjAnalytic_biorthogonal hT hint b w]
  refine ⟨fun ⟨O, ψ, hO, hwO, hconj, hker, hbi, _⟩ ↦ ⟨O, ψ, hO, hwO, hconj, hker, hbi⟩,
    fun ⟨O, ψ, hO, hwO, hconj, hker, hbi⟩ ↦ ⟨O, ψ, hO, hwO, hconj, hker, hbi, fun K hKO hK ↦ ?_⟩⟩
  have hbound_j : ∀ j : ι, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ lam ∈ K, ‖ψ j lam‖ ≤ Mj := fun j ↦ by
    have hK_star : star '' K ⊆ star ⁻¹' O := by
      rintro _ ⟨lam, hlamK, rfl⟩; change star (star lam) ∈ O; rw [star_star]; exact hKO hlamK
    obtain ⟨M₀, hM₀⟩ := (hK.image continuous_star).bddAbove_image
      (((hconj j).continuousOn.mono hK_star).norm)
    refine ⟨max 0 M₀, le_max_left 0 M₀, fun lam hlamK ↦ ?_⟩
    have hmem : ‖ψ j (star (star lam))‖ ≤ M₀ := hM₀ ⟨star lam, ⟨lam, hlamK, rfl⟩, rfl⟩
    rw [star_star] at hmem
    exact hmem.trans (le_max_right 0 M₀)
  choose M hM0 hM using hbound_j
  refine ⟨∑ j : ι, M j ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg (M j), fun lam hlamK f ↦
    ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : ‖⟪f, ψ j lam⟫_ℂ‖ ≤ M j * ‖f‖ :=
    (norm_inner_le_norm f (ψ j lam)).trans
      ((mul_le_mul_of_nonneg_left (hM j lam hlamK) (norm_nonneg f)).trans_eq (mul_comm _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)

end AnalyticBpeChar

/-! ### 3. Left-invertible operators, Corollary 3.6, and Shimorin's model -/

section LeftInvertibleAnalyticBpe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.5 (`arXiv:2109.10846v2`).** For a left-invertible operator $T$ with the
wandering subspace property, $u \in \mathrm{abpe}(T)$ if and only if there exists an open
neighborhood $O \subseteq \mathrm{bpe}(T)$ of $u$ such that
$w \mapsto \sup_{n \in \mathbb{N}} \|P_{\mathcal{M}_n} S_n(w)|_{\ker T^*}\|$ is bounded on
compact subsets of $O$. -/
theorem IsLeftInvertible.mem_abpe_iff_exists_open_bddAbove_iSup_norm_projCauchyDualPartialSum
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) (u : ℂ) :
    u ∈ abpe T ↔ ∃ O : Set ℂ, IsOpen O ∧ u ∈ O ∧ O ⊆ bpe T ∧
      ∀ K : Set ℂ, K ⊆ O → IsCompact K →
        BddAbove ((fun w ↦ ⨆ n : ℕ, ‖projCauchyDualPartialSum T w n‖) '' K) := by
  have hint := hleft.interior_bpe_nonempty hT
  constructor
  · intro hu
    refine ⟨abpe T, isOpen_abpe T, hu, abpe_subset_bpe T, fun K hKO hK ↦ ?_⟩
    obtain ⟨M, hM⟩ := ((subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint
      (isOpen_abpe T) (abpe_subset_bpe T)).mp (fun _ h ↦ h)) K hKO hK
    refine ⟨M, ?_⟩; rintro _ ⟨w, hwK, rfl⟩; dsimp only
    rw [← hleft.norm_adjoint_bpeEval_eq_iSup hT (abpe_subset_bpe T (hKO hwK)),
      ← norm_adjoint_modelBpeEval_eq_norm_adjoint_bpeEval hT hint (abpe_subset_bpe T (hKO hwK))]
    exact hM ⟨w, hwK, rfl⟩
  · rintro ⟨O, hO, huO, hObpe, hbdd⟩
    refine (subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint hO hObpe).mpr
      (fun K hKO hK ↦ ?_) huO
    obtain ⟨M, hM⟩ := hbdd K hKO hK
    refine ⟨M, ?_⟩; rintro _ ⟨w, hwK, rfl⟩; dsimp only
    rw [norm_adjoint_modelBpeEval_eq_norm_adjoint_bpeEval hT hint (hObpe (hKO hwK)),
      hleft.norm_adjoint_bpeEval_eq_iSup hT (hObpe (hKO hwK))]
    exact hM ⟨w, hwK, rfl⟩

/-- **Corollary 3.6 (first part).** For a left-invertible operator $T$ with the
wandering subspace property, $\mathbb{D}(0, r) \subseteq \mathrm{abpe}(T)$ where
$r = \inf_{x \in \ker T^*} r_{T'}(x)^{-1}$. -/
theorem IsLeftInvertible.eball_invLocalSpectralRadiusInf_subset_abpe
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) :
    Metric.eball (0 : ℂ) (invLocalSpectralRadiusInf T) ⊆ abpe T := by
  have hint := hleft.interior_bpe_nonempty hT
  have hGbpe := hleft.eball_invLocalSpectralRadiusInf_subset_bpe hT
  refine (subset_abpe_iff_bddAbove_norm_adjoint_modelBpeEval hT hint Metric.isOpen_eball hGbpe).mpr
    fun K hKG hK ↦ ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨w₀, hw₀K, hmax⟩ := hK.exists_isMaxOn hKne continuous_nnNorm.continuousOn
    have hw₀G := hKG hw₀K; rw [Metric.mem_eball, edist_zero_right] at hw₀G
    have hpt : ∀ x : ↥(LinearMap.ker T.adjoint.toLinearMap),
        BddAbove (Set.range fun u : K ↦ ‖(bpeEval T u.1).adjoint x‖) := fun x ↦ by
      have hlt : (‖w₀‖₊ : ℝ≥0∞) < (localSpectralRadius (cauchyDual T) (x : H))⁻¹ := by
        rw [invLocalSpectralRadiusInf_def] at hw₀G
        exact lt_of_lt_of_le hw₀G (iInf_le (fun y : ↥(LinearMap.ker T.adjoint.toLinearMap) ↦
          (localSpectralRadius (cauchyDual T) (y : H))⁻¹) x)
      have hsumm_norm : Summable (fun n : ℕ ↦ ‖w₀‖ ^ n * ‖((cauchyDual T) ^ n) (x : H)‖) := by
        simpa [coe_nnNorm] using summable_pow_mul_norm_of_lt_inv_localSpectralRadius hlt
      refine ⟨∑' n : ℕ, ‖w₀‖ ^ n * ‖((cauchyDual T) ^ n) (x : H)‖, ?_⟩
      rintro _ ⟨⟨u, huK⟩, rfl⟩
      have hhas := hleft.hasSum_adjoint_bpeEval_apply hT (hKG huK) x
      have hle_w₀ : ‖u‖ ≤ ‖w₀‖ := by exact_mod_cast (show ‖u‖₊ ≤ ‖w₀‖₊ from hmax huK)
      have hsumm_u : Summable (fun n : ℕ ↦ ‖star u ^ n • ((cauchyDual T) ^ n) (x : H)‖) :=
        hsumm_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_smul, norm_pow, norm_star]; gcongr
      calc
        ‖(bpeEval T u).adjoint x‖ ≤ ∑' n : ℕ, ‖star u ^ n • ((cauchyDual T) ^ n) (x : H)‖ := by
          rw [← hhas.tsum_eq]; exact norm_tsum_le_tsum_norm hsumm_u
        _ ≤ ∑' n : ℕ, ‖w₀‖ ^ n * ‖((cauchyDual T) ^ n) (x : H)‖ :=
          hsumm_u.tsum_le_tsum (fun n ↦ by rw [norm_smul, norm_pow, norm_star]; gcongr) hsumm_norm
    obtain ⟨C, hC⟩ := banach_steinhaus fun x ↦ let ⟨C, hC⟩ := hpt x; ⟨C, fun u ↦ hC ⟨u, rfl⟩⟩
    refine ⟨C, ?_⟩; rintro _ ⟨u, huK, rfl⟩; dsimp only
    rw [norm_adjoint_modelBpeEval_eq_norm_adjoint_bpeEval hT hint (hGbpe (hKG huK))]
    exact hC ⟨u, huK⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; simp

/-- **Corollary 3.6 (second part).** In particular,
$\mathbb{D}(0, r(T')^{-1}) \subseteq \mathrm{abpe}(T)$. -/
theorem IsLeftInvertible.eball_inv_spectralRadius_subset_abpe
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) :
    Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ ⊆ abpe T := by
  refine Subset.trans (Metric.eball_subset_eball ?_)
    (hleft.eball_invLocalSpectralRadiusInf_subset_abpe hT)
  rw [invLocalSpectralRadiusInf_def]
  exact le_iInf fun x ↦ ENNReal.inv_le_inv.mpr
    (localSpectralRadius_le_spectralRadius (cauchyDual T) (x : H))

/-- **Corollary 3.6 (power-series expansion on $\mathscr{H}$).** For every
$w \in \mathbb{D}(0, r)$ and $x \in \ker T^*$,
$\mathscr{E}_w^* x = \sum_{n=0}^\infty \overline{w}^n U(T'^n x)$. -/
theorem IsLeftInvertible.hasSum_adjoint_modelBpeEval_apply
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (invLocalSpectralRadiusInf T))
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    HasSum
      (fun n : ℕ ↦
        star w ^ n •
          bpeModelUnitary hT (hleft.interior_bpe_nonempty hT) (((cauchyDual T) ^ n) (x : H)))
      ((modelBpeEval T w).adjoint x) := by
  have hint := hleft.interior_bpe_nonempty hT
  rw [adjoint_modelBpeEval_apply hT hint (hleft.eball_invLocalSpectralRadiusInf_subset_bpe hT hw) x]
  exact ((bpeModelUnitary hT hint).toLinearIsometry.toContinuousLinearMap.hasSum
    (hleft.hasSum_adjoint_bpeEval_apply hT hw x)).congr_fun fun n ↦ by simp

/-- **Shimorin's analytic model (ORKHS realization, `main.tex`, lines 793–797).** When $T$ is a
left-invertible analytic operator with the wandering subspace property, $\mathscr{H}$ is unitarily
isomorphic to the operator reproducing kernel Hilbert space `RKHS.OfKernel` associated with
$\kappa(z, w) = \mathscr{E}_z \mathscr{E}_w^*$. -/
noncomputable def IsLeftInvertible.shimorinModelToOfKernelEquiv
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) :
    BpeModelSpace T ≃ₗᵢ[ℂ]
      RKHS.OfKernel
        (InnerProductSpace.inducedOperatorKernel (fun w : bpe T ↦ modelBpeEval T w.1)) :=
  bpeModelToOfKernelEquiv hT (hleft.interior_bpe_nonempty hT)
    (hleft.bpeRangeSubmodule_eq_top hT hana)

omit [CompleteSpace H] in
private lemma isUnit_one_sub_smul_of_eball {A : H →L[ℂ] H}
    {c : ℂ} (hc : c ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ A)⁻¹) :
    IsUnit (1 - c • A) := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal] at hc
  exact spectrum.isUnit_one_sub_smul_of_lt_inv_radius hc

private lemma ringInverse_one_sub_smul_cauchyDual_apply_eq_adjoint_bpeEval
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹)
    (x : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    Ring.inverse (1 - star w • cauchyDual T) (x : H) = (bpeEval T w).adjoint x := by
  have hr_le : (spectralRadius ℂ (cauchyDual T))⁻¹ ≤ invLocalSpectralRadiusInf T := by
    rw [invLocalSpectralRadiusInf_def]
    exact le_iInf fun y ↦ ENNReal.inv_le_inv.mpr
      (localSpectralRadius_le_spectralRadius (cauchyDual T) (y : H))
  have hhas := hleft.hasSum_adjoint_bpeEval_apply hT (Metric.eball_subset_eball hr_le hw) x
  set a : ℕ → H := fun n ↦ star w ^ n • ((cauchyDual T ^ n) (x : H))
  have hshift :
      HasSum (fun n ↦ a (n + 1)) ((star w • cauchyDual T) ((bpeEval T w).adjoint x)) :=
    ((star w • cauchyDual T).hasSum hhas).congr_fun fun n ↦ by
      simp only [a, smul_apply, map_smul, pow_succ', mul_apply_eq_comp, smul_smul,
        mul_comm (star w)]
  have hzero : HasSum (fun n ↦ a n - a (n + 1))
      ((1 - star w • cauchyDual T) ((bpeEval T w).adjoint x)) := by
    simpa [sub_apply, one_apply] using hhas.sub hshift
  have hsumm_diff := hhas.summable.sub (hhas.summable.comp_injective (add_left_injective 1))
  have ht : Tendsto (fun n : ℕ ↦ (x : H) - a n) atTop (𝓝 (x : H)) := by
    simpa using tendsto_const_nhds.sub hhas.summable.tendsto_atTop_zero
  have ht_sum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (a k - a (k + 1))) atTop (𝓝 (x : H)) :=
    ht.congr fun n ↦ by rw [Finset.sum_range_sub' a n]; simp [a]
  have htel : HasSum (fun n ↦ a n - a (n + 1)) (x : H) :=
    tendsto_nhds_unique hsumm_diff.hasSum.tendsto_sum_nat ht_sum ▸ hsumm_diff.hasSum
  have hinv_eq : (1 - star w • cauchyDual T) ((bpeEval T w).adjoint x) = x := hzero.unique htel
  have hstar_eb : star w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ := by
    simpa [Metric.mem_eball, edist_zero_right] using hw
  rcases isUnit_one_sub_smul_of_eball hstar_eb with ⟨u, hu⟩
  rw [← hu, Ring.inverse_unit]
  calc
    (u⁻¹).val (x : H) = (u⁻¹).val (u.val ((bpeEval T w).adjoint x)) := by rw [hu, hinv_eq]
    _ = (u⁻¹ * u).val ((bpeEval T w).adjoint x) := rfl
    _ = (bpeEval T w).adjoint x := by simp

private lemma adjoint_pow_eq_pow_adjoint (A : H →L[ℂ] H) (n : ℕ) :
    (A ^ n).adjoint = A.adjoint ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]; ext y
    refine ext_inner_right ℂ fun z ↦ ?_; rw [adjoint_inner_left]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ih, (Commute.self_pow A.adjoint n).eq]

/-- **Shimorin's reproducing-kernel formula (`main.tex`, line 795).** For a left-invertible
analytic operator $T$ with the wandering subspace property and $z, w \in \mathbb{D}(0, r(T')^{-1})$,
$\kappa(z, w) = \mathscr{E}_z \mathscr{E}_w^* = (I - z T'^*)^{-1} (I - \overline{w} T')^{-1}$
on $\ker T^*$. -/
theorem IsLeftInvertible.inner_modelKernel_eq_of_isAnalyticOperator
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {z w : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹)
    (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹)
    (x u : ↥(LinearMap.ker T.adjoint.toLinearMap)) :
    ⟪modelKernel T
        ⟨z, hleft.eball_inv_spectralRadius_subset_bpe hT hz⟩
        ⟨w, hleft.eball_inv_spectralRadius_subset_bpe hT hw⟩ x, u⟫_ℂ =
      ⟪((Ring.inverse (1 - z • (cauchyDual T).adjoint)).comp
          (Ring.inverse (1 - star w • cauchyDual T))) (x : H), (u : H)⟫_ℂ := by
  have hint := hleft.interior_bpe_nonempty hT
  rw [inner_modelKernel_eq,
    adjoint_modelBpeEval_apply hT hint (hleft.eball_inv_spectralRadius_subset_bpe hT hw) x,
    adjoint_modelBpeEval_apply hT hint (hleft.eball_inv_spectralRadius_subset_bpe hT hz) u,
    (bpeModelUnitary hT hint).inner_map_map,
    ← ringInverse_one_sub_smul_cauchyDual_apply_eq_adjoint_bpeEval hleft hT hw x,
    ← ringInverse_one_sub_smul_cauchyDual_apply_eq_adjoint_bpeEval hleft hT hz u]
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T).adjoint)⁻¹ := by
    have hrad : spectralRadius ℂ (cauchyDual T).adjoint = spectralRadius ℂ (cauchyDual T) := by
      have ht1 :=
        spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (cauchyDual T).adjoint
      have ht2 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (cauchyDual T)
      have heq : (fun n : ℕ ↦ (‖(cauchyDual T).adjoint ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) =
          fun n : ℕ ↦ (‖(cauchyDual T) ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) :=
        funext fun n ↦ by rw [← adjoint_pow_eq_pow_adjoint, LinearIsometryEquiv.nnNorm_map]
      rw [heq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    rwa [hrad]
  rcases isUnit_one_sub_smul_of_eball hz_eb with ⟨v, hv⟩
  have hstar_z : star z ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ := by
    simpa [Metric.mem_eball, edist_zero_right] using hz
  rcases isUnit_one_sub_smul_of_eball hstar_z with ⟨v', hv'⟩
  have hadj_v : (v.val : H →L[ℂ] H).adjoint = v'.val := by
    change star v.val = v'.val
    rw [hv, hv', star_sub, star_one, star_smul]
    exact congrArg (1 - star z • ·) (ContinuousLinearMap.adjoint_adjoint (cauchyDual T))
  have hv_inv : (v⁻¹).val.adjoint = (v'⁻¹).val := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun y' ↦ ?_
    rw [adjoint_inner_left]
    have hy' : y' = v.val ((v⁻¹).val y') := by change y' = (v * v⁻¹).val y'; simp
    have hy : y = v'.val ((v'⁻¹).val y) := by change y = (v' * v'⁻¹).val y; simp
    calc
      ⟪y, (v⁻¹).val y'⟫_ℂ = ⟪(v.val).adjoint ((v'⁻¹).val y), (v⁻¹).val y'⟫_ℂ := by
        rw [hadj_v, ← hy]
      _ = ⟪(v'⁻¹).val y, y'⟫_ℂ := by rw [adjoint_inner_left, ← hy']
  rw [← hv, ← hv', Ring.inverse_unit, Ring.inverse_unit, comp_apply, ← hv_inv,
    adjoint_inner_right]

/-- Operator-level form of Shimorin's reproducing-kernel formula (`main.tex`, line 795): for
$z, w \in \mathbb{D}(0, r(T')^{-1})$, $\kappa(z, w) = P_{\ker T^*} (I - z T'^*)^{-1}
(I - \overline{w} T')^{-1}|_{\ker T^*}$. -/
theorem IsLeftInvertible.modelKernel_eq_orthogonalProjectionOnto_comp_ringInverse
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    {z w : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹)
    (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) :
    modelKernel T
        ⟨z, hleft.eball_inv_spectralRadius_subset_bpe hT hz⟩
        ⟨w, hleft.eball_inv_spectralRadius_subset_bpe hT hw⟩ =
      (LinearMap.ker T.adjoint.toLinearMap).orthogonalProjectionOnto.comp
        (((Ring.inverse (1 - z • (cauchyDual T).adjoint)).comp
          (Ring.inverse (1 - star w • cauchyDual T))).comp
          (LinearMap.ker T.adjoint.toLinearMap).subtypeL) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun u ↦ ?_
  rw [hleft.inner_modelKernel_eq_of_isAnalyticOperator hT hz hw x u]
  symm
  rw [Submodule.coe_inner]
  change ⟪(LinearMap.ker T.adjoint.toLinearMap).starProjection
    (((Ring.inverse (1 - z • (cauchyDual T).adjoint)).comp
      (Ring.inverse (1 - star w • cauchyDual T))) (x : H)), (u : H)⟫_ℂ = _
  rw [(LinearMap.ker T.adjoint.toLinearMap).inner_starProjection_left_eq_right,
    (LinearMap.ker T.adjoint.toLinearMap).starProjection_eq_self_iff.mpr u.2]

/-- For any left-invertible operator $T$, any nonzero $w \in \mathbb{D}(0, r(T')^{-1})$, and any
nonzero $x \in \ker T^*$, $(I - 0 \cdot T'^*)^{-1} (I - \overline{w} T')^{-1} x \notin \ker T^*$,
showing that the left projection $P_{\ker T^*}$ in Shimorin's kernel formula cannot be omitted. -/
theorem IsLeftInvertible.ringInverse_one_sub_smul_cauchyDual_notMem_ker
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T)
    {w : ℂ} (hw : w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) (hw0 : w ≠ 0)
    {x : ↥(LinearMap.ker T.adjoint.toLinearMap)} (hx0 : x ≠ 0) :
    ((Ring.inverse (1 - (0 : ℂ) • (cauchyDual T).adjoint)).comp
      (Ring.inverse (1 - star w • cauchyDual T))) (x : H) ∉
        LinearMap.ker T.adjoint.toLinearMap := by
  intro hmem
  set y : H := Ring.inverse (1 - star w • cauchyDual T) (x : H)
  have hcomp : ((Ring.inverse (1 - (0 : ℂ) • (cauchyDual T).adjoint)).comp
      (Ring.inverse (1 - star w • cauchyDual T))) (x : H) = y := by
    rw [comp_apply, zero_smul, sub_zero, Ring.inverse_one]
    rfl
  rw [hcomp] at hmem
  have hstar_eb : star w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ := by
    simpa [Metric.mem_eball, edist_zero_right] using hw
  have hu : IsUnit (1 - star w • cauchyDual T) := isUnit_one_sub_smul_of_eball hstar_eb
  have hy_eq : (1 - star w • cauchyDual T) y = (x : H) := by
    change ((1 - star w • cauchyDual T) * Ring.inverse (1 - star w • cauchyDual T)) (x : H) = _
    rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hadj : T.adjoint ((1 - star w • cauchyDual T) y) = T.adjoint (x : H) :=
    congrArg T.adjoint hy_eq
  have hx_ker : T.adjoint (x : H) = 0 := x.2
  have hy_ker : T.adjoint y = 0 := hmem
  have hT'y : T.adjoint (cauchyDual T y) = y := by
    simpa [comp_apply] using DFunLike.congr_fun hleft.adjoint_comp_cauchyDual y
  rw [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, hT'y, hy_ker, hx_ker,
    zero_sub, neg_eq_zero, smul_eq_zero] at hadj
  have hy0 : y = 0 := hadj.resolve_left (star_ne_zero.mpr hw0)
  rw [hy0, map_zero] at hy_eq
  exact hx0 (Subtype.ext hy_eq.symm)

/-- For a left-invertible analytic operator $T$ with the wandering subspace property, the family
of point evaluations $w \mapsto E_w$ on the open disc $\mathbb{D}(0, r(T')^{-1})$ is
norm-compatible (`main.tex`, lines 793–795). -/
theorem IsLeftInvertible.isNormCompatible_bpeEval_eball
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) :
    InnerProductSpace.IsNormCompatible
      (fun w : Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ ↦ bpeEval T w.1) := by
  rw [InnerProductSpace.isNormCompatible_iff]
  intro x hx
  refine hleft.eq_zero_of_isAnalyticOperator_of_mem_closure_range_eball hT hana ?_
  rw [Submodule.mem_orthogonal']
  let φ : H →L[ℂ] ℂ := innerSL ℂ x
  have hle :
      (⨆ w ∈ Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹,
        LinearMap.range (bpeEval T w).adjoint.toLinearMap).topologicalClosure ≤
        LinearMap.ker φ.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    refine iSup₂_le fun w hw ↦ ?_
    rintro _ ⟨u, rfl⟩
    change ⟪x, (bpeEval T w).adjoint u⟫_ℂ = 0
    rw [adjoint_inner_right, hx ⟨w, hw⟩, inner_zero_left]
  exact fun z hz ↦ hle hz

/-- **Shimorin's analytic model on $\mathbb{D}(0, r(T')^{-1})$ (`main.tex`, lines 793–796).**
For a left-invertible analytic operator $T$ with the wandering subspace property, $x \mapsto
(w \mapsto E_w x)$ is a unitary equivalence from $H$ onto the operator reproducing kernel Hilbert
space `RKHS.OfKernel` on $\mathbb{D}(0, r(T')^{-1})$. -/
noncomputable def IsLeftInvertible.shimorinDiscToOfKernelEquiv
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) :
    H ≃ₗᵢ[ℂ]
      RKHS.OfKernel
        (InnerProductSpace.inducedOperatorKernel
          (fun w : Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ ↦ bpeEval T w.1)) :=
  (hleft.isNormCompatible_bpeEval_eball hT hana).toOfKernelEquiv

@[simp]
theorem IsLeftInvertible.coe_shimorinDiscToOfKernelEquiv_apply
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) (x : H)
    (w : Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) :
    (hleft.shimorinDiscToOfKernelEquiv hT hana x :
        Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ →
          ↥(LinearMap.ker T.adjoint.toLinearMap)) w =
      bpeEval T w.1 x :=
  (hleft.isNormCompatible_bpeEval_eball hT hana).coe_toOfKernelEquiv x w

/-- `shimorinDiscToOfKernelEquiv` intertwines $T$ with multiplication by the coordinate function
$w$ on $\mathbb{D}(0, r(T')^{-1})$ (`main.tex`, lines 793–795). -/
theorem IsLeftInvertible.coe_shimorinDiscToOfKernelEquiv_map_apply
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T)
    (hana : IsAnalyticOperator T) (x : H)
    (w : Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) :
    (hleft.shimorinDiscToOfKernelEquiv hT hana (T x) :
        Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ →
          ↥(LinearMap.ker T.adjoint.toLinearMap)) w =
      w.1 • (hleft.shimorinDiscToOfKernelEquiv hT hana x :
        Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹ →
          ↥(LinearMap.ker T.adjoint.toLinearMap)) w := by
  rw [hleft.coe_shimorinDiscToOfKernelEquiv_apply hT hana,
    hleft.coe_shimorinDiscToOfKernelEquiv_apply hT hana,
    hT.bpeEval_apply_apply (hleft.eball_inv_spectralRadius_subset_bpe hT w.2) x]

/-- Every vector $x \in H$ induces a $\ker T^*$-valued holomorphic function $z \mapsto E_z x$ on
$\mathbb{D}(0, r(T')^{-1})$ (`main.tex`, line 794). -/
theorem IsLeftInvertible.analyticOnNhd_bpeEval_eball
    {T : H →L[ℂ] H} (hleft : IsLeftInvertible T) (hT : HasWanderingSubspaceProperty T) (x : H) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ bpeEval T z x)
      (Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) := by
  have hint := hleft.interior_bpe_nonempty hT
  have hana : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ modelBpeEval T z (bpeModelUnitary hT hint x))
      (Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual T))⁻¹) :=
    (analyticOnNhd_modelBpeEval_abpe T (bpeModelUnitary hT hint x)).mono
      (hleft.eball_inv_spectralRadius_subset_abpe hT)
  refine hana.congr Metric.isOpen_eball fun z hz ↦ ?_
  exact modelBpeEval_bpeModelUnitary hT hint (hleft.eball_inv_spectralRadius_subset_bpe hT hz) x

end LeftInvertibleAnalyticBpe

/-! ### 4. Infinite-multiplicity counterexample to Theorem 3.4(iii) without local Bessel bound -/

section InfiniteMultiplicityAbpeCounterexample

private noncomputable abbrev L2Grid := lp (fun _ : ℕ × ℕ ↦ ℂ) 2

private noncomputable def abpeGridWeight (p : ℕ × ℕ) : ℝ :=
  if p.2 < p.1 then 1 / 2 else 2

private lemma abpeGridWeight_mem_Icc (p : ℕ × ℕ) :
    abpeGridWeight p ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  rw [abpeGridWeight]; split_ifs <;> constructor <;> norm_num

private lemma abpeGridWeight_pos (p : ℕ × ℕ) : 0 < abpeGridWeight p :=
  lt_of_lt_of_le (by norm_num) (abpeGridWeight_mem_Icc p).1

private noncomputable def abpeGridFun (f : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ
  | (_, 0) => 0
  | (k, m + 1) => (abpeGridWeight (k, m) : ℂ) * f (k, m)

private def abpeGridShift : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)

private lemma injective_abpeGridShift : Function.Injective abpeGridShift := fun p q h ↦ by
  cases p; cases q; simp only [abpeGridShift, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 h.2

private lemma abpeGridWeight_mul_norm_sq_le (p : ℕ × ℕ) (z : ℂ) :
    ‖(abpeGridWeight p : ℂ) * z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abpeGridWeight_mem_Icc p
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow]
  have hsq : abpeGridWeight p ^ 2 ≤ 4 := by nlinarith
  nlinarith [sq_nonneg ‖z‖]

private lemma abpeGridFun_summable (f : L2Grid) :
    Summable (fun q : ℕ × ℕ ↦ ‖abpeGridFun f q‖ ^ 2) := by
  refine (injective_abpeGridShift.summable_iff fun ⟨k, n⟩ hq ↦ ?_).mp ?_
  · cases n with
    | zero => simp [abpeGridFun]
    | succ m => exact absurd ⟨(k, m), rfl⟩ hq
  · exact ((lp2_summable_norm_sq f).mul_left 4).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun p ↦
      abpeGridWeight_mul_norm_sq_le p (f p)

private lemma abpeGridFun_tsum_le (f : L2Grid) :
    ∑' q : ℕ × ℕ, ‖abpeGridFun f q‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
  have htsum : (∑' q : ℕ × ℕ, ‖abpeGridFun f q‖ ^ 2) =
      ∑' p : ℕ × ℕ, ‖(abpeGridWeight p : ℂ) * f p‖ ^ 2 := by
    rw [← injective_abpeGridShift.tsum_eq]
    · rfl
    · rintro ⟨k, _ | m⟩ hq
      · simp [Function.mem_support, abpeGridFun] at hq
      · exact ⟨(k, m), rfl⟩
  rw [htsum, mul_pow, lp2_norm_sq_eq_tsum, show (2 : ℝ) ^ 2 = 4 by norm_num, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun p ↦ abpeGridWeight_mul_norm_sq_le p (f p))
    (((lp2_summable_norm_sq f).mul_left 4).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun p ↦
      abpeGridWeight_mul_norm_sq_le p (f p))
    ((lp2_summable_norm_sq f).mul_left 4)

/-- Bounded left-invertible weighted shift on $\ell^2(\mathbb{N} \times \mathbb{N})$ defined by
$S e_{k,m} = \frac{1}{2} e_{k,m+1}$ for $m < k$ and $S e_{k,m} = 2 e_{k,m+1}$ for $m \ge k$. -/
noncomputable def abpeCounterexampleOp :
    lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
  mkLp2Op abpeGridFun
    (fun f g ⟨_, n⟩ ↦ by cases n <;> simp [abpeGridFun, mul_add])
    (fun c f ⟨_, n⟩ ↦ by cases n <;> simp only [abpeGridFun, Pi.smul_apply, smul_eq_mul] <;> ring)
    (fun f ↦ memℓp2_of_summable_norm_sq (abpeGridFun_summable f))
    (fun f ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) (abpeGridFun_tsum_le f))

@[simp] private lemma abpeCounterexampleOp_apply_zero (f : L2Grid) (k : ℕ) :
    abpeCounterexampleOp f (k, 0) = 0 := by simp [abpeCounterexampleOp, abpeGridFun]

@[simp] private lemma abpeCounterexampleOp_apply_succ (f : L2Grid) (k m : ℕ) :
    abpeCounterexampleOp f (k, m + 1) = (abpeGridWeight (k, m) : ℂ) * f (k, m) := by
  simp [abpeCounterexampleOp, abpeGridFun]

private lemma abpeCounterexampleOp_single (k m : ℕ) :
    abpeCounterexampleOp (lp.single 2 (k, m) (1 : ℂ) : L2Grid) =
      (abpeGridWeight (k, m) : ℂ) • (lp.single 2 (k, m + 1) (1 : ℂ) : L2Grid) := by
  refine lp.ext (funext fun ⟨k', n'⟩ ↦ ?_)
  change _ = (abpeGridWeight (k, m) : ℂ) *
    (lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (k, m + 1) 1) (k', n')
  cases n' with
  | zero => simp
  | succ m' => by_cases h : k' = k ∧ m' = m <;> simp [h]

private lemma abpeCounterexampleOp_adjoint_apply (y : L2Grid) (k m : ℕ) :
    (abpeCounterexampleOp.adjoint y) (k, m) = (abpeGridWeight (k, m) : ℂ) * y (k, m + 1) := by
  have h1 : ⟪(lp.single 2 (k, m) (1 : ℂ) : L2Grid), abpeCounterexampleOp.adjoint y⟫_ℂ =
      ⟪abpeCounterexampleOp (lp.single 2 (k, m) (1 : ℂ) : L2Grid), y⟫_ℂ :=
    adjoint_inner_right _ _ _
  rw [lp.inner_single_left, abpeCounterexampleOp_single, inner_smul_left,
    lp.inner_single_left, Complex.conj_ofReal] at h1
  simpa using h1

private noncomputable def abpeInvDiagSeq (p : ℕ × ℕ) : ℂ :=
  ((abpeGridWeight p : ℂ) ^ 2)⁻¹

private lemma abpeCounterexample_diag_props :
    IsLeftInvertible abpeCounterexampleOp ∧
      cauchyDual abpeCounterexampleOp = abpeCounterexampleOp.comp
        (mkDiagLp2Op abpeInvDiagSeq 4 (by norm_num) fun p ↦ by
          obtain ⟨hlo, _⟩ := abpeGridWeight_mem_Icc p
          simp only [abpeInvDiagSeq, norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith) := by
  refine isLeftInvertible_and_cauchyDual_of_diag abpeCounterexampleOp
    (fun p ↦ ((abpeGridWeight p : ℂ) ^ 2)) abpeInvDiagSeq
    4 (by norm_num) _ (fun f ⟨k, m⟩ ↦ ?_) (fun p ↦ ?_)
  · rw [abpeCounterexampleOp_adjoint_apply, abpeCounterexampleOp_apply_succ]; ring
  · have hw := Complex.ofReal_ne_zero.mpr (abpeGridWeight_pos p).ne'
    simp only [abpeInvDiagSeq]; field_simp [hw]

/-- `abpeCounterexampleOp` is left-invertible on $\ell^2(\mathbb{N} \times \mathbb{N})$. -/
theorem isLeftInvertible_abpeCounterexampleOp : IsLeftInvertible abpeCounterexampleOp :=
  abpeCounterexample_diag_props.1

private lemma cauchyDual_abpeCounterexampleOp_apply_succ (g : L2Grid) (k m : ℕ) :
    cauchyDual abpeCounterexampleOp g (k, m + 1) =
      (abpeGridWeight (k, m) : ℂ) * (abpeInvDiagSeq (k, m) * g (k, m)) := by
  rw [abpeCounterexample_diag_props.2, comp_apply, abpeCounterexampleOp_apply_succ,
    mkDiagLp2Op_apply]

private lemma cauchyDual_abpeCounterexampleOp_pow_eq_zero (f : L2Grid) (k m : ℕ) :
    (((cauchyDual abpeCounterexampleOp) ^ (m + 1)) f) (k, m) = 0 := by
  induction m generalizing f with
  | zero =>
    rw [pow_one, abpeCounterexample_diag_props.2, comp_apply, abpeCounterexampleOp_apply_zero]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, cauchyDual_abpeCounterexampleOp_apply_succ, ih,
      mul_zero, mul_zero]

/-- `abpeCounterexampleOp` has the wandering subspace property on
$\ell^2(\mathbb{N} \times \mathbb{N})$. -/
theorem hasWanderingSubspaceProperty_abpeCounterexampleOp :
    HasWanderingSubspaceProperty abpeCounterexampleOp := by
  refine IsLeftInvertible.hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual
    isLeftInvertible_abpeCounterexampleOp ?_
  rw [isAnalyticOperator_iff]; intro y hy; refine lp.ext (funext fun ⟨k, m⟩ ↦ ?_)
  obtain ⟨f, hf⟩ := hy (m + 1); have hkm := congrArg (fun g : L2Grid ↦ g (k, m)) hf
  rw [cauchyDual_abpeCounterexampleOp_pow_eq_zero] at hkm; exact hkm.symm

/-- Because `abpeCounterexampleOp` is left-invertible with the wandering subspace property,
$\mathrm{bpe}(\mathrm{abpeCounterexampleOp})$ has nonempty interior. -/
theorem interior_bpe_abpeCounterexampleOp_nonempty :
    (interior (bpe abpeCounterexampleOp)).Nonempty :=
  isLeftInvertible_abpeCounterexampleOp.interior_bpe_nonempty
    hasWanderingSubspaceProperty_abpeCounterexampleOp

private lemma ker_abpeCounterexampleOp_adjoint_eq :
    LinearMap.ker abpeCounterexampleOp.adjoint.toLinearMap =
      LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap := by
  ext y; rw [mem_ker_infMultCounterexampleOp_adjoint_iff, LinearMap.mem_ker, coe_coe]
  refine ⟨fun hy k m ↦ ?_, fun hy ↦ lp.ext (funext fun ⟨k, m⟩ ↦ ?_)⟩
  · have h0 : (abpeCounterexampleOp.adjoint y) (k, m) = 0 := by rw [hy]; rfl
    rw [abpeCounterexampleOp_adjoint_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (Complex.ofReal_ne_zero.mpr (abpeGridWeight_pos (k, m)).ne')
  · rw [lp.coeFn_zero, Pi.zero_apply, abpeCounterexampleOp_adjoint_apply, hy k m, mul_zero]

private noncomputable def abpeKerEquiv :
    ↥(LinearMap.ker infMultCounterexampleOp.adjoint.toLinearMap) ≃ₗᵢ[ℂ]
      ↥(LinearMap.ker abpeCounterexampleOp.adjoint.toLinearMap) :=
  { toFun := fun x ↦ ⟨x.1, ker_abpeCounterexampleOp_adjoint_eq.symm.le x.2⟩
    invFun := fun y ↦ ⟨y.1, ker_abpeCounterexampleOp_adjoint_eq.le y.2⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- The canonical orthonormal basis $\{e_{k,0}\}_{k \in \mathbb{N}}$ of
$\ker(\mathrm{abpeCounterexampleOp}^*)$. -/
noncomputable def abpeCounterexampleKerBasis :
    HilbertBasis ℕ ℂ ↥(LinearMap.ker abpeCounterexampleOp.adjoint.toLinearMap) :=
  infMultCounterexampleKerBasis.mapₗᵢ abpeKerEquiv

@[simp] private lemma coe_abpeCounterexampleKerBasis_apply (i : ℕ) :
    (abpeCounterexampleKerBasis i : L2Grid) = lp.single 2 (i, 0) (1 : ℂ) := by
  rw [abpeCounterexampleKerBasis, HilbertBasis.mapₗᵢ_apply]
  exact coe_infMultCounterexampleKerBasis_apply i

private lemma abpeCounterexampleOp_pow_single_zero {k n : ℕ} (hn : n ≤ k) :
    (abpeCounterexampleOp ^ n) (lp.single 2 (k, 0) (1 : ℂ) : L2Grid) =
      (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (lp.single 2 (k, n) (1 : ℂ) : L2Grid) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnk : n < k := hn
    rw [pow_succ', mul_apply_eq_comp, ih (Nat.le_of_succ_le hn), map_smul,
      abpeCounterexampleOp_single, smul_smul,
      show abpeGridWeight (k, n) = 1 / 2 by simp [abpeGridWeight, hnk]]
    push_cast; ring_nf

/-- $1 \notin \mathrm{abpe}(\mathrm{abpeCounterexampleOp})$. -/
theorem one_notMem_abpe_abpeCounterexampleOp : (1 : ℂ) ∉ abpe abpeCounterexampleOp := by
  intro habpe; have hbpe : (1 : ℂ) ∈ bpe abpeCounterexampleOp := abpe_subset_bpe _ habpe
  rw [mem_bpe_iff, isBoundedPointEvaluation_def] at hbpe; rcases hbpe with ⟨c, _, hc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt c; set k : ℕ := N + 1
  let p := Finsupp.single k (abpeCounterexampleKerBasis k); have h1 := hc p
  have hker : ‖evalKerPoly abpeCounterexampleOp 1 p‖ = 1 := by
    simp only [p, evalKerPoly_single, one_pow, one_smul]
    exact abpeCounterexampleKerBasis.orthonormal.1 k
  have hop : ‖evalOpKerPoly abpeCounterexampleOp p‖ = (1 / 2 : ℝ) ^ k := by
    simp only [p, evalOpKerPoly_single, coe_abpeCounterexampleKerBasis_apply]
    rw [abpeCounterexampleOp_pow_single_zero le_rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      norm_one, mul_one]
  rw [hker, hop] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ k)
  have hcancel : (2 : ℝ) ^ k * (c * (1 / 2 : ℝ) ^ k) = c := by
    rw [mul_left_comm, ← mul_pow]; norm_num
  rw [mul_one, hcancel] at hmul
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hN_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ N
  linarith

private noncomputable def abpeEigCoeff (j m : ℕ) : ℝ :=
  if m ≤ j then (2 : ℝ) ^ m else (4 : ℝ) ^ j / (2 : ℝ) ^ m

private lemma abpeEigCoeff_pos (j m : ℕ) : 0 < abpeEigCoeff j m := by
  rw [abpeEigCoeff]; split_ifs <;> positivity

private lemma abpeGridWeight_mul_abpeEigCoeff_succ (j m : ℕ) :
    abpeGridWeight (j, m) * abpeEigCoeff j (m + 1) = abpeEigCoeff j m := by
  rcases lt_trichotomy m j with hlt | rfl | hgt
  · have h1 : m + 1 ≤ j := hlt; have h2 : m ≤ j := hlt.le
    simp only [abpeGridWeight, abpeEigCoeff, hlt, h1, h2, ↓reduceIte]; rw [pow_succ']; ring
  · have h1 : ¬ m < m := lt_irrefl m
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [abpeGridWeight, abpeEigCoeff, h1, h2, le_rfl, ↓reduceIte]
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [h4, pow_succ']; field_simp
  · have h1 : ¬ m < j := not_lt_of_gt hgt; have h3 : ¬ (m ≤ j) := not_le_of_gt hgt
    have h2 : ¬ (m + 1 ≤ j) := by omega
    simp only [abpeGridWeight, abpeEigCoeff, h1, h2, h3, ↓reduceIte]; rw [pow_succ']; field_simp

private noncomputable def abpeEigTerm (j m : ℕ) : L2Grid :=
  ((abpeEigCoeff j m : ℝ) : ℂ) • (lp.single 2 (j, m) (1 : ℂ) : L2Grid)

private lemma norm_abpeEigTerm (j m : ℕ) : ‖abpeEigTerm j m‖ = abpeEigCoeff j m := by
  rw [abpeEigTerm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (abpeEigCoeff_pos j m).le,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]

private lemma abpeCounterexampleOp_adjoint_eigTerm_zero (j : ℕ) :
    abpeCounterexampleOp.adjoint (abpeEigTerm j 0) = 0 := by
  refine lp.ext (funext fun ⟨k, n⟩ ↦ ?_)
  rw [lp.coeFn_zero, Pi.zero_apply, abpeCounterexampleOp_adjoint_apply]
  change (abpeGridWeight (k, n) : ℂ) *
    ((abpeEigCoeff j 0 : ℂ) * (lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (j, 0) 1) (k, n + 1)) = 0
  simp

private lemma abpeCounterexampleOp_adjoint_eigTerm_succ (j m : ℕ) :
    abpeCounterexampleOp.adjoint (abpeEigTerm j (m + 1)) = abpeEigTerm j m := by
  refine lp.ext (funext fun ⟨k, n⟩ ↦ ?_); rw [abpeCounterexampleOp_adjoint_apply]
  change (abpeGridWeight (k, n) : ℂ) * ((abpeEigCoeff j (m + 1) : ℂ) *
      (lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (j, m + 1) 1) (k, n + 1)) =
    (abpeEigCoeff j m : ℂ) * (lp.single (E := fun _ : ℕ × ℕ ↦ ℂ) 2 (j, m) 1) (k, n)
  by_cases h : k = j ∧ n = m
  · rcases h with ⟨rfl, rfl⟩; simp only [lp.coeFn_single, Pi.single_apply, ↓reduceIte, mul_one]
    exact_mod_cast abpeGridWeight_mul_abpeEigCoeff_succ k n
  · simp [h]

private lemma summable_abpeEigTerm_mul_pow (j : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 2) :
    Summable (fun m : ℕ ↦ ‖abpeEigTerm j m‖ * ρ ^ m) := by
  rw [← summable_nat_add_iff (j + 1)]
  refine (((summable_geometric_of_lt_one (by positivity) (by linarith : ρ / 2 < 1)).mul_left
    ((4 : ℝ) ^ j * (ρ / 2) ^ (j + 1)))).congr fun n ↦ ?_
  have hnot : ¬ (n + (j + 1) ≤ j) := by omega
  simp only [norm_abpeEigTerm, abpeEigCoeff, hnot, ↓reduceIte]
  have hpow : ((4 : ℝ) ^ j / (2 : ℝ) ^ (n + (j + 1))) * ρ ^ (n + (j + 1)) =
      (4 : ℝ) ^ j * (ρ / 2) ^ (n + (j + 1)) := by rw [div_pow]; ring
  rw [hpow, pow_add (ρ / 2) n (j + 1)]; ring

private noncomputable def abpeEigSeries (j : ℕ) (z : ℂ) : L2Grid :=
  ∑' m : ℕ, z ^ m • abpeEigTerm j m

private lemma summable_pow_smul_abpeEigTerm (j : ℕ) {z : ℂ} (hz : z ∈ Metric.eball (0 : ℂ) 2) :
    Summable (fun m : ℕ ↦ z ^ m • abpeEigTerm j m) := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
  have hz2 : ‖z‖ < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hz
  exact Summable.of_norm ((summable_abpeEigTerm_mul_pow j (norm_nonneg z) hz2).congr fun m ↦ by
    rw [norm_smul, norm_pow, mul_comm])

private lemma analyticOnNhd_abpeEigSeries (j : ℕ) :
    AnalyticOnNhd ℂ (abpeEigSeries j) (Metric.eball (0 : ℂ) 2) := by
  let p : FormalMultilinearSeries ℂ ℂ L2Grid :=
    fun m ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (abpeEigTerm j m)
  have hp_rad : (2 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ2 : (ρ : ℝ) < 2 := by
      exact_mod_cast (ENNReal.coe_lt_coe.mp (by simpa using hρ) : ρ < (2 : ℝ≥0))
    refine FormalMultilinearSeries.le_radius_of_summable_nnNorm p (NNReal.summable_coe.mp ?_)
    refine (summable_abpeEigTerm_mul_pow j ρ.coe_nonneg hρ2).congr fun m ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, ContinuousMultilinearMap.norm_mkPiRing]
  have hball := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hp_rad)
  exact (hball.analyticOnNhd.mono (Metric.eball_subset_eball hp_rad)).congr
    Metric.isOpen_eball fun z _ ↦ by simp [abpeEigSeries, p, FormalMultilinearSeries.sum]

private lemma abpeCounterexampleOp_adjoint_eigSeries (j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) 2) :
    abpeCounterexampleOp.adjoint (abpeEigSeries j z) = z • abpeEigSeries j z := by
  have hs := summable_pow_smul_abpeEigTerm j hz
  have hs' : Summable (fun m : ℕ ↦ abpeCounterexampleOp.adjoint (z ^ m • abpeEigTerm j m)) :=
    hs.map _ abpeCounterexampleOp.adjoint.continuous
  rw [abpeEigSeries, ContinuousLinearMap.map_tsum abpeCounterexampleOp.adjoint hs,
    hs'.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, abpeCounterexampleOp_adjoint_eigTerm_zero, zero_add]
  have htail :
      (∑' m : ℕ, abpeCounterexampleOp.adjoint (z ^ (m + 1) • abpeEigTerm j (m + 1))) =
        ∑' m : ℕ, (z • ContinuousLinearMap.id ℂ L2Grid) (z ^ m • abpeEigTerm j m) := by
    refine tsum_congr fun m ↦ ?_
    rw [map_smul, abpeCounterexampleOp_adjoint_eigTerm_succ, pow_succ', mul_smul, smul_apply,
      id_apply]
  rw [htail, ← ContinuousLinearMap.map_tsum (z • ContinuousLinearMap.id ℂ L2Grid) hs,
    smul_apply, id_apply]

private lemma inner_abpeEigSeries_single_zero (i j : ℕ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) 2) :
    ⟪abpeEigSeries j z, (lp.single 2 (i, 0) (1 : ℂ) : L2Grid)⟫_ℂ =
      if i = j then 1 else 0 := by
  have hs := summable_pow_smul_abpeEigTerm j hz
  let e : L2Grid := lp.single 2 (i, 0) (1 : ℂ)
  have hs' : Summable (fun m : ℕ ↦ ⟪e, z ^ m • abpeEigTerm j m⟫_ℂ) :=
    hs.map (innerSL ℂ e) (innerSL ℂ e).continuous
  have hmap : ⟪e, abpeEigSeries j z⟫_ℂ = ∑' m : ℕ, ⟪e, z ^ m • abpeEigTerm j m⟫_ℂ :=
    ContinuousLinearMap.map_tsum (innerSL ℂ e) hs
  have hright : ⟪e, abpeEigSeries j z⟫_ℂ = if i = j then 1 else 0 := by
    rw [hmap, hs'.tsum_eq_zero_add]
    have h0 : ⟪e, z ^ 0 • abpeEigTerm j 0⟫_ℂ = if i = j then 1 else 0 := by
      simp only [e, pow_zero, one_smul, abpeEigTerm, abpeEigCoeff, Nat.zero_le, ↓reduceIte,
        Complex.ofReal_one, lp.inner_single_left, lp.coeFn_single, Pi.single_apply,
        Prod.mk.injEq, and_true]
      by_cases hij : i = j <;> simp [hij]
    have htail : (∑' m : ℕ, ⟪e, z ^ (m + 1) • abpeEigTerm j (m + 1)⟫_ℂ) = 0 := by
      convert tsum_zero with m
      rw [inner_smul_right, abpeEigTerm, inner_smul_right]
      simp [e, lp.inner_single_left]
    rw [h0, htail, add_zero]
  rw [← inner_conj_symm, hright]
  by_cases hij : i = j <;> simp [hij]

/-- Combined counterexample to the literal infinite-multiplicity direction of Theorem 3.4(iii)
(`main.tex`, line 773): on the separable Hilbert space $\ell^2(\mathbb{N} \times \mathbb{N})$,
`abpeCounterexampleOp` has the wandering subspace property and nonempty
$\mathrm{int}\,\mathrm{bpe}(T)$, and admits an open neighborhood $O$ of $1$ with conjugate-analytic
maps $\psi_j : O \to \mathscr{H}$ satisfying $\psi_j(\lambda) \in \ker(\mathscr{M}_z^* -
\overline{\lambda} I)$ and $\langle \psi_j(\lambda), U b_i \rangle = \delta_{ij}$, while
$1 \notin \mathrm{abpe}(T)$. -/
theorem exists_conjAnalytic_biorthogonal_and_notMem_abpe_abpeCounterexampleOp :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) ∧
    HasWanderingSubspaceProperty abpeCounterexampleOp ∧
    (interior (bpe abpeCounterexampleOp)).Nonempty ∧
    (∃ (b : HilbertBasis ℕ ℂ ↥(LinearMap.ker abpeCounterexampleOp.adjoint.toLinearMap))
       (O : Set ℂ) (ψ : ℕ → ℂ → BpeModelSpace abpeCounterexampleOp),
       IsOpen O ∧ (1 : ℂ) ∈ O ∧
       (∀ j : ℕ, AnalyticOnNhd ℂ (fun z ↦ ψ j (star z)) (star ⁻¹' O)) ∧
       (∀ lam ∈ O, ∀ j : ℕ,
         ψ j lam ∈ LinearMap.ker
           ((modelShift abpeCounterexampleOp).adjoint -
             star lam • ContinuousLinearMap.id ℂ _).toLinearMap) ∧
       (∀ lam ∈ O, ∀ i j : ℕ,
         ⟪ψ j lam,
           bpeModelUnitary hasWanderingSubspaceProperty_abpeCounterexampleOp
             interior_bpe_abpeCounterexampleOp_nonempty
             (b i : lp (fun _ : ℕ × ℕ ↦ ℂ) 2)⟫_ℂ =
           if i = j then 1 else 0)) ∧
    (1 : ℂ) ∉ abpe abpeCounterexampleOp := by
  let hT := hasWanderingSubspaceProperty_abpeCounterexampleOp
  let hint := interior_bpe_abpeCounterexampleOp_nonempty
  let U := bpeModelUnitary hT hint
  let UL : L2Grid →L[ℂ] BpeModelSpace abpeCounterexampleOp :=
    U.toLinearIsometry.toContinuousLinearMap
  let O : Set ℂ := Metric.eball (0 : ℂ) 2
  let ψ : ℕ → ℂ → BpeModelSpace abpeCounterexampleOp :=
    fun j lam ↦ U (abpeEigSeries j (star lam))
  have h1O : (1 : ℂ) ∈ O := by simp [O]
  have hstarO : ∀ {lam : ℂ}, lam ∈ O → star lam ∈ O := fun hlam ↦ by
    simpa [O, Metric.mem_eball, edist_zero_right] using hlam
  refine ⟨lp.separableSpace (by norm_num), hT, hint,
    ⟨abpeCounterexampleKerBasis, O, ψ, Metric.isOpen_eball, h1O, ?_, ?_, ?_⟩,
    one_notMem_abpe_abpeCounterexampleOp⟩
  · intro j z hz
    have hzO : z ∈ O := by simpa [O, Metric.mem_eball, edist_zero_right] using hz
    have hcomp : (fun w : ℂ ↦ ψ j (star w)) = fun w : ℂ ↦ UL (abpeEigSeries j w) :=
      funext fun w ↦ by simp [ψ, UL]
    rw [hcomp]
    exact (UL.analyticAt _).comp (analyticOnNhd_abpeEigSeries j z hzO)
  · intro lam hlam j
    rw [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply, id_apply, sub_eq_zero]
    refine ext_inner_right ℂ fun f ↦ ?_
    obtain ⟨x, rfl⟩ := U.surjective f
    rw [adjoint_inner_left, modelShift_bpeModelUnitary hT hint x]
    change ⟪U (abpeEigSeries j (star lam)), U (abpeCounterexampleOp x)⟫_ℂ =
      ⟪star lam • U (abpeEigSeries j (star lam)), U x⟫_ℂ
    rw [U.inner_map_map, ← map_smul, U.inner_map_map, ← adjoint_inner_left,
      abpeCounterexampleOp_adjoint_eigSeries j (hstarO hlam)]
  · intro lam hlam i j
    change ⟪U (abpeEigSeries j (star lam)), U (abpeCounterexampleKerBasis i : L2Grid)⟫_ℂ = _
    rw [U.inner_map_map, coe_abpeCounterexampleKerBasis_apply]
    exact inner_abpeEigSeries_single_zero i j (hstarO hlam)

end InfiniteMultiplicityAbpeCounterexample

end Papers.arxiv_2109_10846
