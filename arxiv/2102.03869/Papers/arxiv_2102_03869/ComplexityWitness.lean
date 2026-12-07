module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_03869.Complexity
public import Papers.arxiv_2102_03869.Convergence
public import Papers.arxiv_2102_03869.Penalties
public import Papers.arxiv_2102_03869.Subdifferential
public import Papers.arxiv_2102_03869.WeightedProxL2
public import Papers.arxiv_2102_03869.WeightedProxMCP

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Structured Penalty Specializations and Joint Intended-Domain Non-Vacuity Witnesses

This module formalizes:
1. Local smoothness and active-group weighted proximal approximation guarantees for the mixed
   $\ell_1/\ell_2$ and group MCP structured sparsity penalties (`mixedL1L2_smooth_on_closedBall`,
   `groupMCP_smooth_on_closedBall`, `inexact_proxgen_mixedL1L2_approx_step`,
   `inexact_proxgen_groupMCP_approx_step`).
2. Explicit joint intended-domain non-vacuity witnesses (`inexact_proxgen_nonvacuous_witness` and
   `inexact_proxgen_stochastic_nonvacuous_witness` with $\sigma > 0$) verifying that every
   hypothesis of `inexact_proxgen_convergence` and `inexact_proxgen_fixed_batch_complexity` holds
   simultaneously on a non-degenerate composite problem with a non-scalar diagonal preconditioner,
   structured $\ell_1/\ell_2$ penalty, genuinely stochastic i.i.d. mini-batches, and genuinely
   inexact proximal updates.

## Main declarations

- **Structured penalty specialization**: `mixedL1L2_smooth_on_closedBall`,
  `groupMCP_smooth_on_closedBall`, `inexact_proxgen_mixedL1L2_approx_step`,
  `inexact_proxgen_groupMCP_approx_step`.
- **Non-vacuity witnesses**: `inexact_proxgen_stochastic_nonvacuous_witness`,
  `inexact_proxgen_nonvacuous_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- `\label{hyp:prox-approximation}` (Section 5, smoothness of structured sparsity penalties on
  balls around non-zero group iterates): `mixedL1L2_smooth_on_closedBall`,
  `groupMCP_smooth_on_closedBall`, `inexact_proxgen_mixedL1L2_approx_step`,
  `inexact_proxgen_groupMCP_approx_step`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2102_03869

section StructuredProxGenSpecialization

private lemma groupRestrict_norm_ge_on_closedBall {N : ℕ} (g : Finset (Fin N))
    {xStar : EuclideanSpace ℝ (Fin N)} {r ρ : ℝ}
    (hnorm : ρ + r ≤ ‖groupRestrict g xStar‖)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Metric.closedBall xStar r) :
    ρ ≤ ‖groupRestrict g w‖ := by
  have hw_dist : ‖w - xStar‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
  have hdiff : ‖groupRestrict g xStar - groupRestrict g w‖ ≤ r := by
    rw [← groupRestrict_sub]
    have hsq : ‖groupRestrict g (xStar - w)‖ ^ 2 ≤ ‖xStar - w‖ ^ 2 := by
      rw [norm_groupRestrict_sq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), norm_sub_rev] at habs
    exact habs.trans hw_dist
  have htri :
      ‖groupRestrict g xStar‖ ≤
        ‖groupRestrict g w‖ + ‖groupRestrict g xStar - groupRestrict g w‖ := by
    calc ‖groupRestrict g xStar‖
        = ‖groupRestrict g w + (groupRestrict g xStar - groupRestrict g w)‖ := by
          congr 1; abel
      _ ≤ ‖groupRestrict g w‖ + ‖groupRestrict g xStar - groupRestrict g w‖ := norm_add_le _ _
  linarith

/-- Local smoothness of `mixedL1L2 G lam` on a closed ball `Metric.closedBall xStar r` around an
iterate whose group norms satisfy `ρ + r ≤ ‖groupRestrict g xStar‖` (`0 < ρ`), verifying
local penalty smoothness around the proximal target for the mixed $\ell_1/\ell_2$ norm. -/
theorem mixedL1L2_smooth_on_closedBall {N : ℕ} (G : Finset (Finset (Fin N)))
    {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    {xStar : EuclideanSpace ℝ (Fin N)} {r ρ : ℝ} (hρ : 0 < ρ)
    (hnorm : ∀ g ∈ G, ρ + r ≤ ‖groupRestrict g xStar‖) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
      (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ Metric.closedBall xStar r ⊆ U ∧
        (∀ z ∈ U, HasGradientAt (mixedL1L2 G lam) (gh z) z) ∧
        (∀ u ∈ Metric.closedBall xStar r, ∀ v ∈ Metric.closedBall xStar r,
          ‖gh u - gh v‖ ≤ ((2 / ρ) * ∑ g ∈ G, lam g) * ‖u - v‖) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋂ g ∈ G, {z : EuclideanSpace ℝ (Fin N) | ρ / 2 < ‖groupRestrict g z‖}
  let gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ ∑ g ∈ G, (lam g / ‖groupRestrict g z‖) • groupRestrict g z
  refine ⟨U, gh, ?_, ?_, ?_, ?_⟩
  · refine isOpen_biInter_finset fun g _ ↦ ?_
    exact isOpen_lt continuous_const (continuous_norm.comp (continuous_groupRestrict g))
  · intro w hw
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro g hg
    have hge := groupRestrict_norm_ge_on_closedBall g (hnorm g hg) hw
    linarith
  · intro z hz
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    refine hasGradientAt_mixedL1L2 G lam fun g hg ↦ ?_
    exact norm_pos_iff.mp (by linarith [hz g hg])
  · intro u hu v hv
    exact lipschitz_grad_mixedL1L2_on_closedBall G hlam hρ
      (fun g hg w hw ↦ groupRestrict_norm_ge_on_closedBall g (hnorm g hg) hw) hu hv

/-- Local smoothness of `groupMCP G beta lam` on a closed ball `Metric.closedBall xStar r` around
an iterate whose group norms satisfy `ρ + r ≤ ‖groupRestrict g xStar‖` (`0 < ρ`), verifying
local penalty smoothness around the proximal target for group MCP. -/
theorem groupMCP_smooth_on_closedBall {N : ℕ} (G : Finset (Finset (Fin N)))
    {beta : ℝ} (hbeta : 0 < beta) {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    {xStar : EuclideanSpace ℝ (Fin N)} {r ρ : ℝ} (hρ : 0 < ρ)
    (hnorm : ∀ g ∈ G, ρ + r ≤ ‖groupRestrict g xStar‖) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
      (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ Metric.closedBall xStar r ⊆ U ∧
        (∀ z ∈ U, HasGradientAt (groupMCP G beta lam) (gh z) z) ∧
        (∀ u ∈ Metric.closedBall xStar r, ∀ v ∈ Metric.closedBall xStar r,
          ‖gh u - gh v‖ ≤ (∑ g ∈ G, (2 * lam g / ρ + 1 / beta)) * ‖u - v‖) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋂ g ∈ G, {z : EuclideanSpace ℝ (Fin N) | ρ / 2 < ‖groupRestrict g z‖}
  let gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ ∑ g ∈ G, max 0 (lam g - ‖groupRestrict g z‖ / beta) •
      ((1 / ‖groupRestrict g z‖) • groupRestrict g z)
  refine ⟨U, gh, ?_, ?_, ?_, ?_⟩
  · refine isOpen_biInter_finset fun g _ ↦ ?_
    exact isOpen_lt continuous_const (continuous_norm.comp (continuous_groupRestrict g))
  · intro w hw
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro g hg
    have hge := groupRestrict_norm_ge_on_closedBall g (hnorm g hg) hw
    linarith
  · intro z hz
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    refine hasGradientAt_groupMCP G hbeta hlam fun g hg ↦ ?_
    exact norm_pos_iff.mp (by linarith [hz g hg])
  · intro u hu v hv
    exact lipschitz_grad_groupMCP_on_closedBall G hbeta hlam hρ
      (fun g hg w hw ↦ groupRestrict_norm_ge_on_closedBall g (hnorm g hg) hw) hu hv

/-- End-to-end group-wise weighted proximal approximation bound for `mixedL1L2 G lam`: if on every
active group (`α * lam g < ‖diagMulVec d (groupRestrict g u)‖`) the approximate root
`θ_tilde g > 0` lies within `η g > 0` of `l2WeightedTheta d α (lam g) (groupRestrict g u)`, then
the assembled approximate update lies within `√(∑_{g ∈ G} η_g^2)` of
`weightedProx (Matrix.diagonal d) α (mixedL1L2 G lam) u`. -/
theorem inexact_proxgen_mixedL1L2_approx_step {N : ℕ} (G : Finset (Finset (Fin N)))
    (hG : (G : Set (Finset (Fin N))).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin N)) (θ_tilde η : Finset (Fin N) → ℝ)
    (hη : ∀ g ∈ G, 0 < η g)
    (hθ : ∀ g ∈ G, α * lam g < ‖diagMulVec d (groupRestrict g u)‖ → 0 < θ_tilde g)
    (herr : ∀ g ∈ G, α * lam g < ‖diagMulVec d (groupRestrict g u)‖ →
      |θ_tilde g - l2WeightedTheta d α (lam g) (groupRestrict g u)| ≤ η g) :
    ‖(∑ g ∈ G, l2WeightedApproxFormula d α (lam g) (θ_tilde g) (groupRestrict g u)) -
        weightedProx (Matrix.diagonal d) α (mixedL1L2 G lam) u‖ ^ 2 ≤
      ∑ g ∈ G, η g ^ 2 := by
  rw [weightedProx_diagonal_mixedL1L2_eq_sum hd hα hG hcover hlam u]
  have hsupp₁ : ∀ g ∈ G,
      groupRestrict g (l2WeightedApproxFormula d α (lam g) (θ_tilde g) (groupRestrict g u)) =
        l2WeightedApproxFormula d α (lam g) (θ_tilde g) (groupRestrict g u) := by
    intro g _
    ext i
    rw [groupRestrict_apply, l2WeightedApproxFormula_apply]
    by_cases hi : i ∈ g <;> simp [hi]
  have hsupp₂ : ∀ g ∈ G,
      groupRestrict g (l2WeightedFormula d α (lam g) (groupRestrict g u)) =
        l2WeightedFormula d α (lam g) (groupRestrict g u) := by
    intro g _
    ext i
    rw [groupRestrict_apply, l2WeightedFormula_apply]
    by_cases hi : i ∈ g <;> simp [hi]
  rw [norm_sum_groupRestrict_sub_sq G hG _ _ hsupp₁ hsupp₂]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  have h1 := norm_l2WeightedApproxFormula_sub_diagWeightedProx_le hα (hlam g hg) hd
    (hη g hg) (groupRestrict g u) (hθ g hg) (herr g hg)
  rw [diagWeightedProx_l2_eq hα (hlam g hg) hd] at h1
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- End-to-end group-wise weighted proximal approximation bound for `groupMCP G beta lam`: if on
every active intermediate group (`‖groupRestrict g u‖ ≤ β * lam g` and
`α * lam g < ‖diagMulVec d (groupRestrict g u)‖`) the approximate root `θ_tilde g > 0` lies within
`η g > 0` of `mcpWeightedTheta d α beta (lam g) (groupRestrict g u)` (with `α < d_min * β`), then
the assembled approximate update lies within `√(∑_{g ∈ G} η_g^2)` of
`weightedProx (Matrix.diagonal d) α (groupMCP G beta lam) u`. -/
theorem inexact_proxgen_groupMCP_approx_step {N : ℕ} (G : Finset (Finset (Fin N)))
    (hG : (G : Set (Finset (Fin N))).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {d : Fin N → ℝ} {d_min α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hd_min : 0 < d_min) (hd_ge : ∀ i, d_min ≤ d i) (hαβ : α < d_min * beta)
    {lam : Finset (Fin N) → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin N)) (θ_tilde η : Finset (Fin N) → ℝ)
    (hη : ∀ g ∈ G, 0 < η g)
    (hθ : ∀ g ∈ G, ‖groupRestrict g u‖ ≤ beta * lam g →
      α * lam g < ‖diagMulVec d (groupRestrict g u)‖ → 0 < θ_tilde g)
    (herr : ∀ g ∈ G, ‖groupRestrict g u‖ ≤ beta * lam g →
      α * lam g < ‖diagMulVec d (groupRestrict g u)‖ →
        |θ_tilde g - mcpWeightedTheta d α beta (lam g) (groupRestrict g u)| ≤ η g) :
    ‖(∑ g ∈ G, mcpWeightedApproxFormula d α beta (lam g) (θ_tilde g) (groupRestrict g u)) -
        weightedProx (Matrix.diagonal d) α (groupMCP G beta lam) u‖ ^ 2 ≤
      ∑ g ∈ G, η g ^ 2 := by
  have hd : ∀ i, 0 < d i := fun i ↦ hd_min.trans_le (hd_ge i)
  have hdb : ∀ i, α < beta * d i := fun i ↦
    hαβ.trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hd_ge i) hbeta.le)
  rw [weightedProx_diagonal_groupMCP_eq_sum hd hα hbeta hdb hG hcover hlam u]
  have hsupp₁ : ∀ g ∈ G,
      groupRestrict g
          (mcpWeightedApproxFormula d α beta (lam g) (θ_tilde g) (groupRestrict g u)) =
        mcpWeightedApproxFormula d α beta (lam g) (θ_tilde g) (groupRestrict g u) := by
    intro g _
    ext i
    rw [groupRestrict_apply, mcpWeightedApproxFormula_apply]
    by_cases hi : i ∈ g <;> simp [hi]
  have hsupp₂ : ∀ g ∈ G,
      groupRestrict g (mcpWeightedFormula d α beta (lam g) (groupRestrict g u)) =
        mcpWeightedFormula d α beta (lam g) (groupRestrict g u) := by
    intro g _
    ext i
    rw [groupRestrict_apply, mcpWeightedFormula_apply]
    by_cases hi : i ∈ g <;> simp [hi]
  rw [norm_sum_groupRestrict_sub_sq G hG _ _ hsupp₁ hsupp₂]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  have h1 := norm_mcpWeightedApproxFormula_sub_diagWeightedProx_le hα hbeta (hlam g hg)
    hd_min hd_ge hαβ (hη g hg) (groupRestrict g u) (hθ g hg) (herr g hg)
  rw [diagWeightedProx_mcp_eq hd hα hbeta (hlam g hg) hdb] at h1
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma witness_weightedProx_eq {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : 1 < u 0) (hu1 : 1 < u 1) :
    let d : Fin 2 → ℝ := ![2, 3]
    let G : Finset (Finset (Fin 2)) := {{0}, {1}}
    weightedProx (Matrix.diagonal d) (1 / 2) (mixedL1L2 G (fun _ ↦ 1)) u =
      WithLp.toLp 2 ![u 0 - 1 / 4, u 1 - 1 / 6] := by
  intro d G
  have hd : ∀ i : Fin 2, 0 < d i := by intro i; fin_cases i <;> norm_num [d]
  have hG : (G : Set (Finset (Fin 2))).PairwiseDisjoint id := by
    intro a ha b hb hab
    simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · decide
    · decide
    · exact absurd rfl hab
  have hcover : G.biUnion id = Finset.univ := by decide
  rw [weightedProx_diagonal_mixedL1L2_eq_sum hd (by norm_num) hG hcover (fun _ _ ↦ zero_le_one) u]
  have hpair : ∑ g ∈ G, l2WeightedFormula d (1 / 2) 1 (groupRestrict g u) =
      l2WeightedFormula d (1 / 2) 1 (groupRestrict {0} u) +
        l2WeightedFormula d (1 / 2) 1 (groupRestrict {1} u) := by
    dsimp [G]
    rw [Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
  rw [hpair]
  have hnorm0 : (1 / 2 : ℝ) * 1 < ‖diagMulVec d (groupRestrict {0} u)‖ := by
    have hsq : ‖diagMulVec d (groupRestrict {0} u)‖ ^ 2 = (2 * u 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [d, diagMulVec_apply, groupRestrict_apply]
    have habs : ‖diagMulVec d (groupRestrict {0} u)‖ = 2 * u 0 := by
      have h := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at h
      exact h
    linarith
  have hθ0 : l2WeightedTheta d (1 / 2) 1 (groupRestrict {0} u) = u 0 - 1 / 4 := by
    refine l2WeightedTheta_eq (by norm_num) zero_le_one hd hnorm0 (by linarith) ?_
    rw [l2WeightedSecular_apply, Fin.sum_univ_two]
    simp only [d, groupRestrict_apply, Finset.mem_singleton, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_ne_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hden : 2 * (u 0 - 1 / 4) + 1 / 2 * 1 = 2 * u 0 := by ring
    rw [hden, div_self (by linarith), one_pow]
  have hnorm1 : (1 / 2 : ℝ) * 1 < ‖diagMulVec d (groupRestrict {1} u)‖ := by
    have hsq : ‖diagMulVec d (groupRestrict {1} u)‖ ^ 2 = (3 * u 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [d, diagMulVec_apply, groupRestrict_apply]
    have habs : ‖diagMulVec d (groupRestrict {1} u)‖ = 3 * u 1 := by
      have h := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at h
      exact h
    linarith
  have hθ1 : l2WeightedTheta d (1 / 2) 1 (groupRestrict {1} u) = u 1 - 1 / 6 := by
    refine l2WeightedTheta_eq (by norm_num) zero_le_one hd hnorm1 (by linarith) ?_
    rw [l2WeightedSecular_apply, Fin.sum_univ_two]
    simp only [d, groupRestrict_apply, Finset.mem_singleton, zero_ne_one, ↓reduceIte,
      Matrix.cons_val_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Matrix.cons_val_one, zero_add]
    have hden : 3 * (u 1 - 1 / 6) + 1 / 2 * 1 = 3 * u 1 := by ring
    rw [hden, div_self (by linarith), one_pow]
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, l2WeightedFormula_apply, ite_eq_left hnorm0, ite_eq_left hnorm1,
      hθ0, hθ1, d, groupRestrict_apply]
    simp only [Fin.zero_eta, Finset.mem_singleton, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero,
      mul_zero, zero_div, add_zero]
    have hden : 2 * (u 0 - 1 / 4) + 1 / 2 * 1 = 2 * u 0 := by ring
    rw [hden]
    field_simp [show u 0 ≠ 0 by linarith]
  · simp only [PiLp.add_apply, l2WeightedFormula_apply, ite_eq_left hnorm0, ite_eq_left hnorm1,
      hθ0, hθ1, d, groupRestrict_apply]
    simp only [Fin.mk_one, Finset.mem_singleton, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_div, zero_add]
    have hden : 3 * (u 1 - 1 / 6) + 1 / 2 * 1 = 3 * u 1 := by ring
    rw [hden]
    field_simp [show u 1 ≠ 0 by linarith]

private lemma witness_f_grad :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * ((z 0 - 4) ^ 2 + (z 1 - 6) ^ 2)
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0 - 4, z 1 - 6]
    (∀ z, HasGradientAt f (gf z) z) ∧ (∀ u v, ‖gf u - gf v‖ ≤ 1 * ‖u - v‖) := by
  intro f gf
  refine ⟨fun z ↦ ?_, fun u v ↦ ?_⟩
  · refine hasGradientAt_of_sq_bound (C := 1) fun w ↦ ?_
    have hinner : ⟪gf z, w - z⟫_ℝ = (z 0 - 4) * (w 0 - z 0) + (z 1 - 6) * (w 1 - z 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [gf]; ring
    have hnorm : ‖w - z‖ ^ 2 = (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hid : f w - f z - ⟪gf z, w - z⟫_ℝ = (1 / 2 : ℝ) * ‖w - z‖ ^ 2 := by
      dsimp [f]; rw [hinner, hnorm]; ring
    rw [hid, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖w - z‖]
  · rw [one_mul]
    have hsq : ‖gf u - gf v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [gf]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma witness_opt_gap :
    let G : Finset (Finset (Fin 2)) := {{0}, {1}}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (1 / 2 : ℝ) * ((z 0 - 4) ^ 2 + (z 1 - 6) ^ 2)
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := mixedL1L2 G (fun _ ↦ 1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 2, 11 / 2]
    ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f x₀ + h x₀) - (f x_opt + h x_opt) ≤ 1 := by
  intro G f h x₀
  have hh_eval : ∀ w : EuclideanSpace ℝ (Fin 2), h w = |w 0| + |w 1| := by
    intro w
    dsimp [h, G]
    rw [mixedL1L2_def, Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
    have hn0 : ‖groupRestrict {0} w‖ = |w 0| := by
      have hsq : ‖groupRestrict {0} w‖ ^ 2 = |w 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp [groupRestrict_apply]
      have hq := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hq
    have hn1 : ‖groupRestrict {1} w‖ = |w 1| := by
      have hsq : ‖groupRestrict {1} w‖ ^ 2 = |w 1| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp [groupRestrict_apply]
      have hq := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hq
    rw [hn0, hn1]; ring
  refine ⟨WithLp.toLp 2 ![3, 5], fun z _ ↦ ?_, ?_⟩
  · change f (WithLp.toLp 2 ![3, 5]) + h (WithLp.toLp 2 ![3, 5]) ≤ f z + h z
    rw [hh_eval, hh_eval]
    dsimp [f]; simp
    nlinarith [le_abs_self (z 0), le_abs_self (z 1), sq_nonneg (z 0 - 3), sq_nonneg (z 1 - 5)]
  · rw [hh_eval x₀, hh_eval (WithLp.toLp 2 ![3, 5])]
    dsimp [f, x₀]; simp; norm_num

private lemma matrix_diagonal_fin2_mulVec_apply {d : Fin 2 → ℝ}
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (Matrix.diagonal d *ᵥ v.ofLp) i = d i * v i := by
  simp [Matrix.mulVec_diagonal]

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, smul_eq_mul]
  simp [ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂fairCoinMeasure = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have ht : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hf : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  dsimp [fairCoinMeasure]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Joint stochastic intended-domain non-vacuity witness (`σ > 0`) for
`inexact_proxgen_fixed_batch_complexity` on `batchStreamLaw T m ν`: for any `T : ℕ` and `m ≥ 1`,
there exist a fair-coin sample space `(Bool, ν)`, unbiased stochastic gradient oracle `gradOracle`
with strictly positive exact variance `σ ^ 2 = (1 / 8) ^ 2 > 0`, non-scalar diagonal preconditioner
`D_t = diag(2, 3)`, structured `mixedL1L2` penalty, and genuinely inexact causal iterates satisfying
all hypotheses of `inexact_proxgen_fixed_batch_complexity` jointly. -/
theorem inexact_proxgen_stochastic_nonvacuous_witness (T m : ℕ) (hm : 1 ≤ m) :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
      (f h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradOracle : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (x g m_est xStar : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2))
      (D : (Fin T → Fin m → Bool) → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (α : ℕ → ℝ) (err : (Fin T → Fin m → Bool) → ℕ → ℝ)
      (L L' δ γ D_bound G_bound ρ₀ μ K Δ σ : ℝ),
      0 < σ ∧
      (∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν = σ ^ 2) ∧
      (∀ ω t, D ω t 0 0 ≠ D ω t 1 1) ∧
      (∀ ω t, x ω (t + 1) ≠ xStar ω t) ∧
      0 < L ∧ (∀ z, HasGradientAt f (gf z) z) ∧
      (∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖) ∧
      Continuous h ∧ BddBelow (Set.range h) ∧
      (∀ ω, ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
        (f (x ω 0) + h (x ω 0)) - (f x_opt + h x_opt) ≤ Δ) ∧
      0 ≤ D_bound ∧ (∀ ω t, ‖x ω (t + 1) - x ω t‖ ≤ D_bound) ∧
      0 ≤ G_bound ∧ (∀ ω t, ‖g ω t‖ ≤ G_bound) ∧
      0 ≤ ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 ≤ μ ∧ μ < 1 ∧
      (∀ ω, m_est ω 0 = (1 - ρ₀) • g ω 0) ∧
      (∀ ω t, m_est ω (t + 1) =
        (1 - ρ₀ * μ ^ (t + 1)) • g ω (t + 1) + (ρ₀ * μ ^ (t + 1)) • m_est ω t) ∧
      0 < δ ∧ 0 < γ ∧
      (∀ ω t, (D ω t).PosDef) ∧
      (∀ ω t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D ω t) v⟫_ℝ) ∧
      (∀ ω t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D ω t)⁻¹) v⟫_ℝ) ∧
      (∀ t, 0 < α t) ∧ Antitone α ∧ α 0 < δ / (2 * L) ∧
      (∀ ω t, xStar ω t =
        weightedProx (D ω t) (α t) h (x ω t - α t • matMulVec (D ω t)⁻¹ (m_est ω t))) ∧
      0 ≤ L' ∧ 0 ≤ K ∧ (∀ ω t, 0 < err ω (t + 1)) ∧ (∀ ω t, 0 ≤ err ω (t + 1)) ∧
      (∀ ω, Summable (fun t ↦ err ω (t + 1) ^ 2)) ∧
      (∀ ω, ∑' t, err ω (t + 1) ^ 2 ≤ K) ∧
      (∀ ω t, (x ω (t + 1) = xStar ω t ∧ err ω (t + 1) = 0) ∨
        (‖x ω (t + 1) - xStar ω t‖ ≤ err ω (t + 1) ∧
          ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
            (gh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
            IsOpen U ∧ Metric.closedBall (xStar ω t) (err ω (t + 1)) ⊆ U ∧
              (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
              (∀ u ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
                ∀ v ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
                  ‖gh u - gh v‖ ≤ L' * ‖u - v‖))) ∧
      Measurable (Function.uncurry gradOracle) ∧
      (∀ z, Integrable (gradOracle z) ν) ∧
      (∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν) ∧
      (∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z) ∧
      (∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2) ∧
      (∀ t : Fin T, Measurable (fun ω ↦ x ω t.1)) ∧
      (∀ (t : Fin T) (ω : Fin T → Fin m → Bool) (b : Fin m → Bool),
        x (Function.update ω t b) t.1 = x ω t.1) ∧
      (∀ (t : Fin T) ω,
        g ω t.1 = miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ) ∧
      (∀ r : Fin T, AEStronglyMeasurable
        (fun ω ↦ Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
        (batchStreamLaw T m ν)) := by
  let ν := fairCoinMeasure
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoinMeasure
  have hν_fin : IsFiniteMeasure ν := ⟨hν_prob.measure_univ ▸ ENNReal.one_lt_top⟩
  let d : Fin 2 → ℝ := ![2, 3]
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let G : Finset (Finset (Fin 2)) := {{0}, {1}}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ((z 0 - 4) ^ 2 + (z 1 - 6) ^ 2)
  let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0 - 4, z 1 - 6]
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := mixedL1L2 G (fun _ ↦ 1)
  let noise : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ WithLp.toLp 2 ![if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ), 0]
  let gradOracle : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun z b ↦ gf z + noise b
  let batchNoise : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ω t ↦ if ht : t < T then miniBatchAvg (fun j : Fin m ↦ noise (ω ⟨t, ht⟩ j)) Finset.univ
      else 0
  let stepFn : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω t z ↦
      weightedProx D₀ (1 / 2) h (z - (1 / 2 : ℝ) • matMulVec D₀⁻¹ (gf z + batchNoise ω t)) +
        WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (t + 3), (1 / 2 : ℝ) ^ (t + 3)]
  let x : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ Nat.rec (WithLp.toLp 2 ![7 / 2, 11 / 2]) (stepFn ω)
  let g : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ω t ↦ gf (x ω t) + batchNoise ω t
  let xStar : (Fin T → Fin m → Bool) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun ω t ↦ weightedProx D₀ (1 / 2) h (x ω t - (1 / 2 : ℝ) • matMulVec D₀⁻¹ (g ω t))
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hd : ∀ i : Fin 2, 0 < d i := by intro i; fin_cases i <;> norm_num [d]
  have hD₀_inv : D₀⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := diagonalMatrix_inv_eq hd
  have hnoise_bds : ∀ ω t, |batchNoise ω t 0| ≤ 1 / 8 ∧ batchNoise ω t 1 = 0 := by
    intro ω t
    dsimp [batchNoise]
    split_ifs with ht
    · rw [miniBatchAvg_def]
      simp only [Finset.card_univ, Fintype.card_fin, PiLp.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
        rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_le_iff₀ hm_pos]
        calc |∑ j : Fin m, (noise (ω ⟨t, ht⟩ j)).ofLp 0|
            ≤ ∑ j : Fin m, |(noise (ω ⟨t, ht⟩ j)).ofLp 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin m, (1 / 8 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              cases ω ⟨t, ht⟩ j <;> norm_num [noise]
          _ = (m : ℝ) * (1 / 8) := by simp [nsmul_eq_mul]
      · simp [noise]
    · simp
  have hx_box : ∀ ω t, 5 / 2 ≤ x ω t 0 ∧ x ω t 0 ≤ 9 / 2 ∧ 5 ≤ x ω t 1 ∧ x ω t 1 ≤ 6 := by
    intro ω t
    induction t with
    | zero =>
      change 5 / 2 ≤ (7 / 2 : ℝ) ∧ (7 / 2 : ℝ) ≤ 9 / 2 ∧ 5 ≤ (11 / 2 : ℝ) ∧ (11 / 2 : ℝ) ≤ 6
      norm_num
    | succ t ih =>
      rcases ih with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
      obtain ⟨hbn0, hbn1⟩ := hnoise_bds ω t
      obtain ⟨hbn0_lo, hbn0_hi⟩ := abs_le.mp hbn0
      set u := x ω t - (1 / 2 : ℝ) • matMulVec D₀⁻¹ (gf (x ω t) + batchNoise ω t)
      have hu0 : u 0 = (3 / 4 : ℝ) * x ω t 0 + 1 - (1 / 4 : ℝ) * batchNoise ω t 0 := by
        change x ω t 0 - (1 / 2 : ℝ) * (D₀⁻¹ *ᵥ (gf (x ω t) + batchNoise ω t).ofLp) 0 = _
        rw [hD₀_inv, matrix_diagonal_fin2_mulVec_apply]
        simp [d, gf]; ring
      have hu1 : u 1 = (5 / 6 : ℝ) * x ω t 1 + 1 := by
        change x ω t 1 - (1 / 2 : ℝ) * (D₀⁻¹ *ᵥ (gf (x ω t) + batchNoise ω t).ofLp) 1 = _
        rw [hD₀_inv, matrix_diagonal_fin2_mulVec_apply]
        simp [d, gf, hbn1]; ring
      have hprox : weightedProx D₀ (1 / 2) h u = WithLp.toLp 2 ![u 0 - 1 / 4, u 1 - 1 / 6] :=
        witness_weightedProx_eq (by linarith) (by linarith)
      have hx_succ : x ω (t + 1) =
          weightedProx D₀ (1 / 2) h u +
            WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (t + 3), (1 / 2 : ℝ) ^ (t + 3)] := rfl
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 3) := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ (t + 3) ≤ 1 / 8 := by
        calc (1 / 2 : ℝ) ^ (t + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 8 := by norm_num
      rw [hx_succ, hprox]
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hxStar_eq : ∀ ω t, xStar ω t =
      WithLp.toLp 2 ![(3 / 4 : ℝ) * x ω t 0 + 3 / 4 - (1 / 4 : ℝ) * batchNoise ω t 0,
        (5 / 6 : ℝ) * x ω t 1 + 5 / 6] := by
    intro ω t
    rcases hx_box ω t with ⟨hx0_lo, _, hx1_lo, _⟩
    obtain ⟨hbn0, hbn1⟩ := hnoise_bds ω t
    obtain ⟨hbn0_lo, hbn0_hi⟩ := abs_le.mp hbn0
    set u := x ω t - (1 / 2 : ℝ) • matMulVec D₀⁻¹ (g ω t)
    have hu0 : u 0 = (3 / 4 : ℝ) * x ω t 0 + 1 - (1 / 4 : ℝ) * batchNoise ω t 0 := by
      change x ω t 0 - (1 / 2 : ℝ) * (D₀⁻¹ *ᵥ (g ω t).ofLp) 0 = _
      rw [hD₀_inv, matrix_diagonal_fin2_mulVec_apply]
      simp [g, d, gf]; ring
    have hu1 : u 1 = (5 / 6 : ℝ) * x ω t 1 + 1 := by
      change x ω t 1 - (1 / 2 : ℝ) * (D₀⁻¹ *ᵥ (g ω t).ofLp) 1 = _
      rw [hD₀_inv, matrix_diagonal_fin2_mulVec_apply]
      simp [g, d, gf, hbn1]; ring
    have hprox : weightedProx D₀ (1 / 2) h u = WithLp.toLp 2 ![u 0 - 1 / 4, u 1 - 1 / 6] :=
      witness_weightedProx_eq (by linarith) (by linarith)
    change weightedProx D₀ (1 / 2) h u = _
    rw [hprox]
    ext i; fin_cases i <;> simp [hu0, hu1] <;> ring
  obtain ⟨hf_grad, hf_lip⟩ := witness_f_grad
  have horacle_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν = (1 / 8 : ℝ) ^ 2 := by
    intro z
    rw [integral_fairCoinMeasure]
    have htrue : ‖gradOracle z true - gf z‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [show gradOracle z true - gf z = noise true from add_sub_cancel_left _ _,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [noise]
    have hfalse : ‖gradOracle z false - gf z‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [show gradOracle z false - gf z = noise false from add_sub_cancel_left _ _,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [noise]
    rw [htrue, hfalse]
    norm_num
  refine ⟨ν, hν_prob, f, h, gf, gradOracle, x, g, g, xStar,
    fun _ _ ↦ D₀, fun _ ↦ 1 / 2, fun _ ↦ ε, 1, (2 / 1) * ∑ grp ∈ G, (1 : ℝ), 2, 1 / 6, 3, 3,
    0, 0, 1, 1, 1 / 8, by norm_num, horacle_var, ?_, ?_, zero_lt_one, hf_grad, hf_lip,
    continuous_mixedL1L2 G _, bddBelow_range_mixedL1L2 (fun _ _ ↦ zero_le_one),
    fun _ ↦ witness_opt_gap, by norm_num, ?_, by norm_num, ?_, le_rfl, zero_le_one, le_rfl,
    zero_lt_one, ?_, ?_, zero_lt_two, by norm_num, fun _ _ ↦ diagonalMatrix_posDef_of_pos hd, ?_,
    ?_, fun _ ↦ by norm_num, antitone_const, by norm_num, fun _ _ ↦ rfl, ?_, zero_le_one,
    fun _ _ ↦ by dsimp [ε]; positivity, fun _ _ ↦ by dsimp [ε]; positivity, ?_, ?_, ?_, ?_,
    fun _ ↦ @Integrable.of_finite _ _ _ _ _ _ _ hν_fin _,
    fun _ ↦ @Integrable.of_finite _ _ _ _ _ _ _ hν_fin _, ?_,
    fun z ↦ (horacle_var z).le, ?_, ?_, ?_, ?_⟩
  · intro _ _; simp [D₀, d]
  · intro ω t h_eq
    have h0 : (x ω (t + 1) - xStar ω t) 0 = 0 := by rw [h_eq]; simp
    have hdiff : x ω (t + 1) - xStar ω t =
        WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (t + 3), (1 / 2 : ℝ) ^ (t + 3)] := add_sub_cancel_left _ _
    rw [hdiff] at h0
    simp only [Matrix.cons_val_zero] at h0
    exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 3)).ne' h0
  · intro ω t
    rcases hx_box ω t with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
    rcases hx_box ω (t + 1) with ⟨hy0_lo, hy0_hi, hy1_lo, hy1_hi⟩
    have hsq : ‖x ω (t + 1) - x ω t‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (x ω (t + 1) 0 - x ω t 0), sq_nonneg (x ω (t + 1) 1 - x ω t 1)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num)] at habs
  · intro ω t
    rcases hx_box ω t with ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩
    obtain ⟨hbn0, hbn1⟩ := hnoise_bds ω t
    obtain ⟨hbn0_lo, hbn0_hi⟩ := abs_le.mp hbn0
    have hsq : ‖g ω t‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [g, gf, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hbn1, add_zero]
      nlinarith [sq_nonneg (x ω t 0 - 4 + batchNoise ω t 0), sq_nonneg (x ω t 1 - 6)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num)] at habs
  · intro _; simp
  · intro _ _; simp
  · intro _ _ v
    refine diagonalMatrix_lower_bound (fun i ↦ ?_) v
    fin_cases i <;> norm_num [d]
  · intro _ _ v
    refine diagonalMatrix_inv_lower_bound hd (fun i ↦ ?_) v
    fin_cases i <;> norm_num [d]
  · positivity
  · intro _
    have hgeom : Summable (fun t : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ t) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16)
    refine hgeom.congr fun t ↦ ?_
    dsimp [ε]
    rw [← pow_mul, show (t + 1 + 1) * 2 = 2 * t + 4 by omega, pow_add, pow_mul]
    norm_num; ring
  · intro _
    have heq : (fun t : ℕ ↦ ε (t + 1) ^ 2) = (fun t : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ t) := by
      ext t; dsimp [ε]
      rw [← pow_mul, show (t + 1 + 1) * 2 = 2 * t + 4 by omega, pow_add, pow_mul]
      norm_num; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · intro ω t
    right
    refine ⟨?_, ?_⟩
    · have hdiff : x ω (t + 1) - xStar ω t =
          WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (t + 3), (1 / 2 : ℝ) ^ (t + 3)] := add_sub_cancel_left _ _
      have hsq : ‖x ω (t + 1) - xStar ω t‖ ^ 2 ≤ ε (t + 1) ^ 2 := by
        rw [hdiff, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hpow : (1 / 2 : ℝ) ^ (t + 1 + 1) = 2 * (1 / 2 : ℝ) ^ (t + 3) := by
          rw [show t + 1 + 1 = (t + 2) by omega, show t + 3 = (t + 2) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (t + 3))]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by dsimp [ε]; positivity)] at habs
    · refine mixedL1L2_smooth_on_closedBall G (fun _ _ ↦ zero_le_one) zero_lt_one (fun grp hg ↦ ?_)
      have hε_le1 : ε (t + 1) ≤ 1 := by
        dsimp [ε]
        calc (1 / 2 : ℝ) ^ (t + 1 + 1) ≤ 1 ^ (t + 1 + 1) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = 1 := one_pow _
      rcases hx_box ω t with ⟨hx0_lo, _, hx1_lo, _⟩
      obtain ⟨hbn0, _⟩ := hnoise_bds ω t
      obtain ⟨hbn0_lo, hbn0_hi⟩ := abs_le.mp hbn0
      have hxs := hxStar_eq ω t
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · have hn0 : ‖groupRestrict {0} (xStar ω t)‖ =
            (3 / 4 : ℝ) * x ω t 0 + 3 / 4 - (1 / 4 : ℝ) * batchNoise ω t 0 := by
          have hsq : ‖groupRestrict {0} (xStar ω t)‖ ^ 2 =
              ((3 / 4 : ℝ) * x ω t 0 + 3 / 4 - (1 / 4 : ℝ) * batchNoise ω t 0) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hxs]
            simp [groupRestrict_apply]
          have hq := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at hq
        linarith
      · have hn1 : ‖groupRestrict {1} (xStar ω t)‖ = (5 / 6 : ℝ) * x ω t 1 + 5 / 6 := by
          have hsq : ‖groupRestrict {1} (xStar ω t)‖ ^ 2 =
              ((5 / 6 : ℝ) * x ω t 1 + 5 / 6) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hxs]
            simp [groupRestrict_apply]
          have hq := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at hq
        linarith
  · have hgf_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ gf q.1) := by
      have hlip : LipschitzWith (Real.toNNReal 1) gf := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [Real.coe_toNNReal 1 zero_le_one, dist_eq_norm, dist_eq_norm]
        exact hf_lip u v
      exact hlip.continuous.measurable.comp measurable_fst
    have hnoise_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ noise q.2) :=
      (measurable_of_countable noise).comp measurable_snd
    exact hgf_meas.add hnoise_meas
  · intro z
    rw [integral_fairCoinMeasure]
    ext i
    fin_cases i <;> simp [gradOracle, noise] <;> ring
  · intro _
    exact measurable_of_countable _
  · intro t ω b
    have hrec : ∀ s ≤ t.1, x (Function.update ω t b) s = x ω s := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        have hlt : s < t.1 := Nat.lt_of_succ_le hs
        have hbn : batchNoise (Function.update ω t b) s = batchNoise ω s := by
          have hsT : s < T := hlt.trans t.2
          have hne : (⟨s, hsT⟩ : Fin T) ≠ t := fun h_eq ↦ hlt.ne (congrArg Fin.val h_eq)
          simp [batchNoise, hsT, Function.update_of_ne hne]
        change stepFn (Function.update ω t b) s (x (Function.update ω t b) s) =
          stepFn ω s (x ω s)
        rw [ih (Nat.le_of_succ_le hs)]
        dsimp [stepFn]
        rw [hbn]
    exact hrec t.1 le_rfl
  · intro t ω
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    dsimp [g, batchNoise, gradOracle]
    rw [ite_eq_left t.2, miniBatchAvg_add, miniBatchAvg_const hne (gf (x ω t.1))]
  · intro _
    exact (measurable_of_countable _).aestronglyMeasurable

/-- Joint intended-domain non-vacuity witness for `inexact_proxgen_convergence`: derived from
`inexact_proxgen_stochastic_nonvacuous_witness` by evaluating along a deterministic sample path
`ω₀ := fun _ _ ↦ true` (`T = 1`, `m = 1`), exhibiting a dimension-2 smooth quadratic loss `f`,
structured `mixedL1L2` penalty `h`, non-scalar diagonal preconditioner `D_t = diag(2, 3)`, and
genuinely inexact proximal updates satisfying all hypotheses of `inexact_proxgen_convergence`
simultaneously. -/
theorem inexact_proxgen_nonvacuous_witness :
    ∃ (f h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x g m xStar : ℕ → EuclideanSpace ℝ (Fin 2))
      (D : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (α ε : ℕ → ℝ)
      (L L' δ γ D_bound G_bound ρ₀ μ K Δ : ℝ),
      (∀ t, D t 0 0 ≠ D t 1 1) ∧
      (∀ t, x (t + 1) ≠ xStar t) ∧
      (∀ t, 0 < ε (t + 1)) ∧
      0 < L ∧ (∀ z, HasGradientAt f (gf z) z) ∧
      (∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖) ∧
      Continuous h ∧ BddBelow (Set.range h) ∧
      (∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
        (f (x 0) + h (x 0)) - (f x_opt + h x_opt) ≤ Δ) ∧
      0 ≤ D_bound ∧ (∀ t, ‖x (t + 1) - x t‖ ≤ D_bound) ∧
      0 ≤ G_bound ∧ (∀ t, ‖g t‖ ≤ G_bound) ∧
      0 ≤ ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 ≤ μ ∧ μ < 1 ∧
      (m 0 = (1 - ρ₀) • g 0) ∧
      (∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t) ∧
      0 < δ ∧ 0 < γ ∧
      (∀ t, (D t).PosDef) ∧
      (∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ) ∧
      (∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ) ∧
      (∀ t, 0 < α t) ∧ Antitone α ∧ α 0 < δ / (2 * L) ∧
      (∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t))) ∧
      0 ≤ L' ∧ 0 ≤ K ∧ (∀ t, 0 ≤ ε (t + 1)) ∧
      Summable (fun t ↦ ε (t + 1) ^ 2) ∧ (∑' t, ε (t + 1) ^ 2 ≤ K) ∧
      (∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
        (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
          ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
            (gh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
            IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
              (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
              (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
                ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)),
                  ‖gh u - gh v‖ ≤ L' * ‖u - v‖))) := by
  obtain ⟨_, _, f, h, gf, _, x, g, m_est, xStar, D, α, err,
    L, L', δ, γ, D_bound, G_bound, ρ₀, μ, K, Δ, _, _, _,
    hD_neq, hx_neq, hL, hf_grad, hf_lip, hh_cont, hh_bdd, h_opt,
    hD_b, hx_step, hG_b, hg_bound, hρ0, hρ1, hμ0, hμ1, hm0, hm_rec,
    hδ, hγ, hD_pos, hD_lo, hD_up, hα_pos, hα_anti, hα0, hxStar,
    hL', hK, herr_pos, herr_nn, herr_sum, herr_le, h_approx, _⟩ :=
    inexact_proxgen_stochastic_nonvacuous_witness 1 1 le_rfl
  let ω₀ : Fin 1 → Fin 1 → Bool := fun _ _ ↦ true
  exact ⟨f, h, gf, x ω₀, g ω₀, m_est ω₀, xStar ω₀, D ω₀, α, err ω₀,
    L, L', δ, γ, D_bound, G_bound, ρ₀, μ, K, Δ,
    hD_neq ω₀, hx_neq ω₀, herr_pos ω₀, hL, hf_grad, hf_lip, hh_cont, hh_bdd, h_opt ω₀,
    hD_b, hx_step ω₀, hG_b, hg_bound ω₀, hρ0, hρ1, hμ0, hμ1, hm0 ω₀, hm_rec ω₀,
    hδ, hγ, hD_pos ω₀, hD_lo ω₀, hD_up ω₀, hα_pos, hα_anti, hα0, hxStar ω₀,
    hL', hK, herr_nn ω₀, herr_sum ω₀, herr_le ω₀, h_approx ω₀⟩

end StructuredProxGenSpecialization

end Papers.arxiv_2102_03869
