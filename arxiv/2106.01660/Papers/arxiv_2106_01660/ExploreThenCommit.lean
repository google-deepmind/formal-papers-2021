module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.LeastSquares

import Papers.arxiv_2106_01660.SubspaceConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explore-Then-Commit Algorithm and Online-to-Batch Simple Regret Reduction

This module formalizes Section 4 (``) and the online-to-batch pure-exploration
reduction from Section 6 (``) of *Bandit Phase Retrieval*
(`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01660.etcExploreRounds`, `Papers.arxiv_2106_01660.etcLambda`,
  `Papers.arxiv_2106_01660.etcExploreAction`, `Papers.arxiv_2106_01660.etcCycleAction`,
  `Papers.arxiv_2106_01660.clsConstraintSet`, `Papers.arxiv_2106_01660.eq_alg1`,
  `Papers.arxiv_2106_01660.eq_alg2`: explore-then-commit schedule, constrained least-squares set
  (``), and Section 4 error bounds (``, ``).
- `Papers.arxiv_2106_01660.measurableLeastSquaresEstimator`,
  `Papers.arxiv_2106_01660.etcPolicy`, `Papers.arxiv_2106_01660.thm_opt`,
  `Papers.arxiv_2106_01660.thm_opt_sixty_four`: measurable constrained least-squares estimator,
  concrete explore-then-commit policy, and Theorem 5 (``).
- `Papers.arxiv_2106_01660.uniformIndexOfGaussian`,
  `Papers.arxiv_2106_01660.onlineToBatchPolicy`,
  `Papers.arxiv_2106_01660.simpleRegret_uniformSample_eq_cumulativeRegret_div`:
  Section 6 online-to-batch simple regret reduction (``).

## Source correspondence

- Section 4 (``, ``, ``, ``,
  ``, lines 361–427) and Section 6 (``, lines 629–638).
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Explore-Then-Commit Parameters, Actions, and Constrained Least-Squares Set -/

/-- Number of exploration rounds $m = \lceil 4 d \sqrt{n \log n} / r^2 \rceil$ (Section 4). -/
noncomputable def etcExploreRounds (d n : ℕ) (r : ℝ) : ℕ :=
  Nat.ceil (4 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / r ^ 2)
/-- Definitional equality for `etcExploreRounds`. -/
lemma etcExploreRounds_def (d n : ℕ) (r : ℝ) :
    etcExploreRounds d n r =
      Nat.ceil (4 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / r ^ 2) := rfl
/-- Exploration perturbation weight $\lambda = \min(1/2, \sqrt{\alpha}/4)$ (Section 4). -/
noncomputable def etcLambda (α : ℝ) : ℝ := min (1 / 2) (Real.sqrt α / 4)
/-- Definitional equality for `etcLambda`. -/
lemma etcLambda_def (α : ℝ) : etcLambda α = min (1 / 2) (Real.sqrt α / 4) := rfl
/-- `etcLambda α` is always non-negative. -/
lemma etcLambda_nonneg (α : ℝ) : 0 ≤ etcLambda α :=
  le_min (by norm_num) (div_nonneg (Real.sqrt_nonneg α) (by norm_num))
/-- `etcLambda α` is strictly positive whenever $\alpha > 0$. -/
lemma etcLambda_pos {α : ℝ} (hα : 0 < α) : 0 < etcLambda α :=
  lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hα) (by norm_num))
/-- `etcLambda α ≤ 1 / 2` for all $\alpha \in \mathbb{R}$. -/
lemma etcLambda_le_half (α : ℝ) : etcLambda α ≤ 1 / 2 := min_le_left _ _
/-- `etcLambda α ≤ \sqrt{\alpha} / 4` for all $\alpha \in \mathbb{R}$. -/
lemma etcLambda_le_sqrt_div_four (α : ℝ) : etcLambda α ≤ Real.sqrt α / 4 := min_le_right _ _
/-- For $\alpha \in [0, 4]$, $\mathrm{etcLambda}(\alpha)^2 = \alpha / 16$. -/
lemma etcLambda_sq {α : ℝ} (hα0 : 0 ≤ α) (hα4 : α ≤ 4) : etcLambda α ^ 2 = α / 16 := by
  have hsqrt : Real.sqrt α ≤ 2 := (Real.sqrt_le_sqrt hα4).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have heq : etcLambda α = Real.sqrt α / 4 := min_eq_right (by linarith)
  rw [heq, div_pow, Real.sq_sqrt hα0]; norm_num

/-- The $2d$ exploration actions $(1 - \lambda) \widehat{A}_w \pm \lambda e_k$ (Section 4). -/
noncomputable def etcExploreAction {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (k : Fin d) (σ : Bool) : EuclideanSpace ℝ (Fin d) :=
  (1 - etcLambda α) • A_w + (if σ then etcLambda α else -etcLambda α) • stdBasisVec d k
/-- Definitional equality for `etcExploreAction`. -/
lemma etcExploreAction_def {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : Fin d) (σ : Bool) :
    etcExploreAction A_w α k σ =
      (1 - etcLambda α) • A_w + (if σ then etcLambda α else -etcLambda α) • stdBasisVec d k := rfl
/-- If $\widehat{A}_w \in \mathbb{B}^d_1$, every exploration action lies in $\mathbb{B}^d_1$. -/
theorem etcExploreAction_mem_euclideanBall {d : ℕ} {A_w : EuclideanSpace ℝ (Fin d)}
    (hA : A_w ∈ euclideanBall d 1) (α : ℝ) (k : Fin d) (σ : Bool) :
    etcExploreAction A_w α k σ ∈ euclideanBall d 1 := by
  rw [mem_euclideanBall_iff] at hA ⊢
  have hlam0 : 0 ≤ etcLambda α := etcLambda_nonneg α
  have h1lam : 0 ≤ 1 - etcLambda α := by linarith [etcLambda_le_half α]
  have hσ_norm : ‖(if σ then etcLambda α else -etcLambda α) • stdBasisVec d k‖ = etcLambda α := by
    rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs]
    cases σ <;> simp [abs_of_nonneg hlam0]
  calc ‖etcExploreAction A_w α k σ‖
    _ ≤ ‖(1 - etcLambda α) • A_w‖ +
          ‖(if σ then etcLambda α else -etcLambda α) • stdBasisVec d k‖ := norm_add_le _ _
    _ = (1 - etcLambda α) * ‖A_w‖ + etcLambda α := by
      rw [norm_smul, Real.norm_of_nonneg h1lam, hσ_norm]
    _ ≤ (1 - etcLambda α) * 1 + etcLambda α := by gcongr
    _ = 1 := by ring
/-- Cyclic $2d$-periodic exploration schedule over the $2d$ actions (Section 4). -/
noncomputable def etcCycleAction {d : ℕ} (hd : 0 < d) (A_w : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  etcExploreAction A_w α ⟨(t / 2) % d, Nat.mod_lt _ hd⟩ (decide (t % 2 = 0))
/-- Definitional equality for `etcCycleAction`. -/
lemma etcCycleAction_def {d : ℕ} (hd : 0 < d) (A_w : EuclideanSpace ℝ (Fin d)) (α : ℝ) (t : ℕ) :
    etcCycleAction hd A_w α t =
      etcExploreAction A_w α ⟨(t / 2) % d, Nat.mod_lt _ hd⟩ (decide (t % 2 = 0)) := rfl
/-- Every action in the cyclic exploration schedule belongs to $\mathbb{B}^d_1$ whenever
$\widehat{A}_w \in \mathbb{B}^d_1$. -/
lemma etcCycleAction_mem_euclideanBall {d : ℕ} (hd : 0 < d)
    {A_w : EuclideanSpace ℝ (Fin d)} (hA : A_w ∈ euclideanBall d 1) (α : ℝ) (t : ℕ) :
    etcCycleAction hd A_w α t ∈ euclideanBall d 1 := etcExploreAction_mem_euclideanBall hA α _ _
/-- Every action in the cyclic exploration schedule is of the form `etcExploreAction A_w α k σ`. -/
lemma etcCycleAction_exists_etcExploreAction {d : ℕ} (hd : 0 < d)
    (A_w : EuclideanSpace ℝ (Fin d)) (α : ℝ) (t : ℕ) :
    ∃ (k : Fin d) (σ : Bool), etcCycleAction hd A_w α t = etcExploreAction A_w α k σ :=
  ⟨⟨(t / 2) % d, Nat.mod_lt _ hd⟩, decide (t % 2 = 0), rfl⟩
/-- At even cycle index $t = 2 d q + 2 k$, `etcCycleAction` plays
`etcExploreAction A_w α k true`. -/
lemma etcCycleAction_even {d : ℕ} (hd : 0 < d) (A_w : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (q : ℕ) (k : Fin d) :
    etcCycleAction hd A_w α (2 * d * q + 2 * k.val) = etcExploreAction A_w α k true := by
  unfold etcCycleAction
  have h2 : 2 * d * q + 2 * k.val = 2 * (k.val + d * q) := by ring
  have hdiv : (2 * d * q + 2 * k.val) / 2 = k.val + d * q := by omega
  have hmod_d : ((2 * d * q + 2 * k.val) / 2) % d = k.val := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  have hmod_2 : (2 * d * q + 2 * k.val) % 2 = 0 := by omega
  have hfin : (⟨((2 * d * q + 2 * k.val) / 2) % d, Nat.mod_lt _ hd⟩ : Fin d) = k := by
    ext; exact hmod_d
  simp [hfin, hmod_2]
/-- At odd cycle index $t = 2 d q + 2 k + 1$, `etcCycleAction` plays
`etcExploreAction A_w α k false`. -/
lemma etcCycleAction_odd {d : ℕ} (hd : 0 < d) (A_w : EuclideanSpace ℝ (Fin d))
    (α : ℝ) (q : ℕ) (k : Fin d) :
    etcCycleAction hd A_w α (2 * d * q + 2 * k.val + 1) = etcExploreAction A_w α k false := by
  unfold etcCycleAction
  have h2 : 2 * d * q + 2 * k.val + 1 = 2 * (k.val + d * q) + 1 := by ring
  have hdiv : (2 * d * q + 2 * k.val + 1) / 2 = k.val + d * q := by omega
  have hmod_d : ((2 * d * q + 2 * k.val + 1) / 2) % d = k.val := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  have hmod_2 : (2 * d * q + 2 * k.val + 1) % 2 = 1 := by omega
  have hfin : (⟨((2 * d * q + 2 * k.val + 1) / 2) % d, Nat.mod_lt _ hd⟩ : Fin d) = k := by
    ext; exact hmod_d
  simp [hfin, hmod_2]

/-- Constrained least-squares parameter set (``, Section 4, line 382). -/
noncomputable def clsConstraintSet {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d)) (r α : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ ∈ euclideanBall d r | r * Real.sqrt α ≤ ⟪A_w, θ⟫_ℝ}
/-- Definitional equality for `clsConstraintSet`. -/
lemma clsConstraintSet_def {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d)) (r α : ℝ) :
    clsConstraintSet A_w r α = {θ ∈ euclideanBall d r | r * Real.sqrt α ≤ ⟪A_w, θ⟫_ℝ} := rfl
/-- Membership characterization for `clsConstraintSet`. -/
@[simp, grind =] lemma mem_clsConstraintSet_iff {d : ℕ} {A_w : EuclideanSpace ℝ (Fin d)}
    {r α : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ clsConstraintSet A_w r α ↔ ‖θ‖ ≤ r ∧ r * Real.sqrt α ≤ ⟪A_w, θ⟫_ℝ := by
  simp [clsConstraintSet]
/-- Whenever $r \le 1$, `clsConstraintSet A_w r α` is contained in $\mathbb{B}^d_1$. -/
lemma clsConstraintSet_subset_euclideanBall {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : r ≤ 1) (α : ℝ) : clsConstraintSet A_w r α ⊆ euclideanBall d 1 :=
  fun _ hθ ↦ euclideanBall_subset_euclideanBall hr hθ.1
/-- `clsConstraintSet A_w r α` is compact in $\mathbb{R}^d$. -/
lemma isCompact_clsConstraintSet {d : ℕ} (A_w : EuclideanSpace ℝ (Fin d)) (r α : ℝ) :
    IsCompact (clsConstraintSet A_w r α) := by
  change IsCompact (euclideanBall d r ∩ {θ | r * Real.sqrt α ≤ ⟪A_w, θ⟫_ℝ})
  exact (isCompact_euclideanBall d r).inter_right
    (isClosed_le continuous_const (continuous_const.inner continuous_id'))
/-- Sign-choice membership in `clsConstraintSet` (Section 4, line 373). -/
theorem mem_clsConstraintSet_or_neg {d : ℕ} {A_w θ_star : EuclideanSpace ℝ (Fin d)}
    {r α : ℝ} (hα : 0 ≤ α)
    (hθ : θ_star ∈ euclideanSphere d r) (halign : α * r ^ 2 ≤ ⟪A_w, θ_star⟫_ℝ ^ 2) :
    θ_star ∈ clsConstraintSet A_w r α ∨ -θ_star ∈ clsConstraintSet A_w r α := by
  have hnorm : ‖θ_star‖ = r := mem_euclideanSphere_iff.mp hθ
  have hsq : (r * Real.sqrt α) ^ 2 ≤ |⟪A_w, θ_star⟫_ℝ| ^ 2 := by
    rw [sq_abs]
    calc (r * Real.sqrt α) ^ 2 = α * r ^ 2 := by rw [mul_pow, Real.sq_sqrt hα]; ring
      _ ≤ ⟪A_w, θ_star⟫_ℝ ^ 2 := halign
  have habs : r * Real.sqrt α ≤ |⟪A_w, θ_star⟫_ℝ| :=
    (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2
  rcases le_total 0 ⟪A_w, θ_star⟫_ℝ with hpos | hneg
  · left; rw [mem_clsConstraintSet_iff]; exact ⟨hnorm.le, by rwa [abs_of_nonneg hpos] at habs⟩
  · right; rw [mem_clsConstraintSet_iff, norm_neg, inner_neg_right]
    exact ⟨hnorm.le, by rwa [abs_of_nonpos hneg] at habs⟩

/-! ### 2. Section 4 Proof Inequalities (`` and ``) -/

/-- Lower bound on $\langle A_t, \hat{\theta} + \theta \rangle$ for exploration actions. -/
theorem inner_etcExploreAction_add_ge {d : ℕ} {A_w θ_hat θ : EuclideanSpace ℝ (Fin d)}
    {r α : ℝ} (hr : 0 ≤ r)
    (hθ_hat : θ_hat ∈ clsConstraintSet A_w r α) (hθ : θ ∈ clsConstraintSet A_w r α)
    (k : Fin d) (σ : Bool) :
    (Real.sqrt α / 2) * r ≤ ⟪etcExploreAction A_w α k σ, θ_hat + θ⟫_ℝ := by
  rw [mem_clsConstraintSet_iff] at hθ_hat hθ
  have hlam0 : 0 ≤ etcLambda α := etcLambda_nonneg α
  have hlam_half : etcLambda α ≤ 1 / 2 := etcLambda_le_half α
  have hlam_sqrt : etcLambda α ≤ Real.sqrt α / 4 := etcLambda_le_sqrt_div_four α
  have h1lam : 1 / 2 ≤ 1 - etcLambda α := by linarith
  have h_sum_norm : ‖θ_hat + θ‖ ≤ 2 * r :=
    (norm_add_le θ_hat θ).trans (by linarith [hθ_hat.1, hθ.1])
  have h_basis_abs : |⟪stdBasisVec d k, θ_hat + θ⟫_ℝ| ≤ 2 * r := by
    calc |⟪stdBasisVec d k, θ_hat + θ⟫_ℝ|
      _ ≤ ‖stdBasisVec d k‖ * ‖θ_hat + θ‖ := abs_real_inner_le_norm _ _
      _ = ‖θ_hat + θ‖ := by rw [norm_stdBasisVec, one_mul]
      _ ≤ 2 * r := h_sum_norm
  have h_basis_ge : -2 * etcLambda α * r ≤
      (if σ then etcLambda α else -etcLambda α) * ⟪stdBasisVec d k, θ_hat + θ⟫_ℝ := by
    have habs := abs_le.mp h_basis_abs
    cases σ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
  have h_warm_ge : 2 * (1 - etcLambda α) * (r * Real.sqrt α) ≤
      (1 - etcLambda α) * ⟪A_w, θ_hat + θ⟫_ℝ := by
    rw [inner_add_right]
    have h_add : 2 * (r * Real.sqrt α) ≤ ⟪A_w, θ_hat⟫_ℝ + ⟪A_w, θ⟫_ℝ := by
      linarith [hθ_hat.2, hθ.2]
    nlinarith
  have h_expand : ⟪etcExploreAction A_w α k σ, θ_hat + θ⟫_ℝ =
      (1 - etcLambda α) * ⟪A_w, θ_hat + θ⟫_ℝ +
        (if σ then etcLambda α else -etcLambda α) * ⟪stdBasisVec d k, θ_hat + θ⟫_ℝ := by
    unfold etcExploreAction; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [h_expand]
  have h_r_sqrt : 0 ≤ r * Real.sqrt α := mul_nonneg hr (Real.sqrt_nonneg α)
  have h_warm1 : r * Real.sqrt α ≤ 2 * (1 - etcLambda α) * (r * Real.sqrt α) := by nlinarith
  have h_bas1 : -(Real.sqrt α / 2) * r ≤ -2 * etcLambda α * r := by nlinarith
  linarith
/-- Squared single-round curvature lower bound for exploration actions (Section 4). -/
theorem mul_sq_inner_etcExploreAction_sub_le {d : ℕ} {A_w θ_hat θ : EuclideanSpace ℝ (Fin d)}
    {r α : ℝ} (hr : 0 ≤ r) (hα : 0 ≤ α)
    (hθ_hat : θ_hat ∈ clsConstraintSet A_w r α) (hθ : θ ∈ clsConstraintSet A_w r α)
    (k : Fin d) (σ : Bool) :
    (α * r ^ 2 / 4) * ⟪etcExploreAction A_w α k σ, θ_hat - θ⟫_ℝ ^ 2 ≤
      ⟪etcExploreAction A_w α k σ, θ_hat - θ⟫_ℝ ^ 2 *
        ⟪etcExploreAction A_w α k σ, θ_hat + θ⟫_ℝ ^ 2 := by
  have hge := inner_etcExploreAction_add_ge hr hθ_hat hθ k σ
  have hsq : α * r ^ 2 / 4 ≤ ⟪etcExploreAction A_w α k σ, θ_hat + θ⟫_ℝ ^ 2 := by
    calc α * r ^ 2 / 4 = ((Real.sqrt α / 2) * r) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hα]; ring
      _ ≤ ⟪etcExploreAction A_w α k σ, θ_hat + θ⟫_ℝ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hge 2
  rw [mul_comm (⟪etcExploreAction A_w α k σ, θ_hat - θ⟫_ℝ ^ 2)]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
/-- Section 4 inequality (``, line 390). -/
theorem eq_alg1 {d m : ℕ} {A_w θ_hat θ : EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 ≤ α)
    (hθ_hat : θ_hat ∈ clsConstraintSet A_w ‖θ‖ α) (hθ : θ ∈ clsConstraintSet A_w ‖θ‖ α)
    {A : Fin m → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ t : Fin m, ∃ (k : Fin d) (σ : Bool), A t = etcExploreAction A_w α k σ) :
    (α * ‖θ‖ ^ 2 / 4) * (∑ t : Fin m, ⟪A t, θ_hat - θ⟫_ℝ ^ 2) ≤
      phaseRetrievalError A θ θ_hat := by
  rw [Finset.mul_sum, phaseRetrievalError_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨k, σ, ht⟩ := hA t; rw [ht]
  exact mul_sq_inner_etcExploreAction_sub_le (norm_nonneg θ) hα hθ_hat hθ k σ
/-- Polarization identity for $(1 - \lambda) \widehat{A}_w \pm \lambda e_k$ (Section 4). -/
theorem sq_inner_etcExploreAction_true_add_false {d : ℕ}
    (A_w θ_hat θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : Fin d) :
    ⟪etcExploreAction A_w α k true, θ_hat - θ⟫_ℝ ^ 2 +
        ⟪etcExploreAction A_w α k false, θ_hat - θ⟫_ℝ ^ 2 =
      2 * (1 - etcLambda α) ^ 2 * ⟪A_w, θ_hat - θ⟫_ℝ ^ 2 +
        2 * etcLambda α ^ 2 * ⟪stdBasisVec d k, θ_hat - θ⟫_ℝ ^ 2 := by
  simp only [etcExploreAction, ↓reduceIte, Bool.false_eq_true, inner_add_left,
    real_inner_smul_left]; ring

private lemma sum_range_pair (g : ℕ → ℝ) :
    ∀ d : ℕ, ∑ k ∈ Finset.range d, (g (2 * k) + g (2 * k + 1)) = ∑ j ∈ Finset.range (2 * d), g j
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_range_pair g d, show 2 * (d + 1) = 2 * d + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
private lemma sum_range_blocks (d : ℕ) (f : ℕ → ℝ) :
    ∀ K : ℕ, (∑ q ∈ Finset.range K, ∑ j ∈ Finset.range (2 * d), f (2 * d * q + j)) =
      ∑ t ∈ Finset.range (2 * d * K), f t
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_range_blocks d f K,
      show 2 * d * (K + 1) = 2 * d * K + 2 * d by ring, Finset.sum_range_add]

/-- Single full-cycle ($2d$-round) Parseval lower bound for `etcCycleAction`. -/
theorem sum_cycle_block_etcCycleAction_ge {d : ℕ} (hd : 0 < d)
    (A_w θ_hat θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (q : ℕ) :
    2 * etcLambda α ^ 2 * ‖θ_hat - θ‖ ^ 2 ≤
      ∑ j ∈ Finset.range (2 * d),
        ⟪etcCycleAction hd A_w α (2 * d * q + j), θ_hat - θ⟫_ℝ ^ 2 := by
  let g : ℕ → ℝ := fun j ↦ ⟪etcCycleAction hd A_w α (2 * d * q + j), θ_hat - θ⟫_ℝ ^ 2
  rw [← sum_range_pair g d, ← Fin.sum_univ_eq_sum_range (fun k ↦ g (2 * k) + g (2 * k + 1)),
    ← sum_sq_inner_stdBasisVec (θ_hat - θ), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [g]
  rw [etcCycleAction_even hd A_w α q k,
    show 2 * d * q + (2 * k.val + 1) = 2 * d * q + 2 * k.val + 1 by omega,
    etcCycleAction_odd hd A_w α q k, sq_inner_etcExploreAction_true_add_false]
  linarith [show 0 ≤ 2 * (1 - etcLambda α) ^ 2 * ⟪A_w, θ_hat - θ⟫_ℝ ^ 2 by positivity]
/-- Cycle-count lower bound on the exploration Gram sum (Section 4, lines 409–410). -/
theorem sum_etcCycleAction_ge_div {d m : ℕ} (hd : 0 < d)
    (A_w θ_hat θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    2 * etcLambda α ^ 2 * ((m / (2 * d) : ℕ) : ℝ) * ‖θ_hat - θ‖ ^ 2 ≤
      ∑ t : Fin m, ⟪etcCycleAction hd A_w α t.val, θ_hat - θ⟫_ℝ ^ 2 := by
  let f : ℕ → ℝ := fun t ↦ ⟪etcCycleAction hd A_w α t, θ_hat - θ⟫_ℝ ^ 2
  let K : ℕ := m / (2 * d)
  rw [Fin.sum_univ_eq_sum_range f]
  calc 2 * etcLambda α ^ 2 * (K : ℝ) * ‖θ_hat - θ‖ ^ 2
    _ = ∑ _q ∈ Finset.range K, (2 * etcLambda α ^ 2 * ‖θ_hat - θ‖ ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ q ∈ Finset.range K, ∑ j ∈ Finset.range (2 * d), f (2 * d * q + j) :=
      Finset.sum_le_sum fun q _ ↦ sum_cycle_block_etcCycleAction_ge hd A_w θ_hat θ α q
    _ = ∑ t ∈ Finset.range (2 * d * K), f t := sum_range_blocks d f K
    _ ≤ ∑ t ∈ Finset.range m, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mul_div_le m (2 * d)))
        (fun t _ _ ↦ sq_nonneg _)
/-- Fractional cycle-count lower bound on the exploration Gram sum (Section 4, line 411). -/
theorem sum_etcCycleAction_ge_sub_one {d m : ℕ} (hd : 0 < d)
    (A_w θ_hat θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    2 * etcLambda α ^ 2 * ((m : ℝ) / (2 * (d : ℝ)) - 1) * ‖θ_hat - θ‖ ^ 2 ≤
      ∑ t : Fin m, ⟪etcCycleAction hd A_w α t.val, θ_hat - θ⟫_ℝ ^ 2 := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hdiv_le : (m : ℝ) / (2 * (d : ℝ)) - 1 ≤ ((m / (2 * d) : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hlt_nat : m < m / (2 * d) * (2 * d) + 2 * d :=
      Nat.lt_div_mul_add (a := m) (b := 2 * d) (by omega)
    have hlt_nat' : m < (m / (2 * d) + 1) * (2 * d) := by rwa [add_one_mul]
    exact_mod_cast hlt_nat'.le
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (sq_nonneg _)).trans
    (sum_etcCycleAction_ge_div hd A_w θ_hat θ α)
/-- Pointwise Section 4 inequality (``, line 391). -/
theorem eq_alg2_pointwise {d m : ℕ} (hd : 0 < d)
    {A_w θ_hat θ : EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 ≤ α)
    (hθ_hat : θ_hat ∈ clsConstraintSet A_w ‖θ‖ α) (hθ : θ ∈ clsConstraintSet A_w ‖θ‖ α) :
    (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) * ‖θ_hat - θ‖ ^ 2 ≤
      phaseRetrievalError (fun t : Fin m ↦ etcCycleAction hd A_w α t.val) θ θ_hat := by
  have h1 := eq_alg1 hα hθ_hat hθ
    (A := fun t : Fin m ↦ etcCycleAction hd A_w α t.val)
    (fun t ↦ etcCycleAction_exists_etcExploreAction hd A_w α t.val)
  have h2 := sum_etcCycleAction_ge_sub_one (m := m) hd A_w θ_hat θ α
  calc (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) * ‖θ_hat - θ‖ ^ 2
    _ = (α * ‖θ‖ ^ 2 / 4) *
          (2 * etcLambda α ^ 2 * ((m : ℝ) / (2 * (d : ℝ)) - 1) * ‖θ_hat - θ‖ ^ 2) := by ring
    _ ≤ (α * ‖θ‖ ^ 2 / 4) *
          (∑ t : Fin m, ⟪etcCycleAction hd A_w α t.val, θ_hat - θ⟫_ℝ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ phaseRetrievalError (fun t : Fin m ↦ etcCycleAction hd A_w α t.val) θ θ_hat := h1
private lemma integrable_norm_sub_sq_of_mem_euclideanBall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ‖θ‖ ≤ 1) {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hmeas : AEMeasurable θ_hat μ)
    (hmem : ∀ ω, θ_hat ω ∈ euclideanBall d 1) :
    Integrable (fun ω ↦ ‖θ_hat ω - θ‖ ^ 2) μ := by
  have hcont : Continuous (fun φ : EuclideanSpace ℝ (Fin d) ↦ ‖φ - θ‖ ^ 2) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
  refine Integrable.mono' (integrable_const (4 : ℝ))
    (hcont.measurable.comp_aemeasurable hmeas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖θ_hat ω‖ ≤ 1 := mem_euclideanBall_iff.mp (hmem ω)
  have h2 : ‖θ_hat ω - θ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
/-- Section 4 inequality in expectation (``, lines 387–391). -/
theorem eq_alg2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} (hd : 0 < d) {A_w θ : EuclideanSpace ℝ (Fin d)}
    (hA_w : A_w ∈ euclideanBall d 1) (hθ_norm : ‖θ‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hθ : θ ∈ clsConstraintSet A_w ‖θ‖ α)
    {η X : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪etcCycleAction hd A_w α t.val, θ⟫_ℝ ^ 2 + η ω t)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hθ_hat_meas : AEMeasurable θ_hat μ)
    (hLS : ∀ ω, IsLeastSquaresEstimator (clsConstraintSet A_w ‖θ‖ α)
      (fun t : Fin m ↦ etcCycleAction hd A_w α t.val) (X ω) (θ_hat ω)) :
    (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) *
        (∫ ω, ‖θ_hat ω - θ‖ ^ 2 ∂μ) ≤
      9 * (1 + (d : ℝ) * Real.log (98 * (m : ℝ))) := by
  let A : Fin m → EuclideanSpace ℝ (Fin d) := fun t ↦ etcCycleAction hd A_w α t.val
  have hΘ_sub : clsConstraintSet A_w ‖θ‖ α ⊆ euclideanBall d 1 :=
    clsConstraintSet_subset_euclideanBall A_w hθ_norm α
  have hA_mem : ∀ t : Fin m, A t ∈ euclideanBall d 1 :=
    fun t ↦ etcCycleAction_mem_euclideanBall hd hA_w α t.val
  have h_cor := cor_conc_b_ambient_dim hΘ_sub hA_mem hθ hη hX hθ_hat_meas hLS
  have h_norm_int := integrable_norm_sub_sq_of_mem_euclideanBall hθ_norm hθ_hat_meas
    (fun ω ↦ hΘ_sub (hLS ω).1)
  have h_err_int : Integrable (fun ω ↦ phaseRetrievalError A θ (θ_hat ω)) μ := by
    have hm : AEStronglyMeasurable (fun ω ↦ phaseRetrievalError A θ (θ_hat ω)) μ := by
      refine (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ ?_).aestronglyMeasurable
      have h1 : Measurable (fun φ : EuclideanSpace ℝ (Fin d) ↦ ⟪A t, φ - θ⟫_ℝ ^ 2) :=
        ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).measurable
      have h2 : Measurable (fun φ : EuclideanSpace ℝ (Fin d) ↦ ⟪A t, φ + θ⟫_ℝ ^ 2) :=
        ((continuous_const.inner (continuous_id.add continuous_const)).pow 2).measurable
      exact (h1.comp_aemeasurable hθ_hat_meas).mul (h2.comp_aemeasurable hθ_hat_meas)
    refine Integrable.mono' (integrable_const (m : ℝ)) hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (phaseRetrievalError_nonneg A θ (θ_hat ω))]
    exact phaseRetrievalError_le_card_of_mem_euclideanBall hA_mem (hΘ_sub hθ) (hΘ_sub (hLS ω).1)
  calc (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) *
        (∫ ω, ‖θ_hat ω - θ‖ ^ 2 ∂μ)
    _ = ∫ ω, ((α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) *
          ‖θ_hat ω - θ‖ ^ 2) ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, phaseRetrievalError A θ (θ_hat ω) ∂μ :=
      integral_mono (h_norm_int.const_mul _) h_err_int
        (fun ω ↦ eq_alg2_pointwise hd hα (hLS ω).1 hθ)
    _ ≤ 9 * (1 + (d : ℝ) * Real.log (98 * (m : ℝ))) := h_cor

/-! ### 3. Sign Symmetry and Measurable Constrained Least-Squares Selector -/

/-- Sign invariance of `rewardPrefix`. -/
theorem rewardPrefix_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) (k : ℕ) :
    ∀ hk : k ≤ n, rewardPrefix π (-θ) ζ η k hk = rewardPrefix π θ ζ η k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; ext i
    rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
      observedReward_def, observedReward_def, playedAction_def, playedAction_def,
      ih i.val i.isLt (lt_of_lt_of_le i.isLt hk).le, inner_neg_right, neg_sq]
/-- Sign invariance of `playedAction`. -/
@[simp] theorem playedAction_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction π (-θ) t ω = playedAction π θ t ω := by simp [playedAction_def, rewardPrefix_neg]
/-- Sign invariance of `observedReward`. -/
@[simp] theorem observedReward_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    observedReward π (-θ) t ω = observedReward π θ t ω := by simp [observedReward_def]
/-- Sign invariance of `fullRewards`. -/
@[simp] theorem fullRewards_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    fullRewards π (-θ) ω = fullRewards π θ ω := by ext t; simp [fullRewards_def]
/-- Sign invariance of `recommendedAction`. -/
@[simp] theorem recommendedAction_neg {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    recommendedAction π (-θ) ω = recommendedAction π θ ω := by simp [recommendedAction_def]
/-- Sign invariance of `cumulativeRegret`. -/
@[simp] theorem cumulativeRegret_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret π (-θ) = cumulativeRegret π θ := by simp [cumulativeRegret_eq]
/-- Sign invariance of `simpleRegret`. -/
@[simp] theorem simpleRegret_neg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    simpleRegret π (-θ) = simpleRegret π θ := by simp [simpleRegret_eq]
/-- Non-negativity of `leastSquaresLoss`. -/
lemma leastSquaresLoss_nonneg {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ leastSquaresLoss A X θ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Continuity of `X ↦ leastSquaresLoss A X θ` for fixed $A$ and $\theta$. -/
lemma continuous_leastSquaresLoss_left {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun X : Fin m → ℝ ↦ leastSquaresLoss A X θ) := by
  simp_rw [leastSquaresLoss_def]; fun_prop
/-- Continuity of `θ ↦ leastSquaresLoss A X θ` for fixed $A$ and $X$. -/
lemma continuous_leastSquaresLoss_right {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ leastSquaresLoss A X θ) := by
  simp_rw [leastSquaresLoss_def]; fun_prop
private lemma bddBelow_image_leastSquaresLoss {d m : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : BddBelow ((leastSquaresLoss A X) '' K) :=
  ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact leastSquaresLoss_nonneg A X θ⟩
/-- For any $K \subseteq \mathbb{R}^d$, $X \mapsto \inf_{\theta \in K} \mathcal{L}(X, \theta)$ is
Borel measurable. -/
lemma measurable_sInf_image_leastSquaresLoss {d m : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (fun X : Fin m → ℝ ↦ sInf ((leastSquaresLoss A X) '' K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [measurable_const]
  · refine UpperSemicontinuous.measurable (fun X c hc ↦ ?_)
    obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hK.image _) hc
    filter_upwards [(continuous_leastSquaresLoss_left A θ₀).tendsto X (gt_mem_nhds hlt)] with X' hX'
    exact (csInf_le (bddBelow_image_leastSquaresLoss A X' K)
      (Set.mem_image_of_mem _ hθ₀)).trans_lt hX'

/-- Helper returning the first element in a list minimizing a real-valued score `g`. -/
noncomputable def listArgmin {α : Type*} (g : α → ℝ) (default : α) : List α → α
  | [] => default
  | [a] => a
  | a :: b :: rest =>
    let best := listArgmin g default (b :: rest)
    if g a ≤ g best then a else best
private lemma listArgmin_mem {α : Type*} (g : α → ℝ) (default : α) :
    ∀ {L : List α}, L ≠ [] → listArgmin g default L ∈ L
  | [], h => (h rfl).elim
  | [_], _ => List.mem_singleton.mpr rfl
  | a :: b :: rest, _ => by
    simp only [listArgmin]; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (listArgmin_mem g default (List.cons_ne_nil b rest))
private lemma listArgmin_le {α : Type*} (g : α → ℝ) (default : α) :
    ∀ {L : List α} {x : α}, x ∈ L → g (listArgmin g default L) ≤ g x
  | [], _, hx => by cases hx
  | [a], x, hx => by rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: rest, x, hx => by
    simp only [listArgmin]
    have ih : ∀ y ∈ b :: rest, g (listArgmin g default (b :: rest)) ≤ g y :=
      fun _ hy ↦ listArgmin_le g default hy
    rcases List.mem_cons.mp hx with rfl | htail
    · split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le]
    · split_ifs with hle <;> [exact hle.trans (ih x htail); exact ih x htail]
private lemma measurable_comp_listArgmin {Ω α : Type*} [MeasurableSpace Ω]
    (g : Ω → α → ℝ) (hg : ∀ a : α, Measurable (fun ω ↦ g ω a)) (default : α) :
    ∀ (L : List α), Measurable (fun ω ↦ g ω (listArgmin (g ω) default L))
  | [] => hg default
  | [a] => hg a
  | a :: b :: rest => by
    have ih := measurable_comp_listArgmin g hg default (b :: rest)
    have h_eq : (fun ω ↦ g ω (listArgmin (g ω) default (a :: b :: rest))) =
        fun ω ↦ if g ω a ≤ g ω (listArgmin (g ω) default (b :: rest)) then g ω a
          else g ω (listArgmin (g ω) default (b :: rest)) := by
      ext ω; simp only [listArgmin]; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite (measurableSet_le (hg a) ih) (hg a) ih
private lemma measurable_listArgmin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (g : Ω → α → ℝ) (hg : ∀ a : α, Measurable (fun ω ↦ g ω a)) (default : α) :
    ∀ (L : List α), Measurable (fun ω ↦ listArgmin (g ω) default L)
  | [] => measurable_const
  | [_] => measurable_const
  | a :: b :: rest => by
    simp only [listArgmin]
    exact Measurable.ite
      (measurableSet_le (hg a) (measurable_comp_listArgmin g hg default (b :: rest)))
      measurable_const (measurable_listArgmin g hg default (b :: rest))

/-- Every nonempty compact set $\Theta \subseteq \mathbb{R}^d$ admits a nonempty finite $r$-net
contained in $\Theta$. -/
lemma exists_finset_cover_of_isCompact {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      C.Nonempty ∧ (∀ y ∈ C, y ∈ Θ) ∧ ∀ θ ∈ Θ, ∃ y ∈ C, ‖θ - y‖ ≤ r := by
  obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ :=
    hΘ_comp.elim_finite_subcover_image (c := fun y ↦ Metric.ball y r)
      (fun y _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hr))
  have hC_all : ∀ θ ∈ Θ, ∃ y ∈ hC_fin.toFinset, ‖θ - y‖ ≤ r := fun θ hθ ↦ by
    have hmem := hC_cov hθ
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] at hmem
    obtain ⟨y, hy, hlt⟩ := hmem; exact ⟨y, hC_fin.mem_toFinset.mpr hy, hlt.le⟩
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne; obtain ⟨y₀, hy₀, _⟩ := hC_all θ₀ hθ₀
  exact ⟨hC_fin.toFinset, ⟨y₀, hy₀⟩, fun y hy ↦ hC_sub (hC_fin.mem_toFinset.mp hy), hC_all⟩

/-- Chosen finite $(1/2)^k$-net of a nonempty compact set $\Theta \subseteq \mathbb{R}^d$. -/
noncomputable def compactCoverFinset {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (exists_finset_cover_of_isCompact hΘ_comp hΘ_ne (r := (1 / 2 : ℝ) ^ k) (by positivity)).choose
private lemma compactCoverFinset_spec {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (k : ℕ) :
    (compactCoverFinset hΘ_comp hΘ_ne k).Nonempty ∧
      (∀ y ∈ compactCoverFinset hΘ_comp hΘ_ne k, y ∈ Θ) ∧
      ∀ θ ∈ Θ, ∃ y ∈ compactCoverFinset hΘ_comp hΘ_ne k, ‖θ - y‖ ≤ (1 / 2 : ℝ) ^ k :=
  (exists_finset_cover_of_isCompact hΘ_comp hΘ_ne
    (r := (1 / 2 : ℝ) ^ k) (by positivity)).choose_spec

/-- Infimum of the least-squares loss over $\Theta \cap \overline{B}(y, 2^{-k})$. -/
noncomputable def ballInfLoss {d m : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (A : Fin m → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ) : ℝ :=
  sInf ((leastSquaresLoss A X) '' (Θ ∩ Metric.closedBall y ((1 / 2 : ℝ) ^ k)))
/-- Neighboring $(k+1)$-level net points within distance $3 \cdot 2^{-(k+1)}$ of $z$. -/
noncomputable def coverNeighborList {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : List (EuclideanSpace ℝ (Fin d)) :=
  ((compactCoverFinset hΘ_comp hΘ_ne (k + 1)).filter
    (fun y ↦ ‖y - z‖ ≤ 3 * (1 / 2 : ℝ) ^ (k + 1))).toList

/-- Multiscale dyadic net-center sequence converging to a constrained least-squares minimizer. -/
noncomputable def clsApproxSeq {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) : ℕ → (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)
  | 0, X =>
    listArgmin (fun y ↦ ballInfLoss Θ A 0 y X) hΘ_ne.some
      (compactCoverFinset hΘ_comp hΘ_ne 0).toList
  | k + 1, X =>
    ∑ z ∈ compactCoverFinset hΘ_comp hΘ_ne k,
      if clsApproxSeq hΘ_comp hΘ_ne A k X = z then
        listArgmin (fun y ↦ ballInfLoss Θ A (k + 1) y X) z (coverNeighborList hΘ_comp hΘ_ne k z)
      else 0
private lemma measurable_clsApproxSeq {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) : ∀ k : ℕ, Measurable (clsApproxSeq hΘ_comp hΘ_ne A k)
  | 0 =>
    measurable_listArgmin (fun X y ↦ ballInfLoss Θ A 0 y X)
      (fun _ ↦ measurable_sInf_image_leastSquaresLoss A _) hΘ_ne.some _
  | k + 1 => by
    have ih := measurable_clsApproxSeq hΘ_comp hΘ_ne A k
    refine Finset.measurable_sum (compactCoverFinset hΘ_comp hΘ_ne k) fun z _ ↦ ?_
    exact Measurable.ite ((isClosed_singleton (x := z)).measurableSet.preimage ih)
      (measurable_listArgmin (fun X y ↦ ballInfLoss Θ A (k + 1) y X)
        (fun _ ↦ measurable_sInf_image_leastSquaresLoss A _) z _) measurable_const
private lemma exists_min_in_ball {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    sInf ((leastSquaresLoss A X) '' Θ) ≤ ballInfLoss Θ A k x X ∧
      ∃ θ_star ∈ Θ, ‖θ_star - x‖ ≤ (1 / 2 : ℝ) ^ k ∧
        leastSquaresLoss A X θ_star = ballInfLoss Θ A k x X := by
  have hK_comp : IsCompact (Θ ∩ Metric.closedBall x ((1 / 2 : ℝ) ^ k)) :=
    hΘ_comp.inter_right Metric.isClosed_closedBall
  have hK_ne : (Θ ∩ Metric.closedBall x ((1 / 2 : ℝ) ^ k)).Nonempty :=
    ⟨x, hx, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨θ_star, hθ_K, hθ_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_leastSquaresLoss_right A X).continuousOn
  have hdist : ‖θ_star - x‖ ≤ (1 / 2 : ℝ) ^ k := by
    have h2 := hθ_K.2; rwa [Metric.mem_closedBall, dist_eq_norm] at h2
  refine ⟨csInf_le_csInf (bddBelow_image_leastSquaresLoss A X Θ) (hK_ne.image _)
    (Set.image_mono Set.inter_subset_left), θ_star, hθ_K.1, hdist,
    (IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hθ_K, by
      rintro _ ⟨θ, hθ, rfl⟩; exact hθ_min hθ⟩).symm⟩
private lemma ballInfLoss_le_of_dist {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ)
    (k : ℕ) {θ_star y : EuclideanSpace ℝ (Fin d)} (hθ : θ_star ∈ Θ)
    (hdist : ‖θ_star - y‖ ≤ (1 / 2 : ℝ) ^ k) :
    ballInfLoss Θ A k y X ≤ leastSquaresLoss A X θ_star := by
  have hmem : θ_star ∈ Θ ∩ Metric.closedBall y ((1 / 2 : ℝ) ^ k) :=
    ⟨hθ, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist⟩
  exact csInf_le (bddBelow_image_leastSquaresLoss A X _) (Set.mem_image_of_mem _ hmem)
private lemma clsApproxSeq_spec {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ) :
    ∀ k : ℕ,
      clsApproxSeq hΘ_comp hΘ_ne A k X ∈ compactCoverFinset hΘ_comp hΘ_ne k ∧
      ballInfLoss Θ A k (clsApproxSeq hΘ_comp hΘ_ne A k X) X =
        sInf ((leastSquaresLoss A X) '' Θ) ∧
      (0 < k → ‖clsApproxSeq hΘ_comp hΘ_ne A k X -
        clsApproxSeq hΘ_comp hΘ_ne A (k - 1) X‖ ≤ 3 * (1 / 2 : ℝ) ^ k)
  | 0 => by
    obtain ⟨⟨w₀, hw₀⟩, hsub₀, hcov₀⟩ := compactCoverFinset_spec hΘ_comp hΘ_ne 0
    have hmem : clsApproxSeq hΘ_comp hΘ_ne A 0 X ∈ compactCoverFinset hΘ_comp hΘ_ne 0 :=
      Finset.mem_toList.mp (listArgmin_mem (fun y ↦ ballInfLoss Θ A 0 y X) hΘ_ne.some
        (List.ne_nil_of_mem (Finset.mem_toList.mpr hw₀)))
    obtain ⟨θ_star, hθ_mem, hθ_min⟩ :=
      hΘ_comp.exists_isMinOn hΘ_ne (continuous_leastSquaresLoss_right A X).continuousOn
    have h_star_eq : leastSquaresLoss A X θ_star = sInf ((leastSquaresLoss A X) '' Θ) :=
      (IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hθ_mem, by
        rintro _ ⟨θ, hθ, rfl⟩; exact hθ_min hθ⟩).symm
    obtain ⟨y₀, hy₀, hdist₀⟩ := hcov₀ θ_star hθ_mem
    have hmin_le := (listArgmin_le (fun y ↦ ballInfLoss Θ A 0 y X) hΘ_ne.some
      (Finset.mem_toList.mpr hy₀)).trans ((ballInfLoss_le_of_dist A X 0 hθ_mem hdist₀).trans_eq
        h_star_eq)
    exact ⟨hmem, le_antisymm hmin_le (exists_min_in_ball hΘ_comp A X 0 (hsub₀ _ hmem)).1,
      fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
  | k + 1 => by
    obtain ⟨hmem_k, hval_k, _⟩ := clsApproxSeq_spec hΘ_comp hΘ_ne A X k
    obtain ⟨_, hsub_k, _⟩ := compactCoverFinset_spec hΘ_comp hΘ_ne k
    obtain ⟨_, hsub_k1, hcov_k1⟩ := compactCoverFinset_spec hΘ_comp hΘ_ne (k + 1)
    let x_k := clsApproxSeq hΘ_comp hΘ_ne A k X
    have h_step_eq : clsApproxSeq hΘ_comp hΘ_ne A (k + 1) X =
        listArgmin (fun y ↦ ballInfLoss Θ A (k + 1) y X) x_k
          (coverNeighborList hΘ_comp hΘ_ne k x_k) := by
      change (∑ z ∈ compactCoverFinset hΘ_comp hΘ_ne k,
        if x_k = z then
          listArgmin (fun y ↦ ballInfLoss Θ A (k + 1) y X) z (coverNeighborList hΘ_comp hΘ_ne k z)
        else 0) = _
      rw [Finset.sum_ite_eq (compactCoverFinset hΘ_comp hΘ_ne k) x_k,
        ite_eq_left_iff.mpr (fun h ↦ (h hmem_k).elim)]
    obtain ⟨_, θ_star, hθ_mem, hdist_xk, h_star_ball⟩ :=
      exists_min_in_ball hΘ_comp A X k (hsub_k _ hmem_k)
    obtain ⟨y₁, hy₁_C, hdist₁⟩ := hcov_k1 θ_star hθ_mem
    have hy₁_dist_xk : ‖y₁ - x_k‖ ≤ 3 * (1 / 2 : ℝ) ^ (k + 1) := by
      calc ‖y₁ - x_k‖ = ‖(y₁ - θ_star) + (θ_star - x_k)‖ := by abel_nf
        _ ≤ ‖y₁ - θ_star‖ + ‖θ_star - x_k‖ := norm_add_le _ _
        _ = ‖θ_star - y₁‖ + ‖θ_star - x_k‖ := by rw [norm_sub_rev]
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ k := add_le_add hdist₁ hdist_xk
        _ = 3 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    have hy₁_list : y₁ ∈ coverNeighborList hΘ_comp hΘ_ne k x_k :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hy₁_C, hy₁_dist_xk⟩)
    have h_next_list : clsApproxSeq hΘ_comp hΘ_ne A (k + 1) X ∈
        coverNeighborList hΘ_comp hΘ_ne k x_k := by
      rw [h_step_eq]; exact listArgmin_mem _ x_k (List.ne_nil_of_mem hy₁_list)
    have h_next_filter := Finset.mem_filter.mp (Finset.mem_toList.mp h_next_list)
    have hmin_le : ballInfLoss Θ A (k + 1) (clsApproxSeq hΘ_comp hΘ_ne A (k + 1) X) X ≤
        sInf ((leastSquaresLoss A X) '' Θ) := by
      rw [h_step_eq]
      exact (listArgmin_le (fun y ↦ ballInfLoss Θ A (k + 1) y X) x_k hy₁_list).trans
        ((ballInfLoss_le_of_dist A X (k + 1) hθ_mem hdist₁).trans_eq (h_star_ball.trans hval_k))
    exact ⟨h_next_filter.1,
      le_antisymm hmin_le (exists_min_in_ball hΘ_comp A X (k + 1) (hsub_k1 _ h_next_filter.1)).1,
      fun _ ↦ h_next_filter.2⟩
private lemma tendsto_clsApproxSeq {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ) :
    Tendsto (fun k ↦ clsApproxSeq hΘ_comp hΘ_ne A k X) atTop
      (𝓝 (limUnder atTop (fun k ↦ clsApproxSeq hΘ_comp hΘ_ne A k X))) := by
  refine (cauchySeq_of_le_geometric (1 / 2) (3 / 2) (by norm_num) (fun k ↦ ?_)).tendsto_limUnder
  have hstep := (clsApproxSeq_spec hΘ_comp hΘ_ne A X (k + 1)).2.2 (Nat.succ_pos k)
  rw [dist_eq_norm, norm_sub_rev]; exact hstep.trans_eq (by ring)

/-- Canonical Borel-measurable constrained least-squares estimator
$\hat{\theta}(X) \in \arg\min_{\theta \in \Theta} \mathcal{L}(X, \theta)$ over a compact nonempty
parameter set $\Theta \subseteq \mathbb{R}^d$. -/
noncomputable def measurableLeastSquaresEstimator {d m : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : IsCompact Θ ∧ Θ.Nonempty then
    limUnder atTop (fun k ↦ clsApproxSeq h.1 h.2 A k X)
  else 0
/-- `measurableLeastSquaresEstimator Θ A` is Borel measurable in $X \in \mathbb{R}^m$. -/
@[fun_prop] theorem measurable_measurableLeastSquaresEstimator {d m : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (A : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (measurableLeastSquaresEstimator Θ A) := by
  classical
  unfold measurableLeastSquaresEstimator; split_ifs with h
  · exact measurable_of_tendsto_metrizable (fun k ↦ measurable_clsApproxSeq h.1 h.2 A k)
      (tendsto_pi_nhds.mpr (fun X ↦ tendsto_clsApproxSeq h.1 h.2 A X))
  · exact measurable_const

/-- For every nonempty compact parameter set $\Theta \subseteq \mathbb{R}^d$ and observation vector
$X \in \mathbb{R}^m$, `measurableLeastSquaresEstimator Θ A X` is an exact constrained
least-squares minimizer of $\mathcal{L}(X, \theta)$ over $\Theta$. -/
theorem isLeastSquaresEstimator_measurableLeastSquaresEstimator {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ) :
    IsLeastSquaresEstimator Θ A X (measurableLeastSquaresEstimator Θ A X) := by
  classical
  have h : IsCompact Θ ∧ Θ.Nonempty := ⟨hΘ_comp, hΘ_ne⟩
  rw [show measurableLeastSquaresEstimator Θ A X =
      limUnder atTop (fun k ↦ clsApproxSeq hΘ_comp hΘ_ne A k X) from
    dite_eq_left_of_eq_true (eq_true h)]
  let θ_hat := limUnder atTop (fun k ↦ clsApproxSeq hΘ_comp hΘ_ne A k X)
  have htend : Tendsto (fun k ↦ clsApproxSeq hΘ_comp hΘ_ne A k X) atTop (𝓝 θ_hat) :=
    tendsto_clsApproxSeq hΘ_comp hΘ_ne A X
  have hmem_Θ : θ_hat ∈ Θ :=
    hΘ_comp.isClosed.mem_of_tendsto htend (Eventually.of_forall fun k ↦
      (compactCoverFinset_spec hΘ_comp hΘ_ne k).2.1 _ (clsApproxSeq_spec hΘ_comp hΘ_ne A X k).1)
  have h_each_k : ∀ k : ℕ, ∃ θ_k ∈ Θ,
      ‖θ_k - clsApproxSeq hΘ_comp hΘ_ne A k X‖ ≤ (1 / 2 : ℝ) ^ k ∧
      leastSquaresLoss A X θ_k = sInf ((leastSquaresLoss A X) '' Θ) := fun k ↦ by
    obtain ⟨hmem_k, hval_k, _⟩ := clsApproxSeq_spec hΘ_comp hΘ_ne A X k
    obtain ⟨_, θ_k, hθ_k_mem, hdist_k, hloss_k⟩ :=
      exists_min_in_ball hΘ_comp A X k ((compactCoverFinset_spec hΘ_comp hΘ_ne k).2.1 _ hmem_k)
    exact ⟨θ_k, hθ_k_mem, hdist_k, hloss_k.trans hval_k⟩
  choose θ_seq _hθ_seq_mem hθ_seq_dist hθ_seq_loss using h_each_k
  have htend_θ : Tendsto θ_seq atTop (𝓝 θ_hat) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (θ_seq k)
        (clsApproxSeq hΘ_comp hΘ_ne A k X) θ_hat).trans
        (add_le_add (hθ_seq_dist k) le_rfl)) ?_
    rw [← zero_add (0 : ℝ)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp htend)
  have h2 : Tendsto (fun k ↦ leastSquaresLoss A X (θ_seq k)) atTop
      (𝓝 (sInf ((leastSquaresLoss A X) '' Θ))) :=
    (funext hθ_seq_loss) ▸ tendsto_const_nhds
  have hloss_eq : leastSquaresLoss A X θ_hat = sInf ((leastSquaresLoss A X) '' Θ) :=
    tendsto_nhds_unique (((continuous_leastSquaresLoss_right A X).tendsto θ_hat).comp htend_θ) h2
  refine ⟨hmem_Θ, fun θ hθ ↦ ?_⟩
  rw [hloss_eq]
  exact csInf_le (bddBelow_image_leastSquaresLoss A X Θ) (Set.mem_image_of_mem _ hθ)

/-! ### 4. Uniform Random Index from Gaussian Seed and Online-to-Batch Reduction -/

/-- Uniform random index in $\mathrm{Fin}\, n$ ($n \ge 1$) extracted from a standard Gaussian
sequence $\xi \in \mathbb{R}^n$ as the index maximizing $\xi_t$. -/
noncomputable def uniformIndexOfGaussian {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℝ) : Fin n :=
  listArgmin (fun t : Fin n ↦ -ξ t) ⟨0, hn⟩ (List.finRange n)
/-- `uniformIndexOfGaussian hn` is Borel measurable. -/
@[fun_prop] theorem measurable_uniformIndexOfGaussian {n : ℕ} (hn : 0 < n) :
    Measurable (uniformIndexOfGaussian hn) :=
  measurable_listArgmin (fun (ξ : Fin n → ℝ) (t : Fin n) ↦ -ξ t)
    (fun t ↦ (measurable_pi_apply t).neg) ⟨0, hn⟩ (List.finRange n)
/-- The selected index `uniformIndexOfGaussian hn ξ` maximizes $\xi_t$ over all $t \in [n]$. -/
lemma le_uniformIndexOfGaussian {n : ℕ} (hn : 0 < n) (ξ : Fin n → ℝ) (s : Fin n) :
    ξ s ≤ ξ (uniformIndexOfGaussian hn ξ) :=
  neg_le_neg_iff.mp (listArgmin_le (fun t : Fin n ↦ -ξ t) ⟨0, hn⟩ (List.mem_finRange s))
private lemma measure_coord_eq_zero_stdGaussianSeqMeasure {n : ℕ} {s t : Fin n} (hst : s ≠ t) :
    (stdGaussianSeqMeasure n) {ξ : Fin n → ℝ | ξ s = ξ t} = 0 := by
  have hind : IndepFun (fun ξ : Fin n → ℝ ↦ ξ s) (fun ξ : Fin n → ℝ ↦ ξ t)
      (stdGaussianSeqMeasure n) := (iIndepFun_coords_stdGaussianSeqMeasure n).indepFun hst
  have hmap_s : Measure.map (fun ξ : Fin n → ℝ ↦ ξ s) (stdGaussianSeqMeasure n) =
      gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) s).map_eq
  have hmap_t : Measure.map (fun ξ : Fin n → ℝ ↦ ξ t) (stdGaussianSeqMeasure n) =
      gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) t).map_eq
  have hmap_prod : Measure.map (fun ξ : Fin n → ℝ ↦ (ξ s, ξ t)) (stdGaussianSeqMeasure n) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply s).aemeasurable
      (measurable_pi_apply t).aemeasurable).mp hind, hmap_s, hmap_t]
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hD_meas : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : {ξ : Fin n → ℝ | ξ s = ξ t} = (fun ξ : Fin n → ℝ ↦ (ξ s, ξ t)) ⁻¹' D := rfl
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply s).prodMk (measurable_pi_apply t)) hD_meas,
    hmap_prod, Measure.prod_apply hD_meas]
  have h_slice : ∀ x : ℝ, (gaussianReal 0 1) (Prod.mk x ⁻¹' D) = 0 := fun x ↦ by
    rw [show Prod.mk x ⁻¹' D = ({x} : Set ℝ) by ext y; simp [D, eq_comm], measure_singleton]
  simp [h_slice]
private def strictArgmaxSet {n : ℕ} (t : Fin n) : Set (Fin n → ℝ) :=
  {ξ : Fin n → ℝ | ∀ s : Fin n, s ≠ t → ξ s < ξ t}
private lemma measurableSet_strictArgmaxSet {n : ℕ} (t : Fin n) :
    MeasurableSet (strictArgmaxSet t) := by
  rw [show strictArgmaxSet t = ⋂ s ∈ (Finset.univ.erase t), {ξ : Fin n → ℝ | ξ s < ξ t} by
    ext ξ; simp [strictArgmaxSet]]
  exact MeasurableSet.biInter (Set.toFinite _).countable fun s _ ↦
    measurableSet_lt (measurable_pi_apply s) (measurable_pi_apply t)
private lemma strictArgmaxSet_subset_uniformIndex {n : ℕ} (hn : 0 < n) (t : Fin n) :
    strictArgmaxSet t ⊆ {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} := by
  intro ξ hξ; simp only [Set.mem_ofPred_eq]; by_contra hne
  linarith [hξ _ hne, le_uniformIndexOfGaussian hn ξ t]
private lemma uniformIndex_diff_strictArgmaxSet_subset {n : ℕ} (hn : 0 < n) (t : Fin n) :
    {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} \ strictArgmaxSet t ⊆
      ⋃ s ∈ (Finset.univ.erase t), {ξ : Fin n → ℝ | ξ s = ξ t} := by
  rintro ξ ⟨h_eq, hnot⟩
  simp only [Set.mem_ofPred_eq] at h_eq
  simp only [strictArgmaxSet, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
  obtain ⟨s, hst, hge⟩ := hnot
  have hle : ξ s ≤ ξ t := h_eq ▸ le_uniformIndexOfGaussian hn ξ s
  simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
    Set.mem_ofPred_eq, exists_prop]
  exact ⟨s, hst, le_antisymm hle hge⟩
private lemma measureReal_uniformIndex_eq_strictArgmaxSet {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (stdGaussianSeqMeasure n).real {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} =
      (stdGaussianSeqMeasure n).real (strictArgmaxSet t) := by
  let μ := stdGaussianSeqMeasure n
  let E := {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t}
  let S := strictArgmaxSet t
  have hdiff_null : μ (E \ S) = 0 := by
    refine measure_mono_null (uniformIndex_diff_strictArgmaxSet_subset hn t) ?_
    exact (measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun s hs ↦
      measure_coord_eq_zero_stdGaussianSeqMeasure (Finset.ne_of_mem_erase hs)
  have h_sdiff_empty : S \ E = ∅ :=
    Set.sdiff_eq_empty.mpr (strictArgmaxSet_subset_uniformIndex hn t)
  have h_ae : S =ᵐ[μ] E := ae_eq_set.mpr ⟨by rw [h_sdiff_empty, measure_empty], hdiff_null⟩
  exact (measureReal_congr h_ae).symm

/-- Under `stdGaussianSeqMeasure n` ($n \ge 1$), `uniformIndexOfGaussian hn` is uniformly
distributed over $\mathrm{Fin}\, n$. -/
theorem prob_uniformIndexOfGaussian_eq {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (stdGaussianSeqMeasure n).real {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} =
      1 / (n : ℝ) := by
  let μ := stdGaussianSeqMeasure n
  have h_eq_all : ∀ s : Fin n,
      μ.real {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = s} =
        μ.real {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} := fun s ↦ by
    rw [measureReal_uniformIndex_eq_strictArgmaxSet hn s,
      measureReal_uniformIndex_eq_strictArgmaxSet hn t]
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Equiv.swap s t)
    have hmp : MeasurePreserving e μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) (Equiv.swap s t)
    have h_app : ∀ (ξ : Fin n → ℝ) (j : Fin n), e ξ j = ξ (Equiv.swap s t j) := fun ξ j ↦ by
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hpre : e ⁻¹' (strictArgmaxSet t) = strictArgmaxSet s := by
      ext ξ
      simp only [Set.mem_preimage, strictArgmaxSet, Set.mem_ofPred_eq, h_app,
        Equiv.swap_apply_right]
      constructor <;> intro h i hi
      · simpa using h (Equiv.swap s t i)
          (fun h_eq ↦ hi (by simpa using congrArg (Equiv.swap s t) h_eq))
      · exact h (Equiv.swap s t i)
          (fun h_eq ↦ hi (by simpa using congrArg (Equiv.swap s t) h_eq))
    rw [← hpre, Measure.real, Measure.real,
      hmp.measure_preimage (measurableSet_strictArgmaxSet t).nullMeasurableSet]
  have h_part : (⋃ s : Fin n, {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = s}) = Set.univ := by
    ext ξ; simp
  have h_disj : Pairwise (Function.onFun Disjoint
      fun s : Fin n ↦ {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = s}) := by
    intro s₁ s₂ hne; rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
  have h_meas : ∀ s : Fin n, MeasurableSet {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = s} :=
    fun s ↦ (measurableSet_singleton s).preimage (measurable_uniformIndexOfGaussian hn)
  have h_sum : ∑ s : Fin n, μ.real {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = s} = 1 := by
    have h_u := measureReal_iUnion_fintype (μ := μ) h_disj h_meas
    rw [h_part, probReal_univ] at h_u; exact h_u.symm
  simp_rw [h_eq_all] at h_sum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum
  exact eq_one_div_of_mul_eq_one_right h_sum
/-- Integral of the indicator of `uniformIndexOfGaussian hn ξ = t` under
`stdGaussianSeqMeasure n`. -/
lemma integral_indicator_uniformIndexOfGaussian {n : ℕ} (hn : 0 < n) (t : Fin n) :
    ∫ ξ, (if uniformIndexOfGaussian hn ξ = t then (1 : ℝ) else 0)
      ∂(stdGaussianSeqMeasure n) = 1 / (n : ℝ) := by
  have h_meas : MeasurableSet {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} :=
    (measurableSet_singleton t).preimage (measurable_uniformIndexOfGaussian hn)
  have h_ind : (fun ξ : Fin n → ℝ ↦ if uniformIndexOfGaussian hn ξ = t then (1 : ℝ) else 0) =
      Set.indicator {ξ : Fin n → ℝ | uniformIndexOfGaussian hn ξ = t} (fun _ ↦ (1 : ℝ)) := by
    ext ξ; simp [Set.indicator]
  rw [h_ind, integral_indicator h_meas, setIntegral_const, smul_eq_mul, mul_one,
    prob_uniformIndexOfGaussian_eq hn t]

/-- A policy $\pi : \mathrm{Policy}\, d\, n$ uses only the primary vector seed
$\zeta.1 : \mathrm{Fin}\, n \to \mathbb{R}^d$ for its causal action selection `act`. -/
def IsActionSeedOnlyPolicy {d n : ℕ} (π : Policy d n) : Prop :=
  ∀ (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (ξ₁ ξ₂ : Fin n → ℝ)
    (t : Fin n) (hist : Fin t.val → ℝ), π.act (ζ₁, ξ₁) t hist = π.act (ζ₁, ξ₂) t hist
/-- Online-to-batch pure-exploration policy transformation (Section 6, lines 630–631). -/
noncomputable def onlineToBatchPolicy {d n : ℕ} (π : Policy d n) : Policy d n where
  act := π.act
  act_mem := π.act_mem
  act_measurable := π.act_measurable
  recommend ζ rewards :=
    if hn : 0 < n then
      let t := uniformIndexOfGaussian hn ζ.2
      π.act ζ t (fun i : Fin t.val ↦ rewards ⟨i.val, lt_trans i.isLt t.isLt⟩)
    else 0
  recommend_mem ζ rewards := by
    dsimp only; split_ifs with hn
    · exact π.act_mem ζ _ _
    · exact zero_mem_euclideanBall zero_le_one
  recommend_measurable := by
    by_cases hn : 0 < n
    · have h_eq :
          (fun p : PolicySeed d n × (Fin n → ℝ) ↦
            if hn' : 0 < n then
              let t := uniformIndexOfGaussian hn' p.1.2
              π.act p.1 t (fun i : Fin t.val ↦ p.2 ⟨i.val, lt_trans i.isLt t.isLt⟩)
            else (0 : EuclideanSpace ℝ (Fin d))) =
          fun p : PolicySeed d n × (Fin n → ℝ) ↦
            ∑ s : Fin n, if uniformIndexOfGaussian hn p.1.2 = s then
              π.act p.1 s (fun i : Fin s.val ↦ p.2 ⟨i.val, lt_trans i.isLt s.isLt⟩)
            else 0 := by
        ext p
        rw [dite_eq_left_of_eq_true (eq_true hn),
          Finset.sum_ite_eq Finset.univ (uniformIndexOfGaussian hn p.1.2),
          ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
      have hset : MeasurableSet
          {p : PolicySeed d n × (Fin n → ℝ) | uniformIndexOfGaussian hn p.1.2 = s} :=
        (measurableSet_singleton s).preimage
          ((measurable_uniformIndexOfGaussian hn).comp (measurable_snd.comp measurable_fst))
      have h_slice : Measurable (fun p : PolicySeed d n × (Fin n → ℝ) ↦
          fun i : Fin s.val ↦ p.2 ⟨i.val, lt_trans i.isLt s.isLt⟩) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply (⟨i.val, lt_trans i.isLt s.isLt⟩ : Fin n)).comp measurable_snd
      exact Measurable.ite hset
        ((π.act_measurable s).comp (measurable_fst.prodMk h_slice)) measurable_const
    · have h_eq :
          (fun p : PolicySeed d n × (Fin n → ℝ) ↦
            if hn' : 0 < n then
              let t := uniformIndexOfGaussian hn' p.1.2
              π.act p.1 t (fun i : Fin t.val ↦ p.2 ⟨i.val, lt_trans i.isLt t.isLt⟩)
            else (0 : EuclideanSpace ℝ (Fin d))) = fun _ ↦ 0 := by ext p; simp [hn]
      rw [h_eq]; exact measurable_const
/-- `onlineToBatchPolicy π` has the exact same `rewardPrefix` as $\pi$. -/
@[simp] lemma rewardPrefix_onlineToBatchPolicy {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (η : Fin n → ℝ) (k : ℕ) :
    ∀ hk : k ≤ n,
      rewardPrefix (onlineToBatchPolicy π) θ ζ η k hk = rewardPrefix π θ ζ η k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; ext i
    rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
      observedReward_def, observedReward_def, playedAction_def, playedAction_def,
      ih i.val i.isLt (lt_of_lt_of_le i.isLt hk).le]; rfl
/-- `onlineToBatchPolicy π` plays the exact same action at every round as $\pi$. -/
@[simp] lemma playedAction_onlineToBatchPolicy {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction (onlineToBatchPolicy π) θ t ω = playedAction π θ t ω := by
  rw [playedAction_def, playedAction_def, rewardPrefix_onlineToBatchPolicy]; rfl
/-- `onlineToBatchPolicy π` has the exact same cumulative regret as $\pi$. -/
@[simp] theorem cumulativeRegret_onlineToBatchPolicy {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret (onlineToBatchPolicy π) θ = cumulativeRegret π θ := by
  simp [cumulativeRegret_eq]
/-- For $n \ge 1$, the action recommended by `onlineToBatchPolicy π` is the action played by $\pi$
at the random round `uniformIndexOfGaussian hn ω.1.2`. -/
lemma recommendedAction_onlineToBatchPolicy {d n : ℕ} (hn : 0 < n) (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    recommendedAction (onlineToBatchPolicy π) θ ω =
      playedAction π θ (uniformIndexOfGaussian hn ω.1.2) ω := by
  let t := uniformIndexOfGaussian hn ω.1.2
  have h_pref : (fun i : Fin t.val ↦ fullRewards (onlineToBatchPolicy π) θ ω
      ⟨i.val, lt_trans i.isLt t.isLt⟩) = rewardPrefix π θ ω.1 ω.2 t.val t.isLt.le := by
    ext i; rw [rewardPrefix_eq_observedReward]; simp [fullRewards_def, observedReward_def]
  rw [recommendedAction_def]
  change (if hn' : 0 < n then
    let t := uniformIndexOfGaussian hn' ω.1.2
    π.act ω.1 t (fun i : Fin t.val ↦ fullRewards (onlineToBatchPolicy π) θ ω
      ⟨i.val, lt_trans i.isLt t.isLt⟩)
    else 0) = playedAction π θ t ω
  rw [dite_eq_left_of_eq_true (eq_true hn)]; dsimp only; rw [h_pref, playedAction_def]
private lemma rewardPrefix_eq_of_isActionSeedOnlyPolicy {d n : ℕ} {π : Policy d n}
    (hπ : IsActionSeedOnlyPolicy π) (θ : EuclideanSpace ℝ (Fin d))
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (ξ₁ ξ₂ : Fin n → ℝ) (η : Fin n → ℝ) (k : ℕ) :
    ∀ hk : k ≤ n, rewardPrefix π θ (ζ₁, ξ₁) η k hk = rewardPrefix π θ (ζ₁, ξ₂) η k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; ext i
    rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
      observedReward_def, observedReward_def, playedAction_def, playedAction_def,
      ih i.val i.isLt (lt_of_lt_of_le i.isLt hk).le, hπ]
/-- Under `IsActionSeedOnlyPolicy π`, the played action at round $t$ is independent of the
auxiliary scalar seed $\omega.1.2$. -/
lemma playedAction_eq_of_isActionSeedOnlyPolicy {d n : ℕ} {π : Policy d n}
    (hπ : IsActionSeedOnlyPolicy π) (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (ξ₁ ξ₂ : Fin n → ℝ) (η : Fin n → ℝ) :
    playedAction π θ t ((ζ₁, ξ₁), η) = playedAction π θ t ((ζ₁, ξ₂), η) := by
  simp only [playedAction_def,
    rewardPrefix_eq_of_isActionSeedOnlyPolicy hπ θ ζ₁ ξ₁ ξ₂ η t.val t.isLt.le]
  exact hπ ζ₁ ξ₁ ξ₂ t _

/-- Section 6 online-to-batch simple regret identity (`rank-1.tex` lines 633–635). -/
theorem simpleRegret_uniformSample_eq_cumulativeRegret_div {d n : ℕ} (hn : 0 < n)
    {π : Policy d n} (hπ : IsActionSeedOnlyPolicy π) (θ_star : EuclideanSpace ℝ (Fin d)) :
    simpleRegret (onlineToBatchPolicy π) θ_star = cumulativeRegret π θ_star / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let μ₁ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi (fun _ : Fin n ↦ stdGaussianVecMeasure d)
  let μ₂ : Measure (Fin n → ℝ) := stdGaussianSeqMeasure n
  let ind : Fin n → (Fin n → ℝ) → ℝ :=
    fun t ξ ↦ if uniformIndexOfGaussian hn ξ = t then (1 : ℝ) else 0
  let g : Fin n → (PolicySeed d n × (Fin n → ℝ)) → ℝ :=
    fun t ω ↦ ⟪playedAction π θ_star t ((ω.1.1, 0), ω.2), θ_star⟫_ℝ ^ 2
  have hg_eq : ∀ (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)),
      g t ω = ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 := fun t ω ↦
    playedAction_eq_of_isActionSeedOnlyPolicy hπ θ_star t ω.1.1 0 ω.1.2 ω.2 ▸ rfl
  have hind_meas : ∀ t : Fin n, Measurable (ind t) := fun t ↦
    Measurable.ite ((measurableSet_singleton t).preimage (measurable_uniformIndexOfGaussian hn))
      measurable_const measurable_const
  have hg_int : ∀ t : Fin n, Integrable (g t) (envMeasure d n) := fun t ↦ by
    simpa only [funext (hg_eq t)] using integrable_inner_playedAction_sq π θ_star t
  have h_decomp : (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
        ⟪recommendedAction (onlineToBatchPolicy π) θ_star ω, θ_star⟫_ℝ ^ 2) =
      fun ω ↦ ∑ t : Fin n, ind t ω.1.2 * g t ω := by
    ext ω; rw [recommendedAction_onlineToBatchPolicy hn π θ_star ω]; dsimp only [ind]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (uniformIndexOfGaussian hn ω.1.2),
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ _)).elim), hg_eq]
  have h_term_int : ∀ t : Fin n,
      Integrable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ ind t ω.1.2 * g t ω)
        (envMeasure d n) := fun t ↦ by
    have hm1 : Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ ind t ω.1.2) :=
      (hind_meas t).comp (measurable_snd.comp measurable_fst)
    have hm2 : Measurable (g t) := by
      rw [funext (hg_eq t)]
      exact (((continuous_id.inner continuous_const).pow 2).measurable).comp
        (measurable_playedAction π θ_star t)
    refine Integrable.mono' (integrable_const (‖θ_star‖ ^ 2))
      (hm1.mul hm2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h_nonneg : 0 ≤ ind t ω.1.2 * g t ω := by dsimp only [ind, g]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg h_nonneg, hg_eq t]; dsimp only [ind]; split_ifs
    · rw [one_mul]; exact inner_playedAction_sq_le π θ_star t ω
    · rw [zero_mul]; exact sq_nonneg _
  have h_term_val : ∀ t : Fin n,
      ∫ ω, ind t ω.1.2 * g t ω ∂(envMeasure d n) =
        (1 / (n : ℝ)) * ∫ ω, ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 ∂(envMeasure d n) :=
    fun t ↦ by
      have h_fub1 := integral_prod (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ ind t ω.1.2 * g t ω)
        (h_term_int t)
      have h_fub_g := integral_prod (g t) (hg_int t)
      let H : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun ζ₁ ↦ ∫ η, g t ((ζ₁, 0), η) ∂μ₂
      have h_lhs : ∫ ω, ind t ω.1.2 * g t ω ∂(envMeasure d n) =
          (∫ ζ₁, H ζ₁ ∂μ₁) * (∫ ξ, ind t ξ ∂μ₂) := by
        rw [envMeasure_def, h_fub1, policySeedMeasure_def]
        have h_eq_fn : (fun ζ : PolicySeed d n ↦ ∫ η, ind t ζ.2 * g t (ζ, η) ∂μ₂) =
            fun ζ : PolicySeed d n ↦ H ζ.1 * ind t ζ.2 := by
          ext ζ; dsimp only [H, g]; rw [integral_const_mul, mul_comm]
        rw [h_eq_fn]; exact integral_prod_mul H (ind t)
      have h_rhs : ∫ ω, ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 ∂(envMeasure d n) =
          ∫ ζ₁, H ζ₁ ∂μ₁ := by
        rw [← integral_congr_ae (ae_of_all _ (hg_eq t)), envMeasure_def, h_fub_g,
          policySeedMeasure_def]
        have h_eq_fn : (fun ζ : PolicySeed d n ↦ ∫ η, g t (ζ, η) ∂μ₂) = fun ζ ↦ H ζ.1 := rfl
        rw [h_eq_fn, integral_fun_fst H, probReal_univ, smul_eq_mul, one_mul]
      rw [h_lhs, h_rhs, integral_indicator_uniformIndexOfGaussian hn t, mul_comm]
  rw [simpleRegret_eq, cumulativeRegret_eq, h_decomp,
    integral_finsetSum Finset.univ (fun t _ ↦ h_term_int t)]
  simp_rw [h_term_val]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ
    (fun t _ ↦ integrable_inner_playedAction_sq π θ_star t)]
  field_simp [hn_ne]
/-- General minimax cumulative regret upper bound helper. -/
theorem minimaxRegret_le_of_cumulativeRegret_le {d n : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ π : Policy d n,
      ∀ θ_star ∈ euclideanSphere d r, cumulativeRegret π θ_star ≤ B) :
    minimaxRegret d n ≤ B := by
  rw [minimaxRegret_def]
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨r, hr, rfl⟩; obtain ⟨π, hπ⟩ := hB r hr
  have hbdd : BddBelow (Set.range (fun π' : Policy d n ↦
      sSup ((fun θ ↦ cumulativeRegret π' θ) '' euclideanSphere d r))) :=
    ⟨0, by rintro _ ⟨π', rfl⟩; exact Real.sSup_nonneg (by
      rintro _ ⟨θ, _, rfl⟩; exact cumulativeRegret_nonneg π' θ)⟩
  refine (csInf_le hbdd (Set.mem_range_self π)).trans (Real.sSup_le ?_ hB0)
  rintro _ ⟨θ, hθ, rfl⟩; exact hπ θ hθ
/-- General Section 6 online-to-batch minimax simple regret bound (`rank-1.tex` lines 630–637). -/
theorem minimaxSimpleRegret_le_div_of_cumulativeRegret_le {d n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ π : Policy d n,
      IsActionSeedOnlyPolicy π ∧
      ∀ θ_star ∈ euclideanSphere d r, cumulativeRegret π θ_star ≤ B) :
    minimaxSimpleRegret d n ≤ B / (n : ℝ) := by
  rw [minimaxSimpleRegret_def]
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨r, hr, rfl⟩; obtain ⟨π, hπ_seed, hπ⟩ := hB r hr
  have hbdd : BddBelow (Set.range (fun π' : Policy d n ↦
      sSup ((fun θ ↦ simpleRegret π' θ) '' euclideanSphere d r))) :=
    ⟨0, by rintro _ ⟨π', rfl⟩; exact Real.sSup_nonneg (by
      rintro _ ⟨θ, _, rfl⟩; exact simpleRegret_nonneg π' θ)⟩
  refine (csInf_le hbdd (Set.mem_range_self (onlineToBatchPolicy π))).trans
    (Real.sSup_le ?_ (div_nonneg hB0 (Nat.cast_nonneg n)))
  rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  rw [simpleRegret_uniformSample_eq_cumulativeRegret_div hn hπ_seed θ]
  exact div_le_div_of_nonneg_right (hπ θ hθ) (Nat.cast_nonneg n)

/-! ### 5. The Explore-Then-Commit Policy and Theorem 5 (``) -/

/-- Causal action rule for the Explore-Then-Commit algorithm (Section 4, lines 374–385). -/
noncomputable def etcAct (d n : ℕ) (r α : ℝ) (A_w : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (hist : Fin t.val → ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hd : 0 < d then
    if htm : t.val < etcExploreRounds d n r then
      if A_w ∈ euclideanBall d 1 then etcCycleAction hd A_w α t.val else 0
    else
      sphereProj d 1 (measurableLeastSquaresEstimator (clsConstraintSet A_w r α)
        (fun i : Fin (etcExploreRounds d n r) ↦ etcCycleAction hd A_w α i.val)
        (fun i : Fin (etcExploreRounds d n r) ↦
          hist ⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩))
  else 0
/-- During the exploration phase $t < m$, `etcAct` plays `etcCycleAction`. -/
lemma etcAct_of_lt {d n : ℕ} (hd : 0 < d) (r α : ℝ) {A_w : EuclideanSpace ℝ (Fin d)}
    (hA : A_w ∈ euclideanBall d 1) (t : Fin n) (htm : t.val < etcExploreRounds d n r)
    (hist : Fin t.val → ℝ) : etcAct d n r α A_w t hist = etcCycleAction hd A_w α t.val := by
  classical
  unfold etcAct
  rw [dite_eq_left_of_eq_true (eq_true hd), dite_eq_left_of_eq_true (eq_true htm),
    ite_eq_left_iff.mpr (fun h ↦ (h hA).elim)]
/-- During the commit phase $t \ge m$, `etcAct` commits to the unit-sphere projection of the
constrained least-squares estimator. -/
lemma etcAct_of_not_lt {d n : ℕ} (hd : 0 < d) (r α : ℝ) (A_w : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (htm : ¬ t.val < etcExploreRounds d n r) (hist : Fin t.val → ℝ) :
    etcAct d n r α A_w t hist =
      sphereProj d 1 (measurableLeastSquaresEstimator (clsConstraintSet A_w r α)
        (fun i : Fin (etcExploreRounds d n r) ↦ etcCycleAction hd A_w α i.val)
        (fun i : Fin (etcExploreRounds d n r) ↦
          hist ⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩)) := by
  classical
  unfold etcAct
  rw [dite_eq_left_of_eq_true (eq_true hd), dite_eq_right_of_eq_false (eq_false htm)]
/-- `etcAct` always produces an action in $\mathbb{B}^d_1$. -/
lemma etcAct_mem (d n : ℕ) (r α : ℝ) (A_w : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (hist : Fin t.val → ℝ) : etcAct d n r α A_w t hist ∈ euclideanBall d 1 := by
  classical
  by_cases hd : 0 < d
  · by_cases htm : t.val < etcExploreRounds d n r
    · by_cases hA : A_w ∈ euclideanBall d 1
      · rw [etcAct_of_lt hd r α hA t htm hist]
        exact etcCycleAction_mem_euclideanBall hd hA α t.val
      · unfold etcAct
        rw [dite_eq_left_of_eq_true (eq_true hd), dite_eq_left_of_eq_true (eq_true htm),
          ite_eq_right_iff.mpr (fun h ↦ (hA h).elim)]
        exact zero_mem_euclideanBall zero_le_one
    · rw [etcAct_of_not_lt hd r α A_w t htm hist]; exact sphereProj_one_mem_euclideanBall _
  · unfold etcAct; rw [dite_eq_right_iff.mpr (fun h ↦ (hd h).elim)]
    exact zero_mem_euclideanBall zero_le_one
/-- `etcAct` is Borel measurable in the seed-history pair. -/
lemma measurable_etcAct (d n : ℕ) (r α : ℝ) (A_w : EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ etcAct d n r α A_w t p.2) := by
  classical
  by_cases hd : 0 < d
  · by_cases htm : t.val < etcExploreRounds d n r
    · have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ etcAct d n r α A_w t p.2) =
          fun _ ↦ if A_w ∈ euclideanBall d 1 then etcCycleAction hd A_w α t.val else 0 := by
        ext p; unfold etcAct
        rw [dite_eq_left_of_eq_true (eq_true hd), dite_eq_left_of_eq_true (eq_true htm)]
      rw [h_eq]; exact measurable_const
    · have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ etcAct d n r α A_w t p.2) =
          fun p ↦ sphereProj d 1 (measurableLeastSquaresEstimator (clsConstraintSet A_w r α)
            (fun i : Fin (etcExploreRounds d n r) ↦ etcCycleAction hd A_w α i.val)
            (fun i : Fin (etcExploreRounds d n r) ↦
              p.2 ⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩)) := by
        ext p; rw [etcAct_of_not_lt hd r α A_w t htm p.2]
      rw [h_eq]
      have h_slice : Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
          fun i : Fin (etcExploreRounds d n r) ↦
            p.2 ⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩ : Fin t.val)).comp
            measurable_snd
      exact (measurable_sphereProj d 1).comp
        ((measurable_measurableLeastSquaresEstimator _ _).comp h_slice)
  · have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ etcAct d n r α A_w t p.2) =
        fun _ ↦ 0 := by
      ext p; unfold etcAct; rw [dite_eq_right_iff.mpr (fun h ↦ (hd h).elim)]
    rw [h_eq]; exact measurable_const
/-- Base Explore-Then-Commit policy before online-to-batch recommendation wrapping. -/
noncomputable def etcBasePolicy (d n : ℕ) (r α : ℝ)
    (A_w : EuclideanSpace ℝ (Fin d)) : Policy d n where
  act _ t hist := etcAct d n r α A_w t hist
  act_mem _ t hist := by exact etcAct_mem d n r α A_w t hist
  act_measurable t := by exact measurable_etcAct d n r α A_w t
  recommend _ _ := 0
  recommend_mem _ _ := zero_mem_euclideanBall zero_le_one
  recommend_measurable := measurable_const
@[simp] private lemma etcBasePolicy_act (d n : ℕ) (r α : ℝ)
    (A_w : EuclideanSpace ℝ (Fin d)) (ζ : PolicySeed d n) (t : Fin n) (hist : Fin t.val → ℝ) :
    (etcBasePolicy d n r α A_w).act ζ t hist = etcAct d n r α A_w t hist := rfl
/-- Concrete Explore-Then-Commit policy (Section 4, lines 374–385) equipped with the Section 6
uniform online-to-batch recommendation rule. -/
noncomputable def etcPolicy (d n : ℕ) (r α : ℝ)
    (A_w : EuclideanSpace ℝ (Fin d)) : Policy d n :=
  onlineToBatchPolicy (etcBasePolicy d n r α A_w)
/-- `etcBasePolicy` uses only the primary seed $\zeta.1$. -/
lemma isActionSeedOnlyPolicy_etcBasePolicy (d n : ℕ) (r α : ℝ)
    (A_w : EuclideanSpace ℝ (Fin d)) : IsActionSeedOnlyPolicy (etcBasePolicy d n r α A_w) := by
  intro _ _ _ _ _; rfl
/-- `etcPolicy` uses only the primary seed $\zeta.1$. -/
lemma isActionSeedOnlyPolicy_etcPolicy (d n : ℕ) (r α : ℝ)
    (A_w : EuclideanSpace ℝ (Fin d)) : IsActionSeedOnlyPolicy (etcPolicy d n r α A_w) := by
  intro _ _ _ _ _; rfl

private lemma isIndepSubgaussianNoise_prefix_envMeasure {d m n : ℕ} (hmn : m ≤ n) :
    IsIndepSubgaussianNoise (envMeasure d n) m
      (fun ω (i : Fin m) ↦ ω.2 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by
  have h := isIndepSubgaussianNoise_envMeasure d n
  refine ⟨fun i ↦ h.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, ?_⟩
  exact h.2.precomp (g := fun i : Fin m ↦ (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n))
    (fun i j hij ↦ Fin.ext (Fin.mk.injEq .. ▸ hij))
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2 ^ 2)
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h; linarith
private lemma one_lt_sqrt_mul_log {n : ℕ} (hn : 2 ≤ n) :
    1 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hn2)
  rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one]; nlinarith
private lemma one_add_mul_log_ninety_eight_le {d m n : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hmn : m ≤ n) (hn : 2 ≤ n) :
    1 + (d : ℝ) * Real.log (98 * (m : ℝ)) ≤ 10 * (d : ℝ) * Real.log (n : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hn2)
  have hlog98 : Real.log 98 ≤ 7 * Real.log (n : ℝ) := by
    calc Real.log 98 ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 7 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 7 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hn2) (by norm_num)
  have hlogm : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hmn_cast
  have hlog98m : Real.log (98 * (m : ℝ)) ≤ 8 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hm_pos.ne']; linarith
  nlinarith

/-- Universal constant $C_{\mathrm{opt}} = 11525 > 0$ for the warm-started ETC regret bound
(``). -/
def C_opt : ℝ := 11525
/-- Positivity of `C_opt`. -/
lemma C_opt_pos : 0 < C_opt := by unfold C_opt; norm_num
/-- Post-warm-start Explore-Then-Commit cumulative regret bound (``, `rank-1.tex`
lines 367–370): given $\widehat{A}_w \in \mathbb{B}^d_1$ with
$\langle \widehat{A}_w, \theta_\star \rangle^2 \ge \alpha r^2$, $\alpha \in (0, 1]$, $r \in [0, 1]$,
$d \ge 1$, and $n \ge 2$, $\pi = \mathrm{etcPolicy}(d, n, r, \alpha, \widehat{A}_w)$ satisfies
$\mathrm{Reg}_n(\pi, \theta_\star) \le (C_{\mathrm{opt}} / \alpha^2) d \sqrt{n \log n}$. -/
theorem thm_opt {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n)
    {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {θ_star A_w : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ euclideanSphere d r) (hA_w : A_w ∈ euclideanBall d 1)
    (halign : α * r ^ 2 ≤ ⟪A_w, θ_star⟫_ℝ ^ 2) :
    cumulativeRegret (etcPolicy d n r α A_w) θ_star ≤
      (C_opt / α ^ 2) * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  classical
  let S : ℝ := (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h_sqrt_gt : 1 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := one_lt_sqrt_mul_log hn
  have hS_gt_d : (d : ℝ) < S := by dsimp only [S]; nlinarith
  have hS_pos : 0 < S := by linarith
  have h_one_le_inv_α : 1 ≤ 1 / α ^ 2 := (one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hnorm0 : ‖θ_star‖ = 0 := mem_euclideanSphere_iff.mp hθ_star
    refine (cumulativeRegret_le (etcPolicy d n 0 α A_w) θ_star).trans ?_
    rw [hnorm0, sq, mul_zero, mul_zero]; have hC := C_opt_pos; positivity
  let θ : EuclideanSpace ℝ (Fin d) :=
    if θ_star ∈ clsConstraintSet A_w r α then θ_star else -θ_star
  have hθ_cls : θ ∈ clsConstraintSet A_w r α := by
    dsimp only [θ]; split_ifs with hmem
    · exact hmem
    · exact (mem_clsConstraintSet_or_neg hα0.le hθ_star halign).resolve_left hmem
  have hθ_norm : ‖θ‖ = r := by
    dsimp only [θ]; split_ifs <;> simp [mem_euclideanSphere_iff.mp hθ_star]
  have h_reg_eq : cumulativeRegret (etcPolicy d n r α A_w) θ_star =
      cumulativeRegret (etcPolicy d n r α A_w) θ := by dsimp only [θ]; split_ifs <;> simp
  rw [h_reg_eq]
  let m := etcExploreRounds d n r
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have h4S_eq : 4 * S = 4 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    dsimp only [S]; ring
  have hm_ge_div : 4 * S / r ^ 2 ≤ (m : ℝ) := by rw [h4S_eq]; exact Nat.le_ceil _
  have hm_r_sq_ge : 4 * S ≤ (m : ℝ) * r ^ 2 := (div_le_iff₀ hr_sq_pos).mp hm_ge_div
  have hm_gt_4d : 4 * (d : ℝ) < (m : ℝ) := by
    have h1 : 4 * S * r ^ 2 ≤ 4 * S * 1 := mul_le_mul_of_nonneg_left hr_sq_le (by positivity)
    have h2 : 4 * S ≤ 4 * S / r ^ 2 := (le_div_iff₀ hr_sq_pos).mpr (by linarith)
    linarith
  have hm_pos : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm_lt_add : (m : ℝ) < 4 * S / r ^ 2 + 1 := by
    rw [h4S_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hm_r_sq_le : (m : ℝ) * r ^ 2 ≤ 5 * S := by
    have h1 : (m : ℝ) * r ^ 2 < 4 * S + r ^ 2 := by
      calc (m : ℝ) * r ^ 2 < (4 * S / r ^ 2 + 1) * r ^ 2 :=
            mul_lt_mul_of_pos_right hm_lt_add hr_sq_pos
        _ = 4 * S + r ^ 2 := by field_simp [hr_sq_pos.ne']
    linarith
  by_cases hmn : m < n
  · let A_m : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ etcCycleAction hd A_w α i.val
    let η_m : (PolicySeed d n × (Fin n → ℝ)) → Fin m → ℝ :=
      fun ω i ↦ ω.2 ⟨i.val, lt_trans i.isLt hmn⟩
    let X_m : (PolicySeed d n × (Fin n → ℝ)) → Fin m → ℝ := fun ω i ↦ ⟪A_m i, θ⟫_ℝ ^ 2 + η_m ω i
    let θ_hat : (PolicySeed d n × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ measurableLeastSquaresEstimator (clsConstraintSet A_w r α) A_m (X_m ω)
    have h_play_lt : ∀ (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)),
        t.val < m → playedAction (etcPolicy d n r α A_w) θ t ω =
          etcCycleAction hd A_w α t.val := fun t ω htm ↦ by
      rw [etcPolicy, playedAction_onlineToBatchPolicy, playedAction_def, etcBasePolicy_act,
        etcAct_of_lt hd r α hA_w t htm]
    have h_play_ge : ∀ (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)),
        ¬ t.val < m → playedAction (etcPolicy d n r α A_w) θ t ω =
          ‖θ_hat ω‖⁻¹ • θ_hat ω := fun t ω htm ↦ by
      rw [etcPolicy, playedAction_onlineToBatchPolicy, playedAction_def, etcBasePolicy_act,
        etcAct_of_not_lt hd r α A_w t htm]
      have h_slice : (fun i : Fin m ↦
          rewardPrefix (etcBasePolicy d n r α A_w) θ ω.1 ω.2 t.val t.isLt.le
            ⟨i.val, lt_of_lt_of_le i.isLt (not_lt.mp htm)⟩) = X_m ω := by
        ext i; rw [rewardPrefix_eq_observedReward, observedReward_def,
          ← playedAction_onlineToBatchPolicy]
        change ⟪playedAction (etcPolicy d n r α A_w) θ ⟨i.val, lt_trans i.isLt hmn⟩ ω, θ⟫_ℝ ^ 2 +
          ω.2 ⟨i.val, lt_trans i.isLt hmn⟩ = _
        rw [h_play_lt ⟨i.val, lt_trans i.isLt hmn⟩ ω i.isLt]
      rw [h_slice, sphereProj_def, one_div]
    have h_round_le : ∀ (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)),
        ‖θ‖ ^ 2 - ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ ^ 2 ≤
          (if t.val < m then r ^ 2 else 0) + 4 * ‖θ_hat ω - θ‖ ^ 2 := fun t ω ↦ by
      by_cases htm : t.val < m
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h htm).elim), hθ_norm]
        linarith [sq_nonneg ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ,
          show 0 ≤ 4 * ‖θ_hat ω - θ‖ ^ 2 by positivity]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (htm h).elim), zero_add, h_play_ge t ω htm]
        have h_unit := sq_inner_unit_sub_sq_inner_le θ (θ_hat ω)
        rwa [inner_inv_norm_smul_self θ, norm_sub_rev] at h_unit
    have h_sum_ind : (∑ t : Fin n, (if t.val < m then r ^ 2 else 0)) = (m : ℝ) * r ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < m then r ^ 2 else 0), ← Finset.sum_filter]
      have h_filt : (Finset.range n).filter (fun k ↦ k < m) = Finset.range m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h_filt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h_pt_sum : ∀ ω : PolicySeed d n × (Fin n → ℝ),
        (n : ℝ) * ‖θ‖ ^ 2 -
            ∑ t : Fin n, ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ ^ 2 ≤
          (m : ℝ) * r ^ 2 + 4 * (n : ℝ) * ‖θ_hat ω - θ‖ ^ 2 := fun ω ↦ by
      calc (n : ℝ) * ‖θ‖ ^ 2 -
            ∑ t : Fin n, ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ ^ 2
        _ = ∑ t : Fin n, (‖θ‖ ^ 2 - ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        _ ≤ ∑ t : Fin n, ((if t.val < m then r ^ 2 else 0) + 4 * ‖θ_hat ω - θ‖ ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ h_round_le t ω
        _ = (m : ℝ) * r ^ 2 + 4 * (n : ℝ) * ‖θ_hat ω - θ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, h_sum_ind, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
    have hθ_cls_norm : θ ∈ clsConstraintSet A_w ‖θ‖ α := hθ_norm.symm ▸ hθ_cls
    have hLS : ∀ ω, IsLeastSquaresEstimator (clsConstraintSet A_w ‖θ‖ α) A_m (X_m ω) (θ_hat ω) := by
      intro ω; dsimp only [θ_hat]; rw [← hθ_norm]
      exact isLeastSquaresEstimator_measurableLeastSquaresEstimator
        (isCompact_clsConstraintSet A_w ‖θ‖ α) ⟨θ, hθ_cls_norm⟩ A_m (X_m ω)
    have hθ_hat_meas : Measurable θ_hat :=
      (measurable_measurableLeastSquaresEstimator _ _).comp <|
        Measurable.of_eval fun i ↦ measurable_const.add
          ((measurable_pi_apply (⟨i.val, lt_trans i.isLt hmn⟩ : Fin n)).comp measurable_snd)
    have h_norm_int := integrable_norm_sub_sq_of_mem_euclideanBall (μ := envMeasure d n)
      (hθ_norm.symm ▸ hr1) hθ_hat_meas.aemeasurable
      (fun ω ↦ clsConstraintSet_subset_euclideanBall A_w (hθ_norm.symm ▸ hr1) α (hLS ω).1)
    have h_reg_bound : cumulativeRegret (etcPolicy d n r α A_w) θ ≤
        (m : ℝ) * r ^ 2 + 4 * (n : ℝ) * ∫ ω, ‖θ_hat ω - θ‖ ^ 2 ∂(envMeasure d n) := by
      have h_sum_int : Integrable (fun ω ↦ ∑ t : Fin n,
          ⟪playedAction (etcPolicy d n r α A_w) θ t ω, θ⟫_ℝ ^ 2) (envMeasure d n) :=
        integrable_finsetSum Finset.univ fun t _ ↦
          integrable_inner_playedAction_sq (etcPolicy d n r α A_w) θ t
      have h_mono := integral_mono ((integrable_const _).sub h_sum_int)
        ((integrable_const _).add (h_norm_int.const_mul _)) h_pt_sum
      dsimp only [Pi.sub_apply, Pi.add_apply] at h_mono
      rw [integral_sub (integrable_const _) h_sum_int,
        integral_add (integrable_const _) (h_norm_int.const_mul _),
        integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul] at h_mono
      rw [cumulativeRegret_eq]; simpa using h_mono
    have h_alg2 := eq_alg2 hd hA_w (hθ_norm.symm ▸ hr1) hα0.le hθ_cls_norm
      (isIndepSubgaussianNoise_prefix_envMeasure hmn.le) (fun _ _ ↦ rfl)
      hθ_hat_meas.aemeasurable hLS
    let E : ℝ := ∫ ω, ‖θ_hat ω - θ‖ ^ 2 ∂(envMeasure d n)
    have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
    have h_sub_ge : (m : ℝ) / (4 * (d : ℝ)) ≤ (m : ℝ) / (2 * (d : ℝ)) - 1 := by
      rw [le_sub_iff_add_le, div_add_one (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h_coeff_ge : (α ^ 2 * S) / (32 * (d : ℝ)) ≤
        (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) := by
      rw [etcLambda_sq hα0.le (by linarith), hθ_norm]
      calc (α ^ 2 * S) / (32 * (d : ℝ))
        _ = (α * (α / 16) / 2) * ((4 * S) / (4 * (d : ℝ))) := by ring
        _ ≤ (α * (α / 16) / 2) * (((m : ℝ) * r ^ 2) / (4 * (d : ℝ))) := by gcongr
        _ = (α * (α / 16) * r ^ 2 / 2) * ((m : ℝ) / (4 * (d : ℝ))) := by ring
        _ ≤ (α * (α / 16) * r ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left h_sub_ge (by positivity)
    have h_log_le := one_add_mul_log_ninety_eight_le hd hm_pos hmn.le hn
    have h_alg2' : ((α ^ 2 * S) / (32 * (d : ℝ))) * E ≤ 90 * (d : ℝ) * Real.log (n : ℝ) := by
      calc ((α ^ 2 * S) / (32 * (d : ℝ))) * E
        _ ≤ (α * etcLambda α ^ 2 * ‖θ‖ ^ 2 / 2) * ((m : ℝ) / (2 * (d : ℝ)) - 1) * E :=
          mul_le_mul_of_nonneg_right h_coeff_ge hE_nonneg
        _ ≤ 9 * (1 + (d : ℝ) * Real.log (98 * (m : ℝ))) := h_alg2
        _ ≤ 90 * (d : ℝ) * Real.log (n : ℝ) := by linarith
    have hS_sq : S ^ 2 = (d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ) := by
      dsimp only [S]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_pos : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (by positivity) (by linarith [half_lt_log_two, Real.log_le_log zero_lt_two hn2])
      rw [mul_pow, Real.sq_sqrt hlog_pos]; ring
    have h_mul_S : S * (α ^ 2 * (4 * (n : ℝ) * E)) ≤ S * (11520 * S) := by
      calc S * (α ^ 2 * (4 * (n : ℝ) * E))
        _ = (128 * (d : ℝ) * (n : ℝ)) * (((α ^ 2 * S) / (32 * (d : ℝ))) * E) := by
          field_simp [hd1]; ring
        _ ≤ (128 * (d : ℝ) * (n : ℝ)) * (90 * (d : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h_alg2' (by positivity)
        _ = 11520 * ((d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ)) := by ring
        _ = S * (11520 * S) := by rw [← hS_sq]; ring
    have h_commit : 4 * (n : ℝ) * E ≤ (11520 / α ^ 2) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hα0)]
      linarith [le_of_mul_le_mul_left h_mul_S hS_pos]
    have h_explore : (m : ℝ) * r ^ 2 ≤ (5 / α ^ 2) * S := by
      calc (m : ℝ) * r ^ 2 ≤ 5 * 1 * S := by linarith
        _ ≤ 5 * (1 / α ^ 2) * S := by gcongr
        _ = (5 / α ^ 2) * S := by ring
    calc cumulativeRegret (etcPolicy d n r α A_w) θ
      _ ≤ (m : ℝ) * r ^ 2 + 4 * (n : ℝ) * E := h_reg_bound
      _ ≤ (5 / α ^ 2) * S + (11520 / α ^ 2) * S := add_le_add h_explore h_commit
      _ = (C_opt / α ^ 2) * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        unfold C_opt; dsimp only [S]; ring
  · have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (not_lt.mp hmn)
    calc cumulativeRegret (etcPolicy d n r α A_w) θ
      _ ≤ (n : ℝ) * ‖θ‖ ^ 2 := cumulativeRegret_le (etcPolicy d n r α A_w) θ
      _ = (n : ℝ) * r ^ 2 := by rw [hθ_norm]
      _ ≤ (m : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hnm hr_sq_pos.le
      _ ≤ 5 * 1 * S := by linarith
      _ ≤ C_opt * (1 / α ^ 2) * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by unfold C_opt; norm_num) h_one_le_inv_α zero_le_one C_opt_pos.le) hS_pos.le
      _ = (C_opt / α ^ 2) * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        dsimp only [S]; ring

/-- Universal constant $C_{\mathrm{opt}, 64} = 64^2 C_{\mathrm{opt}} > 0$ for the $\alpha = 1/64$
specialization of `thm_opt`. -/
def C_opt_64 : ℝ := 64 ^ 2 * C_opt
/-- Positivity of `C_opt_64`. -/
lemma C_opt_64_pos : 0 < C_opt_64 := by unfold C_opt_64 C_opt; norm_num

/-- Specialization of the warm-started ETC regret bound (``) to $\alpha = 1 / 64$
(Sections 4–6). -/
theorem thm_opt_sixty_four {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {θ_star A_w : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ euclideanSphere d r) (hA_w : A_w ∈ euclideanBall d 1)
    (halign : (1 / 64 : ℝ) * r ^ 2 ≤ ⟪A_w, θ_star⟫_ℝ ^ 2) :
    cumulativeRegret (etcPolicy d n r (1 / 64) A_w) θ_star ≤
      C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hα0 : (0 : ℝ) < 1 / 64 := by norm_num
  have hα1 : (1 / 64 : ℝ) ≤ 1 := by norm_num
  refine (thm_opt hd hn hr0 hr1 hα0 hα1 hθ_star hA_w halign).trans_eq ?_
  unfold C_opt_64; ring

/-- Simple regret bound for `etcPolicy` via the Section 6 online-to-batch reduction. -/
theorem simpleRegret_etcPolicy_le {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n)
    {r α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {θ_star A_w : EuclideanSpace ℝ (Fin d)}
    (hθ_star : θ_star ∈ euclideanSphere d r) (hA_w : A_w ∈ euclideanBall d 1)
    (halign : α * r ^ 2 ≤ ⟪A_w, θ_star⟫_ℝ ^ 2) :
    simpleRegret (etcPolicy d n r α A_w) θ_star ≤
      (C_opt / α ^ 2) * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 ≤ Real.log (n : ℝ) := by
    linarith [half_lt_log_two, Real.log_le_log zero_lt_two hn2]
  have h_eq := simpleRegret_uniformSample_eq_cumulativeRegret_div hn_pos
    (isActionSeedOnlyPolicy_etcBasePolicy d n r α A_w) θ_star
  change simpleRegret (etcPolicy d n r α A_w) θ_star =
    cumulativeRegret (etcBasePolicy d n r α A_w) θ_star / (n : ℝ) at h_eq
  rw [h_eq, ← cumulativeRegret_onlineToBatchPolicy]
  have h_cum := thm_opt hd hn hr0 hr1 hα0 hα1 hθ_star hA_w halign
  calc cumulativeRegret (etcPolicy d n r α A_w) θ_star / (n : ℝ)
    _ ≤ ((C_opt / α ^ 2) * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) / (n : ℝ) :=
      div_le_div_of_nonneg_right h_cum hn_cast_pos.le
    _ = (C_opt / α ^ 2) * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have h_sqrt : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
          Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)
          _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hn_cast_pos.le]
          _ = Real.sqrt (((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2) :=
            (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
            congr 1; field_simp [hn_cast_pos.ne']
      rw [mul_div_assoc, h_sqrt]

end Papers.arxiv_2106_01660
