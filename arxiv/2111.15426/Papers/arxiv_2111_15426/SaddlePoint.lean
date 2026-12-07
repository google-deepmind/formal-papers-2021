module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2111_15426.Problem
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.FirstOrder.GroupSparse
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Sparse Logistic Regression: Objectives, Saddle-Point Equivalence, and Optimality Conditions

Formalizes the elastic-net and $\ell_1$-regularized binary logistic regression objectives
(Section 2 and Eq. (1), Eq. (11)), existence and uniqueness of global
minimizers, the convex–concave saddle-point Lagrangian $L(\theta, s)$
(Eq. (4), Eq. (12)), primal recovery via the
conjugate supremum, equivalence to the first-order primal–dual optimality conditions
(Eq. (5)), and existence/uniqueness of saddle points.

## Main declarations

- `Papers.arxiv_2111_15426.elasticNetPenalty`,
  `Papers.arxiv_2111_15426.logisticObjective`: elastic-net and $\ell_1$-regularized binary
  logistic regression objectives.
- `Papers.arxiv_2111_15426.existsUnique_isMinOn_logisticObjective`,
  `Papers.arxiv_2111_15426.exists_isMinOn_lassoObjective`: existence and uniqueness of global
  minimizers for $\alpha \in (0, 1)$, and existence for $\alpha = 1$.
- `Papers.arxiv_2111_15426.saddleLagrangian`,
  `Papers.arxiv_2111_15426.sSup_saddleLagrangian_eq_logisticObjective`: saddle-point
  Lagrangian $L(\theta, s)$ and primal objective recovery.
- `Papers.arxiv_2111_15426.IsSaddlePoint`,
  `Papers.arxiv_2111_15426.isSaddlePoint_iff_optCond`: saddle-point definition and equivalence
  to the first-order subdifferential and sigmoid optimality conditions.
- `Papers.arxiv_2111_15426.isSaddlePoint_of_isMinOn_logisticObjective`,
  `Papers.arxiv_2111_15426.isMinOn_logisticObjective_of_isSaddlePoint`,
  `Papers.arxiv_2111_15426.eq_dual_of_isSaddlePoint`,
  `Papers.arxiv_2111_15426.existsUnique_isSaddlePoint_elasticNet`,
  `Papers.arxiv_2111_15426.exists_isSaddlePoint_lasso`: saddle-point existence, uniqueness
  (of dual coordinate unconditionally and primal coordinate for $\alpha \in (0, 1)$), and
  equivalence to global primal minimizers.

## Source correspondence

- `1_introduction.tex`, Section 2: Eq. (1)
  (`logisticObjective`), existence and uniqueness of global minimizers
  (`existsUnique_isMinOn_logisticObjective`).
- `2_methodology.tex`, Section 3:
  Eq. (4) (`saddleLagrangian`), Eq. (5)
  (`isSaddlePoint_iff_optCond`), Eq. (11) & Eq. (12)
  (`exists_isSaddlePoint_lasso`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section ProblemFormulation

/-- Elastic-net penalty $\lambda(\alpha \|\theta\|_1 + \frac{1-\alpha}{2}\|\theta\|_2^2)$. -/
@[expose]
noncomputable def elasticNetPenalty {n : ℕ} (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (α * l1Norm θ + ((1 - α) / 2) * ‖θ‖ ^ 2)

lemma elasticNetPenalty_def {n : ℕ} (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    elasticNetPenalty α lam θ = lam * (α * l1Norm θ + ((1 - α) / 2) * ‖θ‖ ^ 2) := rfl

lemma convexOn_l1Norm (n : ℕ) :
    ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have heq : (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) = Optimization.weightedL1 1 :=
    funext l1Norm_eq_weightedL1
  rw [heq]
  exact Optimization.convexOn_weightedL1 zero_le_one

lemma strongConvexOn_elasticNetPenalty (n : ℕ) {α lam : ℝ} (hlam : 0 ≤ lam)
    (hα0 : 0 ≤ α) :
    StrongConvexOn Set.univ (lam * (1 - α))
      (elasticNetPenalty (n := n) α lam) := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin n) ↦
      elasticNetPenalty α lam θ - (lam * (1 - α)) / 2 * ‖θ‖ ^ 2) =
      fun θ ↦ (lam * α) * l1Norm θ := by
    ext θ
    rw [elasticNetPenalty_def]
    ring
  rw [strongConvexOn_iff_convex, heq]
  exact (convexOn_l1Norm n).smul (mul_nonneg hlam hα0)

/-- Elastic-net / Lasso regularized binary logistic regression objective Eq. (1):
$f(\theta; \alpha, \lambda) = \frac{1}{m}\sum_{i=1}^m \log(1 + \exp((A\theta)_i))
- \frac{1}{m}\langle y, A\theta\rangle + \lambda(\alpha\|\theta\|_1 +
\frac{1-\alpha}{2}\|\theta\|_2^2)$. -/
@[expose] noncomputable def logisticObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) +
    elasticNetPenalty α lam θ

lemma logisticObjective_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticObjective m n A y α lam θ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) +
        elasticNetPenalty α lam θ := rfl

@[continuity, fun_prop]
lemma continuous_logisticObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ) :
    Continuous (logisticObjective m n A y α lam) := by
  have hA : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  have heq : logisticObjective m n A y α lam = fun θ ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) +
        lam * (α * l1Norm θ + ((1 - α) / 2) * ‖θ‖ ^ 2) :=
    funext (logisticObjective_def m n A y α lam)
  rw [heq]
  have hcoord : ∀ i : Fin m, Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      logisticLoss1D (A.toEuclideanLin θ i) := fun i ↦
    continuous_logisticLoss1D.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp hA))
  have hl1 : Continuous (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have hl : (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) = Optimization.weightedL1 1 :=
      funext l1Norm_eq_weightedL1
    rw [hl]
    exact Optimization.continuous_weightedL1 1
  have hinner : Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
    continuous_const.inner hA
  fun_prop

lemma strongConvexOn_logisticObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) :
    StrongConvexOn Set.univ (lam * (1 - α)) (logisticObjective m n A y α lam) := by
  have hloss : ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i)) := by
    refine ⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum :
        ∑ i : Fin m, logisticLoss1D (a * A.toEuclideanLin x i + b * A.toEuclideanLin y' i) ≤
        a * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin x i) +
          b * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin y' i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        convexOn_logisticLoss1D.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))
    linarith
  have hlin : ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin n) ↦
      -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ))) := by
    let ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      (-(m : ℝ)⁻¹) • ((innerₗ (EuclideanSpace ℝ (Fin m)) y).comp A.toEuclideanLin)
    have hℓ : (fun θ : EuclideanSpace ℝ (Fin n) ↦
        -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ))) = ℓ := by
      ext θ
      simp [ℓ, innerₗ_apply_apply]
    rw [hℓ]
    exact ℓ.convexOn convex_univ
  have hsum : StrongConvexOn Set.univ (0 + (0 + lam * (1 - α)))
      (fun θ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) +
        (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)) +
          elasticNetPenalty α lam θ)) := by
    refine ⟨convex_univ, fun x hx y' hy' a b ha hb hab ↦ ?_⟩
    have h1 := hloss.2 hx hy' ha hb hab
    have h2 := hlin.2 hx hy' ha hb hab
    have h3 := (strongConvexOn_elasticNetPenalty n hlam hα0).2 hx hy' ha hb hab
    simp only [smul_eq_mul] at h1 h2 h3 ⊢
    linarith
  have heq : (fun θ : EuclideanSpace ℝ (Fin n) ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) +
        (-((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)) +
          elasticNetPenalty α lam θ)) =
      logisticObjective m n A y α lam := by
    ext θ
    rw [logisticObjective_def]
    ring
  rw [zero_add, zero_add, heq] at hsum
  exact hsum

lemma logisticObjective_ge_coercive (m n : ℕ) (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ} (hlam : 0 < lam)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1)
    (θ : EuclideanSpace ℝ (Fin n)) :
    lam * α * ‖θ‖ ≤ logisticObjective m n A y α lam θ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdata : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
      (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) := by
    rw [sub_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rcases hy i with h0 | h1
    · simp only [h0, mul_zero]
      exact (logisticLoss1D_pos _).le
    · simp only [h1, mul_one, logisticLoss1D_def]
      have hexp : Real.exp (A.toEuclideanLin θ i) ≤ 1 + Real.exp (A.toEuclideanLin θ i) := by
        linarith
      calc A.toEuclideanLin θ i = Real.log (Real.exp (A.toEuclideanLin θ i)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (1 + Real.exp (A.toEuclideanLin θ i)) :=
            Real.log_le_log (Real.exp_pos _) hexp
  have hpen : lam * α * ‖θ‖ ≤ elasticNetPenalty α lam θ := by
    rw [elasticNetPenalty_def]
    have hl1 : ‖θ‖ ≤ l1Norm θ := norm_le_l1Norm θ
    have hsq : 0 ≤ ((1 - α) / 2) * ‖θ‖ ^ 2 := by positivity
    have hmul : lam * α * ‖θ‖ ≤ lam * (α * l1Norm θ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hl1 (mul_nonneg hlam.le hα0.le)
    have hadd : lam * (α * l1Norm θ) ≤ lam * (α * l1Norm θ + ((1 - α) / 2) * ‖θ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsq) hlam.le
    exact hmul.trans hadd
  rw [logisticObjective_def]
  linarith

/-- **Unique global minimizer for elastic-net logistic regression** (Eq. (1)):
when $0 < m$, $\lambda > 0$, $\alpha \in (0, 1)$, and $y \in \{0, 1\}^m$, `logisticObjective`
admits a unique global minimizer $\theta^* \in \mathbb{R}^n$. -/
theorem existsUnique_isMinOn_logisticObjective (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃! θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (logisticObjective m n A y α lam) Set.univ θStar := by
  let f := logisticObjective m n A y α lam
  have hcont : Continuous f := continuous_logisticObjective m n A y α lam
  have h0_nn : 0 ≤ f 0 := by
    simpa using logisticObjective_ge_coercive m n hm A y hlam hα0 hα1.le hy 0
  let R : ℝ := (f 0 + 1) / (lam * α)
  have hR_pos : 0 < R := div_pos (by linarith) (mul_pos hlam hα0)
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      hball_ne hcont.continuousOn
  have hmin : IsMinOn f Set.univ θStar := by
    intro θ _
    by_cases hθ : ‖θ‖ ≤ R
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    · push Not at hθ
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R :=
        Metric.mem_closedBall_self hR_pos.le
      have hmin0 : f θStar ≤ f 0 := hmin_ball h0_mem
      have hcoer := logisticObjective_ge_coercive m n hm A y hlam hα0 hα1.le hy θ
      have hR_lt : f 0 + 1 < lam * α * ‖θ‖ := by
        have hmul := mul_lt_mul_of_pos_left hθ (mul_pos hlam hα0)
        dsimp only [R] at hmul
        rw [mul_div_cancel₀ _ (mul_pos hlam hα0).ne'] at hmul
        exact hmul
      change f θStar ≤ f θ
      linarith
  refine ⟨θStar, hmin, fun θ' hmin' ↦ ?_⟩
  have hsc : StrongConvexOn Set.univ (lam * (1 - α)) f :=
    strongConvexOn_logisticObjective m n A y hlam.le hα0.le
  have hstrict : StrictConvexOn ℝ Set.univ f := hsc.strictConvexOn (mul_pos hlam (sub_pos.mpr hα1))
  exact hstrict.eq_of_isMinOn hmin' hmin (Set.mem_univ θ') (Set.mem_univ θStar)

/-- **Existence of a global minimizer for Lasso logistic regression** (Eq. (11)):
at $\alpha = 1$, $0 < m$, $\lambda > 0$, $y \in \{0, 1\}^m$, `logisticObjective` admits at least
one global minimizer $\theta^* \in \mathbb{R}^n$. -/
theorem exists_isMinOn_lassoObjective (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 < lam) (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃ θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (logisticObjective m n A y 1 lam) Set.univ θStar := by
  let f := logisticObjective m n A y 1 lam
  have hcont : Continuous f := continuous_logisticObjective m n A y 1 lam
  have h0_nn : 0 ≤ f 0 := by
    simpa using logisticObjective_ge_coercive m n hm A y hlam zero_lt_one le_rfl hy 0
  let R : ℝ := (f 0 + 1) / lam
  have hR_pos : 0 < R := div_pos (by linarith) hlam
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  refine ⟨θStar, fun θ _ ↦ ?_⟩
  by_cases hθ : ‖θ‖ ≤ R
  · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
  · push Not at hθ
    have hmin0 : f θStar ≤ f 0 := hmin_ball (Metric.mem_closedBall_self hR_pos.le)
    have hcoer := logisticObjective_ge_coercive m n hm A y hlam zero_lt_one le_rfl hy θ
    rw [mul_one] at hcoer
    have hR_lt : f 0 + 1 < lam * ‖θ‖ := by
      have hmul := mul_lt_mul_of_pos_left hθ hlam
      dsimp only [R] at hmul
      rwa [mul_div_cancel₀ _ hlam.ne'] at hmul
    change f θStar ≤ f θ
    linarith

/-- Saddle-point Lagrangian Eq. (4) (and Eq. (12) at
$\alpha = 1$):
$L(\theta, s) = -\frac{1}{m}\psi(s) - \frac{1}{m}\langle y - s, A\theta\rangle +
\lambda(\alpha\|\theta\|_1 + \frac{1-\alpha}{2}\|\theta\|_2^2)$. -/
@[expose] noncomputable def saddleLagrangian (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(m : ℝ)⁻¹ * psiFunReal m s -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) +
    elasticNetPenalty α lam θ

lemma saddleLagrangian_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    saddleLagrangian m n A y α lam θ s =
      -(m : ℝ)⁻¹ * psiFunReal m s -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) +
        elasticNetPenalty α lam θ := rfl

/-- Primal recovery from the saddle Lagrangian (Eq. (4)):
taking the supremum over $s \in [0, 1]^m$ recovers `logisticObjective m n A y α lam θ`. -/
theorem sSup_saddleLagrangian_eq_logisticObjective {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun s : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian m n A y α lam θ s) ''
        {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) =
      logisticObjective m n A y α lam θ := by
  let S₀ : Set ℝ := (fun s : EuclideanSpace ℝ (Fin m) ↦
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) - psiFunReal m s) ''
      {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}
  have hS₀_ne : S₀.Nonempty := ⟨_, 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hS₀_bdd : BddAbove S₀ := by
    refine ⟨∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ ((∑ i : Fin m, logisticLoss1D (z i) : ℝ) : EReal)) (A.toEuclideanLin θ) s
    rw [fenchelConjugate_sum_logisticLoss, psiFun_of_mem_Icc hs, innerₗ_apply_apply,
      real_inner_comm] at hle
    have h1 : ((@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) -
        ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) : ℝ) : EReal) ≤
        (psiFunReal m s : EReal) := by
      simpa [← EReal.coe_sub] using hle
    rw [EReal.coe_le_coe_iff] at h1
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := -(m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) +
    elasticNetPenalty α lam θ
  have himg : ((fun s : EuclideanSpace ℝ (Fin m) ↦ saddleLagrangian m n A y α lam θ s) ''
      {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) =
      (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) '' S₀ := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) - psiFunReal m s,
        ⟨s, hs, rfl⟩, ?_⟩
      rw [saddleLagrangian_def, inner_sub_left]
      dsimp only [c]
      ring
    · rintro ⟨r, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [saddleLagrangian_def, inner_sub_left]
      dsimp only [c]
      ring
  have hmono : Monotone (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) :=
    fun a b hab ↦ add_le_add_left (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hm_pos.le)) c
  have hcont : Continuous (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) := by fun_prop
  rw [himg, (hmono.map_csSup_of_continuousAt hcont.continuousAt hS₀_ne hS₀_bdd).symm,
    ← sum_logisticLoss_eq_sSup A θ, logisticObjective_def]
  dsimp only [c]
  ring

/-- A pair `(θStar, sStar)` is a **saddle point** of `saddleLagrangian` on
$\mathbb{R}^n \times [0, 1]^m$ if $s^* \in [0, 1]^m$ and
$L(\theta^*, s) \le L(\theta^*, s^*) \le L(\theta, s^*)$ for all $\theta \in \mathbb{R}^n$ and
$s \in [0, 1]^m$. -/
@[expose] def IsSaddlePoint (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      saddleLagrangian m n A y α lam θStar s ≤ saddleLagrangian m n A y α lam θStar sStar) ∧
    (∀ θ : EuclideanSpace ℝ (Fin n),
      saddleLagrangian m n A y α lam θStar sStar ≤ saddleLagrangian m n A y α lam θ sStar)

lemma isSaddlePoint_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint m n A y α lam θStar sStar ↔
      (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        saddleLagrangian m n A y α lam θStar s ≤ saddleLagrangian m n A y α lam θStar sStar) ∧
      (∀ θ : EuclideanSpace ℝ (Fin n),
        saddleLagrangian m n A y α lam θStar sStar ≤ saddleLagrangian m n A y α lam θ sStar) :=
  Iff.rfl

private lemma isMaxOn_dual_iff_sigmoid {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) {sStar : EuclideanSpace ℝ (Fin m)}
    (hsStar : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      saddleLagrangian m n A y α lam θStar s ≤ saddleLagrangian m n A y α lam θStar sStar) ↔
      ∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θStar i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro hmax i
    set u_i : ℝ := A.toEuclideanLin θStar i
    set sig_i : ℝ := Real.sigmoid u_i
    have hsig_mem : sig_i ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sigmoid_nonneg u_i, Real.sigmoid_le_one u_i⟩
    let s_cand : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (Function.update (fun j ↦ sStar j) i sig_i)
    have hs_cand : ∀ j : Fin m, s_cand j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [s_cand] using hsig_mem
      · simpa [s_cand, Function.update_of_ne hj] using hsStar j
    have hle := hmax s_cand hs_cand
    simp only [saddleLagrangian_def, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, psiFunReal_def] at hle
    have hcomm1 : ∑ x : Fin m, A.toEuclideanLin θStar x * s_cand x =
        ∑ j : Fin m, s_cand j * A.toEuclideanLin θStar j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcomm2 : ∑ x : Fin m, A.toEuclideanLin θStar x * sStar x =
        ∑ j : Fin m, sStar j * A.toEuclideanLin θStar j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hle' : (m : ℝ)⁻¹ * (∑ j : Fin m, s_cand j * A.toEuclideanLin θStar j -
        ∑ j : Fin m, binaryNegEntropy1D (s_cand j)) ≤
        (m : ℝ)⁻¹ * (∑ j : Fin m, sStar j * A.toEuclideanLin θStar j -
        ∑ j : Fin m, binaryNegEntropy1D (sStar j)) := by
      rw [← hcomm1, ← hcomm2]
      linarith
    have hle_sum : sig_i * u_i - binaryNegEntropy1D sig_i ≤
        sStar i * u_i - binaryNegEntropy1D (sStar i) := by
      have h1 := le_of_mul_le_mul_left hle' (inv_pos.mpr hm_pos)
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1
      have hrest : ∑ j ∈ Finset.univ.erase i, (s_cand j * A.toEuclideanLin θStar j -
          binaryNegEntropy1D (s_cand j)) =
          ∑ j ∈ Finset.univ.erase i, (sStar j * A.toEuclideanLin θStar j -
          binaryNegEntropy1D (sStar j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [s_cand, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hi_cand : s_cand i = sig_i := by simp [s_cand]
      rw [hrest, hi_cand] at h1
      dsimp only [u_i]
      linarith
    have hfy : sStar i * u_i - binaryNegEntropy1D (sStar i) ≤ logisticLoss1D u_i := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) u_i (sStar i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hsStar i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial] at h
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
      linarith
    have hsig_val : sig_i * u_i - binaryNegEntropy1D sig_i = logisticLoss1D u_i := by
      dsimp only [sig_i]
      linarith [binaryNegEntropy1D_sigmoid_sub u_i]
    have h_eq_min : binaryNegEntropy1D (sStar i) - u_i * sStar i =
        binaryNegEntropy1D sig_i - u_i * sig_i := by linarith
    have hmin_sig : IsMinOn (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) (Set.Icc 0 1) sig_i := by
      intro t ht
      have ht_fy : t * u_i - binaryNegEntropy1D t ≤ logisticLoss1D u_i := by
        have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
          (fun x : ℝ ↦ (logisticLoss1D x : EReal)) u_i t
        rw [fenchelConjugate_logisticLoss1D, ite_eq_left ht, innerₗ_apply_apply,
          RCLike.inner_apply, conj_trivial] at h
        simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        linarith
      change binaryNegEntropy1D sig_i - u_i * sig_i ≤ binaryNegEntropy1D t - u_i * t
      linarith
    have hmin_s : IsMinOn (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) (Set.Icc 0 1) (sStar i) := by
      intro t ht
      change binaryNegEntropy1D (sStar i) - u_i * sStar i ≤ binaryNegEntropy1D t - u_i * t
      rw [h_eq_min]
      exact hmin_sig ht
    have hstrict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) :=
      strictConvexOn_binaryNegEntropy1D.sub_concaveOn
        ((LinearMap.mul ℝ ℝ u_i).concaveOn (convex_Icc 0 1))
    exact hstrict.eq_of_isMinOn hmin_s hmin_sig (hsStar i) hsig_mem
  · intro hsig s hs
    have hsub : ∀ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i ≤
        binaryNegEntropy1D (s i) - binaryNegEntropy1D (sStar i) := by
      intro i
      rw [hsig i]
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) (A.toEuclideanLin θStar i) (s i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hs i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial] at hfy
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      have hsig_val := binaryNegEntropy1D_sigmoid_sub (A.toEuclideanLin θStar i)
      linarith
    have hsum : ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i ≤
        psiFunReal m s - psiFunReal m sStar := by
      rw [psiFunReal_def, psiFunReal_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hsub i
    rw [saddleLagrangian_def, saddleLagrangian_def]
    have hdiff_in :
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θStar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θStar) =
        ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i := by
      rw [← inner_sub_left, show (y - sStar) - (y - s) = s - sStar by abel, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    nlinarith

/-- **First-order saddle-point optimality conditions Eq. (5)**:
for $0 < m$, $\lambda \ge 0$, $\alpha \in [0, 1]$, `(θStar, sStar)` is a saddle point of
`saddleLagrangian` iff
$\frac{1}{m} A^T (y - s^*) - \lambda(1 - \alpha)\theta^* \in \lambda\alpha \partial \|\theta^*\|_1$
and $s_i^* = (1 + \exp(-(A\theta^*)_i))^{-1}$ for every $i \in \{1,\dots,m\}$. -/
theorem isSaddlePoint_iff_optCond {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsSaddlePoint m n A y α lam θStar sStar ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun θ ↦ (Optimization.weightedL1 (lam * α) θ : EReal)) θStar) ∧
      (∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θStar i)) := by
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have hadj : ∀ θ : EuclideanSpace ℝ (Fin n),
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θ) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (y - sStar)) θ := fun θ ↦ by
    have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin θ) (y - sStar) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θ (LinearMap.adjoint A.toEuclideanLin (y - sStar)) :=
      (LinearMap.adjoint_inner_right A.toEuclideanLin θ (y - sStar)).symm
    rw [real_inner_comm, h2, hadj_eq, real_inner_comm]
  have hprimal_iff : (∀ θ : EuclideanSpace ℝ (Fin n),
        saddleLagrangian m n A y α lam θStar sStar ≤ saddleLagrangian m n A y α lam θ sStar) ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun θ ↦ (Optimization.weightedL1 (lam * α) θ : EReal)) θStar) := by
    have hl1_iff : (∀ θ : EuclideanSpace ℝ (Fin n),
        saddleLagrangian m n A y α lam θStar sStar ≤ saddleLagrangian m n A y α lam θ sStar) ↔
        ∀ θ : EuclideanSpace ℝ (Fin n),
          lam * α * l1Norm θStar +
              @inner ℝ (EuclideanSpace ℝ (Fin n)) _
                ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar)
                (θ - θStar) ≤
            lam * α * l1Norm θ + (lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2 := by
      refine forall_congr' fun θ ↦ ?_
      rw [saddleLagrangian_def, saddleLagrangian_def, elasticNetPenalty_def, elasticNetPenalty_def,
        hadj θ, hadj θStar]
      have hnorm : ‖θ‖ ^ 2 - ‖θStar‖ ^ 2 =
          2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θStar (θ - θStar) + ‖θ - θStar‖ ^ 2 := by
        have h := norm_add_sq_real θStar (θ - θStar)
        rw [add_sub_cancel] at h
        linarith
      have hlin : @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar)
            (θ - θStar) =
          (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (y - sStar)) θ -
            (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
              (Aᵀ.toEuclideanLin (y - sStar)) θStar -
            lam * (1 - α) * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θStar (θ - θStar) := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right]
        ring
      rw [hlin]
      have hdiff_sq : (lam * ((1 - α) / 2) * ‖θ‖ ^ 2 - lam * ((1 - α) / 2) * ‖θStar‖ ^ 2) =
          lam * (1 - α) * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θStar (θ - θStar) +
            (lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2 := by
        calc
          lam * ((1 - α) / 2) * ‖θ‖ ^ 2 - lam * ((1 - α) / 2) * ‖θStar‖ ^ 2
              = lam * ((1 - α) / 2) * (‖θ‖ ^ 2 - ‖θStar‖ ^ 2) := by ring
          _ = lam * ((1 - α) / 2) *
                (2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θStar (θ - θStar) +
                  ‖θ - θStar‖ ^ 2) := by
                rw [hnorm]
          _ = lam * (1 - α) * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θStar (θ - θStar) +
                (lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2 := by ring
      constructor <;> intro h <;> linarith
    rw [hl1_iff]
    constructor
    · intro h
      have hquad : ∀ θ : EuclideanSpace ℝ (Fin n),
          lam * α * l1Norm θStar + @inner ℝ (EuclideanSpace ℝ (Fin n)) _
              ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar)
              (θ - θStar) ≤ lam * α * l1Norm θ := by
        intro θ
        set g : EuclideanSpace ℝ (Fin n) :=
          (m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar
        have hε : ∀ t : ℝ, 0 < t → t ≤ 1 →
            lam * α * l1Norm θStar + @inner ℝ (EuclideanSpace ℝ (Fin n)) _ g (θ - θStar) ≤
              lam * α * l1Norm θ + t * ((lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2) := by
          intro t ht0 ht1
          set θt : EuclideanSpace ℝ (Fin n) := (1 - t) • θStar + t • θ
          have hconv := (convexOn_l1Norm n).2 (Set.mem_univ θStar) (Set.mem_univ θ)
            (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
          have ht_le := h θt
          have hsub : θt - θStar = t • (θ - θStar) := by dsimp [θt]; module
          rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at ht_le
          have hm1 : lam * α * l1Norm θt ≤
              lam * α * ((1 - t) * l1Norm θStar + t * l1Norm θ) :=
            mul_le_mul_of_nonneg_left hconv (mul_nonneg hlam hα0)
          have hmul : t * (lam * α * l1Norm θStar +
              @inner ℝ (EuclideanSpace ℝ (Fin n)) _ g (θ - θStar)) ≤
              t * (lam * α * l1Norm θ + t * ((lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2)) := by
            linarith
          exact le_of_mul_le_mul_left hmul ht0
        have hlim : Tendsto (fun t : ℝ ↦
            lam * α * l1Norm θ + t * ((lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2)) (𝓝[>] 0)
            (𝓝 (lam * α * l1Norm θ + 0 * ((lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2))) :=
          (by fun_prop : Continuous _).continuousWithinAt
        simpa using ge_of_tendsto hlim
          (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hε t ht.1 ht.2.le)
      exact (TauCeti.mem_subdifferential_coe_iff
        (innerₗ (EuclideanSpace ℝ (Fin n))) (Optimization.weightedL1 (lam * α))).mpr fun θ ↦ by
        have hq := hquad θ
        rw [real_inner_comm, inner_sub_left] at hq
        simpa [Optimization.weightedL1_def, ← l1Norm_def, innerₗ_apply_apply] using hq
    · intro h θ
      have htan := (TauCeti.mem_subdifferential_coe_iff
        (innerₗ (EuclideanSpace ℝ (Fin n))) (Optimization.weightedL1 (lam * α))).mp h θ
      simp only [Optimization.weightedL1_def, ← l1Norm_def, innerₗ_apply_apply] at htan
      rw [real_inner_comm] at htan
      have hnn : 0 ≤ (lam * (1 - α) / 2) * ‖θ - θStar‖ ^ 2 := by
        have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
        positivity
      linarith
  rw [isSaddlePoint_def]
  constructor
  · rintro ⟨hs_mem, hdual, hprimal⟩
    exact ⟨hprimal_iff.mp hprimal, (isMaxOn_dual_iff_sigmoid hm A y α lam θStar hs_mem).mp hdual⟩
  · rintro ⟨hopt, hsig⟩
    have hs_mem : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rw [hsig i]
      exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    exact ⟨hs_mem, (isMaxOn_dual_iff_sigmoid hm A y α lam θStar hs_mem).mpr hsig,
      hprimal_iff.mpr hopt⟩

/-- **Saddle point from any global primal minimizer** of `logisticObjective`. -/
theorem isSaddlePoint_of_isMinOn_logisticObjective {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (logisticObjective m n A y α lam) Set.univ θStar) :
    IsSaddlePoint m n A y α lam θStar
      (WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))) := by
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  refine (isSaddlePoint_iff_optCond hm A y hlam hα0 hα1 θStar sStar).mpr ⟨?_, fun i ↦ rfl⟩
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have hadj : ∀ (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)),
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ u (A.toEuclideanLin v) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin u) v := fun u v ↦ by
    have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin v) u =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ v (LinearMap.adjoint A.toEuclideanLin u) :=
      (LinearMap.adjoint_inner_right A.toEuclideanLin v u).symm
    rw [real_inner_comm, h2, hadj_eq, real_inner_comm]
  let gFun : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin z i) -
      (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z) +
      lam * ((1 - α) / 2) * ‖z‖ ^ 2
  let gGrad : EuclideanSpace ℝ (Fin n) :=
    -((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) - (lam * (1 - α)) • θStar)
  have hg_deriv : HasGradientAt gFun gGrad θStar := by
    have hA_fderiv : HasFDerivAt
        (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
        A.toEuclideanLin.toContinuousLinearMap θStar :=
      A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    have hcoord : ∀ i : Fin m,
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ logisticLoss1D (A.toEuclideanLin z i))
          (Real.sigmoid (A.toEuclideanLin θStar i) •
            ((EuclideanSpace.proj (ι := Fin m) i :
              StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
              A.toEuclideanLin.toContinuousLinearMap)) θStar := by
      intro i
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin z i)
          ((EuclideanSpace.proj (ι := Fin m) i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
            A.toEuclideanLin.toContinuousLinearMap) θStar :=
        ((EuclideanSpace.proj (ι := Fin m) i :
          StrongDual ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt).comp θStar hA_fderiv
      have hc := (hasDerivAt_logisticLoss1D (A.toEuclideanLin θStar i)).comp_hasFDerivAt θStar hproj
      simpa only [Function.comp_def] using hc
    have hsum := (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).const_mul (m : ℝ)⁻¹
    have hlin : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))
        ((m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap)) θStar :=
      ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.const_mul (m : ℝ)⁻¹
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ lam * ((1 - α) / 2) * ‖z‖ ^ 2)
        ((lam * ((1 - α) / 2)) • (2 • innerSL ℝ θStar)) θStar :=
      (hasStrictFDerivAt_norm_sq θStar).hasFDerivAt.const_mul (lam * ((1 - α) / 2))
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg_eq : gFun = ((fun z ↦ (m : ℝ)⁻¹ * (∑ i : Fin m,
          fun w ↦ logisticLoss1D (A.toEuclideanLin w i)) z) -
        (fun z ↦ (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))) +
        (fun z ↦ lam * ((1 - α) / 2) * ‖z‖ ^ 2) := by
      ext z; simp [gFun]
    rw [hg_eq]
    have hcomb := (hsum.sub hlin).add hsq
    have heq_grad :
        ((m : ℝ)⁻¹ • ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) •
            ((EuclideanSpace.proj (ι := Fin m) i :
              StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
              A.toEuclideanLin.toContinuousLinearMap) -
          (m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap)) +
          (lam * ((1 - α) / 2)) • (2 • innerSL ℝ θStar) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gGrad := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, add_apply, sub_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        EuclideanSpace.coe_proj, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, gGrad, neg_sub,
        inner_sub_left, real_inner_smul_left, ← hadj]
      have hs_inner : ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) * A.toEuclideanLin v i =
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar (A.toEuclideanLin v) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [sStar, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hs_inner]
      norm_num
      ring
    rwa [← heq_grad]
  refine (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n)))
    (Optimization.weightedL1 (lam * α))).mpr fun θ ↦ ?_
  have hobj : ∀ z : EuclideanSpace ℝ (Fin n),
      logisticObjective m n A y α lam z = gFun z + Optimization.weightedL1 (lam * α) z := fun z ↦ by
    rw [logisticObjective_def, elasticNetPenalty_def, Optimization.weightedL1_def, ← l1Norm_def]
    simp only [gFun]
    ring
  have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t +
        (Optimization.weightedL1 (lam * α) θ - Optimization.weightedL1 (lam * α) θStar) ≥ 0 := by
    intro t ht0 ht1
    set θt : EuclideanSpace ℝ (Fin n) := (1 - t) • θStar + t • θ
    have hθt : θt = θStar + t • (θ - θStar) := by dsimp [θt]; module
    have hmin_t : logisticObjective m n A y α lam θStar ≤ logisticObjective m n A y α lam θt :=
      hmin (Set.mem_univ θt)
    rw [hobj θStar, hobj θt] at hmin_t
    have hconv_w := (Optimization.convexOn_weightedL1 (ι := Fin n) (mul_nonneg hlam hα0)).2
      (Set.mem_univ θStar) (Set.mem_univ θ) (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_w
    have hdiff : 0 ≤ (gFun (θStar + t • (θ - θStar)) - gFun θStar) +
        t * (Optimization.weightedL1 (lam * α) θ - Optimization.weightedL1 (lam * α) θStar) := by
      rw [← hθt]
      linarith
    have hdiv := div_nonneg hdiff ht0.le
    simpa [add_div, mul_div_cancel_left₀ _ ht0.ne'] using hdiv
  have hline : HasDerivAt (fun t : ℝ ↦ gFun (θStar + t • (θ - θStar)))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ θStar + t • (θ - θStar)) (θ - θStar) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const (θ - θStar)
      simpa using h.const_add θStar
    have hc := (by simpa only [zero_smul, add_zero] using hg_deriv.hasFDerivAt :
      HasFDerivAt gFun (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gGrad)
        (θStar + (0 : ℝ) • (θ - θStar))).comp_hasDerivAt 0 haff
    change HasDerivAt (gFun ∘ fun t : ℝ ↦ θStar + t • (θ - θStar))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
  have hlim : Tendsto (fun t : ℝ ↦
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t +
        (Optimization.weightedL1 (lam * α) θ - Optimization.weightedL1 (lam * α) θStar))
      (𝓝[>] 0)
      (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar) +
        (Optimization.weightedL1 (lam * α) θ - Optimization.weightedL1 (lam * α) θStar))) := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hline.hasDerivWithinAt
    have hsl' : Tendsto (fun t : ℝ ↦ (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t)
        (𝓝[>] 0) (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar))) :=
      hsl.congr (fun t ↦ by simp [slope, sub_zero, smul_eq_mul, div_eq_inv_mul])
    exact hsl'.add_const _
  have hge := ge_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hdir t ht.1 ht.2.le)
  simp only [innerₗ_apply_apply, gGrad, inner_neg_left] at hge ⊢
  rw [real_inner_comm]
  linarith

/-- **Global primal minimizer recovery from any saddle point** (Eq. (4),
Eq. (12)): if `(θStar, sStar)` is a saddle point of `saddleLagrangian`,
then `θStar` is a global minimizer of `logisticObjective`. -/
theorem isMinOn_logisticObjective_of_isSaddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsSaddlePoint m n A y α lam θStar sStar) :
    IsMinOn (logisticObjective m n A y α lam) Set.univ θStar := by
  intro θ _
  change logisticObjective m n A y α lam θStar ≤ logisticObjective m n A y α lam θ
  rw [← sSup_saddleLagrangian_eq_logisticObjective hm A y α lam θStar,
    ← sSup_saddleLagrangian_eq_logisticObjective hm A y α lam θ]
  have hsup1 : sSup ((fun s ↦ saddleLagrangian m n A y α lam θStar s) ''
      {s | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) = saddleLagrangian m n A y α lam θStar sStar := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, sStar, hsp.1, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hsp.2.1 s hs
    · exact le_csSup (by
        refine ⟨saddleLagrangian m n A y α lam θStar sStar, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact hsp.2.1 s hs) ⟨sStar, hsp.1, rfl⟩
  have hle_θ : saddleLagrangian m n A y α lam θStar sStar ≤
      saddleLagrangian m n A y α lam θ sStar := hsp.2.2 θ
  have hsup2 : saddleLagrangian m n A y α lam θ sStar ≤
      sSup ((fun s ↦ saddleLagrangian m n A y α lam θ s) ''
        {s | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) := by
    refine le_csSup ?_ ⟨sStar, hsp.1, rfl⟩
    refine ⟨logisticObjective m n A y α lam θ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ ((∑ i : Fin m, logisticLoss1D (z i) : ℝ) : EReal)) (A.toEuclideanLin θ) s
    rw [fenchelConjugate_sum_logisticLoss, psiFun_of_mem_Icc hs, innerₗ_apply_apply,
      real_inner_comm] at hle
    simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have hle_obj : saddleLagrangian m n A y α lam θ s ≤ logisticObjective m n A y α lam θ := by
      rw [saddleLagrangian_def, logisticObjective_def, inner_sub_left]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
      nlinarith
    exact hle_obj.trans (by linarith)
  linarith [hsup1, hle_θ, hsup2]

/-- **Uniqueness of the dual saddle component**: any two saddle points `(θ₁, s₁)` and `(θ₂, s₂)`
of `saddleLagrangian` share the same dual component `s₁ = s₂` (valid even when the primal minimizer
is non-unique, e.g. Lasso $\alpha = 1$). -/
theorem eq_dual_of_isSaddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (α lam : ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : EuclideanSpace ℝ (Fin m)}
    (hsp₁ : IsSaddlePoint m n A y α lam θ₁ s₁)
    (hsp₂ : IsSaddlePoint m n A y α lam θ₂ s₂) :
    s₁ = s₂ := by
  have h1 : saddleLagrangian m n A y α lam θ₁ s₂ ≤ saddleLagrangian m n A y α lam θ₁ s₁ :=
    hsp₁.2.1 s₂ hsp₂.1
  have h2 : saddleLagrangian m n A y α lam θ₁ s₁ ≤ saddleLagrangian m n A y α lam θ₂ s₁ :=
    hsp₁.2.2 θ₂
  have h3 : saddleLagrangian m n A y α lam θ₂ s₁ ≤ saddleLagrangian m n A y α lam θ₂ s₂ :=
    hsp₂.2.1 s₁ hsp₁.1
  have h4 : saddleLagrangian m n A y α lam θ₂ s₂ ≤ saddleLagrangian m n A y α lam θ₁ s₂ :=
    hsp₂.2.2 θ₁
  have heq : saddleLagrangian m n A y α lam θ₁ s₂ = saddleLagrangian m n A y α lam θ₁ s₁ :=
    le_antisymm h1 (h2.trans (h3.trans h4))
  have hmax₁ : ∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      saddleLagrangian m n A y α lam θ₁ s ≤ saddleLagrangian m n A y α lam θ₁ s₁ := hsp₁.2.1
  have hmax₂ : ∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      saddleLagrangian m n A y α lam θ₁ s ≤ saddleLagrangian m n A y α lam θ₁ s₂ := fun s hs ↦
    (hmax₁ s hs).trans_eq heq.symm
  have hs₁_sig := (isMaxOn_dual_iff_sigmoid hm A y α lam θ₁ hsp₁.1).mp hmax₁
  have hs₂_sig := (isMaxOn_dual_iff_sigmoid hm A y α lam θ₁ hsp₂.1).mp hmax₂
  ext i
  rw [hs₁_sig i, hs₂_sig i]

/-- **Existence and uniqueness of the saddle point for elastic-net logistic regression**
(Eq. (4)): when $0 < m$, $\lambda > 0$, $\alpha \in (0, 1)$, and
$y \in \{0, 1\}^m$, `saddleLagrangian` admits a unique saddle point $(\theta^*, s^*)$ on
$\mathbb{R}^n \times [0, 1]^m$. -/
theorem existsUnique_isSaddlePoint_elasticNet (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {α lam : ℝ}
    (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      IsSaddlePoint m n A y α lam p.1 p.2 := by
  obtain ⟨θStar, hmin, huniq⟩ :=
    existsUnique_isMinOn_logisticObjective m n hm A y hlam hα0 hα1 hy
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  refine ⟨(θStar, sStar),
    isSaddlePoint_of_isMinOn_logisticObjective hm A y hlam.le hα0.le hα1.le hmin, ?_⟩
  rintro ⟨θ', s'⟩ hsp'
  have hsp'_cond := (isSaddlePoint_iff_optCond hm A y hlam.le hα0.le hα1.le θ' s').mp hsp'
  have hmin' : IsMinOn (logisticObjective m n A y α lam) Set.univ θ' :=
    isMinOn_logisticObjective_of_isSaddlePoint hm A y α lam hsp'
  have hθ_eq : θ' = θStar := huniq θ' hmin'
  subst hθ_eq
  ext1
  · rfl
  · ext i
    exact hsp'_cond.2 i

/-- **Existence of a saddle point for Lasso logistic regression**
(Eq. (12)): at $\alpha = 1$, $0 < m$, $\lambda > 0$, $y \in \{0, 1\}^m$,
`saddleLagrangian` admits a saddle point $(\theta^*, s^*)$ on $\mathbb{R}^n \times [0, 1]^m$. -/
theorem exists_isSaddlePoint_lasso (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 < lam) (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃ (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)),
      IsSaddlePoint m n A y 1 lam θStar sStar := by
  obtain ⟨θStar, hmin⟩ := exists_isMinOn_lassoObjective m n hm A y hlam hy
  exact ⟨θStar, WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i)),
    isSaddlePoint_of_isMinOn_logisticObjective hm A y hlam.le zero_le_one le_rfl hmin⟩

end ProblemFormulation

end Papers.arxiv_2111_15426
