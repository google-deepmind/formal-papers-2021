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
public import Papers.arxiv_2111_15426.Convergence
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.Problem
public import Papers.arxiv_2111_15426.SaddlePoint
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# General Strongly Convex Penalties for Nonlinear PDHG Logistic Regression

Formalizes Section 3 (`2_methodology.tex`, line 94): adapting the constant-stepsize nonlinear PDHG
algorithm (Eq. (10)) to logistic regression with an arbitrary $\mu$-strongly
convex real penalty $R : \mathbb{R}^n \to \mathbb{R}$ ($\mu > 0$) on $(\mathbb{R}^n, \|\cdot\|_2)$
by replacing the elastic-net soft-thresholding step with the exact proximal operator of $m R$.

## Main declarations

- `Papers.arxiv_2111_15426.genStrongObjective`,
  `Papers.arxiv_2111_15426.genStrongLagrangian`,
  `Papers.arxiv_2111_15426.IsGenStrongSaddlePoint`: regularized objective, saddle-point
  Lagrangian, and saddle-point predicate for an arbitrary penalty $R : \mathbb{R}^n \to \mathbb{R}$.
- `Papers.arxiv_2111_15426.existsUnique_isMinOn_genStrongObjective`,
  `Papers.arxiv_2111_15426.isGenStrongSaddlePoint_iff_optCond`,
  `Papers.arxiv_2111_15426.existsUnique_isGenStrongSaddlePoint`: automatic continuity, quadratic
  coercivity, unique global primal minimizer, first-order subdifferential–sigmoid optimality
  conditions, and unique saddle point for any $\mu$-strongly convex penalty ($\mu > 0$).
- `Papers.arxiv_2111_15426.genStrongPrimalProxObj`,
  `Papers.arxiv_2111_15426.genStrongPrimalNext`,
  `Papers.arxiv_2111_15426.isMinOn_genStrongPrimalProxObj_iff_eq`,
  `Papers.arxiv_2111_15426.genStrongPrimalStep_variational`,
  `Papers.arxiv_2111_15426.genStrongSeq`: Hilbert proximal update for $m R$ via
  `TauCeti.proximalMap`, unique proximal minimization characterization, and strong variational
  inequality with modulus $m \mu$.
- `Papers.arxiv_2111_15426.genStrong_linear_convergence_canonical`,
  `Papers.arxiv_2111_15426.genStrong_complexity_log_canonical`,
  `Papers.arxiv_2111_15426.genStrong_tendsto_residual_zero_canonical`,
  `Papers.arxiv_2111_15426.genStrongSeq_eq_elasticNetSeq`: linear convergence at factor
  $\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, m\mu)$, $O(\log(1/\varepsilon))$
  iteration complexity, primal–dual iterate and residual limit $\to 0$, and exact agreement with
  `elasticNetSeq` when $R = \mathrm{elasticNetPenalty}\,\alpha\,\lambda$.

## Source correspondence

- `2_methodology.tex`, Section 3 (line 94): general strongly convex
  penalty extension of Eq. (6) and Eq. (10).
- Uses `4/m` Pinsker strong-convexity scaling (`elasticNetContractRho` with $\lambda_2 = m\mu$).
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section GeneralStrongPenalty

/-! ### 1. Objectives, saddle-point equivalence, continuity, and quadratic coercivity -/

/-- Regularized binary logistic regression objective for a general real penalty
$R : \mathbb{R}^n \to \mathbb{R}$:
$f(\theta) = \frac{1}{m}\sum_{i=1}^m \log(1 + \exp((A\theta)_i)) -
\frac{1}{m}\langle y, A\theta\rangle + R(\theta)$. -/
@[expose] noncomputable def genStrongObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) + R θ

lemma genStrongObjective_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    genStrongObjective m n A y R θ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) + R θ := rfl

private lemma inner_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ u (A.toEuclideanLin v) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin u) v := by
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin v) u =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ v (LinearMap.adjoint A.toEuclideanLin u) :=
    (LinearMap.adjoint_inner_right A.toEuclideanLin v u).symm
  rw [real_inner_comm, h2, hadj_eq, real_inner_comm]

/-- Saddle-point Lagrangian for a general real penalty $R : \mathbb{R}^n \to \mathbb{R}$:
$L(\theta, s) = -\frac{1}{m}\psi(s) - \frac{1}{m}\langle y - s, A\theta\rangle + R(\theta)$. -/
@[expose] noncomputable def genStrongLagrangian (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(m : ℝ)⁻¹ * psiFunReal m s -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) + R θ

lemma genStrongLagrangian_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    genStrongLagrangian m n A y R θ s =
      -(m : ℝ)⁻¹ * psiFunReal m s -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) + R θ :=
  rfl

/-- A pair `(θStar, sStar)` is a saddle point of `genStrongLagrangian` on
$\mathbb{R}^n \times [0, 1]^m$. -/
@[expose] def IsGenStrongSaddlePoint (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      genStrongLagrangian m n A y R θStar s ≤ genStrongLagrangian m n A y R θStar sStar) ∧
    (∀ θ : EuclideanSpace ℝ (Fin n),
      genStrongLagrangian m n A y R θStar sStar ≤ genStrongLagrangian m n A y R θ sStar)

lemma isGenStrongSaddlePoint_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsGenStrongSaddlePoint m n A y R θStar sStar ↔
      (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        genStrongLagrangian m n A y R θStar s ≤ genStrongLagrangian m n A y R θStar sStar) ∧
      (∀ θ : EuclideanSpace ℝ (Fin n),
        genStrongLagrangian m n A y R θStar sStar ≤ genStrongLagrangian m n A y R θ sStar) :=
  Iff.rfl

/-- Any $\mu$-strongly convex real function on a finite-dimensional Euclidean space ($\mu \ge 0$) is
automatically globally continuous. -/
lemma continuous_of_strongConvexOn {n : ℕ} {μ : ℝ} (_hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R) :
    Continuous R :=
  (hR.convexOn (fun _ ↦ by positivity)).locallyLipschitz.continuous

lemma continuous_genStrongObjective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R) :
    Continuous (genStrongObjective m n A y R) := by
  have hA : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  have heq : genStrongObjective m n A y R = fun θ ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) + R θ :=
    funext (genStrongObjective_def m n A y R)
  rw [heq]
  have hcoord : ∀ i : Fin m, Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      logisticLoss1D (A.toEuclideanLin θ i) := fun i ↦
    continuous_logisticLoss1D.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp hA))
  have hinner : Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
    continuous_const.inner hA
  have hR_cont : Continuous R := continuous_of_strongConvexOn hμ hR
  fun_prop

lemma strongConvexOn_genStrongObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : StrongConvexOn Set.univ μ R) :
    StrongConvexOn Set.univ μ (genStrongObjective m n A y R) := by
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
      ext θ; simp [ℓ, innerₗ_apply_apply]
    rw [hℓ]
    exact ℓ.convexOn convex_univ
  refine ⟨convex_univ, fun x hx y' hy' a b ha hb hab ↦ ?_⟩
  have h1 := hloss.2 hx hy' ha hb hab
  have h2 := hlin.2 hx hy' ha hb hab
  have h3 := hR.2 hx hy' ha hb hab
  simp only [smul_eq_mul, genStrongObjective_def] at h1 h2 h3 ⊢
  linarith

private lemma exists_affine_le_of_convexOn {n : ℕ} {R₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR₀ : ConvexOn ℝ Set.univ R₀) :
    ∃ (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ), ∀ θ, ℓ θ + c ≤ R₀ θ := by
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun θ ↦ (R₀ θ : EReal)
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2} := by
    have h := (TauCeti.convexOn_iff_convex_epigraph_ite
      (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (u := R₀)).mp hR₀
    simpa only [Set.mem_univ, ↓reduceIte] using h
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hR₀.locallyLipschitz.continuous).lowerSemicontinuous
  have ht : (((R₀ 0 - 1 : ℝ) : EReal)) < φ 0 := by
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc
    (fun θ ↦ EReal.coe_ne_bot (R₀ θ)) ht
  refine ⟨ℓ, c, fun θ ↦ ?_⟩
  have hθ := hle θ
  simp only [φ, EReal.coe_le_coe_iff] at hθ
  exact hθ

/-- Quadratic coercivity of `genStrongObjective` for any $\mu$-strongly convex penalty:
$\frac{\mu}{2}\|\theta\|_2^2 - K \|\theta\|_2 + c \le f(\theta)$ for some $K \ge 0$ and
$c \in \mathbb{R}$. -/
lemma genStrongObjective_ge_coercive {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R) :
    ∃ K c : ℝ, 0 ≤ K ∧
      ∀ θ : EuclideanSpace ℝ (Fin n), (μ / 2) * ‖θ‖ ^ 2 - K * ‖θ‖ + c ≤
        genStrongObjective m n A y R θ := by
  let R₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ R θ - μ / 2 * ‖θ‖ ^ 2
  have hR₀ : ConvexOn ℝ Set.univ R₀ := strongConvexOn_iff_convex.mp hR
  obtain ⟨ℓ, c, haff⟩ := exists_affine_le_of_convexOn hR₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let K : ℝ := ‖ℓ‖ + (m : ℝ)⁻¹ * l1Norm y * matOpNorm A
  have hK : 0 ≤ K := add_nonneg (norm_nonneg ℓ)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (l1Norm_nonneg y)) (matOpNorm_nonneg A))
  refine ⟨K, c, hK, fun θ ↦ ?_⟩
  have hlog_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun i _ ↦ (logisticLoss1D_pos _).le)
  have hlin_abs : |(m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)| ≤
      (m : ℝ)⁻¹ * l1Norm y * matOpNorm A * ‖θ‖ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left (inner_le_matOpNorm A y θ) (inv_nonneg.mpr hm_pos.le)
    linarith
  have hlin_ge : -((m : ℝ)⁻¹ * l1Norm y * matOpNorm A * ‖θ‖) ≤
      -((m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)) := by
    linarith [(abs_le.mp hlin_abs).2]
  have hℓ_abs : |ℓ θ| ≤ ‖ℓ‖ * ‖θ‖ := ℓ.le_opNorm θ
  have hR_ge : (μ / 2) * ‖θ‖ ^ 2 - ‖ℓ‖ * ‖θ‖ + c ≤ R θ := by
    have h1 := haff θ
    dsimp only [R₀] at h1
    linarith [(abs_le.mp hℓ_abs).1]
  rw [genStrongObjective_def]
  dsimp only [K]
  nlinarith

/-- **Unique global minimizer for general strongly convex logistic regression**
(`2_methodology.tex`, line 94): whenever $0 < m$, $\mu > 0$, and $R$ is $\mu$-strongly convex on
$\mathbb{R}^n$, `genStrongObjective m n A y R` admits a unique global minimizer $\theta^*$. -/
theorem existsUnique_isMinOn_genStrongObjective (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R) :
    ∃! θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (genStrongObjective m n A y R) Set.univ θStar := by
  let f := genStrongObjective m n A y R
  have hcont : Continuous f := continuous_genStrongObjective A y hμ.le hR
  obtain ⟨K, c, hK, hcoerc⟩ := genStrongObjective_ge_coercive hm A y hR
  let rad : ℝ := max 1 (2 * (K + |f 0 - c| + 1) / μ)
  have hrad_pos : 0 < rad := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rad).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hrad_pos.le⟩
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) rad).exists_isMinOn
      hball_ne hcont.continuousOn
  have hmin : IsMinOn f Set.univ θStar := by
    intro θ _
    by_cases hθ : ‖θ‖ ≤ rad
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    · push Not at hθ
      have hmin0 : f θStar ≤ f 0 := hmin_ball (Metric.mem_closedBall_self hrad_pos.le)
      have hrad_ge1 : 1 ≤ ‖θ‖ := (le_max_left 1 _).trans hθ.le
      have hrad_ge2 : 2 * (K + |f 0 - c| + 1) / μ ≤ ‖θ‖ := (le_max_right _ _).trans hθ.le
      have hμ_ge : K + |f 0 - c| + 1 ≤ (μ / 2) * ‖θ‖ := by
        rw [div_le_iff₀ hμ] at hrad_ge2
        linarith
      have hsq_ge : (K + |f 0 - c| + 1) * ‖θ‖ ≤ (μ / 2) * ‖θ‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hμ_ge (norm_nonneg θ)
        linarith
      have hdiff : |f 0 - c| + 1 ≤ (|f 0 - c| + 1) * ‖θ‖ := by
        nlinarith [abs_nonneg (f 0 - c)]
      have hK_eq : (|f 0 - c| + 1) * ‖θ‖ = (K + |f 0 - c| + 1) * ‖θ‖ - K * ‖θ‖ := by ring
      have hfθ : (μ / 2) * ‖θ‖ ^ 2 - K * ‖θ‖ + c ≤ f θ := hcoerc θ
      change f θStar ≤ f θ
      linarith [le_abs_self (f 0 - c)]
  refine ⟨θStar, hmin, fun θ' hmin' ↦ ?_⟩
  have hsc := strongConvexOn_genStrongObjective m n A y hR
  exact (hsc.strictConvexOn hμ).eq_of_isMinOn hmin' hmin (Set.mem_univ θ') (Set.mem_univ θStar)

/-- Primal objective recovery from `genStrongLagrangian`:
$\sup_{s \in [0, 1]^m} L(\theta, s) = f(\theta)$. -/
theorem sSup_genStrongLagrangian_eq_genStrongObjective {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun s : EuclideanSpace ℝ (Fin m) ↦ genStrongLagrangian m n A y R θ s) ''
        {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) =
      genStrongObjective m n A y R θ := by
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
  let c : ℝ := -(m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) + R θ
  have himg : ((fun s : EuclideanSpace ℝ (Fin m) ↦ genStrongLagrangian m n A y R θ s) ''
      {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) =
      (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) '' S₀ := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨@inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θ) - psiFunReal m s,
        ⟨s, hs, rfl⟩, ?_⟩
      rw [genStrongLagrangian_def, inner_sub_left]
      dsimp only [c]; ring
    · rintro ⟨r, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [genStrongLagrangian_def, inner_sub_left]
      dsimp only [c]; ring
  have hmono : Monotone (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) :=
    fun a b hab ↦ add_le_add_left (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hm_pos.le)) c
  have hcont : Continuous (fun r : ℝ ↦ (m : ℝ)⁻¹ * r + c) := by fun_prop
  rw [himg, (hmono.map_csSup_of_continuousAt hcont.continuousAt hS₀_ne hS₀_bdd).symm,
    ← sum_logisticLoss_eq_sSup A θ, genStrongObjective_def]
  dsimp only [c]; ring

private lemma isMaxOn_genStrong_dual_iff_sigmoid {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {sStar : EuclideanSpace ℝ (Fin m)} (hsStar : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      genStrongLagrangian m n A y R θStar s ≤ genStrongLagrangian m n A y R θStar sStar) ↔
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
    simp only [genStrongLagrangian_def, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply,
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
      rw [← hcomm1, ← hcomm2]; linarith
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
      dsimp only [u_i]; linarith
    have hfy : sStar i * u_i - binaryNegEntropy1D (sStar i) ≤ logisticLoss1D u_i := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) u_i (sStar i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hsStar i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial] at h
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
      linarith
    have hsig_val : sig_i * u_i - binaryNegEntropy1D sig_i = logisticLoss1D u_i := by
      dsimp only [sig_i]; linarith [binaryNegEntropy1D_sigmoid_sub u_i]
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
    have hmin_s :
        IsMinOn (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) (Set.Icc 0 1) (sStar i) :=
      fun t ht ↦ by
        change binaryNegEntropy1D (sStar i) - u_i * sStar i ≤ _; rw [h_eq_min]; exact hmin_sig ht
    have hstrict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) :=
      strictConvexOn_binaryNegEntropy1D.sub_concaveOn
        ((LinearMap.mul ℝ ℝ u_i).concaveOn (convex_Icc 0 1))
    exact hstrict.eq_of_isMinOn hmin_s hmin_sig (hsStar i) hsig_mem
  · intro hsig s hs
    have hsub : ∀ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i ≤
        binaryNegEntropy1D (s i) - binaryNegEntropy1D (sStar i) := fun i ↦ by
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
    rw [genStrongLagrangian_def, genStrongLagrangian_def]
    have hdiff_in :
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θStar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θStar) =
        ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i := by
      rw [← inner_sub_left, show (y - sStar) - (y - s) = s - sStar by abel, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    nlinarith

/-- **First-order optimality conditions for `genStrongLagrangian`**:
for $0 < m$ and any $R : \mathbb{R}^n \to \mathbb{R}$, `(θStar, sStar)` is a saddle point iff
$\frac{1}{m} A^T (y - s^*) \in \partial R(\theta^*)$ and
$s_i^* = (1 + \exp(-(A\theta^*)_i))^{-1}$ for every $i \in \{1,\dots,m\}$. -/
theorem isGenStrongSaddlePoint_iff_optCond {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsGenStrongSaddlePoint m n A y R θStar sStar ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun θ ↦ (R θ : EReal)) θStar) ∧
      (∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θStar i)) := by
  have hprimal_iff : (∀ θ : EuclideanSpace ℝ (Fin n),
        genStrongLagrangian m n A y R θStar sStar ≤ genStrongLagrangian m n A y R θ sStar) ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun θ ↦ (R θ : EReal)) θStar) := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    refine forall_congr' fun θ ↦ ?_
    have hcomm :
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θStar)
            ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar)) =
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))
            (θ - θStar) :=
      real_inner_comm _ _
    rw [genStrongLagrangian_def, genStrongLagrangian_def, innerₗ_apply_apply, hcomm,
      real_inner_smul_left, inner_sub_right, inner_toEuclideanLin A _ θ,
      inner_toEuclideanLin A _ θStar]
    constructor <;> intro h <;> linarith
  rw [isGenStrongSaddlePoint_def]
  constructor
  · rintro ⟨hs_mem, hdual, hprimal⟩
    exact ⟨hprimal_iff.mp hprimal,
      (isMaxOn_genStrong_dual_iff_sigmoid hm A y R θStar hs_mem).mp hdual⟩
  · rintro ⟨hopt, hsig⟩
    have hs_mem : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rw [hsig i]; exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    exact ⟨hs_mem, (isMaxOn_genStrong_dual_iff_sigmoid hm A y R θStar hs_mem).mpr hsig,
      hprimal_iff.mpr hopt⟩

/-- Saddle point from any global primal minimizer of `genStrongObjective` when $R$ is convex. -/
theorem isGenStrongSaddlePoint_of_isMinOn_genStrongObjective {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {θStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (genStrongObjective m n A y R) Set.univ θStar) :
    IsGenStrongSaddlePoint m n A y R θStar
      (WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))) := by
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  refine (isGenStrongSaddlePoint_iff_optCond hm A y R θStar sStar).mpr ⟨?_, fun _ ↦ rfl⟩
  have hadj := inner_toEuclideanLin A
  let gFun : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin z i) -
      (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z)
  let gGrad : EuclideanSpace ℝ (Fin n) := -((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))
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
              A.toEuclideanLin.toContinuousLinearMap)) θStar := fun i ↦ by
      have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin z i)
          ((EuclideanSpace.proj (ι := Fin m) i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
            A.toEuclideanLin.toContinuousLinearMap) θStar :=
        ((EuclideanSpace.proj (ι := Fin m) i :
          StrongDual ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt).comp θStar hA_fderiv
      simpa only [Function.comp_def] using
        (hasDerivAt_logisticLoss1D (A.toEuclideanLin θStar i)).comp_hasFDerivAt θStar hproj
    have hsum := (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).const_mul (m : ℝ)⁻¹
    have hlin : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))
        ((m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap)) θStar :=
      ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.const_mul (m : ℝ)⁻¹
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg_eq : gFun = ((fun z ↦ (m : ℝ)⁻¹ * (∑ i : Fin m,
          fun w ↦ logisticLoss1D (A.toEuclideanLin w i)) z) -
        (fun z ↦ (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))) := by
      ext z; simp [gFun]
    rw [hg_eq]
    have hcomb := hsum.sub hlin
    have heq_grad :
        (m : ℝ)⁻¹ • ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) •
            ((EuclideanSpace.proj (ι := Fin m) i :
              StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
              A.toEuclideanLin.toContinuousLinearMap) -
          (m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gGrad := by
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        EuclideanSpace.coe_proj, innerSL_apply_apply, smul_eq_mul, gGrad, inner_neg_left,
        real_inner_smul_left, ← hadj]
      have hs_inner : ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) * A.toEuclideanLin v i =
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar (A.toEuclideanLin v) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [sStar, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hs_inner, inner_sub_left]
      ring
    rwa [← heq_grad]
  refine (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin n))) R).mpr
    fun θ ↦ ?_
  have hobj : ∀ z : EuclideanSpace ℝ (Fin n), genStrongObjective m n A y R z = gFun z + R z :=
    fun z ↦ genStrongObjective_def m n A y R z
  have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t + (R θ - R θStar) ≥ 0 := by
    intro t ht0 ht1
    set θt : EuclideanSpace ℝ (Fin n) := (1 - t) • θStar + t • θ
    have hθt : θt = θStar + t • (θ - θStar) := by dsimp [θt]; module
    have hmin_t : genStrongObjective m n A y R θStar ≤ genStrongObjective m n A y R θt :=
      hmin (Set.mem_univ θt)
    rw [hobj θStar, hobj θt] at hmin_t
    have hconv_R := hR.2 (Set.mem_univ θStar) (Set.mem_univ θ) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_R
    have hdiff : 0 ≤ (gFun (θStar + t • (θ - θStar)) - gFun θStar) + t * (R θ - R θStar) := by
      rw [← hθt]; linarith
    simpa [add_div, mul_div_cancel_left₀ _ ht0.ne'] using div_nonneg hdiff ht0.le
  have hline : HasDerivAt (fun t : ℝ ↦ gFun (θStar + t • (θ - θStar)))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ θStar + t • (θ - θStar)) (θ - θStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (θ - θStar)).const_add θStar
    have hc := (by simpa only [zero_smul, add_zero] using hg_deriv.hasFDerivAt :
      HasFDerivAt gFun (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gGrad)
        (θStar + (0 : ℝ) • (θ - θStar))).comp_hasDerivAt 0 haff
    change HasDerivAt (gFun ∘ fun t : ℝ ↦ θStar + t • (θ - θStar))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
  have hlim : Tendsto (fun t : ℝ ↦
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t + (R θ - R θStar))
      (𝓝[>] 0)
      (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar) + (R θ - R θStar))) := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
    have hsl' : Tendsto (fun t : ℝ ↦ (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t)
        (𝓝[>] 0) (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar))) :=
      hsl.congr (fun t ↦ by simp [slope, sub_zero, smul_eq_mul, div_eq_inv_mul])
    exact hsl'.add_const _
  have hge := ge_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hdir t ht.1 ht.2.le)
  simp only [innerₗ_apply_apply, gGrad, inner_neg_left] at hge ⊢
  rw [real_inner_comm]; linarith

/-- Global primal minimizer recovery from any saddle point of `genStrongLagrangian`. -/
theorem isMinOn_genStrongObjective_of_isGenStrongSaddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → ℝ)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar) :
    IsMinOn (genStrongObjective m n A y R) Set.univ θStar := by
  intro θ _
  change genStrongObjective m n A y R θStar ≤ genStrongObjective m n A y R θ
  rw [← sSup_genStrongLagrangian_eq_genStrongObjective hm A y R θStar,
    ← sSup_genStrongLagrangian_eq_genStrongObjective hm A y R θ]
  have hsup1 : sSup ((fun s ↦ genStrongLagrangian m n A y R θStar s) ''
      {s | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) = genStrongLagrangian m n A y R θStar sStar := by
    refine le_antisymm (csSup_le ⟨_, sStar, hsp.1, rfl⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸ hsp.2.1 s hs) ?_
    exact le_csSup ⟨genStrongLagrangian m n A y R θStar sStar,
      fun _ ⟨s, hs, h⟩ ↦ h ▸ hsp.2.1 s hs⟩ ⟨sStar, hsp.1, rfl⟩
  have hle_θ : genStrongLagrangian m n A y R θStar sStar ≤
      genStrongLagrangian m n A y R θ sStar := hsp.2.2 θ
  have hsup2 : genStrongLagrangian m n A y R θ sStar ≤
      sSup ((fun s ↦ genStrongLagrangian m n A y R θ s) ''
        {s | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1}) := by
    refine le_csSup ?_ ⟨sStar, hsp.1, rfl⟩
    refine ⟨genStrongObjective m n A y R θ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ ((∑ i : Fin m, logisticLoss1D (z i) : ℝ) : EReal)) (A.toEuclideanLin θ) s
    rw [fenchelConjugate_sum_logisticLoss, psiFun_of_mem_Icc hs, innerₗ_apply_apply,
      real_inner_comm] at hle
    simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have hle_obj : genStrongLagrangian m n A y R θ s ≤ genStrongObjective m n A y R θ := by
      rw [genStrongLagrangian_def, genStrongObjective_def, inner_sub_left]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
      nlinarith
    exact hle_obj.trans (by linarith)
  linarith [hsup1, hle_θ, hsup2]

/-- **Existence and uniqueness of the saddle point** for logistic regression with any
$\mu$-strongly convex penalty $R$ ($\mu > 0$). -/
theorem existsUnique_isGenStrongSaddlePoint (m n : ℕ) (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R) :
    ∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      IsGenStrongSaddlePoint m n A y R p.1 p.2 := by
  obtain ⟨θStar, hmin, huniq⟩ := existsUnique_isMinOn_genStrongObjective m n hm A y hμ hR
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  refine ⟨(θStar, sStar),
    isGenStrongSaddlePoint_of_isMinOn_genStrongObjective hm A y
      (hR.convexOn (fun _ ↦ by positivity)) hmin, ?_⟩
  rintro ⟨θ', s'⟩ hsp'
  have hsp'_cond := (isGenStrongSaddlePoint_iff_optCond hm A y R θ' s').mp hsp'
  have hmin' : IsMinOn (genStrongObjective m n A y R) Set.univ θ' :=
    isMinOn_genStrongObjective_of_isGenStrongSaddlePoint hm A y R hsp'
  have hθ_eq : θ' = θStar := huniq θ' hmin'
  subst hθ_eq
  ext1
  · rfl
  · ext i; exact hsp'_cond.2 i

/-! ### 2. Proximal update via `TauCeti.proximalMap` and strong variational inequality -/

/-- Primal proximal minimization objective for general real penalty $R$:
$\theta \mapsto m R(\theta) + \langle s_{\mathrm{next}} - y, A\theta\rangle +
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2$. -/
@[expose] noncomputable def genStrongPrimalProxObj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ) * R θ +
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
    (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2

lemma genStrongPrimalProxObj_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    genStrongPrimalProxObj m n A y R τ θPrev sNext θ =
      (m : ℝ) * R θ +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 := rfl

/-- Primal proximal update for general penalty $R$:
$\theta^{(k+1)} = \mathrm{prox}_{\tau (m R)}(\theta^{(k)} - \tau A^T(s^{(k+1)} - y))$. -/
@[expose] noncomputable def genStrongPrimalNext (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap (fun θ : EuclideanSpace ℝ (Fin n) ↦ (((m : ℝ) * R θ : ℝ) : EReal))
    (Real.toNNReal τ) (explicitPrimalPreThresh m n A y τ θPrev sNext)

lemma genStrongPrimalNext_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    genStrongPrimalNext m n A y R τ θPrev sNext =
      TauCeti.proximalMap (fun θ : EuclideanSpace ℝ (Fin n) ↦ (((m : ℝ) * R θ : ℝ) : EReal))
        (Real.toNNReal τ) (explicitPrimalPreThresh m n A y τ θPrev sNext) := rfl

private lemma convex_epigraph_m_mul {n : ℕ} (m : ℕ) {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : ConvexOn ℝ Set.univ R) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      (((m : ℝ) * R p.1 : ℝ) : EReal) ≤ p.2} := by
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (u := fun θ ↦ (m : ℝ) * R θ)).mp (hR.smul (Nat.cast_nonneg m))
  simpa only [Set.mem_univ, ↓reduceIte] using h

private lemma lowerSemicontinuous_m_mul {n : ℕ} (m : ℕ) {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : Continuous R) :
    LowerSemicontinuous (fun θ : EuclideanSpace ℝ (Fin n) ↦ (((m : ℝ) * R θ : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul hR)).lowerSemicontinuous

private lemma genStrongPrimalProxObj_eq_prox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
    genStrongPrimalProxObj m n A y R τ θPrev sNext θ =
      (m : ℝ) * R θ + ‖θHat - θ‖ ^ 2 / (2 * τ) +
        (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θPrev) -
          (τ / 2) * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2) := by
  intro θHat
  have hadj : ∀ v : EuclideanSpace ℝ (Fin n),
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin v) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) v :=
    fun v ↦ inner_toEuclideanLin A (sNext - y) v
  have hhat : θHat - θ = (θPrev - θ) - τ • Aᵀ.toEuclideanLin (sNext - y) := by
    dsimp only [θHat]; rw [explicitPrimalPreThresh_def]; abel
  have hsq : ‖θHat - θ‖ ^ 2 =
      ‖θ - θPrev‖ ^ 2 +
        2 * τ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) (θ - θPrev) +
        τ ^ 2 * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2 := by
    rw [hhat, norm_sub_sq_real, norm_sub_rev θPrev θ, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow,
      real_inner_smul_right, ← neg_sub θ θPrev, inner_neg_left, real_inner_comm]
    ring
  rw [genStrongPrimalProxObj_def, hsq, inner_sub_right, ← hadj θ, ← hadj θPrev]
  field_simp [hτ.ne']
  ring

/-- **Primal proximal optimality characterization for general convex real penalties**:
for $\tau > 0$ and convex $R$, `genStrongPrimalNext m n A y R τ θPrev sNext` is the unique
global minimizer of `genStrongPrimalProxObj m n A y R τ θPrev sNext`. -/
theorem isMinOn_genStrongPrimalProxObj_iff_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : ConvexOn ℝ Set.univ R) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (genStrongPrimalProxObj m n A y R τ θPrev sNext) Set.univ θNext ↔
      θNext = genStrongPrimalNext m n A y R τ θPrev sNext := by
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun θ ↦ (((m : ℝ) * R θ : ℝ) : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2} :=
    convex_epigraph_m_mul m hR
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_m_mul m hR.locallyLipschitz.continuous
  let τnn : ℝ≥0 := Real.toNNReal τ
  have hτnn : 0 < τnn := Real.toNNReal_pos.mpr hτ
  have hτ_eq : (τnn : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  have hiff_res :
      IsMinOn (genStrongPrimalProxObj m n A y R τ θPrev sNext) Set.univ θNext ↔
        θNext ∈ TauCeti.moreauYosidaResolvent φ τnn θHat := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun θ ↦ ?_
    have h1 := genStrongPrimalProxObj_eq_prox A y R hτ θPrev sNext θNext
    have h2 := genStrongPrimalProxObj_eq_prox A y R hτ θPrev sNext θ
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτnn,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτnn, dist_eq_norm, dist_eq_norm, hτ_eq]
    dsimp only [φ, θHat] at h1 h2 ⊢
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  rw [hiff_res, genStrongPrimalNext_def]
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτnn).symm

/-- **Strong-convexity primal step inequality** for general $\mu$-strongly convex penalty $R$:
with $\lambda_2 = m \mu$,
$m R(\theta^{(k+1)}) + \langle s^{(k+1)} - y, A(\theta^{(k+1)} - \theta)\rangle +
\frac{1 + m\mu\tau}{2\tau}\|\theta - \theta^{(k+1)}\|_2^2 -
\frac{1}{2\tau}\|\theta - \theta^{(k)}\|_2^2 +
\frac{1}{2\tau}\|\theta^{(k+1)} - \theta^{(k)}\|_2^2 \le m R(\theta)$. -/
theorem genStrongPrimalStep_variational {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {τ : ℝ} (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    let θNext := genStrongPrimalNext m n A y R τ θPrev sNext
    (m : ℝ) * R θNext +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) +
        ((1 + (m : ℝ) * μ * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 -
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
        (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 ≤
      (m : ℝ) * R θ := by
  intro θNext
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (((m : ℝ) * R z : ℝ) : EReal)
  have hR_conv := hR.convexOn (fun _ ↦ by positivity)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ p.1 ≤ p.2} :=
    convex_epigraph_m_mul m hR_conv
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_m_mul m (continuous_of_strongConvexOn hμ hR)
  let τnn : ℝ≥0 := Real.toNNReal τ
  have hτnn : 0 < τnn := Real.toNNReal_pos.mpr hτ
  have hτ_eq : (τnn : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτnn θHat
  change (τnn : ℝ)⁻¹ • (θHat - θNext) ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ θNext at hmem
  rw [TauCeti.mem_subdifferential_coe_iff] at hmem
  have hsub_strong :
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) +
        ((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2 ≤ (m : ℝ) * R θ - (m : ℝ) * R θNext := by
    have hsc_dir : ∀ t : ℝ, 0 < t → t ≤ 1 →
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) +
          (1 - t) * (((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2) ≤
          (m : ℝ) * R θ - (m : ℝ) * R θNext := by
      intro t ht0 ht1
      set z : EuclideanSpace ℝ (Fin n) := (1 - t) • θNext + t • θ
      have hz_sub : z - θNext = t • (θ - θNext) := by dsimp only [z]; module
      have hz_mem := hmem z
      simp only [innerₗ_apply_apply, hz_sub, inner_smul_left, hτ_eq] at hz_mem
      have hsc_R := hR.2 (Set.mem_univ θNext) (Set.mem_univ θ) (sub_nonneg.mpr ht1) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul, norm_sub_rev θNext θ] at hsc_R
      have hmul_m := mul_le_mul_of_nonneg_left hsc_R (Nat.cast_nonneg m)
      have hmul_t : t * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext)
            (τ⁻¹ • (θHat - θNext)) +
            (1 - t) * (((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2)) ≤
          t * ((m : ℝ) * R θ - (m : ℝ) * R θNext) := by
        simp only [conj_trivial] at hz_mem; linarith
      exact le_of_mul_le_mul_left hmul_t ht0
    have hlim : Tendsto (fun t : ℝ ↦
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) +
          (1 - t) * (((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) +
          (1 - 0) * (((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hle := le_of_tendsto hlim
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hsc_dir t ht.1 ht.2.le)
    simpa only [sub_zero, one_mul] using hle
  have hadj := inner_toEuclideanLin A (sNext - y) (θNext - θ)
  have hinner_hat :
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) =
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (θPrev - θNext) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) := by
    have hhat : θHat - θNext = (θPrev - θNext) - τ • Aᵀ.toEuclideanLin (sNext - y) := by
      dsimp only [θHat]; rw [explicitPrimalPreThresh_def]; abel
    rw [real_inner_smul_right, hhat, inner_sub_right, real_inner_smul_right, hadj]
    have hneg : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) (θNext - θ) =
        -@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (Aᵀ.toEuclideanLin (sNext - y)) := by
      rw [real_inner_comm, ← neg_sub θ θNext, inner_neg_left]
    rw [hneg]
    field_simp [hτ.ne']
    ring
  have hnorm_id :
      τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (θPrev - θNext) =
        (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 - (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
          (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 := by
    have hsq := norm_sub_sq_real (θ - θNext) (θPrev - θNext)
    have hdiff : (θ - θNext) - (θPrev - θNext) = θ - θPrev := by abel
    rw [hdiff, norm_sub_rev θPrev θNext] at hsq
    field_simp [hτ.ne']
    linarith
  have hcomb : ((1 + (m : ℝ) * μ * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 =
      (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 + ((m : ℝ) * μ / 2) * ‖θ - θNext‖ ^ 2 := by
    field_simp [hτ.ne']
  rw [hcomb]
  linarith [hsub_strong, hinner_hat, hnorm_id]

/-! ### 3. General strongly convex nonlinear PDHG sequence and linear convergence -/

/-- One step of the general strongly convex nonlinear PDHG algorithm (`2_methodology.tex`, line 94)
replacing soft thresholding with `genStrongPrimalNext`. -/
@[expose] noncomputable def genStrongStep (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (st : PDHGState m n) : PDHGState m n :=
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  let sNext := explicitDualNext m n A σ st.sCurr θBar
  let θNext := genStrongPrimalNext m n A y R τ st.θCurr sNext
  ⟨st.θCurr, θNext, sNext⟩

@[simp, grind =]
lemma genStrongStep_θPrev (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (genStrongStep m n A y R ρ σ τ st).θPrev = st.θCurr := rfl

@[simp, grind =]
lemma genStrongStep_sCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (genStrongStep m n A y R ρ σ τ st).sCurr =
      explicitDualNext m n A σ st.sCurr (st.θCurr + ρ • (st.θCurr - st.θPrev)) := rfl

@[simp, grind =]
lemma genStrongStep_θCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (genStrongStep m n A y R ρ σ τ st).θCurr =
      genStrongPrimalNext m n A y R τ st.θCurr
        (genStrongStep m n A y R ρ σ τ st).sCurr := rfl

/-- Constant-stepsize general strongly convex PDHG sequence starting from
$\theta^{(-1)} = \theta^{(0)}$ and $s^{(0)}$. -/
@[expose] noncomputable def genStrongSeq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 => genStrongStep m n A y R ρ σ τ (genStrongSeq m n A y R ρ σ τ θ0 s0 k)

@[simp, grind =]
lemma genStrongSeq_zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    genStrongSeq m n A y R ρ σ τ θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma genStrongSeq_succ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genStrongSeq m n A y R ρ σ τ θ0 s0 (k + 1) =
      genStrongStep m n A y R ρ σ τ (genStrongSeq m n A y R ρ σ τ θ0 s0 k) := rfl

lemma genStrongSeq_sCurr_mem_Ioo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → ℝ) (ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ i : Fin m, (genStrongSeq m n A y R ρ σ τ θ0 s0 k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := by
  cases k with
  | zero => exact hs0
  | succ k' => exact explicitDualNext_mem_Ioo m n A σ _ _

/-- One-step saddle-gap inequality for `genStrongStep`. -/
theorem oneStep_genStrong_saddle_gap_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {ρ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    let stNext := genStrongStep m n A y R ρ σ τ st
    let lam2 := (m : ℝ) * μ
    (m : ℝ) * (genStrongLagrangian m n A y R stNext.θCurr s -
        genStrongLagrangian m n A y R θ stNext.sCurr) +
        ((1 + lam2 * τ) / (2 * τ)) * ‖θ - stNext.θCurr‖ ^ 2 +
        ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr ≤
      (2 * τ)⁻¹ * ‖θ - st.θCurr‖ ^ 2 +
        σ⁻¹ * klBregmanDivReal m s st.sCurr -
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
  intro stNext lam2
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  have hsNext_eq : stNext.sCurr = explicitDualNext m n A σ st.sCurr θBar := rfl
  have hθNext_eq : stNext.θCurr = genStrongPrimalNext m n A y R τ st.θCurr stNext.sCurr := rfl
  have hdual := dualStep_variational_eq A hσ hsCurr θBar hs
  rw [← hsNext_eq] at hdual
  have hinv : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ.ne'
  have hdual' : psiFunReal m stNext.sCurr - psiFunReal m s +
      ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
      σ⁻¹ * klBregmanDivReal m s st.sCurr +
      σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
    calc psiFunReal m stNext.sCurr - psiFunReal m s +
          ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
          σ⁻¹ * klBregmanDivReal m s st.sCurr + σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr
        = σ⁻¹ * (σ * (psiFunReal m stNext.sCurr - psiFunReal m s) +
            (1 + σ) * klBregmanDivReal m s stNext.sCurr -
            klBregmanDivReal m s st.sCurr + klBregmanDivReal m stNext.sCurr st.sCurr) := by
          field_simp [hσ.ne']
      _ = σ⁻¹ * (σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
            (stNext.sCurr - s) (A.toEuclideanLin θBar)) := by rw [hdual]
      _ = @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
          rw [← mul_assoc, hinv, one_mul]
  have hprimal := genStrongPrimalStep_variational A y hμ hR hτ st.θCurr stNext.sCurr θ
  rw [← hθNext_eq] at hprimal
  dsimp only at hprimal
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hgap_alg :
      (m : ℝ) * (genStrongLagrangian m n A y R stNext.θCurr s -
          genStrongLagrangian m n A y R θ stNext.sCurr) =
        (psiFunReal m stNext.sCurr - psiFunReal m s) + ((m : ℝ) * R stNext.θCurr - (m : ℝ) * R θ) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) := by
    rw [genStrongLagrangian_def, genStrongLagrangian_def]
    have h_in1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin stNext.θCurr) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) := by
      simp only [inner_sub_left, map_sub, inner_sub_right]; ring
    calc (m : ℝ) * ((-(m : ℝ)⁻¹ * psiFunReal m s - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) +
              R stNext.θCurr) - (-(m : ℝ)⁻¹ * psiFunReal m stNext.sCurr - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) + R θ))
        = ((m : ℝ) * (m : ℝ)⁻¹) * ((psiFunReal m stNext.sCurr - psiFunReal m s) -
            (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ))) +
            ((m : ℝ) * R stNext.θCurr - (m : ℝ) * R θ) := by ring
      _ = _ := by rw [hm_inv, one_mul, h_in1]; ring
  have h_in_diff :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
    have hvec : θBar - stNext.θCurr =
        -(stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev)) := by dsimp only [θBar]; abel
    rw [← inner_sub_right, ← map_sub, hvec, map_neg, inner_neg_right]
  dsimp only [lam2]
  linarith [hdual', hprimal, hgap_alg, h_in_diff]

private theorem genStrong_oneStep_lyapunov {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * μ * ρ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam2 := (m : ℝ) * μ
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let stNext := genStrongStep m n A y R ρ σ τ st
    elasticNetLyapunov m n A ρ τ σ θStar sStar stNext ≤
      ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar st := by
  intro lam2 σ τ stNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos hm_pos hμ
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have h1 := oneStep_genStrong_saddle_gap_le hm A y hμ.le hR (ρ := ρ) hσ hτ st hsCurr
    θStar hsp.1
  dsimp only at h1
  have hsaddle_nn :
      0 ≤ (m : ℝ) * (genStrongLagrangian m n A y R stNext.θCurr sStar -
        genStrongLagrangian m n A y R θStar stNext.sCurr) := by
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    exact mul_nonneg hm_pos.le
      (sub_nonneg.mpr ((hsp.2.1 stNext.sCurr hsNext_cc).trans (hsp.2.2 stNext.θCurr)))
  have hco_1 : (1 + lam2 * τ) / (2 * τ) = ρ⁻¹ * (2 * τ)⁻¹ := by
    dsimp only [τ]; field_simp [hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']; ring
  have hco_2 : (1 + σ) / σ = ρ⁻¹ * σ⁻¹ := by
    dsimp only [σ]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']; ring
  have hinner_split :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) -
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    have hsplit : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
      rw [← inner_add_left]; congr 1; abel
    rw [hsplit]; ring
  have hkl_pinsker :
      (2 / (m : ℝ)) * l1Norm (stNext.sCurr - st.sCurr) ^ 2 ≤
        klBregmanDivReal m stNext.sCurr st.sCurr := by
    have hsNext_cc : ∀ i : Fin m, stNext.sCurr i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      Set.Ioo_subset_Icc_self (explicitDualNext_mem_Ioo m n A σ st.sCurr _ i)
    have hfin : klBregmanDiv m stNext.sCurr st.sCurr ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsNext_cc hsCurr
    exact two_div_m_mul_l1Norm_sq_le_klBregmanDivReal hm hsNext_cc
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i)) hfin
  have hcross_kl :
      ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 := by
    have habs := inner_le_matOpNorm A (stNext.sCurr - st.sCurr) (st.θCurr - st.θPrev)
    have hle1 : ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
          (A.toEuclideanLin (st.θCurr - st.θPrev)) ≤
        ρ * matOpNorm A * l1Norm (stNext.sCurr - st.sCurr) * ‖st.θCurr - st.θPrev‖ := by
      have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hρ0.le
      linarith
    have hprod_step : ρ * matOpNorm A ^ 2 ≤ (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) := by
      have heq_rhs : (8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹) =
          (4 * lam2 * ρ ^ 2) / ((m : ℝ) * (1 - ρ) ^ 2) := by
        dsimp only [σ, τ]
        field_simp [hm_pos.ne', hρ0.ne', hlam2.ne', (sub_pos.mpr hρ1).ne']
        ring
      rw [heq_rhs, le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos (sub_pos.mpr hρ1)))]
      have hmul_ρ := mul_le_mul_of_nonneg_right hstep hρ0.le
      have hlhs : ρ * matOpNorm A ^ 2 * ((m : ℝ) * (1 - ρ) ^ 2) =
          4 * ((1 - ρ) ^ 2 * ((m : ℝ) / 4 * matOpNorm A ^ 2) * ρ) := by ring
      nlinarith [hlhs, hmul_ρ]
    have hcoef : (ρ * matOpNorm A) ^ 2 ≤ 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by
      calc (ρ * matOpNorm A) ^ 2 = ρ * (ρ * matOpNorm A ^ 2) := by ring
        _ ≤ ρ * ((8 / (m : ℝ)) * (σ⁻¹ * (2 * τ)⁻¹)) := mul_le_mul_of_nonneg_left hprod_step hρ0.le
        _ = 4 * (σ⁻¹ * (2 / (m : ℝ))) * (ρ * (2 * τ)⁻¹) := by ring
    have hyoung := young_mul_le_of_sq_le (by positivity : 0 < σ⁻¹ * (2 / (m : ℝ))) hcoef
      (u := l1Norm (stNext.sCurr - st.sCurr)) (v := ‖st.θCurr - st.θPrev‖)
    have hmul := mul_le_mul_of_nonneg_left hkl_pinsker (inv_nonneg.mpr hσ.le)
    linarith [hle1]
  have hmain :
      ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr)) ≤
        elasticNetEnergy m n τ σ θStar sStar st +
          ρ * (2 * τ)⁻¹ * ‖st.θCurr - st.θPrev‖ ^ 2 +
          ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
            (A.toEuclideanLin (st.θCurr - st.θPrev)) := by
    rw [elasticNetEnergy_def, elasticNetEnergy_def, mul_add]
    rw [hco_1, hco_2, hinner_split] at h1
    change (m : ℝ) * (genStrongLagrangian m n A y R stNext.θCurr sStar -
          genStrongLagrangian m n A y R θStar stNext.sCurr) +
          ρ⁻¹ * (2 * τ)⁻¹ * ‖θStar - stNext.θCurr‖ ^ 2 +
          ρ⁻¹ * σ⁻¹ * klBregmanDivReal m sStar stNext.sCurr ≤
        (2 * τ)⁻¹ * ‖θStar - st.θCurr‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar st.sCurr -
          (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
          σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
          (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (st.sCurr - sStar)
              (A.toEuclideanLin (st.θCurr - st.θPrev)) -
            ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - st.sCurr)
              (A.toEuclideanLin (st.θCurr - st.θPrev))) at h1
    rw [mul_assoc ρ⁻¹ (2 * τ)⁻¹, mul_assoc ρ⁻¹ σ⁻¹,
      add_assoc ((m : ℝ) * (genStrongLagrangian m n A y R stNext.θCurr sStar -
        genStrongLagrangian m n A y R θStar stNext.sCurr))] at h1
    linarith [hsaddle_nn, h1, hcross_kl]
  have hmul_ρ := mul_le_mul_of_nonneg_left hmain hρ0.le
  have hρ_inv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  rw [elasticNetLyapunov_def, elasticNetLyapunov_def]
  have heq_lhs : elasticNetEnergy m n τ σ θStar sStar stNext +
        ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
            (A.toEuclideanLin (stNext.θCurr - st.θCurr))) =
      ρ * (ρ⁻¹ * elasticNetEnergy m n τ σ θStar sStar stNext +
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by
    calc _ = (ρ * ρ⁻¹) * elasticNetEnergy m n τ σ θStar sStar stNext +
          ρ * ((2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - sStar)
              (A.toEuclideanLin (stNext.θCurr - st.θCurr))) := by rw [hρ_inv, one_mul]
      _ = _ := by ring
  rw [show stNext.θPrev = st.θCurr from rfl, heq_lhs]
  exact hmul_ρ.trans_eq (by ring)

/-- **Linear convergence theorem for general strongly convex penalties**
(`2_methodology.tex`, line 94):
$\frac{1}{2} \|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \left(\frac{1}{2} \|\theta^* -
\theta^{(0)}\|_2^2 + \frac{1}{m \mu} D_H(s^*, s^{(0)})\right)$. -/
theorem genStrong_linear_convergence {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {μ ρ : ℝ} (hμ : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar)
    (hstep : (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) ≤ (m : ℝ) * μ * ρ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam2 := (m : ℝ) * μ
    let σ := (1 - ρ) / ρ
    let τ := (1 - ρ) / (lam2 * ρ)
    let seq := genStrongSeq m n A y R ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam2 σ τ seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < lam2 := mul_pos hm_pos hμ
  have hσ : 0 < σ := div_pos (sub_pos.mpr hρ1) hρ0
  have hτ : 0 < τ := div_pos (sub_pos.mpr hρ1) (mul_pos hlam2 hρ0)
  have hV_ind : ∀ j : ℕ,
      elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) ≤
        ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by
    intro j
    induction j with
    | zero => simp [seq, genStrongSeq_zero]
    | succ j ih =>
      have hstep_j := genStrong_oneStep_lyapunov hm A y hμ hρ0 hρ1 hR hsp hstep (seq j)
        (genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 j)
      have hmul := mul_le_mul_of_nonneg_left ih hρ0.le
      calc
        elasticNetLyapunov m n A ρ τ σ θStar sStar (seq (j + 1))
            ≤ ρ * elasticNetLyapunov m n A ρ τ σ θStar sStar (seq j) := hstep_j
        _ ≤ ρ * (ρ ^ j * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩) := hmul
        _ = ρ ^ (j + 1) * elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ := by ring
  have hcoer := half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ0 hρ1 hstep
    θStar hsp.1 (seq k) (genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k)
  have hV0 : elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩ =
      (2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0 := by
    rw [elasticNetLyapunov_init, elasticNetEnergy_def]
  have hVk := (hcoer.trans (hV_ind k)).trans_eq (by rw [hV0])
  have hmul := mul_le_mul_of_nonneg_left hVk hτ.le
  have hσ_eq : τ * σ⁻¹ = lam2⁻¹ := by
    dsimp only [τ, σ]; field_simp [hlam2.ne', hρ0.ne', (sub_pos.mpr hρ1).ne']
  have hτ_eq : τ * (2 * τ)⁻¹ = (1 / 2 : ℝ) := by field_simp [hτ.ne']
  calc
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2
        = τ * ((2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2) := by rw [← mul_assoc, hτ_eq]
    _ ≤ τ * (ρ ^ k * ((2 * τ)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ⁻¹ * klBregmanDivReal m sStar s0)) :=
          hmul
    _ = ρ ^ k * ((τ * (2 * τ)⁻¹) * ‖θStar - θ0‖ ^ 2 +
          (τ * σ⁻¹) * klBregmanDivReal m sStar s0) := by ring
    _ = _ := by rw [hτ_eq, hσ_eq]

private lemma genStrong_canonical_params {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    0 < lam2 ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - ρ) ^ 2 * (((m : ℝ) / 4) * matOpNorm A ^ 2) = lam2 * ρ := by
  have hopA_pos : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlam2 : 0 < (m : ℝ) * μ := mul_pos hm_pos hμ
  exact ⟨hlam2, elasticNetContractRho_mem_Ioo hm hopA_pos hlam2,
    elasticNetContractRho_eq_quad hm hopA_pos hlam2⟩

/-- Canonical linear convergence theorem for general strongly convex penalties with $A \ne 0$
and $\rho = \mathrm{elasticNetContractRho}(m, \|A\|_{\mathrm{op}}, m\mu)$. -/
theorem genStrong_linear_convergence_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let seq := genStrongSeq m n A y R ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 +
        lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam2 ρ σ τ seq
  obtain ⟨_, hρ_mem, hquad⟩ := genStrong_canonical_params hm hA hμ
  exact genStrong_linear_convergence hm A y hμ hρ_mem.1 hρ_mem.2 hR hsp hquad.le θ0 hs0 k

/-- **$O(\log(1 / \varepsilon))$ iterate complexity** for general strongly convex penalties
(`2_methodology.tex`, line 94). -/
theorem genStrong_complexity_log_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let seq := genStrongSeq m n A y R ρ (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    ∀ k : ℕ, Real.log ((C0 + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 < ε := by
  intro lam2 ρ C0 seq k hk
  obtain ⟨hlam2, hρ_mem, _⟩ := genStrong_canonical_params hm hA hμ
  have hC0_nn : 0 ≤ C0 := add_nonneg (by positivity)
    (mul_nonneg (inv_nonneg.mpr hlam2.le) (klBregmanDivReal_nonneg m _ _))
  have hC0_pos : 0 < C0 + 1 := by linarith
  have hneg_log : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_mem.1 hρ_mem.2)
  have hk_mul : Real.log ((C0 + 1) / ε) ≤ (k : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneg_log).mp hk
  have hpow : ρ ^ k ≤ ε / (C0 + 1) := by
    rw [← Real.log_le_log_iff (pow_pos hρ_mem.1 k) (div_pos hε hC0_pos), Real.log_pow,
      Real.log_div hε.ne' hC0_pos.ne']
    rw [Real.log_div hC0_pos.ne' hε.ne'] at hk_mul
    linarith
  have hlin := genStrong_linear_convergence_canonical hm hA y hμ hR hsp θ0 hs0 k
  have hbound : ρ ^ k * C0 ≤ (ε / (C0 + 1)) * C0 := mul_le_mul_of_nonneg_right hpow hC0_nn
  have hlt : (ε / (C0 + 1)) * C0 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC0_pos]; linarith
  exact (hlin.trans hbound).trans_lt hlt

/-- **Iterate convergence and residual criterion** for general strongly convex penalties:
$\theta^{(k)} \to \theta^*$, $s^{(k)} \to s^*$, and
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$. -/
theorem genStrong_tendsto_residual_zero_canonical {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {μ : ℝ} (hμ : 0 < μ) {R : EuclideanSpace ℝ (Fin n) → ℝ} (hR : StrongConvexOn Set.univ μ R)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y R θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam2 := (m : ℝ) * μ
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let seq := genStrongSeq m n A y R ρ (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) ∧
      Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
      Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
        atTop (𝓝 0) := by
  intro lam2 ρ seq
  obtain ⟨hlam2, hρ_mem, hquad⟩ := genStrong_canonical_params hm hA hμ
  have hσ : 0 < elasticNetSigma ρ := by
    rw [elasticNetSigma_def]; exact div_pos (sub_pos.mpr hρ_mem.2) hρ_mem.1
  have hτ : 0 < elasticNetTau lam2 ρ := by
    rw [elasticNetTau_def]; exact div_pos (sub_pos.mpr hρ_mem.2) (mul_pos hlam2 hρ_mem.1)
  have hθ_tendsto : Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    have hpow_zero : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (ρ ^ k * C0))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 2 * (ρ ^ k * C0)) atTop (𝓝 (2 * (0 * C0))) :=
        tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const C0)
      simpa using h0.sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow_zero
    have hlin := genStrong_linear_convergence_canonical hm hA y hμ hR hsp θ0 hs0 k
    change (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤ ρ ^ k * C0 at hlin
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (θStar - (seq k).θCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_tendsto : Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) := by
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    have hτ_inv_nn : 0 ≤ (2 * τ)⁻¹ := inv_nonneg.mpr (mul_nonneg zero_lt_two.le hτ.le)
    have hV_nonneg : ∀ k : ℕ, 0 ≤ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) := fun k ↦
      (mul_nonneg hτ_inv_nn (sq_nonneg _)).trans
        (half_tau_inv_norm_sq_le_elasticNetLyapunov hm A hlam2 hρ_mem.1 hρ_mem.2 hquad.le
          θStar hsp.1 (seq k) (genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k))
    have hV_zero : Tendsto (fun k ↦ elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k))
        atTop (𝓝 0) := by
      let V0 := elasticNetLyapunov m n A ρ τ σ θStar sStar ⟨θ0, θ0, s0⟩
      have hpow0 : Tendsto (fun k : ℕ ↦ ρ ^ k * V0) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const V0
      refine squeeze_zero hV_nonneg (fun k ↦ ?_) hpow0
      induction k with
      | zero => simp [seq, genStrongSeq_zero, V0]
      | succ k ih =>
        have hstep_k := genStrong_oneStep_lyapunov hm A y hμ hρ_mem.1 hρ_mem.2 hR hsp hquad.le
          (seq k) (genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k)
        exact hstep_k.trans ((mul_le_mul_of_nonneg_left ih hρ_mem.1.le).trans_eq (by ring))
    have hΔθ_zero : Tendsto (fun k ↦ ‖(seq k).θCurr - (seq k).θPrev‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hprev_t : Tendsto (fun k ↦ (seq k).θPrev) atTop (𝓝 θStar) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        exact hθ_tendsto
      simpa using hθ_tendsto.sub hprev_t
    have hkl_zero : Tendsto (fun k ↦ klBregmanDivReal m sStar (seq k).sCurr) atTop (𝓝 0) := by
      have hbound : ∀ k, klBregmanDivReal m sStar (seq k).sCurr ≤
          σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
            ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖)) := by
        intro k
        have hsCurr := genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k
        have hl1_le : l1Norm ((seq k).sCurr - sStar) ≤ (m : ℝ) := by
          rw [l1Norm_def]
          calc ∑ i : Fin m, |(seq k).sCurr i - sStar i| ≤ ∑ _i : Fin m, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 := Set.Ioo_subset_Icc_self (hsCurr i)
                have h2 := hsp.1 i
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
            _ = (m : ℝ) := by simp
        have habs : |@inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - sStar)
            (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))| ≤
            matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖ :=
          (inner_le_matOpNorm A ((seq k).sCurr - sStar) _).trans
            (by gcongr; exact matOpNorm_nonneg A)
        have hVk := elasticNetLyapunov_def m n A ρ τ σ θStar sStar (seq k)
        have hE := elasticNetEnergy_def m n τ σ θStar sStar (seq k)
        have h1 : σ⁻¹ * klBregmanDivReal m sStar (seq k).sCurr ≤
            elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
          have hnn1 : 0 ≤ (2 * τ)⁻¹ * ‖θStar - (seq k).θCurr‖ ^ 2 :=
            mul_nonneg hτ_inv_nn (sq_nonneg _)
          have hnn2 : 0 ≤ ρ * ((2 * τ)⁻¹ * ‖(seq k).θCurr - (seq k).θPrev‖ ^ 2) :=
            mul_nonneg hρ_mem.1.le (mul_nonneg hτ_inv_nn (sq_nonneg _))
          have hle_abs : -(ρ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ ((seq k).sCurr - sStar)
              (A.toEuclideanLin ((seq k).θCurr - (seq k).θPrev))) ≤
              ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖) := by
            have h := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans habs) hρ_mem.1.le
            linarith
          nlinarith [hle_abs]
        have hmul := mul_le_mul_of_nonneg_left h1 hσ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul
      refine squeeze_zero (fun k ↦ klBregmanDivReal_nonneg m _ _) hbound ?_
      have h1 : Tendsto (fun k ↦ σ * (elasticNetLyapunov m n A ρ τ σ θStar sStar (seq k) +
          ρ * (matOpNorm A * (m : ℝ) * ‖(seq k).θCurr - (seq k).θPrev‖))) atTop
          (𝓝 (σ * (0 + ρ * (matOpNorm A * (m : ℝ) * 0)))) :=
        tendsto_const_nhds.mul
          (hV_zero.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hΔθ_zero)))
      simpa using h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hkl_zero :
        Tendsto (fun k ↦ 2⁻¹ * klBregmanDivReal m sStar (seq k).sCurr) atTop (𝓝 (2⁻¹ * 0))).sqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt_zero
    have hsCurr := genStrongSeq_sCurr_mem_Ioo A y R ρ σ τ θ0 hs0 k
    have hp := two_mul_norm_sq_le_klBregmanDivReal hsp.1
      (fun i ↦ Set.Ioo_subset_Icc_self (hsCurr i))
      (klBregmanDiv_ne_top_of_mem_Ioo hsp.1 hsCurr)
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (sStar - (seq k).sCurr))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsStar_oo : ∀ i : Fin m, sStar i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hcond := (isGenStrongSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
    rw [hcond.2 i]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hgrad_eq : A.toEuclideanLin θStar - gradPsi m sStar = 0 := by
    have hcond := (isGenStrongSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
    ext i
    simp only [PiLp.sub_apply, PiLp.zero_apply, gradPsi_apply, hcond.2 i,
      Real.log_sigmoid_div_one_sub, sub_self]
  have hA_cont : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m)) := A.toEuclideanLin.continuous_of_finiteDimensional
  have hcont_at : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) sStar := by
    have hfun : (fun s : EuclideanSpace ℝ (Fin m) ↦ gradPsi m s) =
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
          (fun s : EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ Real.log (s i / (1 - s i))) := by
      ext s i; rfl
    rw [hfun]
    refine ContinuousAt.comp ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt) ?_
    rw [continuousAt_pi]; intro i
    have hcomp_s : ContinuousAt (fun s : EuclideanSpace ℝ (Fin m) ↦ s i) sStar :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))).continuousAt
    exact (hcomp_s.div (continuousAt_const.sub hcomp_s)
      (sub_pos.mpr (hsStar_oo i).2).ne').log
      (div_pos (hsStar_oo i).1 (sub_pos.mpr (hsStar_oo i).2)).ne'
  have hres_tendsto : Tendsto (fun k ↦ A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr)
      atTop (𝓝 0) := by
    rw [← hgrad_eq]
    exact (hA_cont.continuousAt.tendsto.comp hθ_tendsto).sub (hcont_at.tendsto.comp hs_tendsto)
  exact ⟨hθ_tendsto, hs_tendsto, by simpa using hres_tendsto.norm⟩

/-- **Consistency with elastic net**: when $R = \mathrm{elasticNetPenalty}\,\alpha\,\lambda$,
`genStrongSeq` coincides pointwise with `elasticNetSeq`. -/
theorem genStrongSeq_eq_elasticNetSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ σ τ : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genStrongSeq m n A y (elasticNetPenalty α lam) ρ σ τ θ0 s0 k =
      elasticNetSeq m n A y ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) ρ σ τ θ0 s0 k := by
  have hprimal_eq : ∀ θPrev sNext,
      genStrongPrimalNext m n A y (elasticNetPenalty α lam) τ θPrev sNext =
        explicitPrimalNext m n A y ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) τ
          θPrev sNext := by
    intro θPrev sNext
    have hconv := (strongConvexOn_elasticNetPenalty n hlam hα0).convexOn (fun _ ↦ by
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1; positivity)
    have hmin_el : IsMinOn (primalProxObj m n A y ((m : ℝ) * lam * α)
        ((m : ℝ) * lam * (1 - α)) τ θPrev sNext) Set.univ
        (explicitPrimalNext m n A y ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) τ
          θPrev sNext) :=
      (isMinOn_primalProxObj_iff_eq_explicitPrimalNext A y (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg m) hlam) hα0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hlam)
        (sub_nonneg.mpr hα1)) hτ θPrev sNext _).mpr rfl
    have heq_obj : genStrongPrimalProxObj m n A y (elasticNetPenalty α lam) τ θPrev sNext =
        primalProxObj m n A y ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) τ θPrev sNext := by
      ext θ; rw [genStrongPrimalProxObj_def, primalProxObj_def, elasticNetPenalty_def]; ring
    rw [← heq_obj] at hmin_el
    exact ((isMinOn_genStrongPrimalProxObj_iff_eq A y hconv hτ θPrev sNext _).mp hmin_el).symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [genStrongSeq_succ, elasticNetSeq_succ, ih]
    exact PDHGState.ext (by simp) (by simp [hprimal_eq]) (by simp)

end GeneralStrongPenalty

end Papers.arxiv_2111_15426
