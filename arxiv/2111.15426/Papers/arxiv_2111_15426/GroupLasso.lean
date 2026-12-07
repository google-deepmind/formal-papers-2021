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

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.Convergence
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.GeneralConvexPenalty
public import Papers.arxiv_2111_15426.GeneralStrongPenalty
public import Papers.arxiv_2111_15426.LassoConvergence
public import Papers.arxiv_2111_15426.Problem

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Order
import Mathlib.Logic.Equiv.Sum
import Papers.arxiv_2111_15426.GeneralConvexConvergence
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Group Lasso and Group Elastic-Net Logistic Regression via Nonlinear PDHG

Formalizes the group lasso specialization discussed in Sections 2 and 3
(`1_introduction.tex`, line 40; `2_methodology.tex`, lines 9, 94, 97, and 138), together with the
strongly convex group elastic-net variant, via the canonical block-norm isometry
`groupEquiv` mapping $\mathbb{R}^n$ onto $\ell_2(\bigoplus_{g \in \gamma} \mathbb{R}^{\kappa(g)})$
and the block soft-thresholding proximal operator `Optimization.blockSoftThreshold`.

## Main declarations

- `Papers.arxiv_2111_15426.groupPartitionEquiv`,
  `Papers.arxiv_2111_15426.groupEquiv`, `Papers.arxiv_2111_15426.groupL21Norm`:
  linear isometric decomposition of `EuclideanSpace ℝ (Fin n)` into Euclidean group blocks and the
  group $\ell_{2,1}$ norm $\|\theta\|_{2,1} = \sum_{g \in \gamma} \|\theta_g\|_2$.
- `Papers.arxiv_2111_15426.groupLassoPenalty`,
  `Papers.arxiv_2111_15426.groupElasticNetPenalty`:
  group lasso penalty $\lambda \|\theta\|_{2,1}$ and $\lambda(1 - \alpha)$-strongly convex group
  elastic-net penalty $\lambda(\alpha \|\theta\|_{2,1} + \frac{1-\alpha}{2}\|\theta\|_2^2)$.
- `Papers.arxiv_2111_15426.groupPrimalNext`,
  `Papers.arxiv_2111_15426.groupPdhgStep`,
  `Papers.arxiv_2111_15426.groupLassoSeq`,
  `Papers.arxiv_2111_15426.groupElasticNetSeq`:
  explicit block soft-thresholding primal proximal update, PDHG step, adaptive group lasso
  sequence, and constant-stepsize group elastic-net sequence, proved strictly identical to
  `genConvexSeq` and `genStrongSeq`.
- `Papers.arxiv_2111_15426.exists_isMinOn_groupLasso`,
  `Papers.arxiv_2111_15426.exists_isGenSaddlePoint_groupLasso`,
  `Papers.arxiv_2111_15426.groupLasso_sublinear_rate_bound`,
  `Papers.arxiv_2111_15426.groupLasso_dual_kl_rate_le`,
  `Papers.arxiv_2111_15426.groupLasso_tendsto_residual_zero`,
  `Papers.arxiv_2111_15426.groupLasso_tendsto_saddlePoint_canonical`:
  unconditional coercivity, minimizer and saddle-point existence, $O(1 / k^2)$ ergodic gap and
  dual KL rates, residual convergence $\lim_{k\to\infty}\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2
  = 0$, and full primal–dual convergence for adaptive group lasso PDHG.
- `Papers.arxiv_2111_15426.existsUnique_isMinOn_groupElasticNet`,
  `Papers.arxiv_2111_15426.existsUnique_isGenStrongSaddlePoint_groupElasticNet`,
  `Papers.arxiv_2111_15426.groupElasticNet_linear_convergence_canonical`,
  `Papers.arxiv_2111_15426.groupElasticNet_complexity_log_canonical`,
  `Papers.arxiv_2111_15426.groupElasticNet_tendsto_residual_zero_canonical`:
  existence/uniqueness, linear contraction rate, $O(\log(1/\varepsilon))$ iteration complexity, and
  iterate/residual convergence for group elastic-net PDHG.
- `Papers.arxiv_2111_15426.nonVacuity_witness_groupLasso_and_groupElasticNet`:
  concrete non-degenerate $m = 6, n = 4$
  ($\gamma = \mathrm{Fin}\,2$, $\kappa(\_) = \mathrm{Fin}\,2$) joint intended-domain witness.

## Source correspondence

- `1_introduction.tex`, Section 2 (line 40): group lasso penalty reference.
- `2_methodology.tex`, Section 3 (lines 9, 94, 97, and 138):
  specialization of Eq. (10) (for strongly convex penalties) and
  Eq. (14) (for proper, LSC, convex penalties) to the group lasso and group elastic net.

## Formalization Notes

Inherits the repaired $4/m$ Pinsker modulus, $m/4$ strongly convex contraction scaling, and
$\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$ adaptive step-size initialization; see
`README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section GroupL21Defs

/-! ### 1. Group partition isometry, group $\ell_{2,1}$ norm, and penalties -/

/-- Canonical equivalence partitioning `Fin n` into fibers of a group assignment map
`gAssign : Fin n → γ`. -/
@[expose] noncomputable def groupPartitionEquiv {n : ℕ} {γ : Type*} (gAssign : Fin n → γ) :
    Fin n ≃ Σ g : γ, {k : Fin n // gAssign k = g} :=
  (Equiv.sigmaFiberEquiv gAssign).symm

/-- Linear isometric equivalence reshaping `EuclideanSpace ℝ (Fin n)` into the block Hilbert
direct sum `PiLp 2 (fun g : γ ↦ EuclideanSpace ℝ (κ g))` along an index partition
`e : Fin n ≃ Σ g : γ, κ g`. -/
noncomputable def groupEquiv {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] PiLp 2 fun g : γ ↦ EuclideanSpace ℝ (κ g) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : γ) (_ : κ _) ↦ ℝ)

@[simp, grind =]
lemma groupEquiv_apply {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) (g : γ) (j : κ g) :
    groupEquiv e θ g j = θ (e.symm ⟨g, j⟩) := by
  rw [groupEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCurry_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

@[simp, grind =]
lemma groupEquiv_symm_apply {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g)
    (z : PiLp 2 fun g : γ ↦ EuclideanSpace ℝ (κ g)) (k : Fin n) :
    (groupEquiv e).symm z k = z (e k).1 (e k).2 := by
  rw [groupEquiv]
  change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
    ((LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : γ) (_ : κ _) ↦ ℝ)).symm z)) k = _
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply]
  rfl

/-- Group $\ell_{2,1}$ norm $\|\theta\|_{2,1} = \sum_{g \in \gamma} \|\theta_g\|_2$ on
`EuclideanSpace ℝ (Fin n)` relative to the group partition `e : Fin n ≃ Σ g : γ, κ g`. -/
@[expose] noncomputable def groupL21Norm {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.weightedGroupL21 1 (groupEquiv e θ)

lemma groupL21Norm_def {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    groupL21Norm e θ = ∑ g : γ, ‖groupEquiv e θ g‖ := by
  change Optimization.weightedGroupL21 1 (groupEquiv e θ) = _
  rw [Optimization.weightedGroupL21_def, one_mul]

lemma groupL21Norm_eq_weightedGroupL21 {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    groupL21Norm e θ = Optimization.weightedGroupL21 1 (groupEquiv e θ) := rfl

@[simp, grind =]
lemma groupL21Norm_zero {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (e : Fin n ≃ Σ g : γ, κ g) :
    groupL21Norm e 0 = 0 := by
  simp [groupL21Norm_def]

@[simp, grind =]
lemma groupL21Norm_neg {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    groupL21Norm e (-θ) = groupL21Norm e θ := by
  simp [groupL21Norm_def]

lemma groupL21Norm_nonneg {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ groupL21Norm e θ :=
  Optimization.weightedGroupL21_nonneg zero_le_one (groupEquiv e θ)

lemma groupL21Norm_smul {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (e : Fin n ≃ Σ g : γ, κ g) (c : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    groupL21Norm e (c • θ) = |c| * groupL21Norm e θ := by
  simp only [groupL21Norm_def, map_smul, PiLp.smul_apply, norm_smul, Real.norm_eq_abs,
    ← Finset.mul_sum]

lemma convexOn_groupL21Norm {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) :
    ConvexOn ℝ Set.univ (groupL21Norm e) := by
  have hc := Optimization.convexOn_weightedGroupL21
    (H := fun g : γ ↦ EuclideanSpace ℝ (κ g)) zero_le_one
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy := hc.2 (Set.mem_univ (groupEquiv e x)) (Set.mem_univ (groupEquiv e y)) ha hb hab
  simpa only [← map_smul, ← map_add, ← groupL21Norm_eq_weightedGroupL21] using hxy

@[continuity, fun_prop]
lemma continuous_groupL21Norm {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) :
    Continuous (groupL21Norm e) := by
  have heq : groupL21Norm e = (Optimization.weightedGroupL21 1) ∘ (groupEquiv e) :=
    funext (groupL21Norm_eq_weightedGroupL21 e)
  rw [heq]
  exact (Optimization.continuous_weightedGroupL21 1).comp (groupEquiv e).continuous

/-- The group $\ell_{2,1}$ norm dominates the Euclidean $\ell_2$ norm:
$\|\theta\|_2 \le \|\theta\|_{2,1}$. -/
lemma norm_le_groupL21Norm {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖θ‖ ≤ groupL21Norm e θ := by
  rw [← sq_le_sq₀ (norm_nonneg θ) (groupL21Norm_nonneg e θ), ← (groupEquiv e).norm_map θ,
    PiLp.norm_sq_eq_of_L2, groupL21Norm_def]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun g _ ↦ norm_nonneg (groupEquiv e θ g)

/-- Cauchy–Schwarz bound relating the group $\ell_{2,1}$ norm and Euclidean norm:
$\|\theta\|_{2,1} \le \sqrt{|\gamma|} \|\theta\|_2$. -/
lemma groupL21Norm_le_sqrt_card_mul_norm {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (θ : EuclideanSpace ℝ (Fin n)) :
    groupL21Norm e θ ≤ Real.sqrt (Fintype.card γ : ℝ) * ‖θ‖ := by
  rw [← sq_le_sq₀ (groupL21Norm_nonneg e θ) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg θ)),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), groupL21Norm_def,
    ← (groupEquiv e).norm_map θ, PiLp.norm_sq_eq_of_L2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset γ)
    (fun _ ↦ (1 : ℝ)) (fun g ↦ ‖groupEquiv e θ g‖)
  simpa using hcs

/-- Group lasso penalty $R_{\mathrm{gL}}(\theta) = \lambda \|\theta\|_{2,1}$. -/
@[expose] noncomputable def groupLassoPenalty {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * groupL21Norm e θ

lemma groupLassoPenalty_def {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    groupLassoPenalty e lam θ = lam * groupL21Norm e θ := rfl

lemma convexOn_groupLassoPenalty {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (groupLassoPenalty e lam) := by
  have heq : groupLassoPenalty e lam = fun θ ↦ lam * groupL21Norm e θ :=
    funext (groupLassoPenalty_def e lam)
  rw [heq]
  exact (convexOn_groupL21Norm e).smul hlam

@[continuity, fun_prop]
lemma continuous_groupLassoPenalty {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (lam : ℝ) :
    Continuous (groupLassoPenalty e lam) := by
  have heq : groupLassoPenalty e lam = fun θ ↦ lam * groupL21Norm e θ :=
    funext (groupLassoPenalty_def e lam)
  rw [heq]
  fun_prop

lemma groupLasso_isProper_ereal {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (lam : ℝ) :
    TauCeti.IsProper (fun θ : EuclideanSpace ℝ (Fin n) ↦ (groupLassoPenalty e lam θ : EReal)) :=
  TauCeti.isProper_coe (groupLassoPenalty e lam)

lemma groupLasso_lowerSemicontinuous_ereal {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (lam : ℝ) :
    LowerSemicontinuous
      (fun θ : EuclideanSpace ℝ (Fin n) ↦ (groupLassoPenalty e lam θ : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_groupLassoPenalty e lam)).lowerSemicontinuous

lemma groupLasso_convex_epigraph_ereal {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (groupLassoPenalty e lam p.1 : EReal) ≤ p.2} := by
  have h := (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (u := groupLassoPenalty e lam)).mp (convexOn_groupLassoPenalty e hlam)
  simpa only [Set.mem_univ, ↓reduceIte] using h

/-- Group elastic-net penalty
$R_{\mathrm{gEN}}(\theta) = \lambda \bigl(\alpha \|\theta\|_{2,1} +
\frac{1-\alpha}{2}\|\theta\|_2^2\bigr)$. -/
@[expose] noncomputable def groupElasticNetPenalty {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (α lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (α * groupL21Norm e θ + ((1 - α) / 2) * ‖θ‖ ^ 2)

lemma groupElasticNetPenalty_def {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) (α lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    groupElasticNetPenalty e α lam θ =
      lam * (α * groupL21Norm e θ + ((1 - α) / 2) * ‖θ‖ ^ 2) := rfl

/-- When $\lambda \ge 0$ and $\alpha \ge 0$, `groupElasticNetPenalty` is
$\lambda(1 - \alpha)$-strongly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem strongConvexOn_groupElasticNetPenalty {n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ} (hlam : 0 ≤ lam)
    (hα0 : 0 ≤ α) :
    StrongConvexOn Set.univ (lam * (1 - α)) (groupElasticNetPenalty e α lam) := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin n) ↦
      groupElasticNetPenalty e α lam θ - (lam * (1 - α)) / 2 * ‖θ‖ ^ 2) =
      fun θ ↦ (lam * α) * groupL21Norm e θ := by
    ext θ; rw [groupElasticNetPenalty_def]; ring
  rw [strongConvexOn_iff_convex, heq]
  exact (convexOn_groupL21Norm e).smul (mul_nonneg hlam hα0)

end GroupL21Defs

/-! ### 2. Explicit block soft-thresholding proximal step and PDHG sequences -/

section GroupProximalAlgorithm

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

/-- Primal proximal minimization objective for group-sparse logistic regression:
$\theta \mapsto \lambda_1 \|\theta\|_{2,1} + \frac{\lambda_2}{2}\|\theta\|_2^2 +
\langle s_{\mathrm{next}} - y, A\theta\rangle +
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2$. -/
@[expose] noncomputable def groupPrimalProxObj (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 τ : ℝ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam1 * groupL21Norm e θ + (lam2 / 2) * ‖θ‖ ^ 2 +
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
    (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2

lemma groupPrimalProxObj_def (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 τ : ℝ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) :
    groupPrimalProxObj m n A y e lam1 lam2 τ θPrev sNext θ =
      lam1 * groupL21Norm e θ + (lam2 / 2) * ‖θ‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 := rfl

/-- Explicit block soft-thresholding primal PDHG update for group-sparse penalties:
$\theta^{(k+1)} = (groupEquiv\,e)^{-1}\bigl(\mathrm{blockSoftThreshold}\bigl(
\frac{\lambda_1 \tau}{1 + \lambda_2 \tau},\;
groupEquiv\,e\bigl(\frac{\hat{\theta}^{(k+1)}}{1 + \lambda_2 \tau}\bigr)\bigr)\bigr)$,
with $\hat{\theta}^{(k+1)} = \theta^{(k)} - \tau A^T(s^{(k+1)} - y)$. -/
@[expose] noncomputable def groupPrimalNext (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 τ : ℝ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (groupEquiv e).symm (Optimization.blockSoftThreshold ((lam1 * τ) / (1 + lam2 * τ))
    (groupEquiv e ((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext)))

lemma groupPrimalNext_def (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 τ : ℝ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) :
    groupPrimalNext m n A y e lam1 lam2 τ θPrev sNext =
      (groupEquiv e).symm (Optimization.blockSoftThreshold ((lam1 * τ) / (1 + lam2 * τ))
        (groupEquiv e ((1 + lam2 * τ)⁻¹ •
          explicitPrimalPreThresh m n A y τ θPrev sNext))) := rfl

/-- At $\lambda_2 = 0$ (pure group lasso), `groupPrimalNext` reduces to unscaled block
soft-thresholding on `explicitPrimalPreThresh`. -/
lemma groupPrimalNext_lam2_zero (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 τ : ℝ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) :
    groupPrimalNext m n A y e lam1 0 τ θPrev sNext =
      (groupEquiv e).symm (Optimization.blockSoftThreshold (lam1 * τ)
        (groupEquiv e (explicitPrimalPreThresh m n A y τ θPrev sNext))) := by
  simp [groupPrimalNext_def]

/-- Equivalent factored form of `groupPrimalNext` when $1 + \lambda_2 \tau > 0$:
$\theta^{(k+1)}_g = (1 + \lambda_2\tau)^{-1}
\max(0, 1 - \lambda_1\tau / \|\hat{\theta}^{(k+1)}_g\|_2) \hat{\theta}^{(k+1)}_g$. -/
lemma groupPrimalNext_eq_inv_smul_blockSoftThreshold {m n : ℕ} {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam1 lam2 τ : ℝ}
    (hdenom : 0 < 1 + lam2 * τ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) :
    groupPrimalNext m n A y e lam1 lam2 τ θPrev sNext =
      (1 + lam2 * τ)⁻¹ • (groupEquiv e).symm (Optimization.blockSoftThreshold (lam1 * τ)
        (groupEquiv e (explicitPrimalPreThresh m n A y τ θPrev sNext))) := by
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  let c : ℝ := (1 + lam2 * τ)⁻¹
  have hc : 0 < c := inv_pos.mpr hdenom
  rw [groupPrimalNext_def, ← map_smul]
  congr 1
  refine PiLp.ext fun g ↦ ?_
  simp only [PiLp.smul_apply, map_smul, Optimization.blockSoftThreshold_apply]
  by_cases hg : groupEquiv e θHat g = 0
  · simp [θHat, hg]
  · have hpos : 0 < ‖groupEquiv e θHat g‖ := norm_pos_iff.mpr hg
    have hc_norm : ‖c • groupEquiv e θHat g‖ = c * ‖groupEquiv e θHat g‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hdiv : (lam1 * τ) / (1 + lam2 * τ) / ‖c • groupEquiv e θHat g‖ =
        (lam1 * τ) / ‖groupEquiv e θHat g‖ := by
      rw [hc_norm]
      dsimp only [c]
      have hdenom' : 1 + τ * lam2 ≠ 0 := by linarith
      field_simp [hdenom', hdenom.ne', hpos.ne']
    change max (1 - (lam1 * τ) / (1 + lam2 * τ) / ‖c • groupEquiv e θHat g‖) 0 •
        (c • groupEquiv e θHat g) =
      c • (max (1 - (lam1 * τ) / ‖groupEquiv e θHat g‖) 0 • groupEquiv e θHat g)
    rw [hdiv, smul_smul, smul_smul, mul_comm]

private lemma groupPrimalProxObj_eq_blockProx {m n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hdenom : 0 < 1 + lam2 * τ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) :
    let η := τ / (1 + lam2 * τ)
    let x := groupEquiv e ((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext)
    groupPrimalProxObj m n A y e lam1 lam2 τ θPrev sNext θ =
      (1 / (2 * η)) * ‖groupEquiv e θ - x‖ ^ 2 +
        Optimization.weightedGroupL21 lam1 (groupEquiv e θ) +
        ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2 - (1 / (2 * η)) * ‖x‖ ^ 2) := by
  intro η x
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  let z := (1 + lam2 * τ)⁻¹ • θHat
  have hx_eq : x = groupEquiv e z := rfl
  have hnorm_iso : ‖groupEquiv e θ - x‖ = ‖θ - z‖ := by
    rw [hx_eq, ← map_sub, (groupEquiv e).norm_map]
  have hx_norm : ‖x‖ = ‖z‖ := (groupEquiv e).norm_map z
  have hadj : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ :=
    inner_toEuclideanLin A (sNext - y) θ
  have hz_norm :
      ‖θ - z‖ ^ 2 = ‖θ‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ z θ + ‖z‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real θ z
  have hdiff_norm :
      ‖θ - θPrev‖ ^ 2 =
        ‖θ‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ + ‖θPrev‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real θ θPrev
  have hz_inner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ z θ =
      (1 + lam2 * τ)⁻¹ * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ -
        τ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ) := by
    have hθHat : θHat = θPrev - τ • Aᵀ.toEuclideanLin (sNext - y) := rfl
    dsimp only [z]
    rw [hθHat, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have hη_eq : 1 / (2 * η) = (1 + lam2 * τ) / (2 * τ) := by
    dsimp only [η]; field_simp [hτ.ne', hdenom.ne']
  have hgl : Optimization.weightedGroupL21 lam1 (groupEquiv e θ) =
      lam1 * groupL21Norm e θ := by
    rw [Optimization.weightedGroupL21_def, groupL21Norm_def]
  rw [groupPrimalProxObj_def, hnorm_iso, hx_norm, hz_norm, hdiff_norm, hz_inner, hadj,
    hgl, hη_eq]
  field_simp [hτ.ne', hdenom.ne']
  ring

/-- **Group primal proximal optimality characterization**:
for $\tau > 0$, $\lambda_1 \ge 0$, and $1 + \lambda_2 \tau > 0$, `groupPrimalNext` is the
unique global minimizer of `groupPrimalProxObj` on $\mathbb{R}^n$. -/
theorem isMinOn_groupPrimalProxObj_iff_eq {m n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) {lam1 lam2 τ : ℝ} (hlam1 : 0 ≤ lam1)
    (hdenom : 0 < 1 + lam2 * τ) (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n))
    (sNext : EuclideanSpace ℝ (Fin m)) (θNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (groupPrimalProxObj m n A y e lam1 lam2 τ θPrev sNext) Set.univ θNext ↔
      θNext = groupPrimalNext m n A y e lam1 lam2 τ θPrev sNext := by
  let η : ℝ := τ / (1 + lam2 * τ)
  let x : PiLp 2 fun g : γ ↦ EuclideanSpace ℝ (κ g) :=
    groupEquiv e ((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext)
  have hη : 0 < η := div_pos hτ hdenom
  have hiff_iso :
      IsMinOn (groupPrimalProxObj m n A y e lam1 lam2 τ θPrev sNext) Set.univ θNext ↔
        IsMinOn (fun u : PiLp 2 fun g : γ ↦ EuclideanSpace ℝ (κ g) ↦
          (1 / (2 * η)) * ‖u - x‖ ^ 2 + Optimization.weightedGroupL21 lam1 u)
          Set.univ (groupEquiv e θNext) := by
    rw [isMinOn_univ_iff, isMinOn_univ_iff]
    constructor
    · intro h u
      have hθ := h ((groupEquiv e).symm u)
      have h1 := groupPrimalProxObj_eq_blockProx A y e lam1 lam2 hτ hdenom θPrev sNext θNext
      have h2 := groupPrimalProxObj_eq_blockProx A y e lam1 lam2 hτ hdenom θPrev sNext
        ((groupEquiv e).symm u)
      dsimp only [η, x] at h1 h2 ⊢
      rw [h1, h2, (groupEquiv e).apply_symm_apply] at hθ
      linarith
    · intro h θ
      have hu := h (groupEquiv e θ)
      have h1 := groupPrimalProxObj_eq_blockProx A y e lam1 lam2 hτ hdenom θPrev sNext θNext
      have h2 := groupPrimalProxObj_eq_blockProx A y e lam1 lam2 hτ hdenom θPrev sNext θ
      dsimp only [η, x] at h1 h2 ⊢
      rw [h1, h2]
      linarith
  rw [hiff_iso, Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold hη hlam1]
  have hthresh : η * lam1 = (lam1 * τ) / (1 + lam2 * τ) := by dsimp only [η]; ring
  rw [hthresh]
  constructor
  · intro h
    calc θNext = (groupEquiv e).symm (groupEquiv e θNext) :=
          ((groupEquiv e).symm_apply_apply _).symm
      _ = (groupEquiv e).symm (Optimization.blockSoftThreshold ((lam1 * τ) / (1 + lam2 * τ)) x) :=
            congrArg (groupEquiv e).symm h
  · rintro rfl
    exact (groupEquiv e).apply_symm_apply _

/-- Exact identification of `genConvexPrimalNext` with `groupPrimalNext` for `groupLassoPenalty`. -/
theorem genConvexPrimalNext_groupLasso_eq {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam τ : ℝ} (hlam : 0 ≤ lam)
    (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    genConvexPrimalNext m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) τ θPrev sNext =
      groupPrimalNext m n A y e ((m : ℝ) * lam) 0 τ θPrev sNext := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmin : IsMinOn (groupPrimalProxObj m n A y e ((m : ℝ) * lam) 0 τ θPrev sNext) Set.univ
      (groupPrimalNext m n A y e ((m : ℝ) * lam) 0 τ θPrev sNext) :=
    (isMinOn_groupPrimalProxObj_iff_eq A y e (mul_nonneg hm_pos.le hlam)
      (by norm_num) hτ θPrev sNext _).mpr rfl
  have hmin_gen : IsMinOn (genConvexPrimalProxObj m n A y
      (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) τ θPrev sNext) Set.univ
      (groupPrimalNext m n A y e ((m : ℝ) * lam) 0 τ θPrev sNext) := by
    rw [isMinOn_univ_iff] at hmin ⊢
    intro θ
    have hθ := hmin θ
    have heq_obj : ∀ z : EuclideanSpace ℝ (Fin n),
        genConvexPrimalProxObj m n A y (fun w ↦ (groupLassoPenalty e lam w : EReal)) τ θPrev
          sNext z =
          (groupPrimalProxObj m n A y e ((m : ℝ) * lam) 0 τ θPrev sNext z : EReal) := by
      intro z
      rw [genConvexPrimalProxObj_def, groupPrimalProxObj_def, groupLassoPenalty_def,
        ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
    rw [heq_obj, heq_obj, EReal.coe_le_coe_iff]
    exact hθ
  exact ((isMinOn_genConvexPrimalProxObj_iff_eq hm A y (groupLasso_isProper_ereal e lam)
    (groupLasso_convex_epigraph_ereal e hlam) (groupLasso_lowerSemicontinuous_ereal e lam)
    hτ θPrev sNext _).mp hmin_gen).symm

/-- Exact identification of `genStrongPrimalNext` with `groupPrimalNext` for
`groupElasticNetPenalty`. -/
theorem genStrongPrimalNext_groupElasticNet_eq {m n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) {α lam τ : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    genStrongPrimalNext m n A y (groupElasticNetPenalty e α lam) τ θPrev sNext =
      groupPrimalNext m n A y e ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) τ θPrev sNext := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hlam1 : 0 ≤ (m : ℝ) * lam * α := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hlam) hα0
  have hlam2 : 0 ≤ (m : ℝ) * lam * (1 - α) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hlam) h1α
  have hmin : IsMinOn (groupPrimalProxObj m n A y e ((m : ℝ) * lam * α)
      ((m : ℝ) * lam * (1 - α)) τ θPrev sNext) Set.univ
      (groupPrimalNext m n A y e ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α)) τ θPrev sNext) :=
    (isMinOn_groupPrimalProxObj_iff_eq A y e hlam1 (by nlinarith) hτ θPrev sNext _).mpr rfl
  have heq_obj : genStrongPrimalProxObj m n A y (groupElasticNetPenalty e α lam) τ θPrev sNext =
      groupPrimalProxObj m n A y e ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α))
        τ θPrev sNext := by
    ext θ; rw [genStrongPrimalProxObj_def, groupPrimalProxObj_def, groupElasticNetPenalty_def]; ring
  rw [← heq_obj] at hmin
  have hconv := (strongConvexOn_groupElasticNetPenalty e hlam hα0).convexOn (fun _ ↦ by positivity)
  exact ((isMinOn_genStrongPrimalProxObj_iff_eq A y hconv hτ θPrev sNext _).mp hmin).symm

/-- One step of the explicit group-sparse nonlinear PDHG algorithm using
`explicitDualNext` and block soft-thresholding `groupPrimalNext`. -/
@[expose] noncomputable def groupPdhgStep (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (st : PDHGState m n) : PDHGState m n :=
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  let sNext := explicitDualNext m n A σ st.sCurr θBar
  let θNext := groupPrimalNext m n A y e lam1 lam2 τ st.θCurr sNext
  ⟨st.θCurr, θNext, sNext⟩

@[simp, grind =]
lemma groupPdhgStep_θPrev (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (st : PDHGState m n) :
    (groupPdhgStep m n A y e lam1 lam2 ρ σ τ st).θPrev = st.θCurr := rfl

@[simp, grind =]
lemma groupPdhgStep_sCurr (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (st : PDHGState m n) :
    (groupPdhgStep m n A y e lam1 lam2 ρ σ τ st).sCurr =
      explicitDualNext m n A σ st.sCurr (st.θCurr + ρ • (st.θCurr - st.θPrev)) := rfl

@[simp, grind =]
lemma groupPdhgStep_θCurr (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (st : PDHGState m n) :
    (groupPdhgStep m n A y e lam1 lam2 ρ σ τ st).θCurr =
      groupPrimalNext m n A y e lam1 lam2 τ st.θCurr
        (groupPdhgStep m n A y e lam1 lam2 ρ σ τ st).sCurr := rfl

/-- Explicit adaptive nonlinear PDHG sequence for group lasso (`2_methodology.tex`, line 138)
using `lassoStepParams` and block soft-thresholding. -/
@[expose] noncomputable def groupLassoSeq (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n))
    (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 =>
    let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
    groupPdhgStep m n A y e lam1 0 ρk σk τk (groupLassoSeq m n A y e lam1 ρ0 σ0 τ0 θ0 s0 k)

@[simp, grind =]
lemma groupLassoSeq_zero (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g)
    (lam1 ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    groupLassoSeq m n A y e lam1 ρ0 σ0 τ0 θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma groupLassoSeq_succ (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)]
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g)
    (lam1 ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    groupLassoSeq m n A y e lam1 ρ0 σ0 τ0 θ0 s0 (k + 1) =
      let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
      groupPdhgStep m n A y e lam1 0 ρk σk τk
        (groupLassoSeq m n A y e lam1 ρ0 σ0 τ0 θ0 s0 k) := rfl

/-- Explicit constant-stepsize nonlinear PDHG sequence for group elastic net
(`2_methodology.tex`, line 94) using block soft-thresholding. -/
@[expose] noncomputable def groupElasticNetSeq (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (θ0 : EuclideanSpace ℝ (Fin n))
    (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 =>
    groupPdhgStep m n A y e lam1 lam2 ρ σ τ
      (groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0 k)

@[simp, grind =]
lemma groupElasticNetSeq_zero (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (θ0 : EuclideanSpace ℝ (Fin n))
    (s0 : EuclideanSpace ℝ (Fin m)) :
    groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma groupElasticNetSeq_succ (m n : ℕ) {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) (lam1 lam2 ρ σ τ : ℝ) (θ0 : EuclideanSpace ℝ (Fin n))
    (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0 (k + 1) =
      groupPdhgStep m n A y e lam1 lam2 ρ σ τ
        (groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0 k) := rfl

/-- Pointwise agreement between `genConvexSeq` (with `groupLassoPenalty`) and `groupLassoSeq`. -/
theorem genConvexSeq_eq_groupLassoSeq {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genConvexSeq m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) ρ0 σ0 τ0 θ0 s0 k =
      groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hτk := (lassoStepParams_pos hρ0 hσ0 hτ0 k).2.2
    rw [genConvexSeq_succ, groupLassoSeq_succ, ih]
    refine PDHGState.ext (by simp) ?_ (by simp)
    rw [genConvexStep_θCurr, genConvexStep_sCurr, groupPdhgStep_θCurr, groupPdhgStep_sCurr]
    exact genConvexPrimalNext_groupLasso_eq hm A y e hlam hτk _ _

/-- Pointwise agreement between `genStrongSeq` (with `groupElasticNetPenalty`) and
`groupElasticNetSeq`. -/
theorem genStrongSeq_eq_groupElasticNetSeq {m n : ℕ} {γ : Type*} [Fintype γ] {κ : γ → Type*}
    [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (e : Fin n ≃ Σ g : γ, κ g) {α lam ρ σ τ : ℝ} (hlam : 0 ≤ lam) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hτ : 0 < τ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    genStrongSeq m n A y (groupElasticNetPenalty e α lam) ρ σ τ θ0 s0 k =
      groupElasticNetSeq m n A y e ((m : ℝ) * lam * α) ((m : ℝ) * lam * (1 - α))
        ρ σ τ θ0 s0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [genStrongSeq_succ, groupElasticNetSeq_succ, ih]
    refine PDHGState.ext (by simp) ?_ (by simp)
    rw [genStrongStep_θCurr, genStrongStep_sCurr, groupPdhgStep_θCurr, groupPdhgStep_sCurr]
    exact genStrongPrimalNext_groupElasticNet_eq A y e hlam hα0 hα1 hτ _ _

end GroupProximalAlgorithm

/-! ### 3. Group Lasso minimizer existence, saddle-point existence, and $O(1 / k^2)$ convergence -/

section GroupLassoConvergence

private lemma logisticFitTerm_nonneg {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : EuclideanSpace ℝ (Fin m)} (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1)
    (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ logisticFitTerm m n A y θ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [logisticFitTerm_def, sub_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
  rw [PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rcases hy i with h0 | h1
  · simp only [h0, mul_zero]; exact (logisticLoss1D_pos _).le
  · simp only [h1, mul_one, logisticLoss1D_def]
    calc A.toEuclideanLin θ i = Real.log (Real.exp (A.toEuclideanLin θ i)) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (1 + Real.exp (A.toEuclideanLin θ i)) :=
          Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (A.toEuclideanLin θ i)])

private lemma continuous_logisticFitTerm (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (logisticFitTerm m n A y) := by
  have hA : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  have heq : logisticFitTerm m n A y = fun θ ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
    funext (logisticFitTerm_def m n A y)
  rw [heq]
  have hcoord : ∀ i : Fin m, Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      logisticLoss1D (A.toEuclideanLin θ i) := fun i ↦
    continuous_logisticLoss1D.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp hA))
  have hinner : Continuous fun θ : EuclideanSpace ℝ (Fin n) ↦
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) :=
    continuous_const.inner hA
  fun_prop

/-- Coercivity of the group lasso objective when $y \in \{0, 1\}^m$ and $\lambda > 0$. -/
lemma groupLassoObjective_ge_coercive {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    {y : EuclideanSpace ℝ (Fin m)} (e : Fin n ≃ Σ g : γ, κ g) {lam : ℝ} (hlam : 0 < lam)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) (θ : EuclideanSpace ℝ (Fin n)) :
    lam * ‖θ‖ ≤ logisticFitTerm m n A y θ + groupLassoPenalty e lam θ := by
  have hfit := logisticFitTerm_nonneg hm A hy θ
  have hpen : lam * ‖θ‖ ≤ groupLassoPenalty e lam θ := by
    rw [groupLassoPenalty_def]
    exact mul_le_mul_of_nonneg_left (norm_le_groupL21Norm e θ) hlam.le
  linarith

/-- **Existence of a global minimizer for group lasso logistic regression**:
for $0 < m$, $\lambda > 0$, and $y \in \{0, 1\}^m$, the group lasso objective admits at least
one global minimizer $\theta^* \in \mathbb{R}^n$. -/
theorem exists_isMinOn_groupLasso (m n : ℕ) (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam : ℝ} (hlam : 0 < lam)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃ θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (genObjective m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)))
        Set.univ θStar := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦
    logisticFitTerm m n A y θ + groupLassoPenalty e lam θ
  have hcont : Continuous f :=
    (continuous_logisticFitTerm m n A y).add (continuous_groupLassoPenalty e lam)
  let rad : ℝ := (f 0 + 1) / lam
  have h0_nn : 0 ≤ f 0 := by simpa [f] using groupLassoObjective_ge_coercive hm A e hlam hy 0
  have hrad_pos : 0 < rad := div_pos (by linarith) hlam
  obtain ⟨θStar, _, hmin_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) rad).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hrad_pos.le⟩ hcont.continuousOn
  have hmin_real : IsMinOn f Set.univ θStar := fun θ _ ↦ by
    by_cases hθ : ‖θ‖ ≤ rad
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ)
    · push Not at hθ
      have hmin0 : f θStar ≤ f 0 := hmin_ball (Metric.mem_closedBall_self hrad_pos.le)
      have hcoer := groupLassoObjective_ge_coercive hm A e hlam hy θ
      have hR_lt : f 0 + 1 < lam * ‖θ‖ := by
        have hmul := mul_lt_mul_of_pos_left hθ hlam
        dsimp only [rad] at hmul
        rwa [mul_div_cancel₀ _ hlam.ne'] at hmul
      change f θStar ≤ f θ
      dsimp only [f] at hcoer ⊢; linarith
  refine ⟨θStar, fun θ _ ↦ ?_⟩
  change genObjective m n A y (fun w ↦ (groupLassoPenalty e lam w : EReal)) θStar ≤
    genObjective m n A y (fun w ↦ (groupLassoPenalty e lam w : EReal)) θ
  rw [genObjective_def, genObjective_def, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hmin_real (Set.mem_univ θ)

/-- **Existence of a saddle point for group lasso logistic regression**:
for $0 < m$, $\lambda > 0$, and $y \in \{0, 1\}^m$, the group lasso Lagrangian admits a saddle
point $(\theta^*, s^*)$ on $\mathbb{R}^n \times [0, 1]^m$. -/
theorem exists_isGenSaddlePoint_groupLasso (m n : ℕ) (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam : ℝ} (hlam : 0 < lam)
    (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1) :
    ∃ (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)),
      IsGenSaddlePoint m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) θStar sStar := by
  obtain ⟨θStar, hmin⟩ := exists_isMinOn_groupLasso m n hm A y e hlam hy
  exact ⟨θStar, WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i)),
    isGenSaddlePoint_of_isMinOn_genObjective hm A y (groupLasso_isProper_ereal e lam)
      (groupLasso_convex_epigraph_ereal e hlam.le) hmin⟩

/-- **$O(1 / k^2)$ ergodic saddle-gap convergence rate for explicit group lasso PDHG**
when $\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 \le \frac{4}{m}$. -/
theorem groupLasso_sublinear_rate_bound {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep : τ0 * σ0 * matOpNorm A ^ 2 ≤ 4 / (m : ℝ))
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) θStar sStar)
    (N : ℕ) (hN : 0 < N) :
    let R := fun θ ↦ (groupLassoPenalty e lam θ : EReal)
    let seq := groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let w := lassoWeight ρ0 σ0 τ0
    let W := ∑ k ∈ Finset.range N, w k
    let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
    let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
    ((m : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) * ((N : ℝ) * ((N : ℝ) - 1)))) *
        (genLagrangianReal m n A y R θBar sStar - genLagrangianReal m n A y R θStar sBar) ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
  intro R seq w W θBar sBar
  have hgen := genConvex_sublinear_rate_bound hm A y (groupLasso_isProper_ereal e lam)
    (groupLasso_convex_epigraph_ereal e hlam) (groupLasso_lowerSemicontinuous_ereal e lam)
    hρ0 hσ0 hτ0 hstep θ0 hs0 hsp N hN
  have heq : ∀ k : ℕ,
      genConvexSeq m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) ρ0 σ0 τ0 θ0 s0 k =
        groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0 k :=
    genConvexSeq_eq_groupLassoSeq hm A y e hlam hρ0 hσ0 hτ0 θ0 s0
  dsimp only [R, seq, w, W, θBar, sBar] at hgen ⊢
  simpa only [heq] using hgen

/-- **$O(1 / k^2)$ dual KL divergence rate for explicit group lasso PDHG** under
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$. -/
theorem groupLasso_dual_kl_rate_le {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    let seq := groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    let c := (1 - (m : ℝ) * τ0 * σ0 * matOpNorm A ^ 2 / 4) / 2
    c * σ0⁻¹ * (1 + (Real.sqrt (1 + σ0) - 1) * (N : ℝ)) ^ 2 *
        klBregmanDivReal m sStar (seq N).sCurr ≤
      (2 * τ0)⁻¹ * ‖θStar - θ0‖ ^ 2 + σ0⁻¹ * klBregmanDivReal m sStar s0 := by
  intro seq c
  have hgen := genConvex_dual_kl_rate_le hm A y (groupLasso_isProper_ereal e lam)
    (groupLasso_convex_epigraph_ereal e hlam) (groupLasso_lowerSemicontinuous_ereal e lam)
    hρ0 hσ0 hτ0 hstep_lt hsp θ0 hs0 N
  have heq : ∀ k : ℕ,
      genConvexSeq m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) ρ0 σ0 τ0 θ0 s0 k =
        seq k :=
    genConvexSeq_eq_groupLassoSeq hm A y e hlam hρ0 hσ0 hτ0 θ0 s0
  simpa only [heq] using hgen

/-- **Residual criterion** $\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$
for explicit group lasso PDHG under
$\tau^{(0)} \sigma^{(0)} \|A\|_{\mathrm{op}}^2 < \frac{4}{m}$. -/
theorem groupLasso_tendsto_residual_zero {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (hstep_lt : τ0 * σ0 * matOpNorm A ^ 2 < 4 / (m : ℝ))
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let seq := groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
      atTop (𝓝 0) := by
  intro seq
  have hgen := genConvex_tendsto_residual_zero hm A y (groupLasso_isProper_ereal e lam)
    (groupLasso_convex_epigraph_ereal e hlam) (groupLasso_lowerSemicontinuous_ereal e lam)
    hρ0 hσ0 hτ0 hstep_lt hsp θ0 hs0
  have heq : ∀ k : ℕ,
      genConvexSeq m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) ρ0 σ0 τ0 θ0 s0 k =
        seq k :=
    genConvexSeq_eq_groupLassoSeq hm A y e hlam hρ0 hσ0 hτ0 θ0 s0
  simpa only [heq] using hgen

/-- **Canonical full primal–dual convergence for explicit group lasso PDHG**
(`2_methodology.tex`, line 138): when $0 < m$, $A \ne 0$, $\lambda > 0$, $y \in \{0, 1\}^m$,
using $\sigma^{(0)} = \frac{2}{m \tau^{(0)} \|A\|_{\mathrm{op}}^2}$, the explicit block
soft-thresholding sequence `groupLassoSeq` converges to a saddle point $(\theta^\infty, s^*)$
where $\theta^\infty$ is a global primal minimizer and
$\|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 \to 0$. -/
theorem groupLasso_tendsto_saddlePoint_canonical {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {lam ρ0 τ0 : ℝ}
    (hlam : 0 < lam) (hρ0 : 0 < ρ0) (hτ0 : 0 < τ0) (hy : ∀ i : Fin m, y i = 0 ∨ y i = 1)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let R := fun θ ↦ (groupLassoPenalty e lam θ : EReal)
    let σ0 := lassoSigma0 m (matOpNorm A) τ0
    let seq := groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0
    ∃ (θInf : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)),
      IsGenSaddlePoint m n A y R θInf sStar ∧
        IsMinOn (genObjective m n A y R) Set.univ θInf ∧
        Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θInf) ∧
        Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
        Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
          atTop (𝓝 0) := by
  intro R σ0 seq
  have hopA : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ0 : 0 < σ0 := by dsimp only [σ0]; rw [lassoSigma0_def]; positivity
  obtain ⟨θInf, sStar, hsp, hmin, hθ, hs, hres⟩ :=
    genConvex_tendsto_saddlePoint_of_exists_isMinOn hm hA y
      (groupLasso_isProper_ereal e lam) (groupLasso_convex_epigraph_ereal e hlam.le)
      (groupLasso_lowerSemicontinuous_ereal e lam) (exists_isMinOn_groupLasso m n hm A y e hlam hy)
      hρ0 hτ0 θ0 hs0
  have heq : ∀ k : ℕ,
      genConvexSeq m n A y (fun θ ↦ (groupLassoPenalty e lam θ : EReal)) ρ0
          (lassoSigma0 m (matOpNorm A) τ0) τ0 θ0 s0 k =
        groupLassoSeq m n A y e ((m : ℝ) * lam) ρ0
          (lassoSigma0 m (matOpNorm A) τ0) τ0 θ0 s0 k :=
    genConvexSeq_eq_groupLassoSeq hm A y e hlam.le hρ0 hσ0 hτ0 θ0 s0
  dsimp only [R, σ0, seq]
  exact ⟨θInf, sStar, hsp, hmin, by simpa only [heq] using hθ, by simpa only [heq] using hs,
    by simpa only [heq] using hres⟩

end GroupLassoConvergence

/-! ### 4. Strongly convex group elastic-net uniqueness and linear convergence -/

section GroupElasticNetConvergence

/-- **Unique global minimizer for group elastic-net logistic regression**:
for $0 < m$, $\lambda > 0$, $\alpha \in [0, 1)$, `genStrongObjective` with `groupElasticNetPenalty`
admits a unique global minimizer $\theta^*$. -/
theorem existsUnique_isMinOn_groupElasticNet (m n : ℕ) (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! θStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (genStrongObjective m n A y (groupElasticNetPenalty e α lam)) Set.univ θStar :=
  existsUnique_isMinOn_genStrongObjective m n hm A y (mul_pos hlam (sub_pos.mpr hα1))
    (strongConvexOn_groupElasticNetPenalty e hlam.le hα0)

/-- **Unique saddle point for group elastic-net logistic regression**:
for $0 < m$, $\lambda > 0$, $\alpha \in [0, 1)$, `genStrongLagrangian` with `groupElasticNetPenalty`
admits a unique saddle point $(\theta^*, s^*)$ on $\mathbb{R}^n \times [0, 1]^m$. -/
theorem existsUnique_isGenStrongSaddlePoint_groupElasticNet (m n : ℕ) (hm : 0 < m) {γ : Type*}
    [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)] (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      IsGenStrongSaddlePoint m n A y (groupElasticNetPenalty e α lam) p.1 p.2 :=
  existsUnique_isGenStrongSaddlePoint m n hm A y (mul_pos hlam (sub_pos.mpr hα1))
    (strongConvexOn_groupElasticNetPenalty e hlam.le hα0)

private lemma groupElasticNet_canonical_setup {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (θ0 : EuclideanSpace ℝ (Fin n))
    (s0 : EuclideanSpace ℝ (Fin m)) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    0 < lam * (1 - α) ∧ (m : ℝ) * (lam * (1 - α)) = lam2 ∧
      ∀ k : ℕ, genStrongSeq m n A y (groupElasticNetPenalty e α lam) ρ σ τ θ0 s0 k =
        groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0 k := by
  intro lam1 lam2 ρ σ τ
  have hopA : 0 < matOpNorm A := lt_of_le_of_ne (matOpNorm_nonneg A)
    (fun h0 ↦ hA ((matOpNorm_eq_zero_iff A).mp h0.symm))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hμ : 0 < lam * (1 - α) := mul_pos hlam (sub_pos.mpr hα1)
  have hlam2 : 0 < lam2 := by dsimp only [lam2]; positivity
  have hρ_mem := elasticNetContractRho_mem_Ioo hm hopA hlam2
  have hτ : 0 < τ := by
    dsimp only [τ]; rw [elasticNetTau_def]
    exact div_pos (sub_pos.mpr hρ_mem.2) (mul_pos hlam2 hρ_mem.1)
  exact ⟨hμ, by dsimp only [lam2]; ring,
    genStrongSeq_eq_groupElasticNetSeq A y e hlam.le hα0 hα1.le hτ θ0 s0⟩

/-- **Canonical linear convergence for explicit group elastic-net PDHG**
(`2_methodology.tex`, line 94):
$\frac{1}{2}\|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \bigl(\frac{1}{2}\|\theta^* -
\theta^{(0)}\|_2^2 + \frac{1}{\lambda_2} D_H(s^*, s^{(0)})\bigr)$. -/
theorem groupElasticNet_linear_convergence_canonical {m n : ℕ} (hm : 0 < m) {γ : Type*}
    [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y (groupElasticNetPenalty e α lam) θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let σ := elasticNetSigma ρ
    let τ := elasticNetTau lam2 ρ
    let seq := groupElasticNetSeq m n A y e lam1 lam2 ρ σ τ θ0 s0
    (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 ≤
      ρ ^ k * ((1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0) := by
  intro lam1 lam2 ρ σ τ seq
  obtain ⟨hμ, hlam2_eq, heq⟩ :=
    groupElasticNet_canonical_setup hm hA y e hlam hα0 hα1 θ0 s0
  have hlin := genStrong_linear_convergence_canonical hm hA y hμ
    (strongConvexOn_groupElasticNetPenalty e hlam.le hα0) hsp θ0 hs0 k
  dsimp only [lam1, lam2, ρ, σ, τ, seq] at hlam2_eq heq ⊢
  rw [hlam2_eq] at hlin
  simpa only [heq k] using hlin

/-- **Canonical $O(\log(1 / \varepsilon))$ iterate complexity for explicit group elastic-net PDHG**
(`2_methodology.tex`, lines 89 and 94). -/
theorem groupElasticNet_complexity_log_canonical {m n : ℕ} (hm : 0 < m) {γ : Type*} [Fintype γ]
    {κ : γ → Type*} [∀ g, Fintype (κ g)] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ} (hlam : 0 < lam)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {θStar : EuclideanSpace ℝ (Fin n)}
    {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y (groupElasticNetPenalty e α lam) θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let C0 := (1 / 2 : ℝ) * ‖θStar - θ0‖ ^ 2 + lam2⁻¹ * klBregmanDivReal m sStar s0
    let seq := groupElasticNetSeq m n A y e lam1 lam2 ρ
      (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    ∀ k : ℕ, Real.log ((C0 + 1) / ε) / (-Real.log ρ) ≤ (k : ℝ) →
      (1 / 2 : ℝ) * ‖θStar - (seq k).θCurr‖ ^ 2 < ε := by
  intro lam1 lam2 ρ C0 seq k hk
  obtain ⟨hμ, hlam2_eq, heq⟩ :=
    groupElasticNet_canonical_setup hm hA y e hlam hα0 hα1 θ0 s0
  have hcomp := genStrong_complexity_log_canonical hm hA y hμ
    (strongConvexOn_groupElasticNetPenalty e hlam.le hα0) hsp θ0 hs0 hε k
  dsimp only [lam1, lam2, ρ, C0, seq] at hlam2_eq heq hk ⊢
  rw [hlam2_eq] at hcomp
  simpa only [heq k] using hcomp hk

/-- **Iterate convergence and residual criterion for explicit group elastic-net PDHG**:
$\theta^{(k)} \to \theta^*$, $s^{(k)} \to s^*$, and
$\lim_{k \to \infty} \|A\theta^{(k)} - \nabla\psi(s^{(k)})\|_2 = 0$. -/
theorem groupElasticNet_tendsto_residual_zero_canonical {m n : ℕ} (hm : 0 < m) {γ : Type*}
    [Fintype γ] {κ : γ → Type*} [∀ g, Fintype (κ g)] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (y : EuclideanSpace ℝ (Fin m)) (e : Fin n ≃ Σ g : γ, κ g) {α lam : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hα1 : α < 1) {θStar : EuclideanSpace ℝ (Fin n)}
    {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenStrongSaddlePoint m n A y (groupElasticNetPenalty e α lam) θStar sStar)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let ρ := elasticNetContractRho m (matOpNorm A) lam2
    let seq := groupElasticNetSeq m n A y e lam1 lam2 ρ
      (elasticNetSigma ρ) (elasticNetTau lam2 ρ) θ0 s0
    Tendsto (fun k ↦ (seq k).θCurr) atTop (𝓝 θStar) ∧
      Tendsto (fun k ↦ (seq k).sCurr) atTop (𝓝 sStar) ∧
      Tendsto (fun k ↦ ‖A.toEuclideanLin (seq k).θCurr - gradPsi m (seq k).sCurr‖)
        atTop (𝓝 0) := by
  intro lam1 lam2 ρ seq
  obtain ⟨hμ, hlam2_eq, heq⟩ :=
    groupElasticNet_canonical_setup hm hA y e hlam hα0 hα1 θ0 s0
  have htend := genStrong_tendsto_residual_zero_canonical hm hA y hμ
    (strongConvexOn_groupElasticNetPenalty e hlam.le hα0) hsp θ0 hs0
  dsimp only [lam1, lam2, ρ, seq] at hlam2_eq heq ⊢
  rw [hlam2_eq] at htend
  simpa only [heq] using htend

end GroupElasticNetConvergence

/-! ### 5. Joint intended-domain non-vacuity witness ($m = 6, n = 4$, two size-2 groups) -/

section GroupWitness

/-- Partition of `Fin 4` into `Fin 2` groups of size `Fin 2`. -/
@[expose] def witnessGroupEquiv : Fin 4 ≃ Σ _ : Fin 2, Fin 2 :=
  finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd (Fin 2) (Fin 2)).symm

/-- Non-degenerate $6 \times 4$ design matrix across two groups of two features. -/
@[expose] noncomputable def witnessGroupMatrix : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 2 => 1
    | 2, 1 => 1
    | 2, 2 => -1
    | 2, 3 => 1
    | 3, 2 => 1
    | 3, 3 => -1
    | 4, _ => 1
    | 5, _ => -1
    | _, _ => 0

/-- Balanced binary label vector $y = (1, 0, 1, 0, 1, 0) \in \{0, 1\}^6$. -/
@[expose] noncomputable def witnessGroupLabels : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 0, 1, 0, 1, 0]

/-- Joint intended-domain non-vacuity witness for group lasso and group elastic-net logistic
regression on a genuine $m = 6, n = 4$ ($\gamma = \mathrm{Fin}\,2$, $\kappa(\_) = \mathrm{Fin}\,2$)
dataset, also verifying that `groupL21Norm` separates strictly from coordinate `l1Norm`
on `![3, 4, 0, 0]` (`5 ≠ 7`). -/
theorem nonVacuity_witness_groupLasso_and_groupElasticNet :
    witnessGroupMatrix ≠ 0 ∧
      0 < matOpNorm witnessGroupMatrix ∧
      groupL21Norm witnessGroupEquiv (WithLp.toLp 2 ![3, 4, 0, 0]) = 5 ∧
      l1Norm (WithLp.toLp 2 ![3, 4, 0, 0]) = 7 ∧
      (∃! p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 6),
        IsGenStrongSaddlePoint 6 4 witnessGroupMatrix witnessGroupLabels
          (groupElasticNetPenalty witnessGroupEquiv (1 / 2) 1) p.1 p.2) ∧
      (∃ (θE : EuclideanSpace ℝ (Fin 4)) (sE : EuclideanSpace ℝ (Fin 6)),
        IsGenStrongSaddlePoint 6 4 witnessGroupMatrix witnessGroupLabels
          (groupElasticNetPenalty witnessGroupEquiv (1 / 2) 1) θE sE ∧
        let lam1 : ℝ := (6 : ℝ) * 1 * (1 / 2)
        let lam2 : ℝ := (6 : ℝ) * 1 * (1 - 1 / 2)
        let ρ := elasticNetContractRho 6 (matOpNorm witnessGroupMatrix) lam2
        let σ := elasticNetSigma ρ
        let τ := elasticNetTau lam2 ρ
        let s0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
        ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ k : ℕ, (1 / 2 : ℝ) * ‖θE - (groupElasticNetSeq 6 4 witnessGroupMatrix
              witnessGroupLabels witnessGroupEquiv lam1 lam2 ρ σ τ 0 s0 k).θCurr‖ ^ 2 ≤
            ρ ^ k * ((1 / 2 : ℝ) * ‖θE - 0‖ ^ 2 +
              lam2⁻¹ * klBregmanDivReal 6 sE s0))) ∧
      (∃ (θG : EuclideanSpace ℝ (Fin 4)) (sG : EuclideanSpace ℝ (Fin 6)),
        IsGenSaddlePoint 6 4 witnessGroupMatrix witnessGroupLabels
          (fun θ ↦ (groupLassoPenalty witnessGroupEquiv 1 θ : EReal)) θG sG ∧
        let τ0 : ℝ := (2 * matOpNorm witnessGroupMatrix ^ 2)⁻¹
        let σ0 : ℝ := lassoSigma0 6 (matOpNorm witnessGroupMatrix) τ0
        let seq := groupLassoSeq 6 4 witnessGroupMatrix witnessGroupLabels witnessGroupEquiv
          6 (1 / 2) σ0 τ0 0 (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)))
        let w := lassoWeight (1 / 2) σ0 τ0
        ∀ N : ℕ, 0 < N →
          let W := ∑ k ∈ Finset.range N, w k
          let θBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).θCurr
          let sBar := W⁻¹ • ∑ k ∈ Finset.range N, w k • (seq (k + 1)).sCurr
          ((6 : ℝ) * ((N : ℝ) + ((Real.sqrt (1 + σ0) - 1) / 2) *
              ((N : ℝ) * ((N : ℝ) - 1)))) *
            (genLagrangianReal 6 4 witnessGroupMatrix witnessGroupLabels
                (fun θ ↦ (groupLassoPenalty witnessGroupEquiv 1 θ : EReal)) θBar sG -
              genLagrangianReal 6 4 witnessGroupMatrix witnessGroupLabels
                (fun θ ↦ (groupLassoPenalty witnessGroupEquiv 1 θ : EReal)) θG sBar) ≤
          (2 * τ0)⁻¹ * ‖θG - 0‖ ^ 2 +
            σ0⁻¹ * klBregmanDivReal 6 sG (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)))) := by
  have hA_ne : witnessGroupMatrix ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [witnessGroupMatrix] at h00
  have hopA : 0 < matOpNorm witnessGroupMatrix := lt_of_le_of_ne
    (matOpNorm_nonneg witnessGroupMatrix)
    (fun h0 ↦ hA_ne ((matOpNorm_eq_zero_iff witnessGroupMatrix).mp h0.symm))
  have hy : ∀ i : Fin 6, witnessGroupLabels i = 0 ∨ witnessGroupLabels i = 1 := by
    intro i; fin_cases i <;> simp [witnessGroupLabels]
  have hs0 : ∀ i : Fin 6, (WithLp.toLp 2 (fun _ : Fin 6 ↦ (1 / 2 : ℝ))) i ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hgl : groupL21Norm witnessGroupEquiv (WithLp.toLp 2 ![3, 4, 0, 0]) = 5 := by
    rw [groupL21Norm_def, Fin.sum_univ_two]
    have hnorm0 : ‖groupEquiv witnessGroupEquiv (WithLp.toLp 2 ![3, 4, 0, 0]) 0‖ = 5 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      have h00 : witnessGroupEquiv.symm ⟨0, 0⟩ = 0 := by decide
      have h01 : witnessGroupEquiv.symm ⟨0, 1⟩ = 1 := by decide
      simp only [groupEquiv_apply, h00, h01]
      norm_num
    have hnorm1 : ‖groupEquiv witnessGroupEquiv (WithLp.toLp 2 ![3, 4, 0, 0]) 1‖ = 0 := by
      rw [norm_eq_zero]
      ext j
      fin_cases j
      · have h10 : witnessGroupEquiv.symm ⟨1, 0⟩ = 2 := by decide
        simp [groupEquiv_apply, h10]
      · have h11 : witnessGroupEquiv.symm ⟨1, 1⟩ = 3 := by decide
        simp [groupEquiv_apply, h11]
    rw [hnorm0, hnorm1, add_zero]
  have hl1 : l1Norm (WithLp.toLp 2 ![3, 4, 0, 0]) = 7 := by
    rw [l1Norm_def, Fin.sum_univ_four]
    norm_num
  have huniq := existsUnique_isGenStrongSaddlePoint_groupElasticNet 6 4 (by norm_num)
    witnessGroupMatrix witnessGroupLabels witnessGroupEquiv (α := (1 / 2 : ℝ)) (lam := (1 : ℝ))
    zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨⟨θE, sE⟩, hspE, huniq_all⟩ := huniq
  dsimp only at hspE
  have huniq' : ∃! p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 6),
      IsGenStrongSaddlePoint 6 4 witnessGroupMatrix witnessGroupLabels
        (groupElasticNetPenalty witnessGroupEquiv (1 / 2) 1) p.1 p.2 :=
    ⟨(θE, sE), hspE, huniq_all⟩
  have hlam2 : 0 < (6 : ℝ) * 1 * (1 - 1 / 2) := by norm_num
  have hρ_mem := elasticNetContractRho_mem_Ioo (m := 6) (by norm_num) hopA hlam2
  have hel_conv := fun k : ℕ ↦
    groupElasticNet_linear_convergence_canonical (by norm_num) hA_ne witnessGroupLabels
      witnessGroupEquiv zero_lt_one (by norm_num) (by norm_num) hspE 0 hs0 k
  obtain ⟨θG, sG, hspG⟩ := exists_isGenSaddlePoint_groupLasso 6 4 (by norm_num)
    witnessGroupMatrix witnessGroupLabels witnessGroupEquiv (lam := (1 : ℝ)) zero_lt_one hy
  let τ0 : ℝ := (2 * matOpNorm witnessGroupMatrix ^ 2)⁻¹
  let σ0 : ℝ := lassoSigma0 6 (matOpNorm witnessGroupMatrix) τ0
  have hτ0 : 0 < τ0 := by positivity
  have hσ0 : 0 < σ0 := by dsimp only [σ0]; rw [lassoSigma0_def]; positivity
  have hstepG : τ0 * σ0 * matOpNorm witnessGroupMatrix ^ 2 ≤ 4 / (6 : ℝ) := by
    dsimp only [σ0]
    rw [lassoSigma0_def]
    field_simp [hτ0.ne', hopA.ne']
    norm_num
  have hgroup_sub := fun (N : ℕ) (hN : 0 < N) ↦
    groupLasso_sublinear_rate_bound (by norm_num) witnessGroupMatrix witnessGroupLabels
      witnessGroupEquiv (lam := (1 : ℝ)) (ρ0 := (1 / 2 : ℝ)) zero_le_one (by norm_num)
      hσ0 hτ0 hstepG 0 hs0 hspG N hN
  refine ⟨hA_ne, hopA, hgl, hl1, huniq', ⟨θE, sE, hspE, hρ_mem, hel_conv⟩, ⟨θG, sG, hspG, ?_⟩⟩
  dsimp only
  intro N hN
  have hG := hgroup_sub N hN
  dsimp only at hG
  simpa only [Nat.cast_ofNat, mul_one] using hG

end GroupWitness

end Papers.arxiv_2111_15426
