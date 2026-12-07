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
public import Papers.arxiv_2106_01660.ExploreThenCommit
public import Papers.arxiv_2106_01660.LeastSquares
public import Papers.arxiv_2106_01660.SphericalMoments
public import Papers.arxiv_2106_01660.WarmStart
import Papers.arxiv_2106_01660.SubspaceConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bandit Phase Retrieval: Warm-Start Subspace Estimation, Gram–Schmidt Projections, and Bad Events

This module builds the $\theta_\star$-free subspace least-squares estimator, explicit
Gram–Schmidt orthogonal projections, stage batch lengths, bad noise-block events (global and
prefix-filtered), measure-preserving coordinate updates, and harmonic batch-length bounds used in
the causal execution and proof of Section 5 (``, ``) of
*Bandit Phase Retrieval* (`arXiv:2106.01660v2`).

## Main declarations

- `warmEffTau`, `warmRefEstimator`, `warmSubspaceEstimator`, `warmSubspaceEstimator_error_le`:
  effective warm-start threshold $\tau / \sqrt{2}$ and 2D-reduced subspace constrained
  least-squares estimator with $\ell^2$ noise error bound.
- `gramSchmidtProj`, `warmSampleDir`, `warmListNormSqSum`, `warmListNormalizedVec`,
  `IsWarmOrthoList`, `warmStageSubBlockLen`, `warmStageBatchLen`, `rewardAt`, `warmExtractBlockAvg`:
  explicit Gram–Schmidt orthogonal projection, pairwise-orthogonal list invariant, stage lengths,
  and empirical block-average extractor.
- `badNoiseSeqBlock`, `badNoiseSeqUnion`, `badNoiseUpTo`, `measureReal_badNoiseSeqUnion_le`,
  `warmExtractBlockAvg_bound_of_not_badUpTo`, `warmExtractBlockAvg_bound_of_not_bad`,
  `goodWarmSeedSet`: global and prefix-restricted bad-noise union bounds and well-aligned seed sets.
- `warmConst`, `warmConst_pos`, `sum_warmStageBatchLen_le`: harmonic sum bound establishing the
  $O(d^2 \log n \log d / r^4)$ batch-length budget.

## Source correspondence

- `rank-1.tex`, Section 5 (lines 434–606).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Effective Threshold and 2D Subspace Constrained Least-Squares Estimator -/

/-- Effective stage threshold $\tau_0 = \mathrm{warmTau}(r / \sqrt{2}, d) = \tau / \sqrt{2}$. -/
noncomputable def warmEffTau (r : ℝ) (d : ℕ) : ℝ := warmTau (r / Real.sqrt 2) d

/-- Definitional equality for `warmEffTau`. -/
lemma warmEffTau_def (r : ℝ) (d : ℕ) : warmEffTau r d = warmTau (r / Real.sqrt 2) d := rfl

/-- Positivity of `warmEffTau r d` for $r > 0$ and $d > 0$. -/
lemma warmEffTau_pos {r : ℝ} {d : ℕ} (hr : 0 < r) (hd : 0 < d) : 0 < warmEffTau r d :=
  warmTau_pos (div_pos hr (Real.sqrt_pos.mpr zero_lt_two)) hd

/-- Formula $\tau_0^2 = r^2 / (2d)$. -/
lemma warmEffTau_sq (r : ℝ) (d : ℕ) : warmEffTau r d ^ 2 = r ^ 2 / (2 * (d : ℝ)) := by
  rw [warmEffTau_def, warmTau_sq, div_pow, Real.sq_sqrt zero_le_two, div_div]

/-- Identity $\tau_0^2 = \tau^2 / 2$. -/
lemma warmEffTau_sq_eq_half (r : ℝ) (d : ℕ) : warmEffTau r d ^ 2 = warmTau r d ^ 2 / 2 := by
  rw [warmEffTau_sq, warmTau_sq]
  ring

/-- First standard basis vector $e_0 \in \mathbb{R}^2$. -/
noncomputable def e0_fin2 : EuclideanSpace ℝ (Fin 2) := stdBasisVec 2 ⟨0, by decide⟩

/-- Second standard basis vector $e_1 \in \mathbb{R}^2$. -/
noncomputable def e1_fin2 : EuclideanSpace ℝ (Fin 2) := stdBasisVec 2 ⟨1, by decide⟩

/-- Orthogonality of `e0_fin2` and `e1_fin2`. -/
lemma inner_e0_e1_fin2 : ⟪e0_fin2, e1_fin2⟫_ℝ = 0 := by simp [e0_fin2, e1_fin2]

/-- Unit norm of `e0_fin2`. -/
lemma norm_e0_fin2 : ‖e0_fin2‖ = 1 := norm_stdBasisVec 2 ⟨0, by decide⟩

/-- Unit norm of `e1_fin2`. -/
lemma norm_e1_fin2 : ‖e1_fin2‖ = 1 := norm_stdBasisVec 2 ⟨1, by decide⟩

/-- Fixed 2D half-ball constraint set $\{\phi \in \mathbb{B}^2_1 \mid 0 \le \langle e_0, \phi
\rangle\}$ for the subspace least-squares subproblem. -/
noncomputable def warmRefConstraintSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  clsConstraintSet e0_fin2 1 0

/-- Compactness of `warmRefConstraintSet`. -/
lemma isCompact_warmRefConstraintSet : IsCompact warmRefConstraintSet :=
  isCompact_clsConstraintSet e0_fin2 1 0

/-- Nonemptiness of `warmRefConstraintSet`. -/
lemma warmRefConstraintSet_nonempty : warmRefConstraintSet.Nonempty :=
  ⟨0, mem_clsConstraintSet_iff.mpr ⟨by simp, by simp⟩⟩

/-- Fixed 2D 3-action design on standard basis vectors $e_0, e_1 \in \mathbb{R}^2$. -/
noncomputable def warmRefBatchDesign : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  warmBatchDesign 1 e0_fin2 e1_fin2

/-- Measurable 2D constrained least-squares estimator on `warmRefConstraintSet` from the $3$
block-average rewards. -/
noncomputable def warmRefEstimator (X : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  measurableLeastSquaresEstimator warmRefConstraintSet warmRefBatchDesign X

/-- Definitional equality for `warmRefEstimator`. -/
lemma warmRefEstimator_def (X : Fin 3 → ℝ) :
    warmRefEstimator X =
      measurableLeastSquaresEstimator warmRefConstraintSet warmRefBatchDesign X := rfl

/-- Measurability of `warmRefEstimator`. -/
@[fun_prop] lemma measurable_warmRefEstimator : Measurable warmRefEstimator :=
  measurable_measurableLeastSquaresEstimator warmRefConstraintSet warmRefBatchDesign

/-- Optimality of `warmRefEstimator` over `warmRefConstraintSet`. -/
lemma isLeastSquaresEstimator_warmRefEstimator (X : Fin 3 → ℝ) :
    IsLeastSquaresEstimator warmRefConstraintSet warmRefBatchDesign X (warmRefEstimator X) :=
  isLeastSquaresEstimator_measurableLeastSquaresEstimator isCompact_warmRefConstraintSet
    warmRefConstraintSet_nonempty warmRefBatchDesign X

/-- Subspace constrained least-squares estimator in $\mathrm{span}\{u, v\} \subseteq \mathbb{R}^d$
from the $3$ block-average rewards $X \in \mathbb{R}^3$. -/
noncomputable def warmSubspaceEstimator {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (X : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let φ := warmRefEstimator X
  ⟪e0_fin2, φ⟫_ℝ • u + ⟪e1_fin2, φ⟫_ℝ • v

/-- Definitional equality for `warmSubspaceEstimator`. -/
lemma warmSubspaceEstimator_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (X : Fin 3 → ℝ) :
    warmSubspaceEstimator u v X =
      ⟪e0_fin2, warmRefEstimator X⟫_ℝ • u + ⟪e1_fin2, warmRefEstimator X⟫_ℝ • v := rfl

private lemma inner_ortho_combination {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (a b : ℝ) :
    ⟪u, a • u + b • v⟫_ℝ = a ∧ ⟪v, a • u + b • v⟫_ℝ = b ∧ ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huv]; ring,
    by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u v, huv, real_inner_self_eq_norm_sq, hv]; ring,
    by rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu, hv, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      huv]; ring⟩

private lemma inner_warmBatchDesign_one_eq_ref {d : ℕ} (u v θ : EuclideanSpace ℝ (Fin d))
    (t : Fin 3) :
    ⟪warmBatchDesign 1 u v t, θ⟫_ℝ =
      ⟪warmRefBatchDesign t, ⟪u, θ⟫_ℝ • e0_fin2 + ⟪v, θ⟫_ℝ • e1_fin2⟫_ℝ := by
  have he := inner_ortho_combination norm_e0_fin2 norm_e1_fin2 inner_e0_e1_fin2 ⟪u, θ⟫_ℝ ⟪v, θ⟫_ℝ
  rw [warmRefBatchDesign, warmBatchDesign_def, warmBatchDesign_def]
  split_ifs
  · rw [inner_warmPlusAction_left, inner_warmPlusAction_left, he.1, he.2.1]
  · rw [inner_warmMinusAction_left, inner_warmMinusAction_left, he.1, he.2.1]
  · rw [he.2.1]

/-- Deterministic $3$-action phase-retrieval error bound for `warmSubspaceEstimator u v X` in
terms of the $3$ noise averages $\eta_0, \eta_1, \eta_2$. -/
theorem warmSubspaceEstimator_error_le {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ euclideanSphere d 1)
    (hv : v ∈ euclideanSphere d 1) (huv : ⟪u, v⟫_ℝ = 0)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ_norm : ‖θ‖ ≤ 1) (hu_θ : 0 ≤ ⟪u, θ⟫_ℝ)
    {X η : Fin 3 → ℝ}
    (hX : ∀ t : Fin 3, X t = ⟪warmBatchDesign 1 u v t, θ⟫_ℝ ^ 2 + η t) :
    let θ_hat := warmSubspaceEstimator u v X
    0 ≤ ⟪u, θ_hat⟫_ℝ ∧
      ⟪warmPlusAction u v, θ - θ_hat⟫_ℝ ^ 2 * ⟪warmPlusAction u v, θ + θ_hat⟫_ℝ ^ 2 +
        ⟪warmMinusAction u v, θ - θ_hat⟫_ℝ ^ 2 * ⟪warmMinusAction u v, θ + θ_hat⟫_ℝ ^ 2 +
        ⟪v, θ - θ_hat⟫_ℝ ^ 2 * ⟪v, θ + θ_hat⟫_ℝ ^ 2 ≤
      4 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) := by
  intro θ_hat
  have hu1 : ‖u‖ = 1 := mem_euclideanSphere_iff.mp hu
  have hv1 : ‖v‖ = 1 := mem_euclideanSphere_iff.mp hv
  let φ_hat := warmRefEstimator X
  have hLS := isLeastSquaresEstimator_warmRefEstimator X
  have h_ortho_hat := inner_ortho_combination hu1 hv1 huv ⟪e0_fin2, φ_hat⟫_ℝ ⟪e1_fin2, φ_hat⟫_ℝ
  have hu_hat : 0 ≤ ⟪u, θ_hat⟫_ℝ := by
    dsimp only [θ_hat]
    rw [warmSubspaceEstimator_def, h_ortho_hat.1]
    simpa using (mem_clsConstraintSet_iff.mp hLS.1).2
  let φ_star : EuclideanSpace ℝ (Fin 2) := ⟪u, θ⟫_ℝ • e0_fin2 + ⟪v, θ⟫_ℝ • e1_fin2
  have h_ortho_star := inner_ortho_combination norm_e0_fin2 norm_e1_fin2 inner_e0_e1_fin2
    ⟪u, θ⟫_ℝ ⟪v, θ⟫_ℝ
  have h_bessel : ⟪u, θ⟫_ℝ ^ 2 + ⟪v, θ⟫_ℝ ^ 2 ≤ ‖θ‖ ^ 2 := by
    have h0 : 0 ≤ ‖θ - (⟪u, θ⟫_ℝ • u + ⟪v, θ⟫_ℝ • v)‖ ^ 2 := sq_nonneg _
    have h_ip : ⟪θ, ⟪u, θ⟫_ℝ • u + ⟪v, θ⟫_ℝ • v⟫_ℝ = ⟪u, θ⟫_ℝ ^ 2 + ⟪v, θ⟫_ℝ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm θ u, real_inner_comm θ v]
      ring
    rw [norm_sub_sq_real, h_ip,
      (inner_ortho_combination hu1 hv1 huv ⟪u, θ⟫_ℝ ⟪v, θ⟫_ℝ).2.2] at h0
    linarith
  have hφ_star_mem : φ_star ∈ warmRefConstraintSet := by
    rw [warmRefConstraintSet, mem_clsConstraintSet_iff]
    have hnorm_sq : ‖φ_star‖ ^ 2 ≤ 1 ^ 2 := by
      rw [h_ortho_star.2.2]
      exact h_bessel.trans (pow_le_pow_left₀ (norm_nonneg θ) hθ_norm 2)
    refine ⟨(abs_le_of_sq_le_sq' hnorm_sq zero_le_one).2, ?_⟩
    rw [h_ortho_star.1]
    simpa using hu_θ
  have h_loss_hat_eq : leastSquaresLoss (warmBatchDesign 1 u v) X θ_hat =
      leastSquaresLoss warmRefBatchDesign X φ_hat := by
    rw [leastSquaresLoss_def, leastSquaresLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_warmBatchDesign_one_eq_ref u v θ_hat t]
    dsimp only [θ_hat, φ_hat]
    rw [warmSubspaceEstimator_def, h_ortho_hat.1, h_ortho_hat.2.1,
      ← inner_warmBatchDesign_one_eq_ref e0_fin2 e1_fin2 φ_hat t]
    rfl
  have h_loss_star_eq : leastSquaresLoss (warmBatchDesign 1 u v) X θ =
      leastSquaresLoss warmRefBatchDesign X φ_star := by
    rw [leastSquaresLoss_def, leastSquaresLoss_def]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_warmBatchDesign_one_eq_ref u v θ t]
  have h_loss_le : leastSquaresLoss (warmBatchDesign 1 u v) X θ_hat ≤
      leastSquaresLoss (warmBatchDesign 1 u v) X θ := by
    rw [h_loss_hat_eq, h_loss_star_eq]
    exact hLS.2 φ_star hφ_star_mem
  have h_basic := phaseRetrievalError_le_two_mul_sum_noise_of_loss_le
    (warmBatchDesign 1 u v) X η θ θ_hat hX h_loss_le
  rw [phaseRetrievalError_def, Fin.sum_univ_three, Fin.sum_univ_three] at h_basic
  change ⟪warmPlusAction u v, θ_hat - θ⟫_ℝ ^ 2 * ⟪warmPlusAction u v, θ_hat + θ⟫_ℝ ^ 2 +
      ⟪warmMinusAction u v, θ_hat - θ⟫_ℝ ^ 2 * ⟪warmMinusAction u v, θ_hat + θ⟫_ℝ ^ 2 +
      ⟪v, θ_hat - θ⟫_ℝ ^ 2 * ⟪v, θ_hat + θ⟫_ℝ ^ 2 ≤
    2 * (η 0 * (⟪warmPlusAction u v, θ_hat - θ⟫_ℝ * ⟪warmPlusAction u v, θ_hat + θ⟫_ℝ) +
      η 1 * (⟪warmMinusAction u v, θ_hat - θ⟫_ℝ * ⟪warmMinusAction u v, θ_hat + θ⟫_ℝ) +
      η 2 * (⟪v, θ_hat - θ⟫_ℝ * ⟪v, θ_hat + θ⟫_ℝ)) at h_basic
  refine ⟨hu_hat, ?_⟩
  rw [← neg_sub θ_hat θ, inner_neg_right, inner_neg_right, inner_neg_right,
    neg_sq, neg_sq, neg_sq, add_comm θ θ_hat]
  nlinarith [sq_nonneg (2 * η 0 - ⟪warmPlusAction u v, θ_hat - θ⟫_ℝ *
      ⟪warmPlusAction u v, θ_hat + θ⟫_ℝ),
    sq_nonneg (2 * η 1 - ⟪warmMinusAction u v, θ_hat - θ⟫_ℝ *
      ⟪warmMinusAction u v, θ_hat + θ⟫_ℝ),
    sq_nonneg (2 * η 2 - ⟪v, θ_hat - θ⟫_ℝ * ⟪v, θ_hat + θ⟫_ℝ)]

/-! ### 2. Explicit Gram–Schmidt Projection, Orthogonality, and Stage Batch Lengths -/

/-- Explicit Gram–Schmidt orthogonal projection
$x - \sum_{w \in E} \frac{\langle w, x \rangle}{\|w\|^2} w$. -/
noncomputable def gramSchmidtProj {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (E.map (fun w ↦ (⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w)).sum

/-- Definitional equality for `gramSchmidtProj`. -/
lemma gramSchmidtProj_def {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    gramSchmidtProj E x = x - (E.map (fun w ↦ (⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w)).sum := rfl

/-- Evaluation of `gramSchmidtProj` on the empty list. -/
@[simp] lemma gramSchmidtProj_nil {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gramSchmidtProj [] x = x := by
  simp [gramSchmidtProj]

/-- Evaluation of `gramSchmidtProj` on a cons list. -/
lemma gramSchmidtProj_cons {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (E : List (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    gramSchmidtProj (w :: E) x = gramSchmidtProj E x - (⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w := by
  simp only [gramSchmidtProj, List.map_cons, List.sum_cons]
  abel

/-- Measurability of `gramSchmidtProj E`. -/
@[fun_prop] lemma measurable_gramSchmidtProj {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) :
    Measurable (gramSchmidtProj E) := by
  induction E with
  | nil =>
    have h0 : gramSchmidtProj ([] : List (EuclideanSpace ℝ (Fin d))) = id := by
      ext x; simp
    rw [h0]
    exact measurable_id
  | cons w L ih =>
    rw [funext (gramSchmidtProj_cons w L)]
    exact ih.sub (((continuous_const.inner continuous_id).measurable.div_const _).smul_const w)

/-- Sampled direction in $\mathrm{span}(E)^\perp \cap \mathbb{S}^{d-1}_1$ from a Gaussian vector
$z \in \mathbb{R}^d$. -/
noncomputable def warmSampleDir {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sphereProj d 1 (gramSchmidtProj E z)

/-- Definitional equality for `warmSampleDir`. -/
lemma warmSampleDir_def {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    warmSampleDir E z = sphereProj d 1 (gramSchmidtProj E z) := rfl

/-- `warmSampleDir E z` always lies in $\mathbb{B}^d_1$. -/
lemma warmSampleDir_mem_euclideanBall {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : warmSampleDir E z ∈ euclideanBall d 1 := by
  rw [warmSampleDir_def]
  exact sphereProj_one_mem_euclideanBall _

/-- Sum of squared norms $\sum_{w \in E} \|w\|^2$ of the list $E$. -/
noncomputable def warmListNormSqSum {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (E.map (fun w ↦ ‖w‖ ^ 2)).sum

/-- Definitional equality for `warmListNormSqSum`. -/
lemma warmListNormSqSum_def {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) :
    warmListNormSqSum E = (E.map (fun w ↦ ‖w‖ ^ 2)).sum := rfl

/-- `warmListNormSqSum` on `[]` equals `0`. -/
@[simp] lemma warmListNormSqSum_nil {d : ℕ} :
    warmListNormSqSum ([] : List (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [warmListNormSqSum]

/-- `warmListNormSqSum` on `w :: E`. -/
@[simp] lemma warmListNormSqSum_cons {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (E : List (EuclideanSpace ℝ (Fin d))) :
    warmListNormSqSum (w :: E) = ‖w‖ ^ 2 + warmListNormSqSum E := by
  simp [warmListNormSqSum]

/-- Normalized direction $\mathrm{sphereProj}(d, 1, \sum_{w \in E} w)$ of the list $E$. -/
noncomputable def warmListNormalizedVec {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := sphereProj d 1 E.sum

/-- Definitional equality for `warmListNormalizedVec`. -/
lemma warmListNormalizedVec_def {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) :
    warmListNormalizedVec E = sphereProj d 1 E.sum := rfl

/-- `warmListNormalizedVec E` always lies in $\mathbb{B}^d_1$. -/
lemma warmListNormalizedVec_mem_euclideanBall {d : ℕ} (E : List (EuclideanSpace ℝ (Fin d))) :
    warmListNormalizedVec E ∈ euclideanBall d 1 := by
  rw [warmListNormalizedVec_def]
  exact sphereProj_one_mem_euclideanBall _

/-- Deterministic pairwise-orthogonality and norm-threshold invariant on the list $E$. -/
def IsWarmOrthoList {d : ℕ} (τ : ℝ) (E : List (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ w ∈ E, τ ^ 2 ≤ ‖w‖ ^ 2) ∧ (∀ w ∈ E, w ≠ 0) ∧ E.Pairwise (fun w₁ w₂ ↦ ⟪w₁, w₂⟫_ℝ = 0)

/-- Logical equivalence for `IsWarmOrthoList`. -/
@[simp, grind =] lemma isWarmOrthoList_iff {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} :
    IsWarmOrthoList τ E ↔
      (∀ w ∈ E, τ ^ 2 ≤ ‖w‖ ^ 2) ∧ (∀ w ∈ E, w ≠ 0) ∧
        E.Pairwise (fun w₁ w₂ ↦ ⟪w₁, w₂⟫_ℝ = 0) :=
  Iff.rfl

/-- An orthogonal list of nonzero vectors is duplicate-free. -/
lemma IsWarmOrthoList.nodup {d : ℕ} {τ : ℝ} {E : List (EuclideanSpace ℝ (Fin d))}
    (hE : IsWarmOrthoList τ E) : E.Nodup := by
  rw [isWarmOrthoList_iff] at hE
  rw [List.Nodup]
  exact hE.2.2.imp_of_mem fun {w₁ w₂} hw₁ _ h0 heq ↦ by
    subst heq
    exact hE.2.1 w₁ hw₁ (inner_self_eq_zero.mp h0)

/-- Distinct elements of `E.toFinset` are orthogonal under `IsWarmOrthoList`. -/
lemma IsWarmOrthoList.pairwise_toFinset {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} (hE : IsWarmOrthoList τ E) :
    ∀ w₁ ∈ E.toFinset, ∀ w₂ ∈ E.toFinset, w₁ ≠ w₂ → ⟪w₁, w₂⟫_ℝ = 0 := by
  rw [isWarmOrthoList_iff] at hE
  intro w₁ hw₁ w₂ hw₂ hne
  have : Std.Symm (fun u v : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ = 0) :=
    ⟨fun u v h ↦ by rwa [real_inner_comm]⟩
  exact hE.2.2.forall (List.mem_toFinset.mp hw₁) (List.mem_toFinset.mp hw₂) hne

/-- `gramSchmidtProj E x` coincides with Mathlib's orthogonal projection onto
$\mathrm{span}(E)^\perp$. -/
lemma IsWarmOrthoList.gramSchmidtProj_eq_starProjection {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} (hE : IsWarmOrthoList τ E)
    (x : EuclideanSpace ℝ (Fin d)) :
    gramSchmidtProj E x =
      (Submodule.span ℝ (E.toFinset : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection x := by
  classical
  have hstar := (starProjection_orthogonal_span_eq_sub_sum E.toFinset hE.pairwise_toFinset
    (fun w hw ↦ (isWarmOrthoList_iff.mp hE).2.1 w (List.mem_toFinset.mp hw)) x).1
  rw [hstar, gramSchmidtProj_def, List.sum_toFinset _ hE.nodup]

/-- `gramSchmidtProj E x` is orthogonal to every vector in $E$. -/
lemma IsWarmOrthoList.inner_gramSchmidtProj_eq_zero {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} (hE : IsWarmOrthoList τ E)
    (x : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ E) :
    ⟪w, gramSchmidtProj E x⟫_ℝ = 0 := by
  classical
  rw [hE.gramSchmidtProj_eq_starProjection x]
  let W := Submodule.span ℝ (E.toFinset : Set (EuclideanSpace ℝ (Fin d)))
  exact (Submodule.mem_orthogonal W _).mp (Wᗮ.orthogonalProjectionOnto x).2 w
    (Submodule.subset_span (List.mem_toFinset.mpr hw))

/-- `warmSampleDir E x` is orthogonal to every vector in $E$. -/
lemma IsWarmOrthoList.inner_warmSampleDir_eq_zero {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} (hE : IsWarmOrthoList τ E)
    (x : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ E) :
    ⟪w, warmSampleDir E x⟫_ℝ = 0 := by
  rw [warmSampleDir_def, sphereProj_def, real_inner_smul_right,
    hE.inner_gramSchmidtProj_eq_zero x hw, mul_zero]

/-- `warmListNormalizedVec E` and `warmSampleDir E x` are orthogonal. -/
lemma IsWarmOrthoList.inner_warmListNormalizedVec_warmSampleDir {d : ℕ} {τ : ℝ}
    {E : List (EuclideanSpace ℝ (Fin d))} (hE : IsWarmOrthoList τ E)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪warmListNormalizedVec E, warmSampleDir E x⟫_ℝ = 0 := by
  classical
  have hsum : E.sum = ∑ w ∈ E.toFinset, w := by
    simpa using (List.sum_toFinset (fun w ↦ w) hE.nodup).symm
  rw [warmListNormalizedVec_def, sphereProj_def, real_inner_smul_left, hsum, sum_inner,
    Finset.sum_eq_zero (fun w hw ↦ hE.inner_warmSampleDir_eq_zero x (List.mem_toFinset.mp hw)),
    mul_zero]

/-- A vector `sphereProj d 1 y` with norm at least $1/2$ lies on $\mathbb{S}^{d-1}_1$. -/
lemma norm_sphereProj_eq_one_of_half_le {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (h : (1 / 2 : ℝ) ≤ ‖sphereProj d 1 y‖) : sphereProj d 1 y ∈ euclideanSphere d 1 := by
  have hy : y ≠ 0 := fun h0 ↦ by rw [h0, sphereProj_zero, norm_zero] at h; norm_num at h
  exact sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one hy

/-- Bridge converting `List` aggregates on an orthogonal list $E$ to `Finset` aggregates on
`E.toFinset`. -/
lemma list_toFinset_bridge {d : ℕ} {τ : ℝ} {E : List (EuclideanSpace ℝ (Fin d))}
    (hE : IsWarmOrthoList τ E) :
    E.toFinset.card = E.length ∧ E.sum = warmSumVec E.toFinset ∧
      warmListNormalizedVec E = warmNormalizedVec E.toFinset ∧
      warmListNormSqSum E = ∑ w ∈ E.toFinset, ‖w‖ ^ 2 := by
  classical
  have hnodup := hE.nodup
  have hsum : E.sum = ∑ w ∈ E.toFinset, w := by
    simpa using (List.sum_toFinset (fun w ↦ w) hnodup).symm
  refine ⟨List.toFinset_card_of_nodup hnodup, hsum, ?_, ?_⟩
  · rw [warmListNormalizedVec_def, warmNormalizedVec_def, warmSumVec_def, hsum]
  · rw [warmListNormSqSum_def, ← List.sum_toFinset (fun w ↦ ‖w‖ ^ 2) hnodup]

/-- Sub-block length $m_k$ for stage $k$ of the warm-start phase. -/
noncomputable def warmStageSubBlockLen (r : ℝ) (d n k : ℕ) : ℕ :=
  if k = 0 then 8 * warmFirstBatchSize r d n else 96 * warmIterBatchSize r d n k

/-- Definitional equality for `warmStageSubBlockLen`. -/
lemma warmStageSubBlockLen_def (r : ℝ) (d n k : ℕ) :
    warmStageSubBlockLen r d n k =
      if k = 0 then 8 * warmFirstBatchSize r d n else 96 * warmIterBatchSize r d n k := rfl

/-- Total batch length $B_k$ ($m_0$ for $k = 0$, $3 m_k$ for $k \ge 1$) for stage $k$. -/
noncomputable def warmStageBatchLen (r : ℝ) (d n k : ℕ) : ℕ :=
  if k = 0 then warmStageSubBlockLen r d n 0 else 3 * warmStageSubBlockLen r d n k

/-- Definitional equality for `warmStageBatchLen`. -/
lemma warmStageBatchLen_def (r : ℝ) (d n k : ℕ) :
    warmStageBatchLen r d n k =
      if k = 0 then warmStageSubBlockLen r d n 0 else 3 * warmStageSubBlockLen r d n k := rfl

/-- Positivity of `warmStageSubBlockLen r d n k`. -/
lemma warmStageSubBlockLen_pos {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 1 ≤ n)
    (k : ℕ) : 0 < warmStageSubBlockLen r d n k := by
  rw [warmStageSubBlockLen_def]
  split_ifs with hk
  · exact Nat.mul_pos (by omega) (warmFirstBatchSize_pos hr hd hn)
  · exact Nat.mul_pos (by omega) (warmIterBatchSize_pos hr hd hn (Nat.pos_of_ne_zero hk))

/-- Positivity of `warmStageBatchLen r d n k`. -/
lemma warmStageBatchLen_pos {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 1 ≤ n) (k : ℕ) :
    0 < warmStageBatchLen r d n k := by
  rw [warmStageBatchLen_def]
  split_ifs
  · exact warmStageSubBlockLen_pos hr hd hn 0
  · exact Nat.mul_pos (by omega) (warmStageSubBlockLen_pos hr hd hn k)

/-- Totalized reward lookup returning `rewards ⟨t, h⟩` when $t < n$ and $0$ otherwise. -/
def rewardAt {n : ℕ} (rewards : Fin n → ℝ) (t : ℕ) : ℝ :=
  if h : t < n then rewards ⟨t, h⟩ else 0

/-- Definitional equality for `rewardAt`. -/
lemma rewardAt_def {n : ℕ} (rewards : Fin n → ℝ) (t : ℕ) :
    rewardAt rewards t = if h : t < n then rewards ⟨t, h⟩ else 0 := rfl

/-- Measurability of `rewards ↦ rewardAt rewards t`. -/
@[fun_prop] lemma measurable_rewardAt {n : ℕ} (t : ℕ) :
    Measurable (fun rewards : Fin n → ℝ ↦ rewardAt rewards t) := by
  simp only [rewardAt_def]
  split_ifs with h
  · exact measurable_pi_apply (⟨t, h⟩ : Fin n)
  · exact measurable_const

/-- Empirical block-average extractor returning the $3$ sub-block averages of length $m_k$ starting
at round $t_0$. -/
noncomputable def warmExtractBlockAvg (r : ℝ) (d n k t₀ : ℕ)
    (rewards : Fin n → ℝ) (b : Fin 3) : ℝ :=
  let m := warmStageSubBlockLen r d n k
  (1 / (m : ℝ)) * ∑ i : Fin m, rewardAt rewards (t₀ + b.val * m + i.val)

/-- Definitional equality for `warmExtractBlockAvg`. -/
lemma warmExtractBlockAvg_def (r : ℝ) (d n k t₀ : ℕ) (rewards : Fin n → ℝ) (b : Fin 3) :
    warmExtractBlockAvg r d n k t₀ rewards b =
      let m := warmStageSubBlockLen r d n k
      (1 / (m : ℝ)) * ∑ i : Fin m, rewardAt rewards (t₀ + b.val * m + i.val) := rfl

/-- Measurability of `warmExtractBlockAvg r d n k t₀`. -/
@[fun_prop] lemma measurable_warmExtractBlockAvg (r : ℝ) (d n k t₀ : ℕ) :
    Measurable (warmExtractBlockAvg r d n k t₀) :=
  Measurable.of_eval fun _ ↦
    measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ measurable_rewardAt _)

/-! ### 3. Bad Noise-Block Events (Global and Prefix-Restricted) -/

/-- Failure event for a single stage-subblock starting index $p = (k, t_0) \in \mathrm{Fin}\, d
\times \mathrm{Fin}\, n$. -/
noncomputable def badNoiseSeqBlock {d n : ℕ} (r : ℝ) (p : Fin d × Fin n) :
    Set (PolicySeed d n × (Fin n → ℝ)) :=
  let m := warmStageSubBlockLen r d n p.1.val
  if _h : p.2.val + m ≤ n then
    {ω | Real.sqrt (2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) / (m : ℝ)) <
      |(1 / (m : ℝ)) * ∑ i : Fin m, ω.2 ⟨p.2.val + i.val, by omega⟩|}
  else ∅

/-- Measurability of `badNoiseSeqBlock r p`. -/
lemma measurableSet_badNoiseSeqBlock {d n : ℕ} (r : ℝ) (p : Fin d × Fin n) :
    MeasurableSet (badNoiseSeqBlock r p) := by
  unfold badNoiseSeqBlock
  dsimp only
  split_ifs with hfit
  · exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply _).comp measurable_snd)))
  · exact MeasurableSet.empty

/-- Single-block noise tail bound $\mathbb{P}(\mathrm{badNoiseSeqBlock}(r, p)) \le 1 / (d n^2)$. -/
lemma measureReal_badNoiseSeqBlock_le {d n : ℕ} {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d)
    (hn : 2 ≤ n) (p : Fin d × Fin n) :
    (envMeasure d n).real (badNoiseSeqBlock r p) ≤ 1 / ((d : ℝ) * (n : ℝ) ^ 2) := by
  let m := warmStageSubBlockLen r d n p.1.val
  have hm : 0 < m := warmStageSubBlockLen_pos hr (by omega) (by omega) p.1.val
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 1 / ((d : ℝ) * (n : ℝ) ^ 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.ofNat_le_cast (α := ℝ).mpr hd, Nat.ofNat_le_cast (α := ℝ).mpr hn]
  dsimp only [badNoiseSeqBlock]
  split_ifs with hfit
  · let g : Fin m → Fin n := fun i ↦ ⟨p.2.val + i.val, by omega⟩
    have hg_inj : Function.Injective g :=
      fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))
    have h0 := isIndepSubgaussianNoise_envMeasure d n
    have hη : IsIndepSubgaussianNoise (envMeasure d n) m (fun ω i ↦ ω.2 (g i)) :=
      ⟨fun i ↦ h0.1 (g i), h0.2.precomp hg_inj⟩
    let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
    let c : ℝ≥0 := ∑ i : Fin m, NNReal.mk (w i ^ 2) (sq_nonneg (w i))
    have hc_coe : (c : ℝ) = 1 / (m : ℝ) := by
      simp only [c, w, NNReal.coe_sum, NNReal.coe_mk, div_pow, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hlog : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ0).mpr hδ1.le)
    have hbound := (hη.hasSubgaussianMGF_weighted_sum w).measure_abs_gt_sqrt_le hlog
    have h_log_add : Real.log 2 + Real.log (1 / δ) = Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) := by
      rw [← Real.log_mul zero_lt_two.ne' (one_div_pos.mpr hδ0).ne']
      congr 1
      dsimp only [δ]
      field_simp [hd_pos.ne', hn_pos.ne']
    have h_exp : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    rw [hc_coe, h_log_add, h_exp] at hbound
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hbound
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← Finset.mul_sum]
    convert hω using 2
    ring
  · rw [measureReal_empty]
    positivity

/-- Union of all noise failure events across all $(k, t_0) \in \mathrm{Fin}\, d \times
\mathrm{Fin}\, n$. -/
noncomputable def badNoiseSeqUnion {d n : ℕ} (r : ℝ) :
    Set (PolicySeed d n × (Fin n → ℝ)) :=
  ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin n)), badNoiseSeqBlock r p

/-- Measurability of `badNoiseSeqUnion r`. -/
lemma measurableSet_badNoiseSeqUnion {d n : ℕ} (r : ℝ) :
    MeasurableSet (badNoiseSeqUnion r (d := d) (n := n)) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ measurableSet_badNoiseSeqBlock r p

/-- Union bound $\mathbb{P}(\mathrm{badNoiseSeqUnion}(r)) \le 1 / n$. -/
lemma measureReal_badNoiseSeqUnion_le {d n : ℕ} {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d)
    (hn : 2 ≤ n) : (envMeasure d n).real (badNoiseSeqUnion r) ≤ 1 / (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc (envMeasure d n).real (badNoiseSeqUnion r)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin n)),
          (envMeasure d n).real (badNoiseSeqBlock r p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin n)), (1 / ((d : ℝ) * (n : ℝ) ^ 2)) :=
      Finset.sum_le_sum fun p _ ↦ measureReal_badNoiseSeqBlock_le hr hd hn p
    _ = ((d : ℝ) * (n : ℝ)) * (1 / ((d : ℝ) * (n : ℝ) ^ 2)) := by
      simp [Finset.sum_const, Fintype.card_prod, Nat.cast_mul]
    _ = 1 / (n : ℝ) := by field_simp [hd_pos.ne', hn_pos.ne']

/-- Prefix-restricted bad noise event covering all blocks completing at or before round $t_0$. -/
noncomputable def badNoiseUpTo {d n : ℕ} (r : ℝ) (t₀ : ℕ) :
    Set (PolicySeed d n × (Fin n → ℝ)) :=
  ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin n)).filter
      (fun p ↦ p.2.val + warmStageSubBlockLen r d n p.1.val ≤ t₀),
    badNoiseSeqBlock r p

/-- Measurability of `badNoiseUpTo r t₀`. -/
lemma measurableSet_badNoiseUpTo {d n : ℕ} (r : ℝ) (t₀ : ℕ) :
    MeasurableSet (badNoiseUpTo r t₀ (d := d) (n := n)) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ measurableSet_badNoiseSeqBlock r p

/-- Every prefix-restricted bad event is contained in the full union `badNoiseSeqUnion r`. -/
lemma badNoiseUpTo_subset_badNoiseSeqUnion {d n : ℕ} (r : ℝ) (t₀ : ℕ) :
    badNoiseUpTo r t₀ (d := d) (n := n) ⊆ badNoiseSeqUnion r := by
  intro ω hω
  rw [badNoiseUpTo, Set.mem_iUnion] at hω
  obtain ⟨p, hp⟩ := hω
  rw [Set.mem_iUnion] at hp
  obtain ⟨_, hp_mem⟩ := hp
  exact Set.mem_biUnion (Finset.mem_univ p) hp_mem

/-- Monotonicity of `badNoiseUpTo r t₀` in the horizon cutoff $t_0$. -/
lemma badNoiseUpTo_mono {d n : ℕ} (r : ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    badNoiseUpTo r t₁ (d := d) (n := n) ⊆ badNoiseUpTo r t₂ := by
  intro ω hω
  rw [badNoiseUpTo, Set.mem_iUnion] at hω ⊢
  obtain ⟨p, hp⟩ := hω
  rw [Set.mem_iUnion] at hp
  obtain ⟨hp_filt, hp_mem⟩ := hp
  have hp_le : p.2.val + warmStageSubBlockLen r d n p.1.val ≤ t₁ :=
    (Finset.mem_filter.mp hp_filt).2
  refine ⟨p, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_le.trans ht⟩, hp_mem⟩

/-- Prefix invariance of `badNoiseUpTo r t₀`: membership depends only on noise coordinates with
index $< t_0$. -/
lemma mem_badNoiseUpTo_iff_of_agree_lt {d n : ℕ} (r : ℝ) (t₀ : ℕ)
    {ω₁ ω₂ : PolicySeed d n × (Fin n → ℝ)}
    (hagree : ∀ s : Fin n, s.val < t₀ → ω₁.2 s = ω₂.2 s) :
    ω₁ ∈ badNoiseUpTo r t₀ ↔ ω₂ ∈ badNoiseUpTo r t₀ := by
  classical
  have hblk : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin n)).filter
      (fun p ↦ p.2.val + warmStageSubBlockLen r d n p.1.val ≤ t₀),
      ω₁ ∈ badNoiseSeqBlock r p ↔ ω₂ ∈ badNoiseSeqBlock r p := fun p hp ↦ by
    have hp_le : p.2.val + warmStageSubBlockLen r d n p.1.val ≤ t₀ :=
      (Finset.mem_filter.mp hp).2
    unfold badNoiseSeqBlock
    dsimp only
    split_ifs with hfit
    · simp only [Set.mem_ofPred_eq]
      have hsum_eq : (∑ i : Fin (warmStageSubBlockLen r d n p.1.val),
            ω₁.2 ⟨p.2.val + i.val, by omega⟩) =
          ∑ i : Fin (warmStageSubBlockLen r d n p.1.val),
            ω₂.2 ⟨p.2.val + i.val, by omega⟩ :=
        Finset.sum_congr rfl fun i _ ↦
          hagree ⟨p.2.val + i.val, by omega⟩
            (lt_of_lt_of_le (Nat.add_lt_add_left i.isLt p.2.val) hp_le)
      rw [hsum_eq]
    · rfl
  simp only [badNoiseUpTo, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hp, hp1⟩
    exact ⟨p, hp, (hblk p hp).mp hp1⟩
  · rintro ⟨p, hp, hp2⟩
    exact ⟨p, hp, (hblk p hp).mpr hp2⟩

/-- Block-average noise error bounds for stage $k$ starting at $t_{\mathrm{start}}$ when
$t_{\mathrm{start}} + B_k \le t_0 \le n$ and $\omega \notin \mathrm{badNoiseUpTo}(r, t_0)$. -/
theorem warmExtractBlockAvg_bound_of_not_badUpTo {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) {k t_start t₀ : ℕ} (hk : k < d)
    (hfit : t_start + warmStageBatchLen r d n k ≤ t₀) (ht₀ : t₀ ≤ n)
    {ω : PolicySeed d n × (Fin n → ℝ)} (hgood : ω ∉ badNoiseUpTo r t₀) :
    (k = 0 → |warmExtractBlockAvg r d n 0 t_start ω.2 0| ≤ warmEffTau r d ^ 2 / 2) ∧
    (0 < k → 4 * (warmExtractBlockAvg r d n k t_start ω.2 0 ^ 2 +
        warmExtractBlockAvg r d n k t_start ω.2 1 ^ 2 +
        warmExtractBlockAvg r d n k t_start ω.2 2 ^ 2) ≤
      (warmBeta n / 8) / (warmIterBatchSize r d n k : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hn1 : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd0
  have hn1_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hτ : 0 < warmTau r d := warmTau_pos hr0 hd0
  have hlog2n2_ge_one : 1 ≤ Real.log (2 * (n : ℝ) ^ 2) := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have h8 : Real.exp 1 ≤ 2 * (n : ℝ) ^ 2 := by
      linarith [Real.exp_one_lt_d9, show (8 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by nlinarith]
    exact (Real.log_le_log (Real.exp_pos 1) h8).trans_eq' (Real.log_exp 1)
  have hr4_le : r ^ 4 ≤ 1 := by
    have : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (r ^ 2)]
  have hd_le_B : (d : ℝ) ≤ (warmStageBatchLen r d n k : ℝ) := by
    rw [warmStageBatchLen_def]
    split_ifs with hk0
    · rw [warmStageSubBlockLen_def]
      simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (d : ℝ) ≤ 8 / warmTau r d ^ 4 := by
        rw [warmTau_pow_four, div_div_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [le_warmFirstBatchSize r d n]
    · rw [warmStageSubBlockLen_def]
      simp only [hk0, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hk_le_d : (k : ℝ) ≤ d := Nat.cast_le.mpr hk.le
      have hβ : 1 ≤ warmBeta n := by
        rw [warmBeta_def]
        linarith [four_le_log_ninety_eight, Real.log_nonneg hn1_cast]
      have hkr4 : (k : ℝ) * r ^ 4 ≤ (d : ℝ) := by nlinarith
      have h1 : (d : ℝ) ≤ 64 * (d : ℝ) ^ 2 * warmBeta n / ((k : ℝ) * r ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [le_warmIterBatchSize r d n k]
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) :=
    hd_le_B.trans (by exact_mod_cast ((Nat.le_add_left _ t_start).trans hfit).trans ht₀)
  have hlog_dn : 2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) ≤ 4 * Real.log (2 * (n : ℝ) ^ 2) := by
    have h1 : 2 * (d : ℝ) * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
      have : 2 * (d : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog_beta : 4 * Real.log (2 * (n : ℝ) ^ 2) ≤ warmBeta n := by
    rw [Real.log_mul zero_lt_two.ne' (pow_ne_zero 2 hn_pos.ne'), Real.log_pow, warmBeta_def]
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have : Real.log 2 ≤ Real.log 98 := Real.log_le_log zero_lt_two (by norm_num)
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_cast
    push_cast
    linarith
  have hlog_dn_nonneg : 0 ≤ Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) :=
    Real.log_nonneg (by nlinarith)
  have hsub_bound : ∀ b : Fin 3, t_start + (b.val + 1) * warmStageSubBlockLen r d n k ≤ t₀ →
      |warmExtractBlockAvg r d n k t_start ω.2 b| ≤
        Real.sqrt (2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) /
          (warmStageSubBlockLen r d n k : ℝ)) := fun b hb_fit ↦ by
    have hm : 0 < warmStageSubBlockLen r d n k := warmStageSubBlockLen_pos hr0 hd0 hn1 k
    have hp_fit_t0 : (t_start + b.val * warmStageSubBlockLen r d n k) +
        warmStageSubBlockLen r d n k ≤ t₀ := by
      rw [add_assoc, ← Nat.succ_mul]
      exact hb_fit
    have hp_fit_n : (t_start + b.val * warmStageSubBlockLen r d n k) +
        warmStageSubBlockLen r d n k ≤ n := hp_fit_t0.trans ht₀
    have htb_lt : t_start + b.val * warmStageSubBlockLen r d n k < n := by omega
    let p : Fin d × Fin n := (⟨k, hk⟩, ⟨t_start + b.val * warmStageSubBlockLen r d n k, htb_lt⟩)
    have hp_filt : p ∈ (Finset.univ : Finset (Fin d × Fin n)).filter
        (fun q ↦ q.2.val + warmStageSubBlockLen r d n q.1.val ≤ t₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_fit_t0⟩
    have hp_not_mem : ω ∉ badNoiseSeqBlock r p := fun hp ↦
      hgood (Set.mem_biUnion hp_filt hp)
    unfold badNoiseSeqBlock at hp_not_mem
    dsimp only [p] at hp_not_mem
    split_ifs at hp_not_mem
    simp only [Set.mem_ofPred_eq, not_lt] at hp_not_mem
    have hrew : warmExtractBlockAvg r d n k t_start ω.2 b =
        (1 / (warmStageSubBlockLen r d n k : ℝ)) *
          ∑ i : Fin (warmStageSubBlockLen r d n k),
            ω.2 ⟨t_start + b.val * warmStageSubBlockLen r d n k + i.val, by omega⟩ := by
      rw [warmExtractBlockAvg_def]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : t_start + b.val * warmStageSubBlockLen r d n k + i.val < n := by omega
      simp [rewardAt_def, hi]
    rwa [hrew]
  refine ⟨fun hk0 ↦ ?_, fun hk_pos ↦ ?_⟩
  · subst hk0
    have hb0 : t_start + ((0 : Fin 3).val + 1) * warmStageSubBlockLen r d n 0 ≤ t₀ := by
      simpa [warmStageBatchLen_def] using hfit
    have h1 := hsub_bound 0 hb0
    have hm_pos : (0 : ℝ) < warmFirstBatchSize r d n :=
      Nat.cast_pos.mpr (warmFirstBatchSize_pos hr0 hd0 hn1)
    have hm_ge := le_warmFirstBatchSize r d n
    have hdiv : 2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) /
        (warmStageSubBlockLen r d n 0 : ℝ) ≤ (warmEffTau r d ^ 2 / 2) ^ 2 := by
      rw [warmStageSubBlockLen_def]
      simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      rw [warmEffTau_sq_eq_half, div_le_iff₀ (by positivity)]
      calc 2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2)
        _ ≤ 4 * Real.log (2 * (n : ℝ) ^ 2) := hlog_dn
        _ = (warmTau r d ^ 2 / 2 / 2) ^ 2 * 8 *
              ((8 / warmTau r d ^ 4) * Real.log (2 * (n : ℝ) ^ 2)) := by
          field_simp [hτ.ne']; ring
        _ ≤ (warmTau r d ^ 2 / 2 / 2) ^ 2 * (8 * (warmFirstBatchSize r d n : ℝ)) := by
          nlinarith [sq_nonneg (warmTau r d ^ 2 / 2 / 2)]
    exact h1.trans ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity)))
  · have hk_ne : k ≠ 0 := hk_pos.ne'
    have hB_eq : warmStageBatchLen r d n k = 3 * warmStageSubBlockLen r d n k := by
      simp [warmStageBatchLen_def, hk_ne]
    have h_each : ∀ b : Fin 3, warmExtractBlockAvg r d n k t_start ω.2 b ^ 2 ≤
        (warmBeta n / 96) / (warmIterBatchSize r d n k : ℝ) := fun b ↦ by
      have hb_fit : t_start + (b.val + 1) * warmStageSubBlockLen r d n k ≤ t₀ := by
        have hmul : (b.val + 1) * warmStageSubBlockLen r d n k ≤
            3 * warmStageSubBlockLen r d n k := Nat.mul_le_mul_right _ b.isLt
        omega
      have h1 := hsub_bound b hb_fit
      have hm_sub_pos : (0 : ℝ) < warmStageSubBlockLen r d n k :=
        Nat.cast_pos.mpr (warmStageSubBlockLen_pos hr0 hd0 hn1 k)
      have hsq : warmExtractBlockAvg r d n k t_start ω.2 b ^ 2 ≤
          2 * Real.log (2 * (d : ℝ) * (n : ℝ) ^ 2) / (warmStageSubBlockLen r d n k : ℝ) := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (Real.sq_sqrt (by positivity))
      refine hsq.trans ?_
      rw [warmStageSubBlockLen_def]
      simp only [hk_ne, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      have hm_iter_pos : (0 : ℝ) < warmIterBatchSize r d n k :=
        Nat.cast_pos.mpr (warmIterBatchSize_pos hr0 hd0 hn1 hk_pos)
      rw [div_le_div_iff₀ (by positivity) hm_iter_pos]
      nlinarith
    have h0 := h_each 0
    have h1 := h_each 1
    have h2 := h_each 2
    calc 4 * (warmExtractBlockAvg r d n k t_start ω.2 0 ^ 2 +
          warmExtractBlockAvg r d n k t_start ω.2 1 ^ 2 +
          warmExtractBlockAvg r d n k t_start ω.2 2 ^ 2)
      _ ≤ 4 * (3 * ((warmBeta n / 96) / (warmIterBatchSize r d n k : ℝ))) := by linarith
      _ = (warmBeta n / 8) / (warmIterBatchSize r d n k : ℝ) := by ring

/-- Global version of `warmExtractBlockAvg_bound_of_not_badUpTo` for `ω ∉ badNoiseSeqUnion r`. -/
theorem warmExtractBlockAvg_bound_of_not_bad {d n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) {k t_start : ℕ} (hk : k < d)
    (hfit : t_start + warmStageBatchLen r d n k ≤ n)
    {ω : PolicySeed d n × (Fin n → ℝ)} (hgood : ω ∉ badNoiseSeqUnion r) :
    (k = 0 → |warmExtractBlockAvg r d n 0 t_start ω.2 0| ≤ warmEffTau r d ^ 2 / 2) ∧
    (0 < k → 4 * (warmExtractBlockAvg r d n k t_start ω.2 0 ^ 2 +
        warmExtractBlockAvg r d n k t_start ω.2 1 ^ 2 +
        warmExtractBlockAvg r d n k t_start ω.2 2 ^ 2) ≤
      (warmBeta n / 8) / (warmIterBatchSize r d n k : ℝ)) :=
  warmExtractBlockAvg_bound_of_not_badUpTo hr0 hr1 hd hn hk hfit le_rfl
    fun h ↦ hgood (badNoiseUpTo_subset_badNoiseSeqUnion r n h)

/-- Set of well-aligned Gaussian seed vectors $z \in \mathbb{R}^d$ at a trial with orthogonal list
$E$. -/
noncomputable def goodWarmSeedSet (r : ℝ) {d : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (E : List (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  let thresh := if E = [] then 2 * warmEffTau r d ^ 2 else (9 / 4 : ℝ) * warmEffTau r d ^ 2
  {z | thresh ≤ ⟪warmSampleDir E z, θ_star⟫_ℝ ^ 2}

/-- Definitional equality for `goodWarmSeedSet`. -/
lemma goodWarmSeedSet_def (r : ℝ) {d : ℕ} (θ_star : EuclideanSpace ℝ (Fin d))
    (E : List (EuclideanSpace ℝ (Fin d))) :
    goodWarmSeedSet r θ_star E =
      {z | (if E = [] then 2 * warmEffTau r d ^ 2 else (9 / 4 : ℝ) * warmEffTau r d ^ 2) ≤
        ⟪warmSampleDir E z, θ_star⟫_ℝ ^ 2} := rfl

/-- Measurability of `goodWarmSeedSet r θ_star E`. -/
lemma measurableSet_goodWarmSeedSet (r : ℝ) {d : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (E : List (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet (goodWarmSeedSet r θ_star E) := by
  have hv : Measurable (warmSampleDir E) :=
    (measurable_sphereProj d 1).comp (measurable_gramSchmidtProj E)
  rw [goodWarmSeedSet_def]
  exact measurableSet_le measurable_const
    (((Continuous.inner continuous_id continuous_const).measurable.comp hv).pow_const 2)

/-! ### 4. Measure-Preserving Coordinate Updates and Harmonic Batch-Length Bound -/

/-- Resampling one coordinate of an i.i.d. product measure is measure-preserving. -/
lemma measurePreserving_update_pi {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (i₀ : ι) :
    MeasurePreserving (fun p : (ι → E) × E ↦ Function.update p.1 i₀ p.2)
      ((Measure.pi fun _ : ι ↦ ν).prod ν) (Measure.pi fun _ : ι ↦ ν) := by
  have hm : Measurable (fun p : (ι → E) × E ↦ Function.update p.1 i₀ p.2) :=
    Measurable.of_eval fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa using measurable_snd
      · have h_eq : (fun p : (ι → E) × E ↦ Function.update p.1 i₀ p.2 i) = fun p ↦ p.1 i :=
          funext fun p ↦ Function.update_of_ne hi p.2 p.1
        rw [h_eq]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre : (fun p : (ι → E) × E ↦ Function.update p.1 i₀ p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i₀ Set.univ) ×ˢ s i₀ := by
    ext ⟨f, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using h i₀⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · by_cases hi : i = i₀ <;> [simp [hi]; simpa [Function.update_of_ne hi] using h i]
    · by_cases hi : i = i₀ <;> [simpa [hi] using h2; simpa [Function.update_of_ne hi] using h1 i]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), Function.update_self, measure_univ, mul_one,
    ← Finset.prod_erase_mul _ (fun i ↦ ν (s i)) (Finset.mem_univ i₀)]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Lifting a measure-preserving coordinate update to a left product factor. -/
lemma measurePreserving_prod_left_update {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ₁ : Measure A} {μ₂ : Measure B} {ν : Measure C}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite ν]
    {f : A × C → A} (hf : MeasurePreserving f (μ₁.prod ν) μ₁) :
    MeasurePreserving (fun p : (A × B) × C ↦ (f (p.1.1, p.2), p.1.2))
      ((μ₁.prod μ₂).prod ν) (μ₁.prod μ₂) := by
  have hm : Measurable (fun p : (A × B) × C ↦ (f (p.1.1, p.2), p.1.2)) :=
    (hf.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  refine ⟨hm, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply_symm (hm (hs.prod ht))]
  have hslice : ∀ c : C, (fun x : A × B ↦ (x, c)) ⁻¹'
      ((fun p : (A × B) × C ↦ (f (p.1.1, p.2), p.1.2)) ⁻¹' (s ×ˢ t)) =
      ((fun a : A ↦ (a, c)) ⁻¹' (f ⁻¹' s)) ×ˢ t := fun c ↦ by ext ⟨a, b⟩; simp
  simp_rw [hslice, Measure.prod_prod]
  rw [MeasureTheory.lintegral_mul_const _ (measurable_measure_prodMk_right (hf.measurable hs)),
    ← Measure.prod_apply_symm (hf.measurable hs), hf.measure_preimage hs.nullMeasurableSet]

/-- Universal constant $C > 0$ in the warm-start expected stopping-time bound. -/
noncomputable def warmConst : ℝ := 5100000 / sphereAntiConcConst

/-- `warmConst` is strictly positive. -/
lemma warmConst_pos : 0 < warmConst := div_pos (by norm_num) sphereAntiConcConst_pos

private lemma inv_nat_le_two_mul_log_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ 2 * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hexp := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
  have hdiv_pos : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  rw [show -(1 / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) by
    field_simp [hk1_pos.ne']; ring] at hexp
  have hlog := (Real.log_le_log hdiv_pos hexp).trans_eq (Real.log_exp _)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  have h1 : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h2 : 1 / (k : ℝ) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ hk_pos hk1_pos]
    linarith
  push_cast
  linarith

private lemma sum_inv_fin_le_two_mul_log (d : ℕ) :
    (∑ k : Fin d, if k.val = 0 then (0 : ℝ) else 1 / (k.val : ℝ)) ≤ 2 * Real.log (d : ℝ) := by
  have hrange : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, if k = 0 then (0 : ℝ) else 1 / (k : ℝ)) ≤
        2 * Real.log (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hstep := inv_nat_le_two_mul_log_sub (Nat.pos_of_ne_zero hm0)
        simp only [hm0, ↓reduceIte]
        linarith
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then (0 : ℝ) else 1 / (k : ℝ)) d]
  exact hrange d

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hlog := (Real.log_le_log (Real.exp_pos 1) h4).trans_eq' (Real.log_exp 1)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Total stage batch-length budget bound:
$1 + \frac{1}{c_{\mathrm{sphere}}} \sum_{k < d} B_k \le
C_{\mathrm{warm}} d^2 \log n \log d / r^4$. -/
theorem sum_warmStageBatchLen_le {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 + (1 / sphereAntiConcConst) *
        (∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ)) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hτ : 0 < warmTau r d := warmTau_pos hr0 (by omega)
  have hβ_pos : 0 < warmBeta n := warmBeta_pos (by omega)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlogd : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hd2)
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hn2)
  have hr4_le : r ^ 4 ≤ 1 := by
    have : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (r ^ 2)]
  have h_one_le : 1 ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) * Real.log (d : ℝ) := by nlinarith
    nlinarith
  have hβ_le : warmBeta n ≤ 135 * Real.log (n : ℝ) := by
    rw [warmBeta_def]
    have h98 : Real.log 98 ≤ 7 * Real.log 2 := by
      have : (98 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      have h1 := Real.log_le_log (by norm_num) this
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn2
    linarith
  have hB0_le : (warmStageBatchLen r d n 0 : ℝ) ≤
      200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by
    rw [warmStageBatchLen_def, warmStageSubBlockLen_def]
    simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    have hlog2n2 : 0 ≤ Real.log (2 * (n : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have hceil : (warmFirstBatchSize r d n : ℝ) ≤
        (8 / warmTau r d ^ 4) * Real.log (2 * (n : ℝ) ^ 2) + 1 := by
      rw [warmFirstBatchSize_def]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    rw [warmTau_pow_four, div_div_eq_mul_div,
      Real.log_mul zero_lt_two.ne' (pow_ne_zero 2 hn_pos.ne'), Real.log_pow] at hceil
    push_cast at hceil
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn2
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : 8 * (d : ℝ) ^ 2 / r ^ 4 * (Real.log 2 + 2 * Real.log (n : ℝ)) ≤
        24 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by
      calc 8 * (d : ℝ) ^ 2 / r ^ 4 * (Real.log 2 + 2 * Real.log (n : ℝ))
        _ ≤ (8 * (d : ℝ) ^ 2 / r ^ 4) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 24 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by ring
    linarith
  have hBk_le : ∀ k : Fin d, (warmStageBatchLen r d n k.val : ℝ) ≤
      (if k.val = 0 then 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) else 0) +
      2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) *
        (if k.val = 0 then (0 : ℝ) else 1 / (k.val : ℝ)) +
      288 * ((d : ℝ) * Real.log (n : ℝ) / r ^ 4) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, mul_zero, add_zero]
      exact hB0_le.trans (le_add_of_nonneg_right (by positivity))
    · simp only [hk0, ↓reduceIte, zero_add]
      rw [warmStageBatchLen_def]
      simp only [hk0, ↓reduceIte, warmStageSubBlockLen_def, Nat.cast_mul, Nat.cast_ofNat]
      have hk_pos : (0 : ℝ) < k.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hceil : (warmIterBatchSize r d n k.val : ℝ) ≤
          64 * (d : ℝ) ^ 2 * warmBeta n / ((k.val : ℝ) * r ^ 4) + 1 := by
        rw [warmIterBatchSize_def]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : 64 * (d : ℝ) ^ 2 * warmBeta n / ((k.val : ℝ) * r ^ 4) ≤
          8640 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) * (1 / (k.val : ℝ)) := by
        have hrew : 64 * (d : ℝ) ^ 2 * warmBeta n / ((k.val : ℝ) * r ^ 4) =
            (64 * warmBeta n) * ((d : ℝ) ^ 2 / r ^ 4) * (1 / (k.val : ℝ)) := by ring
        have hrew2 : 8640 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) * (1 / (k.val : ℝ)) =
            (8640 * Real.log (n : ℝ)) * ((d : ℝ) ^ 2 / r ^ 4) * (1 / (k.val : ℝ)) := by ring
        rw [hrew, hrew2]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      have h2 : (1 : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) / r ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  have hsum_le : (∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ)) ≤
      5000000 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4) := by
    calc (∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ))
      _ ≤ ∑ k : Fin d,
            ((if k.val = 0 then 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) else 0) +
            2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) *
              (if k.val = 0 then (0 : ℝ) else 1 / (k.val : ℝ)) +
            288 * ((d : ℝ) * Real.log (n : ℝ) / r ^ 4)) := Finset.sum_le_sum fun k _ ↦ hBk_le k
      _ = (∑ k : Fin d, if k.val = 0 then 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) else 0) +
          2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) *
            (∑ k : Fin d, if k.val = 0 then (0 : ℝ) else 1 / (k.val : ℝ)) +
          (d : ℝ) * (288 * ((d : ℝ) * Real.log (n : ℝ) / r ^ 4)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) +
          2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) * (2 * Real.log (d : ℝ)) +
          288 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by
        have h0_sum : (∑ k : Fin d,
            if k.val = 0 then 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) else 0) =
            200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩
            (fun k _ hne ↦ ite_eq_right_iff.mpr (fun h ↦ (hne (Fin.ext h)).elim))
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        have hharm := mul_le_mul_of_nonneg_left (sum_inv_fin_le_two_mul_log d)
          (show 0 ≤ 2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) by positivity)
        have hlast : (d : ℝ) * (288 * ((d : ℝ) * Real.log (n : ℝ) / r ^ 4)) =
            288 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) := by ring
        rw [h0_sum, hlast]
        linarith
      _ ≤ 5000000 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4) := by
        have h1 : 488 + 4976640 * Real.log (d : ℝ) ≤ 5000000 * Real.log (d : ℝ) := by linarith
        calc 200 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) +
              2488320 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) * (2 * Real.log (d : ℝ)) +
              288 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4)
          _ = ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) *
                (488 + 4976640 * Real.log (d : ℝ)) := by ring
          _ ≤ ((d : ℝ) ^ 2 * Real.log (n : ℝ) / r ^ 4) *
                (5000000 * Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 5000000 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4) := by ring
  have hc_pos := sphereAntiConcConst_pos
  have hc_le : sphereAntiConcConst ≤ 1 := sphereAntiConcConst_le_one
  rw [warmConst]
  calc 1 + (1 / sphereAntiConcConst) * (∑ k : Fin d, (warmStageBatchLen r d n k.val : ℝ))
    _ ≤ (100000 / sphereAntiConcConst) *
          ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4) +
        (1 / sphereAntiConcConst) *
          (5000000 * ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4)) := by
      have h10 : 1 ≤ 100000 / sphereAntiConcConst := by
        rw [le_div_iff₀ hc_pos]
        linarith
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (100000 / sphereAntiConcConst) *
            ((d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 4) :=
          mul_le_mul h10 h_one_le zero_le_one (by positivity)
    _ = 5100000 / sphereAntiConcConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) *
          Real.log (d : ℝ) / r ^ 4 := by ring

end Papers.arxiv_2106_01660
