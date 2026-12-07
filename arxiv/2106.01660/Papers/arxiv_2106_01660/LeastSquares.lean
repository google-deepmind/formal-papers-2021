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
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Ordinary Least Squares for Phase Retrieval

This module formalizes Appendix B (``) of *Bandit Phase Retrieval*
(`arXiv:2106.01660v2`), developing independent $1$-sub-Gaussian noise sequences, the quartic
phase-retrieval prediction error, $\varepsilon$-net perturbation inequalities, discrete and
finite-cover least-squares concentration bounds (``), and the single-scale
$N_{1/(32n)}(\Theta)$ counterexample (while `SubspaceConcentration.lean` establishes the repaired
continuous covering-number and subspace-dimension concentration bounds `thm_conc` and
`cor_conc`).

## Main declarations

- `Papers.arxiv_2106_01660.IsIndepSubgaussianNoise`,
  `Papers.arxiv_2106_01660.isIndepSubgaussianNoise_stdGaussianSeqMeasure`,
  `Papers.arxiv_2106_01660.isIndepSubgaussianNoise_envMeasure`,
  `Papers.arxiv_2106_01660.IsIndepSubgaussianNoise.hasSubgaussianMGF_weighted_sum`:
  mutually independent $1$-sub-Gaussian noise sequences and variance-proxy bounds for linear
  combinations.
- `Papers.arxiv_2106_01660.phaseRetrievalError`,
  `Papers.arxiv_2106_01660.phaseRetrievalError_eq_sum_sq_sub`,
  `Papers.arxiv_2106_01660.phaseRetrievalError_le_two_mul_sum_noise`:
  quartic phase-retrieval prediction error
  $\sum_{t=1}^m \langle A_t, \theta - \theta_\star \rangle^2 \langle A_t, \theta + \theta_\star
  \rangle^2$ and the basic least-squares inequality.
- `Papers.arxiv_2106_01660.thm_conc_net_perturbation_term`,
  `Papers.arxiv_2106_01660.thm_conc_net_perturbation_sum`,
  `Papers.arxiv_2106_01660.thm_conc_finite_cover`,
  `Papers.arxiv_2106_01660.thm_conc_discrete_leastSquares`,
  `Papers.arxiv_2106_01660.externalCoveringNumber_eq_one_of_subset_closedBall`,
  `Papers.arxiv_2106_01660.thm_conc_single_scale_counterexample`:
  $\varepsilon$-net perturbation algebra, finite-cover and discrete least-squares concentration
  bounds (``), and a counterexample to the literal single-scale
  $N_{1/(32m)}(\Theta)$ formula when $N_{1/(32m)}(\Theta) = 1$.

## Source correspondence

Corresponds to `rank-1.tex`:
- Appendix B (``, lines 779–808): `IsIndepSubgaussianNoise`,
  `phaseRetrievalError`, `phaseRetrievalError_le_two_mul_sum_noise`.
- Appendix B (``, lines 791–840): `thm_conc_net_perturbation_term`,
  `thm_conc_net_perturbation_sum`, `thm_conc_finite_cover`, `thm_conc_discrete_leastSquares`,
  `externalCoveringNumber_eq_one_of_subset_closedBall`, `thm_conc_single_scale_counterexample`.

## Formalization Notes

- In Appendix B (``, lines 791–840), line 818 replaces $\hat{\theta}$ by the
  nearest $\varepsilon$-net point $\alpha \in \mathcal{C}$ inside the stochastic cross term
  $\sum_{t=1}^n \eta_t \langle A_t, \hat{\theta} - \theta_\star \rangle \langle A_t, \hat{\theta} +
  \theta_\star \rangle$ without bounding the remainder
  $\sum_{t=1}^n \eta_t (\langle A_t, \hat{\theta} \rangle^2 - \langle A_t, \alpha \rangle^2)$ on
  the ball of radius $\varepsilon = 1/(32n)$. When $\Theta \subseteq \mathbb{B}^d_1$ has diameter
  at most $1/(32n)$ (for example $\Theta = \overline{B}(\theta_\star, 1/(32n))$), the single-scale
  covering number is $N_{1/(32n)}(\Theta) = 1$, so the threshold
  $9 \log(N_{1/(32n)}(\Theta)/\delta)$ vanishes as $\delta \to 1^-$ while the constrained
  least-squares error remains bounded below by a strictly positive constant with probability
  $1 > \delta$. Theorem `thm_conc_single_scale_counterexample` formalizes this counterexample on
  the paper's exact carriers ($d = 1, m = 1, \theta_\star = \frac{1}{2} e_1, A_1 = e_1,
  \Theta = \overline{B}(\theta_\star, 1/32)$ with $1$-sub-Gaussian Rademacher noise). We prove the
  repaired finite-cover (`thm_conc_finite_cover`, `thm_conc_discrete_leastSquares`) bounds here and
  the continuous covering-number (`thm_conc`) and unconditional Corollary 11 (`cor_conc_a`,
  `cor_conc_b`, `cor_conc`) bounds in `SubspaceConcentration.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Independent $1$-Sub-Gaussian Noise and Phase-Retrieval Error -/

/-- A sequence of $m$ real random variables $(\eta_t)_{t=1}^m$ on $(\Omega, \mu)$ is independent
$1$-sub-Gaussian noise if each coordinate $\eta_t$ has a $1$-sub-Gaussian moment-generating
function under $\mu$ and the coordinates are mutually independent. -/
def IsIndepSubgaussianNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ)
    (η : Ω → Fin m → ℝ) : Prop :=
  (∀ t : Fin m, HasSubgaussianMGF (fun ω ↦ η ω t) 1 μ) ∧ iIndepFun (fun t ω ↦ η ω t) μ

/-- Definitional equality for `IsIndepSubgaussianNoise`. -/
lemma isIndepSubgaussianNoise_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ)
    (η : Ω → Fin m → ℝ) :
    IsIndepSubgaussianNoise μ m η ↔
      (∀ t : Fin m, HasSubgaussianMGF (fun ω ↦ η ω t) 1 μ) ∧ iIndepFun (fun t ω ↦ η ω t) μ :=
  Iff.rfl

/-- Logical equivalence for `IsIndepSubgaussianNoise`. -/
@[simp, grind =] lemma isIndepSubgaussianNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {η : Ω → Fin m → ℝ} :
    IsIndepSubgaussianNoise μ m η ↔
      (∀ t : Fin m, HasSubgaussianMGF (fun ω ↦ η ω t) 1 μ) ∧ iIndepFun (fun t ω ↦ η ω t) μ :=
  Iff.rfl

/-- The canonical product standard Gaussian measure `stdGaussianSeqMeasure m` satisfies
`IsIndepSubgaussianNoise`. -/
theorem isIndepSubgaussianNoise_stdGaussianSeqMeasure (m : ℕ) :
    IsIndepSubgaussianNoise (stdGaussianSeqMeasure m) m (fun η t ↦ η t) :=
  ⟨hasSubgaussianMGF_coord_stdGaussianSeqMeasure, iIndepFun_coords_stdGaussianSeqMeasure m⟩

/-- Under `envMeasure d n`, the reward noise sequence $\omega \mapsto \omega.2$ satisfies
`IsIndepSubgaussianNoise`. -/
theorem isIndepSubgaussianNoise_envMeasure (d n : ℕ) :
    IsIndepSubgaussianNoise (envMeasure d n) n (fun ω t ↦ ω.2 t) := by
  have hmp : MeasurePreserving Prod.snd (envMeasure d n) (stdGaussianSeqMeasure n) :=
    MeasureTheory.measurePreserving_snd
  refine ⟨fun t ↦ ?_, ?_⟩
  · change HasSubgaussianMGF ((fun η : Fin n → ℝ ↦ η t) ∘ Prod.snd) 1 (envMeasure d n)
    refine HasSubgaussianMGF.of_map measurable_snd.aemeasurable ?_
    rw [hmp.map_eq]; exact hasSubgaussianMGF_coord_stdGaussianSeqMeasure t
  · have hind := iIndepFun_coords_stdGaussianSeqMeasure n
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro S sets hsets
    have hinter : (⋂ i ∈ S, (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ ω.2 i) ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun η : Fin n → ℝ ↦ η i) ⁻¹' sets i) := by ext ω; simp
    have hm_inter : MeasurableSet (⋂ i ∈ S, (fun η : Fin n → ℝ ↦ η i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦
        (hsets i hi).preimage (measurable_pi_apply i)
    rw [hinter, hmp.measure_preimage hm_inter.nullMeasurableSet, hind S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (hmp.measure_preimage
      ((hsets i hi).preimage (measurable_pi_apply i)).nullMeasurableSet).symm

/-- Any deterministic linear combination $\sum_{t=1}^m w_t \eta_t$ of independent $1$-sub-Gaussian
noise variables has a sub-Gaussian moment-generating function with variance proxy
$\sum_{t=1}^m w_t^2$. -/
theorem IsIndepSubgaussianNoise.hasSubgaussianMGF_weighted_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {η : Ω → Fin m → ℝ} (hη : IsIndepSubgaussianNoise μ m η)
    (w : Fin m → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ t : Fin m, w t * η ω t)
      (∑ t : Fin m, NNReal.mk (w t ^ 2) (sq_nonneg (w t))) μ := by
  have hindep : iIndepFun (fun (t : Fin m) (ω : Ω) ↦ w t * η ω t) μ :=
    hη.2.comp (fun t x ↦ w t * x) (fun _ ↦ measurable_const.mul measurable_id)
  simpa using HasSubgaussianMGF.sum_of_iIndepFun hindep
    (c := fun t ↦ NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * 1) (s := Finset.univ)
    (fun t _ ↦ (hη.1 t).const_mul (w t))

/-- The quartic phase-retrieval empirical prediction error over $m$ design vectors
$(A_t)_{t=1}^m$:
$$\mathcal{E}(A; \theta_\star, \theta) = \sum_{t=1}^m
\langle A_t, \theta - \theta_\star \rangle^2 \langle A_t, \theta + \theta_\star \rangle^2.$$ -/
noncomputable def phaseRetrievalError {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t : Fin m, ⟪A t, θ - θ_star⟫_ℝ ^ 2 * ⟪A t, θ + θ_star⟫_ℝ ^ 2

/-- Definitional equality for `phaseRetrievalError`. -/
lemma phaseRetrievalError_def {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star θ =
      ∑ t : Fin m, ⟪A t, θ - θ_star⟫_ℝ ^ 2 * ⟪A t, θ + θ_star⟫_ℝ ^ 2 := rfl

/-- The phase-retrieval error vanishes when $\theta = \theta_\star$. -/
@[simp] theorem phaseRetrievalError_self {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ θ = 0 := by simp [phaseRetrievalError]

/-- Sign invariance in the second argument:
$\mathcal{E}(A; \theta_\star, -\theta) = \mathcal{E}(A; \theta_\star, \theta)$. -/
@[simp] theorem phaseRetrievalError_neg_right {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star (-θ) = phaseRetrievalError A θ_star θ := by
  unfold phaseRetrievalError
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : ⟪A t, -θ - θ_star⟫_ℝ ^ 2 = ⟪A t, θ + θ_star⟫_ℝ ^ 2 := by
    rw [show -θ - θ_star = -(θ + θ_star) by abel, inner_neg_right, neg_sq]
  have h2 : ⟪A t, -θ + θ_star⟫_ℝ ^ 2 = ⟪A t, θ - θ_star⟫_ℝ ^ 2 := by
    rw [show -θ + θ_star = -(θ - θ_star) by abel, inner_neg_right, neg_sq]
  rw [h1, h2, mul_comm]

/-- Sign invariance in the first argument:
$\mathcal{E}(A; -\theta_\star, \theta) = \mathcal{E}(A; \theta_\star, \theta)$. -/
@[simp] theorem phaseRetrievalError_neg_left {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A (-θ_star) θ = phaseRetrievalError A θ_star θ := by
  unfold phaseRetrievalError
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Symmetry of `phaseRetrievalError` in $(\theta_\star, \theta)$. -/
theorem phaseRetrievalError_comm {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star θ = phaseRetrievalError A θ θ_star := by
  unfold phaseRetrievalError
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← neg_sub θ_star θ, inner_neg_right, neg_sq, add_comm]

/-- Non-negativity of `phaseRetrievalError`. -/
theorem phaseRetrievalError_nonneg {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ phaseRetrievalError A θ_star θ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Algebraic identity expressing `phaseRetrievalError` as the sum of squared differences of
squared inner products:
$$\sum_{t=1}^m \langle A_t, \theta - \theta_\star \rangle^2 \langle A_t, \theta + \theta_\star
\rangle^2 = \sum_{t=1}^m \left(\langle A_t, \theta \rangle^2 - \langle A_t, \theta_\star
\rangle^2\right)^2.$$ -/
theorem phaseRetrievalError_eq_sum_sq_sub {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ : EuclideanSpace ℝ (Fin d)) :
    phaseRetrievalError A θ_star θ =
      ∑ t : Fin m, (⟪A t, θ⟫_ℝ ^ 2 - ⟪A t, θ_star⟫_ℝ ^ 2) ^ 2 := by
  unfold phaseRetrievalError
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_sub_right, inner_add_right]; ring

/-- Uniform upper bound on `phaseRetrievalError` over the unit ball: whenever
$A_t, \theta_\star, \theta \in \mathbb{B}^d_1$ for all $t \in [m]$, one has
$\mathcal{E}(A; \theta_\star, \theta) \le m$. -/
theorem phaseRetrievalError_le_card_of_mem_euclideanBall {d m : ℕ}
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star θ : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ euclideanBall d 1)
    (hθ : θ ∈ euclideanBall d 1) :
    phaseRetrievalError A θ_star θ ≤ (m : ℝ) := by
  rw [phaseRetrievalError_eq_sum_sq_sub]
  calc ∑ t : Fin m, (⟪A t, θ⟫_ℝ ^ 2 - ⟪A t, θ_star⟫_ℝ ^ 2) ^ 2
    _ ≤ ∑ _t : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have h2 : ⟪A t, θ⟫_ℝ ^ 2 ≤ 1 :=
        (inner_sq_le_norm_sq_of_mem_euclideanBall_one (hA t) θ).trans
          ((pow_le_pow_left₀ (norm_nonneg θ) (mem_euclideanBall_iff.mp hθ) 2).trans_eq (one_pow 2))
      have h4 : ⟪A t, θ_star⟫_ℝ ^ 2 ≤ 1 :=
        (inner_sq_le_norm_sq_of_mem_euclideanBall_one (hA t) θ_star).trans
          ((pow_le_pow_left₀ (norm_nonneg θ_star) (mem_euclideanBall_iff.mp hθ_star) 2).trans_eq
            (one_pow 2))
      nlinarith [sq_nonneg ⟪A t, θ⟫_ℝ, sq_nonneg ⟪A t, θ_star⟫_ℝ]
    _ = (m : ℝ) := by simp

/-- The basic least-squares inequality for phase retrieval: if $\hat{\theta}$ minimizes
$\mathcal{L}(\theta)$ over $\Theta$ (or more generally satisfies
$\mathcal{L}(\hat{\theta}) \le \mathcal{L}(\theta_\star)$) and
$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$, then
$$\sum_{t=1}^m \langle A_t, \hat{\theta} - \theta_\star \rangle^2
\langle A_t, \hat{\theta} + \theta_\star \rangle^2 \le
2 \sum_{t=1}^m \eta_t \langle A_t, \hat{\theta} - \theta_\star \rangle
\langle A_t, \hat{\theta} + \theta_\star \rangle.$$ -/
theorem phaseRetrievalError_le_two_mul_sum_noise_of_loss_le {d m : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X η : Fin m → ℝ)
    (θ_star θ_hat : EuclideanSpace ℝ (Fin d))
    (hX : ∀ t : Fin m, X t = ⟪A t, θ_star⟫_ℝ ^ 2 + η t)
    (hloss : leastSquaresLoss A X θ_hat ≤ leastSquaresLoss A X θ_star) :
    phaseRetrievalError A θ_star θ_hat ≤
      2 * ∑ t : Fin m, η t * (⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ) := by
  have hX_eq : X = fun t ↦ ⟪A t, θ_star⟫_ℝ ^ 2 + η t := funext hX
  subst hX_eq
  have hsub : 0 ≤ leastSquaresLoss A (fun t ↦ ⟪A t, θ_star⟫_ℝ ^ 2 + η t) θ_star -
      leastSquaresLoss A (fun t ↦ ⟪A t, θ_star⟫_ℝ ^ 2 + η t) θ_hat := sub_nonneg.mpr hloss
  rw [leastSquaresLoss_sub_eq A θ_star θ_hat η] at hsub
  rw [phaseRetrievalError_def]; linarith

/-- Constrained least-squares specialization of
`phaseRetrievalError_le_two_mul_sum_noise_of_loss_le`: whenever
$\hat{\theta} \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$, $\theta_\star \in \Theta$, and
$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$,
$$\mathcal{E}(A; \theta_\star, \hat{\theta}) \le
2 \sum_{t=1}^m \eta_t \langle A_t, \hat{\theta} - \theta_\star \rangle
\langle A_t, \hat{\theta} + \theta_\star \rangle.$$ -/
theorem phaseRetrievalError_le_two_mul_sum_noise {d m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {A : Fin m → EuclideanSpace ℝ (Fin d)}
    {X η : Fin m → ℝ} {θ_star θ_hat : EuclideanSpace ℝ (Fin d)}
    (hLS : IsLeastSquaresEstimator Θ A X θ_hat) (hθ_star : θ_star ∈ Θ)
    (hX : ∀ t : Fin m, X t = ⟪A t, θ_star⟫_ℝ ^ 2 + η t) :
    phaseRetrievalError A θ_star θ_hat ≤
      2 * ∑ t : Fin m, η t * (⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ) :=
  phaseRetrievalError_le_two_mul_sum_noise_of_loss_le A X η θ_star θ_hat hX (hLS.2 θ_star hθ_star)

/-! ### 2. Net Perturbation Algebra and Repaired Theorem 10 (`thm:conc`) -/

/-- Single-term quartic perturbation bound on the unit ball: for any
$a, \theta_\star, \theta, \alpha \in \mathbb{B}^d_1$ and $\varepsilon \ge 0$ with
$\|\alpha - \theta\| \le \varepsilon$,
$$\langle a, \alpha - \theta_\star \rangle^2 \langle a, \alpha + \theta_\star \rangle^2 \le
\langle a, \theta - \theta_\star \rangle^2 \langle a, \theta + \theta_\star \rangle^2 +
12 \varepsilon + 13 \varepsilon^2 + 6 \varepsilon^3 + \varepsilon^4.$$ -/
theorem thm_conc_net_perturbation_term {d : ℕ}
    {a θ_star θ α : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ euclideanBall d 1) (hθ_star : θ_star ∈ euclideanBall d 1)
    (hθ : θ ∈ euclideanBall d 1) {ε : ℝ} (hε : 0 ≤ ε) (hdist : ‖α - θ‖ ≤ ε) :
    ⟪a, α - θ_star⟫_ℝ ^ 2 * ⟪a, α + θ_star⟫_ℝ ^ 2 ≤
      ⟪a, θ - θ_star⟫_ℝ ^ 2 * ⟪a, θ + θ_star⟫_ℝ ^ 2 +
        12 * ε + 13 * ε ^ 2 + 6 * ε ^ 3 + ε ^ 4 := by
  have ha_norm : ‖a‖ ≤ 1 := mem_euclideanBall_iff.mp ha
  have hθ_star_norm : ‖θ_star‖ ≤ 1 := mem_euclideanBall_iff.mp hθ_star
  have hθ_norm : ‖θ‖ ≤ 1 := mem_euclideanBall_iff.mp hθ
  let Δ : EuclideanSpace ℝ (Fin d) := α - θ
  have hΔ : |⟪a, Δ⟫_ℝ| ≤ ε :=
    (abs_real_inner_le_norm a Δ).trans
      ((mul_le_mul ha_norm hdist (norm_nonneg Δ) zero_le_one).trans_eq (one_mul ε))
  have h_theta_abs : |⟪a, θ⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm a θ).trans
      ((mul_le_mul ha_norm hθ_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h_star_abs : |⟪a, θ_star⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm a θ_star).trans
      ((mul_le_mul ha_norm hθ_star_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h_theta_sq : ⟪a, θ⟫_ℝ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h_theta_abs 2).trans_eq (one_pow 2)
  have h_star_sq : ⟪a, θ_star⟫_ℝ ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h_star_abs 2).trans_eq (one_pow 2)
  have hu : |⟪a, θ⟫_ℝ ^ 2 - ⟪a, θ_star⟫_ℝ ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg ⟪a, θ⟫_ℝ, sq_nonneg ⟪a, θ_star⟫_ℝ]
  let u : ℝ := ⟪a, θ⟫_ℝ ^ 2 - ⟪a, θ_star⟫_ℝ ^ 2
  let r : ℝ := 2 * ⟪a, Δ⟫_ℝ * ⟪a, θ⟫_ℝ + ⟪a, Δ⟫_ℝ ^ 2
  have h_alpha_prod : ⟪a, α - θ_star⟫_ℝ * ⟪a, α + θ_star⟫_ℝ = u + r := by
    have hα : ⟪a, α⟫_ℝ = ⟪a, θ⟫_ℝ + ⟪a, Δ⟫_ℝ := by
      rw [← inner_add_right, show θ + Δ = α by simp [Δ]]
    dsimp only [u, r]; rw [inner_sub_right, inner_add_right, hα]; ring
  have hr : |r| ≤ 2 * ε + ε ^ 2 := by
    dsimp only [r]
    calc |2 * ⟪a, Δ⟫_ℝ * ⟪a, θ⟫_ℝ + ⟪a, Δ⟫_ℝ ^ 2|
      _ ≤ |2 * ⟪a, Δ⟫_ℝ * ⟪a, θ⟫_ℝ| + |⟪a, Δ⟫_ℝ ^ 2| := abs_add_le _ _
      _ = 2 * (|⟪a, Δ⟫_ℝ| * |⟪a, θ⟫_ℝ|) + |⟪a, Δ⟫_ℝ| ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc, abs_pow]
      _ ≤ 2 * (ε * 1) + ε ^ 2 := by gcongr
      _ = 2 * ε + ε ^ 2 := by ring
  have h_u_sq : u ^ 2 = ⟪a, θ - θ_star⟫_ℝ ^ 2 * ⟪a, θ + θ_star⟫_ℝ ^ 2 := by
    dsimp only [u]; rw [inner_sub_right, inner_add_right]; ring
  have h_ur : 2 * (u * r) ≤ 2 * (1 * (2 * ε + ε ^ 2)) := by
    calc 2 * (u * r) ≤ 2 * |u * r| := by gcongr; exact le_abs_self _
      _ = 2 * (|u| * |r|) := by rw [abs_mul]
      _ ≤ 2 * (1 * (2 * ε + ε ^ 2)) := by gcongr
  have h_r_sq : r ^ 2 ≤ (2 * ε + ε ^ 2) ^ 2 := by
    rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  calc ⟪a, α - θ_star⟫_ℝ ^ 2 * ⟪a, α + θ_star⟫_ℝ ^ 2
    _ = (⟪a, α - θ_star⟫_ℝ * ⟪a, α + θ_star⟫_ℝ) ^ 2 := by ring
    _ = (u + r) ^ 2 := by rw [h_alpha_prod]
    _ = u ^ 2 + 2 * (u * r) + r ^ 2 := by ring
    _ ≤ ⟪a, θ - θ_star⟫_ℝ ^ 2 * ⟪a, θ + θ_star⟫_ℝ ^ 2 +
          2 * (1 * (2 * ε + ε ^ 2)) + (2 * ε + ε ^ 2) ^ 2 := by rw [← h_u_sq]; linarith
    _ = ⟪a, θ - θ_star⟫_ℝ ^ 2 * ⟪a, θ + θ_star⟫_ℝ ^ 2 +
          4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 := by ring
    _ ≤ ⟪a, θ - θ_star⟫_ℝ ^ 2 * ⟪a, θ + θ_star⟫_ℝ ^ 2 +
          12 * ε + 13 * ε ^ 2 + 6 * ε ^ 3 + ε ^ 4 := by linarith [sq_nonneg ε, pow_nonneg hε 3]

/-- For $\varepsilon \in [0, 1]$,
$12 \varepsilon + 13 \varepsilon^2 + 6 \varepsilon^3 + \varepsilon^4 \le 32 \varepsilon$. -/
lemma poly_perturbation_le_thirty_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    12 * ε + 13 * ε ^ 2 + 6 * ε ^ 3 + ε ^ 4 ≤ 32 * ε := by
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h4 : ε ^ 4 ≤ ε := by nlinarith
  linarith

/-- Summed perturbation bound over $m$ observations at scale $\varepsilon = 1 / (32 m)$: for
$m \ge 1$, $A_t, \theta_\star, \theta \in \mathbb{B}^d_1$, and $\|\alpha - \theta\| \le 1 / (32 m)$,
$$\mathcal{E}(A; \theta_\star, \alpha) \le \mathcal{E}(A; \theta_\star, \theta) + 1.$$ -/
theorem thm_conc_net_perturbation_sum {d m : ℕ} (hm : 0 < m)
    {A : Fin m → EuclideanSpace ℝ (Fin d)} (hA : ∀ t, A t ∈ euclideanBall d 1)
    {θ_star θ α : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ euclideanBall d 1)
    (hθ : θ ∈ euclideanBall d 1) (hdist : ‖α - θ‖ ≤ 1 / (32 * (m : ℝ))) :
    phaseRetrievalError A θ_star α ≤ phaseRetrievalError A θ_star θ + 1 := by
  let ε : ℝ := 1 / (32 * (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by dsimp only [ε]; rw [div_le_iff₀ (by positivity)]; linarith
  rw [phaseRetrievalError_def, phaseRetrievalError_def]
  calc ∑ t : Fin m, ⟪A t, α - θ_star⟫_ℝ ^ 2 * ⟪A t, α + θ_star⟫_ℝ ^ 2
    _ ≤ ∑ t : Fin m, (⟪A t, θ - θ_star⟫_ℝ ^ 2 * ⟪A t, θ + θ_star⟫_ℝ ^ 2 + 32 * ε) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hterm := thm_conc_net_perturbation_term (hA t) hθ_star hθ hε0 hdist
      have hpoly := poly_perturbation_le_thirty_two_mul hε0 hε1
      linarith
    _ = (∑ t : Fin m, ⟪A t, θ - θ_star⟫_ℝ ^ 2 * ⟪A t, θ + θ_star⟫_ℝ ^ 2) + (m : ℝ) * (32 * ε) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = (∑ t : Fin m, ⟪A t, θ - θ_star⟫_ℝ ^ 2 * ⟪A t, θ + θ_star⟫_ℝ ^ 2) + 1 := by
      congr 1; dsimp only [ε]; field_simp [hm_pos.ne']

/-- Finite-cover least-squares concentration with sharp constant $8$ (``): if
$\mathcal{C} \subseteq \mathbb{R}^d$ is a nonempty finite set and
$\hat{\theta} : \Omega \to \mathcal{C}$ satisfies the basic least-squares inequality
$\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega)) \le
2 \sum_{t=1}^m \eta_t(\omega) \langle A_t, \hat{\theta}(\omega) - \theta_\star \rangle
\langle A_t, \hat{\theta}(\omega) + \theta_\star \rangle$, then for every $\delta \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
8 \log\left(\frac{|\mathcal{C}|}{\delta}\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} \le \delta.$$ -/
theorem thm_conc_finite_cover_eight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star : EuclideanSpace ℝ (Fin d)) {η : Ω → Fin m → ℝ}
    (hη : IsIndepSubgaussianNoise μ m η)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hmem : ∀ ω, θ_hat ω ∈ C)
    (hbasic : ∀ ω, phaseRetrievalError A θ_star (θ_hat ω) ≤
      2 * ∑ t : Fin m, η ω t * (⟪A t, θ_hat ω - θ_star⟫_ℝ * ⟪A t, θ_hat ω + θ_star⟫_ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | 8 * Real.log ((C.card : ℝ) / δ) ≤ phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ := by
  let τ : ℝ := 8 * Real.log ((C.card : ℝ) / δ)
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hC_ge_one : (1 : ℝ) ≤ C.card := Nat.one_le_cast.mpr hC.card_pos
  have hratio_gt_one : 1 < (C.card : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((C.card : ℝ) / δ) := Real.log_pos hratio_gt_one
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
    fun α t ↦ ⟪A t, α - θ_star⟫_ℝ * ⟪A t, α + θ_star⟫_ℝ
  let E_α : EuclideanSpace ℝ (Fin d) → Set Ω :=
    fun α ↦ {ω | τ ≤ phaseRetrievalError A θ_star α ∧
      phaseRetrievalError A θ_star α ≤ 2 * ∑ t : Fin m, w α t * η ω t}
  have hsub : {ω | τ ≤ phaseRetrievalError A θ_star (θ_hat ω)} ⊆ ⋃ α ∈ C, E_α α := fun ω hω ↦ by
    simp only [Set.mem_iUnion, exists_prop, E_α, Set.mem_ofPred_eq]
    exact ⟨θ_hat ω, hmem ω, hω, by simpa only [w, mul_comm (η ω _)] using hbasic ω⟩
  have hbound_α : ∀ α ∈ C, μ.real (E_α α) ≤ δ / (C.card : ℝ) := fun α _ ↦ by
    by_cases hS : τ ≤ phaseRetrievalError A θ_star α
    · let c : ℝ≥0 := ∑ t : Fin m, NNReal.mk (w α t ^ 2) (sq_nonneg (w α t))
      have hc_coe : (c : ℝ) = phaseRetrievalError A θ_star α := by
        simp only [c, w, phaseRetrievalError_def, NNReal.coe_sum, NNReal.coe_mk, mul_pow]
      have hS_pos : 0 < phaseRetrievalError A θ_star α := hτ_pos.trans_le hS
      have hc_pos : 0 < c := by rw [← NNReal.coe_pos, hc_coe]; exact hS_pos
      have hsubG := hη.hasSubgaussianMGF_weighted_sum (w α)
      have hsub_E : E_α α ⊆
          {ω | phaseRetrievalError A θ_star α / 2 ≤ ∑ t : Fin m, w α t * η ω t} := by
        intro ω hω; simp only [E_α, Set.mem_ofPred_eq] at hω ⊢; linarith
      have hfin : IsFiniteMeasure μ := hsubG.isFiniteMeasure
      calc μ.real (E_α α)
        _ ≤ μ.real {ω | phaseRetrievalError A θ_star α / 2 ≤ ∑ t : Fin m, w α t * η ω t} :=
          measureReal_mono hsub_E (measure_ne_top μ _)
        _ ≤ Real.exp (-(phaseRetrievalError A θ_star α / 2) ^ 2 / (2 * (c : ℝ))) :=
          hsubG.measure_ge_le_of_pos hc_pos (div_nonneg hS_pos.le zero_le_two)
        _ = Real.exp (-phaseRetrievalError A θ_star α / 8) := by
          congr 1; rw [hc_coe]; field_simp [hS_pos.ne']; ring
        _ ≤ Real.exp (-τ / 8) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Real.log ((C.card : ℝ) / δ)) := by congr 1; dsimp only [τ]; ring
        _ = δ / (C.card : ℝ) := by rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hδ0), inv_div]
    · have hempty : E_α α = ∅ := by ext ω; simp [E_α, hS]
      rw [hempty, measureReal_empty]; exact div_nonneg hδ0.le hC_pos.le
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {ω : Ω | τ ≤ phaseRetrievalError A θ_star (θ_hat ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        phaseRetrievalError_def, Finset.univ_eq_empty, Finset.sum_empty]
      exact hτ_pos
    rw [hempty, measureReal_empty]; exact hδ0.le
  · have hfin : IsFiniteMeasure μ := (hη.1 ⟨0, hm⟩).isFiniteMeasure
    calc μ.real {ω | τ ≤ phaseRetrievalError A θ_star (θ_hat ω)}
      _ ≤ μ.real (⋃ α ∈ C, E_α α) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ α ∈ C, μ.real (E_α α) := measureReal_biUnion_finset_le C E_α
      _ ≤ ∑ _α ∈ C, (δ / (C.card : ℝ)) := Finset.sum_le_sum hbound_α
      _ = (C.card : ℝ) * (δ / (C.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'

/-- Finite-cover least-squares concentration with paper constant $9$ (``): under
the hypotheses of `thm_conc_finite_cover_eight`, for every $\delta \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
9 \log\left(\frac{|\mathcal{C}|}{\delta}\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} \le \delta.$$ -/
theorem thm_conc_finite_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star : EuclideanSpace ℝ (Fin d)) {η : Ω → Fin m → ℝ}
    (hη : IsIndepSubgaussianNoise μ m η)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)} (hmem : ∀ ω, θ_hat ω ∈ C)
    (hbasic : ∀ ω, phaseRetrievalError A θ_star (θ_hat ω) ≤
      2 * ∑ t : Fin m, η ω t * (⟪A t, θ_hat ω - θ_star⟫_ℝ * ⟪A t, θ_hat ω + θ_star⟫_ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | 9 * Real.log ((C.card : ℝ) / δ) ≤ phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ := by
  have hC_ge_one : (1 : ℝ) ≤ C.card := Nat.one_le_cast.mpr hC.card_pos
  have hratio : 1 < (C.card : ℝ) / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((C.card : ℝ) / δ) := Real.log_pos hratio
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {ω : Ω | 9 * Real.log ((C.card : ℝ) / δ) ≤
        phaseRetrievalError A θ_star (θ_hat ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        phaseRetrievalError_def, Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    rw [hempty, measureReal_empty]; exact hδ0.le
  · have hfin : IsFiniteMeasure μ := (hη.1 ⟨0, hm⟩).isFiniteMeasure
    have hsub : {ω | 9 * Real.log ((C.card : ℝ) / δ) ≤ phaseRetrievalError A θ_star (θ_hat ω)} ⊆
        {ω | 8 * Real.log ((C.card : ℝ) / δ) ≤ phaseRetrievalError A θ_star (θ_hat ω)} :=
      fun _ hω ↦ (by linarith : 8 * Real.log ((C.card : ℝ) / δ) ≤
        9 * Real.log ((C.card : ℝ) / δ)).trans hω
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (thm_conc_finite_cover_eight A θ_star hη hC hmem hbasic hδ0 hδ1)

/-- Discrete least-squares concentration (``) for a minimizer of
$\mathcal{L}(\theta)$ over a finite set $\mathcal{C} \subseteq \mathbb{R}^d$ containing
$\theta_\star$: for every $\delta \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
9 \log\left(\frac{|\mathcal{C}|}{\delta}\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} \le \delta.$$ -/
theorem thm_conc_discrete_leastSquares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star : EuclideanSpace ℝ (Fin d)) {X η : Ω → Fin m → ℝ}
    (hη : IsIndepSubgaussianNoise μ m η)
    (hX : ∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hθ_star : θ_star ∈ C)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    (hLS : ∀ ω, IsLeastSquaresEstimator (C : Set (EuclideanSpace ℝ (Fin d))) A (X ω) (θ_hat ω))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | 9 * Real.log ((C.card : ℝ) / δ) ≤ phaseRetrievalError A θ_star (θ_hat ω)} ≤ δ :=
  thm_conc_finite_cover A θ_star hη ⟨θ_star, hθ_star⟩
    (fun ω ↦ Finset.mem_coe.mp (hLS ω).1)
    (fun ω ↦ phaseRetrievalError_le_two_mul_sum_noise (hLS ω)
      (Finset.mem_coe.mpr hθ_star) (hX ω))
    hδ0 hδ1

/-! ### 3. Counterexample to the Single-Scale $N_{1/(32n)}(\Theta)$ Formula -/

/-- Any nonempty set $\Theta \subseteq \overline{B}(\theta_\star, \varepsilon)$ contained in a
closed ball of radius $\varepsilon$ has external covering number $N_\varepsilon(\Theta) = 1$. -/
theorem externalCoveringNumber_eq_one_of_subset_closedBall {d : ℕ} {ε : ℝ≥0}
    {θ_star : EuclideanSpace ℝ (Fin d)} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hΘ_ne : Θ.Nonempty) (hΘ_sub : Θ ⊆ Metric.closedBall θ_star ε) :
    Metric.externalCoveringNumber ε Θ = 1 := by
  have hcov : Metric.IsCover ε Θ {θ_star} :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr (by simpa using hΘ_sub)
  refine le_antisymm (hcov.externalCoveringNumber_le_encard.trans_eq (by simp))
    (Order.one_le_iff_pos.mpr (Metric.externalCoveringNumber_pos_iff.mpr hΘ_ne))

/-- The Rademacher coordinate sequence on `Fin m → Bool` under `rademacherProductMeasure (Fin m)`
satisfies `IsIndepSubgaussianNoise`. -/
theorem isIndepSubgaussianNoise_rademacher (m : ℕ) :
    IsIndepSubgaussianNoise (rademacherProductMeasure (Fin m)) m
      (fun ω t ↦ rademacherEuclideanVec (Fin m) ω t) := by
  have hvec := isSubgaussianVec_rademacherEuclideanVec (Fin m)
  refine ⟨fun t ↦ hvec.hasSubgaussianMGF_coord_euclideanSpace t, ?_⟩
  have hφ : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  rw [rademacherProductMeasure_def]; exact iIndepFun_pi fun _ ↦ hφ.aemeasurable

/-- Counterexample to the literal single-scale $N_{1/(32m)}(\Theta)$ concentration bound
(``, `rank-1.tex` line 795): for $d = 1, m = 1$,
$\theta_\star = \frac{1}{2} e_0 \in \mathbb{B}^1_1$, $A_0 = e_0 \in \mathbb{B}^1_1$, and
$\Theta = \overline{B}(\theta_\star, 1/32) \subseteq \mathbb{B}^1_1$, we have
$N_{1/(32 \cdot 1)}(\Theta) = 1$, independent $1$-sub-Gaussian Rademacher noise $\eta_0 \in
\{-1, +1\}$, and an exact constrained least-squares minimizer
$\hat{\theta}(\omega) \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$ such that for
$\delta = \exp(-(31/1024)^2 / 9) \in (0, 1)$,
$$\mu^{\mathrm{real}}\left\{\omega \;\middle|\;
9 \log\left(\frac{N_{1/(32m)}(\Theta)}{\delta}\right) \le
\mathcal{E}(A; \theta_\star, \hat{\theta}(\omega))\right\} = 1 > \delta.$$ -/
theorem thm_conc_single_scale_counterexample :
    ∃ (d m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Θ : Set (EuclideanSpace ℝ (Fin d)))
      (A : Fin m → EuclideanSpace ℝ (Fin d)) (θ_star : EuclideanSpace ℝ (Fin d))
      (η X : Ω → Fin m → ℝ) (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
      0 < d ∧ 0 < m ∧ θ_star ∈ Θ ∧ Θ ⊆ euclideanBall d 1 ∧
      (∀ t : Fin m, A t ∈ euclideanBall d 1) ∧ IsIndepSubgaussianNoise μ m η ∧
      (∀ ω t, X ω t = ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t) ∧
      (∀ ω, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω)) ∧
      Metric.externalCoveringNumber ⟨1 / (32 * (m : ℝ)), by positivity⟩ Θ = 1 ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      δ < μ.real {ω |
        9 * Real.log
          (((Metric.externalCoveringNumber ⟨1 / (32 * (m : ℝ)), by positivity⟩ Θ).toNat : ℝ) /
            δ) ≤
          phaseRetrievalError A θ_star (θ_hat ω)} := by
  let e0 : EuclideanSpace ℝ (Fin 1) := stdBasisVec 1 0
  let θ_star : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e0
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall θ_star (1 / 32 : ℝ)
  let A : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
  let μ : Measure (Fin 1 → Bool) := rademacherProductMeasure (Fin 1)
  let η : (Fin 1 → Bool) → Fin 1 → ℝ := fun ω t ↦ rademacherEuclideanVec (Fin 1) ω t
  let X : (Fin 1 → Bool) → Fin 1 → ℝ := fun ω t ↦ ⟪A t, θ_star⟫_ℝ ^ 2 + η ω t
  let θ_hat : (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ if ω 0 then (17 / 32 : ℝ) • e0 else (15 / 32 : ℝ) • e0
  let δ : ℝ := Real.exp (-((31 / 1024 : ℝ) ^ 2) / 9)
  have he0_norm : ‖e0‖ = 1 := norm_stdBasisVec 1 0
  have hθ_star_mem_Θ : θ_star ∈ Θ := Metric.mem_closedBall_self (by norm_num)
  have hΘ_sub : Θ ⊆ euclideanBall 1 1 := fun x hx ↦ by
    rw [mem_euclideanBall_iff]
    have hdist : ‖x - θ_star‖ ≤ 1 / 32 := by simpa [Θ, dist_eq_norm] using hx
    have hstar_norm : ‖θ_star‖ = 1 / 2 := by simp [θ_star, norm_smul, he0_norm]
    calc ‖x‖ = ‖(x - θ_star) + θ_star‖ := by abel_nf
      _ ≤ ‖x - θ_star‖ + ‖θ_star‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hA_mem : ∀ t : Fin 1, A t ∈ euclideanBall 1 1 :=
    fun _ ↦ stdBasisVec_mem_euclideanBall 1 0
  let ε : ℝ≥0 := ⟨1 / (32 * ((1 : ℕ) : ℝ)), by positivity⟩
  have hε_val : (ε : ℝ) = 1 / 32 := by change (1 / (32 * ((1 : ℕ) : ℝ))) = 1 / 32; norm_num
  have hcov : Metric.externalCoveringNumber ε Θ = 1 := by
    refine externalCoveringNumber_eq_one_of_subset_closedBall (θ_star := θ_star)
      ⟨θ_star, hθ_star_mem_Θ⟩ ?_
    rw [hε_val]
  have hx_mem_Θ_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ Θ ↔ (15 / 32 : ℝ) ≤ x 0 ∧ x 0 ≤ (17 / 32 : ℝ) := fun x ↦ by
    have hsub : x - θ_star = (x 0 - 1 / 2) • e0 := by ext i; fin_cases i; simp [θ_star, e0]
    rw [show x ∈ Θ ↔ ‖x - θ_star‖ ≤ 1 / 32 by simp [Θ, dist_eq_norm],
      hsub, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hLS : ∀ ω : Fin 1 → Bool, IsLeastSquaresEstimator Θ A (X ω) (θ_hat ω) := fun ω ↦ by
    have h_inner_A : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪A 0, x⟫_ℝ = x 0 :=
      fun x ↦ inner_stdBasisVec_left 1 0 x
    have h_loss : ∀ x : EuclideanSpace ℝ (Fin 1),
        leastSquaresLoss A (X ω) x = (1 / 2 : ℝ) * (X ω 0 - (x 0) ^ 2) ^ 2 := fun x ↦ by
      simp [leastSquaresLoss_def, h_inner_A]
    have hX0 : X ω 0 = (1 / 4 : ℝ) + (if ω 0 then 1 else -1) := by
      have hstar0 : θ_star 0 = 1 / 2 := by simp [θ_star, e0]
      simp only [X, h_inner_A, hstar0, η, rademacherEuclideanVec_apply]; ring_nf
    cases hω : ω 0
    · have h_hat0 : (θ_hat ω) 0 = 15 / 32 := by simp [θ_hat, hω, e0]
      have hX0_val : X ω 0 = -3 / 4 := by rw [hX0, hω]; norm_num
      refine ⟨(hx_mem_Θ_iff _).mpr (by rw [h_hat0]; constructor <;> norm_num), fun θ hθ ↦ ?_⟩
      obtain ⟨hθ_lo, hθ_hi⟩ := (hx_mem_Θ_iff θ).mp hθ
      have hsq : (15 / 32 : ℝ) ^ 2 ≤ (θ 0) ^ 2 ∧ (θ 0) ^ 2 ≤ (17 / 32 : ℝ) ^ 2 :=
        ⟨by nlinarith, by nlinarith⟩
      rw [h_loss, h_loss, hX0_val, h_hat0]; nlinarith [hsq.1, hsq.2]
    · have h_hat0 : (θ_hat ω) 0 = 17 / 32 := by simp [θ_hat, hω, e0]
      have hX0_val : X ω 0 = 5 / 4 := by rw [hX0, hω]; norm_num
      refine ⟨(hx_mem_Θ_iff _).mpr (by rw [h_hat0]; constructor <;> norm_num), fun θ hθ ↦ ?_⟩
      obtain ⟨hθ_lo, hθ_hi⟩ := (hx_mem_Θ_iff θ).mp hθ
      have hsq : (15 / 32 : ℝ) ^ 2 ≤ (θ 0) ^ 2 ∧ (θ 0) ^ 2 ≤ (17 / 32 : ℝ) ^ 2 :=
        ⟨by nlinarith, by nlinarith⟩
      rw [h_loss, h_loss, hX0_val, h_hat0]; nlinarith [hsq.1, hsq.2]
  have herr : ∀ ω : Fin 1 → Bool,
      (31 / 1024 : ℝ) ^ 2 ≤ phaseRetrievalError A θ_star (θ_hat ω) := fun ω ↦ by
    rw [phaseRetrievalError_eq_sum_sq_sub, Fin.sum_univ_one,
      inner_stdBasisVec_left, inner_stdBasisVec_left]
    have hstar0 : θ_star 0 = 1 / 2 := by simp [θ_star, e0]
    rw [hstar0]; cases hω : ω 0 <;> simp [θ_hat, hω, e0] <;> norm_num
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hthreshold :
      9 * Real.log (((Metric.externalCoveringNumber ε Θ).toNat : ℝ) / δ) =
        (31 / 1024 : ℝ) ^ 2 := by
    rw [hcov, ENat.toNat_one, Nat.cast_one]
    dsimp only [δ]; rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hevent_univ :
      {ω : Fin 1 → Bool |
        9 * Real.log (((Metric.externalCoveringNumber ε Θ).toNat : ℝ) / δ) ≤
          phaseRetrievalError A θ_star (θ_hat ω)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hthreshold]; exact herr ω
  refine ⟨1, 1, Fin 1 → Bool, inferInstance, μ, inferInstance, Θ, A, θ_star, η, X, θ_hat, δ,
    Nat.zero_lt_one, Nat.zero_lt_one, hθ_star_mem_Θ, hΘ_sub, hA_mem,
    isIndepSubgaussianNoise_rademacher 1, fun _ _ ↦ rfl, hLS, hcov, hδ_mem, ?_⟩
  rw [hevent_univ, probReal_univ]; exact hδ_mem.2

end Papers.arxiv_2106_01660

