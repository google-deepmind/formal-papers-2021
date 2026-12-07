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

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Bandit Phase Retrieval: Core Carriers, Interaction Model, Regret, and Technical Lemmas

This module formalizes the foundational geometric, probabilistic, and decision-theoretic definitions
for *Bandit Phase Retrieval* (`arXiv:2106.01660v2`), together with the technical inequalities from
Appendix A.

## Main declarations

- `Papers.arxiv_2106_01660.EuclideanVec`, `Papers.arxiv_2106_01660.euclideanBall`,
  `Papers.arxiv_2106_01660.euclideanSphere`, `Papers.arxiv_2106_01660.stdBasisVec`:
  Euclidean vector space $\mathbb{R}^d$, closed ball $\mathbb{B}^d_r$, sphere
  $\mathbb{S}^{d-1}_r$, and standard orthonormal basis $e_1, \dots, e_d$.
- `Papers.arxiv_2106_01660.stdGaussianSeqMeasure`,
  `Papers.arxiv_2106_01660.stdGaussianVecMeasure`,
  `Papers.arxiv_2106_01660.sphereProj`,
  `Papers.arxiv_2106_01660.uniformSphereMeasure`,
  `Papers.arxiv_2106_01660.uniformSubspaceSphereMeasure`: product standard Gaussian laws on
  $\mathbb{R}^n$ and $\mathbb{R}^d$, radial projection onto $\mathbb{S}^{d-1}_r$, and uniform
  spherical measures on $\mathbb{S}^{d-1}_r$ and $\mathbb{S}^{d-1}_1 \cap V$.
- `Papers.arxiv_2106_01660.PolicySeed`, `Papers.arxiv_2106_01660.policySeedMeasure`,
  `Papers.arxiv_2106_01660.envMeasure`, `Papers.arxiv_2106_01660.Policy`,
  `Papers.arxiv_2106_01660.rewardPrefix`, `Papers.arxiv_2106_01660.playedAction`,
  `Papers.arxiv_2106_01660.observedReward`, `Papers.arxiv_2106_01660.fullRewards`,
  `Papers.arxiv_2106_01660.recommendedAction`,
  `Papers.arxiv_2106_01660.IsNonAdaptivePolicy`: $n$-round bandit phase retrieval interaction
  model with observation equation $X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$, internal
  policy randomization independent of $(\theta_\star, \eta)$, and non-adaptive policy predicate.
- `Papers.arxiv_2106_01660.cumulativeRegret`, `Papers.arxiv_2106_01660.minimaxRegret`,
  `Papers.arxiv_2106_01660.cumulativeRegret_missing_n_counterexample`,
  `Papers.arxiv_2106_01660.simpleRegret`, `Papers.arxiv_2106_01660.minimaxSimpleRegret`:
  expected cumulative regret $\mathrm{Reg}_n(\pi, \theta_\star)$, minimax cumulative regret
  $\mathrm{Reg}_n^\star$, simple regret $\mathrm{reg}_n(\pi, \theta_\star)$, and minimax simple
  regret $\mathrm{reg}_n^\star$, together with their closed-form identities and erratum
  counterexample.
- `Papers.arxiv_2106_01660.leastSquaresLoss`,
  `Papers.arxiv_2106_01660.IsLeastSquaresEstimator`,
  `Papers.arxiv_2106_01660.leastSquaresLoss_neg`,
  `Papers.arxiv_2106_01660.leastSquaresLoss_sub_eq`: quartic phase-retrieval least-squares loss
  $\mathcal{L}(\theta)$, sign symmetry, and basic decomposition identity.
- `Papers.arxiv_2106_01660.lem_curve`,
  `Papers.arxiv_2106_01660.sq_inner_unit_sub_sq_inner_le`,
  `Papers.arxiv_2106_01660.lem_gaussian_sharp`,
  `Papers.arxiv_2106_01660.lem_gaussian`,
  `Papers.arxiv_2106_01660.lem_gaussian_zero_weights_counterexample`: technical curvature
  inequality (``) and Gaussian weighted-average tail bounds
  (``) under standard Lean axioms.

## Source correspondence

Corresponds to `rank-1.tex`:
- Section 1 (`Problem setting` and `Notation`, lines 185–249): `EuclideanVec`, `euclideanBall`,
  `euclideanSphere`, `stdBasisVec`, `Policy`, `IsNonAdaptivePolicy`, `cumulativeRegret`,
  `cumulativeRegret_missing_n_counterexample`, `minimaxRegret`, `simpleRegret`,
  `minimaxSimpleRegret`.
- Section 4 and Appendix B (``, ``, lines 381–385, 780–808):
  `leastSquaresLoss`, `IsLeastSquaresEstimator`, `leastSquaresLoss_neg`,
  `leastSquaresLoss_sub_eq`.
- Appendix A (``, ``, lines 749–758):
  `lem_curve`, `sq_inner_unit_sub_sq_inner_le`, `lem_gaussian_sharp`, `lem_gaussian`,
  `lem_gaussian_zero_weights_counterexample`.

## Formalization Notes

- In Section 1 (line 198), the second displayed equality writes
  $\mathrm{Reg}_n(\pi, \theta_\star) = r^2 - \mathbb{E}[\sum_{t=1}^n \langle A_t, \theta_\star
  \rangle^2]$, omitting the factor $n$ before $r^2 = \|\theta_\star\|^2$ when summing
  $\max_{a \in \mathbb{B}^d_1} \langle a, \theta_\star \rangle^2 = \|\theta_\star\|^2$ over
  $t = 1, \dots, n$ (contrast with Section 4, line 421, Section 6, line 634, and
  `lower_bound.tex` line 70). Theorem `cumulativeRegret_eq` proves the exact identity
  $\mathrm{Reg}_n(\pi, \theta_\star) = n \|\theta_\star\|^2 -
  \mathbb{E}[\sum_{t=1}^n \langle A_t, \theta_\star \rangle^2]$, and
  `cumulativeRegret_missing_n_counterexample` refutes the missing-$n$ formula at $d = 1, n = 2$.
- In Appendix A (``, line 756), the square-root threshold for the weighted
  average $\frac{1}{n} \sum_{t=1}^n a_t X_t$ has denominator $n$ rather than $n^2$ inside the
  square root; for $n \ge 1$ the $n^2$-denominator bound (`lem_gaussian_sharp`) is stronger and
  implies the literal $n$-denominator statement (`lem_gaussian`). Also, for the identically zero
  weight vector $a = 0$ and $\delta < 1$, weak inequality $\ge 0$ inside the event gives probability
  $1 > \delta$ (`lem_gaussian_zero_weights_counterexample`); we prove both the non-zero weight
  weak-inequality form (`lem_gaussian_sharp`, `lem_gaussian`) and the arbitrary-weight
  strict-inequality form (`lem_gaussian_sharp_gt`, `lem_gaussian_gt`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Euclidean Carriers, Balls, Spheres, and Standard Basis Vectors -/

/-- The $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev EuclideanVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The closed Euclidean ball $\mathbb{B}^d_r = \{x \in \mathbb{R}^d : \|x\| \le r\}$. -/
noncomputable def euclideanBall (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 r

/-- Definitional equality for `euclideanBall`. -/
lemma euclideanBall_def (d : ℕ) (r : ℝ) :
    euclideanBall d r = Metric.closedBall 0 r := rfl

/-- Membership in `euclideanBall d r` is characterized by $\|x\| \le r$. -/
@[simp, grind =] lemma mem_euclideanBall_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBall d r ↔ ‖x‖ ≤ r := by
  simp [euclideanBall]

/-- The origin belongs to `euclideanBall d r` whenever $r \ge 0$. -/
lemma zero_mem_euclideanBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ euclideanBall d r := by
  simpa using hr

/-- The closed ball `euclideanBall d r` is nonempty whenever $r \ge 0$. -/
lemma euclideanBall_nonempty {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (euclideanBall d r).Nonempty :=
  ⟨0, zero_mem_euclideanBall hr⟩

/-- The closed Euclidean ball `euclideanBall d r` is convex. -/
lemma convex_euclideanBall (d : ℕ) (r : ℝ) :
    Convex ℝ (euclideanBall d r) :=
  convex_closedBall 0 r

/-- The closed Euclidean ball `euclideanBall d r` in $\mathbb{R}^d$ is compact. -/
lemma isCompact_euclideanBall (d : ℕ) (r : ℝ) :
    IsCompact (euclideanBall d r) :=
  isCompact_closedBall 0 r

/-- Monotonicity of `euclideanBall` in the radius $r$. -/
lemma euclideanBall_subset_euclideanBall {d : ℕ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    euclideanBall d r₁ ⊆ euclideanBall d r₂ :=
  Metric.closedBall_subset_closedBall h

/-- The Euclidean sphere $\mathbb{S}^{d-1}_r = \{x \in \mathbb{R}^d : \|x\| = r\}$. -/
noncomputable def euclideanSphere (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere 0 r

/-- Definitional equality for `euclideanSphere`. -/
lemma euclideanSphere_def (d : ℕ) (r : ℝ) :
    euclideanSphere d r = Metric.sphere 0 r := rfl

/-- Membership in `euclideanSphere d r` is characterized by $\|x\| = r$. -/
@[simp, grind =] lemma mem_euclideanSphere_iff {d : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanSphere d r ↔ ‖x‖ = r := by
  simp [euclideanSphere]

/-- The sphere `euclideanSphere d r` is contained in the closed ball `euclideanBall d r`. -/
lemma euclideanSphere_subset_euclideanBall (d : ℕ) (r : ℝ) :
    euclideanSphere d r ⊆ euclideanBall d r :=
  Metric.sphere_subset_closedBall

/-- The Euclidean sphere `euclideanSphere d r` in $\mathbb{R}^d$ is compact. -/
lemma isCompact_euclideanSphere (d : ℕ) (r : ℝ) :
    IsCompact (euclideanSphere d r) :=
  isCompact_sphere 0 r

/-- The $k$-th standard orthonormal basis vector $e_k \in \mathbb{R}^d$. -/
noncomputable def stdBasisVec (d : ℕ) (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single k 1

/-- Definitional equality for `stdBasisVec`. -/
lemma stdBasisVec_def (d : ℕ) (k : Fin d) :
    stdBasisVec d k = EuclideanSpace.single k 1 := rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp, grind =] lemma stdBasisVec_apply (d : ℕ) (k j : Fin d) :
    stdBasisVec d k j = if j = k then 1 else 0 := by
  simp [stdBasisVec, PiLp.single_apply]

/-- Every standard basis vector $e_k \in \mathbb{R}^d$ has unit Euclidean norm. -/
@[simp] lemma norm_stdBasisVec (d : ℕ) (k : Fin d) :
    ‖stdBasisVec d k‖ = 1 := by
  simp [stdBasisVec]

/-- Every standard basis vector $e_k$ belongs to the unit sphere $\mathbb{S}^{d-1}_1$. -/
lemma stdBasisVec_mem_euclideanSphere (d : ℕ) (k : Fin d) :
    stdBasisVec d k ∈ euclideanSphere d 1 := by
  simp

/-- Every standard basis vector $e_k$ belongs to the unit ball $\mathbb{B}^d_1$. -/
lemma stdBasisVec_mem_euclideanBall (d : ℕ) (k : Fin d) :
    stdBasisVec d k ∈ euclideanBall d 1 := by
  simp

/-- Scaling $e_k$ by $r \ge 0$ produces a point on $\mathbb{S}^{d-1}_r$. -/
lemma smul_stdBasisVec_mem_euclideanSphere {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (k : Fin d) :
    r • stdBasisVec d k ∈ euclideanSphere d r := by
  simp [norm_smul, Real.norm_of_nonneg hr]

/-- The sphere $\mathbb{S}^{d-1}_r$ is nonempty whenever $d > 0$ and $r \ge 0$. -/
lemma euclideanSphere_nonempty {d : ℕ} {r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    (euclideanSphere d r).Nonempty :=
  ⟨r • stdBasisVec d ⟨0, hd⟩, smul_stdBasisVec_mem_euclideanSphere hr ⟨0, hd⟩⟩

/-- Inner product with $e_k$ on the left extracts the $k$-th coordinate. -/
@[simp] lemma inner_stdBasisVec_left (d : ℕ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasisVec d k, x⟫_ℝ = x k := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

/-- Inner product with $e_k$ on the right extracts the $k$-th coordinate. -/
@[simp] lemma inner_stdBasisVec_right (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ⟪x, stdBasisVec d k⟫_ℝ = x k := by
  simp [stdBasisVec, EuclideanSpace.inner_single_right]

/-- Parseval identity for the standard basis $(e_k)_{k=1}^d$ in $\mathbb{R}^d$:
$\sum_{k=1}^d \langle e_k, x \rangle^2 = \|x\|^2$. -/
lemma sum_sq_inner_stdBasisVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, ⟪stdBasisVec d k, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-! ### 2. Standard Gaussian and Uniform Spherical Measures -/

/-- The distribution of $n$ independent standard Gaussian random variables on $\mathbb{R}^n$. -/
noncomputable def stdGaussianSeqMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

/-- Definitional equality for `stdGaussianSeqMeasure`. -/
lemma stdGaussianSeqMeasure_def (n : ℕ) :
    stdGaussianSeqMeasure n = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := rfl

instance instIsProbabilityMeasureStdGaussianSeqMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianSeqMeasure n) := by
  rw [stdGaussianSeqMeasure_def]; infer_instance

/-- The standard isotropic Gaussian probability measure $\mathcal{N}(0, I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdGaussianVecMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (WithLp.equiv 2 (Fin d → ℝ)).symm (stdGaussianSeqMeasure d)

/-- Definitional equality for `stdGaussianVecMeasure`. -/
lemma stdGaussianVecMeasure_def (d : ℕ) :
    stdGaussianVecMeasure d =
      Measure.map (WithLp.equiv 2 (Fin d → ℝ)).symm (stdGaussianSeqMeasure d) := rfl

instance instIsProbabilityMeasureStdGaussianVecMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianVecMeasure d) := by
  rw [stdGaussianVecMeasure_def]; infer_instance

/-- Radial projection $x \mapsto (r / \|x\|) x$ onto the sphere $\mathbb{S}^{d-1}_r$ (mapping $0$
to $0$). -/
noncomputable def sphereProj (d : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (r / ‖x‖) • x

/-- Definitional equality for `sphereProj`. -/
lemma sphereProj_def (d : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphereProj d r x = (r / ‖x‖) • x := rfl

/-- `sphereProj` maps $0$ to $0$. -/
@[simp] lemma sphereProj_zero (d : ℕ) (r : ℝ) :
    sphereProj d r 0 = 0 := by
  simp [sphereProj]

/-- For $r \ge 0$ and $x \ne 0$, `sphereProj d r x` has Euclidean norm $r$. -/
@[simp] lemma norm_sphereProj_of_ne_zero {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖sphereProj d r x‖ = r := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [sphereProj, norm_smul, Real.norm_of_nonneg (div_nonneg hr hnorm.le),
    div_mul_cancel₀ _ hnorm.ne']

/-- For $r \ge 0$ and any $x \in \mathbb{R}^d$, `‖sphereProj d r x‖ ≤ r`. -/
lemma norm_sphereProj_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sphereProj d r x‖ ≤ r := by
  by_cases hx : x = 0
  · simp [hx, hr]
  · exact (norm_sphereProj_of_ne_zero hr hx).le

/-- For $r \ge 0$, `sphereProj d r x` always lies in `euclideanBall d r`. -/
lemma sphereProj_mem_euclideanBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    sphereProj d r x ∈ euclideanBall d r := by
  simpa using norm_sphereProj_le hr x

/-- Unit radial projection `sphereProj d 1 x` always lies in the unit ball $\mathbb{B}^d_1$. -/
lemma sphereProj_one_mem_euclideanBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    sphereProj d 1 x ∈ euclideanBall d 1 :=
  sphereProj_mem_euclideanBall zero_le_one x

/-- For $r \ge 0$ and $x \ne 0$, `sphereProj d r x` lies on the sphere $\mathbb{S}^{d-1}_r$. -/
lemma sphereProj_mem_euclideanSphere_of_ne_zero {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    sphereProj d r x ∈ euclideanSphere d r := by
  simpa using norm_sphereProj_of_ne_zero hr hx

/-- Radial projection `sphereProj d r` is Borel measurable. -/
@[fun_prop] lemma measurable_sphereProj (d : ℕ) (r : ℝ) :
    Measurable (sphereProj d r) := by
  unfold sphereProj
  exact (measurable_const.div continuous_norm.measurable).smul measurable_id

/-- The rotationally invariant uniform probability measure on $\mathbb{S}^{d-1}_r$, induced by
projecting a standard Gaussian vector $Z \sim \mathcal{N}(0, I_d)$ via `sphereProj d r`. -/
noncomputable def uniformSphereMeasure (d : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (sphereProj d r) (stdGaussianVecMeasure d)

/-- Definitional equality for `uniformSphereMeasure`. -/
lemma uniformSphereMeasure_def (d : ℕ) (r : ℝ) :
    uniformSphereMeasure d r = Measure.map (sphereProj d r) (stdGaussianVecMeasure d) := rfl

instance instIsProbabilityMeasureUniformSphereMeasure (d : ℕ) (r : ℝ) :
    IsProbabilityMeasure (uniformSphereMeasure d r) := by
  rw [uniformSphereMeasure_def]; infer_instance

/-- The uniform probability measure on the unit sphere $\mathbb{S}^{d-1}_1 \cap V$ of a linear
subspace $V \subseteq \mathbb{R}^d$, induced by orthogonally projecting $Z \sim \mathcal{N}(0, I_d)$
onto $V$ and normalizing. -/
noncomputable def uniformSubspaceSphereMeasure (d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (fun x ↦ sphereProj d 1 (V.starProjection x)) (stdGaussianVecMeasure d)

/-- Definitional equality for `uniformSubspaceSphereMeasure`. -/
lemma uniformSubspaceSphereMeasure_def (d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    uniformSubspaceSphereMeasure d V =
      Measure.map (fun x ↦ sphereProj d 1 (V.starProjection x)) (stdGaussianVecMeasure d) := rfl

instance instIsProbabilityMeasureUniformSubspaceSphereMeasure (d : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (uniformSubspaceSphereMeasure d V) := by
  rw [uniformSubspaceSphereMeasure_def]; infer_instance

/-! ### 3. Bandit Phase Retrieval Interaction Model, Policies, and Non-Adaptivity -/

/-- Internal randomization seed space for an $n$-round policy in dimension $d$, providing
independent Gaussian vectors and scalars for randomized exploration algorithms. -/
abbrev PolicySeed (d n : ℕ) : Type :=
  (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)

/-- Canonical probability law on `PolicySeed d n`. -/
noncomputable def policySeedMeasure (d n : ℕ) : Measure (PolicySeed d n) :=
  (Measure.pi (fun _ : Fin n ↦ stdGaussianVecMeasure d)).prod (stdGaussianSeqMeasure n)

/-- Definitional equality for `policySeedMeasure`. -/
lemma policySeedMeasure_def (d n : ℕ) :
    policySeedMeasure d n =
      (Measure.pi (fun _ : Fin n ↦ stdGaussianVecMeasure d)).prod (stdGaussianSeqMeasure n) := rfl

instance instIsProbabilityMeasurePolicySeedMeasure (d n : ℕ) :
    IsProbabilityMeasure (policySeedMeasure d n) := by
  rw [policySeedMeasure_def]; infer_instance

/-- Joint probability measure of the policy randomization seed $\zeta$ and the independent standard
Gaussian reward noise sequence $(\eta_t)_{t=1}^n$. -/
noncomputable def envMeasure (d n : ℕ) : Measure (PolicySeed d n × (Fin n → ℝ)) :=
  (policySeedMeasure d n).prod (stdGaussianSeqMeasure n)

/-- Definitional equality for `envMeasure`. -/
lemma envMeasure_def (d n : ℕ) :
    envMeasure d n = (policySeedMeasure d n).prod (stdGaussianSeqMeasure n) := rfl

instance instIsProbabilityMeasureEnvMeasure (d n : ℕ) :
    IsProbabilityMeasure (envMeasure d n) := by
  rw [envMeasure_def]; infer_instance

/-- An $n$-round bandit phase retrieval policy in dimension $d$. At each round $t \in [n]$, the
action $A_t \in \mathbb{B}^d_1$ is a measurable function of the policy's internal randomization
seed $\zeta$ and the observed reward history $(X_s)_{s < t}$ (which recursively determines the
previous actions $(A_s)_{s < t}$). At the end of the game, the policy outputs a recommended action
$\widehat{A}_\star \in \mathbb{B}^d_1$ for pure exploration. -/
structure Policy (d n : ℕ) where
  /-- Causal action selection rule at round $t$ given seed $\zeta$ and prior rewards. -/
  act : PolicySeed d n → (t : Fin n) → (Fin t.val → ℝ) → EuclideanSpace ℝ (Fin d)
  /-- Every chosen action lies in the unit ball $\mathbb{B}^d_1$. -/
  act_mem : ∀ (ζ : PolicySeed d n) (t : Fin n) (hist : Fin t.val → ℝ),
    act ζ t hist ∈ euclideanBall d 1
  /-- Joint measurability of action selection at round $t$. -/
  act_measurable : ∀ (t : Fin n),
    Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ act p.1 t p.2)
  /-- Pure-exploration recommendation rule $\widehat{A}_\star$ at the end of $n$ rounds. -/
  recommend : PolicySeed d n → (Fin n → ℝ) → EuclideanSpace ℝ (Fin d)
  /-- The recommended action lies in the unit ball $\mathbb{B}^d_1$. -/
  recommend_mem : ∀ (ζ : PolicySeed d n) (rewards : Fin n → ℝ),
    recommend ζ rewards ∈ euclideanBall d 1
  /-- Joint measurability of the recommendation rule. -/
  recommend_measurable :
    Measurable (fun p : PolicySeed d n × (Fin n → ℝ) ↦ recommend p.1 p.2)

/-- The trivial policy that always plays and recommends $0 \in \mathbb{B}^d_1$. -/
noncomputable def zeroPolicy (d n : ℕ) : Policy d n where
  act _ _ _ := 0
  act_mem _ _ _ := zero_mem_euclideanBall zero_le_one
  act_measurable _ := measurable_const
  recommend _ _ := 0
  recommend_mem _ _ := zero_mem_euclideanBall zero_le_one
  recommend_measurable := measurable_const

noncomputable instance instInhabitedPolicy (d n : ℕ) : Inhabited (Policy d n) :=
  ⟨zeroPolicy d n⟩

/-- Recursive prefix of observed rewards $(X_0, \dots, X_{k-1})$ generated over the first $k \le n$
rounds by policy $\pi$ interacting with parameter $\theta_\star$ under policy seed $\zeta$ and noise
sequence $\eta$. -/
noncomputable def rewardPrefix {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) : (k : ℕ) → (hk : k ≤ n) → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := rewardPrefix π θ ζ η k (Nat.le_of_succ_le hk)
    let a := π.act ζ ⟨k, hk⟩ prev
    let x := ⟪a, θ⟫_ℝ ^ 2 + η ⟨k, hk⟩
    fun i : Fin (k + 1) ↦ if h : i.val < k then prev ⟨i.val, h⟩ else x

/-- The action $A_t \in \mathbb{B}^d_1$ played at round $t$ by policy $\pi$ under parameter $\theta$
and sample point $\omega = (\zeta, \eta)$. -/
noncomputable def playedAction {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin d) :=
  π.act ω.1 t (rewardPrefix π θ ω.1 ω.2 t.val t.isLt.le)

/-- Definitional equality for `playedAction`. -/
lemma playedAction_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction π θ t ω = π.act ω.1 t (rewardPrefix π θ ω.1 ω.2 t.val t.isLt.le) := rfl

/-- The reward $X_t = \langle A_t, \theta \rangle^2 + \eta_t$ observed at round $t$. -/
noncomputable def observedReward {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) : ℝ :=
  ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 + ω.2 t

/-- Definitional equality for `observedReward`. -/
lemma observedReward_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    observedReward π θ t ω = ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 + ω.2 t := rfl

/-- The complete $n$-round reward transcript $(X_t)_{t=1}^n$. -/
noncomputable def fullRewards {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) : Fin n → ℝ :=
  fun t ↦ observedReward π θ t ω

/-- Definitional equality for `fullRewards`. -/
lemma fullRewards_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    fullRewards π θ ω = fun t ↦ observedReward π θ t ω := rfl

/-- The pure-exploration recommended action $\widehat{A}_\star \in \mathbb{B}^d_1$ produced at the
end of $n$ rounds. -/
noncomputable def recommendedAction {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin d) :=
  π.recommend ω.1 (fullRewards π θ ω)

/-- Definitional equality for `recommendedAction`. -/
lemma recommendedAction_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    recommendedAction π θ ω = π.recommend ω.1 (fullRewards π θ ω) := rfl

/-- Consistency of `rewardPrefix`: the $i$-th entry of the length-$k$ reward prefix is the observed
reward $X_i$ at round $i$. -/
lemma rewardPrefix_eq_observedReward {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ζ : PolicySeed d n) (η : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin k),
      rewardPrefix π θ ζ η k hk i =
        observedReward π θ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (ζ, η)
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, ⟨ival, hisLt⟩ => by
    simp only [rewardPrefix]
    split_ifs with h
    · exact rewardPrefix_eq_observedReward π θ ζ η k (Nat.le_of_succ_le hk) ⟨ival, h⟩
    · have hi : ival = k := Nat.le_antisymm (Nat.le_of_lt_succ hisLt) (not_lt.mp h)
      subst hi
      rfl

/-- Every played action $A_t$ belongs to the unit ball $\mathbb{B}^d_1$. -/
lemma playedAction_mem {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction π θ t ω ∈ euclideanBall d 1 :=
  π.act_mem ω.1 t _

/-- Every played action $A_t$ has Euclidean norm at most $1$. -/
lemma norm_playedAction_le_one {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ‖playedAction π θ t ω‖ ≤ 1 :=
  mem_euclideanBall_iff.mp (playedAction_mem π θ t ω)

/-- The recommended action $\widehat{A}_\star$ belongs to the unit ball $\mathbb{B}^d_1$. -/
lemma recommendedAction_mem {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    recommendedAction π θ ω ∈ euclideanBall d 1 :=
  π.recommend_mem ω.1 _

/-- The recommended action $\widehat{A}_\star$ has Euclidean norm at most $1$. -/
lemma norm_recommendedAction_le_one {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    ‖recommendedAction π θ ω‖ ≤ 1 :=
  mem_euclideanBall_iff.mp (recommendedAction_mem π θ ω)

/-- For any vector $a \in \mathbb{B}^d_1$, $\langle a, \theta \rangle^2 \le \|\theta\|^2$. -/
lemma inner_sq_le_norm_sq_of_mem_euclideanBall_one {d : ℕ} {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ euclideanBall d 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪a, θ⟫_ℝ ^ 2 ≤ ‖θ‖ ^ 2 := by
  have hcs : |⟪a, θ⟫_ℝ| ≤ ‖θ‖ := by
    calc |⟪a, θ⟫_ℝ|
      _ ≤ ‖a‖ * ‖θ‖ := abs_real_inner_le_norm a θ
      _ ≤ 1 * ‖θ‖ := mul_le_mul_of_nonneg_right (mem_euclideanBall_iff.mp ha) (norm_nonneg θ)
      _ = ‖θ‖ := one_mul ‖θ‖
  simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg θ)])

/-- At every round $t$, $\langle A_t, \theta \rangle^2 \le \|\theta\|^2$. -/
lemma inner_playedAction_sq_le {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (t : Fin n) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 ≤ ‖θ‖ ^ 2 :=
  inner_sq_le_norm_sq_of_mem_euclideanBall_one (playedAction_mem π θ t ω) θ

/-- The recommended action satisfies $\langle \widehat{A}_\star, \theta \rangle^2 \le
\|\theta\|^2$. -/
lemma inner_recommendedAction_sq_le {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2 ≤ ‖θ‖ ^ 2 :=
  inner_sq_le_norm_sq_of_mem_euclideanBall_one (recommendedAction_mem π θ ω) θ

/-- Measurability of the recursive reward prefix `rewardPrefix`. -/
@[fun_prop] lemma measurable_rewardPrefix {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ rewardPrefix π θ ω.1 ω.2 k hk)
  | 0, _ => Measurable.of_eval (fun i ↦ Fin.elim0 i)
  | k + 1, hk => by
    let t : Fin n := ⟨k, hk⟩
    have hprev := measurable_rewardPrefix π θ k (Nat.le_of_succ_le hk)
    have hact : Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
        π.act ω.1 t (rewardPrefix π θ ω.1 ω.2 k (Nat.le_of_succ_le hk))) :=
      (π.act_measurable t).comp (measurable_fst.prodMk hprev)
    have hinner : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, θ⟫_ℝ) :=
      (continuous_id.inner continuous_const).measurable
    have hx : Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
        ⟪π.act ω.1 t (rewardPrefix π θ ω.1 ω.2 k (Nat.le_of_succ_le hk)), θ⟫_ℝ ^ 2 +
          ω.2 t) :=
      ((hinner.comp hact).pow_const 2).add ((measurable_pi_apply t).comp measurable_snd)
    refine Measurable.of_eval (fun i ↦ ?_)
    simp only [rewardPrefix]
    split_ifs with h
    · exact (measurable_pi_apply (⟨i.val, h⟩ : Fin k)).comp hprev
    · exact hx

/-- Measurability of `playedAction π θ t`. -/
@[fun_prop] lemma measurable_playedAction {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    Measurable (playedAction π θ t) :=
  (π.act_measurable t).comp (measurable_fst.prodMk (measurable_rewardPrefix π θ t.val t.isLt.le))

/-- Measurability of `observedReward π θ t`. -/
@[fun_prop] lemma measurable_observedReward {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    Measurable (observedReward π θ t) := by
  have hinner : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, θ⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  exact ((hinner.comp (measurable_playedAction π θ t)).pow_const 2).add
    ((measurable_pi_apply t).comp measurable_snd)

/-- Measurability of `fullRewards π θ`. -/
@[fun_prop] lemma measurable_fullRewards {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fullRewards π θ) :=
  Measurable.of_eval (fun t ↦ measurable_observedReward π θ t)

/-- Measurability of `recommendedAction π θ`. -/
@[fun_prop] lemma measurable_recommendedAction {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (recommendedAction π θ) :=
  π.recommend_measurable.comp (measurable_fst.prodMk (measurable_fullRewards π θ))

/-- A policy $\pi$ is non-adaptive if its action selection rule $A_t$ depends only on the round $t$
and the policy's internal randomization seed $\zeta$, and not on the observed rewards
$(X_s)_{s < t}$, so that $(A_t)_{t=1}^n$ is independent of $(X_t)_{t=1}^n$. -/
def IsNonAdaptivePolicy {d n : ℕ} (π : Policy d n) : Prop :=
  ∀ (ζ : PolicySeed d n) (t : Fin n) (h₁ h₂ : Fin t.val → ℝ), π.act ζ t h₁ = π.act ζ t h₂

/-- Definitional equality for `IsNonAdaptivePolicy`. -/
lemma isNonAdaptivePolicy_def {d n : ℕ} (π : Policy d n) :
    IsNonAdaptivePolicy π ↔
      ∀ (ζ : PolicySeed d n) (t : Fin n) (h₁ h₂ : Fin t.val → ℝ), π.act ζ t h₁ = π.act ζ t h₂ :=
  Iff.rfl

/-- Under a non-adaptive policy, `playedAction π θ t ω` depends only on the policy seed `ω.1` and
round `t`, and is independent of both the true parameter `θ` and the noise realization `ω.2`. -/
lemma playedAction_eq_of_isNonAdaptivePolicy {d n : ℕ} {π : Policy d n}
    (hπ : IsNonAdaptivePolicy π) (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction π θ t ω = π.act ω.1 t (fun _ ↦ 0) :=
  hπ ω.1 t _ (fun _ ↦ 0)

/-- Under a non-adaptive policy, the played actions under any two parameters $\theta_1, \theta_2$
coincide pointwise. -/
lemma playedAction_eq_playedAction_of_isNonAdaptivePolicy {d n : ℕ} {π : Policy d n}
    (hπ : IsNonAdaptivePolicy π) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (t : Fin n)
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    playedAction π θ₁ t ω = playedAction π θ₂ t ω := by
  rw [playedAction_eq_of_isNonAdaptivePolicy hπ θ₁,
    playedAction_eq_of_isNonAdaptivePolicy hπ θ₂]

/-! ### 4. Expected Cumulative Regret, Simple Regret, and Minimax Regret -/

/-- Integrability of the single-round expected signal $\langle A_t, \theta \rangle^2$ under
`envMeasure d n`. -/
lemma integrable_inner_playedAction_sq {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    Integrable (fun ω ↦ ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) (envMeasure d n) := by
  have hinner : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, θ⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) (envMeasure d n) :=
    ((hinner.comp (measurable_playedAction π θ t)).pow_const 2).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (‖θ‖ ^ 2)) hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inner_playedAction_sq_le π θ t ω

/-- Integrability of the cumulative signal $\sum_{t=1}^n \langle A_t, \theta \rangle^2$ under
`envMeasure d n`. -/
lemma integrable_sum_inner_playedAction_sq {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) (envMeasure d n) :=
  integrable_finsetSum Finset.univ (fun t _ ↦ integrable_inner_playedAction_sq π θ t)

/-- Integrability of the recommended action signal $\langle \widehat{A}_\star, \theta \rangle^2$
under `envMeasure d n`. -/
lemma integrable_inner_recommendedAction_sq {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) (envMeasure d n) := by
  have hinner : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, θ⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) (envMeasure d n) :=
    ((hinner.comp (measurable_recommendedAction π θ)).pow_const 2).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (‖θ‖ ^ 2)) hm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inner_recommendedAction_sq_le π θ ω

/-- The normalized direction $\|\theta\|^{-1} \theta$ always belongs to the unit ball
$\mathbb{B}^d_1$ (even when $\theta = 0$). -/
lemma inv_norm_smul_mem_euclideanBall_one {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    ‖θ‖⁻¹ • θ ∈ euclideanBall d 1 := by
  rw [mem_euclideanBall_iff, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg θ)]
  by_cases hθ : θ = 0
  · simp [hθ]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]

/-- The inner product $\langle \|\theta\|^{-1} \theta, \theta \rangle$ equals $\|\theta\|$ for all
$\theta \in \mathbb{R}^d$. -/
lemma inner_inv_norm_smul_self {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪‖θ‖⁻¹ • θ, θ⟫_ℝ = ‖θ‖ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
  by_cases hθ : θ = 0
  · simp [hθ]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ), one_mul]

/-- The expected $n$-round cumulative regret of policy $\pi$ on parameter $\theta_\star$:
$$\mathrm{Reg}_n(\pi, \theta_\star) = \sup_{a \in \mathbb{B}^d_1} \mathbb{E}\left[\sum_{t=1}^n
\left(\langle a, \theta_\star \rangle^2 - \langle A_t, \theta_\star \rangle^2\right)\right].$$ -/
noncomputable def cumulativeRegret {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦
    ∫ ω, (∑ t : Fin n, (⟪a, θ⟫_ℝ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2))
      ∂(envMeasure d n)) '' euclideanBall d 1)

/-- Definitional equality for `cumulativeRegret`. -/
lemma cumulativeRegret_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret π θ =
      sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω, (∑ t : Fin n, (⟪a, θ⟫_ℝ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2))
          ∂(envMeasure d n)) '' euclideanBall d 1) := rfl

/-- Closed-form identity for cumulative regret:
$\mathrm{Reg}_n(\pi, \theta) = n \|\theta\|^2 - \mathbb{E}[\sum_{t=1}^n \langle A_t, \theta
\rangle^2]$. -/
theorem cumulativeRegret_eq {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret π θ =
      (n : ℝ) * ‖θ‖ ^ 2 -
        ∫ ω, (∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n) := by
  have hint := integrable_sum_inner_playedAction_sq π θ
  have hrew : ∀ a : EuclideanSpace ℝ (Fin d),
      (∫ ω, (∑ t : Fin n, (⟪a, θ⟫_ℝ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) ∂(envMeasure d n)) =
        (n : ℝ) * ⟪a, θ⟫_ℝ ^ 2 -
          ∫ ω, (∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n) := fun a ↦ by
    have hsum : (fun ω ↦ ∑ t : Fin n, (⟪a, θ⟫_ℝ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) =
        fun ω ↦ (n : ℝ) * ⟪a, θ⟫_ℝ ^ 2 - ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 := by
      ext ω; simp [Finset.sum_sub_distrib]
    rw [hsum, integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [cumulativeRegret]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨‖θ‖⁻¹ • θ, inv_norm_smul_mem_euclideanBall_one θ, ?_⟩
    dsimp only
    rw [hrew, inner_inv_norm_smul_self]
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [hrew]
    exact sub_le_sub_right
      (mul_le_mul_of_nonneg_left (inner_sq_le_norm_sq_of_mem_euclideanBall_one ha θ)
        (Nat.cast_nonneg n)) _

/-- Integral-of-sum representation of cumulative regret:
$\mathrm{Reg}_n(\pi, \theta) = \mathbb{E}[\sum_{t=1}^n (\|\theta\|^2 - \langle A_t, \theta
\rangle^2)]$. -/
theorem cumulativeRegret_eq_integral_sum_sub {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret π θ =
      ∫ ω, (∑ t : Fin n, (‖θ‖ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) ∂(envMeasure d n) := by
  rw [cumulativeRegret_eq]
  have hsum : (fun ω ↦ ∑ t : Fin n, (‖θ‖ ^ 2 - ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2)) =
      fun ω ↦ (n : ℝ) * ‖θ‖ ^ 2 - ∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2 := by
    ext ω; simp [Finset.sum_sub_distrib]
  rw [hsum, integral_sub (integrable_const _) (integrable_sum_inner_playedAction_sq π θ),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Cumulative regret is always non-negative. -/
theorem cumulativeRegret_nonneg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cumulativeRegret π θ := by
  rw [cumulativeRegret_eq_integral_sum_sub]
  exact integral_nonneg fun ω ↦
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (inner_playedAction_sq_le π θ t ω)

/-- Cumulative regret over $n$ rounds is at most $n \|\theta\|^2$. -/
theorem cumulativeRegret_le {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    cumulativeRegret π θ ≤ (n : ℝ) * ‖θ‖ ^ 2 := by
  rw [cumulativeRegret_eq]
  have hnonneg : 0 ≤ ∫ ω, (∑ t : Fin n, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n) :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  linarith

/-- Minimax cumulative regret:
$\mathrm{Reg}_n^\star = \sup_{r \in [0, 1]} \inf_\pi \sup_{\theta_\star \in \mathbb{S}^{d-1}_r}
\mathrm{Reg}_n(\pi, \theta_\star)$. -/
noncomputable def minimaxRegret (d n : ℕ) : ℝ :=
  sSup ((fun r : ℝ ↦
    sInf (Set.range (fun π : Policy d n ↦
      sSup ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r)))) '' Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `minimaxRegret`. -/
lemma minimaxRegret_def (d n : ℕ) :
    minimaxRegret d n =
      sSup ((fun r : ℝ ↦
        sInf (Set.range (fun π : Policy d n ↦
          sSup ((fun θ ↦ cumulativeRegret π θ) '' euclideanSphere d r)))) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- The expected simple regret of policy $\pi$ on parameter $\theta_\star$:
$$\mathrm{reg}_n(\pi, \theta_\star) = \sup_{a \in \mathbb{B}^d_1} \mathbb{E}\left[\langle a,
\theta_\star \rangle^2 - \langle \widehat{A}_\star, \theta_\star \rangle^2\right].$$ -/
noncomputable def simpleRegret {d n : ℕ} (π : Policy d n)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦
    ∫ ω, (⟪a, θ⟫_ℝ ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n)) ''
      euclideanBall d 1)

/-- Definitional equality for `simpleRegret`. -/
lemma simpleRegret_def {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    simpleRegret π θ =
      sSup ((fun a : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω, (⟪a, θ⟫_ℝ ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n)) ''
          euclideanBall d 1) := rfl

/-- Closed-form identity for simple regret:
$\mathrm{reg}_n(\pi, \theta) = \|\theta\|^2 - \mathbb{E}[\langle \widehat{A}_\star, \theta
\rangle^2]$. -/
theorem simpleRegret_eq {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    simpleRegret π θ =
      ‖θ‖ ^ 2 - ∫ ω, ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2 ∂(envMeasure d n) := by
  have hint := integrable_inner_recommendedAction_sq π θ
  have hrew : ∀ a : EuclideanSpace ℝ (Fin d),
      (∫ ω, (⟪a, θ⟫_ℝ ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n)) =
        ⟪a, θ⟫_ℝ ^ 2 - ∫ ω, ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2 ∂(envMeasure d n) := fun a ↦ by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [simpleRegret]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨‖θ‖⁻¹ • θ, inv_norm_smul_mem_euclideanBall_one θ, ?_⟩
    dsimp only
    rw [hrew, inner_inv_norm_smul_self]
  · rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [hrew]
    exact sub_le_sub_right (inner_sq_le_norm_sq_of_mem_euclideanBall_one ha θ) _

/-- Integral representation of simple regret:
$\mathrm{reg}_n(\pi, \theta) = \mathbb{E}[\|\theta\|^2 - \langle \widehat{A}_\star, \theta
\rangle^2]$. -/
theorem simpleRegret_eq_integral_sub {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    simpleRegret π θ =
      ∫ ω, (‖θ‖ ^ 2 - ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2) ∂(envMeasure d n) := by
  rw [simpleRegret_eq, integral_sub (integrable_const _)
    (integrable_inner_recommendedAction_sq π θ), integral_const, probReal_univ, smul_eq_mul,
    one_mul]

/-- Simple regret is always non-negative. -/
theorem simpleRegret_nonneg {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ simpleRegret π θ := by
  rw [simpleRegret_eq_integral_sub]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr (inner_recommendedAction_sq_le π θ ω)

/-- Simple regret is at most $\|\theta\|^2$. -/
theorem simpleRegret_le {d n : ℕ} (π : Policy d n) (θ : EuclideanSpace ℝ (Fin d)) :
    simpleRegret π θ ≤ ‖θ‖ ^ 2 := by
  rw [simpleRegret_eq]
  have hnonneg : 0 ≤ ∫ ω, ⟪recommendedAction π θ ω, θ⟫_ℝ ^ 2 ∂(envMeasure d n) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Minimax simple regret:
$\mathrm{reg}_n^\star = \sup_{r \in [0, 1]} \inf_\pi \sup_{\theta_\star \in \mathbb{S}^{d-1}_r}
\mathrm{reg}_n(\pi, \theta_\star)$. -/
noncomputable def minimaxSimpleRegret (d n : ℕ) : ℝ :=
  sSup ((fun r : ℝ ↦
    sInf (Set.range (fun π : Policy d n ↦
      sSup ((fun θ ↦ simpleRegret π θ) '' euclideanSphere d r)))) '' Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `minimaxSimpleRegret`. -/
lemma minimaxSimpleRegret_def (d n : ℕ) :
    minimaxSimpleRegret d n =
      sSup ((fun r : ℝ ↦
        sInf (Set.range (fun π : Policy d n ↦
          sSup ((fun θ ↦ simpleRegret π θ) '' euclideanSphere d r)))) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-! ### 5. Constrained Least Squares and Covering Number -/

/-- The phase-retrieval least-squares empirical loss over $m$ observations:
$\mathcal{L}(\theta) = \frac{1}{2} \sum_{t=1}^m (X_t - \langle A_t, \theta \rangle^2)^2$. -/
noncomputable def leastSquaresLoss {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : Fin m, (X t - ⟪A t, θ⟫_ℝ ^ 2) ^ 2

/-- Definitional equality for `leastSquaresLoss`. -/
lemma leastSquaresLoss_def {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    leastSquaresLoss A X θ = (1 / 2 : ℝ) * ∑ t : Fin m, (X t - ⟪A t, θ⟫_ℝ ^ 2) ^ 2 := rfl

/-- Sign symmetry of the phase-retrieval least-squares loss:
$\mathcal{L}(-\theta) = \mathcal{L}(\theta)$ for all $\theta \in \mathbb{R}^d$. -/
@[simp] theorem leastSquaresLoss_neg {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    leastSquaresLoss A X (-θ) = leastSquaresLoss A X θ := by
  simp [leastSquaresLoss]

/-- Predicate stating that $\hat{\theta}$ is a constrained least-squares minimizer of
$\mathcal{L}(\theta)$ over $\Theta \subseteq \mathbb{R}^d$:
$\hat{\theta} \in \arg\min_{\theta \in \Theta} \mathcal{L}(\theta)$. -/
def IsLeastSquaresEstimator {d m : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ)
    (θ_hat : EuclideanSpace ℝ (Fin d)) : Prop :=
  θ_hat ∈ Θ ∧ ∀ θ ∈ Θ, leastSquaresLoss A X θ_hat ≤ leastSquaresLoss A X θ

/-- Definitional equality for `IsLeastSquaresEstimator`. -/
lemma isLeastSquaresEstimator_def {d m : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin m → EuclideanSpace ℝ (Fin d)) (X : Fin m → ℝ)
    (θ_hat : EuclideanSpace ℝ (Fin d)) :
    IsLeastSquaresEstimator Θ A X θ_hat ↔
      θ_hat ∈ Θ ∧ ∀ θ ∈ Θ, leastSquaresLoss A X θ_hat ≤ leastSquaresLoss A X θ := Iff.rfl

/-- Exact algebraic decomposition of the least-squares loss difference
$\mathcal{L}(\theta_\star) - \mathcal{L}(\hat{\theta})$ when
$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t$:
$$\mathcal{L}(\theta_\star) - \mathcal{L}(\hat{\theta}) =
-\frac{1}{2} \sum_{t=1}^m \langle A_t, \hat{\theta} - \theta_\star \rangle^2
\langle A_t, \hat{\theta} + \theta_\star \rangle^2 +
\sum_{t=1}^m \eta_t \langle A_t, \hat{\theta} - \theta_\star \rangle
\langle A_t, \hat{\theta} + \theta_\star \rangle.$$ -/
theorem leastSquaresLoss_sub_eq {d m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin d))
    (θ_star θ_hat : EuclideanSpace ℝ (Fin d)) (η : Fin m → ℝ) :
    let X : Fin m → ℝ := fun t ↦ ⟪A t, θ_star⟫_ℝ ^ 2 + η t
    leastSquaresLoss A X θ_star - leastSquaresLoss A X θ_hat =
      -(1 / 2 : ℝ) * ∑ t : Fin m, ⟪A t, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪A t, θ_hat + θ_star⟫_ℝ ^ 2 +
        ∑ t : Fin m, η t * (⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ) := by
  intro X
  have hterm : ∀ t : Fin m,
      ⟪A t, θ_hat⟫_ℝ ^ 2 - ⟪A t, θ_star⟫_ℝ ^ 2 =
        ⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ := fun t ↦ by
    rw [inner_sub_right, inner_add_right]
    ring
  simp only [leastSquaresLoss, X]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hpoint : ∀ t : Fin m,
      (⟪A t, θ_star⟫_ℝ ^ 2 + η t - ⟪A t, θ_star⟫_ℝ ^ 2) ^ 2 -
        (⟪A t, θ_star⟫_ℝ ^ 2 + η t - ⟪A t, θ_hat⟫_ℝ ^ 2) ^ 2 =
      -(⟪A t, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪A t, θ_hat + θ_star⟫_ℝ ^ 2) +
        2 * (η t * (⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ)) := fun t ↦ by
    have ht := hterm t
    calc (⟪A t, θ_star⟫_ℝ ^ 2 + η t - ⟪A t, θ_star⟫_ℝ ^ 2) ^ 2 -
          (⟪A t, θ_star⟫_ℝ ^ 2 + η t - ⟪A t, θ_hat⟫_ℝ ^ 2) ^ 2
      _ = η t ^ 2 - (η t - (⟪A t, θ_hat⟫_ℝ ^ 2 - ⟪A t, θ_star⟫_ℝ ^ 2)) ^ 2 := by ring
      _ = η t ^ 2 - (η t - ⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ) ^ 2 := by rw [ht]
      _ = -(⟪A t, θ_hat - θ_star⟫_ℝ ^ 2 * ⟪A t, θ_hat + θ_star⟫_ℝ ^ 2) +
            2 * (η t * (⟪A t, θ_hat - θ_star⟫_ℝ * ⟪A t, θ_hat + θ_star⟫_ℝ)) := by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-! ### 6. Appendix A Technical Lemmas (`lem:curve` and `lem:gaussian`) -/

/-- Curvature inequality for unit-normalized vectors: for all $\theta, \varphi \in \mathbb{R}^d$,
$$\left\langle \frac{\theta}{\|\theta\|} - \frac{\varphi}{\|\varphi\|},\, \theta \right\rangle
\le \frac{2}{\|\theta\|} \|\theta - \varphi\|^2.$$ -/
theorem lem_curve {d : ℕ} (θ φ : EuclideanSpace ℝ (Fin d)) :
    ⟪(‖θ‖⁻¹ • θ) - (‖φ‖⁻¹ • φ), θ⟫_ℝ ≤ (2 / ‖θ‖) * ‖θ - φ‖ ^ 2 := by
  by_cases hθ : θ = 0
  · simp [hθ]
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  by_cases hφ : φ = 0
  · subst hφ
    simp only [norm_zero, inv_zero, zero_smul, sub_zero, inner_inv_norm_smul_self]
    have h_rhs : 2 / ‖θ‖ * ‖θ‖ ^ 2 = 2 * ‖θ‖ := by field_simp [hθ_pos.ne']
    linarith
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
  let v : EuclideanSpace ℝ (Fin d) := ‖φ‖⁻¹ • φ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hθ_pos.ne']
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hφ_pos.ne']
  have hu_smul : ‖θ‖ • u = θ := by
    simp [u, smul_smul, mul_inv_cancel₀ hθ_pos.ne']
  have hv_smul : ‖φ‖ • v = φ := by
    simp [v, smul_smul, mul_inv_cancel₀ hφ_pos.ne']
  have h_id : ⟪u - v, θ⟫_ℝ = (‖θ‖ / 2) * ‖u - v‖ ^ 2 := by
    have h1 : ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ) := by
      rw [norm_sub_sq_real, hu, hv]; ring
    have h2 : ⟪u - v, θ⟫_ℝ = ‖θ‖ * (1 - ⟪u, v⟫_ℝ) := by
      rw [inner_sub_left, inner_inv_norm_smul_self]
      have hvt : ⟪v, θ⟫_ℝ = ‖θ‖ * ⟪u, v⟫_ℝ := by
        simp [u, real_inner_smul_left, real_inner_comm, mul_inv_cancel_left₀ hθ_pos.ne']
      linarith
    rw [h1, h2]; ring
  have h_decomp : ‖θ‖ • (u - v) = (θ - φ) + (‖φ‖ - ‖θ‖) • v := by
    rw [smul_sub, sub_smul, hu_smul, hv_smul]
    abel_nf
  have h_norm_le : ‖θ‖ * ‖u - v‖ ≤ 2 * ‖θ - φ‖ := by
    calc ‖θ‖ * ‖u - v‖
      _ = ‖‖θ‖ • (u - v)‖ := by rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
      _ = ‖(θ - φ) + (‖φ‖ - ‖θ‖) • v‖ := by rw [h_decomp]
      _ ≤ ‖θ - φ‖ + ‖(‖φ‖ - ‖θ‖) • v‖ := norm_add_le _ _
      _ = ‖θ - φ‖ + |‖φ‖ - ‖θ‖| := by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
      _ ≤ ‖θ - φ‖ + ‖θ - φ‖ := by
        gcongr
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le θ φ
      _ = 2 * ‖θ - φ‖ := by ring
  have h_sq_le : ‖θ‖ ^ 2 * ‖u - v‖ ^ 2 ≤ 4 * ‖θ - φ‖ ^ 2 := by
    calc ‖θ‖ ^ 2 * ‖u - v‖ ^ 2
      _ = (‖θ‖ * ‖u - v‖) ^ 2 := by ring
      _ ≤ (2 * ‖θ - φ‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hθ_pos.le (norm_nonneg _)) h_norm_le 2
      _ = 4 * ‖θ - φ‖ ^ 2 := by ring
  calc ⟪u - v, θ⟫_ℝ
    _ = (‖θ‖ ^ 2 * ‖u - v‖ ^ 2) / (2 * ‖θ‖) := by
      rw [h_id]; field_simp [hθ_pos.ne']
    _ ≤ (4 * ‖θ - φ‖ ^ 2) / (2 * ‖θ‖) :=
      div_le_div_of_nonneg_right h_sq_le (by positivity)
    _ = (2 / ‖θ‖) * ‖θ - φ‖ ^ 2 := by
      field_simp [hθ_pos.ne']; ring

/-- Quadratic loss bound for unit-normalized actions: for all $\theta, \varphi \in \mathbb{R}^d$,
$$\left\langle \frac{\theta}{\|\theta\|},\, \theta \right\rangle^2 -
\left\langle \frac{\varphi}{\|\varphi\|},\, \theta \right\rangle^2 \le 4 \|\theta - \varphi\|^2.$$
-/
theorem sq_inner_unit_sub_sq_inner_le {d : ℕ} (θ φ : EuclideanSpace ℝ (Fin d)) :
    ⟪‖θ‖⁻¹ • θ, θ⟫_ℝ ^ 2 - ⟪‖φ‖⁻¹ • φ, θ⟫_ℝ ^ 2 ≤ 4 * ‖θ - φ‖ ^ 2 := by
  by_cases hθ : θ = 0
  · simp [hθ]
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let u : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
  let v : EuclideanSpace ℝ (Fin d) := ‖φ‖⁻¹ • φ
  have hv_le : ‖v‖ ≤ 1 := by
    simpa [v, sphereProj, one_div] using norm_sphereProj_le zero_le_one φ
  have h_abs : |⟪v, θ⟫_ℝ| ≤ ‖θ‖ := by
    calc |⟪v, θ⟫_ℝ|
      _ ≤ ‖v‖ * ‖θ‖ := abs_real_inner_le_norm v θ
      _ ≤ 1 * ‖θ‖ := mul_le_mul_of_nonneg_right hv_le hθ_pos.le
      _ = ‖θ‖ := one_mul ‖θ‖
  have h_abs' := abs_le.mp h_abs
  have hu_eq : ⟪u, θ⟫_ℝ = ‖θ‖ := inner_inv_norm_smul_self θ
  have h_sum_nonneg : 0 ≤ ⟪u, θ⟫_ℝ + ⟪v, θ⟫_ℝ := by linarith
  have h_sum_le : ⟪u, θ⟫_ℝ + ⟪v, θ⟫_ℝ ≤ 2 * ‖θ‖ := by linarith
  have h_diff_nonneg : 0 ≤ ⟪u - v, θ⟫_ℝ := by
    rw [inner_sub_left]; linarith
  have h_curve := lem_curve θ φ
  calc ⟪u, θ⟫_ℝ ^ 2 - ⟪v, θ⟫_ℝ ^ 2
    _ = (⟪u, θ⟫_ℝ + ⟪v, θ⟫_ℝ) * ⟪u - v, θ⟫_ℝ := by
      rw [inner_sub_left]; ring
    _ ≤ (2 * ‖θ‖) * ((2 / ‖θ‖) * ‖θ - φ‖ ^ 2) :=
      mul_le_mul h_sum_le h_curve h_diff_nonneg (by positivity)
    _ = 4 * ‖θ - φ‖ ^ 2 := by
      field_simp [hθ_pos.ne']; ring

/-- Opposite-sign quadratic loss bound for unit-normalized actions: for all
$\theta, \varphi \in \mathbb{R}^d$,
$$\left\langle \frac{\theta}{\|\theta\|},\, \theta \right\rangle^2 -
\left\langle \frac{\varphi}{\|\varphi\|},\, \theta \right\rangle^2 \le 4 \|\theta + \varphi\|^2.$$
-/
theorem sq_inner_unit_sub_sq_inner_le_add {d : ℕ} (θ φ : EuclideanSpace ℝ (Fin d)) :
    ⟪‖θ‖⁻¹ • θ, θ⟫_ℝ ^ 2 - ⟪‖φ‖⁻¹ • φ, θ⟫_ℝ ^ 2 ≤ 4 * ‖θ + φ‖ ^ 2 := by
  have h := sq_inner_unit_sub_sq_inner_le θ (-φ)
  simpa [sub_neg_eq_add, smul_neg, inner_neg_left] using h

/-- The identity random variable on $\mathbb{R}$ is $1$-sub-Gaussian under the standard Gaussian
measure `gaussianReal 0 1`. -/
lemma hasSubgaussianMGF_id_gaussianReal_zero_one :
    HasSubgaussianMGF (fun x : ℝ ↦ x) 1 (gaussianReal 0 1) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_fun_id_gaussianReal]
    simp

/-- Each coordinate $X_t$ is $1$-sub-Gaussian under `stdGaussianSeqMeasure n`. -/
lemma hasSubgaussianMGF_coord_stdGaussianSeqMeasure {n : ℕ} (t : Fin n) :
    HasSubgaussianMGF (fun X : Fin n → ℝ ↦ X t) 1 (stdGaussianSeqMeasure n) := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) t
  change HasSubgaussianMGF ((fun x : ℝ ↦ x) ∘ (fun X : Fin n → ℝ ↦ X t)) 1
    (stdGaussianSeqMeasure n)
  refine HasSubgaussianMGF.of_map (measurable_pi_apply t).aemeasurable ?_
  rw [stdGaussianSeqMeasure_def, hmp.map_eq]
  exact hasSubgaussianMGF_id_gaussianReal_zero_one

/-- The coordinate projections $(X_t)_{t \in \mathrm{Fin}\, n}$ are mutually independent under
`stdGaussianSeqMeasure n`. -/
lemma iIndepFun_coords_stdGaussianSeqMeasure (n : ℕ) :
    iIndepFun (fun (t : Fin n) (X : Fin n → ℝ) ↦ X t) (stdGaussianSeqMeasure n) := by
  rw [stdGaussianSeqMeasure_def]
  exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Any deterministic linear combination $\sum_{t=1}^n w_t X_t$ of independent standard Gaussian
coordinates is sub-Gaussian with variance proxy $\sum_{t=1}^n w_t^2$. -/
theorem hasSubgaussianMGF_weighted_sum_stdGaussianSeqMeasure {n : ℕ} (w : Fin n → ℝ) :
    HasSubgaussianMGF (fun X : Fin n → ℝ ↦ ∑ t : Fin n, w t * X t)
      (∑ t : Fin n, NNReal.mk (w t ^ 2) (sq_nonneg (w t))) (stdGaussianSeqMeasure n) := by
  have hindep : iIndepFun (fun (t : Fin n) (X : Fin n → ℝ) ↦ w t * X t)
      (stdGaussianSeqMeasure n) :=
    (iIndepFun_coords_stdGaussianSeqMeasure n).comp (fun t x ↦ w t * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep
    (c := fun t ↦ NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * 1)
    (s := Finset.univ)
    (fun t _ ↦ (hasSubgaussianMGF_coord_stdGaussianSeqMeasure t).const_mul (w t))
  simpa using hsum

/-- Strict-inequality two-sided tail bound for an unnormalized weighted sum of independent standard
Gaussian random variables, valid for all weight vectors $a \in \mathbb{R}^n$ and all $\delta > 0$:
$$\mathbb{P}\left(\left|\sum_{t=1}^n a_t X_t\right| >
\sqrt{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}\right) \le \delta.$$ -/
theorem measure_weighted_sum_gt_sqrt_le {n : ℕ} (a : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ)) <
          |∑ t : Fin n, a t * X t|} ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  push Not at hδ1
  let c : ℝ≥0 := ∑ t : Fin n, NNReal.mk (a t ^ 2) (sq_nonneg (a t))
  have hc_coe : (c : ℝ) = ∑ t : Fin n, a t ^ 2 := by simp [c]
  have hsubG := hasSubgaussianMGF_weighted_sum_stdGaussianSeqMeasure a
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ).mpr hδ1.le)
  have hbound := hsubG.measure_abs_gt_sqrt_le (δ := Real.log (1 / δ)) hlog
  have h_log_add : Real.log 2 + Real.log (1 / δ) = Real.log (2 / δ) := by
    rw [← Real.log_mul zero_lt_two.ne' (one_div_pos.mpr hδ).ne', mul_one_div]
  have h_exp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  rw [hc_coe, h_log_add, h_exp] at hbound
  exact hbound

/-- Weak-inequality two-sided tail bound for an unnormalized weighted sum of independent standard
Gaussian random variables with at least one non-zero weight ($a_t \ne 0$):
$$\mathbb{P}\left(\left|\sum_{t=1}^n a_t X_t\right| \ge
\sqrt{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}\right) \le \delta.$$ -/
theorem measure_weighted_sum_ge_sqrt_le {n : ℕ} (a : Fin n → ℝ)
    (ha : ∃ t : Fin n, a t ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ)) ≤
          |∑ t : Fin n, a t * X t|} ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  push Not at hδ1
  let c : ℝ≥0 := ∑ t : Fin n, NNReal.mk (a t ^ 2) (sq_nonneg (a t))
  have hc_coe : (c : ℝ) = ∑ t : Fin n, a t ^ 2 := by simp [c]
  obtain ⟨t₀, ht₀⟩ := ha
  have hc_pos : 0 < c := by
    rw [← NNReal.coe_pos, hc_coe]
    exact Finset.sum_pos' (fun t _ ↦ sq_nonneg (a t))
      ⟨t₀, Finset.mem_univ t₀, sq_pos_of_ne_zero ht₀⟩
  have hsubG := hasSubgaussianMGF_weighted_sum_stdGaussianSeqMeasure a
  have hlog : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ).mpr hδ1.le)
  have hbound := hsubG.measure_abs_ge_sqrt_le hc_pos (δ := Real.log (1 / δ)) hlog
  have h_log_add : Real.log 2 + Real.log (1 / δ) = Real.log (2 / δ) := by
    rw [← Real.log_mul zero_lt_two.ne' (one_div_pos.mpr hδ).ne', mul_one_div]
  have h_exp : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  rw [hc_coe, h_log_add, h_exp] at hbound
  exact hbound

/-- Sharp $n^2$-denominator Gaussian weighted-average tail bound (strict inequality inside event,
valid for all weight vectors $a \in \mathbb{R}^n$ and $\delta > 0$):
$$\mathbb{P}\left(\left|\frac{1}{n} \sum_{t=1}^n a_t X_t\right| >
\sqrt{\frac{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}{n^2}}\right) \le \delta.$$ -/
theorem lem_gaussian_sharp_gt {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2) <
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound := measure_weighted_sum_gt_sqrt_le (fun t ↦ a t / (n : ℝ)) hδ
  have hsum_sq : (∑ t : Fin n, (a t / (n : ℝ)) ^ 2) = (∑ t : Fin n, a t ^ 2) / (n : ℝ) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  have hsum_X : ∀ X : Fin n → ℝ,
      (∑ t : Fin n, (a t / (n : ℝ)) * X t) = (1 / (n : ℝ)) * ∑ t : Fin n, a t * X t := fun X ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hrad : 2 * ((∑ t : Fin n, a t ^ 2) / (n : ℝ) ^ 2) * Real.log (2 / δ) =
      2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2 := by ring
  simpa only [hsum_sq, hsum_X, hrad] using hbound

/-- Sharp $n^2$-denominator Gaussian weighted-average tail bound (weak inequality inside event,
for non-zero weight vectors $a \in \mathbb{R}^n$):
$$\mathbb{P}\left(\left|\frac{1}{n} \sum_{t=1}^n a_t X_t\right| \ge
\sqrt{\frac{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}{n^2}}\right) \le \delta.$$ -/
theorem lem_gaussian_sharp {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∃ t : Fin n, a t ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2) ≤
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨t₀, ht₀⟩ := ha
  have ha' : ∃ t : Fin n, a t / (n : ℝ) ≠ 0 := ⟨t₀, div_ne_zero ht₀ hn_pos.ne'⟩
  have hbound := measure_weighted_sum_ge_sqrt_le (fun t ↦ a t / (n : ℝ)) ha' hδ
  have hsum_sq : (∑ t : Fin n, (a t / (n : ℝ)) ^ 2) = (∑ t : Fin n, a t ^ 2) / (n : ℝ) ^ 2 := by
    simp_rw [div_pow, ← Finset.sum_div]
  have hsum_X : ∀ X : Fin n → ℝ,
      (∑ t : Fin n, (a t / (n : ℝ)) * X t) = (1 / (n : ℝ)) * ∑ t : Fin n, a t * X t := fun X ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hrad : 2 * ((∑ t : Fin n, a t ^ 2) / (n : ℝ) ^ 2) * Real.log (2 / δ) =
      2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2 := by ring
  simpa only [hsum_sq, hsum_X, hrad] using hbound

/-- Gaussian weighted-average tail bound with denominator $n$ inside the square root (strict
inequality inside event, valid for all weight vectors $a \in \mathbb{R}^n$ and $\delta > 0$):
$$\mathbb{P}\left(\left|\frac{1}{n} \sum_{t=1}^n a_t X_t\right| >
\sqrt{\frac{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}{n}}\right) \le \delta.$$ -/
theorem lem_gaussian_gt {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ)) <
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ≤ δ := by
  by_cases hδ2 : 2 < δ
  · exact measureReal_le_one.trans (by linarith)
  push Not at hδ2
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have hnum : 0 ≤ 2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) :=
    mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun t _ ↦ sq_nonneg (a t))) hlog
  have hdiv : 2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2 ≤
      2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) := by
    refine div_le_div_of_nonneg_left hnum (by positivity) ?_
    nlinarith
  have hsub :
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ)) <
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ⊆
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2) <
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} :=
    fun _ hX ↦ (Real.sqrt_le_sqrt hdiv).trans_lt hX
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (lem_gaussian_sharp_gt hn a hδ0)

/-- Gaussian weighted-average tail bound with denominator $n$ inside the square root (weak
inequality inside event, for non-zero weight vectors $a \in \mathbb{R}^n$):
$$\mathbb{P}\left(\left|\frac{1}{n} \sum_{t=1}^n a_t X_t\right| \ge
\sqrt{\frac{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}{n}}\right) \le \delta.$$ -/
theorem lem_gaussian {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∃ t : Fin n, a t ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ)) ≤
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ≤ δ := by
  by_cases hδ2 : 2 < δ
  · exact measureReal_le_one.trans (by linarith)
  push Not at hδ2
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have hnum : 0 ≤ 2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) :=
    mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun t _ ↦ sq_nonneg (a t))) hlog
  have hdiv : 2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2 ≤
      2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) := by
    refine div_le_div_of_nonneg_left hnum (by positivity) ?_
    nlinarith
  have hsub :
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ)) ≤
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} ⊆
      {X : Fin n → ℝ |
        Real.sqrt (2 * (∑ t : Fin n, a t ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2) ≤
          |(1 / (n : ℝ)) * ∑ t : Fin n, a t * X t|} :=
    fun _ hX ↦ (Real.sqrt_le_sqrt hdiv).trans hX
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (lem_gaussian_sharp hn a ha hδ0)

/-- Empirical mean concentration for $n$ independent standard Gaussian random variables
(corresponding to $a_t = 1$ for all $t \in [n]$):
$$\mathbb{P}\left(\left|\frac{1}{n} \sum_{t=1}^n X_t\right| \ge
\sqrt{\frac{2 \log(2/\delta)}{n}}\right) \le \delta.$$ -/
theorem lem_gaussian_empirical_mean {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianSeqMeasure n).real
      {X : Fin n → ℝ |
        Real.sqrt (2 * Real.log (2 / δ) / (n : ℝ)) ≤
          |(1 / (n : ℝ)) * ∑ t : Fin n, X t|} ≤ δ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := lem_gaussian_sharp hn (fun _ ↦ 1) ⟨⟨0, hn⟩, one_ne_zero⟩ hδ
  have hrad : 2 * (∑ _t : Fin n, (1 : ℝ) ^ 2) * Real.log (2 / δ) / (n : ℝ) ^ 2 =
      2 * Real.log (2 / δ) / (n : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [hn_ne]
  simpa only [hrad, one_mul] using h

/-- Counterexample to the missing-$n$ equality in Section 1 (`rank-1.tex` line 198,
`arXiv:2106.01660v2`), which omits the factor $n$ before $r^2 = \|\theta_\star\|^2$: for
$d = 1$, $n = 2$, $r = 1$, $\theta_\star = e_0 \in \mathbb{S}^0_1$, and
$\pi = \mathrm{zeroPolicy}\, 1\, 2$, one has $\mathrm{Reg}_2(\pi, \theta_\star) = 2 \ne 1$. -/
theorem cumulativeRegret_missing_n_counterexample :
    let π : Policy 1 2 := zeroPolicy 1 2
    let θ : EuclideanSpace ℝ (Fin 1) := stdBasisVec 1 0
    θ ∈ euclideanSphere 1 1 ∧
      cumulativeRegret π θ = 2 ∧
      cumulativeRegret π θ ≠
        (1 : ℝ) ^ 2 -
          ∫ ω, (∑ t : Fin 2, ⟪playedAction π θ t ω, θ⟫_ℝ ^ 2) ∂(envMeasure 1 2) := by
  dsimp only
  have hθ : stdBasisVec 1 0 ∈ euclideanSphere 1 1 := stdBasisVec_mem_euclideanSphere 1 0
  have hact : ∀ (t : Fin 2) (ω : PolicySeed 1 2 × (Fin 2 → ℝ)),
      playedAction (zeroPolicy 1 2) (stdBasisVec 1 0) t ω = 0 := fun _ _ ↦ rfl
  have hint :
      (∫ ω, (∑ t : Fin 2,
        ⟪playedAction (zeroPolicy 1 2) (stdBasisVec 1 0) t ω, stdBasisVec 1 0⟫_ℝ ^ 2)
          ∂(envMeasure 1 2)) = 0 := by
    simp [hact]
  have hreg : cumulativeRegret (zeroPolicy 1 2) (stdBasisVec 1 0) = 2 := by
    rw [cumulativeRegret_eq, hint, norm_stdBasisVec]
    norm_num
  exact ⟨hθ, hreg, by rw [hreg, hint]; norm_num⟩

/-- Counterexample showing that the weak-inequality form of Lemma 8 (``,
`rank-1.tex` lines 753–758, `arXiv:2106.01660v2`) fails when all weights vanish ($a = 0$) and
$\delta < 1$: for $n = 1$, $a = 0$, and $\delta = 1 / 2 \in (0, 1)$, the threshold vanishes and
$\mathbb{P}(|\frac{1}{n} \sum_{t=1}^n a_t X_t| \ge 0) = 1 > \delta$. -/
theorem lem_gaussian_zero_weights_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let δ : ℝ := 1 / 2
    0 < δ ∧ δ < 1 ∧
      (stdGaussianSeqMeasure 1).real
        {X : Fin 1 → ℝ |
          Real.sqrt (2 * (∑ t : Fin 1, a t ^ 2) * Real.log (2 / δ) / (1 : ℝ)) ≤
            |(1 / (1 : ℝ)) * ∑ t : Fin 1, a t * X t|} = 1 ∧
      δ < (stdGaussianSeqMeasure 1).real
        {X : Fin 1 → ℝ |
          Real.sqrt (2 * (∑ t : Fin 1, a t ^ 2) * Real.log (2 / δ) / (1 : ℝ)) ≤
            |(1 / (1 : ℝ)) * ∑ t : Fin 1, a t * X t|} := by
  dsimp only
  have hevent :
      {X : Fin 1 → ℝ |
        Real.sqrt (2 * (∑ t : Fin 1, (0 : ℝ) ^ 2) * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ)) ≤
          |(1 / (1 : ℝ)) * ∑ t : Fin 1, (0 : ℝ) * X t|} = Set.univ := by
    ext X
    simp
  rw [hevent, probReal_univ]
  norm_num

end Papers.arxiv_2106_01660
