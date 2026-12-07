module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.Setup

/-!
# Initialization, Deadzone-Projected Parameter Estimator, and Certainty-Equivalence Control Law

This module formalizes Subsections II.A (Initialization), II.B (Parameter Estimation), and II.C
(The Control Law) of Shahab and Miller (`arXiv:2109.10611v2`), including the initial condition
vector $x_0 \in \mathbb{R}^{n+m+3d-2}$, the shifted predictor equation, the prediction error and
parameter error, the ideal projection update and its constrained minimum-norm optimality, the
deadzone-projected parameter estimator with threshold $\delta \in (0, \infty]$, the one-step and
telescoping parameter-estimation bounds (together with a concrete $d = 2$ counterexample showing
why pre-initial plant compatibility of $x_0$ is required when $d > 1$), the certainty-equivalence
adaptive control law, and the closed-loop auxiliary and prediction error identities.

## Main declarations

- `Papers.arxiv_2109_10611.initConditionVec`,
  `Papers.arxiv_2109_10611.abs_y_le_norm_initConditionVec`,
  `Papers.arxiv_2109_10611.abs_u_le_norm_initConditionVec`,
  `Papers.arxiv_2109_10611.regressorVec_eq_of_initConditionVec_eq`,
  `Papers.arxiv_2109_10611.norm_regressorVec_le_norm_initConditionVec`: initial condition vector
  $x_0 \in \mathbb{R}^{n+m+3d-2}$ at $t_0 \in \mathbb{Z}$ and initial regressor bounds.
- `Papers.arxiv_2109_10611.weightedOutput_succ_eq_inner_shifted_regressorVec`,
  `Papers.arxiv_2109_10611.predictionError`, `Papers.arxiv_2109_10611.paramError`,
  `Papers.arxiv_2109_10611.norm_paramError_le_two_mul_setNorm`: shifted predictor equation,
  prediction error $e(t)$, and parameter error $\tilde{\theta}(t) = \hat{\theta}(t) - \theta^*$.
- `Papers.arxiv_2109_10611.idealProjUpdate`,
  `Papers.arxiv_2109_10611.inner_idealProjUpdate_eq`,
  `Papers.arxiv_2109_10611.norm_sub_sq_eq_norm_idealProjUpdate_sub_sq_add`,
  `Papers.arxiv_2109_10611.norm_idealProjUpdate_sub_le`: ideal projection algorithm and
  constrained minimum-norm optimality.
- `Papers.arxiv_2109_10611.IsValidDeadzone`, `Papers.arxiv_2109_10611.deadzoneVal`,
  `Papers.arxiv_2109_10611.deadzoneSwitch`, `Papers.arxiv_2109_10611.estimatorUpdateVec`,
  `Papers.arxiv_2109_10611.estimatorUnproj`, `Papers.arxiv_2109_10611.SatisfiesEstimator`:
  deadzone indicator $\rho(t)$, normalized update $\nu(t)$, and projected parameter estimator.
- `Papers.arxiv_2109_10611.norm_thetaHat_add_one_sub_le`,
  `Papers.arxiv_2109_10611.norm_paramError_add_one_sq_le`,
  `Papers.arxiv_2109_10611.norm_paramError_sq_le`,
  `Papers.arxiv_2109_10611.norm_paramError_sq_le_of_delay_one`,
  `Papers.arxiv_2109_10611.sum_norm_estimatorUpdateVec_sq_le`,
  `Papers.arxiv_2109_10611.exists_prop1_counterexample_of_incompatible_init`: step-norm and
  telescoping quadratic parameter-error bounds (Proposition 1) and $d = 2$ counterexample without
  pre-initial plant compatibility.
- `Papers.arxiv_2109_10611.mracControlLaw`,
  `Papers.arxiv_2109_10611.inner_regressorVec_eq_weightedOutput_yStar_of_mracControlLaw`,
  `Papers.arxiv_2109_10611.SatisfiesClosedLoop`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_neg_inner_paramError_add`,
  `Papers.arxiv_2109_10611.predictionError_eq_neg_inner_paramError_add`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_predictionError_add_inner_sub`,
  `Papers.arxiv_2109_10611.deadzoneSwitch_eq_one_iff_regressorVec_ne_zero_of_zero_noise`:
  certainty-equivalence control law, closed-loop system, and error identities.

## Source correspondence

- Subsection II.A (Initialization, lines 601–630): `Papers.arxiv_2109_10611.initConditionVec`,
  `Papers.arxiv_2109_10611.abs_y_le_norm_initConditionVec`,
  `Papers.arxiv_2109_10611.abs_u_le_norm_initConditionVec`,
  `Papers.arxiv_2109_10611.regressorVec_eq_of_initConditionVec_eq`,
  `Papers.arxiv_2109_10611.norm_regressorVec_le_norm_initConditionVec`.
- Subsection II.B:
  `Papers.arxiv_2109_10611.weightedOutput_succ_eq_inner_shifted_regressorVec`,
  `Papers.arxiv_2109_10611.predictionError`, `Papers.arxiv_2109_10611.paramError`,
  `Papers.arxiv_2109_10611.idealProjUpdate`, `Papers.arxiv_2109_10611.IsValidDeadzone`,
  `Papers.arxiv_2109_10611.deadzoneSwitch`, `Papers.arxiv_2109_10611.estimatorUpdateVec`,
  `Papers.arxiv_2109_10611.SatisfiesEstimator`.
- Proposition 1: `Papers.arxiv_2109_10611.norm_thetaHat_add_one_sub_le`,
  `Papers.arxiv_2109_10611.norm_paramError_add_one_sq_le`,
  `Papers.arxiv_2109_10611.norm_paramError_sq_le`,
  `Papers.arxiv_2109_10611.sum_norm_estimatorUpdateVec_sq_le`,
  `Papers.arxiv_2109_10611.exists_prop1_counterexample_of_incompatible_init`.
- Subsection II.C: `Papers.arxiv_2109_10611.mracControlLaw`,
  `Papers.arxiv_2109_10611.SatisfiesClosedLoop`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_neg_inner_paramError_add`,
  `Papers.arxiv_2109_10611.predictionError_eq_neg_inner_paramError_add`,
  `Papers.arxiv_2109_10611.auxTrackingError_eq_predictionError_add_inner_sub`,
  `Papers.arxiv_2109_10611.deadzoneSwitch_eq_one_iff_regressorVec_ne_zero_of_zero_noise`.
-/

public section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private lemma sum_Ico_int_add_one {E : Type*} [AddCommMonoid E] (f : ℤ → E) {a b : ℤ}
    (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a (b + 1), f j = (∑ j ∈ Finset.Ico a b, f j) + f b := by
  have hset : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : b ∉ Finset.Ico a b := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

/-- Explicit coordinate formula for `beta0Coord`. -/
theorem beta0Coord_apply {n m d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (n + m + d))) :
    beta0Coord hd v = v.ofLp ⟨n, by omega⟩ := by
  rfl

/-- Explicit formula for the high-frequency gain `PlantParams.b0`. -/
theorem PlantParams.b0_def {n m : ℕ} (θ : PlantParams n m) :
    θ.b0 = θ.b 0 := by
  rfl

/-- Explicit unfolding equivalence for `SatisfiesRefModel`. -/
theorem satisfiesRefModel_iff {n' d : ℕ} (ref : RefModelParams n' d) (yStar r : ℤ → ℝ)
    (t : ℤ) :
    SatisfiesRefModel ref yStar r t ↔
      weightedOutput ref yStar t =
        ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t - d - i) := by
  rfl

/-- Explicit formula for `trackingError`. -/
theorem trackingError_def (y yStar : ℤ → ℝ) (t : ℤ) :
    trackingError y yStar t = y t - yStar t := by
  rfl

/-- Explicit formula for `auxTrackingError`. -/
theorem auxTrackingError_def {n' d : ℕ} (ref : RefModelParams n' d) (y yStar : ℤ → ℝ)
    (t : ℤ) :
    auxTrackingError ref y yStar t =
      weightedOutput ref y t - weightedOutput ref yStar t := by
  rfl

/-- Explicit unfolding equivalence for `IsAdmissiblePredictorSet`. -/
theorem isAdmissiblePredictorSet_iff {n m d : ℕ} (hd : 1 ≤ d)
    (S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) :
    IsAdmissiblePredictorSet hd S_αβ S ↔
      IsCompact S ∧ Convex ℝ S ∧ S_αβ ⊆ S ∧ ∀ v ∈ S, beta0Coord hd v ≠ 0 := by
  rfl

/-! ### Euclidean Coordinate and Sum-of-Squares Helpers -/

/-- Every coordinate of a Euclidean vector $v \in \mathbb{R}^p$ is bounded in absolute value by the
Euclidean norm $\|v\|$. -/
theorem abs_ofLp_le_norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (idx : Fin p) :
    |v.ofLp idx| ≤ ‖v‖ := by
  rw [← inner_stdBasisVec_left p idx v]
  calc |⟪stdBasisVec p idx, v⟫| ≤ ‖stdBasisVec p idx‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by rw [norm_stdBasisVec, one_mul]

/-- The squared Euclidean norm of $v \in \mathbb{R}^p$ equals the sum of squares of its
coordinates. -/
theorem norm_sq_eq_sum_sq {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ^ 2 = ∑ idx : Fin p, (v.ofLp idx) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, sq]

/-- Every output sample $y(t - i)$ ($0 \le i < n$) appearing in the regressor vector $\phi(t)$ is
bounded in absolute value by $\|\phi(t)\|$. -/
theorem abs_y_le_norm_regressorVec {n m d : ℕ} (y u : ℤ → ℝ) (t : ℤ) {i : ℕ} (hi : i < n) :
    |y (t - i)| ≤ ‖regressorVec n m d y u t‖ := by
  have hbound := abs_ofLp_le_norm (regressorVec n m d y u t) ⟨i, by omega⟩
  simpa [regressorVec_apply, hi] using hbound

/-- Every input sample $u(t - r)$ ($0 \le r < m + d$) appearing in the regressor vector $\phi(t)$
is bounded in absolute value by $\|\phi(t)\|$. -/
theorem abs_u_le_norm_regressorVec {n m d : ℕ} (y u : ℤ → ℝ) (t : ℤ) {r : ℕ} (hr : r < m + d) :
    |u (t - r)| ≤ ‖regressorVec n m d y u t‖ := by
  have hbound := abs_ofLp_le_norm (regressorVec n m d y u t) ⟨n + r, by omega⟩
  have hnot : ¬(n + r < n) := by omega
  simpa [regressorVec_apply, hnot] using hbound

/-! ### Part 1: Subsection II.A Initialization ($x_0 \in \mathbb{R}^{n+m+3d-2}$) -/

/-- The initial condition vector
$x_0 = [y(t_0), \dots, y(t_0 - n - d + 2), u(t_0), \dots, u(t_0 - m - 2d + 2)]^\top
\in \mathbb{R}^{(n+d-1)+(m+2d-1)}$ at initial time $t_0 \in \mathbb{Z}$. -/
noncomputable def initConditionVec (n m d : ℕ) (y u : ℤ → ℝ) (t₀ : ℤ) :
    EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))) :=
  WithLp.toLp 2 fun idx : Fin ((n + d - 1) + (m + 2 * d - 1)) ↦
    if idx.1 < n + d - 1 then y (t₀ - idx.1) else u (t₀ - (idx.1 - (n + d - 1) : ℕ))

@[simp]
theorem initConditionVec_apply (n m d : ℕ) (y u : ℤ → ℝ) (t₀ : ℤ)
    (idx : Fin ((n + d - 1) + (m + 2 * d - 1))) :
    (initConditionVec n m d y u t₀).ofLp idx =
      if idx.1 < n + d - 1 then y (t₀ - idx.1) else u (t₀ - (idx.1 - (n + d - 1) : ℕ)) := by
  rfl

/-- Every initial output component $y(t_0 - i)$ ($0 \le i < n + d - 1$) is bounded in absolute
value by $\|x_0\|$. -/
theorem abs_y_le_norm_initConditionVec {n m d : ℕ} (y u : ℤ → ℝ) (t₀ : ℤ) {i : ℕ}
    (hi : i < n + d - 1) :
    |y (t₀ - i)| ≤ ‖initConditionVec n m d y u t₀‖ := by
  have hbound := abs_ofLp_le_norm (initConditionVec n m d y u t₀) ⟨i, by omega⟩
  simpa [initConditionVec_apply, hi] using hbound

/-- Every initial input component $u(t_0 - r)$ ($0 \le r < m + 2d - 1$) is bounded in absolute
value by $\|x_0\|$. -/
theorem abs_u_le_norm_initConditionVec {n m d : ℕ} (y u : ℤ → ℝ) (t₀ : ℤ) {r : ℕ}
    (hr : r < m + 2 * d - 1) :
    |u (t₀ - r)| ≤ ‖initConditionVec n m d y u t₀‖ := by
  have hbound :=
    abs_ofLp_le_norm (initConditionVec n m d y u t₀) ⟨(n + d - 1) + r, by omega⟩
  have hnot : ¬((n + d - 1) + r < n + d - 1) := by omega
  simpa [initConditionVec_apply, hnot] using hbound

/-- Injection mapping each coordinate of $\phi(t_0 - k)$ ($0 \le k < d$) to its corresponding
coordinate in $x_0 = \mathrm{initConditionVec}(t_0)$. -/
def regressorToInitIdx {n m d : ℕ} {k : ℕ} (hk : k < d) (idx : Fin (n + m + d)) :
    Fin ((n + d - 1) + (m + 2 * d - 1)) :=
  if h : idx.1 < n then
    ⟨k + idx.1, by omega⟩
  else
    ⟨(n + d - 1) + (k + (idx.1 - n)), by omega⟩

/-- The coordinate map `regressorToInitIdx` is injective for every $k < d$. -/
theorem injective_regressorToInitIdx {n m d : ℕ} {k : ℕ} (hk : k < d) :
    Function.Injective (regressorToInitIdx (n := n) (m := m) hk) := by
  intro idx₁ idx₂ h
  have hval : (regressorToInitIdx hk idx₁).1 = (regressorToInitIdx hk idx₂).1 :=
    congr_arg Fin.val h
  ext
  by_cases h₁ : idx₁.1 < n <;> by_cases h₂ : idx₂.1 < n <;>
    simp [regressorToInitIdx, h₁, h₂] at hval <;> omega

/-- Every coordinate of $\phi(t_0 - k)$ ($0 \le k < d$) equals the corresponding coordinate of
$x_0$ under `regressorToInitIdx`. -/
theorem regressorVec_apply_eq_initConditionVec_apply {n m d : ℕ} (y u : ℤ → ℝ) (t₀ : ℤ)
    {k : ℕ} (hk : k < d) (idx : Fin (n + m + d)) :
    (regressorVec n m d y u (t₀ - k)).ofLp idx =
      (initConditionVec n m d y u t₀).ofLp (regressorToInitIdx hk idx) := by
  rw [regressorVec_apply, initConditionVec_apply]
  by_cases h : idx.1 < n
  · have hlt : k + idx.1 < n + d - 1 := by omega
    simp only [regressorToInitIdx, h, ↓reduceDIte, ↓reduceIte, hlt]
    congr 1
    push_cast
    ring
  · have hnot : ¬((n + d - 1) + (k + (idx.1 - n)) < n + d - 1) := by omega
    have hsub : (n + d - 1) + (k + (idx.1 - n)) - (n + d - 1) = k + (idx.1 - n) := by omega
    simp only [regressorToInitIdx, h, ↓reduceDIte, ↓reduceIte, hnot, hsub]
    congr 1
    push_cast
    ring

/-- The initial condition vector $x_0$ uniquely determines the initial regressor vectors
$\phi(t_0), \phi(t_0 - 1), \dots, \phi(t_0 - d + 1)$. -/
theorem regressorVec_eq_of_initConditionVec_eq {n m d : ℕ} {y₁ u₁ y₂ u₂ : ℤ → ℝ} {t₀ : ℤ}
    (hinit : initConditionVec n m d y₁ u₁ t₀ = initConditionVec n m d y₂ u₂ t₀)
    {k : ℕ} (hk : k < d) :
    regressorVec n m d y₁ u₁ (t₀ - k) = regressorVec n m d y₂ u₂ (t₀ - k) := by
  ext idx
  rw [regressorVec_apply_eq_initConditionVec_apply y₁ u₁ t₀ hk idx,
    regressorVec_apply_eq_initConditionVec_apply y₂ u₂ t₀ hk idx, hinit]

/-- The Euclidean norm of each initial regressor vector $\phi(t_0 - k)$ ($0 \le k < d$) is bounded
by the Euclidean norm of the initial condition vector $x_0$. -/
theorem norm_regressorVec_le_norm_initConditionVec {n m d : ℕ} (y u : ℤ → ℝ) (t₀ : ℤ)
    {k : ℕ} (hk : k < d) :
    ‖regressorVec n m d y u (t₀ - k)‖ ≤ ‖initConditionVec n m d y u t₀‖ := by
  have hsq : ‖regressorVec n m d y u (t₀ - k)‖ ^ 2 ≤ ‖initConditionVec n m d y u t₀‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
    have hrew : ∑ idx : Fin (n + m + d), ((regressorVec n m d y u (t₀ - k)).ofLp idx) ^ 2 =
        ∑ idx : Fin (n + m + d),
          ((initConditionVec n m d y u t₀).ofLp (regressorToInitIdx hk idx)) ^ 2 := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [regressorVec_apply_eq_initConditionVec_apply y u t₀ hk idx]
    rw [hrew, ← Finset.sum_image (f := fun j ↦ ((initConditionVec n m d y u t₀).ofLp j) ^ 2)
      (fun a _ b _ hab ↦ injective_regressorToInitIdx hk hab)]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  nlinarith [norm_nonneg (regressorVec n m d y u (t₀ - k)),
    norm_nonneg (initConditionVec n m d y u t₀)]

/-! ### Part 2: Subsection II.B Parameter Estimation and Proposition 1 -/

/-- Shifted predictor-form plant equation: if $1 \le d$, $n' \le n$, and the plant difference
equation holds at times $t + 1 - k$ for $0 \le k < d$, then
$\overline{y}(t + 1) = \phi(t - d + 1)^\top \theta^* + \overline{w}(t - d + 1)$. -/
theorem weightedOutput_succ_eq_inner_shifted_regressorVec {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) {y u w : ℤ → ℝ} {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t + 1 - k)) :
    weightedOutput ref y (t + 1) =
      ⟪regressorVec n m d y u (t - d + 1), predictorParam θ ref⟫ +
        filteredDisturbance θ ref w (t - d + 1) := by
  have hshift :=
    weightedOutput_add_delay_eq_inner_regressorVec θ ref hd hn' (t := t - d + 1) fun k hk ↦ by
      have heq : t - (d : ℤ) + 1 + (d : ℤ) - (k : ℤ) = t + 1 - (k : ℤ) := by ring
      rw [heq]
      exact hplant k hk
  have harg : t - (d : ℤ) + 1 + (d : ℤ) = t + 1 := by ring
  rwa [harg] at hshift

/-- The prediction error $e(t) = \overline{y}(t) - \phi(t - d)^\top \hat{\theta}(t - 1)$ at time
$t \in \mathbb{Z}$. -/
noncomputable def predictionError {n m d n' : ℕ} (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) : ℝ :=
  weightedOutput ref y t - ⟪regressorVec n m d y u (t - d), θHat (t - 1)⟫

/-- Shifted prediction error formula
$e(t + 1) = \overline{y}(t + 1) - \phi(t - d + 1)^\top \hat{\theta}(t)$. -/
@[simp]
theorem predictionError_add_one {n m d n' : ℕ} (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    predictionError ref y u θHat (t + 1) =
      weightedOutput ref y (t + 1) - ⟪regressorVec n m d y u (t - d + 1), θHat t⟫ := by
  unfold predictionError
  have h1 : t + 1 - (d : ℤ) = t - (d : ℤ) + 1 := by ring
  have h2 : t + 1 - 1 = t := by ring
  rw [h1, h2]

/-- The parameter estimation error $\tilde{\theta}(t) = \hat{\theta}(t) - \theta^* \in
\mathbb{R}^{n+m+d}$. -/
@[expose] noncomputable def paramError {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  θHat t - predictorParam θ ref

@[simp]
theorem paramError_apply {n m d n' : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) (idx : Fin (n + m + d)) :
    (paramError θ ref θHat t).ofLp idx = (θHat t).ofLp idx - (predictorParam θ ref).ofLp idx := by
  rfl

/-- Whenever both $\theta^*$ and $\hat{\theta}(t)$ belong to a bounded set $\mathcal{S}$, the
parameter estimation error satisfies $\|\tilde{\theta}(t)\| \le 2 \|\mathcal{S}\|$. -/
theorem norm_paramError_le_two_mul_setNorm {n m d n' : ℕ} {θ : PlantParams n m}
    {ref : RefModelParams n' d} {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hS : Bornology.IsBounded S) (hθ : predictorParam θ ref ∈ S) (hHat : θHat t ∈ S) :
    ‖paramError θ ref θHat t‖ ≤ 2 * setNorm S :=
  norm_sub_le_two_mul_setNorm hS hHat hθ

/-- Expression of the next-step prediction error $e(t + 1)$ in terms of the parameter error
$\tilde{\theta}(t)$ and filtered disturbance $\overline{w}(t - d + 1)$:
$e(t + 1) = -\phi(t - d + 1)^\top \tilde{\theta}(t) + \overline{w}(t - d + 1)$. -/
theorem predictionError_add_one_eq_neg_inner_paramError_add {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n) {y u w : ℤ → ℝ}
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t + 1 - k)) :
    predictionError ref y u θHat (t + 1) =
      -⟪regressorVec n m d y u (t - d + 1), paramError θ ref θHat t⟫ +
        filteredDisturbance θ ref w (t - d + 1) := by
  rw [predictionError_add_one,
    weightedOutput_succ_eq_inner_shifted_regressorVec θ ref hd hn' hplant, paramError,
    inner_sub_right]
  ring

/-! ### Ideal Projection Algorithm and Constrained Minimum-Norm Optimality -/

/-- The ideal (unprojected, deadzone-free) projection algorithm update:
$\hat{\theta}(t) + \frac{\overline{y}(t+1) - \phi^\top \hat{\theta}(t)}{\|\phi\|^2} \phi$ when
$\phi \ne 0$, and $\hat{\theta}(t)$ when $\phi = 0$. -/
noncomputable def idealProjUpdate {p : ℕ} (θHat_t φ : EuclideanSpace ℝ (Fin p))
    (yBar_next : ℝ) : EuclideanSpace ℝ (Fin p) :=
  if φ = 0 then θHat_t else θHat_t + ((yBar_next - ⟪φ, θHat_t⟫) / ‖φ‖ ^ 2) • φ

@[simp]
theorem idealProjUpdate_zero {p : ℕ} (θHat_t : EuclideanSpace ℝ (Fin p)) (yBar_next : ℝ) :
    idealProjUpdate θHat_t 0 yBar_next = θHat_t := by
  simp [idealProjUpdate]

/-- When $\phi \ne 0$, the ideal projection update satisfies the linear constraint
$\phi^\top \hat{\theta}(t + 1) = \overline{y}(t + 1)$ with equality. -/
theorem inner_idealProjUpdate_eq {p : ℕ} (θHat_t : EuclideanSpace ℝ (Fin p))
    {φ : EuclideanSpace ℝ (Fin p)} (hφ : φ ≠ 0) (yBar_next : ℝ) :
    ⟪φ, idealProjUpdate θHat_t φ yBar_next⟫ = yBar_next := by
  have hnorm_sq : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
  simp only [idealProjUpdate, hφ, ↓reduceIte, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [div_mul_cancel₀ _ hnorm_sq]
  ring

/-- Pythagorean identity for the ideal projection update: for every $\theta \in \mathbb{R}^p$
satisfying the hyperplane constraint $\phi^\top \theta = \overline{y}(t + 1)$,
$\|\theta - \hat{\theta}(t)\|^2 = \|\hat{\theta}_{\mathrm{ideal}} - \hat{\theta}(t)\|^2 +
\|\theta - \hat{\theta}_{\mathrm{ideal}}\|^2$. -/
theorem norm_sub_sq_eq_norm_idealProjUpdate_sub_sq_add {p : ℕ}
    (θHat_t φ : EuclideanSpace ℝ (Fin p)) (yBar_next : ℝ)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : ⟪φ, θ⟫ = yBar_next) :
    ‖θ - θHat_t‖ ^ 2 =
      ‖idealProjUpdate θHat_t φ yBar_next - θHat_t‖ ^ 2 +
        ‖θ - idealProjUpdate θHat_t φ yBar_next‖ ^ 2 := by
  set θ' := idealProjUpdate θHat_t φ yBar_next
  have horth : ⟪θ' - θHat_t, θ - θ'⟫ = 0 := by
    by_cases hφ : φ = 0
    · have hθ' : θ' = θHat_t := by simp [θ', idealProjUpdate, hφ]
      simp [hθ']
    · have hinner_θ' : ⟪φ, θ'⟫ = yBar_next := inner_idealProjUpdate_eq θHat_t hφ yBar_next
      have hdiff : θ' - θHat_t = ((yBar_next - ⟪φ, θHat_t⟫) / ‖φ‖ ^ 2) • φ := by
        simp [θ', idealProjUpdate, hφ]
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hθ, hinner_θ', sub_self,
        mul_zero]
  have hdecomp : θ - θHat_t = (θ' - θHat_t) + (θ - θ') := by abel
  rw [hdecomp, norm_add_sq_real, horth]
  ring

/-- Constrained minimum-norm optimality of `idealProjUpdate`: among all vectors
$\theta \in \mathbb{R}^p$ satisfying $\phi^\top \theta = \overline{y}(t + 1)$, the ideal projection
update uniquely minimizes $\|\theta - \hat{\theta}(t)\|$. -/
theorem norm_idealProjUpdate_sub_le {p : ℕ} (θHat_t φ : EuclideanSpace ℝ (Fin p)) (yBar_next : ℝ)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : ⟪φ, θ⟫ = yBar_next) :
    ‖idealProjUpdate θHat_t φ yBar_next - θHat_t‖ ≤ ‖θ - θHat_t‖ := by
  have hsq := norm_sub_sq_eq_norm_idealProjUpdate_sub_sq_add θHat_t φ yBar_next hθ
  have hnonneg : 0 ≤ ‖θ - idealProjUpdate θHat_t φ yBar_next‖ ^ 2 := sq_nonneg _
  have hle : ‖idealProjUpdate θHat_t φ yBar_next - θHat_t‖ ^ 2 ≤ ‖θ - θHat_t‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (idealProjUpdate θHat_t φ yBar_next - θHat_t), norm_nonneg (θ - θHat_t)]

/-! ### Deadzone Switch $\rho(t)$ for $\delta \in (0, \infty]$ and Projected Estimator -/

/-- Validity predicate for the estimator deadzone threshold $\delta \in (0, \infty]$ (represented
in `WithTop ℝ`), asserting that $\delta$ is bounded below by some positive real $\delta_0 > 0$. -/
def IsValidDeadzone (δ : WithTop ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ (δ₀ : WithTop ℝ) ≤ δ

@[simp]
theorem isValidDeadzone_top : IsValidDeadzone ⊤ :=
  ⟨1, zero_lt_one, le_top⟩

@[simp]
theorem isValidDeadzone_coe {δ₀ : ℝ} : IsValidDeadzone (δ₀ : WithTop ℝ) ↔ 0 < δ₀ := by
  constructor
  · rintro ⟨δ₁, hδ₁, hle⟩
    exact lt_of_lt_of_le hδ₁ (WithTop.coe_le_coe.mp hle)
  · intro hδ₀
    exact ⟨δ₀, hδ₀, le_rfl⟩

/-- Pointwise deadzone indicator value for a parameter domain $\mathcal{S}$, threshold
$\delta \in (0, \infty]$, prediction error $e(t+1)$, and regressor vector $\phi(t-d+1)$. Under the
paper's convention $\infty \times 0 = 0$, when $\delta = \infty$ (`⊤`) the indicator equals $1$ if
$\phi \ne 0$ and $0$ if $\phi = 0$. -/
noncomputable def deadzoneVal {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) (φ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  match δ with
  | ⊤ => if φ = 0 then 0 else 1
  | (δ₀ : ℝ) => if |e_next| < (2 * setNorm S + δ₀) * ‖φ‖ then 1 else 0

@[simp]
theorem deadzoneVal_top {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (e_next : ℝ)
    (φ : EuclideanSpace ℝ (Fin p)) :
    deadzoneVal S ⊤ e_next φ = if φ = 0 then 0 else 1 := by
  rfl

@[simp]
theorem deadzoneVal_coe {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ₀ : ℝ) (e_next : ℝ)
    (φ : EuclideanSpace ℝ (Fin p)) :
    deadzoneVal S (δ₀ : WithTop ℝ) e_next φ =
      if |e_next| < (2 * setNorm S + δ₀) * ‖φ‖ then 1 else 0 := by
  rfl

/-- The deadzone indicator `deadzoneVal` takes values in $\{0, 1\}$. -/
theorem deadzoneVal_eq_zero_or_one {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    deadzoneVal S δ e_next φ = 0 ∨ deadzoneVal S δ e_next φ = 1 := by
  cases δ with
  | top =>
    simp only [deadzoneVal_top]
    split_ifs <;> simp
  | coe δ₀ =>
    simp only [deadzoneVal_coe]
    split_ifs <;> simp

/-- The deadzone indicator `deadzoneVal` is always nonnegative. -/
theorem deadzoneVal_nonneg {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ deadzoneVal S δ e_next φ := by
  rcases deadzoneVal_eq_zero_or_one S δ e_next φ with h | h <;> linarith

/-- The deadzone indicator `deadzoneVal` is at most $1$. -/
theorem deadzoneVal_le_one {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    deadzoneVal S δ e_next φ ≤ 1 := by
  rcases deadzoneVal_eq_zero_or_one S δ e_next φ with h | h <;> linarith

/-- Idempotence of the $\{0, 1\}$-valued deadzone indicator `deadzoneVal`. -/
@[simp]
theorem deadzoneVal_sq {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) (φ : EuclideanSpace ℝ (Fin p)) :
    (deadzoneVal S δ e_next φ) ^ 2 = deadzoneVal S δ e_next φ := by
  rcases deadzoneVal_eq_zero_or_one S δ e_next φ with h | h <;> simp [h]

/-- Whenever $\phi = 0$, the deadzone indicator vanishes for every $\delta \in (0, \infty]$. -/
@[simp]
theorem deadzoneVal_zero_right {p : ℕ} (S : Set (EuclideanSpace ℝ (Fin p))) (δ : WithTop ℝ)
    (e_next : ℝ) :
    deadzoneVal S δ e_next 0 = 0 := by
  cases δ with
  | top => simp
  | coe δ₀ =>
    simp only [deadzoneVal_coe, norm_zero, mul_zero, ite_eq_right_iff]
    intro hlt
    linarith [abs_nonneg e_next]

/-- If `deadzoneVal S δ e_next φ ≠ 0`, then $\phi \ne 0$. -/
theorem ne_zero_of_deadzoneVal_ne_zero {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin p))} {δ : WithTop ℝ}
    {e_next : ℝ} {φ : EuclideanSpace ℝ (Fin p)} (h : deadzoneVal S δ e_next φ ≠ 0) :
    φ ≠ 0 := by
  rintro rfl
  exact h (deadzoneVal_zero_right S δ e_next)

/-- When $\delta = \delta_0 < \infty$ and `deadzoneVal` equals $1$, the prediction error satisfies
$|e(t+1)| < (2\|\mathcal{S}\| + \delta_0)\|\phi\|$. -/
theorem abs_lt_of_deadzoneVal_coe_eq_one {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin p))}
    {δ₀ e_next : ℝ} {φ : EuclideanSpace ℝ (Fin p)}
    (h : deadzoneVal S (δ₀ : WithTop ℝ) e_next φ = 1) :
    |e_next| < (2 * setNorm S + δ₀) * ‖φ‖ := by
  rw [deadzoneVal_coe] at h
  by_contra hnot
  simp [hnot] at h

/-- When $\delta = \delta_0 < \infty$ and `deadzoneVal` equals $0$, the prediction error satisfies
$(2\|\mathcal{S}\| + \delta_0)\|\phi\| \le |e(t+1)|$. -/
theorem le_abs_of_deadzoneVal_coe_eq_zero {p : ℕ} {S : Set (EuclideanSpace ℝ (Fin p))}
    {δ₀ e_next : ℝ} {φ : EuclideanSpace ℝ (Fin p)}
    (h : deadzoneVal S (δ₀ : WithTop ℝ) e_next φ = 0) :
    (2 * setNorm S + δ₀) * ‖φ‖ ≤ |e_next| := by
  rw [deadzoneVal_coe] at h
  by_contra hnot
  have hlt : |e_next| < (2 * setNorm S + δ₀) * ‖φ‖ := lt_of_not_ge hnot
  simp [hlt] at h

/-- The sequence-level deadzone switch
$\rho(t) = \mathrm{deadzoneVal}_{\mathcal{S},\delta}(e(t+1), \phi(t-d+1))$. -/
@[expose] noncomputable def deadzoneSwitch {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) : ℝ :=
  deadzoneVal S δ (predictionError ref y u θHat (t + 1)) (regressorVec n m d y u (t - d + 1))

/-- The deadzone switch $\rho(t)$ takes values in $\{0, 1\}$. -/
theorem deadzoneSwitch_eq_zero_or_one {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    deadzoneSwitch S δ ref y u θHat t = 0 ∨ deadzoneSwitch S δ ref y u θHat t = 1 :=
  deadzoneVal_eq_zero_or_one S δ _ _

/-- The deadzone switch $\rho(t)$ is always nonnegative. -/
theorem deadzoneSwitch_nonneg {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    0 ≤ deadzoneSwitch S δ ref y u θHat t :=
  deadzoneVal_nonneg S δ _ _

/-- The deadzone switch $\rho(t)$ is at most $1$. -/
theorem deadzoneSwitch_le_one {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    deadzoneSwitch S δ ref y u θHat t ≤ 1 :=
  deadzoneVal_le_one S δ _ _

/-- Idempotence $\rho(t)^2 = \rho(t)$ of the deadzone switch. -/
@[simp]
theorem deadzoneSwitch_sq {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    (deadzoneSwitch S δ ref y u θHat t) ^ 2 = deadzoneSwitch S δ ref y u θHat t :=
  deadzoneVal_sq S δ _ _

/-- The normalized estimator update vector
$\nu(t) = \rho(t) \frac{e(t+1)}{\|\phi(t-d+1)\|^2} \phi(t-d+1) \in \mathbb{R}^{n+m+d}$. -/
@[expose] noncomputable def estimatorUpdateVec {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  ((deadzoneSwitch S δ ref y u θHat t * predictionError ref y u θHat (t + 1)) /
    ‖regressorVec n m d y u (t - d + 1)‖ ^ 2) • regressorVec n m d y u (t - d + 1)

/-- Euclidean norm of the estimator update vector:
$\|\nu(t)\| = \rho(t) \frac{|e(t+1)|}{\|\phi(t-d+1)\|}$. -/
theorem norm_estimatorUpdateVec {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    ‖estimatorUpdateVec S δ ref y u θHat t‖ =
      deadzoneSwitch S δ ref y u θHat t *
        (|predictionError ref y u θHat (t + 1)| / ‖regressorVec n m d y u (t - d + 1)‖) := by
  unfold estimatorUpdateVec
  set φ := regressorVec n m d y u (t - d + 1)
  set e := predictionError ref y u θHat (t + 1)
  set ρ := deadzoneSwitch S δ ref y u θHat t
  have hρ : 0 ≤ ρ := deadzoneSwitch_nonneg S δ ref y u θHat t
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hnorm : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hρ,
      abs_of_nonneg (sq_nonneg ‖φ‖), sq]
    field_simp [hnorm]

/-- Squared Euclidean norm of the estimator update vector:
$\|\nu(t)\|^2 = \rho(t) \frac{e(t+1)^2}{\|\phi(t-d+1)\|^2}$. -/
theorem norm_estimatorUpdateVec_sq {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    ‖estimatorUpdateVec S δ ref y u θHat t‖ ^ 2 =
      deadzoneSwitch S δ ref y u θHat t *
        (predictionError ref y u θHat (t + 1) ^ 2 /
          ‖regressorVec n m d y u (t - d + 1)‖ ^ 2) := by
  rw [norm_estimatorUpdateVec, mul_pow, div_pow, sq_abs, deadzoneSwitch_sq]

/-- The unprojected next-step parameter estimate
$\check{\theta}(t + 1) = \hat{\theta}(t) + \nu(t) \in \mathbb{R}^{n+m+d}$. -/
@[expose] noncomputable def estimatorUnproj {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  θHat t + estimatorUpdateVec S δ ref y u θHat t

/-- When $\delta = \infty$ (`⊤`), the unprojected deadzone update $\check{\theta}(t+1)$ collapses
to the ideal projection update `idealProjUpdate`. -/
theorem estimatorUnproj_top_eq_idealProjUpdate {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d))))
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    estimatorUnproj S ⊤ ref y u θHat t =
      idealProjUpdate (θHat t) (regressorVec n m d y u (t - d + 1))
        (weightedOutput ref y (t + 1)) := by
  unfold estimatorUnproj estimatorUpdateVec deadzoneSwitch idealProjUpdate
  rw [deadzoneVal_top, predictionError_add_one]
  by_cases hφ : regressorVec n m d y u (t - d + 1) = 0
  · simp [hφ]
  · simp [hφ]

/-- Predicate asserting that $\hat{\theta} \colon \mathbb{Z} \to \mathbb{R}^{n+m+d}$ satisfies the
deadzone-projected parameter estimator equations from initial time $t_0$ with initial estimate
$\hat{\theta}(t_0) = \theta_0$. -/
@[expose] def SatisfiesEstimator {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (t₀ : ℤ)
    (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) : Prop :=
  θHat t₀ = θ₀ ∧
    ∀ t ≥ t₀, θHat (t + 1) = Metric.nearestPointProj S (estimatorUnproj S δ ref y u θHat t)

/-- Single-step deadzone-projected parameter estimator transition map at time $t \in \mathbb{Z}$. -/
@[expose] noncomputable def estimatorStep {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ) (t : ℤ)
    (θ_t : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  Metric.nearestPointProj S
    (θ_t +
      ((deadzoneVal S δ
          (weightedOutput ref y (t + 1) -
            ⟪regressorVec n m d y u (t - d + 1), θ_t⟫)
          (regressorVec n m d y u (t - d + 1)) *
        (weightedOutput ref y (t + 1) -
          ⟪regressorVec n m d y u (t - d + 1), θ_t⟫)) /
        ‖regressorVec n m d y u (t - d + 1)‖ ^ 2) •
      regressorVec n m d y u (t - d + 1))

/-- Auxiliary `ℕ`-indexed recursion for the forward parameter estimator trajectory starting from
$\theta_0$ at time $t_0$. -/
noncomputable def estimatorTrajAux {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (t₀ : ℤ)
    (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (y u : ℤ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin (n + m + d))
  | 0 => θ₀
  | k + 1 => estimatorStep S δ ref y u (t₀ + k) (estimatorTrajAux S δ ref t₀ θ₀ y u k)

/-- Forward trajectory constructed recursively from $\theta_0$ at time $t_0$ by iterating the
deadzone-projected estimator update. -/
noncomputable def estimatorTraj {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (t₀ : ℤ)
    (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (y u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  estimatorTrajAux S δ ref t₀ θ₀ y u (t - t₀).toNat

/-- The forward trajectory `estimatorTraj` satisfies `SatisfiesEstimator`. -/
theorem satisfiesEstimator_estimatorTraj {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (t₀ : ℤ)
    (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (y u : ℤ → ℝ) :
    SatisfiesEstimator S δ ref t₀ θ₀ y u (estimatorTraj S δ ref t₀ θ₀ y u) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simp [estimatorTraj, estimatorTrajAux]
  · set k := (t - t₀).toNat
    have hk : t₀ + (k : ℤ) = t := by omega
    have hsucc : (t + 1 - t₀).toNat = k + 1 := by omega
    unfold estimatorTraj
    rw [hsucc, estimatorTrajAux, estimatorStep, hk]
    unfold estimatorUnproj estimatorUpdateVec deadzoneSwitch
    rw [predictionError_add_one]

/-- Every estimate $\hat{\theta}(t)$ ($t \ge t_0$) generated by `SatisfiesEstimator` lies in the
closed convex set $\mathcal{S}$ whenever $\theta_0 \in \mathcal{S}$. -/
theorem thetaHat_mem_of_satisfiesEstimator {n m d n' : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {ref : RefModelParams n' d} {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hθ₀ : θ₀ ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat) {t : ℤ} (ht : t₀ ≤ t) :
    θHat t ∈ S := by
  have hk_eq : t = t₀ + (t - t₀).toNat := by omega
  generalize (t - t₀).toNat = k at hk_eq
  subst hk_eq
  induction k with
  | zero =>
    simpa using hest.1.symm ▸ hθ₀
  | succ k ih =>
    have hstep := hest.2 (t₀ + k) (by omega)
    have harg : t₀ + (k : ℤ) + 1 = t₀ + ↑(k + 1) := by push_cast; ring
    rw [← harg, hstep]
    exact nearestPointProj_mem_of_isClosed_convex hSne hScl hScv _

/-! ### Proposition 1: Parameter Estimator Step Bound and Telescoping Error Inequality -/

/-- The norm of the one-step parameter estimate increment $\|\hat{\theta}(t+1) - \hat{\theta}(t)\|$
is bounded by the norm of the unprojected update $\|\nu(t)\|$. -/
theorem norm_thetaHat_add_one_sub_le_norm_estimatorUpdateVec {n m d n' : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {ref : RefModelParams n' d} {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hθ₀ : θ₀ ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat) {t : ℤ} (ht : t₀ ≤ t) :
    ‖θHat (t + 1) - θHat t‖ ≤ ‖estimatorUpdateVec S δ ref y u θHat t‖ := by
  have hmem : θHat t ∈ S := thetaHat_mem_of_satisfiesEstimator hSne hScl hScv hθ₀ hest ht
  rw [hest.2 t ht]
  calc ‖Metric.nearestPointProj S (estimatorUnproj S δ ref y u θHat t) - θHat t‖
      ≤ ‖estimatorUnproj S δ ref y u θHat t - θHat t‖ :=
        norm_nearestPointProj_sub_le hSne hScl hScv _ hmem
    _ = ‖estimatorUpdateVec S δ ref y u θHat t‖ := by
        simp [estimatorUnproj]

/-- **First bound of the parameter estimator**: for all $t \ge t_0$,
$\|\hat{\theta}(t+1) - \hat{\theta}(t)\| \le \rho(t) \frac{|e(t+1)|}{\|\phi(t-d+1)\|}$. -/
theorem norm_thetaHat_add_one_sub_le {n m d n' : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {ref : RefModelParams n' d} {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S) (hθ₀ : θ₀ ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat) {t : ℤ} (ht : t₀ ≤ t) :
    ‖θHat (t + 1) - θHat t‖ ≤
      deadzoneSwitch S δ ref y u θHat t *
        (|predictionError ref y u θHat (t + 1)| / ‖regressorVec n m d y u (t - d + 1)‖) := by
  rw [← norm_estimatorUpdateVec]
  exact norm_thetaHat_add_one_sub_le_norm_estimatorUpdateVec hSne hScl hScv hθ₀ hest ht

/-- **One-step quadratic parameter error bound**: for any $j \ge t_0$ at which the shifted
predictor equation holds,
$\|\tilde{\theta}(j+1)\|^2 \le \|\tilde{\theta}(j)\|^2 +
\rho(j)\left[-\frac{1}{2}\frac{e(j+1)^2}{\|\phi(j-d+1)\|^2} +
\frac{2\overline{w}(j-d+1)^2}{\|\phi(j-d+1)\|^2}\right]$. -/
theorem norm_paramError_add_one_sq_le {n m d n' : ℕ} {θ : PlantParams n m}
    {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    (hθ : predictorParam θ ref ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat) {j : ℤ} (hj : t₀ ≤ j)
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (j + 1 - k)) :
    ‖paramError θ ref θHat (j + 1)‖ ^ 2 ≤
      ‖paramError θ ref θHat j‖ ^ 2 +
        deadzoneSwitch S δ ref y u θHat j *
          (-(1 / 2 : ℝ) *
              (predictionError ref y u θHat (j + 1) ^ 2 /
                ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) +
            2 *
              (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
                ‖regressorVec n m d y u (j - d + 1)‖ ^ 2)) := by
  set φ := regressorVec n m d y u (j - d + 1)
  set e := predictionError ref y u θHat (j + 1)
  set wBar := filteredDisturbance θ ref w (j - d + 1)
  set ρ := deadzoneSwitch S δ ref y u θHat j
  set θTilde := paramError θ ref θHat j
  set ν := estimatorUpdateVec S δ ref y u θHat j
  have hproj : ‖paramError θ ref θHat (j + 1)‖ ≤ ‖θTilde + ν‖ := by
    rw [paramError, hest.2 j hj]
    have heq : estimatorUnproj S δ ref y u θHat j - predictorParam θ ref = θTilde + ν := by
      simp [estimatorUnproj, θTilde, paramError, ν, sub_add_eq_add_sub]
    rw [← heq]
    exact norm_nearestPointProj_sub_le hSne hScl hScv _ hθ
  have hproj_sq : ‖paramError θ ref θHat (j + 1)‖ ^ 2 ≤ ‖θTilde + ν‖ ^ 2 := by
    nlinarith [norm_nonneg (paramError θ ref θHat (j + 1)), norm_nonneg (θTilde + ν)]
  by_cases hφ : φ = 0
  · have hν : ν = 0 := by simp [ν, estimatorUpdateVec, φ, hφ]
    have hnormφ : ‖φ‖ = 0 := by simp [hφ]
    simpa [hν, hnormφ] using hproj_sq
  · have hnorm_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
    have he_eq : e = -⟪φ, θTilde⟫ + wBar :=
      predictionError_add_one_eq_neg_inner_paramError_add θ ref hd hn' θHat hplant
    have hinner_φ : ⟪θTilde, φ⟫ = wBar - e := by
      rw [real_inner_comm]
      linarith
    have hinner_ν : ⟪θTilde, ν⟫ = (ρ / ‖φ‖ ^ 2) * (e * (wBar - e)) := by
      dsimp [ν, estimatorUpdateVec]
      rw [inner_smul_right, hinner_φ]
      ring
    have hν_sq : ‖ν‖ ^ 2 = (ρ / ‖φ‖ ^ 2) * e ^ 2 := by
      rw [norm_estimatorUpdateVec_sq]
      ring
    have hexpand : ‖θTilde + ν‖ ^ 2 =
        ‖θTilde‖ ^ 2 + (ρ / ‖φ‖ ^ 2) * (-e ^ 2 + 2 * e * wBar) := by
      rw [norm_add_sq_real, hinner_ν, hν_sq]
      ring
    have hquad : -e ^ 2 + 2 * e * wBar ≤ -(1 / 2 : ℝ) * e ^ 2 + 2 * wBar ^ 2 := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * (e - 2 * wBar) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
    have hρ_div_nonneg : 0 ≤ ρ / ‖φ‖ ^ 2 :=
      div_nonneg (deadzoneSwitch_nonneg S δ ref y u θHat j) (le_of_lt hnorm_pos)
    have hstep : (ρ / ‖φ‖ ^ 2) * (-e ^ 2 + 2 * e * wBar) ≤
        ρ * (-(1 / 2 : ℝ) * (e ^ 2 / ‖φ‖ ^ 2) + 2 * (wBar ^ 2 / ‖φ‖ ^ 2)) := by
      calc (ρ / ‖φ‖ ^ 2) * (-e ^ 2 + 2 * e * wBar)
          ≤ (ρ / ‖φ‖ ^ 2) * (-(1 / 2 : ℝ) * e ^ 2 + 2 * wBar ^ 2) :=
            mul_le_mul_of_nonneg_left hquad hρ_div_nonneg
        _ = ρ * (-(1 / 2 : ℝ) * (e ^ 2 / ‖φ‖ ^ 2) + 2 * (wBar ^ 2 / ‖φ‖ ^ 2)) := by
            ring
    linarith

/-- **Second bound of the parameter estimator (telescoping parameter error inequality)**:
for all $t \ge \tau \ge t_0$, provided the shifted predictor equation holds at each step
$j \in [\tau, t - 1]$,
$\|\tilde{\theta}(t)\|^2 \le \|\tilde{\theta}(\tau)\|^2 +
\sum_{j=\tau}^{t-1} \rho(j)\left[-\frac{1}{2}\frac{e(j+1)^2}{\|\phi(j-d+1)\|^2} +
\frac{2\overline{w}(j-d+1)^2}{\|\phi(j-d+1)\|^2}\right]$. -/
theorem norm_paramError_sq_le {n m d n' : ℕ} {θ : PlantParams n m}
    {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    (hθ : predictorParam θ ref ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {τ t : ℤ} (hτ : t₀ ≤ τ) (ht : τ ≤ t)
    (hplant : ∀ j ∈ Finset.Ico τ t, ∀ k < d, SatisfiesPlant d θ y u w (j + 1 - k)) :
    ‖paramError θ ref θHat t‖ ^ 2 ≤
      ‖paramError θ ref θHat τ‖ ^ 2 +
        ∑ j ∈ Finset.Ico τ t,
          deadzoneSwitch S δ ref y u θHat j *
            (-(1 / 2 : ℝ) *
                (predictionError ref y u θHat (j + 1) ^ 2 /
                  ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) +
              2 *
                (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
                  ‖regressorVec n m d y u (j - d + 1)‖ ^ 2)) := by
  have hm_eq : t = τ + (t - τ).toNat := by omega
  generalize (t - τ).toNat = m_steps at hm_eq
  subst hm_eq
  induction m_steps with
  | zero =>
    simp
  | succ m_steps ih =>
    have hle : τ ≤ τ + m_steps := by omega
    have hmem_top : τ + (m_steps : ℤ) ∈ Finset.Ico τ (τ + ↑(m_steps + 1)) := by
      rw [Finset.mem_Ico]
      omega
    have hih := ih (by omega) (fun j hj k hk ↦ hplant j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩) k hk)
    have hone := norm_paramError_add_one_sq_le hd hn' hSne hScl hScv hθ hest (by omega)
      (hplant (τ + m_steps) hmem_top)
    have htop : τ + ↑(m_steps + 1) = τ + (m_steps : ℤ) + 1 := by push_cast; ring
    rw [htop, sum_Ico_int_add_one _ hle]
    linarith

/-- Specialization of `norm_paramError_sq_le` to unit delay $d = 1$: because $0 \le k < 1$ forces
$k = 0$, the telescoping parameter-error inequality holds for arbitrary initial conditions $x_0$
requiring only post-initial plant satisfaction at times $s \ge \tau + 1$. -/
theorem norm_paramError_sq_le_of_delay_one {n m n' : ℕ} {θ : PlantParams n m}
    {ref : RefModelParams n' 1} (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + 1)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + 1))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + 1))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    (hθ : predictorParam θ ref ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {τ t : ℤ} (hτ : t₀ ≤ τ) (ht : τ ≤ t)
    (hplant : ∀ j ∈ Finset.Ico τ t, SatisfiesPlant 1 θ y u w (j + 1)) :
    ‖paramError θ ref θHat t‖ ^ 2 ≤
      ‖paramError θ ref θHat τ‖ ^ 2 +
        ∑ j ∈ Finset.Ico τ t,
          deadzoneSwitch S δ ref y u θHat j *
            (-(1 / 2 : ℝ) *
                (predictionError ref y u θHat (j + 1) ^ 2 /
                  ‖regressorVec n m 1 y u j‖ ^ 2) +
              2 *
                (filteredDisturbance θ ref w j ^ 2 /
                  ‖regressorVec n m 1 y u j‖ ^ 2)) := by
  have hmain := norm_paramError_sq_le (le_refl 1) hn' hSne hScl hScv hθ hest hτ ht
    fun j hj k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hplant j hj
  have hcongr : ∑ j ∈ Finset.Ico τ t,
      deadzoneSwitch S δ ref y u θHat j *
        (-(1 / 2 : ℝ) *
            (predictionError ref y u θHat (j + 1) ^ 2 /
              ‖regressorVec n m 1 y u (j - (1 : ℕ) + 1)‖ ^ 2) +
          2 *
            (filteredDisturbance θ ref w (j - (1 : ℕ) + 1) ^ 2 /
              ‖regressorVec n m 1 y u (j - (1 : ℕ) + 1)‖ ^ 2)) =
      ∑ j ∈ Finset.Ico τ t,
        deadzoneSwitch S δ ref y u θHat j *
          (-(1 / 2 : ℝ) *
              (predictionError ref y u θHat (j + 1) ^ 2 /
                ‖regressorVec n m 1 y u j‖ ^ 2) +
            2 *
              (filteredDisturbance θ ref w j ^ 2 /
                ‖regressorVec n m 1 y u j‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : j - ((1 : ℕ) : ℤ) + 1 = j := by ring
    rw [hj_eq]
  rwa [hcongr] at hmain

/-- Cumulative squared update bound derived from `norm_paramError_sq_le` and
$\|\tilde{\theta}(\tau)\| \le 2\|\mathcal{S}\|$:
$\sum_{j=\tau}^{t-1} \|\nu(j)\|^2 \le 8\|\mathcal{S}\|^2 +
4 \sum_{j=\tau}^{t-1} \rho(j) \frac{\overline{w}(j-d+1)^2}{\|\phi(j-d+1)\|^2}$. -/
theorem sum_norm_estimatorUpdateVec_sq_le {n m d n' : ℕ} {θ : PlantParams n m}
    {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    (hSbdd : Bornology.IsBounded S) (hθ₀ : θ₀ ∈ S) (hθ : predictorParam θ ref ∈ S)
    (hest : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    {τ t : ℤ} (hτ : t₀ ≤ τ) (ht : τ ≤ t)
    (hplant : ∀ j ∈ Finset.Ico τ t, ∀ k < d, SatisfiesPlant d θ y u w (j + 1 - k)) :
    ∑ j ∈ Finset.Ico τ t, ‖estimatorUpdateVec S δ ref y u θHat j‖ ^ 2 ≤
      8 * (setNorm S) ^ 2 +
        4 * ∑ j ∈ Finset.Ico τ t,
          deadzoneSwitch S δ ref y u θHat j *
            (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) := by
  have htele := norm_paramError_sq_le hd hn' hSne hScl hScv hθ hest hτ ht hplant
  have hHat_τ : θHat τ ∈ S := thetaHat_mem_of_satisfiesEstimator hSne hScl hScv hθ₀ hest hτ
  have hparam_τ : ‖paramError θ ref θHat τ‖ ≤ 2 * setNorm S :=
    norm_paramError_le_two_mul_setNorm hSbdd hθ hHat_τ
  have hparam_τ_sq : ‖paramError θ ref θHat τ‖ ^ 2 ≤ 4 * (setNorm S) ^ 2 := by
    have hnonneg : 0 ≤ ‖paramError θ ref θHat τ‖ := norm_nonneg _
    nlinarith
  have hnonneg_t : 0 ≤ ‖paramError θ ref θHat t‖ ^ 2 := sq_nonneg _
  have hsplit : ∑ j ∈ Finset.Ico τ t,
      deadzoneSwitch S δ ref y u θHat j *
        (-(1 / 2 : ℝ) *
            (predictionError ref y u θHat (j + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) +
          2 *
            (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2)) =
      -(1 / 2 : ℝ) *
          (∑ j ∈ Finset.Ico τ t, ‖estimatorUpdateVec S δ ref y u θHat j‖ ^ 2) +
        2 * ∑ j ∈ Finset.Ico τ t,
          deadzoneSwitch S δ ref y u θHat j *
            (filteredDisturbance θ ref w (j - d + 1) ^ 2 /
              ‖regressorVec n m d y u (j - d + 1)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_estimatorUpdateVec_sq]
    ring
  rw [hsplit] at htele
  linarith

/-! ### Concrete $d = 2$ Counterexample Without Pre-Initial Plant Compatibility -/

/-- Concrete counterexample for $d = 2$ (`n = 1, m = 0, d = 2, n' = 1`) showing that if the initial
condition vector $x_0 \in \mathbb{R}^{n+m+3d-2}$ is chosen independently of the plant equation at
pre-initial time $t = t_0$ (even though the plant equation holds for all post-initial times
$t > t_0$, every admissibility assumption on $\mathcal{S}_{ab}$ and $\mathcal{S}$ holds, $w = 0$,
and $\theta_0 = \theta^* \in \mathcal{S}$), the telescoping parameter-error inequality of
Proposition 1 fails at $\tau = t_0, t = t_0 + 1$. -/
theorem exists_prop1_counterexample_of_incompatible_init :
    ∃ (θ : PlantParams 1 0) (S_ab : Set (PlantParams 1 0)) (ref : RefModelParams 1 2)
      (S : Set (EuclideanSpace ℝ (Fin (1 + 0 + 2)))) (θ₀ : EuclideanSpace ℝ (Fin (1 + 0 + 2)))
      (y u w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (1 + 0 + 2))),
      IsAdmissiblePlantSet S_ab ∧ θ ∈ S_ab ∧
      IsAdmissiblePredictorSet (by decide : 1 ≤ 2) (predictorParamSet S_ab ref) S ∧
      S.Nonempty ∧ θ₀ ∈ S ∧ IsBoundedSeq w ∧
      (∀ t > (0 : ℤ), SatisfiesPlant 2 θ y u w t) ∧
      SatisfiesEstimator S ⊤ ref 0 θ₀ y u θHat ∧
      ¬(‖paramError θ ref θHat 1‖ ^ 2 ≤
        ‖paramError θ ref θHat 0‖ ^ 2 +
          ∑ j ∈ Finset.Ico (0 : ℤ) 1,
            deadzoneSwitch (n := 1) (m := 0) S ⊤ ref y u θHat j *
              (-(1 / 2 : ℝ) *
                  (predictionError (n := 1) (m := 0) ref y u θHat (j + 1) ^ 2 /
                    ‖regressorVec 1 0 2 y u (j - (2 : ℕ) + 1)‖ ^ 2) +
                2 *
                  (filteredDisturbance θ ref w (j - (2 : ℕ) + 1) ^ 2 /
                    ‖regressorVec 1 0 2 y u (j - (2 : ℕ) + 1)‖ ^ 2))) := by
  let θ : PlantParams 1 0 := { a := fun _ ↦ -1, b := fun _ ↦ 1 }
  let S_ab : Set (PlantParams 1 0) := {θ}
  let ref : RefModelParams 1 2 := dStepAheadRefModel 1 2
  let θStar : EuclideanSpace ℝ (Fin (1 + 0 + 2)) := predictorParam θ ref
  let S : Set (EuclideanSpace ℝ (Fin (1 + 0 + 2))) := Metric.closedBall θStar (1 / 2 : ℝ)
  let y : ℤ → ℝ := fun t ↦ if t = -1 then 1 else 0
  let u : ℤ → ℝ := fun _ ↦ 0
  let w : ℤ → ℝ := fun _ ↦ 0
  let θHat : ℤ → EuclideanSpace ℝ (Fin (1 + 0 + 2)) := estimatorTraj S ⊤ ref 0 θStar y u
  have hb0 : θ.b0 = 1 := by rfl
  have hpolyB : plantPolyB θ = 1 := by
    change ∑ i ∈ Finset.range (0 + 1), C (θ.bCoeff i) * X ^ (0 - i) = 1
    simp [hb0]
  have hS_ab : IsAdmissiblePlantSet S_ab := by
    refine ⟨isCompact_singleton, singleton_nonempty θ, ?_, ?_⟩
    · rintro _ rfl
      refine ⟨by simp [hb0], ?_⟩
      intro z hz
      rw [hpolyB, map_one] at hz
      exact False.elim (one_ne_zero hz)
    · rintro _ rfl _ rfl
      simp [hb0]
  have hSne : S.Nonempty := Metric.nonempty_closedBall.mpr (by norm_num)
  have hθStar_mem : θStar ∈ S := Metric.mem_closedBall_self (by norm_num)
  have hS_pred : IsAdmissiblePredictorSet (by decide : 1 ≤ 2) (predictorParamSet S_ab ref) S := by
    refine ⟨isCompact_closedBall θStar (1 / 2), convex_closedBall θStar (1 / 2), ?_, ?_⟩
    · rintro v ⟨_, rfl, rfl⟩
      exact hθStar_mem
    · intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have hcoord := (abs_ofLp_le_norm (v - θStar) ⟨1, by decide⟩).trans hv
      have hθStar_1 : θStar.ofLp ⟨1, by decide⟩ = 1 := by
        change beta0Coord (by decide : 1 ≤ 2) (predictorParam θ ref) = 1
        rw [beta0Coord_predictorParam]
        exact hb0
      have hdiff : (v - θStar).ofLp ⟨1, by decide⟩ = v.ofLp ⟨1, by decide⟩ - 1 := by
        change v.ofLp ⟨1, by decide⟩ - θStar.ofLp ⟨1, by decide⟩ = _
        rw [hθStar_1]
      rw [hdiff, abs_le] at hcoord
      change v.ofLp ⟨1, by decide⟩ ≠ 0
      linarith
  have hplant : ∀ t > (0 : ℤ), SatisfiesPlant 2 θ y u w t := by
    intro t ht
    rw [satisfiesPlant_iff_solve_y]
    have ht_ne : t ≠ -1 := by omega
    have ht1_ne : t - 1 ≠ -1 := by omega
    simp [y, u, w, ht_ne, ht1_ne]
  have hest : SatisfiesEstimator S ⊤ ref 0 θStar y u θHat :=
    satisfiesEstimator_estimatorTraj S ⊤ ref 0 θStar y u
  have hθHat0 : θHat 0 = θStar := hest.1
  have hparam0 : ‖paramError θ ref θHat 0‖ ^ 2 = 0 := by
    simp [paramError, hθHat0, θStar]
  have hφ_eq : regressorVec 1 0 2 y u (-1) = stdBasisVec 3 0 := by
    ext idx
    fin_cases idx <;> simp [regressorVec_apply, stdBasisVec_apply, y, u]
  have hφ_ne : regressorVec 1 0 2 y u (-1) ≠ 0 := by
    intro hzero
    have hnorm := congr_arg norm hzero
    rw [hφ_eq, norm_stdBasisVec, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have hφ_norm : ‖regressorVec 1 0 2 y u (-1)‖ = 1 := by
    rw [hφ_eq, norm_stdBasisVec]
  have hα0 : alphaCoeff θ ref 0 = 1 := by
    have ha1 : θ.a 0 = -1 := rfl
    have hl0 : ref.l 0 = 0 := rfl
    have hf1 : divCoeffF θ ref 1 = 1 := by
      rw [divCoeffF_succ]
      simp [hl0, ha1]
    change ref.lCoeff (2 + 0) - ∑ k ∈ Finset.range 2, divCoeffF θ ref k * θ.aCoeff (2 + 0 - k) = 1
    simp [Finset.sum_range_succ, ha1, hf1]
  have hinner0 : ⟪regressorVec 1 0 2 y u (-1), θHat 0⟫ = 1 := by
    rw [hφ_eq, hθHat0, inner_stdBasisVec_left]
    simp [θStar, predictorParam_apply, hα0]
  have hyBar1 : weightedOutput ref y 1 = 0 := by
    rw [weightedOutput_dStepAheadRefModel]
    simp [y]
  have he1 : predictionError (n := 1) (m := 0) ref y u θHat 1 = -1 := by
    have hpred := predictionError_add_one (n := 1) (m := 0) ref y u θHat 0
    have hshift : (0 : ℤ) - (2 : ℕ) + 1 = -1 := by ring
    rw [zero_add, hshift] at hpred
    rw [hpred, hyBar1, hinner0, zero_sub]
  have hρ0 : deadzoneSwitch (n := 1) (m := 0) S ⊤ ref y u θHat 0 = 1 := by
    unfold deadzoneSwitch
    have hshift : (0 : ℤ) - (2 : ℕ) + 1 = -1 := by ring
    rw [hshift, deadzoneVal_top]
    simp [hφ_ne]
  have hwBar : filteredDisturbance θ ref w (-1) = 0 := filteredDisturbance_zero θ ref (-1)
  refine ⟨θ, S_ab, ref, S, θStar, y, u, w, θHat, hS_ab, mem_singleton θ, hS_pred, hSne,
    hθStar_mem, isBoundedSeq_zero, hplant, hest, ?_⟩
  have hIco : Finset.Ico (0 : ℤ) 1 = {0} := rfl
  rw [hIco, Finset.sum_singleton]
  have hshift : (0 : ℤ) - (2 : ℕ) + 1 = -1 := by ring
  rw [hshift, zero_add, hparam0, hρ0, he1, hφ_norm, hwBar]
  have hnonneg : 0 ≤ ‖paramError θ ref θHat 1‖ ^ 2 := sq_nonneg _
  linarith

/-! ### Part 3: Subsection II.C Certainty-Equivalence Control Law and Error Identities -/

/-- The $i$-th output-weight coordinate $\hat{\alpha}_i$ ($0 \le i < n$) of a predictor parameter
estimate $v \in \mathbb{R}^{n+m+d}$ (extended by $0$ for $i \ge n$). -/
@[expose] def alphaCoord {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) (i : ℕ) : ℝ :=
  if h : i < n then v.ofLp ⟨i, by omega⟩ else 0

/-- The $i$-th input-weight coordinate $\hat{\beta}_i$ ($0 \le i < m + d$) of a predictor parameter
estimate $v \in \mathbb{R}^{n+m+d}$ (extended by $0$ for $i \ge m + d$). -/
@[expose] def betaCoord {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) (i : ℕ) : ℝ :=
  if h : i < m + d then v.ofLp ⟨n + i, by omega⟩ else 0

@[simp]
theorem alphaCoord_of_lt {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) {i : ℕ}
    (hi : i < n) : alphaCoord v i = v.ofLp ⟨i, by omega⟩ := by
  simp [alphaCoord, hi]

@[simp]
theorem betaCoord_of_lt {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) {i : ℕ}
    (hi : i < m + d) : betaCoord v i = v.ofLp ⟨n + i, by omega⟩ := by
  simp [betaCoord, hi]

@[simp]
theorem betaCoord_zero {n m d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (n + m + d))) :
    betaCoord v 0 = beta0Coord hd v := by
  have h0 : 0 < m + d := by omega
  simp [betaCoord, h0, beta0Coord_apply]

/-- The $i$-th output coordinate of `predictorParam θ ref` is `alphaCoeff θ ref i`. -/
theorem alphaCoord_predictorParam {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    {i : ℕ} (hi : i < n) :
    alphaCoord (predictorParam θ ref) i = alphaCoeff θ ref i := by
  simp [alphaCoord, hi]

/-- The $i$-th input coordinate of `predictorParam θ ref` is `betaCoeff θ ref i`. -/
theorem betaCoord_predictorParam {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    {i : ℕ} (hi : i < m + d) :
    betaCoord (predictorParam θ ref) i = betaCoeff θ ref i := by
  have hnot : ¬(n + i < n) := by omega
  simp [betaCoord, hi, hnot]

/-- Expansion of the inner product $\langle \phi(t), v \rangle = \phi(t)^\top v$ into output and
input coordinate sums using `alphaCoord` and `betaCoord`. -/
theorem inner_regressorVec_eq_sum {n m d : ℕ} (y u : ℤ → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    ⟪regressorVec n m d y u t, v⟫ =
      (∑ i ∈ Finset.range n, alphaCoord v i * y (t - i)) +
        (∑ i ∈ Finset.range (m + d), betaCoord v i * u (t - i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, regressorVec_apply]
  have htot : ∑ idx : Fin (n + m + d),
      v.ofLp idx * (if idx.1 < n then y (t - idx.1) else u (t - (idx.1 - n : ℕ))) =
      ∑ k ∈ Finset.range (n + m + d),
        (if k < n then alphaCoord v k else betaCoord v (k - n)) *
          (if k < n then y (t - k) else u (t - (k - n : ℕ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h : idx.1 < n
    · simp [h, alphaCoord]
    · have hlt : idx.1 - n < m + d := by omega
      have hadd : n + (idx.1 - n) = idx.1 := by omega
      simp [h, betaCoord, hlt, hadd]
  rw [htot, show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    simp [hi_lt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬(n + i < n) := by omega
    simp [hnot]

/-- Expansion of the inner product $\langle \phi(t), v \rangle = \phi(t)^\top v$ separating the
output terms, the leading input term $\hat{\beta}_0 u(t)$, and the delayed input terms. -/
theorem inner_regressorVec_eq {n m d : ℕ} (hd : 1 ≤ d) (y u : ℤ → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    ⟪regressorVec n m d y u t, v⟫ =
      (∑ i ∈ Finset.range n, alphaCoord v i * y (t - i)) +
        beta0Coord hd v * u t +
        (∑ i ∈ Finset.Ico 1 (m + d), betaCoord v i * u (t - i)) := by
  rw [inner_regressorVec_eq_sum]
  have hpos : 1 ≤ m + d := by omega
  have hsplit : ∑ i ∈ Finset.range (m + d), betaCoord v i * u (t - i) =
      beta0Coord hd v * u t +
        ∑ i ∈ Finset.Ico 1 (m + d), betaCoord v i * u (t - i) := by
    rw [Finset.sum_range_eq_add_Ico _ hpos]
    simp [betaCoord_zero hd]
  rw [hsplit, add_assoc]

/-- The certainty-equivalence Model Reference Adaptive Control (MRAC) law:
$u(t) = \frac{1}{\hat{\beta}_0(t)}\left[-\sum_{i=0}^{n-1}\hat{\alpha}_i(t)y(t-i) -
\sum_{i=1}^{m+d-1}\hat{\beta}_i(t)u(t-i) + \sum_{i=0}^{n'-d} h_i r(t-i)\right]$. -/
@[expose] noncomputable def mracControlLaw {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d)
    (y u r : ℤ → ℝ) (θHat_t : EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) : ℝ :=
  (1 / beta0Coord hd θHat_t) *
    (-(∑ i ∈ Finset.range n, alphaCoord θHat_t i * y (t - i)) -
      (∑ i ∈ Finset.Ico 1 (m + d), betaCoord θHat_t i * u (t - i)) +
      (∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t - i)))

/-- **Certainty-Equivalence Control Identity**: when $\hat{\beta}_0(t) \ne 0$, the reference model
holds at time $t + d$, and $u(t)$ is given by `mracControlLaw`, the certainty-equivalence relation
$\overline{y}^*(t + d) = \phi(t)^\top \hat{\theta}(t)$ holds. -/
theorem inner_regressorVec_eq_weightedOutput_yStar_of_mracControlLaw {n m d n' : ℕ}
    (hd : 1 ≤ d) {ref : RefModelParams n' d} {y yStar u r : ℤ → ℝ}
    {θHat_t : EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hβ0 : beta0Coord hd θHat_t ≠ 0)
    (href : SatisfiesRefModel ref yStar r (t + d))
    (hctrl : u t = mracControlLaw hd ref y u r θHat_t t) :
    weightedOutput ref yStar (t + d) = ⟪regressorVec n m d y u t, θHat_t⟫ := by
  rw [inner_regressorVec_eq hd y u θHat_t t, hctrl, mracControlLaw,
    ← mul_assoc, mul_one_div_cancel hβ0, one_mul]
  have href_eq := (satisfiesRefModel_iff ref yStar r (t + d)).mp href
  have hr_shift : ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t + d - d - i) =
      ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ring
  rw [hr_shift] at href_eq
  linarith

/-- Closed-loop adaptive control system predicate combining the plant difference equation,
reference model, deadzone-projected parameter estimator, and certainty-equivalence MRAC control
law. -/
@[expose] def SatisfiesClosedLoop {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (S : Set (EuclideanSpace ℝ (Fin (n + m + d))))
    (δ : WithTop ℝ) (t₀ : ℤ) (θ₀ : EuclideanSpace ℝ (Fin (n + m + d)))
    (y yStar u r w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) : Prop :=
  (∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s) ∧
    (∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s) ∧
    SatisfiesEstimator S δ ref t₀ θ₀ y u θHat ∧
    (∀ t ≥ t₀, u t = mracControlLaw hd ref y u r (θHat t) t)

/-- Extraction of the plant difference equation from `SatisfiesClosedLoop`. -/
theorem SatisfiesClosedLoop.plant {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat) :
    ∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s :=
  hcl.1

/-- Extraction of the reference model difference equation from `SatisfiesClosedLoop`. -/
theorem SatisfiesClosedLoop.refModel {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat) :
    ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s :=
  hcl.2.1

/-- Extraction of the deadzone-projected parameter estimator from `SatisfiesClosedLoop`. -/
theorem SatisfiesClosedLoop.estimator {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat) :
    SatisfiesEstimator S δ ref t₀ θ₀ y u θHat :=
  hcl.2.2.1

/-- Extraction of the certainty-equivalence MRAC control law from `SatisfiesClosedLoop`. -/
theorem SatisfiesClosedLoop.control {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat) :
    ∀ t ≥ t₀, u t = mracControlLaw hd ref y u r (θHat t) t :=
  hcl.2.2.2

/-- **Auxiliary Tracking Error Representation**: when the shifted predictor equation, reference
model, and certainty-equivalence control law hold at time $t$ (corresponding to $t \ge t_0 + d$),
$\overline{\varepsilon}(t) = -\phi(t - d)^\top \tilde{\theta}(t - d) + \overline{w}(t - d)$. -/
theorem auxTrackingError_eq_neg_inner_paramError_add {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n)
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t - k))
    (href : SatisfiesRefModel ref yStar r t)
    (hβ0 : beta0Coord hd (θHat (t - d)) ≠ 0)
    (hctrl : u (t - d) = mracControlLaw hd ref y u r (θHat (t - d)) (t - d)) :
    auxTrackingError ref y yStar t =
      -⟪regressorVec n m d y u (t - d), paramError θ ref θHat (t - d)⟫ +
        filteredDisturbance θ ref w (t - d) := by
  have hy : weightedOutput ref y t =
      ⟪regressorVec n m d y u (t - d), predictorParam θ ref⟫ +
        filteredDisturbance θ ref w (t - d) := by
    have hshift := weightedOutput_add_delay_eq_inner_regressorVec θ ref hd hn' (t := t - d)
      fun k hk ↦ by
        have heq : t - (d : ℤ) + (d : ℤ) - (k : ℤ) = t - (k : ℤ) := by ring
        rw [heq]
        exact hplant k hk
    have harg : t - (d : ℤ) + (d : ℤ) = t := by ring
    rwa [harg] at hshift
  have hyStar : weightedOutput ref yStar t =
      ⟪regressorVec n m d y u (t - d), θHat (t - d)⟫ := by
    have harg : t - (d : ℤ) + (d : ℤ) = t := by ring
    have href' : SatisfiesRefModel ref yStar r (t - d + d) := by rwa [harg]
    have hce := inner_regressorVec_eq_weightedOutput_yStar_of_mracControlLaw hd hβ0 href' hctrl
    rwa [harg] at hce
  rw [auxTrackingError_def, hy, hyStar, paramError, inner_sub_right]
  ring

/-- **Prediction Error Representation**: when the shifted predictor equation holds at time $t$
(corresponding to $t \ge t_0 + 1$),
$e(t) = -\phi(t - d)^\top \tilde{\theta}(t - 1) + \overline{w}(t - d)$. -/
theorem predictionError_eq_neg_inner_paramError_add {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (hd : 1 ≤ d) (hn' : n' ≤ n)
    {y u w : ℤ → ℝ} (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) {t : ℤ}
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t - k)) :
    predictionError ref y u θHat t =
      -⟪regressorVec n m d y u (t - d), paramError θ ref θHat (t - 1)⟫ +
        filteredDisturbance θ ref w (t - d) := by
  have hstep := predictionError_add_one_eq_neg_inner_paramError_add θ ref hd hn' θHat (t := t - 1)
    fun k hk ↦ by
      have heq : t - 1 + 1 - (k : ℤ) = t - (k : ℤ) := by ring
      rw [heq]
      exact hplant k hk
  have h1 : t - 1 + 1 = t := by ring
  have h2 : t - 1 - (d : ℤ) + 1 = t - (d : ℤ) := by ring
  rwa [h1, h2] at hstep

/-- **Auxiliary-to-Prediction Error Relation**: when the reference model and certainty-equivalence
control law hold at time $t$ (corresponding to $t \ge t_0 + d$),
$\overline{\varepsilon}(t) = e(t) +
\phi(t - d)^\top [\hat{\theta}(t - 1) - \hat{\theta}(t - d)]$. -/
theorem auxTrackingError_eq_predictionError_add_inner_sub {n m d n' : ℕ}
    (ref : RefModelParams n' d) (hd : 1 ≤ d)
    {y yStar u r : ℤ → ℝ} (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) {t : ℤ}
    (href : SatisfiesRefModel ref yStar r t)
    (hβ0 : beta0Coord hd (θHat (t - d)) ≠ 0)
    (hctrl : u (t - d) = mracControlLaw hd ref y u r (θHat (t - d)) (t - d)) :
    auxTrackingError ref y yStar t =
      predictionError ref y u θHat t +
        ⟪regressorVec n m d y u (t - d), θHat (t - 1) - θHat (t - d)⟫ := by
  have hyStar : weightedOutput ref yStar t =
      ⟪regressorVec n m d y u (t - d), θHat (t - d)⟫ := by
    have harg : t - (d : ℤ) + (d : ℤ) = t := by ring
    have href' : SatisfiesRefModel ref yStar r (t - d + d) := by rwa [harg]
    have hce := inner_regressorVec_eq_weightedOutput_yStar_of_mracControlLaw hd hβ0 href' hctrl
    rwa [harg] at hce
  unfold predictionError
  rw [auxTrackingError_def, hyStar, inner_sub_right]
  ring

/-- Closed-loop auxiliary tracking error identity for `SatisfiesClosedLoop` at $t \ge t_0 + d$. -/
theorem SatisfiesClosedLoop.auxTrackingError_eq_neg_inner_paramError_add {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hn' : n' ≤ n) (hS : IsAdmissiblePredictorSet hd S_αβ S) (hθ₀ : θ₀ ∈ S)
    {t : ℤ} (ht : t₀ + d ≤ t) :
    auxTrackingError ref y yStar t =
      -⟪regressorVec n m d y u (t - d), paramError θ ref θHat (t - d)⟫ +
        filteredDisturbance θ ref w (t - d) := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : θHat (t - d) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator (by omega)
  exact Papers.arxiv_2109_10611.auxTrackingError_eq_neg_inner_paramError_add θ ref hd hn'
    (fun k hk ↦ hcl.plant (t - k) (by omega))
    (hcl.refModel t ht)
    (hS_β0 (θHat (t - d)) hmem)
    (hcl.control (t - d) (by omega))

/-- Closed-loop prediction error identity for `SatisfiesClosedLoop` at $t \ge t_0 + 1$. -/
theorem SatisfiesClosedLoop.predictionError_eq_neg_inner_paramError_add {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hn' : n' ≤ n) {t : ℤ} (ht : t₀ + 1 ≤ t) :
    predictionError ref y u θHat t =
      -⟪regressorVec n m d y u (t - d), paramError θ ref θHat (t - 1)⟫ +
        filteredDisturbance θ ref w (t - d) :=
  Papers.arxiv_2109_10611.predictionError_eq_neg_inner_paramError_add θ ref hd hn' θHat
    fun k hk ↦ hcl.plant (t - k) (by omega)

/-- Closed-loop auxiliary-to-prediction error relation for `SatisfiesClosedLoop` at
$t \ge t_0 + d$. -/
theorem SatisfiesClosedLoop.auxTrackingError_eq_predictionError_add_inner_sub {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) (hθ₀ : θ₀ ∈ S)
    {t : ℤ} (ht : t₀ + d ≤ t) :
    auxTrackingError ref y yStar t =
      predictionError ref y u θHat t +
        ⟪regressorVec n m d y u (t - d), θHat (t - 1) - θHat (t - d)⟫ := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : θHat (t - d) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator (by omega)
  exact Papers.arxiv_2109_10611.auxTrackingError_eq_predictionError_add_inner_sub ref hd θHat
    (hcl.refModel t ht)
    (hS_β0 (θHat (t - d)) hmem)
    (hcl.control (t - d) (by omega))

/-! ### Deadzone Switch Characterization under Small or Zero Disturbance -/

/-- When $\delta = \delta_0 < \infty$, $\theta^*, \hat{\theta}(t) \in \mathcal{S}$, and the
filtered disturbance satisfies $|\overline{w}(t - d + 1)| < \delta_0 \|\phi(t - d + 1)\|$ (which
implies $\phi(t - d + 1) \ne 0$), the deadzone switch is active ($\rho(t) = 1$). -/
theorem deadzoneSwitch_coe_eq_one_of_abs_filteredDisturbance_lt {n m d n' : ℕ}
    {θ : PlantParams n m} {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ₀ : ℝ}
    {y u w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hSbdd : Bornology.IsBounded S) (hθ : predictorParam θ ref ∈ S) (hHat : θHat t ∈ S)
    (hplant : ∀ k < d, SatisfiesPlant d θ y u w (t + 1 - k))
    (hw : |filteredDisturbance θ ref w (t - d + 1)| <
      δ₀ * ‖regressorVec n m d y u (t - d + 1)‖) :
    deadzoneSwitch S (δ₀ : WithTop ℝ) ref y u θHat t = 1 := by
  set φ := regressorVec n m d y u (t - d + 1)
  set wBar := filteredDisturbance θ ref w (t - d + 1)
  have he := predictionError_add_one_eq_neg_inner_paramError_add θ ref hd hn' θHat hplant
  have hparam : ‖paramError θ ref θHat t‖ ≤ 2 * setNorm S :=
    norm_paramError_le_two_mul_setNorm hSbdd hθ hHat
  have hcs : |⟪φ, paramError θ ref θHat t⟫| ≤ (2 * setNorm S) * ‖φ‖ := by
    calc |⟪φ, paramError θ ref θHat t⟫|
        ≤ ‖φ‖ * ‖paramError θ ref θHat t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖φ‖ * (2 * setNorm S) := mul_le_mul_of_nonneg_left hparam (norm_nonneg φ)
      _ = (2 * setNorm S) * ‖φ‖ := by ring
  have he_lt : |predictionError ref y u θHat (t + 1)| < (2 * setNorm S + δ₀) * ‖φ‖ := by
    rw [he]
    calc |-⟪φ, paramError θ ref θHat t⟫ + wBar|
        ≤ |-⟪φ, paramError θ ref θHat t⟫| + |wBar| := abs_add_le _ _
      _ = |⟪φ, paramError θ ref θHat t⟫| + |wBar| := by rw [abs_neg]
      _ < (2 * setNorm S) * ‖φ‖ + δ₀ * ‖φ‖ := add_lt_add_of_le_of_lt hcs hw
      _ = (2 * setNorm S + δ₀) * ‖φ‖ := by ring
  unfold deadzoneSwitch
  rw [deadzoneVal_coe]
  simp only [φ] at he_lt
  simp only [he_lt, ↓reduceIte]

/-- **Noise-free deadzone switch characterization**: when $w = 0$, $\delta \in (0, \infty]$ is a
valid deadzone threshold, and $\theta^*, \hat{\theta}(t) \in \mathcal{S}$, the deadzone switch
satisfies $\rho(t) = 1 \iff \phi(t - d + 1) \ne 0$. -/
theorem deadzoneSwitch_eq_one_iff_regressorVec_ne_zero_of_zero_noise {n m d n' : ℕ}
    {θ : PlantParams n m} {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hδ : IsValidDeadzone δ) (hSbdd : Bornology.IsBounded S)
    (hθ : predictorParam θ ref ∈ S) (hHat : θHat t ∈ S)
    (hplant : ∀ k < d, SatisfiesPlant d θ y u (fun _ ↦ 0) (t + 1 - k)) :
    deadzoneSwitch S δ ref y u θHat t = 1 ↔ regressorVec n m d y u (t - d + 1) ≠ 0 := by
  refine ⟨fun h1 ↦ ne_zero_of_deadzoneVal_ne_zero (by rw [← deadzoneSwitch, h1]; exact one_ne_zero),
    fun hφ ↦ ?_⟩
  cases δ with
  | top =>
    unfold deadzoneSwitch
    rw [deadzoneVal_top]
    simp only [hφ, ↓reduceIte]
  | coe δ₀ =>
    have hδ₀ : 0 < δ₀ := isValidDeadzone_coe.mp hδ
    have hnorm : 0 < ‖regressorVec n m d y u (t - d + 1)‖ := norm_pos_iff.mpr hφ
    refine deadzoneSwitch_coe_eq_one_of_abs_filteredDisturbance_lt hd hn' hSbdd hθ hHat hplant ?_
    rw [filteredDisturbance_zero, abs_zero]
    exact mul_pos hδ₀ hnorm

/-- In the noise-free case ($w = 0$), the deadzone switch vanishes if and only if
$\phi(t - d + 1) = 0$. -/
theorem deadzoneSwitch_eq_zero_iff_regressorVec_eq_zero_of_zero_noise {n m d n' : ℕ}
    {θ : PlantParams n m} {ref : RefModelParams n' d} (hd : 1 ≤ d) (hn' : n' ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {y u : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hδ : IsValidDeadzone δ) (hSbdd : Bornology.IsBounded S)
    (hθ : predictorParam θ ref ∈ S) (hHat : θHat t ∈ S)
    (hplant : ∀ k < d, SatisfiesPlant d θ y u (fun _ ↦ 0) (t + 1 - k)) :
    deadzoneSwitch S δ ref y u θHat t = 0 ↔ regressorVec n m d y u (t - d + 1) = 0 := by
  have hiff :=
    deadzoneSwitch_eq_one_iff_regressorVec_ne_zero_of_zero_noise hd hn' hδ hSbdd hθ hHat hplant
  rcases deadzoneSwitch_eq_zero_or_one S δ ref y u θHat t with h0 | h1
  · simp only [h0, true_iff]
    by_contra hne
    have := hiff.mpr hne
    linarith
  · simp only [h1, one_ne_zero, false_iff]
    exact hiff.mp h1

end Papers.arxiv_2109_10611
