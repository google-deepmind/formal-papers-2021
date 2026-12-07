module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
"Constrained Covariance Steering Based Tube-MPPI",
arXiv:2110.07744 (v2), https://arxiv.org/abs/2110.07744.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Probability.Cdf.QuantileConvergence
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Supporting Hyperplanes, Gaussian Half-Space Chance Constraints, and Horizon Failure Asymptotics

This module formalizes the geometric half-space generation procedure, the exact deterministic
second-order cone reformulation of multivariate Gaussian half-space chance constraints, and the
probabilistic obstacle-avoidance and horizon-unboundedness properties from Sections V-B, V-C, V-D,
and VI of Balci, Bakolas, Vlahov, and Theodorou (`arXiv:2110.07744v2`):

1. **Supporting hyperplane and safe half-space generation (`EuclideanSpace ℝ ι`)**:
   - Outward unit normal `halfSpaceNormal`, radial obstacle boundary projection
     `obstacleBoundaryProj`, scalar hyperplane offset `halfSpaceOffset`, affine supporting
     hyperplane `supportingHyperplane`, closed and open safe half-spaces `safeClosedHalfSpace`
     and `safeOpenHalfSpace`, and the indexed constraint-parameter family
     `halfSpaceConstraintParams`.
   - Unit-norm, boundary-projection, offset-projection, and shifted inner-product identities for
     `pRef ≠ s`, full closed-ball inclusion in the nonpositive half-space (valid whether or not
     `pRef` lies outside the obstacle), strict open-half-space avoidance of the closed obstacle
     ball, closed-half-space avoidance of the open obstacle ball, and a concrete planar boundary
     tangency witness.
2. **Standard normal quantiles, matrix covariance factors, and chance-constraint equivalence**:
   - Nonnegativity and positivity of `stdNormalQuantile (1 - P)` for `P ∈ (0, 1 / 2]`, the standard
     Gaussian Chernoff upper-tail bound
     `(gaussianReal 0 1).real (Set.Ioi t) ≤ Real.exp (-t ^ 2 / 2)` for `0 ≤ t`, and the explicit
     numerical bound `stdNormalQuantile (1 - 1 / 100) < 4` at failure threshold `P = 0.01`.
   - Euclidean norm-square and square-root identities `‖Rᵀ.toEuclideanLin a‖ ^ 2 = ⟪a, Sp a⟫` for
     any rectangular covariance factor `R * Rᵀ = Sp`.
   - Exact equivalence between the multivariate Gaussian half-space chance constraint
     `1 - P ≤ ℙ(0 ≤ ⟪a, p⟫ - b)` and the deterministic margin inequality
     `stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ ⟪a, μp⟫ - b` for all positive
     semidefinite `Sp` (including singular and zero-variance directions), together with its
     characterization via membership in `ProperCone.secondOrderCone (EuclideanSpace ℝ κ)`.
3. **Probabilistic obstacle avoidance and infinite-horizon failure asymptotics**:
   - Unconditional probability lower bound for avoiding the open obstacle ball, and closed-ball
     avoidance probability bound when the directional variance along the supporting normal is
     strictly positive (so the supporting hyperplane has measure zero).
   - Strict positivity of single-step half-space violation probability under positive directional
     Gaussian variance, and convergence `1 - (1 - δ) ^ T → 1` (together with its independent-event
     cumulative horizon failure corollary) as `T → ∞`.

## Main declarations

- `halfSpaceNormal`, `obstacleBoundaryProj`, `halfSpaceOffset`, `supportingHyperplane`,
  `safeClosedHalfSpace`, `safeOpenHalfSpace`, `halfSpaceConstraintParams`.
- `norm_halfSpaceNormal`, `dist_obstacleBoundaryProj_eq`, `obstacleBoundaryProj_mem_closedBall`,
  `halfSpaceOffset_eq_inner_proj`, `obstacleBoundaryProj_mem_supportingHyperplane`,
  `inner_halfSpaceNormal_sub_offset_eq`, `inner_halfSpaceNormal_sub_offset_self`,
  `inner_halfSpaceNormal_sub_offset_nonpos_of_mem_closedBall`,
  `notMem_closedBall_of_mem_safeOpenHalfSpace`, `notMem_ball_of_mem_safeClosedHalfSpace`,
  `exists_mem_safeClosedHalfSpace_and_mem_closedBall`.
- `stdNormalQuantile_one_sub_pos`, `stdNormalQuantile_one_sub_nonneg`,
  `measureReal_Ioi_gaussianReal_zero_one_le_exp`,
  `stdNormalQuantile_ninety_nine_hundredths_lt_four`, `norm_transpose_toEuclideanLin_sq`,
  `norm_transpose_toEuclideanLin_eq_sqrt`.
- `multivariateGaussian_halfSpace_chanceConstraint_iff`, `gaussian_halfSpace_chanceConstraint_iff`,
  `chanceConstraint_iff_mem_secondOrderCone`.
- `measureReal_safeClosedHalfSpace_le_compl_ball`,
  `measureReal_supportingHyperplane_eq_zero_of_pos_var`,
  `measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var`,
  `pos_measureReal_halfSpace_violation`, `tendsto_independent_horizon_failure_prob_one`,
  `measureReal_biUnion_range_eq_of_iIndepSet`, `tendsto_measureReal_biUnion_range_one_of_iIndepSet`.

## Source correspondence

- `main-algorithm.tex` (`arXiv:2110.07744v2`):
  - Section V-B (`\label{subsec:halfspacegen}`, `\eqref{eq:halfspace}`, lines 61–94):
    `halfSpaceNormal`, `obstacleBoundaryProj`, `halfSpaceOffset`, `supportingHyperplane`,
    `safeClosedHalfSpace`, `safeOpenHalfSpace`, `halfSpaceConstraintParams`, `norm_halfSpaceNormal`,
    `dist_obstacleBoundaryProj_eq`, `obstacleBoundaryProj_mem_closedBall`,
    `halfSpaceOffset_eq_inner_proj`, `obstacleBoundaryProj_mem_supportingHyperplane`,
    `inner_halfSpaceNormal_sub_offset_eq`, `inner_halfSpaceNormal_sub_offset_self`,
    `inner_halfSpaceNormal_sub_offset_nonpos_of_mem_closedBall`,
    `notMem_closedBall_of_mem_safeOpenHalfSpace`, `notMem_ball_of_mem_safeClosedHalfSpace`,
    `exists_mem_safeClosedHalfSpace_and_mem_closedBall`.
  - Section V-C (`\label{subsec:covsteer}`, `\eqref{prob2:constrsafe}`, `\eqref{prob3:constr1}`,
    Proposition 1 `\label{prop:chanceconstraint}`, lines 108–178):
    `stdNormalQuantile_one_sub_pos`, `stdNormalQuantile_one_sub_nonneg`,
    `measureReal_Ioi_gaussianReal_zero_one_le_exp`,
    `stdNormalQuantile_ninety_nine_hundredths_lt_four`, `norm_transpose_toEuclideanLin_sq`,
    `norm_transpose_toEuclideanLin_eq_sqrt`, `multivariateGaussian_halfSpace_chanceConstraint_iff`,
    `gaussian_halfSpace_chanceConstraint_iff`, `chanceConstraint_iff_mem_secondOrderCone`.
  - Section V-D (`\label{subsec:discussionAlgorithm}`, line 207):
    `measureReal_safeClosedHalfSpace_le_compl_ball`,
    `measureReal_supportingHyperplane_eq_zero_of_pos_var`,
    `measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var`.
- `experiments.tex` (`arXiv:2110.07744v2`):
  - Section VI (`\label{sec:Numerical Experiments}`, lines 30, 226, 236–239):
    `stdNormalQuantile_ninety_nine_hundredths_lt_four`, `pos_measureReal_halfSpace_violation`,
    `tendsto_independent_horizon_failure_prob_one`, `measureReal_biUnion_range_eq_of_iIndepSet`,
    `tendsto_measureReal_biUnion_range_one_of_iIndepSet`.

## Formalization Notes

- In Section V-B (`main-algorithm.tex:71` of `arXiv:2110.07744v2`), the prose writes
  $a_{\ell,j}^{\mathrm{T}} p_\ell - b_{\ell,j} \ge 0 \Rightarrow p_\ell \notin \mathcal{O}_j$,
  where `problem.tex:45` defines each obstacle as the closed Euclidean ball
  $\mathcal{O}_j := \{p \in \mathbb{R}^n \mid \|p - s_j\|_2 \le r_j\}$. Because the supporting
  hyperplane $\mathcal{H}_{\ell,j}$ is tangent to $\mathcal{O}_j$ at the boundary projection point
  $z_{\ell,j} = s_j + r_j a_{\ell,j}$, evaluating at $p = z_{\ell,j}$ yields
  $a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} = 0 \ge 0$ while $\|p - s_j\|_2 = r_j \le r_j$
  (`exists_mem_safeClosedHalfSpace_and_mem_closedBall`). Strengthening the half-space inequality to
  $> 0$ excludes the closed ball (`notMem_closedBall_of_mem_safeOpenHalfSpace`), the weak
  inequality $\ge 0$ excludes the open ball `Metric.ball s_j r_j`
  (`notMem_ball_of_mem_safeClosedHalfSpace`), and for any multivariate Gaussian position law with
  positive variance along $a_{\ell,j}$ the boundary hyperplane carries probability zero so
  $\mathbb{P}(p \notin \mathcal{O}_j) \ge \mathbb{P}(a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} \ge 0)$
  (`measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2110_07744

/-! ### Section V-B: Supporting hyperplane and safe half-space generation -/

section HalfSpaceGeometry

variable {ι : Type*} [Fintype ι]

/-- Outward unit normal vector `‖pRef - s‖⁻¹ • (pRef - s)` from obstacle center `s` toward
reference position `pRef`. -/
noncomputable def halfSpaceNormal (pRef s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ‖pRef - s‖⁻¹ • (pRef - s)

/-- Unfolding identity for `halfSpaceNormal`. -/
theorem halfSpaceNormal_def (pRef s : EuclideanSpace ℝ ι) :
    halfSpaceNormal pRef s = ‖pRef - s‖⁻¹ • (pRef - s) := rfl

@[simp, grind =]
theorem halfSpaceNormal_self (s : EuclideanSpace ℝ ι) :
    halfSpaceNormal s s = 0 := by
  simp [halfSpaceNormal_def]

/-- Radial projection `s + r • halfSpaceNormal pRef s` of a reference position `pRef` onto the
boundary sphere of radius `r` centered at `s`. -/
noncomputable def obstacleBoundaryProj (pRef s : EuclideanSpace ℝ ι) (r : ℝ) :
    EuclideanSpace ℝ ι :=
  s + r • halfSpaceNormal pRef s

/-- Unfolding identity for `obstacleBoundaryProj`. -/
theorem obstacleBoundaryProj_def (pRef s : EuclideanSpace ℝ ι) (r : ℝ) :
    obstacleBoundaryProj pRef s r = s + r • halfSpaceNormal pRef s := rfl

@[simp, grind =]
theorem obstacleBoundaryProj_zero_radius (pRef s : EuclideanSpace ℝ ι) :
    obstacleBoundaryProj pRef s 0 = s := by
  simp [obstacleBoundaryProj_def]

/-- Supporting hyperplane scalar offset `⟪pRef - s, s⟫ / ‖pRef - s‖ + r` associated with
reference position `pRef`, obstacle center `s`, and obstacle radius `r`. -/
noncomputable def halfSpaceOffset (pRef s : EuclideanSpace ℝ ι) (r : ℝ) : ℝ :=
  inner ℝ (pRef - s) s / ‖pRef - s‖ + r

/-- Unfolding identity for `halfSpaceOffset`. -/
theorem halfSpaceOffset_def (pRef s : EuclideanSpace ℝ ι) (r : ℝ) :
    halfSpaceOffset pRef s r = inner ℝ (pRef - s) s / ‖pRef - s‖ + r := rfl

@[simp, grind =]
theorem halfSpaceOffset_zero_center (pRef : EuclideanSpace ℝ ι) (r : ℝ) :
    halfSpaceOffset pRef 0 r = r := by
  simp [halfSpaceOffset_def]

/-- Affine hyperplane `{p | ⟪a, p⟫ - b = 0}` with normal vector `a` and scalar offset `b`. -/
def supportingHyperplane (a : EuclideanSpace ℝ ι) (b : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {p | inner ℝ a p - b = 0}

/-- Unfolding identity for `supportingHyperplane`. -/
theorem supportingHyperplane_def (a : EuclideanSpace ℝ ι) (b : ℝ) :
    supportingHyperplane a b = {p | inner ℝ a p - b = 0} := rfl

@[simp, grind =]
theorem mem_supportingHyperplane_iff {a p : EuclideanSpace ℝ ι} {b : ℝ} :
    p ∈ supportingHyperplane a b ↔ inner ℝ a p - b = 0 := Iff.rfl

/-- Closed safe half-space `{p | 0 ≤ ⟪a, p⟫ - b}` with inward normal `a` and scalar offset `b`. -/
def safeClosedHalfSpace (a : EuclideanSpace ℝ ι) (b : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {p | 0 ≤ inner ℝ a p - b}

/-- Unfolding identity for `safeClosedHalfSpace`. -/
theorem safeClosedHalfSpace_def (a : EuclideanSpace ℝ ι) (b : ℝ) :
    safeClosedHalfSpace a b = {p | 0 ≤ inner ℝ a p - b} := rfl

@[simp, grind =]
theorem mem_safeClosedHalfSpace_iff {a p : EuclideanSpace ℝ ι} {b : ℝ} :
    p ∈ safeClosedHalfSpace a b ↔ 0 ≤ inner ℝ a p - b := Iff.rfl

/-- Open safe half-space `{p | 0 < ⟪a, p⟫ - b}` with inward normal `a` and scalar offset `b`. -/
def safeOpenHalfSpace (a : EuclideanSpace ℝ ι) (b : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {p | 0 < inner ℝ a p - b}

/-- Unfolding identity for `safeOpenHalfSpace`. -/
theorem safeOpenHalfSpace_def (a : EuclideanSpace ℝ ι) (b : ℝ) :
    safeOpenHalfSpace a b = {p | 0 < inner ℝ a p - b} := rfl

@[simp, grind =]
theorem mem_safeOpenHalfSpace_iff {a p : EuclideanSpace ℝ ι} {b : ℝ} :
    p ∈ safeOpenHalfSpace a b ↔ 0 < inner ℝ a p - b := Iff.rfl

/-- Family of half-space normal and offset pairs `(a_{ℓ,j}, b_{ℓ,j})` indexed by covariance-steering
step `ℓ : Fin (Tcs + 1)` and obstacle index `j : κ`. -/
noncomputable def halfSpaceConstraintParams {κ : Type*} (Tcs : ℕ)
    (pRef : ℕ → EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ)
    (ℓ : Fin (Tcs + 1)) (j : κ) : EuclideanSpace ℝ ι × ℝ :=
  (halfSpaceNormal (pRef ℓ) (s j), halfSpaceOffset (pRef ℓ) (s j) (r j))

/-- Unfolding identity for `halfSpaceConstraintParams`. -/
theorem halfSpaceConstraintParams_def {κ : Type*} (Tcs : ℕ)
    (pRef : ℕ → EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ) :
    halfSpaceConstraintParams Tcs pRef s r =
      fun (ℓ : Fin (Tcs + 1)) j ↦
        (halfSpaceNormal (pRef ℓ) (s j), halfSpaceOffset (pRef ℓ) (s j) (r j)) := rfl

@[simp, grind =]
theorem halfSpaceConstraintParams_apply {κ : Type*} (Tcs : ℕ)
    (pRef : ℕ → EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ)
    (ℓ : Fin (Tcs + 1)) (j : κ) :
    halfSpaceConstraintParams Tcs pRef s r ℓ j =
      (halfSpaceNormal (pRef ℓ) (s j), halfSpaceOffset (pRef ℓ) (s j) (r j)) := rfl

/-- When `pRef ≠ s`, `halfSpaceNormal pRef s` has unit Euclidean norm. -/
theorem norm_halfSpaceNormal {pRef s : EuclideanSpace ℝ ι} (hp : pRef ≠ s) :
    ‖halfSpaceNormal pRef s‖ = 1 := by
  have hpos : 0 < ‖pRef - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  rw [halfSpaceNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- When `pRef ≠ s` and `0 ≤ r`, the Euclidean distance from `obstacleBoundaryProj pRef s r` to `s`
equals `r`. -/
theorem dist_obstacleBoundaryProj_eq {pRef s : EuclideanSpace ℝ ι} {r : ℝ} (hp : pRef ≠ s)
    (hr : 0 ≤ r) :
    dist (obstacleBoundaryProj pRef s r) s = r := by
  rw [obstacleBoundaryProj_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_halfSpaceNormal hp, mul_one]

/-- When `pRef ≠ s` and `0 ≤ r`, `obstacleBoundaryProj pRef s r` belongs to `Metric.closedBall s r`.
-/
theorem obstacleBoundaryProj_mem_closedBall {pRef s : EuclideanSpace ℝ ι} {r : ℝ} (hp : pRef ≠ s)
    (hr : 0 ≤ r) :
    obstacleBoundaryProj pRef s r ∈ Metric.closedBall s r := by
  rw [Metric.mem_closedBall, dist_obstacleBoundaryProj_eq hp hr]

/-- When `pRef ≠ s`, `halfSpaceOffset pRef s r` equals the inner product of `halfSpaceNormal pRef s`
with the boundary projection `obstacleBoundaryProj pRef s r`. -/
theorem halfSpaceOffset_eq_inner_proj {pRef s : EuclideanSpace ℝ ι} (hp : pRef ≠ s) (r : ℝ) :
    halfSpaceOffset pRef s r =
      inner ℝ (halfSpaceNormal pRef s) (obstacleBoundaryProj pRef s r) := by
  rw [halfSpaceOffset_def, obstacleBoundaryProj_def, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_halfSpaceNormal hp, one_pow, mul_one, halfSpaceNormal_def,
    inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]

/-- When `pRef ≠ s`, the boundary projection `obstacleBoundaryProj pRef s r` lies on the supporting
hyperplane `supportingHyperplane (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)`. -/
theorem obstacleBoundaryProj_mem_supportingHyperplane {pRef s : EuclideanSpace ℝ ι} (hp : pRef ≠ s)
    (r : ℝ) :
    obstacleBoundaryProj pRef s r ∈
      supportingHyperplane (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r) := by
  rw [mem_supportingHyperplane_iff, halfSpaceOffset_eq_inner_proj hp r, sub_self]

/-- Centered representation of the signed supporting-hyperplane margin: for `pRef ≠ s`,
`⟪halfSpaceNormal pRef s, p⟫ - halfSpaceOffset pRef s r = ⟪halfSpaceNormal pRef s, p - s⟫ - r`. -/
theorem inner_halfSpaceNormal_sub_offset_eq {pRef s : EuclideanSpace ℝ ι} (hp : pRef ≠ s) (r : ℝ)
    (p : EuclideanSpace ℝ ι) :
    inner ℝ (halfSpaceNormal pRef s) p - halfSpaceOffset pRef s r =
      inner ℝ (halfSpaceNormal pRef s) (p - s) - r := by
  rw [halfSpaceOffset_eq_inner_proj hp r, obstacleBoundaryProj_def, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_halfSpaceNormal hp, one_pow, mul_one,
    inner_sub_right]
  ring

/-- Evaluating the signed supporting-hyperplane margin at `pRef` itself yields `‖pRef - s‖ - r`
whenever `pRef ≠ s`. -/
theorem inner_halfSpaceNormal_sub_offset_self {pRef s : EuclideanSpace ℝ ι} (hp : pRef ≠ s)
    (r : ℝ) :
    inner ℝ (halfSpaceNormal pRef s) pRef - halfSpaceOffset pRef s r = ‖pRef - s‖ - r := by
  have hne : ‖pRef - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  rw [inner_halfSpaceNormal_sub_offset_eq hp r pRef, halfSpaceNormal_def, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hne]

/-- Every point of the closed obstacle ball `Metric.closedBall s r` lies in the nonpositive
half-space `{p | ⟪halfSpaceNormal pRef s, p⟫ - halfSpaceOffset pRef s r ≤ 0}` for any `pRef ≠ s`
(even when `pRef ∈ Metric.closedBall s r`). -/
theorem inner_halfSpaceNormal_sub_offset_nonpos_of_mem_closedBall {pRef s : EuclideanSpace ℝ ι}
    {r : ℝ} (hp : pRef ≠ s) {p : EuclideanSpace ℝ ι} (hmem : p ∈ Metric.closedBall s r) :
    inner ℝ (halfSpaceNormal pRef s) p - halfSpaceOffset pRef s r ≤ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  rw [inner_halfSpaceNormal_sub_offset_eq hp r p, sub_nonpos]
  calc
    inner ℝ (halfSpaceNormal pRef s) (p - s) ≤ ‖halfSpaceNormal pRef s‖ * ‖p - s‖ :=
      real_inner_le_norm _ _
    _ = ‖p - s‖ := by rw [norm_halfSpaceNormal hp, one_mul]
    _ ≤ r := hmem

/-- Every point in the strict open safe half-space lies strictly outside the closed obstacle ball
`Metric.closedBall s r` whenever `pRef ≠ s`. -/
theorem notMem_closedBall_of_mem_safeOpenHalfSpace {pRef s : EuclideanSpace ℝ ι} {r : ℝ}
    (hp : pRef ≠ s) {p : EuclideanSpace ℝ ι}
    (h : p ∈ safeOpenHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)) :
    p ∉ Metric.closedBall s r := by
  intro hmem
  exact (not_le_of_gt (mem_safeOpenHalfSpace_iff.mp h))
    (inner_halfSpaceNormal_sub_offset_nonpos_of_mem_closedBall hp hmem)

/-- Every point in the closed safe half-space lies outside the open obstacle ball `Metric.ball s r`
whenever `pRef ≠ s`. -/
theorem notMem_ball_of_mem_safeClosedHalfSpace {pRef s : EuclideanSpace ℝ ι} {r : ℝ}
    (hp : pRef ≠ s) {p : EuclideanSpace ℝ ι}
    (h : p ∈ safeClosedHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)) :
    p ∉ Metric.ball s r := by
  intro hmem
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  have hge : 0 ≤ inner ℝ (halfSpaceNormal pRef s) (p - s) - r := by
    rwa [mem_safeClosedHalfSpace_iff, inner_halfSpaceNormal_sub_offset_eq hp r p] at h
  have hle : inner ℝ (halfSpaceNormal pRef s) (p - s) ≤ ‖p - s‖ := by
    calc
      inner ℝ (halfSpaceNormal pRef s) (p - s) ≤ ‖halfSpaceNormal pRef s‖ * ‖p - s‖ :=
        real_inner_le_norm _ _
      _ = ‖p - s‖ := by rw [norm_halfSpaceNormal hp, one_mul]
  linarith

end HalfSpaceGeometry

section PlanarTangencyCounterexample

/-- Concrete planar tangency witness in `EuclideanSpace ℝ (Fin 2)` showing that a point `p` can
simultaneously satisfy `p ∈ safeClosedHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)`
and `p ∈ Metric.closedBall s r` even with `0 < r`, `pRef ≠ s`, and `pRef ∉ Metric.closedBall s r`
(namely `s = 0`, `r = 1`, `pRef = WithLp.toLp 2 ![2, 0]`, and `p = WithLp.toLp 2 ![1, 0]`). -/
theorem exists_mem_safeClosedHalfSpace_and_mem_closedBall :
    ∃ (pRef s p : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      0 < r ∧ pRef ≠ s ∧ pRef ∉ Metric.closedBall s r ∧
      p ∈ safeClosedHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r) ∧
      p ∈ Metric.closedBall s r := by
  let pRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let s : EuclideanSpace ℝ (Fin 2) := 0
  let r : ℝ := 1
  have hp_ne : pRef ≠ s := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    norm_num [pRef, s] at h0
  have hp_norm : ‖pRef‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [pRef, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs]
    rw [show |(2 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp_not_mem : pRef ∉ Metric.closedBall s r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hp_norm]
    norm_num [r]
  have hproj_eq : obstacleBoundaryProj pRef s r = WithLp.toLp 2 ![1, 0] := by
    rw [obstacleBoundaryProj_def, halfSpaceNormal_def, show s = 0 from rfl, zero_add, sub_zero,
      hp_norm, show r = 1 from rfl, one_smul]
    ext i
    fin_cases i <;> norm_num [pRef]
  refine ⟨pRef, s, WithLp.toLp 2 ![1, 0], r, zero_lt_one, hp_ne, hp_not_mem, ?_, ?_⟩
  · rw [← hproj_eq, mem_safeClosedHalfSpace_iff]
    exact le_of_eq (obstacleBoundaryProj_mem_supportingHyperplane hp_ne r).symm
  · rw [← hproj_eq]
    exact obstacleBoundaryProj_mem_closedBall hp_ne zero_le_one

end PlanarTangencyCounterexample

/-! ### Section V-C: Standard normal quantiles, covariance factors, and chance constraints -/

section StandardNormalTailAndQuantile

/-- For `P ∈ (0, 1 / 2)`, the upper standard normal quantile `stdNormalQuantile (1 - P)` is
strictly positive. -/
theorem stdNormalQuantile_one_sub_pos {P : ℝ} (hP0 : 0 < P) (hP1 : P < 1 / 2) :
    0 < stdNormalQuantile (1 - P) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith, by linarith⟩ (by linarith)

/-- For `P ∈ (0, 1 / 2]`, the upper standard normal quantile `stdNormalQuantile (1 - P)` is
nonnegative. -/
theorem stdNormalQuantile_one_sub_nonneg {P : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1 / 2) :
    0 ≤ stdNormalQuantile (1 - P) := by
  rcases eq_or_lt_of_le hP1 with rfl | hlt
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalQuantile_one_half]
  · exact (stdNormalQuantile_one_sub_pos hP0 hlt).le

/-- Chernoff upper-tail bound for the standard normal distribution: for every `t ≥ 0`,
`(gaussianReal 0 1).real (Set.Ioi t) ≤ Real.exp (-t ^ 2 / 2)`. -/
theorem measureReal_Ioi_gaussianReal_zero_one_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real (Set.Ioi t) ≤ Real.exp (-t ^ 2 / 2) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have hmul : Real.exp (t ^ 2) * (gaussianReal 0 1).real (Set.Ioi t) ≤ Real.exp (t ^ 2 / 2) := by
    calc
      Real.exp (t ^ 2) * (gaussianReal 0 1).real (Set.Ioi t)
          = ∫ _ in Set.Ioi t, Real.exp (t ^ 2) ∂gaussianReal 0 1 := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Ioi t, Real.exp (t * x) ∂gaussianReal 0 1 := by
            refine setIntegral_mono_on integrableOn_const hint.integrableOn measurableSet_Ioi
              fun x hx ↦ Real.exp_le_exp.mpr ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (le_of_lt hx) ht
      _ ≤ ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 :=
            setIntegral_le_integral hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      _ = Real.exp (t ^ 2 / 2) := TauCeti.Probability.gaussian_exp_integral t
  have hexp_eq : Real.exp (t ^ 2 / 2) = Real.exp (t ^ 2) * Real.exp (-t ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact le_of_mul_le_mul_left (hmul.trans_eq hexp_eq) (Real.exp_pos (t ^ 2))

/-- Explicit upper bound `stdNormalQuantile (1 - 1 / 100) < 4` for the `99%` standard normal
quantile corresponding to failure probability threshold `P = 0.01`. -/
theorem stdNormalQuantile_ninety_nine_hundredths_lt_four :
    stdNormalQuantile (1 - 1 / 100) < 4 := by
  rw [← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
    cdf_gaussianReal_stdNormalQuantile (by norm_num) (by norm_num)]
  have htail_eq : (gaussianReal 0 1).real (Set.Ioi 4) = 1 - cdf (gaussianReal 0 1) 4 :=
    Measure.measureReal_Ioi_eq_one_sub_cdf _ 4
  have hchernoff : (gaussianReal 0 1).real (Set.Ioi 4) ≤ Real.exp (-8) := by
    simpa [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num] using
      measureReal_Ioi_gaussianReal_zero_one_le_exp (t := 4) (by norm_num)
  have hexp8 : (100 : ℝ) < Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 8 ≤ Real.exp 8 := by
      calc
        (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
        _ = Real.exp (8 * 1) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    linarith [show (100 : ℝ) < (2 : ℝ) ^ 8 by norm_num]
  have hexp_neg8 : Real.exp (-8) < 1 / 100 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp8
  linarith

end StandardNormalTailAndQuantile

section ChanceConstraintAndSOCP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- For any covariance factorization `R * Rᵀ = Sp` and direction `a : EuclideanSpace ℝ ι`,
`‖Rᵀ.toEuclideanLin a‖ ^ 2 = ⟪a, Sp.toEuclideanLin a⟫`. -/
theorem norm_transpose_toEuclideanLin_sq {Sp : Matrix ι ι ℝ} {R : Matrix ι κ ℝ}
    (hR : R * Rᵀ = Sp) (a : EuclideanSpace ℝ ι) :
    ‖Rᵀ.toEuclideanLin a‖ ^ 2 = inner ℝ a (Sp.toEuclideanLin a) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial]
  rw [← hR, ← Matrix.mulVec_mulVec]
  nth_rw 1 [Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- For any covariance factorization `R * Rᵀ = Sp` and direction `a : EuclideanSpace ℝ ι`,
`‖Rᵀ.toEuclideanLin a‖ = √⟪a, Sp.toEuclideanLin a⟫`. -/
theorem norm_transpose_toEuclideanLin_eq_sqrt {Sp : Matrix ι ι ℝ} {R : Matrix ι κ ℝ}
    (hR : R * Rᵀ = Sp) (a : EuclideanSpace ℝ ι) :
    ‖Rᵀ.toEuclideanLin a‖ = √(inner ℝ a (Sp.toEuclideanLin a)) := by
  rw [← norm_transpose_toEuclideanLin_sq hR a, Real.sqrt_sq (norm_nonneg _)]

/-- Deterministic reformulation of a multivariate Gaussian half-space chance constraint: for
`Sp.PosSemidef`, `P ∈ (0, 1 / 2]`, and `R * Rᵀ = Sp`,
`1 - P ≤ (multivariateGaussian μp Sp).real {p | 0 ≤ ⟪a, p⟫ - b}` holds if and only if
`stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ ⟪a, μp⟫ - b` (including degenerate
zero-variance directions). -/
theorem multivariateGaussian_halfSpace_chanceConstraint_iff (a μp : EuclideanSpace ℝ ι) (b : ℝ)
    {Sp : Matrix ι ι ℝ} (hSp : Sp.PosSemidef) {P : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1 / 2)
    {R : Matrix ι κ ℝ} (hR : R * Rᵀ = Sp) :
    1 - P ≤ (multivariateGaussian μp Sp).real {p | 0 ≤ inner ℝ a p - b} ↔
      stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ inner ℝ a μp - b := by
  have hpre : {p : EuclideanSpace ℝ ι | 0 ≤ inner ℝ a p - b} =
      (fun p ↦ inner ℝ a p) ⁻¹' Set.Ici b := by
    ext p
    simp [sub_nonneg]
  have hmap : (multivariateGaussian μp Sp).real {p | 0 ≤ inner ℝ a p - b} =
      (gaussianReal (inner ℝ a μp) (inner ℝ a (Sp.toEuclideanLin a)).toNNReal).real
        (Set.Ici b) := by
    rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ici,
      TauCeti.Probability.map_inner_multivariateGaussian μp a hSp]
  rw [hmap]
  set v : ℝ≥0 := (inner ℝ a (Sp.toEuclideanLin a)).toNNReal
  have hv_coe : (v : ℝ) = ‖Rᵀ.toEuclideanLin a‖ ^ 2 := by
    rw [Real.coe_toNNReal _ (by rw [← norm_transpose_toEuclideanLin_sq hR a]; positivity),
      norm_transpose_toEuclideanLin_sq hR a]
  rcases eq_or_ne v 0 with hv0 | hv
  · have hnorm0 : ‖Rᵀ.toEuclideanLin a‖ = 0 := by
      have hsq0 : ‖Rᵀ.toEuclideanLin a‖ ^ 2 = 0 := by simpa [hv0] using hv_coe.symm
      exact sq_eq_zero_iff.mp hsq0
    rw [hv0, hnorm0, mul_zero, gaussianReal_zero_var, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Ici]
    by_cases hbm : b ≤ inner ℝ a μp
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hbm), Pi.one_apply, ENNReal.toReal_one,
        sub_nonneg, hbm, iff_true]
      linarith
    · have hnot : inner ℝ a μp ∉ Set.Ici b := hbm
      simp only [Set.indicator_of_notMem hnot, ENNReal.toReal_zero, sub_nonneg, hbm, iff_false]
      linarith
  · have : NullSingletonClass (gaussianReal (inner ℝ a μp) v) := nullSingletonClass_gaussianReal hv
    have hsqrt : √(v : ℝ) = ‖Rᵀ.toEuclideanLin a‖ := by
      rw [hv_coe, Real.sqrt_sq (norm_nonneg _)]
    have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    have hIci : (gaussianReal (inner ℝ a μp) v).real (Set.Ici b) =
        (gaussianReal (inner ℝ a μp) v).real (Set.Ioi b) :=
      measureReal_congr Ioi_ae_eq_Ici.symm
    rw [hIci, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv b, ← hsqrt]
    nth_rw 1 [← cdf_gaussianReal_stdNormalQuantile
      (by linarith : 0 < 1 - P) (by linarith : 1 - P < 1)]
    rw [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      le_div_iff₀ hsqrt_pos]

/-- Random-vector form of the Gaussian half-space chance-constraint equivalence: if `p` has law
`multivariateGaussian μp Sp` under `P₀`, `Sp.PosSemidef`, `P ∈ (0, 1 / 2]`, and `R * Rᵀ = Sp`, then
`1 - P ≤ P₀.real {ω | 0 ≤ ⟪a, p ω⟫ - b}` holds if and only if
`stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ ⟪a, μp⟫ - b`. -/
theorem gaussian_halfSpace_chanceConstraint_iff {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {p : Ω → EuclideanSpace ℝ ι} {μp : EuclideanSpace ℝ ι}
    {Sp : Matrix ι ι ℝ} (hp : HasLaw p (multivariateGaussian μp Sp) P₀)
    (a : EuclideanSpace ℝ ι) (b : ℝ) (hSp : Sp.PosSemidef) {P : ℝ}
    (hP0 : 0 < P) (hP1 : P ≤ 1 / 2) {R : Matrix ι κ ℝ} (hR : R * Rᵀ = Sp) :
    1 - P ≤ P₀.real {ω | 0 ≤ inner ℝ a (p ω) - b} ↔
      stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ inner ℝ a μp - b := by
  have hmeas : MeasurableSet {q : EuclideanSpace ℝ ι | 0 ≤ inner ℝ a q - b} :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  rw [hp.measureReal_eq (p := fun q ↦ 0 ≤ inner ℝ a q - b) hmeas]
  exact multivariateGaussian_halfSpace_chanceConstraint_iff a μp b hSp hP0 hP1 hR

/-- For `P ∈ (0, 1 / 2]`, the deterministic chance-constraint margin inequality
`stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ ⟪a, μp⟫ - b` is equivalent to membership of
`(⟪a, μp⟫ - b, stdNormalQuantile (1 - P) • Rᵀ.toEuclideanLin a)` in the Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ κ)`. -/
theorem chanceConstraint_iff_mem_secondOrderCone (a μp : EuclideanSpace ℝ ι) (b : ℝ)
    {P : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1 / 2) (R : Matrix ι κ ℝ) :
    stdNormalQuantile (1 - P) * ‖Rᵀ.toEuclideanLin a‖ ≤ inner ℝ a μp - b ↔
      WithLp.toLp 2 (inner ℝ a μp - b, stdNormalQuantile (1 - P) • Rᵀ.toEuclideanLin a) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ κ) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst, norm_smul,
    Real.norm_of_nonneg (stdNormalQuantile_one_sub_nonneg hP0 hP1)]

end ChanceConstraintAndSOCP

/-! ### Section V-D & Section VI: Obstacle-avoidance probability bridges and horizon asymptotics -/

section OpenBallAvoidanceBridge

variable {ι : Type*} [Fintype ι]

/-- Under any finite measure `P₀`, the probability of lying in the closed safe half-space generated
from `pRef ≠ s` lower-bounds the probability of avoiding the open obstacle ball `Metric.ball s r`.
-/
theorem measureReal_safeClosedHalfSpace_le_compl_ball {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀] (p : Ω → EuclideanSpace ℝ ι)
    {pRef s : EuclideanSpace ℝ ι} (hpRef : pRef ≠ s) (r : ℝ) :
    P₀.real {ω | p ω ∈ safeClosedHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)} ≤
      P₀.real {ω | p ω ∉ Metric.ball s r} :=
  measureReal_mono fun _ hω ↦ notMem_ball_of_mem_safeClosedHalfSpace hpRef hω

end OpenBallAvoidanceBridge

section GaussianClosedBallAndUnboundedness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `p` has multivariate Gaussian law `multivariateGaussian μp Sp` with `Sp.PosSemidef` and
strictly positive directional variance `0 < ⟪a, Sp.toEuclideanLin a⟫`, then every affine hyperplane
`supportingHyperplane a b` has `P₀`-measure zero. -/
theorem measureReal_supportingHyperplane_eq_zero_of_pos_var {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {p : Ω → EuclideanSpace ℝ ι} {μp : EuclideanSpace ℝ ι}
    {Sp : Matrix ι ι ℝ} (hp : HasLaw p (multivariateGaussian μp Sp) P₀) (hSp : Sp.PosSemidef)
    {a : EuclideanSpace ℝ ι} (hvar : 0 < inner ℝ a (Sp.toEuclideanLin a)) (b : ℝ) :
    P₀.real {ω | p ω ∈ supportingHyperplane a b} = 0 := by
  have hmeas : MeasurableSet (supportingHyperplane a b) :=
    isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  rw [hp.measureReal_eq (p := fun q ↦ q ∈ supportingHyperplane a b) hmeas]
  have hpre : supportingHyperplane a b = (fun q : EuclideanSpace ℝ ι ↦ inner ℝ a q) ⁻¹' {b} := by
    ext q
    simp [sub_eq_zero]
  have hv : (inner ℝ a (Sp.toEuclideanLin a)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hvar).ne'
  have : NullSingletonClass
      (gaussianReal (inner ℝ a μp) (inner ℝ a (Sp.toEuclideanLin a)).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  rw [Set.ofPred_mem_eq, hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_singleton b),
    TauCeti.Probability.map_inner_multivariateGaussian μp a hSp, measureReal_def, measure_singleton,
    ENNReal.toReal_zero]

/-- When `p` has multivariate Gaussian law `multivariateGaussian μp Sp` (`Sp.PosSemidef`),
`pRef ≠ s`, and the directional variance along `halfSpaceNormal pRef s` is strictly positive, the
supporting hyperplane has `P₀`-measure zero and the probability of lying in `safeClosedHalfSpace`
lower-bounds the probability of avoiding the full closed obstacle ball `Metric.closedBall s r`. -/
theorem measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var {Ω : Type*}
    [MeasurableSpace Ω] {P₀ : Measure Ω} {p : Ω → EuclideanSpace ℝ ι}
    {μp : EuclideanSpace ℝ ι} {Sp : Matrix ι ι ℝ}
    (hp : HasLaw p (multivariateGaussian μp Sp) P₀) (hSp : Sp.PosSemidef)
    {pRef s : EuclideanSpace ℝ ι} (hpRef : pRef ≠ s) (r : ℝ)
    (hvar : 0 < inner ℝ (halfSpaceNormal pRef s) (Sp.toEuclideanLin (halfSpaceNormal pRef s))) :
    P₀.real {ω | p ω ∈ safeClosedHalfSpace (halfSpaceNormal pRef s) (halfSpaceOffset pRef s r)} ≤
      P₀.real {ω | p ω ∉ Metric.closedBall s r} := by
  let a := halfSpaceNormal pRef s
  let b := halfSpaceOffset pRef s r
  have hclosed_meas : MeasurableSet (safeClosedHalfSpace a b) :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  have hball_meas : MeasurableSet {q : EuclideanSpace ℝ ι | q ∉ Metric.closedBall s r} :=
    Metric.isClosed_closedBall.isOpen_compl.measurableSet
  have hhyp_zero : (multivariateGaussian μp Sp).real (supportingHyperplane a b) = 0 :=
    measureReal_supportingHyperplane_eq_zero_of_pos_var
      (HasLaw.id (μ := multivariateGaussian μp Sp)) hSp hvar b
  have hsdiff : safeClosedHalfSpace a b \ safeOpenHalfSpace a b = supportingHyperplane a b := by
    ext q
    simp only [Set.mem_sdiff, mem_safeClosedHalfSpace_iff, mem_safeOpenHalfSpace_iff,
      mem_supportingHyperplane_iff, not_lt]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.symm.le, h.le⟩⟩
  have hsub : safeOpenHalfSpace a b ⊆ safeClosedHalfSpace a b :=
    fun _ hq ↦ mem_safeClosedHalfSpace_iff.mpr (le_of_lt (mem_safeOpenHalfSpace_iff.mp hq))
  rw [hp.measureReal_eq (p := fun q ↦ q ∈ safeClosedHalfSpace a b) hclosed_meas,
    hp.measureReal_eq (p := fun q ↦ q ∉ Metric.closedBall s r) hball_meas, Set.ofPred_mem_eq,
    ← measureReal_eq_measureReal_of_null_sdiff hsub (hsdiff ▸ hhyp_zero)]
  exact measureReal_mono fun _ hq ↦ notMem_closedBall_of_mem_safeOpenHalfSpace hpRef hq

/-- Unboundedness of Gaussian half-space violations: whenever `p` has law
`multivariateGaussian μp Sp` (`Sp.PosSemidef`) with strictly positive directional variance
`0 < ⟪a, Sp.toEuclideanLin a⟫`, the violation event `{ω | ⟪a, p ω⟫ - b < 0}` has strictly positive
probability for every scalar offset `b : ℝ`. -/
theorem pos_measureReal_halfSpace_violation {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {p : Ω → EuclideanSpace ℝ ι} {μp : EuclideanSpace ℝ ι}
    {Sp : Matrix ι ι ℝ} (hp : HasLaw p (multivariateGaussian μp Sp) P₀) (hSp : Sp.PosSemidef)
    {a : EuclideanSpace ℝ ι} (hvar : 0 < inner ℝ a (Sp.toEuclideanLin a)) (b : ℝ) :
    0 < P₀.real {ω | inner ℝ a (p ω) - b < 0} := by
  have hmeas : MeasurableSet {q : EuclideanSpace ℝ ι | inner ℝ a q - b < 0} :=
    isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  rw [hp.measureReal_eq (p := fun q ↦ inner ℝ a q - b < 0) hmeas]
  have hpre : {q : EuclideanSpace ℝ ι | inner ℝ a q - b < 0} =
      (fun q ↦ inner ℝ a q) ⁻¹' Set.Iio b := by
    ext q
    simp
  set v : ℝ≥0 := (inner ℝ a (Sp.toEuclideanLin a)).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  have : NullSingletonClass (gaussianReal (inner ℝ a μp) v) := nullSingletonClass_gaussianReal hv
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iio,
    TauCeti.Probability.map_inner_multivariateGaussian μp a hSp,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  exact TauCeti.Probability.cdf_gaussianReal_pos (inner ℝ a μp) hv b

end GaussianClosedBallAndUnboundedness

section HorizonFailureAsymptotics

/-- For any single-step failure probability bound `δ ∈ (0, 1]`, the independent-step cumulative
failure probability `1 - (1 - δ) ^ T` converges to `1` as the horizon `T → ∞`. -/
theorem tendsto_independent_horizon_failure_prob_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun T : ℕ ↦ 1 - (1 - δ) ^ T) atTop (𝓝 1) := by
  have hpow : Tendsto (fun T : ℕ ↦ (1 - δ) ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using tendsto_const_nhds.sub hpow

/-- For mutually independent measurable failure events `E : ℕ → Set Ω` under `P₀`, the probability
that at least one failure occurs over `{0, ..., T - 1}` equals
`1 - ∏ k ∈ Finset.range T, (1 - P₀.real (E k))`. -/
theorem measureReal_biUnion_range_eq_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {E : ℕ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hindep : iIndepSet E P₀) (T : ℕ) :
    P₀.real (⋃ k ∈ Finset.range T, E k) =
      1 - ∏ k ∈ Finset.range T, (1 - P₀.real (E k)) := by
  have : IsProbabilityMeasure P₀ := hindep.isProbabilityMeasure
  have hunion_meas : MeasurableSet (⋃ k ∈ Finset.range T, E k) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ hEm k
  have hindep_compl :
      P₀ (⋂ k ∈ Finset.range T, (E k)ᶜ) = ∏ k ∈ Finset.range T, P₀ (E k)ᶜ :=
    (iIndepSet_iff E P₀).mp hindep (Finset.range T) fun k _ ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E k))).compl
  have hcompl := probReal_compl_eq_one_sub (μ := P₀) hunion_meas
  have hval : P₀.real (⋃ k ∈ Finset.range T, E k)ᶜ =
      ∏ k ∈ Finset.range T, (1 - P₀.real (E k)) := by
    rw [Set.compl_iUnion₂, measureReal_def, hindep_compl, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, probReal_compl_eq_one_sub (hEm _)]
  linarith

/-- If `E : ℕ → Set Ω` is a sequence of mutually independent measurable failure events whose
single-step failure probabilities satisfy `0 < δ ≤ P₀.real (E k)` for all `k`, then the cumulative
horizon failure probability `P₀.real (⋃ k ∈ Finset.range T, E k)` converges to `1` as `T → ∞`. -/
theorem tendsto_measureReal_biUnion_range_one_of_iIndepSet {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {E : ℕ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hindep : iIndepSet E P₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ k, δ ≤ P₀.real (E k)) :
    Tendsto (fun T : ℕ ↦ P₀.real (⋃ k ∈ Finset.range T, E k)) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P₀ := hindep.isProbabilityMeasure
  have hle_one (s : Set Ω) : P₀.real s ≤ 1 :=
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have hδ1 : δ ≤ 1 := (hδ 0).trans (hle_one (E 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_independent_horizon_failure_prob_one hδ0 hδ1) tendsto_const_nhds
    (fun T ↦ ?_) (fun T ↦ hle_one _)
  rw [measureReal_biUnion_range_eq_of_iIndepSet hEm hindep T]
  have hprod : ∏ k ∈ Finset.range T, (1 - P₀.real (E k)) ≤ (1 - δ) ^ T := by
    calc
      ∏ k ∈ Finset.range T, (1 - P₀.real (E k)) ≤ ∏ _k ∈ Finset.range T, (1 - δ) := by
        gcongr
        · intro k _
          exact sub_nonneg.mpr (hle_one (E k))
        · exact hδ _
      _ = (1 - δ) ^ T := by simp
  linarith

end HorizonFailureAsymptotics

end Papers.arxiv_2110_07744
