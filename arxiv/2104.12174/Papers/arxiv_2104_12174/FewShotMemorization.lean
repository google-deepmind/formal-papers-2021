module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Y. Tyukin, Alexander N. Gorban,
   Muhammad H. Alkhudaydi, Qinghua Zhou, "Demystification of Few-shot and One-shot Learning",
   arXiv:2104.12174 (v2), https://arxiv.org/abs/2104.12174, DOI:
   https://doi.org/10.1109/IJCNN52387.2021.9534395.. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2104_12174.SphericalCap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Few-Shot Memorization: Learning an Arbitrary Finite Number of Examples

Formalization of Section III.A of `arXiv:2104.12174v2`: learning a finite set of new examples via
a single linear threshold hyperplane orthogonal to the empirical mean in the latent space
`EuclideanSpace ℝ (Fin n)`, exponential convergence and threshold-range monotonicity of the
preservation probability bound $p_e$ as dimension $n \to \infty$, convex-hull memorization, and
concrete non-vacuity witnesses.

## Main declarations

- **Threshold Non-Degeneracy and Decision-Region Probability**:
  - `Papers.arxiv_2104_12174.minInnerThreshold_le_one_of_exists_mem_unitBall`,
    `Papers.arxiv_2104_12174.minInnerThreshold_mem_Icc`: non-degeneracy bounds
    $\theta \in [0, 1]$ ensuring $1 - \theta^2 \ge 0$.
  - `Papers.arxiv_2104_12174.measureReal_linearThresholdHead_eq_ge_latent`,
    `Papers.arxiv_2104_12174.measureReal_linearThresholdHead_comp_eq_ge`: lower bound
    $P(g^\ast(f(u)) = g(f(u))) \ge 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$ under the
    bounded-density unit-ball assumption.
- **Main Memorization Theorem**:
  - `Papers.arxiv_2104_12174.learning_few_examples_memorizes`: exact memorization
    $g^\ast(f(u_{\mathrm{new}, i})) = \ell_{\mathrm{new}}$ for all $i \in \{1, \dots, k\}$.
  - `Papers.arxiv_2104_12174.learning_few_examples`: main theorem showing that $g^\ast$ solves
    Problem 1 (`IsFewShotMemorizationSolution`) with
    $p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$.
  - `Papers.arxiv_2104_12174.learning_few_examples_latent`: latent-space specialization directly
    on $P_x$.
- **Asymptotic Convergence, Range of $r$, and Convex-Hull Memorization**:
  - `Papers.arxiv_2104_12174.preserveProbBound_le_one`,
    `Papers.arxiv_2104_12174.preserveProbBound_mem_Ioc`: membership of $p_e$ in $(0, 1]$ under
    non-trivial error bounds.
  - `Papers.arxiv_2104_12174.tendsto_preserveProbBound_one`: when
    $0 \le r (1 - \theta^2)^{1/2} < 1$, $p_e \to 1$ as $n \to \infty$.
  - `Papers.arxiv_2104_12174.preserveProbBound_mono_theta`,
    `Papers.arxiv_2104_12174.mul_sqrt_one_sub_sq_lt_one_of_le`,
    `Papers.arxiv_2104_12174.tendsto_inv_sqrt_one_sub_sq_atTop`: monotonicity of $p_e$ and
    broadening of the admissible range $r < (1 - \theta^2)^{-1/2}$ as $\theta \to 1^-$.
  - `Papers.arxiv_2104_12174.convex_halfSpace`,
    `Papers.arxiv_2104_12174.convexHull_range_subset_halfSpace`,
    `Papers.arxiv_2104_12174.linearThresholdHead_eq_of_mem_convexHull`,
    `Papers.arxiv_2104_12174.compositeClassifier_eq_of_mem_convexHull_affine`: every point in
    the convex hull of the new latent representations (and of the inputs when $f$ is affine) is
    assigned label $\ell_{\mathrm{new}}$.
- **Non-Vacuity Witness**:
  - `Papers.arxiv_2104_12174.exists_learning_few_examples_witness`: concrete joint inhabitation
    of the hypotheses of `learning_few_examples` on `TauCeti.Probability.uniformBallMeasure 0 1`
    with strictly positive preservation probability $p_e \in (0, 1]$.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.A, Theorem 1 (`\label{thm:learning_few_examples}`, lines 252–301):
    `learning_few_examples_memorizes`, `measureReal_linearThresholdHead_eq_ge_latent`,
    `measureReal_linearThresholdHead_comp_eq_ge`, `learning_few_examples`,
    `learning_few_examples_latent`, `preserveProbBound_le_one`, `preserveProbBound_mem_Ioc`.
  - Section III.A, Remark 2 (lines 303–306): `tendsto_preserveProbBound_one`,
    `preserveProbBound_mono_theta`, `mul_sqrt_one_sub_sq_lt_one_of_le`,
    `tendsto_inv_sqrt_one_sub_sq_atTop`.
  - Section III.A, Remark 3 (lines 308–309): `convex_halfSpace`,
    `convexHull_range_subset_halfSpace`, `linearThresholdHead_eq_of_mem_convexHull`,
    `compositeClassifier_eq_of_mem_convexHull_affine`.

## Formalization Notes

None in Section III.A. Note that Theorem 1 implicitly assumes $\bar{\mathbf{x}} \ne 0$ for
$\bar{\mathbf{x}} / \|\bar{\mathbf{x}}\|$ to be well-defined, and Remark 3's convex-hull property
holds on latent representations $\mathcal{X}$ (and on $\mathcal{U}$ when $f$ is affine).
-/

public section

noncomputable section

open MeasureTheory Metric Set Real Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12174

/-! ### 1. Threshold Non-Degeneracy and Half-Space Preservation Bounds -/

/-- If at least one sample vector $x_i$ lies in the closed unit ball $\mathbb{B}_n$, then
`minInnerThreshold x ≤ 1`. -/
theorem minInnerThreshold_le_one_of_exists_mem_unitBall {n k : ℕ} [NeZero k]
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hx : ∃ i : Fin k, x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minInnerThreshold x ≤ 1 := by
  rcases hx with ⟨i, hi⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hi
  refine (minInnerThreshold_le x i).trans ?_
  by_cases hmean : empiricalMean x = 0
  · rw [hmean, NormedSpace.normalize_zero_eq_zero, inner_zero_left]
    exact zero_le_one
  · calc ⟪NormedSpace.normalize (empiricalMean x), x i⟫
        ≤ ‖NormedSpace.normalize (empiricalMean x)‖ * ‖x i‖ := real_inner_le_norm _ _
      _ = ‖x i‖ := by rw [NormedSpace.norm_normalize hmean, one_mul]
      _ ≤ 1 := hi

/-- If $\langle \bar{x}, x_i \rangle \ge 0$ for all $i$ and at least one $x_i \in \mathbb{B}_n$,
then `minInnerThreshold x ∈ Set.Icc 0 1` and `0 ≤ 1 - (minInnerThreshold x) ^ 2`. -/
theorem minInnerThreshold_mem_Icc {n k : ℕ} [NeZero k]
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hnonneg : ∀ i : Fin k, 0 ≤ ⟪empiricalMean x, x i⟫)
    (hx : ∃ i : Fin k, x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    minInnerThreshold x ∈ Set.Icc 0 1 ∧ 0 ≤ 1 - (minInnerThreshold x) ^ 2 := by
  have h0 : 0 ≤ minInnerThreshold x := minInnerThreshold_nonneg hnonneg
  have h1 : minInnerThreshold x ≤ 1 := minInnerThreshold_le_one_of_exists_mem_unitBall hx
  refine ⟨⟨h0, h1⟩, ?_⟩
  nlinarith

/-- Under `IsBoundedUnitBallDensityMeasure P_x C_x r`, the linear threshold head
$g^\ast = \mathrm{linearThresholdHead}\ g\ \ell_{\mathrm{new}}\ z\ \theta$ ($n > 0$, $z \ne 0$,
$\theta \ge 0$) agrees with $g$ on a random vector $x \sim P_x$ with probability at least
$p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$. -/
theorem measureReal_linearThresholdHead_eq_ge_latent {L : Type*} {n : ℕ} (hn : 0 < n)
    {P_x : Measure (EuclideanSpace ℝ (Fin n))} {C_x r : ℝ}
    (hP : IsBoundedUnitBallDensityMeasure P_x C_x r)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    preserveProbBound n C_x r θ ≤
      P_x.real {x : EuclideanSpace ℝ (Fin n) | linearThresholdHead g l_new z θ x = g x} := by
  have hP' := hP.isBoundedBallDensityMeasure
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P_x := hP'.1
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).sub continuous_const)).measurableSet
  have hcompl_sub : Hᶜ ⊆
      {x : EuclideanSpace ℝ (Fin n) | linearThresholdHead g l_new z θ x = g x} := by
    intro x hx
    simp only [H, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    exact linearThresholdHead_of_neg g l_new z θ hx
  have h1 : P_x.real Hᶜ ≤
      P_x.real {x : EuclideanSpace ℝ (Fin n) | linearThresholdHead g l_new z θ x = g x} :=
    measureReal_mono hcompl_sub
  have h2 : P_x.real Hᶜ = 1 - P_x.real H := by
    rw [measureReal_compl hH_meas, probReal_univ]
  have h3 : P_x.real H ≤ (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n :=
    hP.measureReal_halfSpace_le hn hz hθ
  rw [preserveProbBound_def]
  linarith

/-- Under `IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r` for a measurable feature map
$f : \mathcal{U} \to \mathbb{R}^n$, the composite classifier $F[g^\ast \circ f]$ agrees with
$F[g \circ f]$ on $u \sim P_u$ with probability at least
$p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$. -/
theorem measureReal_linearThresholdHead_comp_eq_ge {U L : Type*} [MeasurableSpace U]
    {n : ℕ} (hn : 0 < n) {P_u : Measure U}
    {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    {C_x r : ℝ} (hP : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    preserveProbBound n C_x r θ ≤
      P_u.real {u : U |
        compositeClassifier f (linearThresholdHead g l_new z θ) u =
          compositeClassifier f g u} := by
  let P_x : Measure (EuclideanSpace ℝ (Fin n)) := P_u.map f
  have hP' := hP.isBoundedBallDensityMeasure
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hPx_prob : IsProbabilityMeasure P_x := hP'.1
  have hPu_univ : P_u Set.univ = 1 := by
    have hmap := Measure.map_apply hf MeasurableSet.univ (μ := P_u)
    rw [Set.preimage_univ] at hmap
    exact hmap.symm.trans (measure_univ (μ := P_x))
  have : IsProbabilityMeasure P_u := ⟨hPu_univ⟩
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).sub continuous_const)).measurableSet
  have hpre_sub : (f ⁻¹' H)ᶜ ⊆
      {u : U |
        compositeClassifier f (linearThresholdHead g l_new z θ) u =
          compositeClassifier f g u} := by
    intro u hu
    simp only [H, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le,
      compositeClassifier_apply] at hu ⊢
    exact linearThresholdHead_of_neg g l_new z θ hu
  have h1 : P_u.real (f ⁻¹' H)ᶜ ≤
      P_u.real {u : U |
        compositeClassifier f (linearThresholdHead g l_new z θ) u =
          compositeClassifier f g u} :=
    measureReal_mono hpre_sub
  have h2 : P_u.real (f ⁻¹' H)ᶜ = 1 - P_u.real (f ⁻¹' H) := by
    rw [measureReal_compl (hH_meas.preimage hf), probReal_univ]
  have h3 : P_u.real (f ⁻¹' H) = P_x.real H := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hf hH_meas]
  have h4 : P_x.real H ≤ (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n :=
    hP.measureReal_halfSpace_le hn hz hθ
  rw [preserveProbBound_def]
  linarith

/-! ### 2. Main Theorem on Learning Few Examples -/

/-- The few-shot linear threshold head with $z = \bar{x}$ and
$\theta = \mathrm{minInnerThreshold}\ x$ assigns $\ell_{\mathrm{new}}$ to every example
$u_{\mathrm{new}, i}$. -/
theorem learning_few_examples_memorizes {U L : Type*} {n k : ℕ} [NeZero k]
    (f : U → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → L)
    (u_new : Fin k → U) (l_new : L) (i : Fin k) :
    let x := f ∘ u_new
    let g_star := linearThresholdHead g l_new (empiricalMean x) (minInnerThreshold x)
    compositeClassifier f g_star (u_new i) = l_new := by
  intro x g_star
  rw [compositeClassifier_apply]
  exact linearThresholdHead_eq_l_new_of_le g l_new (empiricalMean x) (minInnerThreshold x)
    (minInnerThreshold_le x i)

/-- **Learning few examples**:
given a classifier $F[g \circ f]$, a finite sample
$u_{\mathrm{new}} : \mathrm{Fin}\ k \to \mathcal{U}$ with latent representations
$x_i = f(u_{\mathrm{new}, i})$ and empirical mean
$\bar{x} = \frac{1}{k}\sum_{i=1}^k x_i \ne 0$ satisfying $\langle \bar{x}, x_i \rangle \ge 0$ for
all $i$, and an input distribution $P_u$ whose latent distribution $P_x = P_u.\mathrm{map}\ f$
satisfies `IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r`, the modified decision head
$g^\ast$ with threshold $\theta = \min_i \langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$
satisfies `IsFewShotMemorizationSolution` with
$p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$. -/
theorem learning_few_examples {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U) (l_new : L)
    {C_x r : ℝ} (hP : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    (hmean : empiricalMean (f ∘ u_new) ≠ 0)
    (hnonneg : ∀ i : Fin k, 0 ≤ ⟪empiricalMean (f ∘ u_new), f (u_new i)⟫) :
    let x := f ∘ u_new
    let θ := minInnerThreshold x
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    IsFewShotMemorizationSolution P_u f g g_star u_new l_new (preserveProbBound n C_x r θ) := by
  intro x θ g_star
  rw [isFewShotMemorizationSolution_def]
  refine ⟨fun i ↦ learning_few_examples_memorizes f g u_new l_new i, ?_⟩
  exact measureReal_linearThresholdHead_comp_eq_ge hn hf hP g l_new hmean
    (minInnerThreshold_nonneg hnonneg)

/-- Latent-space specialization of `learning_few_examples` directly on a latent probability
measure $P_x$ satisfying `IsBoundedUnitBallDensityMeasure P_x C_x r`. -/
theorem learning_few_examples_latent {L : Type*}
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_x : Measure (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → L) (x : Fin k → EuclideanSpace ℝ (Fin n)) (l_new : L)
    {C_x r : ℝ} (hP : IsBoundedUnitBallDensityMeasure P_x C_x r)
    (hmean : empiricalMean x ≠ 0)
    (hnonneg : ∀ i : Fin k, 0 ≤ ⟪empiricalMean x, x i⟫) :
    let θ := minInnerThreshold x
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    IsFewShotMemorizationSolution P_x id g g_star x l_new (preserveProbBound n C_x r θ) := by
  have hmap : P_x.map id = P_x := Measure.map_id
  refine learning_few_examples hn measurable_id g x l_new (by rwa [hmap]) hmean hnonneg

/-! ### 3. Exponential Convergence, Range of $r$, and Convex-Hull Memorization -/

/-- For $C_x \ge 0$ and $r \ge 0$, `preserveProbBound n C_x r θ ≤ 1`. -/
theorem preserveProbBound_le_one (n : ℕ) {C_x r : ℝ}
    (hC : 0 ≤ C_x) (hr : 0 ≤ r) (θ : ℝ) :
    preserveProbBound n C_x r θ ≤ 1 := by
  rw [preserveProbBound_def]
  have hnonneg : 0 ≤ (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n := by positivity
  linarith

/-- When $C_x \ge 0$, $r \ge 0$, and $\frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n < 1$,
`preserveProbBound n C_x r θ` lies in `(0, 1]`. -/
theorem preserveProbBound_mem_Ioc (n : ℕ) {C_x r : ℝ}
    (hC : 0 ≤ C_x) (hr : 0 ≤ r) {θ : ℝ}
    (hlt : (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n < 1) :
    preserveProbBound n C_x r θ ∈ Set.Ioc 0 1 := by
  refine ⟨?_, preserveProbBound_le_one n hC hr θ⟩
  rw [preserveProbBound_def]
  linarith

/-- When $0 \le r (1 - \theta^2)^{1/2} < 1$, the preservation probability bound
$p_e(n) = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$ converges to $1$ as the latent dimension
$n \to \infty$. -/
theorem tendsto_preserveProbBound_one (C_x r θ : ℝ)
    (h0 : 0 ≤ r * Real.sqrt (1 - θ ^ 2))
    (hlt : r * Real.sqrt (1 - θ ^ 2) < 1) :
    Tendsto (fun n : ℕ ↦ preserveProbBound n C_x r θ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ ↦ (r * Real.sqrt (1 - θ ^ 2)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
  have hmul : Tendsto (fun n : ℕ ↦ (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (C_x / 2)
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n)
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hmul
  simpa [preserveProbBound_def] using hsub

/-- Monotonicity of `preserveProbBound n C_x r θ` with respect to the threshold $\theta \ge 0$
(for $C_x \ge 0$ and $r \ge 0$): larger $\theta$ yields a larger preservation bound $p_e$. -/
theorem preserveProbBound_mono_theta (n : ℕ) {C_x r θ₁ θ₂ : ℝ}
    (hC : 0 ≤ C_x) (hr : 0 ≤ r) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂) :
    preserveProbBound n C_x r θ₁ ≤ preserveProbBound n C_x r θ₂ := by
  rw [preserveProbBound_def, preserveProbBound_def]
  have hsq : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - θ₂ ^ 2) ≤ Real.sqrt (1 - θ₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul : r * Real.sqrt (1 - θ₂ ^ 2) ≤ r * Real.sqrt (1 - θ₁ ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt hr
  have hpow : (r * Real.sqrt (1 - θ₂ ^ 2)) ^ n ≤ (r * Real.sqrt (1 - θ₁ ^ 2)) ^ n :=
    pow_le_pow_left₀ (by positivity) hmul n
  have hC2 : 0 ≤ C_x / 2 := by positivity
  have hprod : (C_x / 2) * (r * Real.sqrt (1 - θ₂ ^ 2)) ^ n ≤
      (C_x / 2) * (r * Real.sqrt (1 - θ₁ ^ 2)) ^ n :=
    mul_le_mul_of_nonneg_left hpow hC2
  linarith

/-- Monotonicity of the admissible radius range: if $0 \le \theta_1 \le \theta_2$, $r \ge 0$, and
$r (1 - \theta_1^2)^{1/2} < 1$, then $r (1 - \theta_2^2)^{1/2} < 1$. -/
theorem mul_sqrt_one_sub_sq_lt_one_of_le {r θ₁ θ₂ : ℝ}
    (hr : 0 ≤ r) (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hlt : r * Real.sqrt (1 - θ₁ ^ 2) < 1) :
    r * Real.sqrt (1 - θ₂ ^ 2) < 1 := by
  have hsq : θ₁ ^ 2 ≤ θ₂ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - θ₂ ^ 2) ≤ Real.sqrt (1 - θ₁ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact (mul_le_mul_of_nonneg_left hsqrt hr).trans_lt hlt

/-- As $\theta \to 1^-$, the upper threshold $(1 - \theta^2)^{-1/2}$ on admissible radii $r$
grows without bound: $\lim_{\theta \to 1^-} (1 - \theta^2)^{-1/2} = +\infty$. -/
theorem tendsto_inv_sqrt_one_sub_sq_atTop :
    Tendsto (fun θ : ℝ ↦ (Real.sqrt (1 - θ ^ 2))⁻¹) (𝓝[<] 1) atTop := by
  have hcont : Continuous (fun θ : ℝ ↦ 1 - θ ^ 2) := continuous_const.sub (continuous_pow 2)
  have htend_sub : Tendsto (fun θ : ℝ ↦ 1 - θ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h0 : (1 : ℝ) - (1 : ℝ) ^ 2 = 0 := by norm_num
    rw [← h0]
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hpos_ev : ∀ᶠ θ : ℝ in 𝓝[<] 1, 0 < 1 - θ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with θ hθ
    nlinarith [hθ.1, hθ.2]
  have htend_gt : Tendsto (fun θ : ℝ ↦ 1 - θ ^ 2) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_sub hpos_ev
  have hsqrt_gt : Tendsto (fun θ : ℝ ↦ Real.sqrt (1 - θ ^ 2)) (𝓝[<] 1) (𝓝[>] 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Real.continuous_sqrt.tendsto 0).comp htend_sub |>.trans (by simp))
      (by filter_upwards [hpos_ev] with θ hθ; exact Real.sqrt_pos.mpr hθ))
  exact tendsto_inv_nhdsGT_zero.comp hsqrt_gt

/-- The linear threshold half-space
$\{x \in \mathbb{R}^n \mid 0 \le \langle \mathrm{NormedSpace.normalize}\ z, x \rangle - \theta\}$
is a convex subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_halfSpace {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, sub_nonneg] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc θ = (a + b) * θ := by rw [hab, one_mul]
    _ = a * θ + b * θ := by ring
    _ ≤ a * ⟪NormedSpace.normalize z, x⟫ + b * ⟪NormedSpace.normalize z, y⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The convex hull of the sample representations $\{x_1, \dots, x_k\}$ is contained in the
positive decision half-space of `linearThresholdHead` with $z = \bar{x}$ and
$\theta = \mathrm{minInnerThreshold}\ x$. -/
theorem convexHull_range_subset_halfSpace {n k : ℕ} [NeZero k]
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    convexHull ℝ (Set.range x) ⊆
      {y : EuclideanSpace ℝ (Fin n) |
        0 ≤ ⟪NormedSpace.normalize (empiricalMean x), y⟫ - minInnerThreshold x} := by
  refine convexHull_min ?_ (convex_halfSpace (empiricalMean x) (minInnerThreshold x))
  rintro y ⟨i, rfl⟩
  simp only [Set.mem_ofPred_eq, sub_nonneg]
  exact minInnerThreshold_le x i

/-- The few-shot linear threshold head assigns the new label $\ell_{\mathrm{new}}$ to every vector
in the convex hull of the sample representations $\{x_1, \dots, x_k\}$. -/
theorem linearThresholdHead_eq_of_mem_convexHull {L : Type*} {n k : ℕ} [NeZero k]
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (x : Fin k → EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ (Set.range x)) :
    linearThresholdHead g l_new (empiricalMean x) (minInnerThreshold x) y = l_new :=
  linearThresholdHead_of_nonneg g l_new (empiricalMean x) (minInnerThreshold x)
    (convexHull_range_subset_halfSpace x hy)

/-- When the input space $U$ is a real vector space and the feature map
$f : U \toᵃ[\mathbb{R}] \mathbb{R}^n$ is affine, the composite classifier $F[g^\ast \circ f]$
assigns $\ell_{\mathrm{new}}$ to every point in the convex hull of
$\{u_{\mathrm{new}, 1}, \dots, u_{\mathrm{new}, k}\}$. -/
theorem compositeClassifier_eq_of_mem_convexHull_affine {U L : Type*}
    [AddCommGroup U] [Module ℝ U] {n k : ℕ} [NeZero k]
    (f : U →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → L)
    (u_new : Fin k → U) (l_new : L)
    {u : U} (hu : u ∈ convexHull ℝ (Set.range u_new)) :
    let x := f ∘ u_new
    let g_star := linearThresholdHead g l_new (empiricalMean x) (minInnerThreshold x)
    compositeClassifier f g_star u = l_new := by
  intro x g_star
  rw [compositeClassifier_apply]
  have himg : f u ∈ convexHull ℝ (Set.range x) := by
    have hrange : Set.range x = f '' Set.range u_new := Set.range_comp f u_new
    rw [hrange, ← f.image_convexHull]
    exact Set.mem_image_of_mem f hu
  exact linearThresholdHead_eq_of_mem_convexHull g l_new x himg

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for `learning_few_examples`: in every positive
dimension $n \ge 1$, `TauCeti.Probability.uniformBallMeasure 0 1` ($C_x = 1, r = 1$) and a
one-shot sample vector on the sphere of radius $4/5$ satisfy all hypotheses of
`learning_few_examples` with threshold $\theta = 4/5 \in (0, 1)$ and preservation bound
$p_e = 1 - \frac{1}{2} (3/5)^n \in (0, 1]$. -/
theorem exists_learning_few_examples_witness {n : ℕ} (hn : 0 < n) :
    ∃ (P_x : Measure (EuclideanSpace ℝ (Fin n)))
      (x : Fin 1 → EuclideanSpace ℝ (Fin n)),
      IsBoundedUnitBallDensityMeasure P_x 1 1 ∧
      (∀ i : Fin 1, x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      empiricalMean x ≠ 0 ∧
      (∀ i : Fin 1, 0 ≤ ⟪empiricalMean x, x i⟫) ∧
      minInnerThreshold x = 4 / 5 ∧
      preserveProbBound n 1 1 (minInnerThreshold x) ∈ Set.Ioc 0 1 ∧
      IsFewShotMemorizationSolution P_x id (fun _ ↦ false)
        (linearThresholdHead (fun _ ↦ false) true (empiricalMean x) (minInnerThreshold x))
        x true (preserveProbBound n 1 1 (minInnerThreshold x)) := by
  let i0 : Fin n := ⟨0, hn⟩
  let v0 : EuclideanSpace ℝ (Fin n) := (4 / 5 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)
  let x : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ v0
  let P_x : Measure (EuclideanSpace ℝ (Fin n)) := TauCeti.Probability.uniformBallMeasure 0 1
  have hP : IsBoundedUnitBallDensityMeasure P_x 1 1 :=
    isBoundedUnitBallDensityMeasure_uniformBallMeasure hn
  have hv0_norm : ‖v0‖ = 4 / 5 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hmean_eq : empiricalMean x = v0 := empiricalMean_const v0
  have hmean_ne : empiricalMean x ≠ 0 := by
    rw [hmean_eq, ← norm_ne_zero_iff, hv0_norm]
    norm_num
  have hmem : ∀ i : Fin 1,
      x i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro _
    rw [Metric.mem_closedBall, dist_zero_right, hv0_norm]
    norm_num
  have hnonneg : ∀ i : Fin 1, 0 ≤ ⟪empiricalMean x, x i⟫ := by
    intro _
    rw [hmean_eq, real_inner_self_eq_norm_sq]
    positivity
  have hθ : minInnerThreshold x = 4 / 5 := by
    apply le_antisymm
    · have hle := minInnerThreshold_le x 0
      simpa [x, hmean_eq, inner_normalize_self, hv0_norm] using hle
    · rw [le_minInnerThreshold_iff]
      intro i
      simp [x, hmean_eq, inner_normalize_self, hv0_norm]
  have hpe_mem : preserveProbBound n 1 1 (minInnerThreshold x) ∈ Set.Ioc 0 1 := by
    rw [hθ]
    refine preserveProbBound_mem_Ioc n zero_le_one zero_le_one ?_
    have hsqrt : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      have h1 : (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    rw [hsqrt, one_mul]
    have hpow_le : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨P_x, x, hP, hmem, hmean_ne, hnonneg, hθ, hpe_mem, ?_⟩
  exact learning_few_examples_latent hn (fun _ ↦ false) x true hP hmean_ne hnonneg

end Papers.arxiv_2104_12174
