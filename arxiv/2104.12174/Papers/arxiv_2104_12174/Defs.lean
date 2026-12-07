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

public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Definitions for Few-Shot and One-Shot Learning in High-Dimensional Latent Spaces

Foundational definitions, problem specifications, bounded-density ball distribution predicates,
spherical cap regions, linear threshold decision heads, and probability bound functions for the
geometric theory of few-shot and one-shot learning in `EuclideanSpace ℝ (Fin n)`, built on the
canonical unit-ball volume `Metric.unitBallVolume` and normalized direction `NormedSpace.normalize`.

## Main declarations

- **Latent-Space Classifiers and Few-Shot Learning Problems**:
  - `Papers.arxiv_2104_12174.compositeClassifier`: the composite classifier $F[g \circ f]$
    mapping inputs $u \in \mathcal{U}$ to labels $g(f(u)) \in \mathcal{L}$, with
    `compositeClassifier_def` and `compositeClassifier_apply`.
  - `Papers.arxiv_2104_12174.IsFewShotMemorizationSolution`: formal specification of learning a
    finite set of new examples while preserving existing predictions with probability at least
    $p_e$, with `isFewShotMemorizationSolution_def` and `isFewShotMemorizationSolution_iff`.
  - `Papers.arxiv_2104_12174.IsFewShotGeneralizationSolution`: formal specification of learning
    a new class distribution $P_{\mathrm{new}}$ with success probability at least $p_n$ while
    preserving existing predictions on $P_u$ with probability at least $p_e$, with
    `isFewShotGeneralizationSolution_def`, `isFewShotGeneralizationSolution_iff`, and
    `IsFewShotGeneralizationSolution.mono`.
- **Bounded-Density Ball Distributions**:
  - `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure`: probability measure on
    `EuclideanSpace ℝ (Fin n)` supported on $\mathbb{B}_n(v, c)$ with a measurable density bounded
    by $\frac{C}{V_n(\mathbb{B}_n)} \rho^n$, with `isBoundedBallDensityMeasure_def` and
    `isBoundedBallDensityMeasure_iff`.
  - `Papers.arxiv_2104_12174.IsBoundedUnitBallDensityMeasure`: probability measure supported on
    the unit ball $\mathbb{B}_n$ with density bounded by $\frac{C_x}{V_n(\mathbb{B}_n)} r^n$, with
    `isBoundedUnitBallDensityMeasure_def`, `isBoundedUnitBallDensityMeasure_iff`, and
    `IsBoundedUnitBallDensityMeasure.isBoundedBallDensityMeasure`.
- **Spherical Caps, Empirical Means, and Linear Threshold Heads**:
  - `Papers.arxiv_2104_12174.closedBallSphericalCap`,
    `Papers.arxiv_2104_12174.openBallSphericalCap`,
    `Papers.arxiv_2104_12174.unitSphericalCap`: closed and open spherical caps of
    $\mathbb{B}_n(v, c)$ and $\mathbb{B}_n$, with `*_def`, `mem_*_iff`, and bridge lemmas.
  - `Papers.arxiv_2104_12174.empiricalMean`: sample centroid
    $\bar{x} = \frac{1}{k}\sum_{i=1}^k x_i$, with `empiricalMean_def` and `empiricalMean_const`.
  - `Papers.arxiv_2104_12174.minInnerThreshold`: minimum projection threshold
    $\theta = \min_i \langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$, with
    `minInnerThreshold_def`, `minInnerThreshold_le`, `le_minInnerThreshold_iff`, and
    `minInnerThreshold_nonneg`.
  - `Papers.arxiv_2104_12174.linearThresholdHead`: the few-shot decision head $g^\ast$, with
    `linearThresholdHead_def`, `linearThresholdHead_of_nonneg`, `linearThresholdHead_of_neg`, and
    `linearThresholdHead_eq_l_new_of_le`.
- **Quasi-Orthogonality Events, Centroid Bounds, and Success Probability Functions**:
  - `Papers.arxiv_2104_12174.quasiOrthogonalEvent`,
    `Papers.arxiv_2104_12174.quasiOrthogonalScaledEvent`,
    `Papers.arxiv_2104_12174.annulusNormEvent`, `Papers.arxiv_2104_12174.centroidUpperBound`,
    `Papers.arxiv_2104_12174.centroidLowerBound`,
    `Papers.arxiv_2104_12174.centroidScaledUpperBound`,
    `Papers.arxiv_2104_12174.centroidScaledLowerBound`,
    `Papers.arxiv_2104_12174.orthogonalityErrorBound`,
    `Papers.arxiv_2104_12174.jointOrthogonalityErrorBound`,
    `Papers.arxiv_2104_12174.generalOrthogonalityErrorBound`,
    `Papers.arxiv_2104_12174.generalJointOrthogonalityErrorBound`,
    `Papers.arxiv_2104_12174.separationMargin`, `Papers.arxiv_2104_12174.preserveProbBound`,
    `Papers.arxiv_2104_12174.newClassCondProbBound`,
    `Papers.arxiv_2104_12174.newClassProbBound`,
    `Papers.arxiv_2104_12174.newClassGeneralProbBound`.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Notation (lines 99–113): `Metric.closedBall`, `Metric.unitBallVolume`, `NormedSpace.normalize`.
  - Section II.B: `compositeClassifier`.
  - Section II.C: `IsFewShotMemorizationSolution`,
    `IsFewShotGeneralizationSolution`.
  - Section II.D:
    `IsBoundedUnitBallDensityMeasure`, `IsBoundedBallDensityMeasure`.
  - Section III.A:
    `unitSphericalCap`, `empiricalMean`, `minInnerThreshold`, `linearThresholdHead`,
    `preserveProbBound`.
  - Section III.B:
    `openBallSphericalCap`, `closedBallSphericalCap`, `quasiOrthogonalEvent`,
    `quasiOrthogonalScaledEvent`, `annulusNormEvent`, `centroidUpperBound`,
    `centroidLowerBound`, `orthogonalityErrorBound`, `jointOrthogonalityErrorBound`,
    `separationMargin`, `newClassCondProbBound`, `newClassProbBound`.

## Formalization Notes

In `arXiv:2104.12174v2`, Section III.B, the spherical cap volume bound uses $v (1 -
\delta^2)^{1/2}$ instead of
$(v^2 - \delta^2)^{1/2}$ for the unscaled cap at height $\delta$, and Theorem 2 omits the
centering-event and factor-sign guards needed for Eq. (23). Both verbatim and general repaired
bound functions are provided here. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_12174

/-! ### 1. Normalized Direction Helper -/

/-- The inner product of `NormedSpace.normalize z` with `z` equals `‖z‖`. -/
theorem inner_normalize_self {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ⟪NormedSpace.normalize z, z⟫ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

/-! ### 2. Classifiers and Few-Shot Learning Problem Specifications -/

/-- The composite classifier $F[g \circ f] : \mathcal{U} \to \mathcal{L}$ formed by a latent
representation map $f : \mathcal{U} \to \mathbb{R}^n$ and a decision head
$g : \mathbb{R}^n \to \mathcal{L}$. -/
def compositeClassifier {U L : Type*} {n : ℕ}
    (f : U → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → L) : U → L :=
  g ∘ f

/-- Definitional unfolding of `compositeClassifier`. -/
theorem compositeClassifier_def {U L : Type*} {n : ℕ}
    (f : U → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → L) :
    compositeClassifier f g = g ∘ f := by rfl

@[simp, grind =]
theorem compositeClassifier_apply {U L : Type*} {n : ℕ}
    (f : U → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → L) (u : U) :
    compositeClassifier f g u = g (f u) := by rfl

/-- Formal specification of the few-shot memorization problem (learning a finite set of new
examples): $g^\ast$ assigns $\ell_{\mathrm{new}}$ to every example $u_{\mathrm{new}, i}$ and
agrees with the base classifier $g \circ f$ on inputs drawn from $P_u$ with probability at least
$p_e$. -/
def IsFewShotMemorizationSolution {U L : Type*} [MeasurableSpace U] {n k : ℕ}
    (P_u : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U)
    (l_new : L) (p_e : ℝ) : Prop :=
  (∀ i : Fin k, compositeClassifier f g_star (u_new i) = l_new) ∧
    p_e ≤ P_u.real {u : U | compositeClassifier f g_star u = compositeClassifier f g u}

/-- Definitional unfolding of `IsFewShotMemorizationSolution`. -/
theorem isFewShotMemorizationSolution_def {U L : Type*} [MeasurableSpace U] {n k : ℕ}
    (P_u : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U)
    (l_new : L) (p_e : ℝ) :
    IsFewShotMemorizationSolution P_u f g g_star u_new l_new p_e =
      ((∀ i : Fin k, compositeClassifier f g_star (u_new i) = l_new) ∧
        p_e ≤ P_u.real {u : U | compositeClassifier f g_star u = compositeClassifier f g u}) := by
  rfl

@[simp, grind =]
theorem isFewShotMemorizationSolution_iff {U L : Type*} [MeasurableSpace U] {n k : ℕ}
    (P_u : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U)
    (l_new : L) (p_e : ℝ) :
    IsFewShotMemorizationSolution P_u f g g_star u_new l_new p_e ↔
      (∀ i : Fin k, g_star (f (u_new i)) = l_new) ∧
        p_e ≤ P_u.real {u : U | g_star (f u) = g (f u)} := by
  simp [isFewShotMemorizationSolution_def]

/-- Formal specification of the few-shot class generalization problem (learning a new class from
few examples): $g^\ast$ assigns $\ell_{\mathrm{new}}$ to inputs drawn from $P_{\mathrm{new}}$ with
probability at least $p_n$ while agreeing with $g \circ f$ on inputs drawn from $P_u$ with
probability at least $p_e$. -/
def IsFewShotGeneralizationSolution {U L : Type*} [MeasurableSpace U] {n : ℕ}
    (P_u P_new : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (l_new : L) (p_n p_e : ℝ) : Prop :=
  p_n ≤ P_new.real {u : U | compositeClassifier f g_star u = l_new} ∧
    p_e ≤ P_u.real {u : U | compositeClassifier f g_star u = compositeClassifier f g u}

/-- Definitional unfolding of `IsFewShotGeneralizationSolution`. -/
theorem isFewShotGeneralizationSolution_def {U L : Type*} [MeasurableSpace U] {n : ℕ}
    (P_u P_new : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (l_new : L) (p_n p_e : ℝ) :
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new p_n p_e =
      (p_n ≤ P_new.real {u : U | compositeClassifier f g_star u = l_new} ∧
        p_e ≤ P_u.real {u : U | compositeClassifier f g_star u = compositeClassifier f g u}) := by
  rfl

@[simp, grind =]
theorem isFewShotGeneralizationSolution_iff {U L : Type*} [MeasurableSpace U] {n : ℕ}
    (P_u P_new : Measure U) (f : U → EuclideanSpace ℝ (Fin n))
    (g g_star : EuclideanSpace ℝ (Fin n) → L) (l_new : L) (p_n p_e : ℝ) :
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new p_n p_e ↔
      p_n ≤ P_new.real {u : U | g_star (f u) = l_new} ∧
        p_e ≤ P_u.real {u : U | g_star (f u) = g (f u)} := by
  simp [isFewShotGeneralizationSolution_def]

/-- Monotonicity of `IsFewShotGeneralizationSolution` under weakening of the probability thresholds
`p_n` and `p_e`. -/
theorem IsFewShotGeneralizationSolution.mono {U L : Type*} [MeasurableSpace U] {n : ℕ}
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)}
    {g g_star : EuclideanSpace ℝ (Fin n) → L} {l_new : L} {p_n p_e p_n' p_e' : ℝ}
    (h : IsFewShotGeneralizationSolution P_u P_new f g g_star l_new p_n p_e)
    (hn : p_n' ≤ p_n) (he : p_e' ≤ p_e) :
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new p_n' p_e' :=
  ⟨hn.trans h.1, he.trans h.2⟩

/-! ### 3. Bounded-Density Ball Distributions -/

/-- A Borel probability measure `P` on `EuclideanSpace ℝ (Fin n)` satisfies the bounded-density
ball condition on $\mathbb{B}_n(v, c)$ with constants $C, \rho > 0$ if $v > 0$, `P` is a
probability measure supported on `Metric.closedBall c v`, and `P` is given by a density
$p : \mathbb{R}^n \to \mathbb{R}$ on $\mathbb{B}_n(v, c)$ satisfying
$0 \le p(x) \le \frac{C}{V_n(\mathbb{B}_n)} \rho^n$ for all $x \in \mathbb{B}_n(v, c)$. -/
def IsBoundedBallDensityMeasure {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (v C ρ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < v ∧ 0 < C ∧ 0 < ρ ∧
    ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable p ∧
      (∀ x ∈ Metric.closedBall c v, 0 ≤ p x ∧ p x ≤ (C / Metric.unitBallVolume n) * ρ ^ n) ∧
      P = (volume.restrict (Metric.closedBall c v)).withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional unfolding of `IsBoundedBallDensityMeasure`. -/
theorem isBoundedBallDensityMeasure_def {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (v C ρ : ℝ) :
    IsBoundedBallDensityMeasure P c v C ρ =
      (IsProbabilityMeasure P ∧ 0 < v ∧ 0 < C ∧ 0 < ρ ∧
        ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
          Measurable p ∧
          (∀ x ∈ Metric.closedBall c v,
            0 ≤ p x ∧ p x ≤ (C / Metric.unitBallVolume n) * ρ ^ n) ∧
          P = (volume.restrict (Metric.closedBall c v)).withDensity
            (fun x ↦ ENNReal.ofReal (p x))) := by
  rfl

@[simp, grind =]
theorem isBoundedBallDensityMeasure_iff {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (v C ρ : ℝ) :
    IsBoundedBallDensityMeasure P c v C ρ ↔
      IsProbabilityMeasure P ∧ 0 < v ∧ 0 < C ∧ 0 < ρ ∧
        ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
          Measurable p ∧
          (∀ x ∈ Metric.closedBall c v,
            0 ≤ p x ∧ p x ≤ (C / Metric.unitBallVolume n) * ρ ^ n) ∧
          P = (volume.restrict (Metric.closedBall c v)).withDensity
            (fun x ↦ ENNReal.ofReal (p x)) := by
  rw [isBoundedBallDensityMeasure_def]

/-- A Borel probability measure `P_x` on `EuclideanSpace ℝ (Fin n)` satisfies the bounded-density
unit-ball condition with constants $C_x, r > 0$ if it is a probability measure supported on
$\mathbb{B}_n$ with a measurable density $p_x$ bounded by
$\frac{C_x}{V_n(\mathbb{B}_n)} r^n$. -/
def IsBoundedUnitBallDensityMeasure {n : ℕ}
    (P_x : Measure (EuclideanSpace ℝ (Fin n))) (C_x r : ℝ) : Prop :=
  IsBoundedBallDensityMeasure P_x 0 1 C_x r

/-- Definitional unfolding of `IsBoundedUnitBallDensityMeasure`. -/
theorem isBoundedUnitBallDensityMeasure_def {n : ℕ}
    (P_x : Measure (EuclideanSpace ℝ (Fin n))) (C_x r : ℝ) :
    IsBoundedUnitBallDensityMeasure P_x C_x r =
      IsBoundedBallDensityMeasure P_x 0 1 C_x r := by
  rfl

@[simp, grind =]
theorem isBoundedUnitBallDensityMeasure_iff {n : ℕ}
    (P_x : Measure (EuclideanSpace ℝ (Fin n))) (C_x r : ℝ) :
    IsBoundedUnitBallDensityMeasure P_x C_x r ↔
      IsBoundedBallDensityMeasure P_x 0 1 C_x r := by
  rw [isBoundedUnitBallDensityMeasure_def]

/-- Every `IsBoundedUnitBallDensityMeasure` is an `IsBoundedBallDensityMeasure` on
$\mathbb{B}_n = \mathbb{B}_n(1, 0)$. -/
theorem IsBoundedUnitBallDensityMeasure.isBoundedBallDensityMeasure {n : ℕ}
    {P_x : Measure (EuclideanSpace ℝ (Fin n))} {C_x r : ℝ}
    (h : IsBoundedUnitBallDensityMeasure P_x C_x r) :
    IsBoundedBallDensityMeasure P_x 0 1 C_x r := by
  rwa [← isBoundedUnitBallDensityMeasure_iff]

/-! ### 4. Spherical Caps, Empirical Means, and Linear Threshold Heads -/

/-- The closed spherical cap of the ball $\mathbb{B}_n(v, c)$ in direction $z$ at cutoff $\delta$:
$\{x \in \mathbb{B}_n(v, c) \mid \langle \frac{z}{\|z\|}, x - c \rangle \ge \delta\}$. -/
def closedBallSphericalCap {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.closedBall c v | δ ≤ ⟪NormedSpace.normalize z, x - c⟫}

/-- Definitional unfolding of `closedBallSphericalCap`. -/
theorem closedBallSphericalCap_def {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    closedBallSphericalCap z c v δ =
      {x ∈ Metric.closedBall c v | δ ≤ ⟪NormedSpace.normalize z, x - c⟫} := by
  rfl

@[simp, grind =]
theorem mem_closedBallSphericalCap_iff {n : ℕ}
    {z c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ closedBallSphericalCap z c v δ ↔
      x ∈ Metric.closedBall c v ∧ δ ≤ ⟪NormedSpace.normalize z, x - c⟫ := by
  rw [closedBallSphericalCap_def]; rfl

/-- The strict (half-open) spherical cap $\mathcal{C}_n(z, c, v, \delta)$ of the ball
$\mathbb{B}_n(v, c)$ in direction $z$ at cutoff $\delta$:
$\{x \in \mathbb{B}_n(v, c) \mid \langle \frac{z}{\|z\|}, x - c \rangle > \delta\}$. -/
def openBallSphericalCap {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.closedBall c v | δ < ⟪NormedSpace.normalize z, x - c⟫}

/-- Definitional unfolding of `openBallSphericalCap`. -/
theorem openBallSphericalCap_def {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    openBallSphericalCap z c v δ =
      {x ∈ Metric.closedBall c v | δ < ⟪NormedSpace.normalize z, x - c⟫} := by
  rfl

@[simp, grind =]
theorem mem_openBallSphericalCap_iff {n : ℕ}
    {z c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ openBallSphericalCap z c v δ ↔
      x ∈ Metric.closedBall c v ∧ δ < ⟪NormedSpace.normalize z, x - c⟫ := by
  rw [openBallSphericalCap_def]; rfl

/-- Every strict spherical cap is contained in the corresponding closed spherical cap. -/
theorem openBallSphericalCap_subset_closedBallSphericalCap {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    openBallSphericalCap z c v δ ⊆ closedBallSphericalCap z c v δ := by
  intro _ hx
  rw [mem_openBallSphericalCap_iff] at hx
  rw [mem_closedBallSphericalCap_iff]
  exact ⟨hx.1, hx.2.le⟩

/-- The spherical cap $\mathcal{C}_n(z, \theta)$ of the unit ball $\mathbb{B}_n$ in direction $z$
at threshold $\theta$:
$\{x \in \mathbb{B}_n \mid \langle \frac{z}{\|z\|}, x \rangle - \theta \ge 0\}$. -/
def unitSphericalCap {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.closedBall 0 1 | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ}

/-- Definitional unfolding of `unitSphericalCap`. -/
theorem unitSphericalCap_def {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    unitSphericalCap z θ =
      {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
        0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ} := by
  rfl

@[simp, grind =]
theorem mem_unitSphericalCap_iff {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} {θ : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ unitSphericalCap z θ ↔
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        θ ≤ ⟪NormedSpace.normalize z, x⟫ := by
  simp [unitSphericalCap_def, sub_nonneg]

/-- `unitSphericalCap z θ` coincides with `closedBallSphericalCap z 0 1 θ`. -/
theorem unitSphericalCap_eq_closedBallSphericalCap {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    unitSphericalCap z θ = closedBallSphericalCap z 0 1 θ := by
  ext x
  simp [mem_unitSphericalCap_iff, mem_closedBallSphericalCap_iff]

/-- The empirical mean (centroid) $\bar{x} = \frac{1}{k} \sum_{i=1}^k x_i$ of a finite family of
$k$ vectors in `EuclideanSpace ℝ (Fin n)`. -/
def empiricalMean {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (k : ℝ)⁻¹ • ∑ i : Fin k, x i

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    empiricalMean x = (k : ℝ)⁻¹ • ∑ i : Fin k, x i := by rfl

@[simp]
theorem empiricalMean_const {n k : ℕ} [NeZero k] (c : EuclideanSpace ℝ (Fin n)) :
    empiricalMean (fun _ : Fin k ↦ c) = c := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [empiricalMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- The minimum projection threshold
$\theta = \min_{i \in \{1, \dots, k\}} \langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$
for a nonempty sample $x : \mathrm{Fin}\ k \to \mathbb{R}^n$. -/
def minInnerThreshold {n k : ℕ} [NeZero k] (x : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne k)))
  Finset.univ.inf' hne (fun i : Fin k ↦ ⟪NormedSpace.normalize (empiricalMean x), x i⟫)

/-- Definitional unfolding of `minInnerThreshold`. -/
theorem minInnerThreshold_def {n k : ℕ} [NeZero k] (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    minInnerThreshold x =
      Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne k))))
        (fun i : Fin k ↦ ⟪NormedSpace.normalize (empiricalMean x), x i⟫) := by
  rfl

/-- `minInnerThreshold x` is bounded above by $\langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$
for each sample index $i$. -/
theorem minInnerThreshold_le {n k : ℕ} [NeZero k]
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    minInnerThreshold x ≤ ⟪NormedSpace.normalize (empiricalMean x), x i⟫ := by
  rw [minInnerThreshold_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- A real number `c` is at most `minInnerThreshold x` if and only if it is at most
$\langle \frac{\bar{x}}{\|\bar{x}\|}, x_i \rangle$ for all $i$. -/
@[simp, grind =]
theorem le_minInnerThreshold_iff {n k : ℕ} [NeZero k]
    (x : Fin k → EuclideanSpace ℝ (Fin n)) {c : ℝ} :
    c ≤ minInnerThreshold x ↔
      ∀ i : Fin k, c ≤ ⟪NormedSpace.normalize (empiricalMean x), x i⟫ := by
  rw [minInnerThreshold_def, Finset.le_inf'_iff]
  simp

/-- If $\langle \bar{x}, x_i \rangle \ge 0$ for all $i$, then `0 ≤ minInnerThreshold x`. -/
theorem minInnerThreshold_nonneg {n k : ℕ} [NeZero k]
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hnonneg : ∀ i : Fin k, 0 ≤ ⟪empiricalMean x, x i⟫) :
    0 ≤ minInnerThreshold x := by
  rw [le_minInnerThreshold_iff]
  intro i
  rw [NormedSpace.normalize, real_inner_smul_left]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hnonneg i)

/-- The linear threshold decision head $g^\ast : \mathbb{R}^n \to \mathcal{L}$ defined by
$g^\ast(x) = \ell_{\mathrm{new}}$ if $\langle \frac{z}{\|z\|}, x \rangle - \theta \ge 0$ and
$g(x)$ otherwise. -/
def linearThresholdHead {L : Type*} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : L :=
  have := Classical.propDecidable (0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ)
  if 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ then l_new else g x

/-- Definitional unfolding of `linearThresholdHead`. -/
theorem linearThresholdHead_def {L : Type*} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearThresholdHead g l_new z θ x =
      (have := Classical.propDecidable (0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ)
      if 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ then l_new else g x) := by
  rfl

@[simp]
theorem linearThresholdHead_of_nonneg {L : Type*} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ) :
    linearThresholdHead g l_new z θ x = l_new := by
  simp [linearThresholdHead_def, h]

@[simp]
theorem linearThresholdHead_of_neg {L : Type*} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : ⟪NormedSpace.normalize z, x⟫ - θ < 0) :
    linearThresholdHead g l_new z θ x = g x := by
  simp [linearThresholdHead_def, not_le.mpr h]

/-- When $\theta \le \langle \frac{z}{\|z\|}, x \rangle$, `linearThresholdHead` evaluates to
`l_new`. -/
theorem linearThresholdHead_eq_l_new_of_le {L : Type*} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (h : θ ≤ ⟪NormedSpace.normalize z, x⟫) :
    linearThresholdHead g l_new z θ x = l_new :=
  linearThresholdHead_of_nonneg g l_new z θ (sub_nonneg.mpr h)

/-! ### 5. Quasi-Orthogonality Events, Centroid Bounds, and Success Probability Functions -/

/-- The pairwise quasi-orthogonality event $A_1$:
$|\langle x_i - c, x_j - c \rangle| \le \delta v$ for all $i \ne j$. -/
def quasiOrthogonalEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v}

/-- Definitional unfolding of `quasiOrthogonalEvent`. -/
theorem quasiOrthogonalEvent_def {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    quasiOrthogonalEvent c v δ =
      {x : Fin k → EuclideanSpace ℝ (Fin n) |
        ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v} := by
  rfl

@[simp, grind =]
theorem mem_quasiOrthogonalEvent_iff {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    x ∈ quasiOrthogonalEvent c v δ ↔
      ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v := by
  rw [quasiOrthogonalEvent_def]; rfl

/-- The homogeneously scaled pairwise quasi-orthogonality event:
$|\langle x_i - c, x_j - c \rangle| \le \delta v^2$ for all $i \ne j$. -/
def quasiOrthogonalScaledEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v ^ 2}

/-- Definitional unfolding of `quasiOrthogonalScaledEvent`. -/
theorem quasiOrthogonalScaledEvent_def {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    quasiOrthogonalScaledEvent c v δ =
      {x : Fin k → EuclideanSpace ℝ (Fin n) |
        ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v ^ 2} := by
  rfl

@[simp, grind =]
theorem mem_quasiOrthogonalScaledEvent_iff {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    x ∈ quasiOrthogonalScaledEvent c v δ ↔
      ∀ i j : Fin k, i ≠ j → |⟪x i - c, x j - c⟫| ≤ δ * v ^ 2 := by
  rw [quasiOrthogonalScaledEvent_def]; rfl

/-- The spherical shell lower-norm event $A_2$:
$\|x_i - c\| \ge (1 - \varepsilon) v$ for all $i$. -/
def annulusNormEvent {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v ε : ℝ) :
    Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin k, (1 - ε) * v ≤ ‖x i - c‖}

/-- Definitional unfolding of `annulusNormEvent`. -/
theorem annulusNormEvent_def {n k : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) (v ε : ℝ) :
    annulusNormEvent c v ε =
      {x : Fin k → EuclideanSpace ℝ (Fin n) | ∀ i : Fin k, (1 - ε) * v ≤ ‖x i - c‖} := by
  rfl

@[simp, grind =]
theorem mem_annulusNormEvent_iff {n k : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} {v ε : ℝ} (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    x ∈ annulusNormEvent c v ε ↔ ∀ i : Fin k, (1 - ε) * v ≤ ‖x i - c‖ := by
  rw [annulusNormEvent_def]; rfl

/-- The upper bound $U(k, \delta) = \frac{v^2}{k} + \frac{k - 1}{k} v \delta$ on the squared
distance $\|\bar{x} - c\|^2$ of the empirical mean from the ball center $c$. -/
def centroidUpperBound (k : ℕ) (v δ : ℝ) : ℝ :=
  v ^ 2 / k + ((k : ℝ) - 1) / k * v * δ

/-- Definitional unfolding of `centroidUpperBound`. -/
theorem centroidUpperBound_def (k : ℕ) (v δ : ℝ) :
    centroidUpperBound k v δ = v ^ 2 / k + ((k : ℝ) - 1) / k * v * δ := by
  rfl

/-- The lower bound $L(k, \delta, \varepsilon) = \frac{(1 - \varepsilon)^2 v^2}{k} -
\frac{k - 1}{k} v \delta$ on $\|\bar{x} - c\|^2$. -/
def centroidLowerBound (k : ℕ) (v δ ε : ℝ) : ℝ :=
  ((1 - ε) ^ 2 * v ^ 2) / k - ((k : ℝ) - 1) / k * v * δ

/-- Definitional unfolding of `centroidLowerBound`. -/
theorem centroidLowerBound_def (k : ℕ) (v δ ε : ℝ) :
    centroidLowerBound k v δ ε = ((1 - ε) ^ 2 * v ^ 2) / k - ((k : ℝ) - 1) / k * v * δ := by
  rfl

/-- The homogeneously scaled upper bound
$U_{\mathrm{scaled}}(k, \delta) = \frac{v^2}{k} + \frac{k - 1}{k} v^2 \delta$ on
$\|\bar{x} - c\|^2$. -/
def centroidScaledUpperBound (k : ℕ) (v δ : ℝ) : ℝ :=
  v ^ 2 / k + ((k : ℝ) - 1) / k * v ^ 2 * δ

/-- Definitional unfolding of `centroidScaledUpperBound`. -/
theorem centroidScaledUpperBound_def (k : ℕ) (v δ : ℝ) :
    centroidScaledUpperBound k v δ = v ^ 2 / k + ((k : ℝ) - 1) / k * v ^ 2 * δ := by
  rfl

/-- The homogeneously scaled lower bound
$L_{\mathrm{scaled}}(k, \delta, \varepsilon) = \frac{(1 - \varepsilon)^2 v^2}{k} -
\frac{k - 1}{k} v^2 \delta$ on $\|\bar{x} - c\|^2$. -/
def centroidScaledLowerBound (k : ℕ) (v δ ε : ℝ) : ℝ :=
  ((1 - ε) ^ 2 * v ^ 2) / k - ((k : ℝ) - 1) / k * v ^ 2 * δ

/-- Definitional unfolding of `centroidScaledLowerBound`. -/
theorem centroidScaledLowerBound_def (k : ℕ) (v δ ε : ℝ) :
    centroidScaledLowerBound k v δ ε =
      ((1 - ε) ^ 2 * v ^ 2) / k - ((k : ℝ) - 1) / k * v ^ 2 * δ := by
  rfl

/-- The quasi-orthogonality tail bound
$R_\delta(n, k, v, \rho, \delta) =
C_{\mathrm{new}} \frac{k(k-1)}{2} [\rho v (1 - \delta^2)^{1/2}]^n$. -/
def orthogonalityErrorBound (n k : ℕ) (C_new v ρ δ : ℝ) : ℝ :=
  C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n

/-- Definitional unfolding of `orthogonalityErrorBound`. -/
theorem orthogonalityErrorBound_def (n k : ℕ) (C_new v ρ δ : ℝ) :
    orthogonalityErrorBound n k C_new v ρ δ =
      C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  rfl

/-- The joint quasi-orthogonality and shell tail bound
$R_{\varepsilon, \delta}(n, k, v, \rho, \delta, \varepsilon) =
C_{\mathrm{new}} k [\rho v (1 - \varepsilon)]^n + R_\delta(n, k, v, \rho, \delta)$. -/
def jointOrthogonalityErrorBound (n k : ℕ) (C_new v ρ δ ε : ℝ) : ℝ :=
  C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n + orthogonalityErrorBound n k C_new v ρ δ

/-- Definitional unfolding of `jointOrthogonalityErrorBound`. -/
theorem jointOrthogonalityErrorBound_def (n k : ℕ) (C_new v ρ δ ε : ℝ) :
    jointOrthogonalityErrorBound n k C_new v ρ δ ε =
      C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n + orthogonalityErrorBound n k C_new v ρ δ := by
  rfl

/-- The arbitrary-radius unscaled quasi-orthogonality tail bound
$R_{\delta,\mathrm{gen}}(n, k, v, \rho, \delta) =
C_{\mathrm{new}} \frac{k(k-1)}{2} [\rho (v^2 - \delta^2)^{1/2}]^n$. -/
def generalOrthogonalityErrorBound (n k : ℕ) (C_new v ρ δ : ℝ) : ℝ :=
  C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n

/-- Definitional unfolding of `generalOrthogonalityErrorBound`. -/
theorem generalOrthogonalityErrorBound_def (n k : ℕ) (C_new v ρ δ : ℝ) :
    generalOrthogonalityErrorBound n k C_new v ρ δ =
      C_new * ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  rfl

/-- The arbitrary-radius unscaled joint tail bound
$R_{\varepsilon, \delta, \mathrm{gen}}(n, k, v, \rho, \delta, \varepsilon) =
C_{\mathrm{new}} k [\rho v (1 - \varepsilon)]^n +
R_{\delta,\mathrm{gen}}(n, k, v, \rho, \delta)$. -/
def generalJointOrthogonalityErrorBound (n k : ℕ) (C_new v ρ δ ε : ℝ) : ℝ :=
  C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n + generalOrthogonalityErrorBound n k C_new v ρ δ

/-- Definitional unfolding of `generalJointOrthogonalityErrorBound`. -/
theorem generalJointOrthogonalityErrorBound_def (n k : ℕ) (C_new v ρ δ ε : ℝ) :
    generalJointOrthogonalityErrorBound n k C_new v ρ δ ε =
      C_new * (k : ℝ) * (ρ * v * (1 - ε)) ^ n + generalOrthogonalityErrorBound n k C_new v ρ δ := by
  rfl

/-- The empirical separation margin
$\Delta = \|\bar{x}\| - \left(\frac{v^2}{k} + \frac{k - 1}{k} v \delta\right)^{1/2}$. -/
def separationMargin {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) (v δ : ℝ) : ℝ :=
  ‖empiricalMean x‖ - Real.sqrt (centroidUpperBound k v δ)

/-- Definitional unfolding of `separationMargin`. -/
theorem separationMargin_def {n k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    separationMargin x v δ = ‖empiricalMean x‖ - Real.sqrt (centroidUpperBound k v δ) := by
  rfl

/-- The probability lower bound
$p_e = 1 - \frac{C_x}{2} [r (1 - \theta^2)^{1/2}]^n$
for preserving existing classifier decisions on $P_u$. -/
def preserveProbBound (n : ℕ) (C_x r θ : ℝ) : ℝ :=
  1 - (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n

/-- Definitional unfolding of `preserveProbBound`. -/
theorem preserveProbBound_def (n : ℕ) (C_x r θ : ℝ) :
    preserveProbBound n C_x r θ = 1 - (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n := by
  rfl

/-- The conditional new-class classification success probability lower bound
$1 - \frac{C_{\mathrm{new}, x}}{2} [\rho (v^2 - (\Delta - \theta)^2)^{1/2}]^n$. -/
def newClassCondProbBound (n : ℕ) (C_new_x ρ v Δ θ : ℝ) : ℝ :=
  1 - (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n

/-- Definitional unfolding of `newClassCondProbBound`. -/
theorem newClassCondProbBound_def (n : ℕ) (C_new_x ρ v Δ θ : ℝ) :
    newClassCondProbBound n C_new_x ρ v Δ θ =
      1 - (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n := by
  rfl

/-- The full new-class classification success probability lower bound
$p_n = \left(1 - \frac{C_{\mathrm{new}, x}}{2} [\rho (v^2 - (\Delta - \theta)^2)^{1/2}]^n\right)
\left(1 - C_{\mathrm{new}} \frac{k(k-1)}{2} [\rho v (1 - \delta^2)^{1/2}]^n\right)$. -/
def newClassProbBound (n k : ℕ) (C_new_x ρ v δ Δ θ : ℝ) : ℝ :=
  newClassCondProbBound n C_new_x ρ v Δ θ * (1 - orthogonalityErrorBound n k C_new_x v ρ δ)

/-- Definitional unfolding of `newClassProbBound`. -/
theorem newClassProbBound_def (n k : ℕ) (C_new_x ρ v δ Δ θ : ℝ) :
    newClassProbBound n k C_new_x ρ v δ Δ θ =
      newClassCondProbBound n C_new_x ρ v Δ θ *
        (1 - orthogonalityErrorBound n k C_new_x v ρ δ) := by
  rfl

/-- The arbitrary-radius unscaled new-class classification success probability lower bound
$p_{n,\mathrm{gen}} =
\left(1 - \frac{C_{\mathrm{new}, x}}{2} [\rho (v^2 - (\Delta - \theta)^2)^{1/2}]^n\right)
\left(1 - C_{\mathrm{new}} \frac{k(k-1)}{2} [\rho (v^2 - \delta^2)^{1/2}]^n\right)$. -/
def newClassGeneralProbBound (n k : ℕ) (C_new_x ρ v δ Δ θ : ℝ) : ℝ :=
  newClassCondProbBound n C_new_x ρ v Δ θ *
    (1 - generalOrthogonalityErrorBound n k C_new_x v ρ δ)

/-- Definitional unfolding of `newClassGeneralProbBound`. -/
theorem newClassGeneralProbBound_def (n k : ℕ) (C_new_x ρ v δ Δ θ : ℝ) :
    newClassGeneralProbBound n k C_new_x ρ v δ Δ θ =
      newClassCondProbBound n C_new_x ρ v Δ θ *
        (1 - generalOrthogonalityErrorBound n k C_new_x v ρ δ) := by
  rfl

end Papers.arxiv_2104_12174
