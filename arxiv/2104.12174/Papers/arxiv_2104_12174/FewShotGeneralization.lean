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

public import Papers.arxiv_2104_12174.CentroidConcentration
public import Papers.arxiv_2104_12174.FewShotMemorization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Few-Shot Generalization: Learning a New Class from Few Examples

Formalization of the realization-level and sample-distribution forms of Theorem 2 in Section III.B
of `arXiv:2104.12174v2`: hyperplane separation geometry, conditional new-class classification
bounds, realization-level solutions to Problem 2 under centering and factor-sign guards, and
sample-distribution bounds over i.i.d. $k$-shot draws (`Measure.pi` and `iIndepFun`).

## Main declarations

- **Hyperplane Separation Geometry**:
  - `Papers.arxiv_2104_12174.empiricalMean_ne_zero_of_separationMargin_pos`,
    `Papers.arxiv_2104_12174.inner_normalize_empiricalMean_center_ge`,
    `Papers.arxiv_2104_12174.mem_openBallSphericalCap_neg_of_lt_threshold`: when
    $\|\bar{x} - c\|^2 \le U(k, \delta)$ and $\Delta > 0$,
    $\langle \frac{\bar{x}}{\|\bar{x}\|}, c \rangle \ge \Delta$ and any misclassified new-class
    point in $\mathbb{B}_n(v, c)$ lies in $\mathcal{C}_n(-\bar{x}, c, v, \Delta - \theta)$.
- **Realization-Level and Sample-Level Theorem 2**:
  - `Papers.arxiv_2104_12174.measureReal_linearThresholdHead_newClass_ge_latent`,
    `Papers.arxiv_2104_12174.measureReal_linearThresholdHead_newClass_comp_ge`: conditional
    new-class probability lower bound `newClassCondProbBound n C_new_x ρ v Δ θ`.
  - `Papers.arxiv_2104_12174.learning_from_few_examples_cond`,
    `Papers.arxiv_2104_12174.learning_from_few_examples`,
    `Papers.arxiv_2104_12174.learning_from_few_examples_general`: realization-level solutions to
    Problem 2 (`IsFewShotGeneralizationSolution`) under the centering and error-bound guards.
  - `Papers.arxiv_2104_12174.measureReal_learning_from_few_examples_sample_ge_of_le_one`,
    `Papers.arxiv_2104_12174.measureReal_learning_from_few_examples_sample_ge_general`,
    `measureReal_iIndepFun_learning_from_few_examples_sample_ge_of_le_one`,
    `measureReal_iIndepFun_learning_from_few_examples_sample_ge_general` (in
    `Papers.arxiv_2104_12174`): sample-distribution bounds over i.i.d. $k$-shot draws without
    centering assumptions on a fixed realization.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section III.B, Theorem 2 (`\label{thm:learning_from_few_examples}`,
    lines 512–570): `inner_normalize_empiricalMean_center_ge`,
    `mem_openBallSphericalCap_neg_of_lt_threshold`, `learning_from_few_examples_cond`,
    `learning_from_few_examples`, `learning_from_few_examples_general`,
    `measureReal_learning_from_few_examples_sample_ge_of_le_one`,
    `measureReal_learning_from_few_examples_sample_ge_general`, and `iIndepFun` variants.

## Formalization Notes

- Theorem 2 inherits the radius-$v$ scaling of Lemma 1 through
  $R_\delta(n, k, v, \rho, \delta)$. In addition, the literal realization-level reading of Eq. (23)
  omits the centering guard $\|\bar{x} - c\|^2 \le U(k, \delta)$ and the factor-sign guard
  $R_\delta \le 1$, both refuted in `Papers/arxiv_2104_12174/Counterexamples.lean`. The
  unconditional joint `(Measure.pi P_new).prod P_new` version and high-dimensional asymptotics
  appear in `Papers/arxiv_2104_12174/JointGeneralization.lean`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12174

/-! ### 1. Hyperplane Separation Geometry and Realization-Level Theorem 2 -/

/-- If `0 < separationMargin x v δ`, then `empiricalMean x ≠ 0`. -/
theorem empiricalMean_ne_zero_of_separationMargin_pos {n k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {v δ : ℝ}
    (hΔ : 0 < separationMargin x v δ) :
    empiricalMean x ≠ 0 := by
  rw [separationMargin_def] at hΔ
  have hsqrt : 0 ≤ Real.sqrt (centroidUpperBound k v δ) := Real.sqrt_nonneg _
  have hpos : 0 < ‖empiricalMean x‖ := by linarith
  exact norm_ne_zero_iff.mp hpos.ne'

/-- If $\|\bar{x} - c\|^2 \le U(k, \delta)$, then the projection of the true ball center $c$ onto
`NormedSpace.normalize (empiricalMean x)` is at least the separation margin
$\Delta = \|\bar{x}\| - \sqrt{U(k, \delta)}$:
$$\left\langle \frac{\bar{x}}{\|\bar{x}\|}, c \right\rangle \ge \Delta.$$ -/
theorem inner_normalize_empiricalMean_center_ge {n k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} {v δ : ℝ}
    (hcenter : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ) :
    separationMargin x v δ ≤ ⟪NormedSpace.normalize (empiricalMean x), c⟫ := by
  rw [separationMargin_def]
  have hdist : ‖empiricalMean x - c‖ ≤ Real.sqrt (centroidUpperBound k v δ) := by
    rw [← Real.sqrt_sq (norm_nonneg (empiricalMean x - c))]
    exact Real.sqrt_le_sqrt hcenter
  have hdecomp : ⟪NormedSpace.normalize (empiricalMean x), c⟫ =
      ‖empiricalMean x‖ - ⟪NormedSpace.normalize (empiricalMean x), empiricalMean x - c⟫ := by
    have hsub : c = empiricalMean x - (empiricalMean x - c) := by abel
    conv_lhs => rw [hsub]
    rw [inner_sub_right, inner_normalize_self]
  have hinner_le : ⟪NormedSpace.normalize (empiricalMean x), empiricalMean x - c⟫ ≤
      ‖empiricalMean x - c‖ := by
    by_cases hmean : empiricalMean x = 0
    · simp [hmean]
    · calc ⟪NormedSpace.normalize (empiricalMean x), empiricalMean x - c⟫
          ≤ ‖NormedSpace.normalize (empiricalMean x)‖ * ‖empiricalMean x - c‖ :=
            real_inner_le_norm _ _
        _ = ‖empiricalMean x - c‖ := by rw [NormedSpace.norm_normalize hmean, one_mul]
  linarith

/-- If $\|\bar{x} - c\|^2 \le U(k, \delta)$, then every point $y \in \mathbb{B}_n(v, c)$ lying on
the negative side $\langle \mathrm{NormedSpace.normalize}(\bar{x}), y \rangle - \theta < 0$ of the
decision hyperplane belongs to the strict spherical cap
`openBallSphericalCap (-empiricalMean x) c v (separationMargin x v δ - θ)`. -/
theorem mem_openBallSphericalCap_neg_of_lt_threshold {n k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n)} {v δ θ : ℝ}
    (hcenter : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy_ball : y ∈ Metric.closedBall c v)
    (hy_lt : ⟪NormedSpace.normalize (empiricalMean x), y⟫ - θ < 0) :
    y ∈ openBallSphericalCap (-empiricalMean x) c v (separationMargin x v δ - θ) := by
  rw [mem_openBallSphericalCap_iff]
  refine ⟨hy_ball, ?_⟩
  have hcenter_ge := inner_normalize_empiricalMean_center_ge hcenter
  rw [NormedSpace.normalize_neg, inner_neg_left, inner_sub_right]
  linarith

/-- Under `IsBoundedBallDensityMeasure P_new_x c v C_new_x ρ`, if the sample $x$ satisfies
$\|\bar{x} - c\|^2 \le U(k, \delta)$ with $\Delta = \mathrm{separationMargin}\ x\ v\ \delta > 0$
and $\theta \le \Delta$, then `linearThresholdHead g l_new (empiricalMean x) θ` assigns
$\ell_{\mathrm{new}}$ to a random draw $y \sim P_{\mathrm{new}, x}$ with probability at least
`newClassCondProbBound n C_new_x ρ v Δ θ`. -/
theorem measureReal_linearThresholdHead_newClass_ge_latent {L : Type*}
    {n k : ℕ} (hn : 0 < n)
    {P_new_x : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
    {v C_new_x ρ : ℝ} (hP_new : IsBoundedBallDensityMeasure P_new_x c v C_new_x ρ)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {x : Fin k → EuclideanSpace ℝ (Fin n)} {δ θ : ℝ}
    (hcenter : ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    (hΔ : 0 < separationMargin x v δ)
    (hθ_le : θ ≤ separationMargin x v δ) :
    newClassCondProbBound n C_new_x ρ v (separationMargin x v δ) θ ≤
      P_new_x.real
        {y : EuclideanSpace ℝ (Fin n) |
          linearThresholdHead g l_new (empiricalMean x) θ y = l_new} := by
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have : IsProbabilityMeasure P_new_x := hP_new'.1
  let z := empiricalMean x
  let Δ := separationMargin x v δ
  have hz : z ≠ 0 := empiricalMean_ne_zero_of_separationMargin_pos hΔ
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, y⟫ - θ}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).sub continuous_const)).measurableSet
  have hH_sub : H ⊆ {y : EuclideanSpace ℝ (Fin n) | linearThresholdHead g l_new z θ y = l_new} := by
    intro y hy
    exact linearThresholdHead_of_nonneg g l_new z θ hy
  have h1 : P_new_x.real H ≤
      P_new_x.real {y : EuclideanSpace ℝ (Fin n) | linearThresholdHead g l_new z θ y = l_new} :=
    measureReal_mono hH_sub
  have h2 : P_new_x.real Hᶜ = 1 - P_new_x.real H := by
    rw [measureReal_compl hH_meas, probReal_univ]
  have hcompl_inter_sub : Hᶜ ∩ Metric.closedBall c v ⊆
      closedBallSphericalCap (-z) c v (Δ - θ) := by
    rintro y ⟨hy_compl, hy_ball⟩
    simp only [H, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy_compl
    exact openBallSphericalCap_subset_closedBallSphericalCap (-z) c v (Δ - θ)
      (mem_openBallSphericalCap_neg_of_lt_threshold hcenter hy_ball hy_compl)
  have h3 : P_new_x.real Hᶜ ≤ (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n := by
    have hle1 := hP_new.measureReal_le hH_meas.compl
    have hfin : volume (closedBallSphericalCap (-z) c v (Δ - θ)) ≠ ⊤ :=
      ((measure_mono (fun _ h ↦ by rw [mem_closedBallSphericalCap_iff] at h; exact h.1)).trans_lt
        measure_closedBall_lt_top).ne
    have hvol_mono : volume.real (Hᶜ ∩ Metric.closedBall c v) ≤
        volume.real (closedBallSphericalCap (-z) c v (Δ - θ)) :=
      measureReal_mono hcompl_inter_sub hfin
    have hcap := measureReal_closedBallSphericalCap_le hn (neg_ne_zero.mpr hz) c
      hP_new'.2.1.le (sub_nonneg.mpr hθ_le)
    have hC : 0 ≤ C_new_x := hP_new'.2.2.1.le
    have hρ : 0 ≤ ρ := hP_new'.2.2.2.1.le
    have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
    have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
    calc P_new_x.real Hᶜ
        ≤ (C_new_x / Metric.unitBallVolume n) * ρ ^ n *
            volume.real (Hᶜ ∩ Metric.closedBall c v) := hle1
      _ ≤ (C_new_x / Metric.unitBallVolume n) * ρ ^ n *
            ((Metric.unitBallVolume n / 2) * (Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n) := by
          gcongr
          exact hvol_mono.trans hcap
      _ = (C_new_x / 2) * (ρ * Real.sqrt (v ^ 2 - (Δ - θ) ^ 2)) ^ n := by
          rw [mul_pow]
          field_simp [hvol_ne]
  rw [newClassCondProbBound_def]
  linarith

/-- If `P.map f` is a probability measure for a measurable map $f$, then `P` is a probability
measure. -/
private lemma isProbabilityMeasure_of_map {U α : Type*} [MeasurableSpace U] [MeasurableSpace α]
    {P : Measure U} {f : U → α} (hf : Measurable f)
    [IsProbabilityMeasure (P.map f)] :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have hmap := Measure.map_apply hf MeasurableSet.univ (μ := P)
  rw [Set.preimage_univ] at hmap
  exact hmap.symm.trans (measure_univ (μ := P.map f))

/-- Under `IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ` for a measurable feature map
$f : \mathcal{U} \to \mathbb{R}^n$, if the sample
$u_{\mathrm{new}} : \mathrm{Fin}\ k \to \mathcal{U}$ has latent representations
$x = f \circ u_{\mathrm{new}}$ satisfying $\|\bar{x} - c\|^2 \le U(k, \delta)$ with
$\Delta = \mathrm{separationMargin}\ x\ v\ \delta > 0$ and $\theta \le \Delta$, then the
composite classifier $F[g^\ast \circ f]$ assigns $\ell_{\mathrm{new}}$ to $u \sim P_{\mathrm{new}}$
with probability at least `newClassCondProbBound n C_new_x ρ v Δ θ`. -/
theorem measureReal_linearThresholdHead_newClass_comp_ge {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    (g : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U) (l_new : L)
    {δ θ : ℝ}
    (hcenter : ‖empiricalMean (f ∘ u_new) - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    (hΔ : 0 < separationMargin (f ∘ u_new) v δ)
    (hθ_le : θ ≤ separationMargin (f ∘ u_new) v δ) :
    let x := f ∘ u_new
    let Δ := separationMargin x v δ
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    newClassCondProbBound n C_new_x ρ v Δ θ ≤
      P_new.real {u : U | compositeClassifier f g_star u = l_new} := by
  intro x Δ g_star
  let P_new_x : Measure (EuclideanSpace ℝ (Fin n)) := P_new.map f
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have : IsProbabilityMeasure P_new_x := hP_new'.1
  have : IsProbabilityMeasure P_new := isProbabilityMeasure_of_map hf
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize (empiricalMean x), y⟫ - θ}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).sub continuous_const)).measurableSet
  have hpre_sub : f ⁻¹' H ⊆ {u : U | compositeClassifier f g_star u = l_new} := by
    intro u hu
    simp only [H, Set.mem_preimage, Set.mem_ofPred_eq, compositeClassifier_apply, g_star] at hu ⊢
    exact linearThresholdHead_of_nonneg g l_new (empiricalMean x) θ hu
  have h1 : P_new.real (f ⁻¹' H) ≤ P_new.real {u : U | compositeClassifier f g_star u = l_new} :=
    measureReal_mono hpre_sub
  have h2 : P_new.real (f ⁻¹' H) = P_new_x.real H := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hf hH_meas]
  have h3 := measureReal_linearThresholdHead_newClass_ge_latent hn hP_new
    (fun _ : EuclideanSpace ℝ (Fin n) ↦ False) True hcenter hΔ hθ_le
  have hH_eq : {y : EuclideanSpace ℝ (Fin n) |
      linearThresholdHead (fun _ ↦ False) True (empiricalMean x) θ y = True} = H := by
    ext y
    simp [H, linearThresholdHead_def]
  rw [hH_eq] at h3
  linarith

/-- Conditional realization-level solution to Problem 2 (`IsFewShotGeneralizationSolution`):
if the sample $u_{\mathrm{new}} : \mathrm{Fin}\ k \to \mathcal{U}$ has latent representations
$x = f \circ u_{\mathrm{new}}$ satisfying the centering bound $\|\bar{x} - c\|^2 \le U(k, \delta)$
and $\Delta = \mathrm{separationMargin}\ x\ v\ \delta > 0$, then for any
$\theta \in [\max(\Delta - v, 0), \Delta]$, the modified decision head
$g^\ast = \mathrm{linearThresholdHead}\ g\ \ell_{\mathrm{new}}\ \bar{x}\ \theta$ satisfies
`IsFewShotGeneralizationSolution` with the conditional new-class bound
`newClassCondProbBound n C_new_x ρ v Δ θ` and preservation bound `preserveProbBound n C_x r θ`. -/
theorem learning_from_few_examples_cond {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ θ : ℝ}
    (hcenter : ‖empiricalMean (f ∘ u_new) - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    (hΔ : 0 < separationMargin (f ∘ u_new) v δ)
    (hθ : θ ∈ Set.Icc (max (separationMargin (f ∘ u_new) v δ - v) 0)
      (separationMargin (f ∘ u_new) v δ)) :
    let x := f ∘ u_new
    let Δ := separationMargin x v δ
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new
      (newClassCondProbBound n C_new_x ρ v Δ θ)
      (preserveProbBound n C_x r θ) := by
  intro x Δ g_star
  have hθ_nonneg : 0 ≤ θ := (le_max_right _ _).trans hθ.1
  have hmean_ne : empiricalMean x ≠ 0 := empiricalMean_ne_zero_of_separationMargin_pos hΔ
  rw [isFewShotGeneralizationSolution_def]
  exact ⟨measureReal_linearThresholdHead_newClass_comp_ge hn hf hP_new g u_new l_new hcenter hΔ
      hθ.2,
    measureReal_linearThresholdHead_comp_eq_ge hn hf hP_u g l_new hmean_ne hθ_nonneg⟩

/-- If $0 \le R \le 1$ (or $0 \le B$ and $0 \le R$) and a real probability $p \ge 0$ satisfies
$B \le p$, then $B (1 - R) \le p$. -/
private lemma mul_one_sub_le_of_le_of_nonneg {B R p : ℝ}
    (hp0 : 0 ≤ p) (hBp : B ≤ p) (hR0 : 0 ≤ R) (hB_or_R : 0 ≤ B ∨ R ≤ 1) :
    B * (1 - R) ≤ p := by
  by_cases hB : 0 ≤ B
  · have h1 : B * (1 - R) ≤ B * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hB
      linarith
    linarith
  · push Not at hB
    rcases hB_or_R with hB0 | hR1
    · linarith
    · have h1R : 0 ≤ 1 - R := by linarith
      have hneg : B * (1 - R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB.le h1R
      linarith

/-- **Learning a new class from few examples (realization-level repaired form)**:
given a classifier $F[g \circ f]$, a sample $u_{\mathrm{new}} : \mathrm{Fin}\ k \to \mathcal{U}$
whose latent representations $x = f \circ u_{\mathrm{new}}$ satisfy the centroid concentration
bound $\|\bar{x} - c\|^2 \le U(k, \delta)$ with separation margin $\Delta > 0$,
$\theta \in [\max(\Delta - v, 0), \Delta]$, and $R_\delta \le 1$, `linearThresholdHead` solves
Problem 2 (`IsFewShotGeneralizationSolution`) with $(p_n, p_e)$. -/
theorem learning_from_few_examples {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ θ : ℝ}
    (hcenter : ‖empiricalMean (f ∘ u_new) - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    (hΔ : 0 < separationMargin (f ∘ u_new) v δ)
    (hθ : θ ∈ Set.Icc (max (separationMargin (f ∘ u_new) v δ - v) 0)
      (separationMargin (f ∘ u_new) v δ))
    (hR : orthogonalityErrorBound n k C_new_x v ρ δ ≤ 1) :
    let x := f ∘ u_new
    let Δ := separationMargin x v δ
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new
      (newClassProbBound n k C_new_x ρ v δ Δ θ)
      (preserveProbBound n C_x r θ) := by
  intro x Δ g_star
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have hcond := learning_from_few_examples_cond hn hf g u_new l_new hP_u hP_new hcenter hΔ hθ
  rw [isFewShotGeneralizationSolution_def] at hcond ⊢
  have hR_nonneg : 0 ≤ orthogonalityErrorBound n k C_new_x v ρ δ := by
    rw [orthogonalityErrorBound_def]
    have hC : 0 ≤ C_new_x := hP_new'.2.2.1.le
    have hv : 0 ≤ v := hP_new'.2.1.le
    have hρ : 0 ≤ ρ := hP_new'.2.2.2.1.le
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rcases k with _ | k
      · norm_num
      · push_cast
        ring_nf
        positivity
    positivity
  refine ⟨?_, hcond.2⟩
  rw [newClassProbBound_def]
  exact mul_one_sub_le_of_le_of_nonneg measureReal_nonneg hcond.1 hR_nonneg (Or.inr hR)

/-- Arbitrary-radius variant of `learning_from_few_examples` with
`newClassGeneralProbBound n k C_new_x ρ v δ Δ θ`. -/
theorem learning_from_few_examples_general {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (u_new : Fin k → U) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ θ : ℝ}
    (hcenter : ‖empiricalMean (f ∘ u_new) - c‖ ^ 2 ≤ centroidUpperBound k v δ)
    (hΔ : 0 < separationMargin (f ∘ u_new) v δ)
    (hθ : θ ∈ Set.Icc (max (separationMargin (f ∘ u_new) v δ - v) 0)
      (separationMargin (f ∘ u_new) v δ))
    (hR : generalOrthogonalityErrorBound n k C_new_x v ρ δ ≤ 1) :
    let x := f ∘ u_new
    let Δ := separationMargin x v δ
    let g_star := linearThresholdHead g l_new (empiricalMean x) θ
    IsFewShotGeneralizationSolution P_u P_new f g g_star l_new
      (newClassGeneralProbBound n k C_new_x ρ v δ Δ θ)
      (preserveProbBound n C_x r θ) := by
  intro x Δ g_star
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have hcond := learning_from_few_examples_cond hn hf g u_new l_new hP_u hP_new hcenter hΔ hθ
  rw [isFewShotGeneralizationSolution_def] at hcond ⊢
  have hR_nonneg : 0 ≤ generalOrthogonalityErrorBound n k C_new_x v ρ δ := by
    rw [generalOrthogonalityErrorBound_def]
    have hC : 0 ≤ C_new_x := hP_new'.2.2.1.le
    have hρ : 0 ≤ ρ := hP_new'.2.2.2.1.le
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rcases k with _ | k
      · norm_num
      · push_cast
        ring_nf
        positivity
    positivity
  refine ⟨?_, hcond.2⟩
  rw [newClassGeneralProbBound_def]
  exact mul_one_sub_le_of_le_of_nonneg measureReal_nonneg hcond.1 hR_nonneg (Or.inr hR)

/-! ### 2. Sample-Distribution Formulations (`Measure.pi` and `iIndepFun`) -/

/-- Under `Measure.pi (fun _ : Fin k ↦ P_new)`, the probability that $f \circ u_{\mathrm{new}}$
satisfies the centroid upper bound is bounded below by the latent product probability under
`Measure.pi (fun _ : Fin k ↦ P_new.map f)`. -/
private lemma measureReal_latent_centroid_le_sample {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n)
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    (δ : ℝ) :
    (Measure.pi fun _ : Fin k ↦ P_new.map f).real
        {x : Fin k → EuclideanSpace ℝ (Fin n) |
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ} ≤
      (Measure.pi fun _ : Fin k ↦ P_new).real
        {u_new : Fin k → U |
          let x := f ∘ u_new
          let Δ := separationMargin x v δ
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ ∧
          ∀ θ : ℝ, 0 < Δ → θ ∈ Set.Icc (max (Δ - v) 0) Δ →
            IsFewShotGeneralizationSolution P_u P_new f g
              (linearThresholdHead g l_new (empiricalMean x) θ) l_new
              (newClassCondProbBound n C_new_x ρ v Δ θ)
              (preserveProbBound n C_x r θ)} := by
  let P_new_x : Measure (EuclideanSpace ℝ (Fin n)) := P_new.map f
  have hP_new' := hP_new
  rw [isBoundedBallDensityMeasure_iff] at hP_new'
  have : IsProbabilityMeasure P_new_x := hP_new'.1
  have : IsProbabilityMeasure P_new := isProbabilityMeasure_of_map hf
  let E_center : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
    {x | ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ}
  have hE_meas : MeasurableSet E_center := measurableSet_norm_empiricalMean_sub_sq_le c _
  have hmap_pi : (Measure.pi fun _ : Fin k ↦ P_new).map (fun u_new (i : Fin k) ↦ f (u_new i)) =
      Measure.pi (fun _ : Fin k ↦ P_new_x) := by
    simpa [P_new_x] using (Measure.pi_map_pi (fun _ : Fin k ↦ hf.aemeasurable))
  have htuple_meas : Measurable (fun u_new : Fin k → U ↦ f ∘ u_new) :=
    Measurable.of_eval (fun i ↦ hf.comp (measurable_pi_apply i))
  have hpre_eq : (Measure.pi fun _ : Fin k ↦ P_new).real
      ((fun u_new : Fin k → U ↦ f ∘ u_new) ⁻¹' E_center) =
      (Measure.pi fun _ : Fin k ↦ P_new_x).real E_center := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply htuple_meas hE_meas]
    exact congrArg (fun μ ↦ (μ E_center).toReal) hmap_pi
  rw [← hpre_eq]
  refine measureReal_mono ?_
  intro u_new hu
  refine ⟨hu, fun θ hΔ hθ ↦ ?_⟩
  exact learning_from_few_examples_cond hn hf g u_new l_new hP_u hP_new hu hΔ hθ

/-- Sample-distribution formulation of Theorem 2 for $v \le 1$ ($n > 0$, `[NeZero k]`,
$\delta \ge 0$): over an i.i.d. sample $u_{\mathrm{new}} \sim P_{\mathrm{new}}^{\otimes k}$,
the centering and Problem-2 solution event has probability at least
$1 - R_\delta(n, k, v, \rho, \delta)$. -/
theorem measureReal_learning_from_few_examples_sample_ge_of_le_one
    {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new_x v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P_new).real
        {u_new : Fin k → U |
          let x := f ∘ u_new
          let Δ := separationMargin x v δ
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ ∧
          ∀ θ : ℝ, 0 < Δ → θ ∈ Set.Icc (max (Δ - v) 0) Δ →
            IsFewShotGeneralizationSolution P_u P_new f g
              (linearThresholdHead g l_new (empiricalMean x) θ) l_new
              (newClassCondProbBound n C_new_x ρ v Δ θ)
              (preserveProbBound n C_x r θ)} :=
  (measureReal_centroid_upper_ge_of_le_one (k := k) hn hP_new hv1 hδ).trans
    (measureReal_latent_centroid_le_sample hn hf g l_new hP_u hP_new δ)

/-- Sample-distribution formulation of Theorem 2 for arbitrary $v > 0$ ($n > 0$, `[NeZero k]`,
$\delta \ge 0$). -/
theorem measureReal_learning_from_few_examples_sample_ge_general
    {U L : Type*} [MeasurableSpace U]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new_x v ρ δ ≤
      (Measure.pi fun _ : Fin k ↦ P_new).real
        {u_new : Fin k → U |
          let x := f ∘ u_new
          let Δ := separationMargin x v δ
          ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ ∧
          ∀ θ : ℝ, 0 < Δ → θ ∈ Set.Icc (max (Δ - v) 0) Δ →
            IsFewShotGeneralizationSolution P_u P_new f g
              (linearThresholdHead g l_new (empiricalMean x) θ) l_new
              (newClassCondProbBound n C_new_x ρ v Δ θ)
              (preserveProbBound n C_x r θ)} :=
  (measureReal_centroid_upper_ge_general (k := k) hn hP_new hδ).trans
    (measureReal_latent_centroid_le_sample hn hf g l_new hP_u hP_new δ)

/-- Random-variable (`iIndepFun`) sample formulation of Theorem 2 for $v \le 1$. -/
theorem measureReal_iIndepFun_learning_from_few_examples_sample_ge_of_le_one
    {Ω U L : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    {U_sample : Fin k → Ω → U} (hU_meas : ∀ i, Measurable (U_sample i))
    (h_indep : iIndepFun U_sample μ) (hU_law : ∀ i, μ.map (U_sample i) = P_new)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ) (hv1 : v ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - orthogonalityErrorBound n k C_new_x v ρ δ ≤
      μ.real {ω : Ω |
        let u_new := fun i ↦ U_sample i ω
        let x := f ∘ u_new
        let Δ := separationMargin x v δ
        ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ ∧
        ∀ θ : ℝ, 0 < Δ → θ ∈ Set.Icc (max (Δ - v) 0) Δ →
          IsFewShotGeneralizationSolution P_u P_new f g
            (linearThresholdHead g l_new (empiricalMean x) θ) l_new
            (newClassCondProbBound n C_new_x ρ v Δ θ)
            (preserveProbBound n C_x r θ)} := by
  have hX_meas : ∀ i, Measurable (fun ω ↦ f (U_sample i ω)) := fun i ↦ hf.comp (hU_meas i)
  have hX_indep : iIndepFun (fun i ω ↦ f (U_sample i ω)) μ :=
    h_indep.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hX_law : ∀ i, μ.map (fun ω ↦ f (U_sample i ω)) = P_new.map f := by
    intro i
    change μ.map (f ∘ U_sample i) = P_new.map f
    rw [← Measure.map_map hf (hU_meas i), hU_law i]
  refine (measureReal_iIndepFun_centroid_upper_ge_of_le_one hn hX_meas hX_indep hX_law
    hP_new hv1 hδ).trans ?_
  refine measureReal_mono ?_
  intro ω hω
  exact ⟨hω, fun θ hΔ hθ ↦ learning_from_few_examples_cond hn hf g (fun i ↦ U_sample i ω)
    l_new hP_u hP_new hω hΔ hθ⟩

/-- Random-variable (`iIndepFun`) sample formulation of Theorem 2 for arbitrary $v > 0$. -/
theorem measureReal_iIndepFun_learning_from_few_examples_sample_ge_general
    {Ω U L : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} (hn : 0 < n) [NeZero k]
    {P_u P_new : Measure U} {f : U → EuclideanSpace ℝ (Fin n)} (hf : Measurable f)
    {U_sample : Fin k → Ω → U} (hU_meas : ∀ i, Measurable (U_sample i))
    (h_indep : iIndepFun U_sample μ) (hU_law : ∀ i, μ.map (U_sample i) = P_new)
    (g : EuclideanSpace ℝ (Fin n) → L) (l_new : L)
    {C_x r : ℝ} (hP_u : IsBoundedUnitBallDensityMeasure (P_u.map f) C_x r)
    {c : EuclideanSpace ℝ (Fin n)} {v C_new_x ρ : ℝ}
    (hP_new : IsBoundedBallDensityMeasure (P_new.map f) c v C_new_x ρ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - generalOrthogonalityErrorBound n k C_new_x v ρ δ ≤
      μ.real {ω : Ω |
        let u_new := fun i ↦ U_sample i ω
        let x := f ∘ u_new
        let Δ := separationMargin x v δ
        ‖empiricalMean x - c‖ ^ 2 ≤ centroidUpperBound k v δ ∧
        ∀ θ : ℝ, 0 < Δ → θ ∈ Set.Icc (max (Δ - v) 0) Δ →
          IsFewShotGeneralizationSolution P_u P_new f g
            (linearThresholdHead g l_new (empiricalMean x) θ) l_new
            (newClassCondProbBound n C_new_x ρ v Δ θ)
            (preserveProbBound n C_x r θ)} := by
  have hX_meas : ∀ i, Measurable (fun ω ↦ f (U_sample i ω)) := fun i ↦ hf.comp (hU_meas i)
  have hX_indep : iIndepFun (fun i ω ↦ f (U_sample i ω)) μ :=
    h_indep.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hX_law : ∀ i, μ.map (fun ω ↦ f (U_sample i ω)) = P_new.map f := by
    intro i
    change μ.map (f ∘ U_sample i) = P_new.map f
    rw [← Measure.map_map hf (hU_meas i), hU_law i]
  refine (measureReal_iIndepFun_centroid_upper_ge_general hn hX_meas hX_indep hX_law
    hP_new hδ).trans ?_
  refine measureReal_mono ?_
  intro ω hω
  exact ⟨hω, fun θ hΔ hθ ↦ learning_from_few_examples_cond hn hf g (fun i ↦ U_sample i ω)
    l_new hP_u hP_new hω hΔ hθ⟩

end Papers.arxiv_2104_12174
