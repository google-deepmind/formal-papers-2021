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

public import Papers.arxiv_2104_12174.Defs
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# High-Dimensional Euclidean Spherical Cap Volumes and Bounded-Density Ball Measures

Measure-theoretic infrastructure for Euclidean balls, half-balls, and spherical caps in
`EuclideanSpace ℝ (Fin n)`, together with probability bounds for distributions satisfying the
bounded-density ball assumptions and concrete verification on the canonical uniform ball law
`TauCeti.Probability.uniformBallMeasure`.

## Main declarations

- **Euclidean Ball Volume Scaling**:
  - `Papers.arxiv_2104_12174.measureReal_closedBall_eq`: real volume scaling
    $V_n(\mathbb{B}_n(r, c)) = r^n V_n(\mathbb{B}_n)$ for $n > 0$ and $r \ge 0$, connecting
    `Metric.closedBall` to `Metric.unitBallVolume`.
  - `Papers.arxiv_2104_12174.volume_closedBall_eq_mul_unitBall`: `ENNReal` Lebesgue volume
    $V_n(\mathbb{B}_n(r, c)) = \mathrm{ENNReal.ofReal}(r^n V_n(\mathbb{B}_n))$.
- **Spherical Cap Geometry and Volume Inequalities**:
  - `Papers.arxiv_2104_12174.measurableSet_closedBallSphericalCap`,
    `Papers.arxiv_2104_12174.measurableSet_openBallSphericalCap`,
    `Papers.arxiv_2104_12174.measurableSet_unitSphericalCap`: Borel measurability of spherical
    caps.
  - `Papers.arxiv_2104_12174.closedBallSphericalCap_eq_empty_of_lt`,
    `Papers.arxiv_2104_12174.openBallSphericalCap_eq_empty_of_le`: spherical caps at cutoff
    $\delta > v$ (or $\delta \ge v$ for strict caps) are empty.
  - `Papers.arxiv_2104_12174.closedBallSphericalCap_subset_shiftedHalfBall`: every spherical cap
    $\mathcal{C}_n(z, c, v, \delta)$ ($0 \le \delta \le v$, $z \ne 0$) is contained in the
    closed half-ball of radius $\sqrt{v^2 - \delta^2}$ centered at $c + \delta \frac{z}{\|z\|}$.
  - `Papers.arxiv_2104_12174.two_mul_measureReal_closedBallSphericalCap_le`,
    `Papers.arxiv_2104_12174.two_mul_measureReal_openBallSphericalCap_le`,
    `Papers.arxiv_2104_12174.measureReal_closedBallSphericalCap_le`,
    `Papers.arxiv_2104_12174.measureReal_openBallSphericalCap_le`: sharp cap volume upper bounds
    $2 V_n(\mathcal{C}_n(z, c, v, \delta)) \le V_n(\mathbb{B}_n) (\sqrt{v^2 - \delta^2})^n$.
  - `Papers.arxiv_2104_12174.measureReal_unitSphericalCap_le`: unit-ball cap volume bound
    $V_n(\mathcal{C}_n(z, \theta)) \le \frac{1}{2} V_n(\mathbb{B}_n) (\sqrt{1 - \theta^2})^n$.
  - `Papers.arxiv_2104_12174.sqrt_sq_sub_sq_le_mul_sqrt_one_sub_sq`,
    `Papers.arxiv_2104_12174.two_mul_measureReal_openBallSphericalCap_le_of_le_one`,
    `Papers.arxiv_2104_12174.two_mul_measureReal_openBallSphericalCap_mul_le`: cap volume bounds
    with factor $(v \sqrt{1 - \delta^2})^n$ for $v \le 1$ or scaled height $\delta v$.
- **Probability Bounds under Bounded-Density Ball Assumptions**:
  - `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measure_compl_closedBall`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_closedBall`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_le`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_le_of_subset`: basic
    support and density-comparison bounds.
  - `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_closedBallSphericalCap_le`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_openBallSphericalCap_le`,
    `Papers.arxiv_2104_12174.IsBoundedUnitBallDensityMeasure.measureReal_halfSpace_le`:
    spherical cap probability upper bounds.
  - `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le_of_le_one`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_mul_le`,
    `Papers.arxiv_2104_12174.IsBoundedBallDensityMeasure.measureReal_norm_sub_lt_le`: two-sided
    slab and inner-ball probability upper bounds.
- **Uniform Ball Probability Measures (`TauCeti.Probability.uniformBallMeasure`)**:
  - `Papers.arxiv_2104_12174.isBoundedBallDensityMeasure_uniformBallMeasure`,
    `Papers.arxiv_2104_12174.isBoundedUnitBallDensityMeasure_uniformBallMeasure`: verification
    that `TauCeti.Probability.uniformBallMeasure` satisfies Assumptions 1 and 2.

## Source correspondence

- `geomtery_few_shot_learning_v2.tex` (`arXiv:2104.12174v2`):
  - Section II.D:
    `IsBoundedBallDensityMeasure.measureReal_le`,
    `isBoundedBallDensityMeasure_uniformBallMeasure`,
    `isBoundedUnitBallDensityMeasure_uniformBallMeasure`.
  - Proof of Theorem 1 (lines 292–300): `measureReal_unitSphericalCap_le`,
    `IsBoundedUnitBallDensityMeasure.measureReal_halfSpace_le`.
  - Proof of Lemma 1 (`\label{eq:lem:orthogonality:1}`, lines 353–400):
    `two_mul_measureReal_openBallSphericalCap_le`,
    `two_mul_measureReal_openBallSphericalCap_le_of_le_one`,
    `two_mul_measureReal_openBallSphericalCap_mul_le`,
    `IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le`,
    `IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le_of_le_one`,
    `IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_mul_le`,
    `IsBoundedBallDensityMeasure.measureReal_norm_sub_lt_le`.

## Formalization Notes

See `README.md#formalization-notes` regarding the cap radius scaling in
`\label{eq:lem:orthogonality:2}` for $v > 1$ versus $v \le 1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_12174

/-! ### 1. Euclidean Ball Volume Scaling -/

/-- In positive dimension $n > 0$, the real Lebesgue volume of any closed ball
$\mathbb{B}_n(r, c)$ of radius $r \ge 0$ satisfies
$V_n(\mathbb{B}_n(r, c)) = r^n V_n(\mathbb{B}_n)$. -/
theorem measureReal_closedBall_eq {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) = r ^ n * Metric.unitBallVolume n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, Metric.ball_zero,
      measure_empty, ENNReal.toReal_zero, zero_pow hn.ne', zero_mul]
  · rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
      Measure.addHaar_ball_center volume c r, ← measureReal_def,
      Metric.volume_real_ball_euclideanSpace_of_pos n hr_pos, mul_comm]

/-- In positive dimension $n > 0$, the `ENNReal` Lebesgue volume of any closed ball
$\mathbb{B}_n(r, c)$ of radius $r \ge 0$ equals
$\mathrm{ENNReal.ofReal}(r^n V_n(\mathbb{B}_n))$. -/
theorem volume_closedBall_eq_mul_unitBall {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ n * Metric.unitBallVolume n) := by
  rw [← MeasureTheory.ofReal_measureReal measure_closedBall_lt_top.ne,
    measureReal_closedBall_eq hn c hr]

/-! ### 2. Spherical Cap Geometry and Half-Ball Inclusion -/

/-- Measurability of `closedBallSphericalCap`. -/
theorem measurableSet_closedBallSphericalCap {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    MeasurableSet (closedBallSphericalCap z c v δ) := by
  rw [closedBallSphericalCap_def]
  change MeasurableSet (Metric.closedBall c v ∩ {x | δ ≤ ⟪NormedSpace.normalize z, x - c⟫})
  refine measurableSet_closedBall.inter ?_
  exact (isClosed_le continuous_const
    (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet

/-- Measurability of `openBallSphericalCap`. -/
theorem measurableSet_openBallSphericalCap {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) (v δ : ℝ) :
    MeasurableSet (openBallSphericalCap z c v δ) := by
  rw [openBallSphericalCap_def]
  change MeasurableSet (Metric.closedBall c v ∩ {x | δ < ⟪NormedSpace.normalize z, x - c⟫})
  refine measurableSet_closedBall.inter ?_
  exact (isOpen_lt continuous_const
    (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet

/-- Measurability of `unitSphericalCap`. -/
theorem measurableSet_unitSphericalCap {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    MeasurableSet (unitSphericalCap z θ) := by
  rw [unitSphericalCap_eq_closedBallSphericalCap]
  exact measurableSet_closedBallSphericalCap z 0 1 θ

/-- For $\delta > v$ and $v \ge 0$, `closedBallSphericalCap z c v δ` is empty. -/
theorem closedBallSphericalCap_eq_empty_of_lt {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) {v δ : ℝ} (hv : 0 ≤ v) (hδ : v < δ) :
    closedBallSphericalCap z c v δ = ∅ := by
  ext x
  simp only [mem_closedBallSphericalCap_iff, Metric.mem_closedBall, dist_eq_norm,
    Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hx
  by_cases hz : z = 0
  · simp only [hz, NormedSpace.normalize_zero_eq_zero, inner_zero_left]
    linarith
  · calc ⟪NormedSpace.normalize z, x - c⟫
        ≤ ‖NormedSpace.normalize z‖ * ‖x - c‖ := real_inner_le_norm _ _
      _ = ‖x - c‖ := by rw [NormedSpace.norm_normalize hz, one_mul]
      _ ≤ v := hx
      _ < δ := hδ

/-- For $\delta \ge v$ and $v \ge 0$, `openBallSphericalCap z c v δ` is empty. -/
theorem openBallSphericalCap_eq_empty_of_le {n : ℕ}
    (z c : EuclideanSpace ℝ (Fin n)) {v δ : ℝ} (hv : 0 ≤ v) (hδ : v ≤ δ) :
    openBallSphericalCap z c v δ = ∅ := by
  ext x
  simp only [mem_openBallSphericalCap_iff, Metric.mem_closedBall, dist_eq_norm,
    Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hx
  by_cases hz : z = 0
  · simp only [hz, NormedSpace.normalize_zero_eq_zero, inner_zero_left]
    linarith
  · calc ⟪NormedSpace.normalize z, x - c⟫
        ≤ ‖NormedSpace.normalize z‖ * ‖x - c‖ := real_inner_le_norm _ _
      _ = ‖x - c‖ := by rw [NormedSpace.norm_normalize hz, one_mul]
      _ ≤ v := hx
      _ ≤ δ := hδ

/-- Every point of the spherical cap `closedBallSphericalCap z c v δ` ($0 \le \delta \le v$,
$z \ne 0$) lies in the closed half-ball of radius $\sqrt{v^2 - \delta^2}$ centered at
$c + \delta \frac{z}{\|z\|}$. -/
theorem closedBallSphericalCap_subset_shiftedHalfBall {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    (v : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    closedBallSphericalCap z c v δ ⊆
      {x ∈ Metric.closedBall (c + δ • NormedSpace.normalize z) (Real.sqrt (v ^ 2 - δ ^ 2)) |
        0 ≤ ⟪NormedSpace.normalize z, x - (c + δ • NormedSpace.normalize z)⟫} := by
  intro x hx
  rw [mem_closedBallSphericalCap_iff, Metric.mem_closedBall, dist_eq_norm] at hx
  rcases hx with ⟨hxv, hδx⟩
  have hu : ‖NormedSpace.normalize z‖ = 1 := NormedSpace.norm_normalize hz
  have hsub : x - (c + δ • NormedSpace.normalize z) =
      (x - c) - δ • NormedSpace.normalize z := by
    abel
  have hinner_u : ⟪NormedSpace.normalize z, NormedSpace.normalize z⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hnorm_sq : ‖x - (c + δ • NormedSpace.normalize z)‖ ^ 2 ≤ v ^ 2 - δ ^ 2 := by
    rw [hsub, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm (NormedSpace.normalize z) (x - c),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ0, hu, mul_one]
    have hnorm_le : ‖x - c‖ ^ 2 ≤ v ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg ((norm_nonneg _).trans hxv)]; exact hxv)
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_sq
  · rw [hsub, inner_sub_right, real_inner_smul_right, hinner_u, mul_one]
    linarith

/-! ### 3. Half-Ball and Spherical Cap Volume Inequalities -/

/-- For any nonzero vector $u$, the orthogonal hyperplane $\{y \mid \langle u, y \rangle = 0\}$
has Lebesgue measure zero. -/
private lemma volume_hyperplane_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    volume {y : EuclideanSpace ℝ (Fin n) | ⟪u, y⟫ = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hu_mem : u ∈ K := htop.symm ▸ Submodule.mem_top
    have hu_zero : ⟪u, u⟫ = 0 := hu_mem
    exact hu (inner_self_eq_zero.mp hu_zero)
  have hset : {y : EuclideanSpace ℝ (Fin n) | ⟪u, y⟫ = 0} = (K : Set (EuclideanSpace ℝ (Fin n))) :=
    rfl
  rw [hset]
  exact Measure.addHaar_submodule volume K hK_ne_top

/-- Twice the Lebesgue volume of the centered closed half-ball
$\{y \in \mathbb{B}_n(R, 0) \mid \langle u, y \rangle \ge 0\}$ ($u \ne 0$) is at most the volume
of $\mathbb{B}_n(R, 0)$. -/
private lemma two_mul_measureReal_centeredHalfBall_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (R : ℝ) :
    2 * volume.real {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R | 0 ≤ ⟪u, y⟫} ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R | 0 < ⟪u, y⟫}
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R | ⟪u, y⟫ < 0}
  let Hzero : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) | ⟪u, y⟫ = 0}
  let Hge : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R | 0 ≤ ⟪u, y⟫}
  have hHpos_meas : MeasurableSet Hpos := by
    change MeasurableSet (Metric.closedBall 0 R ∩ {y | 0 < ⟪u, y⟫})
    exact measurableSet_closedBall.inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hHneg_meas : MeasurableSet Hneg := by
    change MeasurableSet (Metric.closedBall 0 R ∩ {y | ⟪u, y⟫ < 0})
    exact measurableSet_closedBall.inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hsub_ge : Hge ⊆ Hpos ∪ Hzero := by
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hlt | heq
    · exact Or.inl ⟨hy.1, hlt⟩
    · exact Or.inr heq.symm
  have hge_le_pos : volume.real Hge ≤ volume.real Hpos := by
    have h1 : volume Hge ≤ volume (Hpos ∪ Hzero) := measure_mono hsub_ge
    have h2 : volume (Hpos ∪ Hzero) ≤ volume Hpos + volume Hzero := measure_union_le Hpos Hzero
    have h3 : volume Hzero = 0 := volume_hyperplane_eq_zero hu
    rw [h3, add_zero] at h2
    have hfin_pos : volume Hpos ≠ ⊤ :=
      ((measure_mono (fun _ (h : _ ∈ Hpos) ↦ h.1)).trans_lt measure_closedBall_lt_top).ne
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hfin_pos (h1.trans h2)
  have hpre_neg : Neg.neg ⁻¹' Hneg = Hpos := by
    ext y
    simp [Hneg, Hpos, inner_neg_right]
  have hpos_eq_neg : volume.real Hpos = volume.real Hneg := by
    rw [measureReal_def, measureReal_def, ← hpre_neg,
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))).measure_preimage
        hHneg_meas.nullMeasurableSet]
  have hdisj : Disjoint Hpos Hneg := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    exact not_lt_of_gt hy1.2 hy2.2
  have hunion_sub :
      Hpos ∪ Hneg ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro y hy
    rcases hy with hy | hy <;> exact hy.1
  have hfin_pos : volume Hpos ≠ ⊤ :=
    ((measure_mono (fun _ (h : _ ∈ Hpos) ↦ h.1)).trans_lt measure_closedBall_lt_top).ne
  have hfin_neg : volume Hneg ≠ ⊤ :=
    ((measure_mono (fun _ (h : _ ∈ Hneg) ↦ h.1)).trans_lt measure_closedBall_lt_top).ne
  have hunion_eq : volume.real (Hpos ∪ Hneg) = volume.real Hpos + volume.real Hneg :=
    measureReal_union hdisj hHneg_meas hfin_pos hfin_neg
  have hunion_le :
      volume.real (Hpos ∪ Hneg) ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    measureReal_mono hunion_sub measure_closedBall_lt_top.ne
  linarith

/-- Sharp upper bound on the Lebesgue volume of a closed spherical cap in
`EuclideanSpace ℝ (Fin n)` ($n > 0$, $z \ne 0$, $v \ge 0$, $\delta \ge 0$):
$2 V_n(\mathcal{C}_n(z, c, v, \delta)) \le V_n(\mathbb{B}_n) (\sqrt{v^2 - \delta^2})^n$. -/
theorem two_mul_measureReal_closedBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    2 * volume.real (closedBallSphericalCap z c v δ) ≤
      Metric.unitBallVolume n * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  by_cases hlt : v < δ
  · rw [closedBallSphericalCap_eq_empty_of_lt z c hv hlt, measureReal_empty, mul_zero]
    have hvol := Metric.unitBallVolume_pos n
    positivity
  · push Not at hlt
    let c' : EuclideanSpace ℝ (Fin n) := c + δ • NormedSpace.normalize z
    let R : ℝ := Real.sqrt (v ^ 2 - δ ^ 2)
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hu : NormedSpace.normalize z ≠ 0 := by
      rwa [ne_eq, NormedSpace.normalize_eq_zero_iff]
    have hsub := closedBallSphericalCap_subset_shiftedHalfBall hz c v hδ
    let Hshift : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ Metric.closedBall c' R | 0 ≤ ⟪NormedSpace.normalize z, x - c'⟫}
    let H0 : Set (EuclideanSpace ℝ (Fin n)) :=
      {y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R |
        0 ≤ ⟪NormedSpace.normalize z, y⟫}
    have hH0_meas : MeasurableSet H0 := by
      change MeasurableSet
        (Metric.closedBall 0 R ∩ {y | 0 ≤ ⟪NormedSpace.normalize z, y⟫})
      exact measurableSet_closedBall.inter
        (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ x - c') ⁻¹' H0 = Hshift := by
      ext x
      simp [H0, Hshift, Metric.mem_closedBall, dist_eq_norm]
    have hshift_eq : volume.real Hshift = volume.real H0 := by
      rw [measureReal_def, measureReal_def, ← hpre,
        (measurePreserving_sub_right volume c').measure_preimage hH0_meas.nullMeasurableSet]
    have hfin_shift : volume Hshift ≠ ⊤ :=
      ((measure_mono (fun _ (h : _ ∈ Hshift) ↦ h.1)).trans_lt measure_closedBall_lt_top).ne
    have hcap_le : volume.real (closedBallSphericalCap z c v δ) ≤ volume.real Hshift :=
      measureReal_mono hsub hfin_shift
    calc 2 * volume.real (closedBallSphericalCap z c v δ)
        ≤ 2 * volume.real Hshift := by linarith
      _ = 2 * volume.real H0 := by rw [hshift_eq]
      _ ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
          two_mul_measureReal_centeredHalfBall_le hu R
      _ = R ^ n * Metric.unitBallVolume n := measureReal_closedBall_eq hn 0 hR
      _ = Metric.unitBallVolume n * R ^ n := mul_comm _ _

/-- Sharp upper bound on the Lebesgue volume of a strict spherical cap in
`EuclideanSpace ℝ (Fin n)` ($n > 0$, $z \ne 0$, $v \ge 0$, $\delta \ge 0$):
$2 V_n(\mathcal{C}_n(z, c, v, \delta)) \le V_n(\mathbb{B}_n) (\sqrt{v^2 - \delta^2})^n$. -/
theorem two_mul_measureReal_openBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    2 * volume.real (openBallSphericalCap z c v δ) ≤
      Metric.unitBallVolume n * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have hsub_ball : closedBallSphericalCap z c v δ ⊆ Metric.closedBall c v := by
    intro x hx
    rw [mem_closedBallSphericalCap_iff] at hx
    exact hx.1
  have hfin : volume (closedBallSphericalCap z c v δ) ≠ ⊤ :=
    ((measure_mono hsub_ball).trans_lt measure_closedBall_lt_top).ne
  have hle : volume.real (openBallSphericalCap z c v δ) ≤
      volume.real (closedBallSphericalCap z c v δ) :=
    measureReal_mono (openBallSphericalCap_subset_closedBallSphericalCap z c v δ) hfin
  exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans
    (two_mul_measureReal_closedBallSphericalCap_le hn hz c hv hδ)

/-- Single-cap volume bound for `closedBallSphericalCap`:
$$V_n(\mathcal{C}_n(z, c, v, \delta)) \le
\frac{1}{2} V_n(\mathbb{B}_n) \left(\sqrt{v^2 - \delta^2}\right)^n.$$ -/
theorem measureReal_closedBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    volume.real (closedBallSphericalCap z c v δ) ≤
      (Metric.unitBallVolume n / 2) * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have h := two_mul_measureReal_closedBallSphericalCap_le hn hz c hv hδ
  linarith

/-- Single-cap volume bound for `openBallSphericalCap`:
$$V_n(\mathcal{C}_n(z, c, v, \delta)) \le
\frac{1}{2} V_n(\mathbb{B}_n) \left(\sqrt{v^2 - \delta^2}\right)^n.$$ -/
theorem measureReal_openBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    volume.real (openBallSphericalCap z c v δ) ≤
      (Metric.unitBallVolume n / 2) * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have h := two_mul_measureReal_openBallSphericalCap_le hn hz c hv hδ
  linarith

/-- Volume bound for the unit-ball spherical cap $\mathcal{C}_n(z, \theta)$ ($n > 0$, $z \ne 0$,
$\theta \ge 0$):
$$V_n(\mathcal{C}_n(z, \theta)) \le
\frac{1}{2} V_n(\mathbb{B}_n) \left(\sqrt{1 - \theta^2}\right)^n.$$ -/
theorem measureReal_unitSphericalCap_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    volume.real (unitSphericalCap z θ) ≤
      (Metric.unitBallVolume n / 2) * (Real.sqrt (1 - θ ^ 2)) ^ n := by
  rw [unitSphericalCap_eq_closedBallSphericalCap]
  simpa using measureReal_closedBallSphericalCap_le hn hz 0 zero_le_one hθ

/-- For $0 \le v \le 1$, $\sqrt{v^2 - \delta^2} \le v \sqrt{1 - \delta^2}$. -/
theorem sqrt_sq_sub_sq_le_mul_sqrt_one_sub_sq {v δ : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sqrt (v ^ 2 - δ ^ 2) ≤ v * Real.sqrt (1 - δ ^ 2) := by
  by_cases hδ1 : 1 - δ ^ 2 < 0
  · have hvδ : v ^ 2 - δ ^ 2 ≤ 0 := by
      have hv_sq : v ^ 2 ≤ 1 := by nlinarith
      linarith
    rw [Real.sqrt_eq_zero_of_nonpos hvδ, Real.sqrt_eq_zero_of_nonpos hδ1.le, mul_zero]
  · push Not at hδ1
    have hmul : v * Real.sqrt (1 - δ ^ 2) = Real.sqrt (v ^ 2 * (1 - δ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0]
    rw [hmul]
    refine Real.sqrt_le_sqrt ?_
    have hv_sq : v ^ 2 ≤ 1 := by nlinarith
    have hδ_sq : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith

/-- When $0 \le v \le 1$ and $\delta \ge 0$, the strict spherical cap volume satisfies
$$2 V_n(\mathcal{C}_n(z, c, v, \delta)) \le
V_n(\mathbb{B}_n) \left(v \sqrt{1 - \delta^2}\right)^n.$$ -/
theorem two_mul_measureReal_openBallSphericalCap_le_of_le_one {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hδ : 0 ≤ δ) :
    2 * volume.real (openBallSphericalCap z c v δ) ≤
      Metric.unitBallVolume n * (v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  refine (two_mul_measureReal_openBallSphericalCap_le hn hz c hv0 hδ).trans ?_
  gcongr
  · exact (Metric.unitBallVolume_pos n).le
  · exact sqrt_sq_sub_sq_le_mul_sqrt_one_sub_sq hv0 hv1

/-- For any radius $v \ge 0$ and relative cutoff $\delta \ge 0$, the strict spherical cap at
scaled height $\delta v$ satisfies
$$2 V_n(\mathcal{C}_n(z, c, v, \delta v)) \le
V_n(\mathbb{B}_n) \left(v \sqrt{1 - \delta^2}\right)^n.$$ -/
theorem two_mul_measureReal_openBallSphericalCap_mul_le {n : ℕ} (hn : 0 < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (c : EuclideanSpace ℝ (Fin n))
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ) :
    2 * volume.real (openBallSphericalCap z c v (δ * v)) ≤
      Metric.unitBallVolume n * (v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  have h1 := two_mul_measureReal_openBallSphericalCap_le hn hz c hv (mul_nonneg hδ hv)
  have hrad : Real.sqrt (v ^ 2 - (δ * v) ^ 2) = v * Real.sqrt (1 - δ ^ 2) := by
    have hEq : v ^ 2 - (δ * v) ^ 2 = v ^ 2 * (1 - δ ^ 2) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]
  rwa [hrad] at h1

/-! ### 4. Probability Bounds under Bounded-Density Ball Assumptions -/

/-- A measure satisfying `IsBoundedBallDensityMeasure P c v C ρ` assigns zero mass to the
complement of `Metric.closedBall c v`. -/
theorem IsBoundedBallDensityMeasure.measure_compl_closedBall {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) :
    P (Metric.closedBall c v)ᶜ = 0 := by
  rw [isBoundedBallDensityMeasure_iff] at hP
  rcases hP with ⟨_, _, _, _, p, _, _, rfl⟩
  rw [withDensity_apply _ measurableSet_closedBall.compl,
    Measure.restrict_restrict measurableSet_closedBall.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- A measure satisfying `IsBoundedBallDensityMeasure P c v C ρ` assigns real probability $1$ to
`Metric.closedBall c v`. -/
theorem IsBoundedBallDensityMeasure.measureReal_closedBall {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) :
    P.real (Metric.closedBall c v) = 1 := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hcompl :=
    measureReal_compl (μ := P) (s := Metric.closedBall c v) measurableSet_closedBall
  have hzero : P.real (Metric.closedBall c v)ᶜ = 0 := by
    rw [measureReal_def, hP.measure_compl_closedBall, ENNReal.toReal_zero]
  rw [hzero, probReal_univ] at hcompl
  linarith

/-- Fundamental density comparison bound: under `IsBoundedBallDensityMeasure P c v C ρ`, the
probability of any Borel measurable set $S$ satisfies
$$P(S) \le \frac{C}{V_n(\mathbb{B}_n)} \rho^n V_n(S \cap \mathbb{B}_n(v, c)).$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_le {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    P.real S ≤
      (C / Metric.unitBallVolume n) * ρ ^ n * volume.real (S ∩ Metric.closedBall c v) := by
  rw [isBoundedBallDensityMeasure_iff] at hP
  rcases hP with ⟨_, _, hC, hρ, p, _, hp_bound, hP_eq⟩
  let M : ℝ := (C / Metric.unitBallVolume n) * ρ ^ n
  have hM : 0 ≤ M := by
    have hvol := Metric.unitBallVolume_pos n
    positivity
  have hle_enn : P S ≤ ENNReal.ofReal M * volume (S ∩ Metric.closedBall c v) := by
    rw [hP_eq, withDensity_apply _ hS, Measure.restrict_restrict hS]
    have hmono : ∫⁻ x in S ∩ Metric.closedBall c v, ENNReal.ofReal (p x) ∂volume ≤
        ∫⁻ _ in S ∩ Metric.closedBall c v, ENNReal.ofReal M ∂volume := by
      refine setLIntegral_mono measurable_const fun x hx ↦ ?_
      exact ENNReal.ofReal_le_ofReal (hp_bound x hx.2).2
    simpa using hmono
  have hfin : volume (S ∩ Metric.closedBall c v) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  change P.real S ≤ M * volume.real (S ∩ Metric.closedBall c v)
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle_enn

/-- Under `IsBoundedBallDensityMeasure P c v C ρ`, any measurable subset
$S \subseteq \mathbb{B}_n(v, c)$ satisfies
$P(S) \le \frac{C}{V_n(\mathbb{B}_n)} \rho^n V_n(S)$. -/
theorem IsBoundedBallDensityMeasure.measureReal_le_of_subset {n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hsub : S ⊆ Metric.closedBall c v) :
    P.real S ≤ (C / Metric.unitBallVolume n) * ρ ^ n * volume.real S := by
  simpa [Set.inter_eq_self_of_subset_left hsub] using hP.measureReal_le hS

/-- Probability bound on a closed spherical cap under `IsBoundedBallDensityMeasure`:
$$P(\mathcal{C}_n(z, c, v, \delta)) \le
\frac{C}{2} \left(\rho \sqrt{v^2 - \delta^2}\right)^n.$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_closedBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real (closedBallSphericalCap z c v δ) ≤
      (C / 2) * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv : 0 ≤ v := hP'.2.1.le
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  have hsub : closedBallSphericalCap z c v δ ⊆ Metric.closedBall c v := by
    intro x hx
    rw [mem_closedBallSphericalCap_iff] at hx
    exact hx.1
  have h1 := hP.measureReal_le_of_subset (measurableSet_closedBallSphericalCap z c v δ) hsub
  have h2 := Papers.arxiv_2104_12174.measureReal_closedBallSphericalCap_le hn hz c hv hδ
  have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  calc P.real (closedBallSphericalCap z c v δ)
      ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          volume.real (closedBallSphericalCap z c v δ) := h1
    _ ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          ((Metric.unitBallVolume n / 2) * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n) := by
        gcongr
    _ = (C / 2) * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
        rw [mul_pow]
        field_simp [hvol_ne]

/-- Probability bound on a strict spherical cap under `IsBoundedBallDensityMeasure`:
$$P(\mathcal{C}_n(z, c, v, \delta)) \le
\frac{C}{2} \left(\rho \sqrt{v^2 - \delta^2}\right)^n.$$ -/
theorem IsBoundedBallDensityMeasure.measureReal_openBallSphericalCap_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real (openBallSphericalCap z c v δ) ≤
      (C / 2) * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  refine (measureReal_mono (openBallSphericalCap_subset_closedBallSphericalCap z c v δ)).trans ?_
  exact hP.measureReal_closedBallSphericalCap_le hn hz hδ

/-- Under `IsBoundedUnitBallDensityMeasure P_x C_x r`, the probability of the half-space
$\{x \in \mathbb{R}^n \mid \langle \frac{z}{\|z\|}, x \rangle - \theta \ge 0\}$ ($n > 0$,
$z \ne 0$, $\theta \ge 0$) is at most $\frac{C_x}{2} (r \sqrt{1 - \theta^2})^n$. -/
theorem IsBoundedUnitBallDensityMeasure.measureReal_halfSpace_le {n : ℕ} (hn : 0 < n)
    {P_x : Measure (EuclideanSpace ℝ (Fin n))} {C_x r : ℝ}
    (hP : IsBoundedUnitBallDensityMeasure P_x C_x r)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    P_x.real {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ} ≤
      (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n := by
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ} :=
    (isClosed_le continuous_const
      ((continuous_const.inner continuous_id).sub continuous_const)).measurableSet
  have h1 := hP.isBoundedBallDensityMeasure.measureReal_le hmeas
  have hinter : {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ} ∩
      Metric.closedBall 0 1 = unitSphericalCap z θ := by
    ext x
    simp [mem_unitSphericalCap_iff, sub_nonneg, and_comm]
  rw [hinter] at h1
  have h2 := measureReal_unitSphericalCap_le hn hz hθ
  have hP' := hP.isBoundedBallDensityMeasure
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hC : 0 ≤ C_x := hP'.2.2.1.le
  have hr : 0 ≤ r := hP'.2.2.2.1.le
  have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  calc P_x.real {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪NormedSpace.normalize z, x⟫ - θ}
      ≤ (C_x / Metric.unitBallVolume n) * r ^ n * volume.real (unitSphericalCap z θ) := h1
    _ ≤ (C_x / Metric.unitBallVolume n) * r ^ n *
          ((Metric.unitBallVolume n / 2) * (Real.sqrt (1 - θ ^ 2)) ^ n) := by
        gcongr
    _ = (C_x / 2) * (r * Real.sqrt (1 - θ ^ 2)) ^ n := by
        rw [mul_pow]
        field_simp [hvol_ne]

/-- Under `IsBoundedBallDensityMeasure P c v C ρ`, the two-sided inner-product tail event
$\{x \mid |\langle \frac{z}{\|z\|}, x - c \rangle| > \delta\}$ ($n > 0$, $z \ne 0$, $\delta \ge 0$)
has probability at most $C (\rho \sqrt{v^2 - \delta^2})^n$. -/
theorem IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {x : EuclideanSpace ℝ (Fin n) | δ < |⟪NormedSpace.normalize z, x - c⟫|} ≤
      C * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | δ < |⟪NormedSpace.normalize z, x - c⟫|}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const
      (continuous_const.inner (continuous_id.sub continuous_const)).abs).measurableSet
  have hinter : S ∩ Metric.closedBall c v =
      openBallSphericalCap z c v δ ∪ openBallSphericalCap (-z) c v δ := by
    ext x
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, lt_abs, Set.mem_union,
      mem_openBallSphericalCap_iff, NormedSpace.normalize_neg, inner_neg_left]
    tauto
  have h1 := hP.measureReal_le hS_meas
  rw [hinter] at h1
  have hunion : volume.real (openBallSphericalCap z c v δ ∪ openBallSphericalCap (-z) c v δ) ≤
      volume.real (openBallSphericalCap z c v δ) +
        volume.real (openBallSphericalCap (-z) c v δ) :=
    measureReal_union_le _ _
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv : 0 ≤ v := hP'.2.1.le
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  have hcap1 := Papers.arxiv_2104_12174.measureReal_openBallSphericalCap_le hn hz c hv hδ
  have hcap2 :=
    Papers.arxiv_2104_12174.measureReal_openBallSphericalCap_le hn (neg_ne_zero.mpr hz) c hv hδ
  have hsum : volume.real (openBallSphericalCap z c v δ ∪ openBallSphericalCap (-z) c v δ) ≤
      Metric.unitBallVolume n * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
    linarith
  calc P.real S
      ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          volume.real (openBallSphericalCap z c v δ ∪ openBallSphericalCap (-z) c v δ) := h1
    _ ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          (Metric.unitBallVolume n * (Real.sqrt (v ^ 2 - δ ^ 2)) ^ n) := by
        gcongr
    _ = C * (ρ * Real.sqrt (v ^ 2 - δ ^ 2)) ^ n := by
        rw [mul_pow]
        field_simp [hvol_ne]

/-- Under `IsBoundedBallDensityMeasure P c v C ρ` with $v \le 1$, the two-sided inner-product
tail event $\{x \mid |\langle \frac{z}{\|z\|}, x - c \rangle| > \delta\}$ ($n > 0$, $z \ne 0$,
$\delta \ge 0$) has probability at most $C (\rho v \sqrt{1 - \delta^2})^n$. -/
theorem IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_le_of_le_one {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) (hv1 : v ≤ 1)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {x : EuclideanSpace ℝ (Fin n) | δ < |⟪NormedSpace.normalize z, x - c⟫|} ≤
      C * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  refine (hP.measureReal_abs_inner_gt_le hn hz hδ).trans ?_
  have hrad : ρ * Real.sqrt (v ^ 2 - δ ^ 2) ≤ ρ * v * Real.sqrt (1 - δ ^ 2) := by
    calc ρ * Real.sqrt (v ^ 2 - δ ^ 2)
        ≤ ρ * (v * Real.sqrt (1 - δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sqrt_sq_sub_sq_le_mul_sqrt_one_sub_sq hv0 hv1) hρ
      _ = ρ * v * Real.sqrt (1 - δ ^ 2) := by ring
  gcongr

/-- Under `IsBoundedBallDensityMeasure P c v C ρ` (for arbitrary $v > 0$), the two-sided
scaled inner-product tail event $\{x \mid |\langle \frac{z}{\|z\|}, x - c \rangle| > \delta v\}$
($n > 0$, $z \ne 0$, $\delta \ge 0$) has probability at most
$C (\rho v \sqrt{1 - \delta^2})^n$. -/
theorem IsBoundedBallDensityMeasure.measureReal_abs_inner_gt_mul_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {x : EuclideanSpace ℝ (Fin n) | δ * v < |⟪NormedSpace.normalize z, x - c⟫|} ≤
      C * (ρ * v * Real.sqrt (1 - δ ^ 2)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have hv0 : 0 ≤ v := hP'.2.1.le
  have h1 := hP.measureReal_abs_inner_gt_le hn hz (mul_nonneg hδ hv0)
  have hrad : ρ * Real.sqrt (v ^ 2 - (δ * v) ^ 2) = ρ * v * Real.sqrt (1 - δ ^ 2) := by
    have hEq : v ^ 2 - (δ * v) ^ 2 = v ^ 2 * (1 - δ ^ 2) := by ring
    rw [hEq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0, ← mul_assoc]
  rwa [hrad] at h1

/-- Under `IsBoundedBallDensityMeasure P c v C ρ`, the inner-ball event
$\{x \mid \|x - c\| < (1 - \varepsilon) v\}$ ($n > 0$, $\varepsilon \le 1$) has probability at
most $C (\rho v (1 - \varepsilon))^n$. -/
theorem IsBoundedBallDensityMeasure.measureReal_norm_sub_lt_le {n : ℕ} (hn : 0 < n)
    {P : Measure (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {v C ρ : ℝ}
    (hP : IsBoundedBallDensityMeasure P c v C ρ) {ε : ℝ} (hε1 : ε ≤ 1) :
    P.real {x : EuclideanSpace ℝ (Fin n) | ‖x - c‖ < (1 - ε) * v} ≤
      C * (ρ * v * (1 - ε)) ^ n := by
  have hP' := hP
  rw [isBoundedBallDensityMeasure_iff] at hP'
  have : IsProbabilityMeasure P := hP'.1
  have hv : 0 ≤ v := hP'.2.1.le
  have hC : 0 ≤ C := hP'.2.2.1.le
  have hρ : 0 ≤ ρ := hP'.2.2.2.1.le
  have hr : 0 ≤ (1 - ε) * v := mul_nonneg (sub_nonneg.mpr hε1) hv
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ‖x - c‖ < (1 - ε) * v} ⊆
      Metric.closedBall c ((1 - ε) * v) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx.le
  have h1 : P.real {x : EuclideanSpace ℝ (Fin n) | ‖x - c‖ < (1 - ε) * v} ≤
      P.real (Metric.closedBall c ((1 - ε) * v)) :=
    measureReal_mono hsub
  have h2 := hP.measureReal_le (S := Metric.closedBall c ((1 - ε) * v)) measurableSet_closedBall
  have hinter_sub : Metric.closedBall c ((1 - ε) * v) ∩ Metric.closedBall c v ⊆
      Metric.closedBall c ((1 - ε) * v) := Set.inter_subset_left
  have h3 : volume.real (Metric.closedBall c ((1 - ε) * v) ∩ Metric.closedBall c v) ≤
      volume.real (Metric.closedBall c ((1 - ε) * v)) :=
    measureReal_mono hinter_sub measure_closedBall_lt_top.ne
  have h4 := measureReal_closedBall_eq hn c hr
  have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  calc P.real {x : EuclideanSpace ℝ (Fin n) | ‖x - c‖ < (1 - ε) * v}
      ≤ P.real (Metric.closedBall c ((1 - ε) * v)) := h1
    _ ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          volume.real (Metric.closedBall c ((1 - ε) * v) ∩ Metric.closedBall c v) := h2
    _ ≤ (C / Metric.unitBallVolume n) * ρ ^ n *
          volume.real (Metric.closedBall c ((1 - ε) * v)) := by gcongr
    _ = (C / Metric.unitBallVolume n) * ρ ^ n *
          (((1 - ε) * v) ^ n * Metric.unitBallVolume n) := by
        rw [h4]
    _ = C * (ρ * v * (1 - ε)) ^ n := by
        rw [mul_pow, mul_pow, mul_pow]
        field_simp [hvol_ne]

/-! ### 5. Uniform Ball Probability Measures (`TauCeti.Probability.uniformBallMeasure`) -/

/-- For $n > 0$ and $v > 0$, the canonical uniform ball measure
`TauCeti.Probability.uniformBallMeasure c v` satisfies `IsBoundedBallDensityMeasure` with
$C = 1$ and $\rho = v^{-1}$. -/
theorem isBoundedBallDensityMeasure_uniformBallMeasure {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v) :
    IsBoundedBallDensityMeasure (TauCeti.Probability.uniformBallMeasure c v) c v 1 v⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure c v) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hv.le
  have hvol_pos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hvol_ne : Metric.unitBallVolume n ≠ 0 := Metric.unitBallVolume_ne_zero n
  have hdens_val : (1 / Metric.unitBallVolume n) * v⁻¹ ^ n =
      (Metric.unitBallVolume n * v ^ n)⁻¹ := by
    rw [inv_pow]
    field_simp [hvol_ne, pow_ne_zero n hv.ne']
  have hdens_nonneg : 0 ≤ (1 / Metric.unitBallVolume n) * v⁻¹ ^ n := by positivity
  have hball_vol : volume (Metric.ball c v) = ENNReal.ofReal (Metric.unitBallVolume n * v ^ n) := by
    rw [← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne, measureReal_def,
      Measure.addHaar_ball_center volume c v, ← measureReal_def,
      Metric.volume_real_ball_euclideanSpace_of_pos n hv]
  have hdiff_null : volume (Metric.closedBall c v \ Metric.ball c v) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  have hae_eq : (Metric.ball c v : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Metric.closedBall c v := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, hdiff_null⟩
    rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  have hrestrict_eq : volume.restrict (Metric.ball c v) = volume.restrict (Metric.closedBall c v) :=
    Measure.restrict_congr_set hae_eq
  have hmeasure_eq : TauCeti.Probability.uniformBallMeasure c v =
      (volume.restrict (Metric.closedBall c v)).withDensity
        (fun _ ↦ ENNReal.ofReal ((1 / Metric.unitBallVolume n) * v⁻¹ ^ n)) := by
    rw [TauCeti.Probability.uniformBallMeasure_eq_withDensity hv.ne']
    have hfn : (volume (Metric.ball c v))⁻¹ • (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) =
        fun _ ↦ (volume (Metric.ball c v))⁻¹ := by
      ext y
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hind : (fun x ↦ MeasureTheory.pdf.uniformPDF (Metric.ball c v) x volume) =
        Set.indicator (Metric.ball c v) (fun _ ↦ (volume (Metric.ball c v))⁻¹) := by
      ext x
      rw [MeasureTheory.pdf.uniformPDF, hfn]
    rw [hind, withDensity_indicator measurableSet_ball, hrestrict_eq, hball_vol,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (pow_pos hv n)), hdens_val]
  rw [isBoundedBallDensityMeasure_iff]
  refine ⟨hprob, hv, zero_lt_one, inv_pos.mpr hv,
    fun _ ↦ (1 / Metric.unitBallVolume n) * v⁻¹ ^ n, measurable_const,
    fun _ _ ↦ ⟨hdens_nonneg, le_rfl⟩, hmeasure_eq⟩

/-- For $n > 0$, `TauCeti.Probability.uniformBallMeasure 0 1` is a probability measure on the unit
ball $\mathbb{B}_n$ satisfying `IsBoundedUnitBallDensityMeasure` with $C_x = 1$ and $r = 1$. -/
theorem isBoundedUnitBallDensityMeasure_uniformBallMeasure {n : ℕ} (hn : 0 < n) :
    IsBoundedUnitBallDensityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1) 1 1 := by
  rw [isBoundedUnitBallDensityMeasure_iff]
  simpa using isBoundedBallDensityMeasure_uniformBallMeasure hn 0 one_pos

end Papers.arxiv_2104_12174
