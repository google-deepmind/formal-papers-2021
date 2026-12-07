module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Binomial Line Processes:
   Distance Distributions", arXiv:2108.03804 (v2), https://arxiv.org/abs/2108.03804. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2108_03804.PlanarLine

/-!
# Planar Line–Disk Intersection Abscissas and Chord Lengths (`arXiv:2108.03804v2`)

Euclidean line–disk intersection bands, perpendicular point-to-line distances, intersection
abscissas and ordinates, 1D chord lengths, and boundary-point chord geometry under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2108_03804.testDisk`,
  `Papers.arxiv_2108_03804.hesseLine_inter_testDisk_nonempty_iff`,
  `Papers.arxiv_2108_03804.infDist_hesseLine`: closed test disk $\mathcal{B}((x_t, 0), t)$,
  tangency/hitting condition $|r - x_t \cos\theta| \le t$, and perpendicular Euclidean distance.
- `Papers.arxiv_2108_03804.intersectionPointPlus`,
  `Papers.arxiv_2108_03804.intersectionPointMinus`,
  `Papers.arxiv_2108_03804.abscissaPlus`,
  `Papers.arxiv_2108_03804.abscissaMinus`,
  `Papers.arxiv_2108_03804.intersectionPointPlus_apply_zero`,
  `Papers.arxiv_2108_03804.intersectionPointMinus_apply_zero`: line–circle intersection points,
  radical abscissa formulas, and ordinate relations.
- `Papers.arxiv_2108_03804.chordLength`,
  `Papers.arxiv_2108_03804.dist_intersectionPointPlus_minus`,
  `Papers.arxiv_2108_03804.volume_preimage_lineParam_testDisk`,
  `Papers.arxiv_2108_03804.diskBoundaryPoint`,
  `Papers.arxiv_2108_03804.boundaryLineOffset`,
  `Papers.arxiv_2108_03804.chordLength_boundaryLineOffset`: Euclidean chord lengths, 1D Lebesgue
  measure of line–disk intersection preimages, and boundary-anchored chord lengths.

## Source correspondence

- `main.tex` (`\label{eq:abscissa}`, `\label{eq:domain}`,
  Section III chord length $C_i(x_t, t, r_i, \theta_i)$ at L410–414, and boundary-point chord
  geometry `\label{fig:phi}` at L440–463).

## Formalization notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_03804

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Line–disk intersection and perpendicular distance -/

section DiskIntersection

/-- The closed Euclidean disk $\mathcal{B}((x_t, 0), t) \subset \mathbb{R}^2$. -/
def testDisk (x_t t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall !₂[x_t, 0] t

/-- Defining equation for `testDisk`. -/
theorem testDisk_def (x_t t : ℝ) :
    testDisk x_t t = Metric.closedBall !₂[x_t, 0] t :=
  (rfl)

/-- `testDisk x_t t` is Borel measurable. -/
theorem measurableSet_testDisk (x_t t : ℝ) : MeasurableSet (testDisk x_t t) := by
  rw [testDisk_def]
  exact Metric.isClosed_closedBall.measurableSet

/-- Membership characterization of `testDisk x_t t` for $t \ge 0$. -/
theorem mem_testDisk_iff {x_t t : ℝ} (ht : 0 ≤ t) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ testDisk x_t t ↔ (p 0 - x_t) ^ 2 + p 1 ^ 2 ≤ t ^ 2 := by
  rw [testDisk_def, Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, Real.sqrt_le_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
    ht, true_and]

/-- Characterization of when `lineParam θ r s` lies in `testDisk x_t t` ($t \ge 0$). -/
theorem lineParam_testDisk_mem_iff {x_t t : ℝ} (ht : 0 ≤ t) (θ r s : ℝ) :
    lineParam θ r s ∈ testDisk x_t t ↔
      (s + x_t * Real.sin θ) ^ 2 ≤ t ^ 2 - (r - x_t * Real.cos θ) ^ 2 := by
  rw [mem_testDisk_iff ht, lineParam_apply_zero, lineParam_apply_one]
  have hid : (r * Real.cos θ - s * Real.sin θ - x_t) ^ 2 +
      (r * Real.sin θ + s * Real.cos θ) ^ 2 =
      (s + x_t * Real.sin θ) ^ 2 + (r - x_t * Real.cos θ) ^ 2 := by
    linear_combination (r ^ 2 + s ^ 2 - x_t ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [hid]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A line $L(\theta, r)$ intersects $\mathcal{B}((x_t, 0), t)$ ($t \ge 0$) if and only if
$|r - x_t \cos\theta| \le t$. -/
theorem hesseLine_inter_testDisk_nonempty_iff {x_t t : ℝ} (ht : 0 ≤ t) (θ r : ℝ) :
    ((hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) ∩ testDisk x_t t).Nonempty ↔
      |r - x_t * Real.cos θ| ≤ t := by
  rw [← range_lineParam θ r]
  constructor
  · rintro ⟨p, ⟨s, rfl⟩, hpD⟩
    have hmem := (lineParam_testDisk_mem_iff ht θ r s).1 hpD
    have hsq : (r - x_t * Real.cos θ) ^ 2 ≤ t ^ 2 :=
      by nlinarith [sq_nonneg (s + x_t * Real.sin θ)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq ht)
  · intro habs
    refine ⟨lineParam θ r (-x_t * Real.sin θ), ⟨-x_t * Real.sin θ, rfl⟩, ?_⟩
    rw [lineParam_testDisk_mem_iff ht]
    have hsq : (r - x_t * Real.cos θ) ^ 2 ≤ t ^ 2 :=
      sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    have hz : (-x_t * Real.sin θ + x_t * Real.sin θ) ^ 2 = 0 := by ring
    linarith

/-- The Euclidean distance from $(x_t, 0)$ to $L(\theta, r)$ equals $|r - x_t \cos\theta|$. -/
theorem infDist_hesseLine (x_t θ r : ℝ) :
    Metric.infDist !₂[x_t, 0] (hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) =
      |r - x_t * Real.cos θ| := by
  have hne : (hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨lineParam θ r 0, by rw [← range_lineParam]; exact Set.mem_range_self 0⟩
  set d := |r - x_t * Real.cos θ|
  have hd0 : 0 ≤ d := abs_nonneg _
  refine le_antisymm ?_ ?_
  · have hmem_line : lineParam θ r (-x_t * Real.sin θ) ∈
        (hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← range_lineParam]; exact Set.mem_range_self _
    have hmem_disk : lineParam θ r (-x_t * Real.sin θ) ∈ testDisk x_t d := by
      rw [lineParam_testDisk_mem_iff hd0]
      have hsq : (r - x_t * Real.cos θ) ^ 2 = d ^ 2 := (sq_abs _).symm
      have hz : (-x_t * Real.sin θ + x_t * Real.sin θ) ^ 2 = 0 := by ring
      linarith
    rw [testDisk_def, Metric.mem_closedBall, dist_comm] at hmem_disk
    exact (Metric.infDist_le_dist_of_mem hmem_line).trans hmem_disk
  · refine (Metric.le_infDist hne).2 fun p hp ↦ ?_
    have hp_disk : p ∈ testDisk x_t (dist !₂[x_t, 0] p) := by
      rw [testDisk_def, Metric.mem_closedBall, dist_comm]
    exact (hesseLine_inter_testDisk_nonempty_iff dist_nonneg θ r).1 ⟨p, hp, hp_disk⟩

end DiskIntersection

/-! ### 2. Intersection abscissas, ordinates, and chord lengths -/

section AbscissaAndChord

/-- Upper intersection point of $L(\theta, r)$ with $\partial\mathcal{B}((x_t, 0), t)$
along the unit direction vector. -/
def intersectionPointPlus (x_t t r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  lineParam θ r (-x_t * Real.sin θ + Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2))

/-- Defining equation for `intersectionPointPlus`. -/
theorem intersectionPointPlus_def (x_t t r θ : ℝ) :
    intersectionPointPlus x_t t r θ =
      lineParam θ r (-x_t * Real.sin θ + Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)) :=
  (rfl)

/-- Lower intersection point of $L(\theta, r)$ with $\partial\mathcal{B}((x_t, 0), t)$
along the unit direction vector. -/
def intersectionPointMinus (x_t t r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  lineParam θ r (-x_t * Real.sin θ - Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2))

/-- Defining equation for `intersectionPointMinus`. -/
theorem intersectionPointMinus_def (x_t t r θ : ℝ) :
    intersectionPointMinus x_t t r θ =
      lineParam θ r (-x_t * Real.sin θ - Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)) :=
  (rfl)

/-- Closed-form intersection abscissa $x_+^*$ with the `+` radical branch. -/
def abscissaPlus (x_t t r θ : ℝ) : ℝ :=
  (1 / (1 + Real.cot θ ^ 2)) *
    (r * Real.cot θ * (Real.sin θ)⁻¹ + x_t +
      Real.sqrt (-r ^ 2 * (Real.sin θ)⁻¹ ^ 2 +
        2 * r * x_t * (Real.sin θ)⁻¹ * Real.cot θ -
        x_t ^ 2 * Real.cot θ ^ 2 + t ^ 2 * Real.cot θ ^ 2 + t ^ 2))

/-- Defining equation for `abscissaPlus`. -/
theorem abscissaPlus_def (x_t t r θ : ℝ) :
    abscissaPlus x_t t r θ =
      (1 / (1 + Real.cot θ ^ 2)) *
        (r * Real.cot θ * (Real.sin θ)⁻¹ + x_t +
          Real.sqrt (-r ^ 2 * (Real.sin θ)⁻¹ ^ 2 +
            2 * r * x_t * (Real.sin θ)⁻¹ * Real.cot θ -
            x_t ^ 2 * Real.cot θ ^ 2 + t ^ 2 * Real.cot θ ^ 2 + t ^ 2)) :=
  (rfl)

/-- Closed-form intersection abscissa $x_-^*$ with the `-` radical branch. -/
def abscissaMinus (x_t t r θ : ℝ) : ℝ :=
  (1 / (1 + Real.cot θ ^ 2)) *
    (r * Real.cot θ * (Real.sin θ)⁻¹ + x_t -
      Real.sqrt (-r ^ 2 * (Real.sin θ)⁻¹ ^ 2 +
        2 * r * x_t * (Real.sin θ)⁻¹ * Real.cot θ -
        x_t ^ 2 * Real.cot θ ^ 2 + t ^ 2 * Real.cot θ ^ 2 + t ^ 2))

/-- Defining equation for `abscissaMinus`. -/
theorem abscissaMinus_def (x_t t r θ : ℝ) :
    abscissaMinus x_t t r θ =
      (1 / (1 + Real.cot θ ^ 2)) *
        (r * Real.cot θ * (Real.sin θ)⁻¹ + x_t -
          Real.sqrt (-r ^ 2 * (Real.sin θ)⁻¹ ^ 2 +
            2 * r * x_t * (Real.sin θ)⁻¹ * Real.cot θ -
            x_t ^ 2 * Real.cot θ ^ 2 + t ^ 2 * Real.cot θ ^ 2 + t ^ 2)) :=
  (rfl)

private lemma one_add_cot_sq_eq (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    1 + Real.cot θ ^ 2 = (Real.sin θ)⁻¹ ^ 2 := by
  rw [Real.cot_eq_cos_div_sin, div_pow, one_add_div (pow_ne_zero 2 hsin),
    Real.sin_sq_add_cos_sq, one_div, inv_pow]

private lemma abscissa_radicand_eq (x_t t r θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    -r ^ 2 * (Real.sin θ)⁻¹ ^ 2 + 2 * r * x_t * (Real.sin θ)⁻¹ * Real.cot θ -
        x_t ^ 2 * Real.cot θ ^ 2 + t ^ 2 * Real.cot θ ^ 2 + t ^ 2 =
      (Real.sin θ)⁻¹ ^ 2 * (t ^ 2 - (r - x_t * Real.cos θ) ^ 2) := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination t ^ 2 * Real.cos_sq_add_sin_sq θ

/-- First coordinate of `intersectionPointPlus` matches `abscissaMinus` for `0 < sin θ`
and `abscissaPlus` for `sin θ < 0`. -/
theorem intersectionPointPlus_apply_zero (x_t t r θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    intersectionPointPlus x_t t r θ 0 =
      if 0 < Real.sin θ then abscissaMinus x_t t r θ else abscissaPlus x_t t r θ := by
  rw [intersectionPointPlus_def, abscissaMinus_def, abscissaPlus_def,
    lineParam_apply_zero, abscissa_radicand_eq x_t t r θ hsin,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, one_add_cot_sq_eq θ hsin,
    Real.cot_eq_cos_div_sin]
  split_ifs with hpos
  · rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    field_simp
    ring
  · have hneg : Real.sin θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsin
    rw [abs_of_neg (inv_lt_zero.mpr hneg)]
    field_simp
    ring

/-- First coordinate of `intersectionPointMinus` matches `abscissaPlus` for `0 < sin θ`
and `abscissaMinus` for `sin θ < 0`. -/
theorem intersectionPointMinus_apply_zero (x_t t r θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    intersectionPointMinus x_t t r θ 0 =
      if 0 < Real.sin θ then abscissaPlus x_t t r θ else abscissaMinus x_t t r θ := by
  rw [intersectionPointMinus_def, abscissaMinus_def, abscissaPlus_def,
    lineParam_apply_zero, abscissa_radicand_eq x_t t r θ hsin,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, one_add_cot_sq_eq θ hsin,
    Real.cot_eq_cos_div_sin]
  split_ifs with hpos
  · rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    field_simp
    ring
  · have hneg : Real.sin θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsin
    rw [abs_of_neg (inv_lt_zero.mpr hneg)]
    field_simp
    ring

/-- Second coordinate of `intersectionPointPlus` satisfies $(r - x^* \cos\theta) / \sin\theta$
whenever $\sin\theta \ne 0$. -/
theorem intersectionPointPlus_apply_one_eq (x_t t r θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    intersectionPointPlus x_t t r θ 1 =
      (r - intersectionPointPlus x_t t r θ 0 * Real.cos θ) / Real.sin θ := by
  rw [intersectionPointPlus_def, lineParam_apply_one, lineParam_apply_zero]
  field_simp
  linear_combination r * Real.sin_sq_add_cos_sq θ

/-- Second coordinate of `intersectionPointMinus` satisfies $(r - x^* \cos\theta) / \sin\theta$
whenever $\sin\theta \ne 0$. -/
theorem intersectionPointMinus_apply_one_eq (x_t t r θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    intersectionPointMinus x_t t r θ 1 =
      (r - intersectionPointMinus x_t t r θ 0 * Real.cos θ) / Real.sin θ := by
  rw [intersectionPointMinus_def, lineParam_apply_one, lineParam_apply_zero]
  field_simp
  linear_combination r * Real.sin_sq_add_cos_sq θ

/-- Exact Euclidean chord length
$C(x_t, t, r, \theta) = 2\sqrt{t^2 - (r - x_t\cos\theta)^2}$ of $L(\theta, r) \cap
\mathcal{B}((x_t, 0), t)$ (equal to `0` when the line misses the disk). -/
def chordLength (x_t t r θ : ℝ) : ℝ :=
  2 * Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)

/-- Defining formula for `chordLength`. -/
theorem chordLength_def (x_t t r θ : ℝ) :
    chordLength x_t t r θ = 2 * Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2) :=
  (rfl)

/-- `chordLength` is everywhere nonnegative. -/
theorem chordLength_nonneg (x_t t r θ : ℝ) : 0 ≤ chordLength x_t t r θ :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- Upper bound `chordLength x_t t r θ ≤ 2 * t` for $t \ge 0$. -/
theorem chordLength_le_two_mul {x_t t : ℝ} (ht : 0 ≤ t) (r θ : ℝ) :
    chordLength x_t t r θ ≤ 2 * t := by
  rw [chordLength_def]
  have hle : Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨ht, by nlinarith [sq_nonneg (r - x_t * Real.cos θ)]⟩
  linarith

/-- `chordLength` is jointly continuous and Borel measurable. -/
@[fun_prop]
theorem measurable_chordLength (x_t t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ chordLength x_t t p.2 p.1) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ chordLength x_t t p.2 p.1) := by
    simp only [chordLength_def]
    exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_snd.sub
        (continuous_const.mul (Real.continuous_cos.comp continuous_fst))).pow 2)))
  exact hcont.measurable

/-- `chordLength` vanishes whenever $|r - x_t\cos\theta| \ge t$ ($t \ge 0$). -/
theorem chordLength_eq_zero_of_ge {x_t t r θ : ℝ} (ht : 0 ≤ t)
    (hge : t ≤ |r - x_t * Real.cos θ|) : chordLength x_t t r θ = 0 := by
  have hsq : t ^ 2 ≤ (r - x_t * Real.cos θ) ^ 2 := by
    nlinarith [abs_nonneg (r - x_t * Real.cos θ), sq_abs (r - x_t * Real.cos θ)]
  rw [chordLength_def, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]

/-- Distance between the two intersection points equals `chordLength x_t t r θ`. -/
theorem dist_intersectionPointPlus_minus (x_t t r θ : ℝ) :
    dist (intersectionPointPlus x_t t r θ) (intersectionPointMinus x_t t r θ) =
      chordLength x_t t r θ := by
  rw [intersectionPointPlus_def, intersectionPointMinus_def,
    (isometry_lineParam θ r).dist_eq, Real.dist_eq]
  have hdiff : (-x_t * Real.sin θ + Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)) -
      (-x_t * Real.sin θ - Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)) =
      chordLength x_t t r θ := by
    rw [chordLength_def]; ring
  rw [hdiff, abs_of_nonneg (chordLength_nonneg x_t t r θ)]

/-- 1D Lebesgue measure of the preimage of `testDisk x_t t` along `lineParam θ r` equals
`ENNReal.ofReal (chordLength x_t t r θ)` for all $t \ge 0$. -/
theorem volume_preimage_lineParam_testDisk {x_t t : ℝ} (ht : 0 ≤ t) (θ r : ℝ) :
    (volume : Measure ℝ) (lineParam θ r ⁻¹' testDisk x_t t) =
      ENNReal.ofReal (chordLength x_t t r θ) := by
  set Δ := Real.sqrt (t ^ 2 - (r - x_t * Real.cos θ) ^ 2)
  set c := -x_t * Real.sin θ
  by_cases hhit : |r - x_t * Real.cos θ| ≤ t
  · have hrad : 0 ≤ t ^ 2 - (r - x_t * Real.cos θ) ^ 2 := by
      have hsq : (r - x_t * Real.cos θ) ^ 2 ≤ t ^ 2 :=
        sq_le_sq' (abs_le.mp hhit).1 (abs_le.mp hhit).2
      linarith
    have hΔ2 : Δ ^ 2 = t ^ 2 - (r - x_t * Real.cos θ) ^ 2 := Real.sq_sqrt hrad
    have hpre : lineParam θ r ⁻¹' testDisk x_t t = Set.Icc (c - Δ) (c + Δ) := by
      ext s
      rw [Set.mem_preimage, lineParam_testDisk_mem_iff ht θ r s, Set.mem_Icc]
      have hsub_eq : s + x_t * Real.sin θ = s - c := by ring
      rw [hsub_eq, ← hΔ2, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre, Real.volume_Icc]
    have hsub : c + Δ - (c - Δ) = chordLength x_t t r θ := by
      rw [chordLength_def]; ring
    rw [hsub]
  · push Not at hhit
    have hzero := chordLength_eq_zero_of_ge ht hhit.le
    rw [hzero, ENNReal.ofReal_zero]
    have hemp : lineParam θ r ⁻¹' testDisk x_t t = ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hs
      have hnonempty :
          ((hesseLine θ r : Set (EuclideanSpace ℝ (Fin 2))) ∩ testDisk x_t t).Nonempty :=
        ⟨lineParam θ r s, ⟨by rw [← range_lineParam]; exact Set.mem_range_self s, hs⟩⟩
      exact hhit.not_ge ((hesseLine_inter_testDisk_nonempty_iff ht θ r).1 hnonempty)
    rw [hemp, measure_empty]

end AbscissaAndChord

/-! ### 3. Boundary-anchored chords on $\partial\mathcal{B}((x_t, 0), t)$ -/

section BoundaryChord

/-- Boundary point $(x_0, y_0) = (x_t + t\cos\phi, t\sin\phi)$ at angular orientation $\phi$
on $\partial\mathcal{B}((x_t, 0), t)$. -/
def diskBoundaryPoint (x_t t φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x_t + t * Real.cos φ, t * Real.sin φ]

/-- Defining formula for `diskBoundaryPoint`. -/
theorem diskBoundaryPoint_def (x_t t φ : ℝ) :
    diskBoundaryPoint x_t t φ = !₂[x_t + t * Real.cos φ, t * Real.sin φ] :=
  (rfl)

/-- `diskBoundaryPoint x_t t φ` lies at distance $t$ from $(x_t, 0)$ for $t \ge 0$. -/
theorem dist_diskBoundaryPoint {x_t t : ℝ} (ht : 0 ≤ t) (φ : ℝ) :
    dist !₂[x_t, 0] (diskBoundaryPoint x_t t φ) = t := by
  rw [diskBoundaryPoint_def, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hid : (x_t - (x_t + t * Real.cos φ)) ^ 2 + (0 - t * Real.sin φ) ^ 2 = t ^ 2 := by
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [hid, Real.sqrt_sq ht]

/-- Signed normal offset $r_\phi = x_0 \cos\theta + y_0 \sin\theta$ of the line with normal angle
$\theta$ passing through `diskBoundaryPoint x_t t φ`. -/
def boundaryLineOffset (x_t t φ θ : ℝ) : ℝ :=
  (x_t + t * Real.cos φ) * Real.cos θ + (t * Real.sin φ) * Real.sin θ

/-- Defining formula for `boundaryLineOffset`. -/
theorem boundaryLineOffset_def (x_t t φ θ : ℝ) :
    boundaryLineOffset x_t t φ θ =
      (x_t + t * Real.cos φ) * Real.cos θ + (t * Real.sin φ) * Real.sin θ :=
  (rfl)

/-- Trigonometric simplification $r_\phi = x_t \cos\theta + t \cos(\phi - \theta)$. -/
theorem boundaryLineOffset_eq (x_t t φ θ : ℝ) :
    boundaryLineOffset x_t t φ θ = x_t * Real.cos θ + t * Real.cos (φ - θ) := by
  rw [boundaryLineOffset_def, Real.cos_sub]
  ring

/-- `diskBoundaryPoint x_t t φ` lies on `hesseLine θ (boundaryLineOffset x_t t φ θ)`. -/
theorem diskBoundaryPoint_mem_hesseLine (x_t t φ θ : ℝ) :
    diskBoundaryPoint x_t t φ ∈ hesseLine θ (boundaryLineOffset x_t t φ θ) := by
  rw [mem_hesseLine_iff, diskBoundaryPoint_def, boundaryLineOffset_def]
  simp

/-- The chord length of `hesseLine θ (boundaryLineOffset x_t t φ θ)` across `testDisk x_t t`
($t \ge 0$) equals $2 t |\sin(\phi - \theta)|$. -/
theorem chordLength_boundaryLineOffset {x_t t : ℝ} (ht : 0 ≤ t) (φ θ : ℝ) :
    chordLength x_t t (boundaryLineOffset x_t t φ θ) θ = 2 * t * |Real.sin (φ - θ)| := by
  rw [chordLength_def, boundaryLineOffset_eq]
  have hid : t ^ 2 - (x_t * Real.cos θ + t * Real.cos (φ - θ) - x_t * Real.cos θ) ^ 2 =
      t ^ 2 * Real.sin (φ - θ) ^ 2 := by
    linear_combination -t ^ 2 * Real.cos_sq_add_sin_sq (φ - θ)
  rw [hid, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, Real.sqrt_sq_eq_abs]
  ring

end BoundaryChord

end Papers.arxiv_2108_03804
