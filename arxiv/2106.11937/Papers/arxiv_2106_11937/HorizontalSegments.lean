module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Liu, "On the dimension of Kakeya
   sets in the first Heisenberg group", arXiv:2106.11937v2 (2021),
   https://arxiv.org/abs/2106.11937, DOI: https://doi.org/10.1090/proc/15914. Original paper
   copyright (c) 2021 Jiayin Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2106_11937.Defs

import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Horizontal Lines, Unit Segments, and Quadruple Parameter Spaces in `ℍ`

This module formalizes Section 2 of `arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets in the
First Heisenberg Group*, by Jiayin Liu) on horizontal lines, left-translated horizontal unit
segments, sub-Riemannian horizontality, and quadruple parameter spaces:

1. **Horizontal lines and unit segments**: defines `horizLineCurve` (`I_b`), `horizUnitSeg`
   (`J_b`), `paramLineCurve`, `paramLine` (`l_{(a,b,d)}`), and `paramSeg` (`l^ε_{(a,b,d)}`).
2. **Parametrization, unit Korányi length, and `x`-axis projection (`Lemma 2.1`)**: proves the
   left-translation identities `leftMul_horizLineCurve`, `leftMul_horizUnitSeg`, and
   `exists_leftMul_horizUnitSeg_eq`, the exact Korányi diameter `diam_paramSeg = 1`, total
   variation `eVariationOn_paramLineCurve = 1`, 1-dimensional Korányi Hausdorff measure
   `hausdorffMeasure_one_paramSeg = 1`, and the `x`-axis projection bound
   `one_half_lt_diam_xProj_paramSeg` (`> 1 / 2` for `b ∈ (-√3, √3)`).
3. **Sub-Riemannian horizontality (`Remark 2.2`) and quadruple parameter spaces**: proves
   `hasDerivAt_paramLineCurve` in the left-invariant horizontal frame `X = ∂_x - (y / 2) ∂_t`,
   `Y = ∂_y + (x / 2) ∂_t`, and defines `segParams` (`L(A)`) and `segParamsSlice` (`L(A, c)`).

## Main declarations

- `Papers.arxiv_2106_11937.horizLineCurve`, `Papers.arxiv_2106_11937.horizUnitSeg`,
  `Papers.arxiv_2106_11937.isOriginHorizUnitSegment_horizUnitSeg`,
  `Papers.arxiv_2106_11937.paramLineCurve`, `Papers.arxiv_2106_11937.paramLine`,
  `Papers.arxiv_2106_11937.paramSeg`.
- `Papers.arxiv_2106_11937.leftMul_horizLineCurve`,
  `Papers.arxiv_2106_11937.leftMul_horizUnitSeg`,
  `Papers.arxiv_2106_11937.exists_leftMul_horizUnitSeg_eq`,
  `Papers.arxiv_2106_11937.diam_paramSeg`,
  `Papers.arxiv_2106_11937.eVariationOn_paramLineCurve`,
  `Papers.arxiv_2106_11937.hausdorffMeasure_one_paramSeg`,
  `Papers.arxiv_2106_11937.xProj_paramSeg`,
  `Papers.arxiv_2106_11937.one_half_lt_diam_xProj_paramSeg`,
  `Papers.arxiv_2106_11937.hasDerivAt_paramLineCurve`.
- `Papers.arxiv_2106_11937.segParams`, `Papers.arxiv_2106_11937.segParamsSlice`,
  `Papers.arxiv_2106_11937.mem_segParamsSlice_iff`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`):
  - Section 2, Eq. (2.3) and Lemma 2.1:
    - Part (1) (Eq. (2.4), Eq. (2.5)): `leftMul_horizLineCurve`,
      `leftMul_horizUnitSeg`, `exists_leftMul_horizUnitSeg_eq`.
    - Part (2) (Eq. (2.6)): `paramLine`, `paramSeg`, `diam_paramSeg`,
      `eVariationOn_paramLineCurve`, `hausdorffMeasure_one_paramSeg`.
    - Part (3): `xProj_paramSeg`, `one_half_lt_diam_xProj_paramSeg`.
  - Section 2, Remark 2.2: `hasDerivAt_paramLineCurve`.
  - Section 2, Eq. (2.7) and Eq. (2.8): `segParams`, `segParamsSlice`,
    `mem_segParamsSlice_iff`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 Claim I).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_11937

section HorizontalSegments

/-- The horizontal line `I_b(τ) = (τ, b * τ, 0)` through the origin with slope `b`. -/
noncomputable def horizLineCurve (b τ : ℝ) : TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ofCoords τ (b * τ) 0

/-- Definitional unfolding of `horizLineCurve`. -/
theorem horizLineCurve_def (b τ : ℝ) :
    horizLineCurve b τ = ofCoords τ (b * τ) 0 := by rfl

@[simp]
theorem coordX_horizLineCurve (b τ : ℝ) : coordX (horizLineCurve b τ) = τ := by
  simp [horizLineCurve_def]

@[simp]
theorem coordY_horizLineCurve (b τ : ℝ) : coordY (horizLineCurve b τ) = b * τ := by
  simp [horizLineCurve_def]

@[simp]
theorem coordT_horizLineCurve (b τ : ℝ) : coordT (horizLineCurve b τ) = 0 := by
  simp [horizLineCurve_def]

/-- The origin-centered horizontal unit segment `J_b` with slope `b`, parametrized by
`τ ∈ (-1 / (2 √(b² + 1)), 1 / (2 √(b² + 1)))`. -/
noncomputable def horizUnitSeg (b : ℝ) : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  horizLineCurve b '' Set.Ioo (-(1 / (2 * √(b ^ 2 + 1)))) (1 / (2 * √(b ^ 2 + 1)))

/-- Definitional unfolding of `horizUnitSeg`. -/
theorem horizUnitSeg_def (b : ℝ) :
    horizUnitSeg b =
      horizLineCurve b '' Set.Ioo (-(1 / (2 * √(b ^ 2 + 1)))) (1 / (2 * √(b ^ 2 + 1))) := by rfl

/-- Every `horizUnitSeg b` is an origin-centered horizontal unit line segment in `ℍ`. -/
theorem isOriginHorizUnitSegment_horizUnitSeg (b : ℝ) :
    IsOriginHorizUnitSegment (horizUnitSeg b) := by
  let denom : ℝ := √(b ^ 2 + 1)
  have hb_pos : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then denom⁻¹ else b * denom⁻¹)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Real.norm_eq_abs, sq_abs]
      have hden2 : denom ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
      calc (denom⁻¹) ^ 2 + (b * denom⁻¹) ^ 2
          = (1 + b ^ 2) * (denom ^ 2)⁻¹ := by ring
        _ = (1 + b ^ 2) * (1 + b ^ 2)⁻¹ := by rw [hden2]; ring
        _ = 1 := mul_inv_cancel₀ hb_pos.ne'
    nlinarith [norm_nonneg u]
  rw [isOriginHorizUnitSegment_iff]
  refine ⟨u, hu, ?_⟩
  ext w
  simp only [horizUnitSeg_def, horizLineCurve_def, mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨s * denom, ⟨?_, ?_⟩, ?_⟩
    · have hmul := mul_lt_mul_of_pos_right hs1 hdenom_pos
      have heq : -(1 / (2 * denom)) * denom = -(1 / 2) := by
        field_simp [hdenom_pos.ne']
      linarith
    · have hmul := mul_lt_mul_of_pos_right hs2 hdenom_pos
      have heq : (1 / (2 * denom)) * denom = 1 / 2 := by
        field_simp [hdenom_pos.ne']
      linarith
    · dsimp [u]
      congr 1
      · rw [mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', mul_one]
      · rw [mul_assoc, mul_left_comm denom b denom⁻¹, mul_inv_cancel₀ hdenom_pos.ne', mul_one]
        ring
  · rintro ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩
    refine ⟨τ * denom⁻¹, ⟨?_, ?_⟩, ?_⟩
    · have h1 := mul_lt_mul_of_pos_right hτ1 (inv_pos.mpr hdenom_pos)
      have heq : -(1 / 2 : ℝ) * denom⁻¹ = -(1 / (2 * denom)) := by ring
      linarith
    · have h2 := mul_lt_mul_of_pos_right hτ2 (inv_pos.mpr hdenom_pos)
      have heq : (1 / 2 : ℝ) * denom⁻¹ = 1 / (2 * denom) := by ring
      linarith
    · dsimp [u]
      congr 1
      ring

/-- Parametrized horizontal line curve `s ↦ (s, b * s + a, -a * s / 2 + d)` in `ℍ`. -/
noncomputable def paramLineCurve (a b d s : ℝ) :
    TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ofCoords s (b * s + a) (-(a * s) / 2 + d)

/-- Definitional unfolding of `paramLineCurve`. -/
theorem paramLineCurve_def (a b d s : ℝ) :
    paramLineCurve a b d s = ofCoords s (b * s + a) (-(a * s) / 2 + d) := by rfl

@[simp, grind =]
theorem coordX_paramLineCurve (a b d s : ℝ) : coordX (paramLineCurve a b d s) = s := by
  simp [paramLineCurve_def]

@[simp, grind =]
theorem coordY_paramLineCurve (a b d s : ℝ) : coordY (paramLineCurve a b d s) = b * s + a := by
  simp [paramLineCurve_def]

@[simp, grind =]
theorem coordT_paramLineCurve (a b d s : ℝ) :
    coordT (paramLineCurve a b d s) = -(a * s) / 2 + d := by
  simp [paramLineCurve_def]

/-- Continuity of `(a, b, d, s) ↦ paramLineCurve a b d s`. -/
theorem continuous_paramLineCurve_uncurry :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ paramLineCurve q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have heq : (fun q : ℝ × ℝ × ℝ × ℝ ↦ paramLineCurve q.1 q.2.1 q.2.2.1 q.2.2.2) =
      coordsHomeomorph ∘ fun q : ℝ × ℝ × ℝ × ℝ ↦
        (q.2.2.2, q.2.1 * q.2.2.2 + q.1, -(q.1 * q.2.2.2) / 2 + q.2.2.1) := by
    funext q
    simp [paramLineCurve_def]
  rw [heq]
  exact coordsHomeomorph.continuous.comp (by fun_prop)

/-- The full parametrized horizontal line `l_{(a, b, d)} ⊆ ℍ`. -/
noncomputable def paramLine (a b d : ℝ) :
    Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  Set.range (paramLineCurve a b d)

/-- Definitional unfolding of `paramLine`. -/
theorem paramLine_def (a b d : ℝ) :
    paramLine a b d = Set.range (paramLineCurve a b d) := by rfl

/-- Unique intersection of the horizontal line `paramLine a b d` with the vertical plane `{x = c}`.
-/
theorem paramLine_inter_coordX_eq_singleton (a b d c : ℝ) :
    paramLine a b d ∩ {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c} =
      {paramLineCurve a b d c} := by
  ext w
  simp only [paramLine_def, mem_inter_iff, mem_range, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, hc⟩
    rw [coordX_paramLineCurve] at hc
    rw [hc]
  · rintro rfl
    exact ⟨⟨c, rfl⟩, coordX_paramLineCurve a b d c⟩

/-- The parametrized horizontal unit segment `l^ε_{(a, b, d)} ⊆ ℍ` over
`s ∈ (ε, ε + 1 / √(b² + 1))`. -/
noncomputable def paramSeg (a b d ε : ℝ) :
    Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  paramLineCurve a b d '' Set.Ioo ε (ε + 1 / √(b ^ 2 + 1))

/-- Definitional unfolding of `paramSeg`. -/
theorem paramSeg_def (a b d ε : ℝ) :
    paramSeg a b d ε = paramLineCurve a b d '' Set.Ioo ε (ε + 1 / √(b ^ 2 + 1)) := by rfl

/-- Pointwise left-translation identity for `horizLineCurve`:
`q * I_b(s - q_x) = (s, b * s + a, -a * s / 2 + d)` where `a = q_y - b * q_x` and
`d = q_z + a * q_x / 2`. -/
theorem leftMul_horizLineCurve (q : TauCeti.HeisenbergGroup.WithKoranyiMetric) (b s : ℝ) :
    q * horizLineCurve b (s - coordX q) =
      paramLineCurve (coordY q - b * coordX q) b
        (coordT q + (coordY q - b * coordX q) * coordX q / 2) s := by
  have hq : q = ofCoords (coordX q) (coordY q) (coordT q) := (ofCoords_coords q).symm
  rw [hq, horizLineCurve_def, paramLineCurve_def, ofCoords_mul]
  simp only [coordX_ofCoords, coordY_ofCoords, coordT_ofCoords]
  congr 1 <;> ring

/-- Left translation of the full horizontal line `range (horizLineCurve b)` by `q ∈ ℍ` equals
`paramLine a b d` with `a = q_y - b * q_x` and `d = q_z + a * q_x / 2`. -/
theorem leftMul_horizLine (q : TauCeti.HeisenbergGroup.WithKoranyiMetric) (b : ℝ) :
    (fun w ↦ q * w) '' Set.range (horizLineCurve b) =
      paramLine (coordY q - b * coordX q) b
        (coordT q + (coordY q - b * coordX q) * coordX q / 2) := by
  ext w
  simp only [paramLine_def, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    refine ⟨coordX q + τ, ?_⟩
    have hl := (leftMul_horizLineCurve q b (coordX q + τ)).symm
    rwa [add_sub_cancel_left] at hl
  · rintro ⟨s, rfl⟩
    exact ⟨horizLineCurve b (s - coordX q), ⟨s - coordX q, rfl⟩, leftMul_horizLineCurve q b s⟩

/-- Left translation of `horizUnitSeg b` by `q ∈ ℍ` equals `paramSeg a b d ε` with
`a = q_y - b * q_x`, `d = q_z + a * q_x / 2`, and `ε = q_x - 1 / (2 √(b² + 1))`. -/
theorem leftMul_horizUnitSeg (q : TauCeti.HeisenbergGroup.WithKoranyiMetric) (b : ℝ) :
    (fun w ↦ q * w) '' horizUnitSeg b =
      paramSeg (coordY q - b * coordX q) b
        (coordT q + (coordY q - b * coordX q) * coordX q / 2)
        (coordX q - 1 / (2 * √(b ^ 2 + 1))) := by
  ext w
  simp only [horizUnitSeg_def, paramSeg_def, mem_image, mem_Ioo]
  have htwo : 1 / √(b ^ 2 + 1) = 2 * (1 / (2 * √(b ^ 2 + 1))) := by ring
  constructor
  · rintro ⟨_, ⟨τ, ⟨h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨coordX q + τ, ⟨by linarith, by linarith⟩, ?_⟩
    have hl := (leftMul_horizLineCurve q b (coordX q + τ)).symm
    rwa [add_sub_cancel_left] at hl
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨horizLineCurve b (s - coordX q), ⟨s - coordX q, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    exact leftMul_horizLineCurve q b s

/-- Conversely, every `paramSeg a b d ε` is a left translate of `horizUnitSeg b`. -/
theorem exists_leftMul_horizUnitSeg_eq (a b d ε : ℝ) :
    ∃ q : TauCeti.HeisenbergGroup.WithKoranyiMetric,
      (fun w ↦ q * w) '' horizUnitSeg b = paramSeg a b d ε := by
  let q₁ : ℝ := ε + 1 / (2 * √(b ^ 2 + 1))
  let q₂ : ℝ := a + b * q₁
  let q₃ : ℝ := d - a * q₁ / 2
  refine ⟨ofCoords q₁ q₂ q₃, ?_⟩
  rw [leftMul_horizUnitSeg]
  simp only [coordX_ofCoords, coordY_ofCoords, coordT_ofCoords]
  dsimp [q₁, q₂, q₃]
  congr 1 <;> ring

/-- Distance along `paramLineCurve a b d` is proportional to parameter difference with speed
`√(b² + 1)`. -/
theorem dist_paramLineCurve (a b d s₁ s₂ : ℝ) :
    dist (paramLineCurve a b d s₁) (paramLineCurve a b d s₂) = |s₁ - s₂| * √(b ^ 2 + 1) := by
  rw [paramLineCurve_def, paramLineCurve_def, dist_ofCoords]
  have h1 : (s₁ - s₂) ^ 2 + (b * s₁ + a - (b * s₂ + a)) ^ 2 = (s₁ - s₂) ^ 2 * (b ^ 2 + 1) := by
    ring
  have h2 : -(a * s₁) / 2 + d - (-(a * s₂) / 2 + d) -
      (s₂ * (b * s₁ + a) - s₁ * (b * s₂ + a)) / 2 = 0 := by ring
  rw [h1, h2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  have hnn : 0 ≤ (s₁ - s₂) ^ 2 * (b ^ 2 + 1) := by positivity
  rw [show ((s₁ - s₂) ^ 2 * (b ^ 2 + 1)) ^ 2 =
      ((s₁ - s₂) ^ 2 * (b ^ 2 + 1)) ^ (2 : ℕ) by ring,
    ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- `paramSeg a b d ε` has metric diameter `1` in the Korányi metric. -/
theorem diam_paramSeg (a b d ε : ℝ) : Metric.diam (paramSeg a b d ε) = 1 := by
  have hden_pos : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlen_pos : 0 < 1 / √(b ^ 2 + 1) := one_div_pos.mpr hden_pos
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    rw [dist_paramLineCurve]
    have habs : |s₁ - s₂| ≤ 1 / √(b ^ 2 + 1) :=
      abs_sub_le_iff.mpr ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₂.2, hs₁.1]⟩
    calc |s₁ - s₂| * √(b ^ 2 + 1)
        ≤ (1 / √(b ^ 2 + 1)) * √(b ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right habs hden_pos.le
      _ = 1 := one_div_mul_cancel hden_pos.ne'
  · by_contra! hlt
    let δ : ℝ := 1 - Metric.diam (paramSeg a b d ε)
    have hδ : 0 < δ := sub_pos.mpr hlt
    let η : ℝ := min (δ / (4 * √(b ^ 2 + 1))) (1 / (4 * √(b ^ 2 + 1)))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_le_len : η ≤ 1 / (4 * √(b ^ 2 + 1)) := min_le_right _ _
    have hη_le_δ : η ≤ δ / (4 * √(b ^ 2 + 1)) := min_le_left _ _
    let s₁ : ℝ := ε + η
    let s₂ : ℝ := ε + 1 / √(b ^ 2 + 1) - η
    have h4 : 1 / (4 * √(b ^ 2 + 1)) = (1 / √(b ^ 2 + 1)) / 4 := by ring
    have hs₁ : s₁ ∈ Set.Ioo ε (ε + 1 / √(b ^ 2 + 1)) :=
      ⟨by linarith, by linarith [hη_le_len, h4]⟩
    have hs₂ : s₂ ∈ Set.Ioo ε (ε + 1 / √(b ^ 2 + 1)) :=
      ⟨by linarith [hη_le_len, h4], by linarith⟩
    have hbdd : Bornology.IsBounded (paramSeg a b d ε) := by
      rw [Metric.isBounded_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_paramLineCurve]
      have habs : |t₁ - t₂| ≤ 1 / √(b ^ 2 + 1) :=
        abs_sub_le_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₂.2, ht₁.1]⟩
      calc |t₁ - t₂| * √(b ^ 2 + 1)
          ≤ (1 / √(b ^ 2 + 1)) * √(b ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right habs hden_pos.le
        _ = 1 := one_div_mul_cancel hden_pos.ne'
    have hdist_le : dist (paramLineCurve a b d s₁) (paramLineCurve a b d s₂) ≤
        Metric.diam (paramSeg a b d ε) :=
      Metric.dist_le_diam_of_mem hbdd ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    rw [dist_paramLineCurve] at hdist_le
    have hs_diff : s₁ < s₂ := by dsimp [s₁, s₂]; linarith [hη_le_len, h4]
    rw [abs_of_neg (sub_neg.mpr hs_diff), neg_sub] at hdist_le
    have hprod : (s₂ - s₁) * √(b ^ 2 + 1) = 1 - 2 * η * √(b ^ 2 + 1) := by
      have hsub : s₂ - s₁ = 1 / √(b ^ 2 + 1) - 2 * η := by dsimp [s₁, s₂]; ring
      rw [hsub, sub_mul, one_div_mul_cancel hden_pos.ne']
    have h2η : 2 * η * √(b ^ 2 + 1) ≤ δ / 2 := by
      have hm := mul_le_mul_of_nonneg_right hη_le_δ hden_pos.le
      have heq : δ / (4 * √(b ^ 2 + 1)) * √(b ^ 2 + 1) = δ / 4 := by
        field_simp [hden_pos.ne']
      linarith
    dsimp [δ] at h2η
    linarith

/-- The Korányi total variation (arc length) of `paramLineCurve a b d` on
`[ε, ε + 1 / √(b² + 1)]` equals `1`. -/
theorem eVariationOn_paramLineCurve (a b d ε : ℝ) :
    eVariationOn (paramLineCurve a b d) (Set.Icc ε (ε + 1 / √(b ^ 2 + 1))) = 1 := by
  let L : ℝ := √(b ^ 2 + 1)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := ε + 1 / √(b ^ 2 + 1)
  have hεc : ε ≤ c := by dsimp [c]; linarith [one_div_pos.mpr hL_pos]
  have hLc : L * (c - ε) = 1 := by
    dsimp [c, L]; field_simp [hL_pos.ne']; ring
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hus⟩
    have hstep : ∀ i ∈ Finset.range n,
        edist (paramLineCurve a b d (u (i + 1))) (paramLineCurve a b d (u i)) =
          ENNReal.ofReal (L * u (i + 1) - L * u i) := by
      intro i _
      rw [edist_dist, dist_paramLineCurve, abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
      congr 1
      dsimp [L]
      ring
    rw [Finset.sum_congr rfl hstep, ← ENNReal.ofReal_sum_of_nonneg]
    · rw [Finset.sum_range_sub (fun i ↦ L * u i), ← mul_sub]
      have hsub_le : u n - u 0 ≤ c - ε :=
        sub_le_sub (hus n).2 (hus 0).1
      have hmul_le : L * (u n - u 0) ≤ 1 := by
        calc L * (u n - u 0) ≤ L * (c - ε) := mul_le_mul_of_nonneg_left hsub_le hL_pos.le
          _ = 1 := hLc
      exact (ENNReal.ofReal_le_ofReal hmul_le).trans_eq ENNReal.ofReal_one
    · intro i _
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hu (Nat.le_succ i)) hL_pos.le)
  · have hed : edist (paramLineCurve a b d c) (paramLineCurve a b d ε) = 1 := by
      rw [edist_dist, dist_paramLineCurve, abs_of_nonneg (sub_nonneg.mpr hεc)]
      change ENNReal.ofReal ((c - ε) * L) = 1
      rw [mul_comm, hLc, ENNReal.ofReal_one]
    rw [← hed]
    exact eVariationOn.edist_le (paramLineCurve a b d)
      (right_mem_Icc.mpr hεc) (left_mem_Icc.mpr hεc)

/-- The 1-dimensional Korányi Hausdorff measure of `paramSeg a b d ε` equals `1`. -/
theorem hausdorffMeasure_one_paramSeg (a b d ε : ℝ) :
    μH[1] (paramSeg a b d ε) = 1 := by
  let L : ℝ := √(b ^ 2 + 1)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  let g : ℝ → TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    fun t ↦ paramLineCurve a b d (ε + t / L)
  have hg_iso : Isometry g := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    dsimp [g]
    rw [dist_paramLineCurve, Real.dist_eq]
    have hsub : ε + t₁ / L - (ε + t₂ / L) = (t₁ - t₂) / L := by ring
    rw [hsub, abs_div, abs_of_pos hL_pos, div_mul_cancel₀ _ hL_pos.ne']
  have himg : paramSeg a b d ε = g '' Set.Ioo 0 1 := by
    ext w
    simp only [paramSeg_def, g, mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨(s - ε) * L, ⟨mul_pos (sub_pos.mpr hs1) hL_pos, ?_⟩, ?_⟩
      · have h := mul_lt_mul_of_pos_right hs2 hL_pos
        have hr : (ε + 1 / √(b ^ 2 + 1)) * L = ε * L + 1 := by
          dsimp [L]; field_simp [hL_pos.ne']
        linarith
      · congr 1; field_simp [hL_pos.ne']; ring
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨ε + t / L, ⟨lt_add_of_pos_right ε (div_pos ht1 hL_pos), ?_⟩, rfl⟩
      have h := div_lt_div_of_pos_right ht2 hL_pos
      dsimp [L]; linarith
  rw [himg, hg_iso.hausdorffMeasure_image (Or.inl zero_le_one) (Set.Ioo 0 1),
    hausdorffMeasure_real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Orthogonal projection of `paramSeg a b d ε` onto the `x`-axis equals the open interval
`(ε, ε + 1 / √(b² + 1))`. -/
theorem xProj_paramSeg (a b d ε : ℝ) :
    coordX '' paramSeg a b d ε = Set.Ioo ε (ε + 1 / √(b ^ 2 + 1)) := by
  ext s
  simp only [paramSeg_def, mem_image, mem_Ioo]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simpa using ht
  · intro hs
    exact ⟨paramLineCurve a b d s, ⟨s, hs, rfl⟩, coordX_paramLineCurve a b d s⟩

/-- If `b ∈ (-√3, √3)`, the `x`-axis projection of `paramSeg a b d ε` has Euclidean diameter
strictly greater than `1 / 2`. -/
theorem one_half_lt_diam_xProj_paramSeg {b : ℝ} (hb : b ∈ Set.Ioo (-√3) √3) (a d ε : ℝ) :
    (1 / 2 : ℝ) < Metric.diam (coordX '' paramSeg a b d ε) := by
  have hden_pos : 0 < √(b ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlen_pos : 0 < 1 / √(b ^ 2 + 1) := one_div_pos.mpr hden_pos
  rw [xProj_paramSeg, Real.diam_Ioo (by linarith [hlen_pos]), add_sub_cancel_left]
  have hb_abs : |b| < √3 := abs_lt.mpr hb
  have hb_sq : b ^ 2 < 3 := by
    have hlt : |b| < |√3| := by
      rwa [abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    have h := sq_lt_sq.mpr hlt
    rwa [Real.sq_sqrt (by norm_num)] at h
  have hden_lt : √(b ^ 2 + 1) < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rw [one_div, one_div, inv_lt_inv₀ (by norm_num) hden_pos]
  linarith

/-- Horizontality of `paramLineCurve a b d`: its Euclidean derivative at `s` equals
`X(γ(s)) + b • Y(γ(s))` in the left-invariant horizontal frame `Heisenberg.vecX`,
`Heisenberg.vecY`. -/
theorem hasDerivAt_paramLineCurve (a b d s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t, b * t + a, -(a * t) / 2 + d))
      (Heisenberg.vecX (s, b * s + a, -(a * s) / 2 + d) +
        b • Heisenberg.vecY (s, b * s + a, -(a * s) / 2 + d)) s := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hy : HasDerivAt (fun t : ℝ ↦ b * t + a) b s := by
    simpa using ((hasDerivAt_id s).const_mul b).add_const a
  have hz : HasDerivAt (fun t : ℝ ↦ -(a * t) / 2 + d) (-(a / 2)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(a / 2) * t + d) (-(a / 2)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-(a / 2))).add_const d
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
  refine (hx.prodMk (hy.prodMk hz)).congr_deriv ?_
  rw [Heisenberg.vecX_def, Heisenberg.vecY_def]
  ext <;> simp
  ring

/-- The quadruple parameter set
`L(A) = {(a, b, d, ε) ∈ ℝ × (-√3, √3) × ℝ × ℝ | l^ε_{(a,b,d)} ⊆ A}`. -/
def segParams (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Set.Ioo (-√3) √3 ∧ paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ⊆ A}

/-- Definitional unfolding of `segParams`. -/
theorem segParams_def (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    segParams A =
      {p | p.2.1 ∈ Set.Ioo (-√3) √3 ∧ paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ⊆ A} := by rfl

@[simp, grind =]
theorem mem_segParams_iff {A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ segParams A ↔
      p.2.1 ∈ Set.Ioo (-√3) √3 ∧ paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ⊆ A := by rfl

/-- The slice parameter set `L(A, c) = {(a, b, d, ε) ∈ L(A) | l^ε_{(a,b,d)} ∩ {x = c} ≠ ∅}`. -/
def segParamsSlice (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {p ∈ segParams A |
    (paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ∩
      {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}).Nonempty}

/-- Definitional unfolding of `segParamsSlice`. -/
theorem segParamsSlice_def (A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) (c : ℝ) :
    segParamsSlice A c =
      {p ∈ segParams A |
        (paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 ∩
          {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordX w = c}).Nonempty} := by rfl

/-- Membership in `segParamsSlice A c` expressed explicitly via the interval condition
`ε < c < ε + 1 / √(b² + 1)`. -/
@[simp, grind =]
theorem mem_segParamsSlice_iff {A : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} {c : ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ segParamsSlice A c ↔
      p ∈ segParams A ∧ p.2.2.2 < c ∧ c < p.2.2.2 + 1 / √(p.2.1 ^ 2 + 1) := by
  simp only [segParamsSlice_def, mem_sep_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨w, hw_seg, rfl⟩
    have hx : coordX w ∈ coordX '' paramSeg p.1 p.2.1 p.2.2.1 p.2.2.2 := ⟨w, hw_seg, rfl⟩
    rwa [xProj_paramSeg, mem_Ioo] at hx
  · intro hc
    refine ⟨paramLineCurve p.1 p.2.1 p.2.2.1 c, ⟨c, hc, rfl⟩, ?_⟩
    simp

end HorizontalSegments

end Papers.arxiv_2106_11937
