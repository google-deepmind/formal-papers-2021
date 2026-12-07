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

public import PaperLib.MeasureTheory.Geometric.EilenbergCoarea
public import Papers.arxiv_2106_11937.Sharpness
public import Papers.arxiv_2106_11937.Step1Claims

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Planar Euclidean Kakeya Dimension `2` and Section 1 Euclidean Dimension Remark

This module formalizes the Euclidean Kakeya and Hausdorff-dimension results from Section 1 of
`arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets in the First Heisenberg Group*, by Jiayin
Liu), proved unconditionally under **standard Lean axioms** (zero external theorem axioms):

1. **Euclidean Kakeya sets (`IsEuclideanKakeyaSet`)**: defines Euclidean Kakeya sets in `ℝ^n`
   (containing a unit open line segment parallel to every unit direction `e ∈ S^{n-1}`) and proves
   that orthogonal projection onto the `{xoy}`-plane sends every Heisenberg Kakeya set `E ⊆ ℍ` to
   a planar Euclidean Kakeya set `xyProj '' (euclidCoords '' E) ⊆ ℝ²`.
2. **Planar Euclidean Kakeya theorem (`dimH_eq_two_of_isEuclideanKakeyaSet`)**: proves from scratch
   under standard Lean axioms that every Kakeya set `E' ⊆ ℝ²` satisfies `dimH E' = 2`, combining
   `G_δ` dimension envelopes, parameter-slice analytic compact extraction, Frostman's lemma, dyadic
   Riesz `s`-energy bounds along linear projection families, and the Eilenberg–Harrold coarea slice
   dimension bound.
3. **Section 1 Euclidean Hausdorff dimension of Heisenberg Kakeya sets**: deduces that in Euclidean
   `(x, y, t)` coordinates on `ℝ³`, every Kakeya set `E ⊆ ℍ` has Euclidean Hausdorff dimension at
   least `2` (`two_le_euclidDimH_of_isKakeyaSet`), and that `2` is sharp via the `{xoy}`-plane
   (`euclidDimH_xoyPlane : dimH (euclidCoords '' xoyPlane) = 2`).

## Main declarations

- `Papers.arxiv_2106_11937.IsEuclideanKakeyaSet`,
  `Papers.arxiv_2106_11937.euclidCoords`, `Papers.arxiv_2106_11937.xyProj`,
  `Papers.arxiv_2106_11937.lipschitzWith_one_xyProj`,
  `Papers.arxiv_2106_11937.lipschitzWith_one_xyProj_koranyi`,
  `Papers.arxiv_2106_11937.isEuclideanKakeyaSet_xyProj_of_isKakeyaSet`.
- `Papers.arxiv_2106_11937.two_le_dimH_of_isEuclideanKakeyaSet`,
  `Papers.arxiv_2106_11937.dimH_eq_two_of_isEuclideanKakeyaSet`.
- `Papers.arxiv_2106_11937.two_le_euclidDimH_of_isKakeyaSet`,
  `Papers.arxiv_2106_11937.euclidDimH_xoyPlane`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`), Section 1:
  - Lines 288–294: `IsEuclideanKakeyaSet`, `dimH_eq_two_of_isEuclideanKakeyaSet`.
  - Line 308: `euclidCoords`, `xyProj`, `lipschitzWith_one_xyProj`,
    `isEuclideanKakeyaSet_xyProj_of_isKakeyaSet`, `two_le_euclidDimH_of_isKakeyaSet`,
    `euclidDimH_xoyPlane`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_11937

/-! ### 1. Euclidean Kakeya Sets and Orthogonal Projection to the `{xoy}`-Plane -/

section EuclideanProjection

/-- A subset `E' ⊆ EuclideanSpace ℝ (Fin n)` is a **Euclidean Kakeya set** if for every unit
vector `e ∈ S^{n - 1}` (`‖e‖ = 1`), there exists `x₀ ∈ ℝ^n` such that the unit open line segment
`{x₀ + t • e | t ∈ (0, 1)}` is contained in `E'`. -/
def IsEuclideanKakeyaSet (n : ℕ) (E' : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
    ∃ x₀ : EuclideanSpace ℝ (Fin n), (fun t : ℝ ↦ x₀ + t • e) '' Set.Ioo (0 : ℝ) 1 ⊆ E'

/-- Definitional unfolding of `IsEuclideanKakeyaSet`. -/
theorem isEuclideanKakeyaSet_def (n : ℕ) (E' : Set (EuclideanSpace ℝ (Fin n))) :
    IsEuclideanKakeyaSet n E' =
      (∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        ∃ x₀ : EuclideanSpace ℝ (Fin n),
          (fun t : ℝ ↦ x₀ + t • e) '' Set.Ioo (0 : ℝ) 1 ⊆ E') := by rfl

@[simp, grind =]
theorem isEuclideanKakeyaSet_iff {n : ℕ} {E' : Set (EuclideanSpace ℝ (Fin n))} :
    IsEuclideanKakeyaSet n E' ↔
      ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        ∃ x₀ : EuclideanSpace ℝ (Fin n),
          (fun t : ℝ ↦ x₀ + t • e) '' Set.Ioo (0 : ℝ) 1 ⊆ E' := by rfl

/-- Monotonicity of `IsEuclideanKakeyaSet` under set inclusion. -/
theorem IsEuclideanKakeyaSet.mono {n : ℕ} {E' F' : Set (EuclideanSpace ℝ (Fin n))}
    (hE' : IsEuclideanKakeyaSet n E') (hsub : E' ⊆ F') : IsEuclideanKakeyaSet n F' :=
  fun e he ↦ by
    obtain ⟨x₀, hx₀⟩ := hE' e he
    exact ⟨x₀, hx₀.trans hsub⟩

/-- Symmetric Euclidean coordinate chart `w ↦ (coordX w, coordY w, coordT w) ∈ ℝ³` on `ℍ`. -/
noncomputable def euclidCoords (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => coordX w
    | 1 => coordY w
    | 2 => coordT w)

/-- Definitional unfolding of `euclidCoords`. -/
theorem euclidCoords_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    euclidCoords w =
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => coordX w
        | 1 => coordY w
        | 2 => coordT w) := by rfl

@[simp]
theorem euclidCoords_apply_zero (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    euclidCoords w 0 = coordX w := by rfl

@[simp]
theorem euclidCoords_apply_one (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    euclidCoords w 1 = coordY w := by rfl

@[simp]
theorem euclidCoords_apply_two (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    euclidCoords w 2 = coordT w := by rfl

/-- Euclidean orthogonal projection `ℝ³ → ℝ²` onto the `{xoy}`-plane `(x, y, t) ↦ (x, y)`. -/
noncomputable def xyProj (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦
    match j with
    | 0 => p 0
    | 1 => p 1)

/-- Definitional unfolding of `xyProj`. -/
theorem xyProj_def (p : EuclideanSpace ℝ (Fin 3)) :
    xyProj p =
      WithLp.toLp 2 (fun j : Fin 2 ↦
        match j with
        | 0 => p 0
        | 1 => p 1) := by rfl

@[simp]
theorem xyProj_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : xyProj p 0 = p 0 := by rfl

@[simp]
theorem xyProj_apply_one (p : EuclideanSpace ℝ (Fin 3)) : xyProj p 1 = p 1 := by rfl

/-- Orthogonal projection `xyProj : ℝ³ → ℝ²` is `1`-Lipschitz in the Euclidean metric. -/
theorem lipschitzWith_one_xyProj : LipschitzWith 1 xyProj := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖xyProj p - xyProj q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, xyProj_apply_zero, xyProj_apply_one]
    linarith [sq_nonneg (p 2 - q 2)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The horizontal projection `xyProj ∘ euclidCoords : (ℍ, d_ℍ) → ℝ²` is `1`-Lipschitz with
respect to the Korányi metric on the domain and the Euclidean metric on `ℝ²`. -/
theorem lipschitzWith_one_xyProj_koranyi : LipschitzWith 1 (xyProj ∘ euclidCoords) := by
  refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq : ‖(xyProj ∘ euclidCoords) w - (xyProj ∘ euclidCoords) w'‖ ^ 2 ≤ dist w w' ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Function.comp_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, xyProj_apply_zero,
      xyProj_apply_one, euclidCoords_apply_zero, euclidCoords_apply_one]
    exact sq_sub_coordX_add_sq_sub_coordY_le_dist_sq w w'
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq dist_nonneg] at hsqrt

/-- Orthogonal projection to the `{xoy}`-plane maps every Heisenberg Kakeya set `E ⊆ ℍ` onto a
planar Euclidean Kakeya set `xyProj '' (euclidCoords '' E) ⊆ ℝ²` (Section 1, line 308). -/
theorem isEuclideanKakeyaSet_xyProj_of_isKakeyaSet
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) :
    IsEuclideanKakeyaSet 2 (xyProj '' (euclidCoords '' E)) := by
  rw [isEuclideanKakeyaSet_iff]
  intro e he
  obtain ⟨q, hq⟩ := (isKakeyaSet_iff.mp hE)
    ((fun τ : ℝ ↦ ofCoords (τ * e 0) (τ * e 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    (isOriginHorizUnitSegment_iff.mpr ⟨e, he, rfl⟩)
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦
      match j with
      | 0 => coordX q - (1 / 2) * e 0
      | 1 => coordY q - (1 / 2) * e 1)
  refine ⟨x₀, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hτ : t - 1 / 2 ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let w : TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    q * ofCoords ((t - 1 / 2) * e 0) ((t - 1 / 2) * e 1) 0
  have hwE : w ∈ E := hq ⟨ofCoords ((t - 1 / 2) * e 0) ((t - 1 / 2) * e 1) 0, ⟨t - 1 / 2, hτ, rfl⟩,
    rfl⟩
  refine ⟨euclidCoords w, ⟨w, hwE, rfl⟩, ?_⟩
  ext j
  fin_cases j
  · change xyProj (euclidCoords w) 0 = (x₀ + t • e) 0
    simp only [x₀, w, xyProj_apply_zero, euclidCoords_apply_zero, coordX_mul, coordX_ofCoords,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · change xyProj (euclidCoords w) 1 = (x₀ + t • e) 1
    simp only [x₀, w, xyProj_apply_one, euclidCoords_apply_one, coordY_mul, coordY_ofCoords,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end EuclideanProjection

/-! ### 2. Planar Euclidean Kakeya Theorem (`dimH E' = 2`) under Standard Lean Axioms -/

section PlanarKakeyaProof

private noncomputable def proj12 (p : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦
    match j with
    | 0 => p.1
    | 1 => p.2.1)

private lemma continuous_proj12 : Continuous proj12 := by
  have heq : proj12 = xyProj ∘ proj123 := by
    funext p
    ext j
    fin_cases j
    · change proj12 p 0 = xyProj (proj123 p) 0
      simp [proj12]
    · change proj12 p 1 = xyProj (proj123 p) 1
      simp [proj12]
  rw [heq]
  exact lipschitzWith_one_xyProj.continuous.comp continuous_proj123

private lemma exists_compact_planar_slice_interval
    {G' : Set (EuclideanSpace ℝ (Fin 2))} (hG'_kakeya : IsEuclideanKakeyaSet 2 G')
    (hG'_gdelta : IsGδ G') :
    ∃ u v : ℝ, u < v ∧ ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact B ∧ 0 < μH[1] B ∧ 1 ≤ dimH B ∧
        ∀ c ∈ Set.Icc u v, ∀ p ∈ B,
          (WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => c | 1 => p 0 + c * p 1)) ∈ G' := by
  let xyMap : TauCeti.HeisenbergGroup.WithKoranyiMetric → EuclideanSpace ℝ (Fin 2) :=
    xyProj ∘ euclidCoords
  let G : Set TauCeti.HeisenbergGroup.WithKoranyiMetric := xyMap ⁻¹' G'
  have hG_gdelta : IsGδ G := hG'_gdelta.preimage lipschitzWith_one_xyProj_koranyi.continuous
  let H₀ : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.2.2.1 = 0}
  have hH₀_closed : IsClosed H₀ := isClosed_singleton.preimage (by fun_prop)
  have hslope_sub : Set.Ioo (-√3) √3 ⊆
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' (segParams G ∩ H₀) := by
    intro b hb
    let L : ℝ := √(b ^ 2 + 1)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    let e : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => 1 / L | 1 => b / L)
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [e, Real.norm_eq_abs, sq_abs, div_pow]
        have hL2 : L ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
        have hne : b ^ 2 + 1 ≠ 0 := by positivity
        rw [hL2]
        field_simp [hne]
        ring
      nlinarith [norm_nonneg e]
    obtain ⟨x₀, hx₀⟩ := (isEuclideanKakeyaSet_iff.mp hG'_kakeya) e he_norm
    let a : ℝ := x₀ 1 - b * x₀ 0
    let ε : ℝ := x₀ 0
    refine ⟨(a, b, 0, ε), ⟨?_, rfl⟩, rfl⟩
    rw [mem_segParams_iff]
    refine ⟨hb, ?_⟩
    rw [paramSeg_def]
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    change xyMap (paramLineCurve a b 0 s) ∈ G'
    let t : ℝ := (s - ε) * L
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos (sub_pos.mpr hs1) hL_pos, ?_⟩
      have hm := mul_lt_mul_of_pos_right hs2 hL_pos
      have h1 : (ε + 1 / √(b ^ 2 + 1)) * L = ε * L + 1 := by
        dsimp [L]
        field_simp [hL_pos.ne']
      dsimp [t]
      linarith
    have heq_pt : xyMap (paramLineCurve a b 0 s) = x₀ + t • e := by
      ext j
      fin_cases j
      · change xyMap (paramLineCurve a b 0 s) 0 = (x₀ + t • e) 0
        simp only [xyMap, Function.comp_apply, xyProj_apply_zero, euclidCoords_apply_zero,
          coordX_paramLineCurve, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, t, ε]
        field_simp [hL_pos.ne']
        ring
      · change xyMap (paramLineCurve a b 0 s) 1 = (x₀ + t • e) 1
        simp only [xyMap, Function.comp_apply, xyProj_apply_one, euclidCoords_apply_one,
          coordY_paramLineCurve, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, t, a, ε]
        field_simp [hL_pos.ne']
        ring
    rw [heq_pt]
    exact hx₀ ⟨t, ht_mem, rfl⟩
  have hpos_all : 0 < μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' (segParams G ∩ H₀)) := by
    have hIoo : (0 : ℝ≥0∞) < μH[1] (Set.Ioo (-√3) √3) := by
      rw [hausdorffMeasure_real, Real.volume_Ioo, ENNReal.ofReal_pos]
      have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    exact hIoo.trans_le (measure_mono hslope_sub)
  have hunion : segParams G ∩ H₀ = ⋃ c : ℚ, (segParamsSlice G (c : ℝ) ∩ H₀) := by
    rw [segParams_eq_iUnion_rat, iUnion_inter]
  have hex_c0 : ∃ c₀ : ℝ,
      0 < μH[1] (proj12 '' (segParamsSlice G c₀ ∩ H₀)) := by
    have hex_rat : ∃ c₀ : ℚ,
        0 < μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' (segParamsSlice G (c₀ : ℝ) ∩ H₀)) := by
      by_contra hall
      push Not at hall
      have hnull : μH[1] ((fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' (segParams G ∩ H₀)) = 0 := by
        rw [hunion, Set.image_iUnion]
        exact measure_iUnion_null fun c ↦ le_bot_iff.mp (hall c)
      exact hpos_all.ne' hnull
    obtain ⟨c₀, hc₀⟩ := hex_rat
    refine ⟨(c₀ : ℝ), hc₀.trans_le ?_⟩
    have hlip2 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have himg : (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) '' (segParamsSlice G c₀ ∩ H₀) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) '' (proj12 '' (segParamsSlice G c₀ ∩ H₀)) := by
      rw [← Set.image_comp]
      rfl
    rw [himg]
    simpa using hlip2.hausdorffMeasure_image_le zero_le_one _
  obtain ⟨c₀, hc₀_pos⟩ := hex_c0
  let L₁ : Set (ℝ × ℝ × ℝ × ℝ) := segParamsSlice G c₀ ∩ segParamsSlice G (c₀ - 1 / 4) ∩ H₀
  let R₁ : Set (ℝ × ℝ × ℝ × ℝ) := segParamsSlice G c₀ ∩ segParamsSlice G (c₀ + 1 / 4) ∩ H₀
  have hcov_quarter : segParamsSlice G c₀ ∩ H₀ ⊆ L₁ ∪ R₁ := by
    rintro p ⟨hp, hpH⟩
    have hp_s := hp
    rw [mem_segParamsSlice_iff] at hp_s
    have hp_p := hp_s.1
    rw [mem_segParams_iff] at hp_p
    have hlen : (1 / 2 : ℝ) < 1 / √(p.2.1 ^ 2 + 1) := by
      have hd := one_half_lt_diam_xProj_paramSeg hp_p.1 0 0 0
      have hpos : 0 < 1 / √(p.2.1 ^ 2 + 1) :=
        one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      rwa [xProj_paramSeg, Real.diam_Ioo (by linarith), sub_zero, zero_add] at hd
    by_cases hlt : p.2.2.2 < c₀ - 1 / 4
    · exact Or.inl ⟨⟨hp, mem_segParamsSlice_iff.mpr ⟨hp_s.1, hlt, by linarith [hp_s.2.2]⟩⟩, hpH⟩
    · exact Or.inr ⟨⟨hp, mem_segParamsSlice_iff.mpr ⟨hp_s.1, by linarith [hp_s.2.1],
        by linarith⟩⟩, hpH⟩
  have hbranch : 0 < μH[1] (proj12 '' L₁) ∨ 0 < μH[1] (proj12 '' R₁) := by
    by_contra hboth
    push Not at hboth
    have h0 : μH[1] (proj12 '' (segParamsSlice G c₀ ∩ H₀)) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc μH[1] (proj12 '' (segParamsSlice G c₀ ∩ H₀))
          ≤ μH[1] (proj12 '' (L₁ ∪ R₁)) := measure_mono (Set.image_mono hcov_quarter)
        _ = μH[1] ((proj12 '' L₁) ∪ (proj12 '' R₁)) := by rw [Set.image_union]
        _ ≤ μH[1] (proj12 '' L₁) + μH[1] (proj12 '' R₁) := measure_union_le _ _
        _ = 0 := by rw [nonpos_iff_eq_zero.mp hboth.1, nonpos_iff_eq_zero.mp hboth.2, add_zero]
    exact hc₀_pos.ne' h0
  have hextract : ∀ c₁ : ℝ,
      0 < μH[1] (proj12 '' (segParamsSlice G c₀ ∩ segParamsSlice G c₁ ∩ H₀)) →
      ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
        IsCompact B ∧ B ⊆ proj12 '' (segParamsSlice G c₀ ∩ segParamsSlice G c₁ ∩ H₀) ∧
          0 < μH[1] B ∧ 1 ≤ dimH B := fun c₁ hpos ↦ by
    have hg : IsGδ (segParamsSlice G c₀ ∩ segParamsSlice G c₁ ∩ H₀) :=
      ((claim_I_isGδ_segParamsSlice hG_gdelta c₀).inter
        (claim_I_isGδ_segParamsSlice hG_gdelta c₁)).inter hH₀_closed.isGδ
    have han : AnalyticSet (proj12 '' (segParamsSlice G c₀ ∩ segParamsSlice G c₁ ∩ H₀)) :=
      hg.measurableSet.analyticSet.image_of_continuous continuous_proj12
    obtain ⟨B, hB_comp, hB_sub, hB_pos⟩ :=
      MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet
        zero_le_one han hpos
    have hB_dim : 1 ≤ dimH B := by
      have hne : μH[((1 : ℝ≥0) : ℝ)] B ≠ 0 := by simpa using hB_pos.ne'
      simpa using le_dimH_of_hausdorffMeasure_ne_zero hne
    exact ⟨B, hB_comp, hB_sub, hB_pos, hB_dim⟩
  have hmem_G' : ∀ {p : ℝ × ℝ × ℝ × ℝ} {c : ℝ},
      p ∈ segParamsSlice G c →
      (WithLp.toLp 2 (fun j : Fin 2 ↦
        match j with | 0 => c | 1 => (proj12 p) 0 + c * (proj12 p) 1)) ∈ G' := by
    intro p c hpc
    rw [mem_segParamsSlice_iff, mem_segParams_iff] at hpc
    have hwG : paramLineCurve p.1 p.2.1 p.2.2.1 c ∈ G :=
      hpc.1.2 (by rw [paramSeg_def]; exact ⟨c, hpc.2, rfl⟩)
    change xyMap (paramLineCurve p.1 p.2.1 p.2.2.1 c) ∈ G' at hwG
    convert hwG using 1
    ext j
    fin_cases j
    · change c = xyMap (paramLineCurve p.1 p.2.1 p.2.2.1 c) 0
      simp [xyMap]
    · change (proj12 p) 0 + c * (proj12 p) 1 = xyMap (paramLineCurve p.1 p.2.1 p.2.2.1 c) 1
      simp only [xyMap, Function.comp_apply, xyProj_apply_one, euclidCoords_apply_one,
        coordY_paramLineCurve, proj12]
      ring
  rcases hbranch with hL_pos | hR_pos
  · obtain ⟨B, hB_comp, hB_sub, hB_pos, hB_dim⟩ := hextract (c₀ - 1 / 4) hL_pos
    refine ⟨c₀ - 1 / 4, c₀, by linarith, B, hB_comp, hB_pos, hB_dim, fun c ⟨hc1, hc2⟩ q hqB ↦ ?_⟩
    obtain ⟨p, ⟨⟨hp0, hpm⟩, _⟩, rfl⟩ := hB_sub hqB
    rw [mem_segParamsSlice_iff] at hp0 hpm
    exact hmem_G' (mem_segParamsSlice_iff.mpr ⟨hp0.1, by linarith [hpm.2.1], by linarith [hp0.2.2]⟩)
  · obtain ⟨B, hB_comp, hB_sub, hB_pos, hB_dim⟩ := hextract (c₀ + 1 / 4) hR_pos
    refine ⟨c₀, c₀ + 1 / 4, by linarith, B, hB_comp, hB_pos, hB_dim, fun c ⟨hc1, hc2⟩ q hqB ↦ ?_⟩
    obtain ⟨p, ⟨⟨hp0, hpp⟩, _⟩, rfl⟩ := hB_sub hqB
    rw [mem_segParamsSlice_iff] at hp0 hpp
    exact hmem_G' (mem_segParamsSlice_iff.mpr ⟨hp0.1, by linarith [hp0.2.1], by linarith [hpp.2.2]⟩)

private lemma frostman_riesz_energy_lt_top {s β : ℝ} (hs0 : 0 < s) (hsβ : s < β)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB_comp : IsCompact B)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ₀]
    {C : ℝ≥0∞} (hFrost : MeasureTheory.IsFrostmanMeasure μ₀ β C ⊤) :
    ∫⁻ p in B, ∫⁻ q in B, edist p q ^ (-s) ∂μ₀ ∂μ₀ < ⊤ := by
  have hβ_pos : 0 < β := hs0.trans hsβ
  let D : ℝ := max (Metric.diam B) 1
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  have hdist_le_D : ∀ p ∈ B, ∀ q ∈ B, dist p q ≤ D := fun p hp q hq ↦
    (Metric.dist_le_diam_of_mem hB_comp.isBounded hp hq).trans (le_max_left _ _)
  let r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (β - s))
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hsβ))
  let K₀ : ℝ≥0∞ := C * ENNReal.ofReal (D ^ (β - s) * 2 ^ s)
  have hK₀_top : K₀ ≠ ⊤ := ENNReal.mul_ne_top hFrost.const_ne_top ENNReal.ofReal_ne_top
  let M_sum : ℝ≥0∞ := K₀ * (∑' k : ℕ, r ^ k)
  have hM_sum_top : M_sum < ⊤ := by
    dsimp [M_sum]
    rw [ENNReal.tsum_geometric]
    have h1r : 1 - r ≠ 0 := tsub_pos_iff_lt.mpr hr_lt1 |>.ne'
    exact ENNReal.mul_lt_top hK₀_top.lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h1r))
  have hinner_le : ∀ p ∈ B, (∫⁻ q in B, edist p q ^ (-s) ∂μ₀) ≤ M_sum := by
    intro p hpB
    have hp_null : μ₀ ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
      have hle := hFrost.measure_closedEBall_le p (r := 0) le_top
      rw [Metric.closedEBall_zero, ENNReal.zero_rpow_of_pos hβ_pos, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
      {q ∈ B | D * (2⁻¹ : ℝ) ^ (k + 1) < dist p q ∧ dist p q ≤ D * (2⁻¹ : ℝ) ^ k}
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
      have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) |
          D * (2⁻¹ : ℝ) ^ (k + 1) < dist p q} :=
        isOpen_lt continuous_const (continuous_const.dist continuous_id) |>.measurableSet
      have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) | dist p q ≤ D * (2⁻¹ : ℝ) ^ k} :=
        isClosed_le (continuous_const.dist continuous_id) continuous_const |>.measurableSet
      exact hB_comp.isClosed.measurableSet.inter (h1.inter h2)
    let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun k ↦
      (A k).indicator (fun _ ↦ ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s))
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
      measurable_const.indicator (hA_meas k)
    have hae_le : ∀ᵐ q ∂(μ₀.restrict B), edist p q ^ (-s) ≤ ∑' k : ℕ, g k q := by
      have hnot_p : ∀ᵐ q ∂(μ₀.restrict B), q ≠ p := by
        rw [ae_iff, Measure.restrict_apply' hB_comp.isClosed.measurableSet]
        have hsub : {q : EuclideanSpace ℝ (Fin 2) | ¬ q ≠ p} ∩ B ⊆ {p} := by
          intro q hq
          simp only [mem_inter_iff, mem_ofPred_eq, not_not] at hq
          exact mem_singleton_iff.mpr hq.1
        exact measure_mono_null hsub hp_null
      filter_upwards [ae_restrict_mem hB_comp.isClosed.measurableSet, hnot_p] with q hqB hqp
      have hd_pos : 0 < dist p q := dist_pos.mpr (Ne.symm hqp)
      have hd_le : dist p q ≤ D := hdist_le_D p hpB q hqB
      have hex_k : ∃ k : ℕ, D * (2⁻¹ : ℝ) ^ (k + 1) < dist p q := by
        have hlim : Tendsto (fun k : ℕ ↦ D * (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
          simpa [mul_zero] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
              (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul D
        exact (hlim.eventually (gt_mem_nhds hd_pos)).exists
      classical
      let k₀ : ℕ := Nat.find hex_k
      have hk₀_gt : D * (2⁻¹ : ℝ) ^ (k₀ + 1) < dist p q := Nat.find_spec hex_k
      have hk₀_le : dist p q ≤ D * (2⁻¹ : ℝ) ^ k₀ := by
        rcases eq_or_ne k₀ 0 with hk0 | hk0
        · rw [hk0, pow_zero, mul_one]
          exact hd_le
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hmin := Nat.find_min hex_k (by omega : m < k₀)
          rw [hm]
          exact not_lt.mp hmin
      have hq_Ak : q ∈ A k₀ := ⟨hqB, hk₀_gt, hk₀_le⟩
      have hterm : edist p q ^ (-s) ≤ g k₀ q := by
        dsimp [g]
        rw [Set.indicator_of_mem hq_Ak, edist_dist, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk₀_gt.le) hs0.le)
      exact hterm.trans (le_tsum (fun k ↦ g k q) k₀)
    calc ∫⁻ q in B, edist p q ^ (-s) ∂μ₀
        ≤ ∫⁻ q in B, (∑' k : ℕ, g k q) ∂μ₀ := lintegral_mono_ae hae_le
      _ ≤ ∫⁻ q, (∑' k : ℕ, g k q) ∂μ₀ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' k : ℕ, ∫⁻ q, g k q ∂μ₀ := lintegral_tsum fun k ↦ (hg_meas k).aemeasurable
      _ ≤ ∑' k : ℕ, K₀ * r ^ k := by
          refine tsum_le_tsum fun k ↦ ?_
          dsimp [g]
          rw [lintegral_indicator_const (hA_meas k)]
          have hsub_ball : A k ⊆ Metric.closedEBall p (ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ k)) := by
            intro q hq
            rw [Metric.mem_closedEBall, edist_comm, edist_dist]
            exact ENNReal.ofReal_le_ofReal hq.2.2
          have hμ_Ak : μ₀ (A k) ≤ C * ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ k) ^ β :=
            (measure_mono hsub_ball).trans (hFrost.measure_closedEBall_le p le_top)
          calc ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) * μ₀ (A k)
              ≤ ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
                  (C * ENNReal.ofReal (D * (2⁻¹ : ℝ) ^ k) ^ β) :=
                mul_le_mul_right hμ_Ak _
            _ = K₀ * r ^ k := by
                have hpos1 : 0 < D * (2⁻¹ : ℝ) ^ (k + 1) := by positivity
                have hpos0 : 0 < D * (2⁻¹ : ℝ) ^ k := by positivity
                have hpos_r : 0 ≤ (2⁻¹ : ℝ) ^ (β - s) := by positivity
                rw [ENNReal.ofReal_rpow_of_pos hpos1, ENNReal.ofReal_rpow_of_pos hpos0,
                  ← mul_assoc, mul_comm _ C, mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                dsimp [K₀, r]
                rw [← ENNReal.ofReal_pow hpos_r k, mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                rw [Real.mul_rpow hD_pos.le (by positivity),
                  Real.mul_rpow hD_pos.le (by positivity),
                  pow_succ, Real.mul_rpow (by positivity) (by norm_num),
                  ← Real.rpow_natCast (2⁻¹ : ℝ) k,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (β - s)) k,
                  ← Real.rpow_mul (by norm_num)]
                have h2s : ((2⁻¹ : ℝ) ^ (-s)) = (2 : ℝ) ^ s := by
                  rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
                rw [h2s]
                calc D ^ (-s) * ((2⁻¹ : ℝ) ^ ((k : ℝ) * -s) * 2 ^ s) *
                      (D ^ β * (2⁻¹ : ℝ) ^ ((k : ℝ) * β))
                    = (D ^ β * D ^ (-s)) * 2 ^ s *
                        ((2⁻¹ : ℝ) ^ ((k : ℝ) * β) * (2⁻¹ : ℝ) ^ ((k : ℝ) * -s)) := by ring
                  _ = D ^ (β - s) * 2 ^ s * (2⁻¹ : ℝ) ^ ((β - s) * (k : ℝ)) := by
                      rw [← Real.rpow_add hD_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹),
                        show β + -s = β - s by ring,
                        show (k : ℝ) * β + (k : ℝ) * -s = (β - s) * (k : ℝ) by ring]
      _ = M_sum := by dsimp [M_sum]; rw [ENNReal.tsum_mul_left]
  calc ∫⁻ p in B, ∫⁻ q in B, edist p q ^ (-s) ∂μ₀ ∂μ₀
      ≤ ∫⁻ _p in B, M_sum ∂μ₀ :=
        setLIntegral_mono' hB_comp.isClosed.measurableSet hinner_le
    _ = M_sum * μ₀ B := setLIntegral_const B M_sum
    _ < ⊤ := ENNReal.mul_lt_top hM_sum_top (measure_lt_top μ₀ B)

private lemma linear_proj_integral_edist_rpow_le {u v s : ℝ} (huv : u < v) (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ K₁ : ℝ≥0∞, K₁ ≠ ⊤ ∧ ∀ p q : EuclideanSpace ℝ (Fin 2),
      (∫⁻ c in Set.Icc u v,
        edist (p 0 + c * p 1) (q 0 + c * q 1) ^ (-s) ∂volume) ≤ K₁ * edist p q ^ (-s) := by
  let L : ℝ := v - u
  have hL_pos : 0 < L := sub_pos.mpr huv
  let M : ℝ := max (max |u| |v|) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let q_geom : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (1 - s))
  have hq_lt1 : q_geom < 1 := by
    dsimp [q_geom]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs1))
  let S_dyad : ℝ≥0∞ :=
    ENNReal.ofReal (2 * L ^ (1 - s) * 2 ^ s) * (∑' k : ℕ, q_geom ^ k)
  have hS_dyad_top : S_dyad ≠ ⊤ := by
    dsimp [S_dyad]
    rw [ENNReal.tsum_geometric]
    have h1q : 1 - q_geom ≠ 0 := (tsub_pos_iff_lt.mpr hq_lt1).ne'
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr h1q)
  let K₁ : ℝ≥0∞ :=
    ENNReal.ofReal L * ENNReal.ofReal (4 ^ s) +
      ENNReal.ofReal ((2 * M) ^ s) * (ENNReal.ofReal (L ^ (1 - s)) + S_dyad) + 1
  have hK₁_top : K₁ ≠ ⊤ := by
    dsimp [K₁]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ENNReal.one_ne_top⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hS_dyad_top⟩)
  have hK₁_ne0 : K₁ ≠ 0 := by dsimp [K₁]; simp
  refine ⟨K₁, hK₁_top, fun p q ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    rw [edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0), ENNReal.mul_top hK₁_ne0]
    exact le_top
  let da : ℝ := p 0 - q 0
  let db : ℝ := p 1 - q 1
  let R : ℝ := dist p q
  have hR_pos : 0 < R := dist_pos.mpr hpq
  have hR_sq : da ^ 2 + db ^ 2 = R ^ 2 := by
    dsimp [R, da, db]
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hlin_diff : ∀ c : ℝ,
      edist (p 0 + c * p 1) (q 0 + c * q 1) = ENNReal.ofReal |da + c * db| := fun c ↦ by
    rw [edist_dist, Real.dist_eq]
    congr 2
    dsimp [da, db]
    ring
  simp_rw [hlin_diff]
  by_cases hdb_small : |db| ≤ R / (2 * M)
  · have hda_ge : 3 / 4 * R ≤ |da| := by
      have hdb2 : db ^ 2 ≤ R ^ 2 / 4 := by
        have h1 : db ^ 2 ≤ (R / (2 * M)) ^ 2 := by
          rw [← sq_abs db]
          exact pow_le_pow_left₀ (abs_nonneg _) hdb_small 2
        refine h1.trans ?_
        rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hM2 : 1 ≤ M ^ 2 := by nlinarith
        nlinarith
      have hda2 : (3 / 4 * R) ^ 2 ≤ |da| ^ 2 := by
        rw [sq_abs]
        nlinarith [hR_sq]
      have hsqrt := Real.sqrt_le_sqrt hda2
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (abs_nonneg _)] at hsqrt
    have hlow : ∀ c ∈ Set.Icc u v, R / 4 ≤ |da + c * db| := fun c ⟨hcu, hcv⟩ ↦ by
      have hc_abs : |c| ≤ M := by
        have hm1 : |u| ≤ max |u| |v| := le_max_left _ _
        have hm2 : |v| ≤ max |u| |v| := le_max_right _ _
        have hm3 : max |u| |v| ≤ M := le_max_left _ _
        rw [abs_le] at hm1 hm2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hcdb : |c * db| ≤ R / 2 := by
        rw [abs_mul]
        have hm := mul_le_mul hc_abs hdb_small (abs_nonneg _) hM_pos.le
        have hsimp : M * (R / (2 * M)) = R / 2 := by field_simp [hM_pos.ne']
        linarith
      have htri := abs_sub_abs_le_abs_sub da (-(c * db))
      rw [abs_neg, sub_neg_eq_add] at htri
      linarith
    have hbound : ∀ c ∈ Set.Icc u v,
        ENNReal.ofReal |da + c * db| ^ (-s) ≤
          ENNReal.ofReal (4 ^ s) * edist p q ^ (-s) := fun c hc ↦ by
      have h1 : ENNReal.ofReal |da + c * db| ^ (-s) ≤ ENNReal.ofReal (R / 4) ^ (-s) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hlow c hc)) hs0.le)
      refine h1.trans_eq ?_
      rw [edist_dist, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < R / 4),
        ENNReal.ofReal_rpow_of_pos hR_pos, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by norm_num),
        show (4⁻¹ : ℝ) ^ (-s) = 4 ^ s by
          rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv],
        mul_comm]
    calc (∫⁻ c in Set.Icc u v, ENNReal.ofReal |da + c * db| ^ (-s) ∂volume)
        ≤ ∫⁻ _c in Set.Icc u v, ENNReal.ofReal (4 ^ s) * edist p q ^ (-s) ∂volume :=
          setLIntegral_mono' measurableSet_Icc hbound
      _ = ENNReal.ofReal (4 ^ s) * edist p q ^ (-s) * volume (Set.Icc u v) :=
          setLIntegral_const _ _
      _ = (ENNReal.ofReal L * ENNReal.ofReal (4 ^ s)) * edist p q ^ (-s) := by
          rw [Real.volume_Icc]
          dsimp [L]
          ring
      _ ≤ K₁ * edist p q ^ (-s) := by
          refine mul_le_mul_left ?_ _
          dsimp [K₁]
          exact le_self_add.trans le_self_add
  · push Not at hdb_small
    have hdb_pos : 0 < |db| := (div_pos hR_pos (by positivity)).trans hdb_small
    have hdb_ne : db ≠ 0 := abs_pos.mp hdb_pos
    let c₀ : ℝ := -da / db
    have hfactor : ∀ c : ℝ, |da + c * db| = |db| * |c - c₀| := fun c ↦ by
      have hring : da + c * db = db * (c - c₀) := by
        dsimp [c₀]
        field_simp [hdb_ne]
        ring
      rw [hring, abs_mul]
    simp_rw [hfactor]
    have hdb_rpow : ∀ c : ℝ,
        ENNReal.ofReal (|db| * |c - c₀|) ^ (-s) ≤
          ENNReal.ofReal ((2 * M) ^ s) * edist p q ^ (-s) *
            ENNReal.ofReal |c - c₀| ^ (-s) := fun c ↦ by
      by_cases hc : c = c₀
      · subst hc
        have hne1 : ENNReal.ofReal ((2 * M) ^ s) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hne2 : edist p q ^ (-s) ≠ 0 := by
          rw [edist_dist, ENNReal.ofReal_rpow_of_pos hR_pos]
          exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR_pos _)).ne'
        simp only [sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0),
          ENNReal.mul_top (mul_ne_zero hne1 hne2), le_rfl]
      · have hcc₀ : 0 < |c - c₀| := abs_sub_pos.mpr hc
        rw [ENNReal.ofReal_mul hdb_pos.le,
          ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hdb_pos).ne'
            (ENNReal.ofReal_pos.mpr hcc₀).ne' (-s)]
        refine mul_le_mul_left ?_ _
        have hle1 : ENNReal.ofReal |db| ^ (-s) ≤ ENNReal.ofReal (R / (2 * M)) ^ (-s) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdb_small.le) hs0.le)
        refine hle1.trans_eq ?_
        rw [edist_dist, ENNReal.ofReal_rpow_of_pos (div_pos hR_pos (by positivity)),
          ENNReal.ofReal_rpow_of_pos hR_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, Real.mul_rpow hR_pos.le (by positivity),
          Real.inv_rpow (by positivity), Real.rpow_neg (x := 2 * M) (by positivity),
          inv_inv, mul_comm]
    have h1d_bound : (∫⁻ c in Set.Icc u v, ENNReal.ofReal |c - c₀| ^ (-s) ∂volume) ≤
        ENNReal.ofReal (L ^ (1 - s)) + S_dyad := by
      let B_far : Set ℝ := {c ∈ Set.Icc u v | L ≤ |c - c₀|}
      let B_shell : ℕ → Set ℝ := fun k ↦
        {c : ℝ | L * (2⁻¹ : ℝ) ^ (k + 1) < |c - c₀| ∧ |c - c₀| ≤ L * (2⁻¹ : ℝ) ^ k}
      have hfar_meas : MeasurableSet B_far :=
        measurableSet_Icc.inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet
      have hshell_meas : ∀ k : ℕ, MeasurableSet (B_shell k) := fun k ↦
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet.inter
          (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
      let g₀ : ℝ → ℝ≥0∞ := B_far.indicator (fun _ ↦ ENNReal.ofReal L ^ (-s))
      let g_sh : ℕ → ℝ → ℝ≥0∞ := fun k ↦
        (B_shell k).indicator (fun _ ↦ ENNReal.ofReal (L * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s))
      have hae_cov : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
          ENNReal.ofReal |c - c₀| ^ (-s) ≤ g₀ c + ∑' k : ℕ, g_sh k c := by
        have hne_c0 : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)), c ≠ c₀ :=
          ae_restrict_of_ae (by simp [ae_iff])
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne_c0] with c hcI hcc₀
        rcases le_or_gt L |c - c₀| with hfar | hnear
        · have hmem : c ∈ B_far := ⟨hcI, hfar⟩
          have hle : ENNReal.ofReal |c - c₀| ^ (-s) ≤ g₀ c := by
            dsimp [g₀]
            rw [Set.indicator_of_mem hmem, ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr
              (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfar) hs0.le)
          exact hle.trans le_self_add
        · have hd_pos : 0 < |c - c₀| := abs_sub_pos.mpr hcc₀
          have hex_k : ∃ k : ℕ, L * (2⁻¹ : ℝ) ^ (k + 1) < |c - c₀| := by
            have hlim : Tendsto (fun k : ℕ ↦ L * (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
              simpa [mul_zero] using
                ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
                  (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul L
            exact (hlim.eventually (gt_mem_nhds hd_pos)).exists
          classical
          let k₀ : ℕ := Nat.find hex_k
          have hk₀_gt : L * (2⁻¹ : ℝ) ^ (k₀ + 1) < |c - c₀| := Nat.find_spec hex_k
          have hk₀_le : |c - c₀| ≤ L * (2⁻¹ : ℝ) ^ k₀ := by
            rcases eq_or_ne k₀ 0 with hk0 | hk0
            · rw [hk0, pow_zero, mul_one]
              exact hnear.le
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have hmin := Nat.find_min hex_k (by omega : m < k₀)
              rw [hm]
              exact not_lt.mp hmin
          have hmem : c ∈ B_shell k₀ := ⟨hk₀_gt, hk₀_le⟩
          have hle : ENNReal.ofReal |c - c₀| ^ (-s) ≤ g_sh k₀ c := by
            dsimp [g_sh]
            rw [Set.indicator_of_mem hmem, ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr
              (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk₀_gt.le) hs0.le)
          exact (hle.trans (le_tsum (fun k ↦ g_sh k c) k₀)).trans le_add_self
      have hint_g0 : (∫⁻ c, g₀ c ∂volume) ≤ ENNReal.ofReal (L ^ (1 - s)) := by
        dsimp [g₀]
        rw [lintegral_indicator_const hfar_meas]
        have hvol_le : volume B_far ≤ ENNReal.ofReal L := by
          have hfar_sub : B_far ⊆ Set.Icc u v := fun _ hc ↦ hc.1
          refine (measure_mono hfar_sub).trans_eq ?_
          rw [Real.volume_Icc]
        calc ENNReal.ofReal L ^ (-s) * volume B_far
            ≤ ENNReal.ofReal L ^ (-s) * ENNReal.ofReal L := mul_le_mul_right hvol_le _
          _ = ENNReal.ofReal (L ^ (1 - s)) := by
              rw [ENNReal.ofReal_rpow_of_pos hL_pos, ← ENNReal.ofReal_mul (by positivity),
                ← Real.rpow_add_one hL_pos.ne', show -s + 1 = 1 - s by ring]
      have hint_sh : (∑' k : ℕ, ∫⁻ c, g_sh k c ∂volume) ≤ S_dyad := by
        dsimp [S_dyad]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k ↦ ?_
        dsimp [g_sh]
        rw [lintegral_indicator_const (hshell_meas k)]
        have hsub_Icc : B_shell k ⊆
            Set.Icc (c₀ - L * (2⁻¹ : ℝ) ^ k) (c₀ + L * (2⁻¹ : ℝ) ^ k) := by
          intro c hc
          have habs := abs_le.mp hc.2
          exact ⟨by linarith, by linarith⟩
        have hvol_sh : volume (B_shell k) ≤ ENNReal.ofReal (2 * L * (2⁻¹ : ℝ) ^ k) := by
          refine (measure_mono hsub_Icc).trans_eq ?_
          rw [Real.volume_Icc]
          congr 1
          ring
        calc ENNReal.ofReal (L * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) * volume (B_shell k)
            ≤ ENNReal.ofReal (L * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
                ENNReal.ofReal (2 * L * (2⁻¹ : ℝ) ^ k) := mul_le_mul_right hvol_sh _
          _ = ENNReal.ofReal (2 * L ^ (1 - s) * 2 ^ s) * q_geom ^ k := by
              have hp1 : 0 < L * (2⁻¹ : ℝ) ^ (k + 1) := by positivity
              have hpq : 0 ≤ (2⁻¹ : ℝ) ^ (1 - s) := by positivity
              dsimp [q_geom]
              rw [ENNReal.ofReal_rpow_of_pos hp1, ← ENNReal.ofReal_pow hpq k,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.mul_rpow hL_pos.le (by positivity), pow_succ,
                Real.mul_rpow (by positivity) (by norm_num),
                ← Real.rpow_natCast (2⁻¹ : ℝ) k, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (1 - s)) k, ← Real.rpow_mul (by norm_num)]
              have h2s : ((2⁻¹ : ℝ) ^ (-s)) = (2 : ℝ) ^ s := by
                rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
              rw [h2s]
              calc L ^ (-s) * ((2⁻¹ : ℝ) ^ ((k : ℝ) * -s) * 2 ^ s) *
                    (2 * L * (2⁻¹ : ℝ) ^ (k : ℝ))
                  = 2 * (L ^ (-s) * L) * 2 ^ s *
                      ((2⁻¹ : ℝ) ^ ((k : ℝ) * -s) * (2⁻¹ : ℝ) ^ (k : ℝ)) := by ring
                _ = 2 * L ^ (1 - s) * 2 ^ s * (2⁻¹ : ℝ) ^ ((1 - s) * (k : ℝ)) := by
                    rw [← Real.rpow_add_one hL_pos.ne',
                      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹),
                      show -s + 1 = 1 - s by ring,
                      show (k : ℝ) * -s + (k : ℝ) = (1 - s) * (k : ℝ) by ring]
      calc (∫⁻ c in Set.Icc u v, ENNReal.ofReal |c - c₀| ^ (-s) ∂volume)
          ≤ ∫⁻ c in Set.Icc u v, (g₀ c + ∑' k : ℕ, g_sh k c) ∂volume :=
            lintegral_mono_ae hae_cov
        _ ≤ ∫⁻ c, (g₀ c + ∑' k : ℕ, g_sh k c) ∂volume :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = (∫⁻ c, g₀ c ∂volume) + ∫⁻ c, (∑' k : ℕ, g_sh k c) ∂volume :=
            lintegral_add_left (measurable_const.indicator hfar_meas) _
        _ = (∫⁻ c, g₀ c ∂volume) + ∑' k : ℕ, ∫⁻ c, g_sh k c ∂volume := by
            rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hshell_meas k)).aemeasurable]
        _ ≤ ENNReal.ofReal (L ^ (1 - s)) + S_dyad := add_le_add hint_g0 hint_sh
    calc (∫⁻ c in Set.Icc u v, ENNReal.ofReal (|db| * |c - c₀|) ^ (-s) ∂volume)
        ≤ ∫⁻ c in Set.Icc u v,
            (ENNReal.ofReal ((2 * M) ^ s) * edist p q ^ (-s)) *
              ENNReal.ofReal |c - c₀| ^ (-s) ∂volume :=
          lintegral_mono fun c ↦ hdb_rpow c
      _ = (ENNReal.ofReal ((2 * M) ^ s) * edist p q ^ (-s)) *
            ∫⁻ c in Set.Icc u v, ENNReal.ofReal |c - c₀| ^ (-s) ∂volume := by
          have hconst_top : ENNReal.ofReal ((2 * M) ^ s) * edist p q ^ (-s) ≠ ⊤ := by
            refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
            rw [edist_dist, ENNReal.ofReal_rpow_of_pos hR_pos]
            exact ENNReal.ofReal_ne_top
          exact lintegral_const_mul' _ _ hconst_top
      _ ≤ (ENNReal.ofReal ((2 * M) ^ s) * edist p q ^ (-s)) *
            (ENNReal.ofReal (L ^ (1 - s)) + S_dyad) :=
          mul_le_mul_right h1d_bound _
      _ = (ENNReal.ofReal ((2 * M) ^ s) * (ENNReal.ofReal (L ^ (1 - s)) + S_dyad)) *
            edist p q ^ (-s) := by ring
      _ ≤ K₁ * edist p q ^ (-s) := by
          refine mul_le_mul_left ?_ _
          dsimp [K₁]
          exact le_add_self.trans le_self_add

private lemma ae_linear_proj_dimH_ge {u v s : ℝ} (huv : u < v) (hs0 : 0 < s) (hs1 : s < 1)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB_comp : IsCompact B) (hB_dim : 1 ≤ dimH B) :
    ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
      ENNReal.ofReal s ≤
        dimH ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + c * p 1) '' B) := by
  let β : ℝ := (1 + s) / 2
  have hsβ : s < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hB_meas : MeasurableSet B := hB_comp.isClosed.measurableSet
  have hHβ_pos : 0 < μH[β] B := by
    let β_nn : ℝ≥0 := ⟨β, hβ_nn⟩
    have hlt : (β_nn : ℝ≥0∞) < dimH B := by
      have hlt1 : (β_nn : ℝ≥0∞) < 1 := by exact_mod_cast hβ1
      exact hlt1.trans_le hB_dim
    have htop : μH[(β_nn : ℝ)] B = ⊤ := hausdorffMeasure_of_lt_dimH hlt
    change 0 < μH[(β_nn : ℝ)] B
    rw [htop]
    exact ENNReal.zero_lt_top
  obtain ⟨μ, C, hfin_μ, _, hμB_pos, hFrost_μ⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_measurableSet hβ_nn hB_meas hHβ_pos
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := μ.restrict B
  have hfin_μ₀ : IsFiniteMeasure μ₀ := inferInstance
  have hFrost : MeasureTheory.IsFrostmanMeasure μ₀ β C ⊤ := hFrost_μ.restrict B
  have hE_p := frostman_riesz_energy_lt_top hs0 hsβ hB_comp hFrost
  obtain ⟨K₁, hK₁_top, h1d⟩ := linear_proj_integral_edist_rpow_le huv hs0 hs1
  let π : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun c p ↦ p 0 + c * p 1
  let Φ : ℝ → ℝ≥0∞ := fun c ↦
    ∫⁻ p, ∫⁻ q, edist (π c p) (π c q) ^ (-s) ∂μ₀ ∂μ₀
  have hker_meas : Measurable
      (fun x : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
        edist (π x.1.1 x.1.2) (π x.1.1 x.2) ^ (-s)) := by
    have h1 : Continuous (fun x : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
        π x.1.1 x.1.2) := by
      dsimp [π]
      fun_prop
    have h2 : Continuous (fun x : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
        π x.1.1 x.2) := by
      dsimp [π]
      fun_prop
    exact (ENNReal.continuous_rpow_const).measurable.comp (h1.measurable.edist h2.measurable)
  have hΦ1_meas : Measurable (fun y : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ∫⁻ q, edist (π y.1 y.2) (π y.1 q) ^ (-s) ∂μ₀) :=
    hker_meas.lintegral_prod_right'
  have hΦ_meas : Measurable Φ := hΦ1_meas.lintegral_prod_right'
  have hΦ_int : (∫⁻ c in Set.Icc u v, Φ c ∂volume) < ⊤ := by
    let μI : Measure ℝ := volume.restrict (Set.Icc u v)
    have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
    have hswap1 : ∫⁻ c, (∫⁻ p, ∫⁻ q, edist (π c p) (π c q) ^ (-s) ∂μ₀ ∂μ₀) ∂μI =
        ∫⁻ p, (∫⁻ c, ∫⁻ q, edist (π c p) (π c q) ^ (-s) ∂μ₀ ∂μI) ∂μ₀ :=
      lintegral_lintegral_swap hΦ1_meas.aemeasurable
    have hswap2 : ∀ p : EuclideanSpace ℝ (Fin 2),
        (∫⁻ c, ∫⁻ q, edist (π c p) (π c q) ^ (-s) ∂μ₀ ∂μI) =
          ∫⁻ q, ∫⁻ c, edist (π c p) (π c q) ^ (-s) ∂μI ∂μ₀ := fun p ↦ by
      have hp_meas : Measurable (Function.uncurry fun c q ↦ edist (π c p) (π c q) ^ (-s)) := by
        have hc1 : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦ π x.1 p) := by
          dsimp [π]; fun_prop
        have hc2 : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin 2) ↦ π x.1 x.2) := by
          dsimp [π]; fun_prop
        exact (ENNReal.continuous_rpow_const).measurable.comp
          (hc1.measurable.edist hc2.measurable)
      exact lintegral_lintegral_swap hp_meas.aemeasurable
    change (∫⁻ c, Φ c ∂μI) < ⊤
    dsimp [Φ]
    rw [hswap1]
    simp_rw [hswap2]
    have hμ₀_eq : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞,
        (∫⁻ x, f x ∂μ₀) = ∫⁻ x in B, f x ∂μ₀ := fun f ↦ by
      dsimp [μ₀]
      rw [Measure.restrict_restrict hB_meas, inter_self]
    calc ∫⁻ p, (∫⁻ q, ∫⁻ c, edist (π c p) (π c q) ^ (-s) ∂μI ∂μ₀) ∂μ₀
        ≤ ∫⁻ p, (∫⁻ q, K₁ * edist p q ^ (-s) ∂μ₀) ∂μ₀ :=
          lintegral_mono fun p ↦ lintegral_mono fun q ↦ h1d p q
      _ = K₁ * ∫⁻ p, ∫⁻ q, edist p q ^ (-s) ∂μ₀ ∂μ₀ := by
          simp_rw [lintegral_const_mul' K₁ _ hK₁_top]
      _ = K₁ * ∫⁻ p in B, ∫⁻ q in B, edist p q ^ (-s) ∂μ₀ ∂μ₀ := by
          congr 1
          rw [hμ₀_eq]
          refine lintegral_congr fun p ↦ hμ₀_eq _
      _ < ⊤ := ENNReal.mul_lt_top hK₁_top.lt_top hE_p
  have hae_lt : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)), Φ c < ⊤ :=
    ae_lt_top hΦ_meas hΦ_int.ne
  filter_upwards [hae_lt] with c hc_lt
  let Fc : Set ℝ := π c '' B
  have hπc_cont : Continuous (π c) := by dsimp [π]; fun_prop
  have hFc_meas : MeasurableSet Fc := (hB_comp.image hπc_cont).isClosed.measurableSet
  let νc : Measure ℝ := μ₀.map (π c)
  have hνc_pos : νc Fc ≠ 0 := by
    rw [Measure.map_apply hπc_cont.measurable hFc_meas]
    have hsub : B ⊆ π c ⁻¹' Fc := Set.subset_preimage_image (π c) B
    have hμ₀B : μ₀ B = μ B := by
      dsimp [μ₀]
      rw [Measure.restrict_apply_self]
    exact (hμB_pos.trans_le ((le_of_eq hμ₀B.symm).trans (measure_mono hsub))).ne'
  have hνc_top : νc Fc ≠ ⊤ := by
    have : IsFiniteMeasure νc := Measure.isFiniteMeasure_map μ₀ (π c)
    exact (measure_lt_top νc Fc).ne
  have hE_Fc : (∫⁻ x in Fc, ∫⁻ y in Fc, edist x y ^ (-s) ∂νc ∂νc) < ⊤ := by
    have hle1 : (∫⁻ x in Fc, ∫⁻ y in Fc, edist x y ^ (-s) ∂νc ∂νc) ≤
        ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂νc ∂νc := by
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      exact lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl
    have heq_map : (∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂νc ∂νc) = Φ c := by
      have hm_inner : ∀ x : ℝ, Measurable (fun y : ℝ ↦ edist x y ^ (-s)) := fun x ↦
        (ENNReal.continuous_rpow_const).measurable.comp
          (measurable_const.edist measurable_id)
      have hstep1 : ∀ x : ℝ, (∫⁻ y, edist x y ^ (-s) ∂νc) =
          ∫⁻ q, edist x (π c q) ^ (-s) ∂μ₀ := fun x ↦
        lintegral_map (hm_inner x) hπc_cont.measurable
      simp_rw [hstep1]
      have hm_outer : Measurable (fun x : ℝ ↦ ∫⁻ q, edist x (π c q) ^ (-s) ∂μ₀) := by
        have hp : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            edist z.1 (π c z.2) ^ (-s)) :=
          (ENNReal.continuous_rpow_const).measurable.comp
            (measurable_fst.edist (hπc_cont.measurable.comp measurable_snd))
        exact hp.lintegral_prod_right'
      exact lintegral_map hm_outer hπc_cont.measurable
    exact (hle1.trans_eq heq_map).trans_lt hc_lt
  exact MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs0.le hFc_meas hνc_pos
    hνc_top hE_Fc

/-- **Planar Euclidean Kakeya lower bound** (under standard Lean axioms): every Euclidean Kakeya
set `E' ⊆ EuclideanSpace ℝ (Fin 2)` has Hausdorff dimension at least `2`. -/
theorem two_le_dimH_of_isEuclideanKakeyaSet {E' : Set (EuclideanSpace ℝ (Fin 2))}
    (hE' : IsEuclideanKakeyaSet 2 E') :
    (2 : ℝ≥0∞) ≤ dimH E' := by
  obtain ⟨G', hEG', hG'_gdelta, hdim_eq⟩ := MeasureTheory.exists_isGδ_superset_dimH_eq E'
  rw [← hdim_eq]
  obtain ⟨u, v, huv, B, hB_comp, _, hB_dim, hB_slice⟩ :=
    exists_compact_planar_slice_interval (hE'.mono hEG') hG'_gdelta
  have hlip0 : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hlip1 : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hvol_pos : 0 < volume (Set.Icc u v) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hforall_s : ∀ s : ℝ≥0, 0 < s → (s : ℝ) < 1 → (s : ℝ≥0∞) + 1 ≤ dimH G' := by
    intro s hs0 hs1
    have hs_real_pos : (0 : ℝ) < s := hs0
    have hae := ae_linear_proj_dimH_ge huv hs_real_pos hs1 hB_comp hB_dim
    have hslice_ge : ∀ᵐ c ∂(volume.restrict (Set.Icc u v)),
        (s : ℝ≥0∞) ≤ dimH (G' ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' {c}) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with c hc hdim_c
      have hsub : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + c * p 1) '' B ⊆
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ''
            (G' ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' {c}) := by
        rintro _ ⟨p, hpB, rfl⟩
        refine ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => c | 1 => p 0 + c * p 1),
          ⟨hB_slice c hc p hpB, rfl⟩, rfl⟩
      calc (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ dimH ((fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + c * p 1) '' B) := hdim_c
        _ ≤ dimH ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ''
              (G' ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' {c})) := dimH_mono hsub
        _ ≤ dimH (G' ∩ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' {c}) :=
            hlip1.dimH_image_le _
    exact MeasureTheory.add_one_le_dimH_of_ae_slice_le (hlip0.lipschitzOnWith (s := G'))
      hvol_pos hs0 hslice_ge
  by_contra! hlt
  have htop : dimH G' ≠ ⊤ := (hlt.trans ENNReal.ofNat_lt_top).ne
  let d : ℝ≥0 := (dimH G').toNNReal
  have hd : (d : ℝ≥0∞) = dimH G' := ENNReal.coe_toNNReal htop
  have hd_lt2 : (d : ℝ) < 2 := by
    rw [← hd] at hlt
    exact_mod_cast hlt
  let s₀ : ℝ := max (1 / 2) ((d : ℝ) - 1 + (2 - (d : ℝ)) / 2)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs₀_lt1 : s₀ < 1 := max_lt (by norm_num) (by linarith)
  let s_nn : ℝ≥0 := ⟨s₀, hs₀_pos.le⟩
  have hle := hforall_s s_nn (NNReal.coe_pos.mp hs₀_pos) hs₀_lt1
  rw [← hd, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hle
  change s₀ + 1 ≤ (d : ℝ) at hle
  have hgt : (d : ℝ) - 1 < s₀ :=
    (by linarith : (d : ℝ) - 1 < (d : ℝ) - 1 + (2 - (d : ℝ)) / 2).trans_le (le_max_right _ _)
  linarith

/-- **Planar Euclidean Kakeya theorem** (Section 1, lines 293–294, proved under standard Lean
axioms): every Kakeya set `E' ⊆ EuclideanSpace ℝ (Fin 2)` has Hausdorff dimension equal to `2`. -/
theorem dimH_eq_two_of_isEuclideanKakeyaSet {E' : Set (EuclideanSpace ℝ (Fin 2))}
    (hE' : IsEuclideanKakeyaSet 2 E') :
    dimH E' = 2 := by
  refine le_antisymm ?_ (two_le_dimH_of_isEuclideanKakeyaSet hE')
  calc dimH E'
      ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := dimH_mono (subset_univ E')
    _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
        Real.dimH_univ_eq_finrank (E := EuclideanSpace ℝ (Fin 2))
    _ = 2 := by simp

end PlanarKakeyaProof

/-! ### 3. Section 1 Euclidean Hausdorff Dimension of Heisenberg Kakeya Sets -/

section HeisenbergEuclideanDim

/-- Section 1 remark (line 308): every Kakeya set `E ⊆ ℍ` has Euclidean Hausdorff dimension at
least `2` (`2 ≤ dimH (euclidCoords '' E)`). -/
theorem two_le_euclidDimH_of_isKakeyaSet
    {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} (hE : IsKakeyaSet E) :
    (2 : ℝ≥0∞) ≤ dimH (euclidCoords '' E) := by
  have hkakeya := isEuclideanKakeyaSet_xyProj_of_isKakeyaSet hE
  calc (2 : ℝ≥0∞)
      = dimH (xyProj '' (euclidCoords '' E)) :=
        (dimH_eq_two_of_isEuclideanKakeyaSet hkakeya).symm
    _ ≤ dimH (euclidCoords '' E) := lipschitzWith_one_xyProj.dimH_image_le _

/-- Sharpness of Euclidean Hausdorff dimension `2` for Kakeya sets in `ℍ` (Section 1, line 308):
the `{xoy}`-plane `xoyPlane` is a Kakeya set in `ℍ` with Euclidean Hausdorff dimension `2`. -/
theorem euclidDimH_xoyPlane :
    IsKakeyaSet xoyPlane ∧ dimH (euclidCoords '' xoyPlane) = 2 := by
  refine ⟨isKakeyaSet_xoyPlane,
    le_antisymm ?_ (two_le_euclidDimH_of_isKakeyaSet isKakeyaSet_xoyPlane)⟩
  let emb : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q ↦
    WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | 0 => q 0
      | 1 => q 1
      | 2 => 0)
  have hemb_iso : Isometry emb := by
    refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖emb q₁ - emb q₂‖ ^ 2 = ‖q₁ - q₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [emb, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (emb q₁ - emb q₂), norm_nonneg (q₁ - q₂)]
  have himg : euclidCoords '' xoyPlane = emb '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [mem_image, mem_xoyPlane_iff, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => coordX w | 1 => coordY w), ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hw.symm
    · rintro ⟨q, rfl⟩
      refine ⟨ofCoords (q 0) (q 1) 0, coordT_ofCoords _ _ _, ?_⟩
      ext i
      fin_cases i <;> simp [emb]
  rw [himg, hemb_iso.dimH_image, Real.dimH_univ_eq_finrank (E := EuclideanSpace ℝ (Fin 2))]
  simp

end HeisenbergEuclideanDim

end Papers.arxiv_2106_11937
