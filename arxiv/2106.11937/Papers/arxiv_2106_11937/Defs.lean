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

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# First Heisenberg Group Coordinates, Korányi Metric, and Kakeya Sets

This module establishes the coordinate, metric, Borel, and Kakeya-set foundations for
`arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets in the First Heisenberg Group*, by Jiayin
Liu):

1. **Symmetric-coordinate first Heisenberg group and Korányi metric**: embeds `(x, y, t) ∈ ℝ³`
   onto `TauCeti.HeisenbergGroup.WithKoranyiMetric` via `ofCoords` (with inverse coordinate
   projections `coordX`, `coordY`, `coordT`), proving exact agreement with the symmetric
   Heisenberg multiplication law `(x, y, t) * (x', y', t') = (x + x', y + y', t + t' +
   (x y' - x' y) / 2)`, the Korányi norm `((x² + y²)² + 16 t²)^(1/4)`, the left-invariant Korányi
   metric `d_ℍ`, the Borel measurable structure, 1-Lipschitz regularity of `coordX` and of
   vertical projection along the `{yot}`-plane, and the isometric group isomorphism with the
   `n = 1` CR Heisenberg group `CRHeisenberg 1`.
2. **Kakeya sets in `ℍ^n` and `ℍ`**: defines origin-centered horizontal unit line segments
   `IsOriginUnitSegment` on `CRHeisenberg n` and `IsOriginHorizUnitSegment` on
   `TauCeti.HeisenbergGroup.WithKoranyiMetric`, proves their isometric characterizations as
   origin-symmetric isometric copies of `(0, 1)`, defines the Kakeya predicates `IsKakeyaSetN` and
   `IsKakeyaSet`, and establishes their equivalence for `n = 1` via `crHeisenbergOneIsometryEquiv`.

## Main declarations

- `Papers.arxiv_2106_11937.ofCoords`, `Papers.arxiv_2106_11937.coordX`,
  `Papers.arxiv_2106_11937.coordY`, `Papers.arxiv_2106_11937.coordT`,
  `Papers.arxiv_2106_11937.ofCoords_mul`, `Papers.arxiv_2106_11937.inv_ofCoords`,
  `Papers.arxiv_2106_11937.dist_ofCoords`, `Papers.arxiv_2106_11937.coordsHomeomorph`,
  `Papers.arxiv_2106_11937.lipschitzWith_one_coordX`,
  `Papers.arxiv_2106_11937.crHeisenbergOneMulEquiv`,
  `Papers.arxiv_2106_11937.crHeisenbergOneIsometryEquiv`.
- `Papers.arxiv_2106_11937.IsOriginUnitSegment`,
  `Papers.arxiv_2106_11937.isOriginUnitSegment_iff_isometryOn`,
  `Papers.arxiv_2106_11937.IsKakeyaSetN`,
  `Papers.arxiv_2106_11937.IsOriginHorizUnitSegment`,
  `Papers.arxiv_2106_11937.isOriginHorizUnitSegment_iff_isometryOn`,
  `Papers.arxiv_2106_11937.IsKakeyaSet`,
  `Papers.arxiv_2106_11937.isKakeyaSet_iff_crHeisenbergOne`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`):
  - Definition 1.1: `IsOriginUnitSegment`, `isOriginUnitSegment_iff_isometryOn`,
    `IsKakeyaSetN`, `IsOriginHorizUnitSegment`, `isOriginHorizUnitSegment_iff_isometryOn`,
    `IsKakeyaSet`, `isKakeyaSet_iff_crHeisenbergOne`.
  - Section 2, Eq. (2.1) and Eq. (2.2): `ofCoords`, `coordX`, `coordY`, `coordT`,
    `ofCoords_mul`, `inv_ofCoords`, `dist_ofCoords`, `coordsHomeomorph`,
    `crHeisenbergOneMulEquiv`, `crHeisenbergOneIsometryEquiv`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 Claim I).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2106_11937

/-! ### 1. Symmetric-Coordinate First Heisenberg Group and Korányi Metric -/

section HeisenbergCoordinates

/-- Embeds symmetric Heisenberg coordinates `(x, y, t) ∈ ℝ³` into
`TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
noncomputable def ofCoords (x y t : ℝ) : TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  TauCeti.HeisenbergGroup.toKoranyi (TauCeti.Nil.toHeisenberg (Heisenberg.symmToNil (x, y, t)))

/-- Definitional unfolding of `ofCoords`. -/
theorem ofCoords_def (x y t : ℝ) :
    ofCoords x y t =
      TauCeti.HeisenbergGroup.toKoranyi
        (TauCeti.Nil.toHeisenberg (Heisenberg.symmToNil (x, y, t))) := by rfl

/-- First horizontal coordinate `x` of `w : TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
noncomputable def coordX (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) : ℝ :=
  (Heisenberg.symmToNil.symm
    (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).1

/-- Definitional unfolding of `coordX`. -/
theorem coordX_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordX w =
      (Heisenberg.symmToNil.symm
        (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).1 := by rfl

/-- Second horizontal coordinate `y` of `w : TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
noncomputable def coordY (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) : ℝ :=
  (Heisenberg.symmToNil.symm
    (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).2.1

/-- Definitional unfolding of `coordY`. -/
theorem coordY_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordY w =
      (Heisenberg.symmToNil.symm
        (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).2.1 := by rfl

/-- Symmetric vertical coordinate `t` of `w : TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
noncomputable def coordT (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) : ℝ :=
  (Heisenberg.symmToNil.symm
    (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).2.2

/-- Definitional unfolding of `coordT`. -/
theorem coordT_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordT w =
      (Heisenberg.symmToNil.symm
        (TauCeti.Nil.toHeisenberg.symm (TauCeti.HeisenbergGroup.ofKoranyi w))).2.2 := by rfl

@[simp, grind =]
theorem coordX_ofCoords (x y t : ℝ) : coordX (ofCoords x y t) = x := by
  simp [coordX_def, ofCoords_def]

@[simp, grind =]
theorem coordY_ofCoords (x y t : ℝ) : coordY (ofCoords x y t) = y := by
  simp [coordY_def, ofCoords_def]

@[simp, grind =]
theorem coordT_ofCoords (x y t : ℝ) : coordT (ofCoords x y t) = t := by
  simp [coordT_def, ofCoords_def]

@[simp, grind =]
theorem ofCoords_coords (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    ofCoords (coordX w) (coordY w) (coordT w) = w := by
  simp [ofCoords_def, coordX_def, coordY_def, coordT_def]

/-- Extensionality for points of `TauCeti.HeisenbergGroup.WithKoranyiMetric` by `(x, y, t)`
coordinates. -/
@[ext]
theorem heis_ext {w₁ w₂ : TauCeti.HeisenbergGroup.WithKoranyiMetric}
    (hx : coordX w₁ = coordX w₂) (hy : coordY w₁ = coordY w₂) (ht : coordT w₁ = coordT w₂) :
    w₁ = w₂ := by
  rw [← ofCoords_coords w₁, ← ofCoords_coords w₂, hx, hy, ht]

private lemma nil_toHeisenberg_symm_x (h : TauCeti.HeisenbergGroup ℝ) :
    (TauCeti.Nil.toHeisenberg.symm h).x = h.x := by
  rw [← TauCeti.Nil.x_toHeisenberg, MulEquiv.apply_symm_apply]

private lemma nil_toHeisenberg_symm_y (h : TauCeti.HeisenbergGroup ℝ) :
    (TauCeti.Nil.toHeisenberg.symm h).y = h.y := by
  rw [← TauCeti.Nil.y_toHeisenberg, MulEquiv.apply_symm_apply]

private lemma nil_toHeisenberg_symm_z (h : TauCeti.HeisenbergGroup ℝ) :
    (TauCeti.Nil.toHeisenberg.symm h).z = h.z := by
  rw [← TauCeti.Nil.z_toHeisenberg, MulEquiv.apply_symm_apply]

@[simp]
theorem ofCoords_zero : ofCoords 0 0 0 = 1 := by
  rw [ofCoords_def, show (0, 0, (0 : ℝ)) = (0 : ℝ × ℝ × ℝ) from rfl,
    Heisenberg.symmToNil_zero, map_one]
  rfl

@[simp]
theorem coordX_one : coordX 1 = 0 := by
  rw [← ofCoords_zero, coordX_ofCoords]

@[simp]
theorem coordY_one : coordY 1 = 0 := by
  rw [← ofCoords_zero, coordY_ofCoords]

@[simp]
theorem coordT_one : coordT 1 = 0 := by
  rw [← ofCoords_zero, coordT_ofCoords]

/-- Heisenberg group multiplication law in symmetric `(x, y, t)` coordinates:
`(x, y, t) * (x', y', t') = (x + x', y + y', t + t' + (x * y' - x' * y) / 2)`. -/
theorem ofCoords_mul (x y t x' y' t' : ℝ) :
    ofCoords x y t * ofCoords x' y' t' =
      ofCoords (x + x') (y + y') (t + t' + (x * y' - x' * y) / 2) := by
  simp only [ofCoords_def, ← TauCeti.HeisenbergGroup.toKoranyi_mul, ← map_mul,
    ← Heisenberg.symmToNil_symmMul, Heisenberg.symmMul_def]

@[simp]
theorem coordX_mul (w w' : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordX (w * w') = coordX w + coordX w' := by
  conv_lhs => rw [← ofCoords_coords w, ← ofCoords_coords w', ofCoords_mul, coordX_ofCoords]

@[simp]
theorem coordY_mul (w w' : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordY (w * w') = coordY w + coordY w' := by
  conv_lhs => rw [← ofCoords_coords w, ← ofCoords_coords w', ofCoords_mul, coordY_ofCoords]

@[simp]
theorem coordT_mul (w w' : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordT (w * w') =
      coordT w + coordT w' + (coordX w * coordY w' - coordX w' * coordY w) / 2 := by
  conv_lhs => rw [← ofCoords_coords w, ← ofCoords_coords w', ofCoords_mul, coordT_ofCoords]

/-- Group inversion in symmetric `(x, y, t)` coordinates: `(x, y, t)⁻¹ = (-x, -y, -t)`. -/
theorem inv_ofCoords (x y t : ℝ) :
    (ofCoords x y t)⁻¹ = ofCoords (-x) (-y) (-t) := by
  simp only [ofCoords_def, ← TauCeti.HeisenbergGroup.toKoranyi_inv, ← map_inv,
    ← Heisenberg.symmToNil_symmInv, Heisenberg.symmInv_def]

/-- Exact Korányi–Cygan norm of `ofCoords x y t`: `((x ^ 2 + y ^ 2) ^ 2 + 16 * t ^ 2) ^ (1 / 4)`.
-/
theorem koranyiNorm_ofCoords (x y t : ℝ) :
    TauCeti.HeisenbergGroup.koranyiNorm (TauCeti.HeisenbergGroup.ofKoranyi (ofCoords x y t)) =
      ((x ^ 2 + y ^ 2) ^ 2 + 16 * t ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [ofCoords_def, TauCeti.HeisenbergGroup.ofKoranyi_toKoranyi,
    ← Heisenberg.koranyiNormSymm_eq_koranyiNorm, Heisenberg.koranyiNormSymm_def]

/-- Exact left-invariant Korányi metric `d_ℍ(w, w') = ‖(w')⁻¹ * w‖_ℍ` in `(x, y, t)` coordinates.
-/
theorem dist_ofCoords (x y t x' y' t' : ℝ) :
    dist (ofCoords x y t) (ofCoords x' y' t') =
      (((x - x') ^ 2 + (y - y') ^ 2) ^ 2 +
        16 * (t - t' - (x' * y - x * y') / 2) ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [dist_comm, TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def,
    ← TauCeti.HeisenbergGroup.ofKoranyi_inv, ← TauCeti.HeisenbergGroup.ofKoranyi_mul,
    inv_ofCoords, ofCoords_mul, koranyiNorm_ofCoords]
  congr 2 <;> ring

/-- Coordinate homeomorphism `(ℝ × ℝ × ℝ) ≃ₜ TauCeti.HeisenbergGroup.WithKoranyiMetric` sending
`(x, y, t)` to `ofCoords x y t`. -/
noncomputable def coordsHomeomorph :
    (ℝ × ℝ × ℝ) ≃ₜ TauCeti.HeisenbergGroup.WithKoranyiMetric where
  toFun p := ofCoords p.1 p.2.1 p.2.2
  invFun w := (coordX w, coordY w, coordT w)
  left_inv p := by ext <;> simp
  right_inv w := ofCoords_coords w
  continuous_toFun := by
    have hcomp : (fun p : ℝ × ℝ × ℝ ↦ ofCoords p.1 p.2.1 p.2.2) =
        TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm ∘
          fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2) := by
      funext p
      apply TauCeti.HeisenbergGroup.ofKoranyi.injective
      ext <;> simp [ofCoords_def, TauCeti.Nil.x_toHeisenberg, TauCeti.Nil.y_toHeisenberg,
        TauCeti.Nil.z_toHeisenberg]
    rw [hcomp]
    exact TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm.continuous.comp
      (by fun_prop)
  continuous_invFun := by
    have hcomp : (fun w : TauCeti.HeisenbergGroup.WithKoranyiMetric ↦
        (coordX w, coordY w, coordT w)) =
        (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)) ∘
          TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd := by
      funext w
      ext <;> simp [coordX_def, coordY_def, coordT_def,
        nil_toHeisenberg_symm_x, nil_toHeisenberg_symm_y, nil_toHeisenberg_symm_z]
    rw [hcomp]
    exact (by fun_prop :
        Continuous fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)).comp
      TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.continuous

@[simp, grind =]
theorem coordsHomeomorph_apply (p : ℝ × ℝ × ℝ) :
    coordsHomeomorph p = ofCoords p.1 p.2.1 p.2.2 := by rfl

@[simp, grind =]
theorem coordsHomeomorph_symm_apply (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    coordsHomeomorph.symm w = (coordX w, coordY w, coordT w) := by rfl

/-- Scoped Borel measurable space structure on `TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
noncomputable scoped instance instMeasurableSpaceWithKoranyiMetric :
    MeasurableSpace TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  borel TauCeti.HeisenbergGroup.WithKoranyiMetric

/-- Scoped `BorelSpace` instance on `TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
scoped instance instBorelSpaceWithKoranyiMetric :
    BorelSpace TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ⟨rfl⟩

/-- Scoped second-countable topology instance on `TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
scoped instance instSecondCountableTopologyWithKoranyiMetric :
    SecondCountableTopology TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  coordsHomeomorph.symm.secondCountableTopology

/-- Continuity of `coordX`. -/
theorem continuous_coordX : Continuous coordX :=
  continuous_fst.comp coordsHomeomorph.symm.continuous

/-- Continuity of `coordY`. -/
theorem continuous_coordY : Continuous coordY :=
  continuous_fst.comp (continuous_snd.comp coordsHomeomorph.symm.continuous)

/-- Continuity of `coordT`. -/
theorem continuous_coordT : Continuous coordT :=
  continuous_snd.comp (continuous_snd.comp coordsHomeomorph.symm.continuous)

/-- Horizontal Euclidean displacement squared is bounded by Korányi distance squared. -/
theorem sq_sub_coordX_add_sq_sub_coordY_le_dist_sq
    (w w' : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    (coordX w - coordX w') ^ 2 + (coordY w - coordY w') ^ 2 ≤ dist w w' ^ 2 := by
  conv_rhs => rw [← ofCoords_coords w, ← ofCoords_coords w', dist_ofCoords]
  set A : ℝ := (coordX w - coordX w') ^ 2 + (coordY w - coordY w') ^ 2
  set B : ℝ := 16 * (coordT w - coordT w' - (coordX w' * coordY w - coordX w * coordY w') / 2) ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hle : A ^ 2 ≤ A ^ 2 + B := le_add_of_nonneg_right hB
  have hrpow : (A ^ 2) ^ ((1 : ℝ) / 4) ≤ (A ^ 2 + B) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (sq_nonneg A) hle (by positivity)
  have hsq : ((A ^ 2) ^ ((1 : ℝ) / 4)) ^ 2 ≤ ((A ^ 2 + B) ^ ((1 : ℝ) / 4)) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg A) _) hrpow 2
  have hA_eq : ((A ^ 2) ^ ((1 : ℝ) / 4)) ^ 2 = A := by
    rw [show A ^ 2 = A ^ (2 : ℕ) by ring, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hA]
    norm_num
  linarith

/-- The first coordinate projection `coordX : WithKoranyiMetric → ℝ` is `1`-Lipschitz. -/
theorem lipschitzWith_one_coordX : LipschitzWith 1 coordX := by
  refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsq : (coordX w - coordX w') ^ 2 ≤ dist w w' ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (sq_sub_coordX_add_sq_sub_coordY_le_dist_sq w w')
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq dist_nonneg] at habs

/-- Group isomorphism `CRHeisenberg 1 ≃* TauCeti.HeisenbergGroup.WithKoranyiMetric` matching the
`n = 1` CR Heisenberg group with the symmetric-coordinate first Heisenberg group. -/
noncomputable def crHeisenbergOneMulEquiv :
    CRHeisenberg 1 ≃* TauCeti.HeisenbergGroup.WithKoranyiMetric where
  toFun p := ofCoords (p.horiz 0).re (-(p.horiz 0).im) (p.vert / 4)
  invFun w := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟨coordX w, -coordY w⟩), 4 * coordT w⟩
  left_inv p := by
    ext i
    · fin_cases i
      apply Complex.ext <;> simp
    · simp; ring
  right_inv w := by
    apply heis_ext <;> simp
  map_mul' p q := by
    apply heis_ext
    · simp [CRHeisenberg.mul_horiz]
    · simp only [ofCoords_mul, coordY_ofCoords, CRHeisenberg.mul_horiz, PiLp.add_apply,
        Complex.add_im]
      ring
    · rw [CRHeisenberg.mul_vert_eq_sum, Fin.sum_univ_one]
      simp only [ofCoords_mul, coordT_ofCoords]
      ring

@[simp, grind =]
theorem crHeisenbergOneMulEquiv_apply (p : CRHeisenberg 1) :
    crHeisenbergOneMulEquiv p =
      ofCoords (p.horiz 0).re (-(p.horiz 0).im) (p.vert / 4) := by rfl

@[simp, grind =]
theorem crHeisenbergOneMulEquiv_symm_apply
    (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    crHeisenbergOneMulEquiv.symm w =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟨coordX w, -coordY w⟩), 4 * coordT w⟩ := by rfl

/-- Isometric equivalence `CRHeisenberg 1 ≃ᵢ TauCeti.HeisenbergGroup.WithKoranyiMetric` with
respect to their Korányi metrics. -/
noncomputable def crHeisenbergOneIsometryEquiv :
    CRHeisenberg 1 ≃ᵢ TauCeti.HeisenbergGroup.WithKoranyiMetric where
  toEquiv := crHeisenbergOneMulEquiv.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (crHeisenbergOneMulEquiv p) (crHeisenbergOneMulEquiv q) = dist p q
    rw [CRHeisenberg.dist_def, CRHeisenberg.koranyiNorm_eq_rpow,
      TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def,
      ← TauCeti.HeisenbergGroup.ofKoranyi_inv, ← TauCeti.HeisenbergGroup.ofKoranyi_mul,
      ← crHeisenbergOneMulEquiv.map_inv, ← crHeisenbergOneMulEquiv.map_mul]
    set u : CRHeisenberg 1 := p⁻¹ * q
    simp only [crHeisenbergOneMulEquiv_apply, koranyiNorm_ofCoords]
    have h0 : ‖u.horiz 0‖ ^ 2 = (u.horiz 0).re ^ 2 + (u.horiz 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hnorm : ‖u.horiz‖ ^ 4 = ((u.horiz 0).re ^ 2 + (-(u.horiz 0).im) ^ 2) ^ 2 := by
      have hsq : ‖u.horiz‖ ^ 4 = (‖u.horiz‖ ^ 2) ^ 2 := by ring
      rw [hsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, h0]
      ring
    rw [hnorm]
    congr 2
    ring

@[simp, grind =]
theorem crHeisenbergOneIsometryEquiv_apply (p : CRHeisenberg 1) :
    crHeisenbergOneIsometryEquiv p =
      ofCoords (p.horiz 0).re (-(p.horiz 0).im) (p.vert / 4) := by rfl

@[simp, grind =]
theorem crHeisenbergOneIsometryEquiv_symm_apply
    (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    crHeisenbergOneIsometryEquiv.symm w =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟨coordX w, -coordY w⟩), 4 * coordT w⟩ := by rfl

end HeisenbergCoordinates

/-! ### 2. Kakeya Sets in `ℍ^n` and `ℍ` -/

section KakeyaDefinitions

/-- Embeds a horizontal vector `v ∈ ℝ^{2n}` into the horizontal hyperplane
`ℝ^{2n} × {0} ⊂ CRHeisenberg n`. -/
noncomputable def horizEmbedN (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) : CRHeisenberg n :=
  (CRHeisenberg.coords n).symm (Fin.snoc (WithLp.ofLp v) 0)

/-- Definitional unfolding of `horizEmbedN`. -/
theorem horizEmbedN_def (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    horizEmbedN n v = (CRHeisenberg.coords n).symm (Fin.snoc (WithLp.ofLp v) 0) := by rfl

@[simp, grind =]
theorem horizEmbedN_vert (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    (horizEmbedN n v).vert = 0 := by
  rw [horizEmbedN_def, CRHeisenberg.coords_symm_vert, CRHeisenberg.coordIdxEquiv_inr,
    Fin.snoc_last]

/-- A subset `I ⊆ CRHeisenberg n` is a **unit line segment in `ℝ^{2n} × {0}` centered at the
origin** if `I = {horizEmbedN n (τ • u) | τ ∈ (-1/2, 1/2)}` for some unit vector
`u ∈ EuclideanSpace ℝ (Fin (2 * n))`. -/
def IsOriginUnitSegment (n : ℕ) (I : Set (CRHeisenberg n)) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin (2 * n)), ‖u‖ = 1 ∧
    I = (fun τ : ℝ ↦ horizEmbedN n (τ • u)) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)

/-- Definitional unfolding of `IsOriginUnitSegment`. -/
theorem isOriginUnitSegment_def (n : ℕ) (I : Set (CRHeisenberg n)) :
    IsOriginUnitSegment n I =
      (∃ u : EuclideanSpace ℝ (Fin (2 * n)), ‖u‖ = 1 ∧
        I = (fun τ : ℝ ↦ horizEmbedN n (τ • u)) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by rfl

@[simp, grind =]
theorem isOriginUnitSegment_iff {n : ℕ} {I : Set (CRHeisenberg n)} :
    IsOriginUnitSegment n I ↔
      ∃ u : EuclideanSpace ℝ (Fin (2 * n)), ‖u‖ = 1 ∧
        I = (fun τ : ℝ ↦ horizEmbedN n (τ • u)) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by rfl

private lemma isometryOn_segment_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E}
    (hg : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1, dist (g s₁) (g s₂) = dist s₁ s₂) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = g (1 / 2) + (s - 1 / 2) • u := by
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set u : E := (2 : ℝ) • (g (3 / 4) - g (1 / 4))
  have hu_norm : ‖u‖ = 1 := by
    have hd : dist (g (3 / 4)) (g (1 / 4)) = dist (3 / 4 : ℝ) (1 / 4) := hg _ h34 _ h14
    rw [dist_eq_norm, Real.dist_eq] at hd
    rw [norm_smul, Real.norm_ofNat, hd]
    norm_num
  have hcol : ∀ a b c : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      c ∈ Set.Ioo (0 : ℝ) 1 → a < b → b < c →
      (c - b) • (g b - g a) = (b - a) • (g c - g b) := by
    intro a b c ha hb hc hab hbc
    have hd_ab : ‖g b - g a‖ = b - a := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)] using hg b hb a ha
    have hd_bc : ‖g c - g b‖ = c - b := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr hbc)] using hg c hc b hb
    have hd_ac : ‖g c - g a‖ = c - a := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_pos (sub_pos.mpr (hab.trans hbc))] using
        hg c hc a ha
    set x : E := g c - g b
    set y : E := g b - g a
    have hsum : x + y = g c - g a := sub_add_sub_cancel (g c) (g b) (g a)
    have hnorm_eq : ‖x + y‖ = ‖x‖ + ‖y‖ := by rw [hsum, hd_ac, hd_bc, hd_ab]; ring
    have hsq : ‖x + y‖ ^ 2 = (‖x‖ + ‖y‖) ^ 2 := by rw [hnorm_eq]
    rw [norm_add_sq_real, add_sq] at hsq
    have hinner : inner ℝ x y = ‖x‖ * ‖y‖ := by linarith
    have hdiff_sq : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg y),
        Real.norm_of_nonneg (norm_nonneg x), real_inner_smul_left, real_inner_smul_right, hinner]
      ring
    have hzero : ‖y‖ • x - ‖x‖ • y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    have hrel : ‖y‖ • x = ‖x‖ • y := sub_eq_zero.mp hzero
    simpa [x, y, hd_ab, hd_bc] using hrel.symm
  have h12_mid : g (1 / 2) = g (1 / 4) + (1 / 4 : ℝ) • u := by
    have h := hcol (1 / 4) (1 / 2) (3 / 4) h14 h12 h34 (by norm_num) (by norm_num)
    have h2 : (3 / 4 - 1 / 2 : ℝ) = 1 / 4 := by norm_num
    have h3 : (1 / 2 - 1 / 4 : ℝ) = 1 / 4 := by norm_num
    rw [h2, h3] at h
    have hsub : g (1 / 2) - g (1 / 4) = g (3 / 4) - g (1 / 2) := by
      have hinv := congrArg ((1 / 4 : ℝ)⁻¹ • ·) h
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, one_smul] at hinv
    have hdbl : (2 : ℝ) • (g (1 / 2) - g (1 / 4)) = g (3 / 4) - g (1 / 4) := by
      rw [two_smul]
      nth_rw 2 [hsub]
      abel
    have hhalf_u : g (3 / 4) - g (1 / 4) = (1 / 2 : ℝ) • u := by
      dsimp [u]; rw [smul_smul]; norm_num
    calc g (1 / 2)
        = g (1 / 4) + (g (1 / 2) - g (1 / 4)) := (add_sub_cancel _ _).symm
      _ = g (1 / 4) + (1 / 2 : ℝ) • ((2 : ℝ) • (g (1 / 2) - g (1 / 4))) := by
            rw [smul_smul]; norm_num
      _ = g (1 / 4) + (1 / 2 : ℝ) • (g (3 / 4) - g (1 / 4)) := by rw [hdbl]
      _ = g (1 / 4) + (1 / 4 : ℝ) • u := by rw [hhalf_u, smul_smul]; norm_num
  refine ⟨u, hu_norm, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s (1 / 2) with hslt | rfl | hsgt
  · have h := hcol s (1 / 2) (3 / 4) hs h12 h34 hslt (by norm_num)
    have h34_eq : g (3 / 4) - g (1 / 2) = (1 / 4 : ℝ) • u := by
      have hsub : g (1 / 2) - g (1 / 4) = (1 / 4 : ℝ) • u := sub_eq_of_eq_add' h12_mid
      have h2 : g (3 / 4) - g (1 / 4) = (1 / 2 : ℝ) • u := by
        dsimp [u]; rw [smul_smul]; norm_num
      calc g (3 / 4) - g (1 / 2) = (g (3 / 4) - g (1 / 4)) - (g (1 / 2) - g (1 / 4)) := by abel
        _ = (1 / 2 : ℝ) • u - (1 / 4 : ℝ) • u := by rw [h2, hsub]
        _ = (1 / 4 : ℝ) • u := by rw [← sub_smul]; norm_num
    rw [h34_eq, smul_smul] at h
    have hinv := congrArg ((1 / 4 : ℝ)⁻¹ • ·) h
    have h4 : (1 / 4 : ℝ)⁻¹ * (3 / 4 - 1 / 2) = 1 := by norm_num
    rw [smul_smul, h4, one_smul, smul_smul] at hinv
    have hcoeff : (1 / 4 : ℝ)⁻¹ * ((1 / 2 - s) * (1 / 4)) = -(s - 1 / 2) := by ring
    rw [hcoeff, neg_smul] at hinv
    have hsub : g s - g (1 / 2) = (s - 1 / 2) • u := by
      rw [← neg_sub (g (1 / 2)) (g s), hinv, neg_neg]
    exact eq_add_of_sub_eq' hsub
  · simp
  · have h := hcol (1 / 4) (1 / 2) s h14 h12 hs (by norm_num) hsgt
    have h12_sub : g (1 / 2) - g (1 / 4) = (1 / 4 : ℝ) • u := sub_eq_of_eq_add' h12_mid
    rw [h12_sub, smul_smul] at h
    have hinv := congrArg ((1 / 4 : ℝ)⁻¹ • ·) h.symm
    have h4 : (1 / 4 : ℝ)⁻¹ * (1 / 2 - 1 / 4) = 1 := by norm_num
    rw [smul_smul, h4, one_smul, smul_smul] at hinv
    have hcoeff : (1 / 4 : ℝ)⁻¹ * ((s - 1 / 2) * (1 / 4)) = s - 1 / 2 := by ring
    rw [hcoeff] at hinv
    exact eq_add_of_sub_eq' hinv

/-- Characterization of `IsOriginUnitSegment n I` as the image under `horizEmbedN n` of an
origin-symmetric Euclidean isometric copy of `(0, 1)` in `ℝ^{2n}`. -/
theorem isOriginUnitSegment_iff_isometryOn {n : ℕ} {I : Set (CRHeisenberg n)} :
    IsOriginUnitSegment n I ↔
      ∃ g : ℝ → EuclideanSpace ℝ (Fin (2 * n)),
        (∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1, dist (g s₁) (g s₂) = dist s₁ s₂) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, g (1 - s) = -g s) ∧
        I = (fun s : ℝ ↦ horizEmbedN n (g s)) '' Set.Ioo 0 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun s : ℝ ↦ (s - 1 / 2) • u, ?_, fun s _ ↦ ?_, ?_⟩
    · intro s₁ _ s₂ _
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]
      congr 1
      ring
    · dsimp only
      rw [show 1 - s - 1 / 2 = -(s - 1 / 2) by ring, neg_smul]
    · ext w
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
        refine ⟨τ + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        congr 2; ring
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        exact ⟨s - 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨g, hg, hsym, rfl⟩
    obtain ⟨u, hu, haff⟩ := isometryOn_segment_affine hg
    have hg_half : g (1 / 2) = 0 := by
      have h := hsym (1 / 2) ⟨by norm_num, by norm_num⟩
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12] at h
      have hsum : g (1 / 2) + g (1 / 2) = 0 := by
        nth_rw 2 [h]
        exact add_neg_cancel _
      have hhalf := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦ (1 / 2 : ℝ) • x) hsum
      have hone : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rwa [← two_smul ℝ (g (1 / 2)), smul_smul, hone, one_smul, smul_zero] at hhalf
    refine ⟨u, hu, ?_⟩
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s - 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hs_eq : g s = g (1 / 2) + (s - 1 / 2) • u := haff s hs
      rw [hs_eq, hg_half, zero_add]
    · rintro ⟨τ, hτ, rfl⟩
      have hs : τ + 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      refine ⟨τ + 1 / 2, hs, ?_⟩
      have hs_eq : g (τ + 1 / 2) = g (1 / 2) + (τ + 1 / 2 - 1 / 2) • u := haff (τ + 1 / 2) hs
      rw [hs_eq, hg_half, zero_add]
      congr 2; ring

/-- A subset `E ⊆ CRHeisenberg n` is a **Kakeya set** in `ℍ^n` if for every unit line segment
`I ⊆ ℝ^{2n} × {0}` centered at the origin, there exists `q ∈ ℍ^n` such that `q * I ⊆ E`. -/
def IsKakeyaSetN (n : ℕ) (E : Set (CRHeisenberg n)) : Prop :=
  ∀ I : Set (CRHeisenberg n), IsOriginUnitSegment n I →
    ∃ q : CRHeisenberg n, (fun w ↦ q * w) '' I ⊆ E

/-- Definitional unfolding of `IsKakeyaSetN`. -/
theorem isKakeyaSetN_def (n : ℕ) (E : Set (CRHeisenberg n)) :
    IsKakeyaSetN n E =
      (∀ I : Set (CRHeisenberg n), IsOriginUnitSegment n I →
        ∃ q : CRHeisenberg n, (fun w ↦ q * w) '' I ⊆ E) := by rfl

@[simp, grind =]
theorem isKakeyaSetN_iff {n : ℕ} {E : Set (CRHeisenberg n)} :
    IsKakeyaSetN n E ↔
      ∀ I : Set (CRHeisenberg n), IsOriginUnitSegment n I →
        ∃ q : CRHeisenberg n, (fun w ↦ q * w) '' I ⊆ E := by rfl

/-- An origin-centered horizontal unit line segment in `TauCeti.HeisenbergGroup.WithKoranyiMetric`
(`{ofCoords (τ * u 0) (τ * u 1) 0 | τ ∈ (-1/2, 1/2)}` for `u ∈ EuclideanSpace ℝ (Fin 2)` with
`‖u‖ = 1`). -/
def IsOriginHorizUnitSegment (I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
    I = (fun τ : ℝ ↦ ofCoords (τ * u 0) (τ * u 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)

/-- Definitional unfolding of `IsOriginHorizUnitSegment`. -/
theorem isOriginHorizUnitSegment_def (I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    IsOriginHorizUnitSegment I =
      (∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
        I = (fun τ : ℝ ↦ ofCoords (τ * u 0) (τ * u 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  rfl

@[simp, grind =]
theorem isOriginHorizUnitSegment_iff {I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} :
    IsOriginHorizUnitSegment I ↔
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧
        I = (fun τ : ℝ ↦ ofCoords (τ * u 0) (τ * u 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  rfl

/-- Characterization of `IsOriginHorizUnitSegment I` as the horizontal embedding into `ℝ² × {0}`
of an origin-symmetric Euclidean isometric copy of `(0, 1)` in `ℝ²`. -/
theorem isOriginHorizUnitSegment_iff_isometryOn
    {I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} :
    IsOriginHorizUnitSegment I ↔
      ∃ g : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1, dist (g s₁) (g s₂) = dist s₁ s₂) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, g (1 - s) = -g s) ∧
        I = (fun s : ℝ ↦ ofCoords (g s 0) (g s 1) 0) '' Set.Ioo 0 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun s : ℝ ↦ (s - 1 / 2) • u, ?_, fun s _ ↦ ?_, ?_⟩
    · intro s₁ _ s₂ _
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]
      congr 1
      ring
    · dsimp only
      rw [show 1 - s - 1 / 2 = -(s - 1 / 2) by ring, neg_smul]
    · ext w
      simp only [mem_image, mem_Ioo, PiLp.smul_apply, smul_eq_mul]
      constructor
      · rintro ⟨τ, ⟨h1, h2⟩, rfl⟩
        refine ⟨τ + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        congr 1 <;> ring
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        exact ⟨s - 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨g, hg, hsym, rfl⟩
    obtain ⟨u, hu, haff⟩ := isometryOn_segment_affine hg
    have hg_half : g (1 / 2) = 0 := by
      have h := hsym (1 / 2) ⟨by norm_num, by norm_num⟩
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12] at h
      have hsum : g (1 / 2) + g (1 / 2) = 0 := by
        nth_rw 2 [h]
        exact add_neg_cancel _
      have hhalf := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) hsum
      have hone : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rwa [← two_smul ℝ (g (1 / 2)), smul_smul, hone, one_smul, smul_zero] at hhalf
    refine ⟨u, hu, ?_⟩
    ext w
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s - 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have hs_eq : g s = g (1 / 2) + (s - 1 / 2) • u := haff s hs
      rw [hs_eq, hg_half, zero_add]
      rfl
    · rintro ⟨τ, hτ, rfl⟩
      have hs : τ + 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      refine ⟨τ + 1 / 2, hs, ?_⟩
      have hs_eq : g (τ + 1 / 2) = g (1 / 2) + (τ + 1 / 2 - 1 / 2) • u := haff (τ + 1 / 2) hs
      rw [hs_eq, hg_half, zero_add]
      simp only [PiLp.smul_apply, smul_eq_mul]
      congr 1 <;> ring

/-- A subset `E ⊆ TauCeti.HeisenbergGroup.WithKoranyiMetric` is a **Kakeya set** in `ℍ` if for
every origin-centered horizontal unit line segment `I`, there exists `q ∈ ℍ` with `q * I ⊆ E`. -/
def IsKakeyaSet (E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) : Prop :=
  ∀ I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric, IsOriginHorizUnitSegment I →
    ∃ q : TauCeti.HeisenbergGroup.WithKoranyiMetric, (fun w ↦ q * w) '' I ⊆ E

/-- Definitional unfolding of `IsKakeyaSet`. -/
theorem isKakeyaSet_def (E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    IsKakeyaSet E =
      (∀ I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric, IsOriginHorizUnitSegment I →
        ∃ q : TauCeti.HeisenbergGroup.WithKoranyiMetric, (fun w ↦ q * w) '' I ⊆ E) := by rfl

@[simp, grind =]
theorem isKakeyaSet_iff {E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric} :
    IsKakeyaSet E ↔
      ∀ I : Set TauCeti.HeisenbergGroup.WithKoranyiMetric, IsOriginHorizUnitSegment I →
        ∃ q : TauCeti.HeisenbergGroup.WithKoranyiMetric, (fun w ↦ q * w) '' I ⊆ E := by rfl

/-- Monotonicity of `IsKakeyaSet` under set inclusion. -/
theorem IsKakeyaSet.mono {E F : Set TauCeti.HeisenbergGroup.WithKoranyiMetric}
    (hE : IsKakeyaSet E) (hEF : E ⊆ F) : IsKakeyaSet F := fun I hI ↦ by
  obtain ⟨q, hq⟩ := hE I hI
  exact ⟨q, hq.trans hEF⟩

private noncomputable def planeConjEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * 1)) where
  toFun u := WithLp.toLp 2 (fun i : Fin (2 * 1) ↦
    if i.1 = 0 then u 0 else -u 1)
  invFun v := WithLp.toLp 2 (fun j : Fin 2 ↦
    if j.1 = 0 then v ⟨0, by omega⟩ else -(v ⟨1, by omega⟩))
  map_add' u₁ u₂ := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' r u := by
    ext i; fin_cases i <;> simp
  left_inv u := by
    ext j; fin_cases j <;> simp
  right_inv v := by
    ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq_abs]

private lemma crHeisenbergOneIsometryEquiv_horizEmbedN (v : EuclideanSpace ℝ (Fin 2)) :
    crHeisenbergOneIsometryEquiv (horizEmbedN 1 (planeConjEquiv v)) =
      ofCoords (v 0) (v 1) 0 := by
  have hi0 : CRHeisenberg.coordIdxEquiv 1 (Sum.inl (Sum.inl 0)) = ⟨0, by omega⟩ := by
    decide
  have hi1 : CRHeisenberg.coordIdxEquiv 1 (Sum.inl (Sum.inr 0)) = ⟨1, by omega⟩ := by
    decide
  have hi2 : CRHeisenberg.coordIdxEquiv 1 (Sum.inr ()) = ⟨2, by omega⟩ := by
    decide
  rw [crHeisenbergOneIsometryEquiv_apply, horizEmbedN_def]
  have hre : (((CRHeisenberg.coords 1).symm
      (Fin.snoc (WithLp.ofLp (planeConjEquiv v)) 0)).horiz 0).re = v 0 := by
    rw [CRHeisenberg.coords_symm_horiz, hi0]
    simp [Fin.snoc, planeConjEquiv]
  have him : (((CRHeisenberg.coords 1).symm
      (Fin.snoc (WithLp.ofLp (planeConjEquiv v)) 0)).horiz 0).im = -v 1 := by
    rw [CRHeisenberg.coords_symm_horiz, hi1]
    simp [Fin.snoc, planeConjEquiv]
  have hv : ((CRHeisenberg.coords 1).symm
      (Fin.snoc (WithLp.ofLp (planeConjEquiv v)) 0)).vert = 0 := by
    rw [CRHeisenberg.coords_symm_vert, hi2]
    simp [Fin.snoc]
  rw [hre, him, neg_neg, hv, zero_div]

/-- `IsKakeyaSet E` on `TauCeti.HeisenbergGroup.WithKoranyiMetric` is equivalent to
`IsKakeyaSetN 1` on `CRHeisenberg 1` under the canonical isometry `crHeisenbergOneIsometryEquiv`. -/
theorem isKakeyaSet_iff_crHeisenbergOne (E : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    IsKakeyaSet E ↔ IsKakeyaSetN 1 (crHeisenbergOneIsometryEquiv ⁻¹' E) := by
  constructor
  · intro hE I hI
    obtain ⟨v, hv, hI_eq⟩ := hI
    rw [hI_eq]
    let u : EuclideanSpace ℝ (Fin 2) := planeConjEquiv.symm v
    have hu : ‖u‖ = 1 := by simpa [u] using hv
    have hI_img : crHeisenbergOneIsometryEquiv ''
        ((fun τ : ℝ ↦ horizEmbedN 1 (τ • v)) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) =
        (fun τ : ℝ ↦ ofCoords (τ * u 0) (τ * u 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
        refine ⟨τ, hτ, ?_⟩
        have htv : τ • v = planeConjEquiv (τ • u) := by
          rw [map_smul]; simp [u]
        rw [htv, crHeisenbergOneIsometryEquiv_horizEmbedN]
        rfl
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨horizEmbedN 1 (τ • v), ⟨τ, hτ, rfl⟩, ?_⟩
        have htv : τ • v = planeConjEquiv (τ • u) := by
          rw [map_smul]; simp [u]
        rw [htv, crHeisenbergOneIsometryEquiv_horizEmbedN]
        rfl
    obtain ⟨q, hq⟩ := hE
      ((fun τ : ℝ ↦ ofCoords (τ * u 0) (τ * u 1) 0) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
      ⟨u, hu, rfl⟩
    refine ⟨crHeisenbergOneIsometryEquiv.symm q, ?_⟩
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    rw [mem_preimage]
    have hmul : crHeisenbergOneIsometryEquiv
        (crHeisenbergOneIsometryEquiv.symm q * horizEmbedN 1 (τ • v)) =
        q * crHeisenbergOneIsometryEquiv (horizEmbedN 1 (τ • v)) := by
      change crHeisenbergOneMulEquiv (crHeisenbergOneMulEquiv.symm q * horizEmbedN 1 (τ • v)) =
        q * crHeisenbergOneMulEquiv (horizEmbedN 1 (τ • v))
      rw [map_mul, MulEquiv.apply_symm_apply]
    rw [hmul]
    apply hq
    refine ⟨crHeisenbergOneIsometryEquiv (horizEmbedN 1 (τ • v)), ?_, rfl⟩
    rw [← hI_img]
    exact ⟨horizEmbedN 1 (τ • v), ⟨τ, hτ, rfl⟩, rfl⟩
  · intro hE I hI
    obtain ⟨u, hu, hI_eq⟩ := hI
    rw [hI_eq]
    let v : EuclideanSpace ℝ (Fin 2) := planeConjEquiv u
    have hv : ‖v‖ = 1 := by simpa [v] using hu
    obtain ⟨q, hq⟩ := hE
      ((fun τ : ℝ ↦ horizEmbedN 1 (τ • v)) '' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
      ⟨v, hv, rfl⟩
    refine ⟨crHeisenbergOneIsometryEquiv q, ?_⟩
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    dsimp only
    have hpt : ofCoords (τ * u 0) (τ * u 1) 0 =
        crHeisenbergOneIsometryEquiv (horizEmbedN 1 (τ • v)) := by
      have htv : τ • v = planeConjEquiv (τ • u) := by simp [v, map_smul]
      rw [htv, crHeisenbergOneIsometryEquiv_horizEmbedN]
      rfl
    rw [hpt]
    have hmul : crHeisenbergOneIsometryEquiv q *
        crHeisenbergOneIsometryEquiv (horizEmbedN 1 (τ • v)) =
        crHeisenbergOneIsometryEquiv (q * horizEmbedN 1 (τ • v)) := by
      change crHeisenbergOneMulEquiv q * crHeisenbergOneMulEquiv (horizEmbedN 1 (τ • v)) =
        crHeisenbergOneMulEquiv (q * horizEmbedN 1 (τ • v))
      rw [map_mul]
    rw [hmul]
    exact hq ⟨horizEmbedN 1 (τ • v), ⟨τ, hτ, rfl⟩, rfl⟩

end KakeyaDefinitions

end Papers.arxiv_2106_11937
