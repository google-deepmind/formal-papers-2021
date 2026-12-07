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
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2106_11937.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ambient Korányi Dimension, `{xoy}`-Plane Sharpness Witness, and Non-Lipschitz Projection

This module establishes the unconditional sharpness and metric geometry results from Sections 1
and 2 of `arXiv:2106.11937v2` (*On the Dimension of Kakeya Sets in the First Heisenberg Group*, by
Jiayin Liu) under standard Lean axioms:

1. **Ambient Korányi Hausdorff dimension `4`**: proves `dimH_univ_crHeisenbergOne` and
   `dimH_univ_heis1` (`dimH (Set.univ : Set WithKoranyiMetric) = 4`) via Ahlfors `4`-regularity of
   `CRHeisenberg 1` and the Korányi isometric equivalence `crHeisenbergOneIsometryEquiv`.
2. **`{xoy}`-plane sharpness witness (`Theorem 1.2`, sharpness)**: defines
   `xoyPlane = {w | coordT w = 0}`, proves `isKakeyaSet_xoyPlane` (`xoyPlane` is a Kakeya set in
   `ℍ`), proves `three_le_dimH_xoyPlane` via `2`-Hölder slice estimates and the Eilenberg–Harrold
   coarea slice bound, and proves `dimH_xoyPlane_le_three` via polar-slope decomposition and
   anisotropic `N × N²` coverings, concluding `dimH_xoyPlane` (`dimH xoyPlane = 3`).
3. **Failure of Korányi Lipschitz continuity for orthogonal projection to `{xoy}`-plane**: defines
   `xoyPlaneProj w = ofCoords (coordX w) (coordY w) 0` and proves
   `not_lipschitzWith_xoyPlaneProj_koranyi` (`∀ K, ¬ LipschitzWith K xoyPlaneProj`), formalizing
   the Section 1 observation that orthogonal projection onto the `{xoy}`-plane fails to be
   Lipschitz with respect to the Korányi metric `d_ℍ`.

## Main declarations

- `Papers.arxiv_2106_11937.dimH_univ_crHeisenbergOne`,
  `Papers.arxiv_2106_11937.dimH_univ_heis1`.
- `Papers.arxiv_2106_11937.xoyPlane`, `Papers.arxiv_2106_11937.mem_xoyPlane_iff`,
  `Papers.arxiv_2106_11937.isKakeyaSet_xoyPlane`,
  `Papers.arxiv_2106_11937.three_le_dimH_xoyPlane`,
  `Papers.arxiv_2106_11937.dimH_xoyPlane_le_three`,
  `Papers.arxiv_2106_11937.dimH_xoyPlane`.
- `Papers.arxiv_2106_11937.xoyPlaneProj`,
  `Papers.arxiv_2106_11937.not_lipschitzWith_xoyPlaneProj_koranyi`.

## Source correspondence

- `Jiayinkakeya.tex` (`arXiv:2106.11937v2`):
  - Abstract & Theorem 1.2 (sharpness): `xoyPlane`, `isKakeyaSet_xoyPlane`,
    `dimH_xoyPlane`.
  - Section 1 (line 308, Korányi dimension of `{xoy}`-plane & failure of Korányi Lipschitz
    projection): `dimH_xoyPlane`, `not_lipschitzWith_xoyPlaneProj_koranyi`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_11937

/-! ### 1. Ambient Korányi Hausdorff Dimension `4` -/

section AmbientDimension

/-- The first CR Heisenberg group `CRHeisenberg 1` has Korányi Hausdorff dimension `4`. -/
theorem dimH_univ_crHeisenbergOne : dimH (Set.univ : Set (CRHeisenberg 1)) = 4 := by
  have hdist : dist (1 : CRHeisenberg 1) (crHeisenbergOneIsometryEquiv.symm (ofCoords 1 0 0)) =
      1 := by
    rw [← crHeisenbergOneIsometryEquiv.dist_eq, crHeisenbergOneIsometryEquiv.apply_symm_apply]
    have hone : crHeisenbergOneIsometryEquiv 1 = ofCoords 0 0 0 := by
      rw [crHeisenbergOneIsometryEquiv_apply, CRHeisenberg.one_horiz, CRHeisenberg.one_vert]
      simp
    rw [hone, dist_ofCoords]
    norm_num
  have hdiam_pos : 0 < ediam (Set.univ : Set (CRHeisenberg 1)) := by
    have hed : edist (1 : CRHeisenberg 1) (crHeisenbergOneIsometryEquiv.symm (ofCoords 1 0 0)) =
        1 := by
      rw [edist_dist, hdist, ENNReal.ofReal_one]
    exact (zero_lt_one.trans_eq hed.symm).trans_le
      (edist_le_ediam_of_mem (mem_univ _) (mem_univ _))
  have hdim := MeasureTheory.IsAhlforsRegular.dimH_univ_eq
    (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) (Q := (CRHeisenberg.homogDim 1 : ℝ))
    (by positivity) (Or.inl hdiam_pos)
  rw [hdim, CRHeisenberg.homogDim_def]
  norm_num

/-- The first Heisenberg group `TauCeti.HeisenbergGroup.WithKoranyiMetric` equipped with the
Korányi metric has Hausdorff dimension `4`. -/
theorem dimH_univ_heis1 :
    dimH (Set.univ : Set TauCeti.HeisenbergGroup.WithKoranyiMetric) = 4 := by
  rw [← crHeisenbergOneIsometryEquiv.dimH_univ, dimH_univ_crHeisenbergOne]

end AmbientDimension

/-! ### 2. The `{xoy}`-Plane Is a Kakeya Set of Korányi Hausdorff Dimension `3` -/

section XoyPlaneSharpness

/-- The horizontal `{xoy}`-plane `{w ∈ ℍ | coordT w = 0}` in the first Heisenberg group. -/
def xoyPlane : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  {w | coordT w = 0}

/-- Definitional unfolding of `xoyPlane`. -/
theorem xoyPlane_def :
    xoyPlane = {w : TauCeti.HeisenbergGroup.WithKoranyiMetric | coordT w = 0} := by rfl

@[simp, grind =]
theorem mem_xoyPlane_iff {w : TauCeti.HeisenbergGroup.WithKoranyiMetric} :
    w ∈ xoyPlane ↔ coordT w = 0 := by rfl

/-- `xoyPlane` is a closed subset of `TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
theorem isClosed_xoyPlane : IsClosed xoyPlane :=
  isClosed_singleton.preimage continuous_coordT

/-- The `{xoy}`-plane is a Kakeya set in the first Heisenberg group `ℍ`. -/
theorem isKakeyaSet_xoyPlane : IsKakeyaSet xoyPlane := by
  rw [isKakeyaSet_iff]
  intro I hI
  rw [isOriginHorizUnitSegment_iff] at hI
  obtain ⟨u, _, rfl⟩ := hI
  refine ⟨1, ?_⟩
  rintro _ ⟨_, ⟨τ, _, rfl⟩, rfl⟩
  simp [one_mul]

private lemma dimH_Icc_zero_one_real : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [← segment_eq_Icc (zero_le_one' ℝ)]
  exact Real.dimH_segment zero_ne_one

private lemma two_le_dimH_xoyPlane_slice {c : ℝ} (hc : 0 < c) :
    (2 : ℝ≥0∞) ≤ dimH (xoyPlane ∩ coordX ⁻¹' {c}) := by
  let S : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
    (fun y : ℝ ↦ ofCoords c y 0) '' Set.Icc (0 : ℝ) 1
  have hS_sub : S ⊆ xoyPlane ∩ coordX ⁻¹' {c} := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨by simp, by simp⟩
  let C : ℝ≥0 := ⟨1 / (2 * c), by positivity⟩
  have hholder : HolderOnWith C 2 coordY S := by
    rintro _ ⟨y₁, _, rfl⟩ _ ⟨y₂, _, rfl⟩
    dsimp only
    have hdist4 : 4 * c ^ 2 * (y₁ - y₂) ^ 2 ≤
        dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 4 := by
      rw [dist_ofCoords]
      have hinside : 0 ≤ ((c - c) ^ 2 + (y₁ - y₂) ^ 2) ^ 2 +
          16 * (0 - 0 - (c * y₁ - c * y₂) / 2) ^ 2 := by positivity
      have hpow4 : ((((c - c) ^ 2 + (y₁ - y₂) ^ 2) ^ 2 +
          16 * (0 - 0 - (c * y₁ - c * y₂) / 2) ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 =
          ((c - c) ^ 2 + (y₁ - y₂) ^ 2) ^ 2 +
            16 * (0 - 0 - (c * y₁ - c * y₂) / 2) ^ 2 := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hinside]
        norm_num
      rw [hpow4]
      have hring : ((c - c) ^ 2 + (y₁ - y₂) ^ 2) ^ 2 +
          16 * (0 - 0 - (c * y₁ - c * y₂) / 2) ^ 2 =
          ((y₁ - y₂) ^ 2) ^ 2 + 4 * c ^ 2 * (y₁ - y₂) ^ 2 := by ring
      rw [hring]
      linarith [sq_nonneg ((y₁ - y₂) ^ 2)]
    have hsq_le : (2 * c * |y₁ - y₂|) ^ 2 ≤
        (dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 2) ^ 2 := by
      have h1 : (2 * c * |y₁ - y₂|) ^ 2 = 4 * c ^ 2 * (y₁ - y₂) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      have h2 : (dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 2) ^ 2 =
          dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 4 := by ring
      rw [h1, h2]
      exact hdist4
    have hlin : 2 * c * |y₁ - y₂| ≤ dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 2 := by
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (sq_nonneg _)] at hsqrt
    have hdiv : |y₁ - y₂| ≤ (1 / (2 * c)) * dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    rw [edist_dist, coordY_ofCoords, coordY_ofCoords, Real.dist_eq]
    calc ENNReal.ofReal |y₁ - y₂|
        ≤ ENNReal.ofReal ((C : ℝ) * dist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ 2) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = (C : ℝ≥0∞) * edist (ofCoords c y₁ 0) (ofCoords c y₂ 0) ^ ((2 : ℝ≥0) : ℝ) := by
          rw [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_pow dist_nonneg 2, NNReal.coe_ofNat, ENNReal.rpow_ofNat]
  have himg : coordY '' S = Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [S, mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simpa using ht
    · intro hy
      exact ⟨ofCoords c y 0, ⟨y, hy, rfl⟩, coordY_ofCoords c y 0⟩
  have hdim_le := hholder.dimH_image_le (by norm_num : (0 : ℝ≥0) < 2)
  rw [himg, dimH_Icc_zero_one_real, ENNReal.coe_ofNat] at hdim_le
  have h2_S : (2 : ℝ≥0∞) ≤ dimH S := by
    have hm := mul_le_mul_right hdim_le (2 : ℝ≥0∞)
    rwa [mul_one, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at hm
  exact h2_S.trans (dimH_mono hS_sub)

/-- Lower bound `3 ≤ dimH xoyPlane` in the Korányi metric. -/
theorem three_le_dimH_xoyPlane : (3 : ℝ≥0∞) ≤ dimH xoyPlane := by
  have hvol : (0 : ℝ≥0∞) < volume (Set.Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]
    norm_num
  have hslice : ∀ᵐ c ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      ((2 : ℝ≥0) : ℝ≥0∞) ≤ dimH (xoyPlane ∩ coordX ⁻¹' {c}) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
    exact two_le_dimH_xoyPlane_slice (zero_lt_one.trans_le hc.1)
  have h := MeasureTheory.add_one_le_dimH_of_ae_slice_le
    (lipschitzWith_one_coordX.lipschitzOnWith (s := xoyPlane)) hvol
    (by norm_num : (0 : ℝ≥0) < 2) hslice
  have h3 : ((2 : ℝ≥0) : ℝ≥0∞) + 1 = 3 := by norm_num
  rwa [h3] at h

private noncomputable def swapXY (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ofCoords (coordY w) (coordX w) (-coordT w)

private lemma isometry_swapXY : Isometry swapXY := by
  refine Isometry.of_dist_eq fun w w' ↦ ?_
  dsimp [swapXY]
  conv_rhs => rw [← ofCoords_coords w, ← ofCoords_coords w']
  rw [dist_ofCoords, dist_ofCoords]
  congr 2 <;> ring

private lemma exists_fin_subinterval {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∃ i : Fin N,
      t ∈ Set.Icc (a + (b - a) * (i : ℝ) / N) (a + (b - a) * ((i : ℝ) + 1) / N) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨⟨0, hN⟩, ?_⟩
    rcases ht with ⟨h1, h2⟩
    have hta : t = a := le_antisymm h2 h1
    subst hta
    simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlen_pos : 0 < b - a := sub_pos.mpr hlt
  by_cases htb : t = b
  · subst htb
    refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hdiv : ((N - 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr hle
      have hmul : (t - a) * (((N - 1 : ℕ) : ℝ) / N) ≤ t - a :=
        mul_le_of_le_one_right hlen_pos.le hdiv
      linarith [mul_div_assoc (t - a) ((N - 1 : ℕ) : ℝ) (N : ℝ)]
    · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
      rw [hcast, mul_div_cancel_right₀ _ hN_pos.ne']
      linarith
  · have ht_lt_b : t < b := lt_of_le_of_ne ht.2 htb
    let q : ℝ := (t - a) * N / (b - a)
    have hq_nn : 0 ≤ q := by dsimp [q]; have := ht.1; positivity
    have hq_lt : q < N := by
      dsimp [q]
      rw [div_lt_iff₀ hlen_pos]
      nlinarith
    let k : ℕ := ⌊q⌋₊
    have hk_lt : k < N := (Nat.floor_lt hq_nn).mpr hq_lt
    have hk_le : (k : ℝ) ≤ q := Nat.floor_le hq_nn
    have hlt_k1 : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · dsimp [q] at hk_le
      have hm : (k : ℝ) * (b - a) ≤ (t - a) * N := (le_div_iff₀ hlen_pos).mp hk_le
      have hdiv : (b - a) * (k : ℝ) / N ≤ t - a :=
        (div_le_iff₀ hN_pos).mpr (by linarith)
      change a + (b - a) * (k : ℝ) / N ≤ t
      linarith
    · dsimp [q] at hlt_k1
      have hm : (t - a) * N < ((k : ℝ) + 1) * (b - a) := (div_lt_iff₀ hlen_pos).mp hlt_k1
      have hdiv : t - a ≤ (b - a) * ((k : ℝ) + 1) / N :=
        (le_div_iff₀ hN_pos).mpr (by linarith)
      change t ≤ a + (b - a) * ((k : ℝ) + 1) / N
      linarith

private def xoySlopeSector (R : ℝ) : Set TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  {w | ∃ x ∈ Set.Icc (-R) R, ∃ b ∈ Set.Icc (-1 : ℝ) 1, w = ofCoords x (b * x) 0}

private lemma dist_xoySlopeSector_cell_le {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : 0 < N)
    (i : Fin N) (j : Fin (N ^ 2))
    {x x' b b' : ℝ}
    (hx_abs : x ∈ Set.Icc (-R) R) (hx'_abs : x' ∈ Set.Icc (-R) R)
    (hb_abs : b ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (-R + 2 * R * (i : ℝ) / N) (-R + 2 * R * ((i : ℝ) + 1) / N))
    (hx' : x' ∈ Set.Icc (-R + 2 * R * (i : ℝ) / N) (-R + 2 * R * ((i : ℝ) + 1) / N))
    (hb : b ∈ Set.Icc (-1 + 2 * (j : ℝ) / (N ^ 2 : ℝ))
      (-1 + 2 * ((j : ℝ) + 1) / (N ^ 2 : ℝ)))
    (hb' : b' ∈ Set.Icc (-1 + 2 * (j : ℝ) / (N ^ 2 : ℝ))
      (-1 + 2 * ((j : ℝ) + 1) / (N ^ 2 : ℝ))) :
    dist (ofCoords x (b * x) 0) (ofCoords x' (b' * x') 0) ≤ 5 * R / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdx : |x - x'| ≤ 2 * R / N := by
    have hring : (-R + 2 * R * ((i : ℝ) + 1) / N) - (-R + 2 * R * (i : ℝ) / N) = 2 * R / N := by
      ring
    rw [abs_le]
    exact ⟨by linarith [hx.1, hx'.2, hring], by linarith [hx.2, hx'.1, hring]⟩
  have hdb : |b - b'| ≤ 2 / (N : ℝ) ^ 2 := by
    have hring : (-1 + 2 * ((j : ℝ) + 1) / (N : ℝ) ^ 2) - (-1 + 2 * (j : ℝ) / (N : ℝ) ^ 2) =
        2 / (N : ℝ) ^ 2 := by ring
    rw [abs_le]
    exact ⟨by linarith [hb.1, hb'.2, hring], by linarith [hb.2, hb'.1, hring]⟩
  have hdb_N : |b - b'| ≤ 2 / N := by
    refine hdb.trans ?_
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    nlinarith
  have hbx_abs : |b| ≤ 1 := abs_le.mpr hb_abs
  have hx'_le : |x'| ≤ R := abs_le.mpr hx'_abs
  have hx_le : |x| ≤ R := abs_le.mpr hx_abs
  have hdy : |b * x - b' * x'| ≤ 4 * R / N := by
    have hsplit : b * x - b' * x' = b * (x - x') + x' * (b - b') := by ring
    rw [hsplit]
    have htri := abs_add_le (b * (x - x')) (x' * (b - b'))
    rw [abs_mul, abs_mul] at htri
    have ht1 : |b| * |x - x'| ≤ 1 * (2 * R / N) :=
      mul_le_mul hbx_abs hdx (abs_nonneg _) zero_le_one
    have ht2 : |x'| * |b - b'| ≤ R * (2 / N) :=
      mul_le_mul hx'_le hdb_N (abs_nonneg _) (by linarith)
    have hsum : 1 * (2 * R / N) + R * (2 / N) = 4 * R / N := by ring
    linarith
  have hsymp : |0 - 0 - (x' * (b * x) - x * (b' * x')) / 2| ≤ R ^ 2 / (N : ℝ) ^ 2 := by
    have hring : (0 : ℝ) - 0 - (x' * (b * x) - x * (b' * x')) / 2 =
        x * x' * (b' - b) / 2 := by ring
    rw [hring, abs_div, abs_of_pos (zero_lt_two' ℝ), abs_mul, abs_mul, abs_sub_comm]
    have hxx : |x| * |x'| ≤ R ^ 2 := by
      have := mul_le_mul hx_le hx'_le (abs_nonneg _) (by linarith)
      rwa [← sq] at this
    have hm := mul_le_mul hxx hdb (abs_nonneg _) (by positivity)
    have hsimp : R ^ 2 * (2 / (N : ℝ) ^ 2) / 2 = R ^ 2 / (N : ℝ) ^ 2 := by ring
    linarith [div_le_div_of_nonneg_right hm zero_le_two]
  rw [dist_ofCoords]
  have hsq_x : (x - x') ^ 2 ≤ (2 * R / N) ^ 2 := by
    rw [← sq_abs (x - x')]
    exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
  have hsq_y : (b * x - b' * x') ^ 2 ≤ (4 * R / N) ^ 2 := by
    rw [← sq_abs (b * x - b' * x')]
    exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
  have hsq_s : (0 - 0 - (x' * (b * x) - x * (b' * x')) / 2) ^ 2 ≤ (R ^ 2 / (N : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsymp 2
  have htot : ((x - x') ^ 2 + (b * x - b' * x') ^ 2) ^ 2 +
      16 * (0 - 0 - (x' * (b * x) - x * (b' * x')) / 2) ^ 2 ≤ (5 * R / N) ^ 4 := by
    have hxy_sum : (x - x') ^ 2 + (b * x - b' * x') ^ 2 ≤ 20 * R ^ 2 / (N : ℝ) ^ 2 := by
      have hring : (2 * R / N) ^ 2 + (4 * R / N) ^ 2 = 20 * R ^ 2 / (N : ℝ) ^ 2 := by ring
      linarith
    have hxy_pow : ((x - x') ^ 2 + (b * x - b' * x') ^ 2) ^ 2 ≤
        (20 * R ^ 2 / (N : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hxy_sum 2
    have hcomb : (20 * R ^ 2 / (N : ℝ) ^ 2) ^ 2 + 16 * (R ^ 2 / (N : ℝ) ^ 2) ^ 2 =
        416 * (R / N) ^ 4 := by ring
    have h625 : (5 * R / N) ^ 4 = 625 * (R / N) ^ 4 := by ring
    have hpos4 : 0 ≤ (R / N) ^ 4 := by positivity
    linarith
  calc (((x - x') ^ 2 + (b * x - b' * x') ^ 2) ^ 2 +
        16 * (0 - 0 - (x' * (b * x) - x * (b' * x')) / 2) ^ 2) ^ ((1 : ℝ) / 4)
      ≤ ((5 * R / N) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) htot (by positivity)
    _ = 5 * R / N := by
        have hnn : 0 ≤ 5 * R / N := by positivity
        rw [show (5 * R / N) ^ 4 = (5 * R / N) ^ (4 : ℕ) by ring,
          ← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num

private lemma dimH_xoySlopeSector_le_three {R : ℝ} (hR : 1 ≤ R) :
    dimH (xoySlopeSector R) ≤ 3 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ≥0 := 3 + ε
  have hs_gt : (3 : ℝ) < (s : ℝ) := by
    change (3 : ℝ) < 3 + (ε : ℝ)
    exact lt_add_of_pos_right 3 (NNReal.coe_pos.mpr hε)
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
  suffices hnull : μH[(s : ℝ)] (xoySlopeSector R) = 0 by
    have hle : dimH (xoySlopeSector R) ≤ (s : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top (d := s) (by rw [hnull]; exact ENNReal.zero_ne_top)
    simpa [s, ENNReal.coe_add] using hle
  rw [← nonpos_iff_eq_zero, hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  have hr_ne_zero : min r 1 ≠ 0 := (lt_min hr zero_lt_one).ne'
  have hr_ne_top : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
  let r₀ : ℝ := (min r 1).toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hr_ne_zero hr_ne_top
  have hlim1 : Tendsto (fun N : ℕ ↦ 5 * R / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun N : ℕ ↦ (5 * R) ^ (s : ℝ) * ((N : ℝ) + 1) ^ (3 - (s : ℝ)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-((s : ℝ) - 3))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (s : ℝ) - 3)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hmul := hbase.const_mul ((5 * R) ^ (s : ℝ))
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ by
      rw [show -((s : ℝ) - 3) = 3 - (s : ℝ) by ring]
  have hev1 := hlim1.eventually (gt_mem_nhds hr₀_pos)
  have hev2 := hlim2.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hc))
  obtain ⟨N₀, hN₀_1, hN₀_2⟩ := (hev1.and hev2).exists
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by dsimp [N]; push_cast; ring
  let cell : Fin N → Fin (N ^ 2) → Set TauCeti.HeisenbergGroup.WithKoranyiMetric := fun i j ↦
    {w | ∃ x ∈ Set.Icc (-R) R ∩
          Set.Icc (-R + 2 * R * (i : ℝ) / N) (-R + 2 * R * ((i : ℝ) + 1) / N),
        ∃ b ∈ Set.Icc (-1 : ℝ) 1 ∩
          Set.Icc (-1 + 2 * (j : ℝ) / (N ^ 2 : ℝ)) (-1 + 2 * ((j : ℝ) + 1) / (N ^ 2 : ℝ)),
        w = ofCoords x (b * x) 0}
  let ev : Fin (N * N ^ 2) ≃ Fin N × Fin (N ^ 2) := finProdFinEquiv.symm
  let u : ℕ → Set TauCeti.HeisenbergGroup.WithKoranyiMetric := fun k ↦
    if hk : k < N * N ^ 2 then cell (ev ⟨k, hk⟩).1 (ev ⟨k, hk⟩).2 else ∅
  have hcov : xoySlopeSector R ⊆ ⋃ k : ℕ, u k := by
    rintro w ⟨x, hx, b, hb, rfl⟩
    obtain ⟨i, hi⟩ := exists_fin_subinterval (by linarith : -R ≤ R) hN_pos hx
    obtain ⟨j, hj⟩ := exists_fin_subinterval (by norm_num : (-1 : ℝ) ≤ 1)
      (pow_pos hN_pos 2) hb
    let k : Fin (N * N ^ 2) := ev.symm (i, j)
    refine mem_iUnion.mpr ⟨k.1, ?_⟩
    have hk : (k : ℕ) < N * N ^ 2 := k.2
    have hev : ev ⟨k.1, hk⟩ = (i, j) := ev.apply_symm_apply (i, j)
    simp only [u, hk, ↓reduceDIte, hev]
    refine ⟨x, ⟨hx, ?_⟩, b, ⟨hb, ?_⟩, rfl⟩
    · convert hi using 2 <;> ring
    · convert hj using 2 <;> push_cast <;> ring
  have hdiam : ∀ k : ℕ, ediam (u k) ≤ ENNReal.ofReal (5 * R / N) := fun k ↦ by
    dsimp [u]
    split_ifs with hk
    · refine Metric.ediam_le fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rcases hw₁ with ⟨x, ⟨hx1, hx2⟩, b, ⟨hb1, hb2⟩, rfl⟩
      rcases hw₂ with ⟨x', ⟨hx'1, hx'2⟩, b', ⟨_, hb'2⟩, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb2' : b ∈ Set.Icc (-1 + 2 * ((ev ⟨k, hk⟩).2 : ℝ) / (N : ℝ) ^ 2)
          (-1 + 2 * (((ev ⟨k, hk⟩).2 : ℝ) + 1) / (N : ℝ) ^ 2) := by
        simpa using hb2
      have hb'2' : b' ∈ Set.Icc (-1 + 2 * ((ev ⟨k, hk⟩).2 : ℝ) / (N : ℝ) ^ 2)
          (-1 + 2 * (((ev ⟨k, hk⟩).2 : ℝ) + 1) / (N : ℝ) ^ 2) := by
        simpa using hb'2
      exact dist_xoySlopeSector_cell_le hR hN_pos _ _ hx1 hx'1 hb1 hx2 hx'2 hb2' hb'2'
    · simp
  have hdr : ∀ k : ℕ, ediam (u k) ≤ r := fun k ↦ by
    refine (hdiam k).trans ?_
    have hlt : 5 * R / (N : ℝ) < r₀ := by simpa [hN_cast] using hN₀_1
    calc ENNReal.ofReal (5 * R / N)
        ≤ ENNReal.ofReal r₀ := ENNReal.ofReal_le_ofReal hlt.le
      _ = min r 1 := ENNReal.ofReal_toReal hr_ne_top
      _ ≤ r := min_le_left r 1
  refine iInf₂_le_of_le u hcov (iInf_le_of_le hdr ?_)
  have htsum : (∑' k : ℕ, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (s : ℝ)) =
      ∑ k ∈ Finset.range (N * N ^ 2), ⨆ _ : (u k).Nonempty, ediam (u k) ^ (s : ℝ) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hnot : ¬ k < N * N ^ 2 := not_lt.mpr hk
    simp [u, hnot]
  rw [htsum]
  have hterm_le : ∀ k ∈ Finset.range (N * N ^ 2),
      (⨆ _ : (u k).Nonempty, ediam (u k) ^ (s : ℝ)) ≤
        ENNReal.ofReal (5 * R / N) ^ (s : ℝ) := fun k _ ↦
    iSup_le fun _ ↦ ENNReal.rpow_le_rpow (hdiam k) hs_nn
  calc ∑ k ∈ Finset.range (N * N ^ 2), (⨆ _ : (u k).Nonempty, ediam (u k) ^ (s : ℝ))
      ≤ ∑ _k ∈ Finset.range (N * N ^ 2), ENNReal.ofReal (5 * R / N) ^ (s : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((N * N ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (5 * R / N) ^ (s : ℝ) := by simp
    _ = ENNReal.ofReal ((5 * R) ^ (s : ℝ) * (N : ℝ) ^ (3 - (s : ℝ))) := by
        have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
        have h5R_pos : 0 < 5 * R := by linarith
        rw [ENNReal.ofReal_rpow_of_pos (div_pos h5R_pos hN_real_pos),
          ← ENNReal.ofReal_natCast (N * N ^ 2),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        rw [Real.div_rpow h5R_pos.le hN_real_pos.le,
          show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ (3 : ℝ) by norm_cast; ring,
          div_eq_mul_inv, ← Real.rpow_neg hN_real_pos.le,
          mul_left_comm ((N : ℝ) ^ (3 : ℝ)),
          ← Real.rpow_add hN_real_pos, show (3 : ℝ) + -(s : ℝ) = 3 - (s : ℝ) by ring]
    _ ≤ 0 + (c : ℝ≥0∞) := by
        rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [hN_cast] using hN₀_2.le)

/-- Upper bound `dimH xoyPlane ≤ 3` in the Korányi metric. -/
theorem dimH_xoyPlane_le_three : dimH xoyPlane ≤ 3 := by
  have hcov : xoyPlane ⊆
      ⋃ M : ℕ, (xoySlopeSector ((M : ℝ) + 1) ∪ swapXY '' xoySlopeSector ((M : ℝ) + 1)) := by
    intro w hw
    rw [mem_xoyPlane_iff] at hw
    let x : ℝ := coordX w
    let y : ℝ := coordY w
    have hw_eq : w = ofCoords x y 0 := by
      conv_lhs => rw [← ofCoords_coords w, hw]
    obtain ⟨M, hM⟩ := exists_nat_ge (max |x| |y|)
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hx_le : |x| ≤ (M : ℝ) + 1 := (le_max_left |x| |y|).trans (hM.trans (by linarith))
    have hy_le : |y| ≤ (M : ℝ) + 1 := (le_max_right |x| |y|).trans (hM.trans (by linarith))
    refine mem_iUnion.mpr ⟨M, ?_⟩
    rcases le_or_gt |y| |x| with hyx | hxy
    · refine Or.inl ?_
      by_cases hx0 : x = 0
      · have hy0 : y = 0 := abs_nonpos_iff.mp (hyx.trans_eq (by simp [hx0]))
        refine ⟨0, ⟨by linarith, by linarith⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hw_eq, hx0, hy0, mul_zero]
      · refine ⟨x, abs_le.mp hx_le, y / x, ?_, ?_⟩
        · rw [Set.mem_Icc, ← abs_le, abs_div]
          exact (div_le_one (abs_pos.mpr hx0)).mpr hyx
        · rw [hw_eq, div_mul_cancel₀ _ hx0]
    · refine Or.inr ?_
      have hy0 : y ≠ 0 := abs_pos.mp ((abs_nonneg x).trans_lt hxy)
      refine ⟨ofCoords y (x / y * y) 0, ⟨y, abs_le.mp hy_le, x / y, ?_, rfl⟩, ?_⟩
      · rw [Set.mem_Icc, ← abs_le, abs_div]
        exact (div_le_one (abs_pos.mpr hy0)).mpr hxy.le
      · rw [div_mul_cancel₀ _ hy0]
        dsimp [swapXY]
        rw [coordX_ofCoords, coordY_ofCoords, coordT_ofCoords, neg_zero, ← hw_eq]
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun M ↦ ?_
  rw [dimH_union]
  have h1_le : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have h1 : dimH (xoySlopeSector ((M : ℝ) + 1)) ≤ 3 :=
    dimH_xoySlopeSector_le_three h1_le
  have h2 : dimH (swapXY '' xoySlopeSector ((M : ℝ) + 1)) ≤ 3 := by
    rwa [isometry_swapXY.dimH_image]
  exact max_le h1 h2

/-- The `{xoy}`-plane has Korányi Hausdorff dimension `3`, witnessing sharpness of the lower bound
in Theorem 1.2. -/
theorem dimH_xoyPlane : dimH xoyPlane = 3 :=
  le_antisymm dimH_xoyPlane_le_three three_le_dimH_xoyPlane

end XoyPlaneSharpness

/-! ### 3. Orthogonal Projection to `{xoy}`-Plane Fails to Be Korányi-Lipschitz -/

section NonLipschitzProjection

/-- Orthogonal projection `(x, y, t) ↦ (x, y, 0)` from `ℍ` onto `xoyPlane ⊆ ℍ`. -/
noncomputable def xoyPlaneProj (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  ofCoords (coordX w) (coordY w) 0

/-- Definitional unfolding of `xoyPlaneProj`. -/
theorem xoyPlaneProj_def (w : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    xoyPlaneProj w = ofCoords (coordX w) (coordY w) 0 := by rfl

@[simp]
theorem xoyPlaneProj_ofCoords (x y t : ℝ) :
    xoyPlaneProj (ofCoords x y t) = ofCoords x y 0 := by
  simp [xoyPlaneProj_def]

/-- Orthogonal projection `xoyPlaneProj : (ℍ, d_ℍ) → (ℍ, d_ℍ)` onto the `{xoy}`-plane is not
`K`-Lipschitz for any constant `K : ℝ≥0` (Section 1, line 308). -/
theorem not_lipschitzWith_xoyPlaneProj_koranyi (K : ℝ≥0) :
    ¬ LipschitzWith K xoyPlaneProj := by
  intro hlip
  let ε : ℝ := 1 / (((K : ℝ) + 1) ^ 2)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let w : TauCeti.HeisenbergGroup.WithKoranyiMetric := ofCoords 1 0 0
  let w' : TauCeti.HeisenbergGroup.WithKoranyiMetric := ofCoords 1 ε (ε / 2)
  have hdist_in : dist w w' = ε := by
    dsimp [w, w']
    rw [dist_ofCoords]
    have h1 : ((1 - 1) ^ 2 + (0 - ε) ^ 2) ^ 2 +
        16 * (0 - ε / 2 - (1 * 0 - 1 * ε) / 2) ^ 2 = ε ^ (4 : ℕ) := by ring
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]
    norm_num
  have hdist_out : √(2 * ε) ≤ dist (xoyPlaneProj w) (xoyPlaneProj w') := by
    dsimp [w, w']
    rw [xoyPlaneProj_ofCoords, xoyPlaneProj_ofCoords, dist_ofCoords]
    have hinside : (2 * ε) ^ (2 : ℕ) ≤
        ((1 - 1) ^ 2 + (0 - ε) ^ 2) ^ 2 + 16 * (0 - 0 - (1 * 0 - 1 * ε) / 2) ^ 2 := by
      have hring : ((1 - 1) ^ 2 + (0 - ε) ^ 2) ^ 2 +
          16 * (0 - 0 - (1 * 0 - 1 * ε) / 2) ^ 2 = (ε ^ 2) ^ 2 + (2 * ε) ^ 2 := by ring
      rw [hring]
      linarith [sq_nonneg (ε ^ 2)]
    calc √(2 * ε)
        = ((2 * ε) ^ (2 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
      _ ≤ (((1 - 1) ^ 2 + (0 - ε) ^ 2) ^ 2 +
            16 * (0 - 0 - (1 * 0 - 1 * ε) / 2) ^ 2) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hinside (by positivity)
  have hbound := hlip.dist_le_mul w w'
  rw [hdist_in] at hbound
  have hcomb : √(2 * ε) ≤ (K : ℝ) * ε := hdist_out.trans hbound
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
  rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
  have hdiv : 2 ≤ (K : ℝ) ^ 2 * ε := by
    nlinarith
  have hprod_lt : (K : ℝ) ^ 2 * ε < 1 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_one (by positivity)]
    have hK_nn : 0 ≤ (K : ℝ) := K.coe_nonneg
    nlinarith
  linarith

end NonLipschitzProjection

end Papers.arxiv_2106_11937
