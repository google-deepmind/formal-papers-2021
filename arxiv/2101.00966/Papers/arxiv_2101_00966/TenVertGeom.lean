module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.CirclePacking.Basic
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
public import Papers.arxiv_2101_00966.SimpleFoam

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Integer Planar Ray-Angle and Segment-Disjointness Helpers (`arXiv:2101.00966v2`)

Provides exact integer ray-angle ordering (`angleLess`), open-segment separation (`segSep`),
point-off-open-segment (`ptNotOnSeg`), and the bent upper-right boundary polygonal arc
`bentPoly12` (`I → 1 + I → 1`) used by `TenVertSpec` to verify concrete `SimpleFoam` embeddings.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set TauCeti

/-! ### 1. Integer Ray-Angle Ordering -/

section AngleHelpers

/-- Quadrant/ray band index (`0..3`) of an integer lattice vector for CCW angle ordering. -/
def bandOf (p : ℤ × ℤ) : ℕ :=
  if p.2 = 0 ∧ 0 < p.1 then 0
  else if 0 < p.2 then 1
  else if p.2 = 0 ∧ p.1 < 0 then 2
  else 3

/-- Exact integer decision procedure for strict CCW angle comparison from `+x`. -/
def angleLess (p q : ℤ × ℤ) : Bool :=
  bandOf p < bandOf q ||
  (bandOf p == bandOf q && (bandOf p == 1 || bandOf p == 3) &&
    0 < p.1 * q.2 - p.2 * q.1)

/-- Embed an integer lattice vector `(x, y)` into `ℂ`. -/
def zOfInt (p : ℤ × ℤ) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I

/-- Explicit unfolding of `zOfInt`. -/
theorem zOfInt_def (p : ℤ × ℤ) :
    zOfInt p = ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I := by rfl

@[simp] theorem zOfInt_re (p : ℤ × ℤ) : (zOfInt p).re = (p.1 : ℝ) := by
  simp [zOfInt]

@[simp] theorem zOfInt_im (p : ℤ × ℤ) : (zOfInt p).im = (p.2 : ℝ) := by
  simp [zOfInt]

private lemma zOfInt_ne_zero {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : zOfInt p ≠ 0 := by
  intro h
  have hre : (p.1 : ℝ) = ((0 : ℤ) : ℝ) := by simpa [zOfInt] using congrArg Complex.re h
  have him : (p.2 : ℝ) = ((0 : ℤ) : ℝ) := by simpa [zOfInt] using congrArg Complex.im h
  exact hp (Prod.ext (Int.cast_injective hre) (Int.cast_injective him))

private lemma unit_cross_pos_lt {x₁ y₁ x₂ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hcr : 0 < x₁ * y₂ - y₁ * x₂) : x₂ < x₁ := by
  by_contra hle
  push Not at hle
  rcases le_or_gt 0 x₁ with hx1 | hx1
  · have hsq : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
    have hy : y₂ ≤ y₁ := by nlinarith
    nlinarith
  · rcases le_or_gt 0 x₂ with hx2 | hx2
    · nlinarith
    · have hsq : x₂ ^ 2 ≤ x₁ ^ 2 := by nlinarith
      have hy : y₁ ≤ y₂ := by nlinarith
      nlinarith

private lemma ccwAngle_one_zOfInt_band0 {p : ℤ × ℤ} (h2 : p.2 = 0) (h1 : 0 < p.1) :
    PlanarPacking.ccwAngle 1 (zOfInt p) = 0 := by
  have harg : Complex.arg (zOfInt p) = 0 := by
    rw [Complex.arg_eq_zero_iff]
    simp only [zOfInt, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, h2, Int.cast_zero, and_true]
    exact_mod_cast h1.le
  simp [PlanarPacking.ccwAngle_def, harg]

private lemma ccwAngle_one_zOfInt_band1 {p : ℤ × ℤ} (hp : 0 < p.2) :
    0 < Complex.arg (zOfInt p) ∧ Complex.arg (zOfInt p) < Real.pi ∧
    PlanarPacking.ccwAngle 1 (zOfInt p) = Complex.arg (zOfInt p) := by
  have him : 0 < (zOfInt p).im := by
    simp only [zOfInt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact_mod_cast hp
  have hnn : 0 ≤ Complex.arg (zOfInt p) :=
    not_lt.mp (Complex.arg_neg_iff.not.mpr (not_lt.mpr him.le))
  have hne0 : Complex.arg (zOfInt p) ≠ 0 := by
    intro h0; linarith [(Complex.arg_eq_zero_iff.mp h0).2]
  have hnep : Complex.arg (zOfInt p) ≠ Real.pi := by
    intro hp0; linarith [(Complex.arg_eq_pi_iff.mp hp0).2]
  refine ⟨lt_of_le_of_ne hnn hne0.symm, lt_of_le_of_ne (Complex.arg_le_pi _) hnep, ?_⟩
  simp [PlanarPacking.ccwAngle_def, hnn]

private lemma ccwAngle_one_zOfInt_band2 {p : ℤ × ℤ} (h2 : p.2 = 0) (h1 : p.1 < 0) :
    PlanarPacking.ccwAngle 1 (zOfInt p) = Real.pi := by
  have harg : Complex.arg (zOfInt p) = Real.pi := by
    rw [Complex.arg_eq_pi_iff]
    simp only [zOfInt, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, h2, Int.cast_zero, and_true]
    exact_mod_cast h1
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  simp [PlanarPacking.ccwAngle_def, harg, hpi]

private lemma ccwAngle_one_zOfInt_band3 {p : ℤ × ℤ} (hp : p.2 < 0) :
    Complex.arg (zOfInt p) < 0 ∧ Real.pi < Complex.arg (zOfInt p) + 2 * Real.pi ∧
    PlanarPacking.ccwAngle 1 (zOfInt p) = Complex.arg (zOfInt p) + 2 * Real.pi := by
  have him : (zOfInt p).im < 0 := by
    simp only [zOfInt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact_mod_cast hp
  have hneg : Complex.arg (zOfInt p) < 0 := Complex.arg_neg_iff.mpr him
  have hgt : Real.pi < Complex.arg (zOfInt p) + 2 * Real.pi := by
    linarith [Complex.neg_pi_lt_arg (zOfInt p)]
  refine ⟨hneg, hgt, ?_⟩
  simp [PlanarPacking.ccwAngle_def, not_le.mpr hneg]

private lemma band_mem_specs (r : ℤ × ℤ) (hr : r ≠ (0, 0)) :
    (bandOf r = 0 → r.2 = 0 ∧ 0 < r.1) ∧
    (bandOf r = 1 → 0 < r.2) ∧
    (bandOf r = 2 → r.2 = 0 ∧ r.1 < 0) ∧
    (bandOf r = 3 → r.2 < 0) := by
  by_cases h0 : r.2 = 0 ∧ 0 < r.1
  · have hb : bandOf r = 0 := by simp [bandOf, h0]
    refine ⟨fun _ ↦ h0, fun h ↦ absurd (hb.symm.trans h) (by decide),
      fun h ↦ absurd (hb.symm.trans h) (by decide), fun h ↦ absurd (hb.symm.trans h) (by decide)⟩
  · by_cases h1 : 0 < r.2
    · have hb : bandOf r = 1 := by simp [bandOf, h0, h1]
      refine ⟨fun h ↦ absurd (hb.symm.trans h) (by decide), fun _ ↦ h1,
        fun h ↦ absurd (hb.symm.trans h) (by decide),
        fun h ↦ absurd (hb.symm.trans h) (by decide)⟩
    · by_cases h2 : r.2 = 0 ∧ r.1 < 0
      · have hb : bandOf r = 2 := by
          have hnot : ¬ (0 < r.1) := not_lt.mpr h2.2.le
          simp [bandOf, h2.1, h2.2, hnot]
        refine ⟨fun h ↦ absurd (hb.symm.trans h) (by decide),
          fun h ↦ absurd (hb.symm.trans h) (by decide), fun _ ↦ h2,
          fun h ↦ absurd (hb.symm.trans h) (by decide)⟩
      · have hb : bandOf r = 3 := by simp [bandOf, h0, h1, h2]
        refine ⟨fun h ↦ absurd (hb.symm.trans h) (by decide),
          fun h ↦ absurd (hb.symm.trans h) (by decide),
          fun h ↦ absurd (hb.symm.trans h) (by decide), fun _ ↦ ?_⟩
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hp2 | hp2
        · exact h1 hp2
        · rcases lt_trichotomy r.1 0 with hr1 | hr1 | hr1
          · exact h2 ⟨hp2.symm, hr1⟩
          · exact hr (Prod.ext hr1 hp2.symm)
          · exact h0 ⟨hp2.symm, hr1⟩

private lemma ccwAngle_one_lt_of_angleLess {p q : ℤ × ℤ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0))
    (h : angleLess p q = true) :
    PlanarPacking.ccwAngle 1 (zOfInt p) < PlanarPacking.ccwAngle 1 (zOfInt q) := by
  have hpi := Real.pi_pos
  have bp_lt : bandOf p ≤ 3 := by dsimp [bandOf]; split_ifs <;> omega
  have bq_lt : bandOf q ≤ 3 := by dsimp [bandOf]; split_ifs <;> omega
  have val_band : ∀ r : ℤ × ℤ, r ≠ (0, 0) →
      (bandOf r = 0 → PlanarPacking.ccwAngle 1 (zOfInt r) = 0) ∧
      (bandOf r = 1 → 0 < PlanarPacking.ccwAngle 1 (zOfInt r) ∧
        PlanarPacking.ccwAngle 1 (zOfInt r) < Real.pi) ∧
      (bandOf r = 2 → PlanarPacking.ccwAngle 1 (zOfInt r) = Real.pi) ∧
      (bandOf r = 3 → Real.pi < PlanarPacking.ccwAngle 1 (zOfInt r) ∧
        PlanarPacking.ccwAngle 1 (zOfInt r) < 2 * Real.pi) := by
    intro r hr
    have hm := band_mem_specs r hr
    refine ⟨fun hb ↦ ccwAngle_one_zOfInt_band0 (hm.1 hb).1 (hm.1 hb).2,
      fun hb ↦ ?_,
      fun hb ↦ ccwAngle_one_zOfInt_band2 (hm.2.2.1 hb).1 (hm.2.2.1 hb).2,
      fun hb ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := ccwAngle_one_zOfInt_band1 (hm.2.1 hb)
      exact ⟨h3 ▸ h1, h3 ▸ h2⟩
    · obtain ⟨h1, h2, h3⟩ := ccwAngle_one_zOfInt_band3 (hm.2.2.2 hb)
      exact ⟨h3 ▸ h2, by linarith [Complex.arg_le_pi (zOfInt r)]⟩
  dsimp [angleLess] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hlt | ⟨⟨heq, h13⟩, hcr⟩
  · have vp := val_band p hp
    have vq := val_band q hq
    rcases (by omega : bandOf p = 0 ∨ bandOf p = 1 ∨ bandOf p = 2) with bp | bp | bp <;>
      rcases (by omega : bandOf q = 1 ∨ bandOf q = 2 ∨ bandOf q = 3) with bq | bq | bq
    all_goals first | (exfalso; omega) |
      (have hpv := by first | exact vp.1 bp | exact vp.2.1 bp | exact vp.2.2.1 bp;
       have hqv := by first | exact vq.2.1 bq | exact vq.2.2.1 bq | exact vq.2.2.2 bq;
       linarith)
  · have hz1 := zOfInt_ne_zero hp
    have hz2 := zOfInt_ne_zero hq
    have hnorm : 0 < ‖zOfInt p‖ * ‖zOfInt q‖ :=
      mul_pos (norm_pos_iff.mpr hz1) (norm_pos_iff.mpr hz2)
    have hcrR : (0 : ℝ) < (zOfInt p).re * (zOfInt q).im - (zOfInt p).im * (zOfInt q).re := by
      simp only [zOfInt, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        add_zero, zero_add]
      exact_mod_cast hcr
    have hcos1 := Complex.cos_arg hz1
    have hsin1 := Complex.sin_arg (zOfInt p)
    have hcos2 := Complex.cos_arg hz2
    have hsin2 := Complex.sin_arg (zOfInt q)
    rcases h13 with hb1 | hb3
    · have hp1 := (band_mem_specs p hp).2.1 hb1
      have hq1 := (band_mem_specs q hq).2.1 (heq ▸ hb1)
      obtain ⟨hp_pos, hp_lt, hpc⟩ := ccwAngle_one_zOfInt_band1 hp1
      obtain ⟨hq_pos, hq_lt, hqc⟩ := ccwAngle_one_zOfInt_band1 hq1
      have hy1 : 0 < Real.sin (zOfInt p).arg := Real.sin_pos_of_pos_of_lt_pi hp_pos hp_lt
      have hy2 : 0 < Real.sin (zOfInt q).arg := Real.sin_pos_of_pos_of_lt_pi hq_pos hq_lt
      have hcr_trig : 0 < Real.cos (zOfInt p).arg * Real.sin (zOfInt q).arg -
          Real.sin (zOfInt p).arg * Real.cos (zOfInt q).arg := by
        rw [hcos1, hsin1, hcos2, hsin2]
        have heq_div : ((zOfInt p).re / ‖zOfInt p‖) * ((zOfInt q).im / ‖zOfInt q‖) -
            ((zOfInt p).im / ‖zOfInt p‖) * ((zOfInt q).re / ‖zOfInt q‖) =
            ((zOfInt p).re * (zOfInt q).im - (zOfInt p).im * (zOfInt q).re) /
              (‖zOfInt p‖ * ‖zOfInt q‖) := by ring
        rw [heq_div]
        exact div_pos hcrR hnorm
      have hcos_lt : Real.cos (zOfInt q).arg < Real.cos (zOfInt p).arg :=
        unit_cross_pos_lt hy1 hy2 (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) hcr_trig
      rw [hpc, hqc]
      by_contra hge
      push Not at hge
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨hq_pos.le, hq_lt.le⟩ ⟨hp_pos.le, hp_lt.le⟩ hge
      linarith
    · have hp3 := (band_mem_specs p hp).2.2.2 hb3
      have hq3 := (band_mem_specs q hq).2.2.2 (heq ▸ hb3)
      obtain ⟨hp_neg, hp_gt, hpc⟩ := ccwAngle_one_zOfInt_band3 hp3
      obtain ⟨hq_neg, hq_gt, hqc⟩ := ccwAngle_one_zOfInt_band3 hq3
      have hnp_pos : 0 < -(zOfInt p).arg := by linarith
      have hnp_lt : -(zOfInt p).arg < Real.pi := by linarith [Complex.neg_pi_lt_arg (zOfInt p)]
      have hnq_pos : 0 < -(zOfInt q).arg := by linarith
      have hnq_lt : -(zOfInt q).arg < Real.pi := by linarith [Complex.neg_pi_lt_arg (zOfInt q)]
      have hy1 : 0 < Real.sin (-(zOfInt p).arg) := Real.sin_pos_of_pos_of_lt_pi hnp_pos hnp_lt
      have hy2 : 0 < Real.sin (-(zOfInt q).arg) := Real.sin_pos_of_pos_of_lt_pi hnq_pos hnq_lt
      have hcr_trig : 0 < Real.cos (-(zOfInt q).arg) * Real.sin (-(zOfInt p).arg) -
          Real.sin (-(zOfInt q).arg) * Real.cos (-(zOfInt p).arg) := by
        rw [Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg, hcos1, hsin1, hcos2, hsin2]
        have heq_div : ((zOfInt q).re / ‖zOfInt q‖) * (-((zOfInt p).im / ‖zOfInt p‖)) -
            (-((zOfInt q).im / ‖zOfInt q‖)) * ((zOfInt p).re / ‖zOfInt p‖) =
            ((zOfInt p).re * (zOfInt q).im - (zOfInt p).im * (zOfInt q).re) /
              (‖zOfInt p‖ * ‖zOfInt q‖) := by ring
        rw [heq_div]
        exact div_pos hcrR hnorm
      have hcos_lt : Real.cos (-(zOfInt p).arg) < Real.cos (-(zOfInt q).arg) :=
        unit_cross_pos_lt hy2 hy1 (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) hcr_trig
      rw [hpc, hqc]
      by_contra hge
      push Not at hge
      have hle := Real.strictAntiOn_cos.antitoneOn
        ⟨hnp_pos.le, hnp_lt.le⟩ ⟨hnq_pos.le, hnq_lt.le⟩ (by linarith)
      linarith

/-- Soundness of integer `angleLess` for strict CCW angle comparison relative to `zOfInt a`. -/
theorem ccwAngle_zOfInt_lt {a b c : ℤ × ℤ} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0))
    (hc : c ≠ (0, 0))
    (h : angleLess (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)
      (a.1 * c.1 + a.2 * c.2, a.1 * c.2 - a.2 * c.1) = true) :
    PlanarPacking.ccwAngle (zOfInt a) (zOfInt b) <
      PlanarPacking.ccwAngle (zOfInt a) (zOfInt c) := by
  have hza := zOfInt_ne_zero ha
  have hnorm : 0 < ‖zOfInt a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hza)
  have hmul : ∀ u : ℤ × ℤ,
      zOfInt (a.1 * u.1 + a.2 * u.2, a.1 * u.2 - a.2 * u.1) =
        ((‖zOfInt a‖ ^ 2 : ℝ) : ℂ) * (zOfInt u / zOfInt a) := by
    intro u
    have hmul_star : zOfInt u * starRingEnd ℂ (zOfInt a) =
        ((‖zOfInt a‖ ^ 2 : ℝ) : ℂ) * (zOfInt u / zOfInt a) := by
      have hst : zOfInt a * starRingEnd ℂ (zOfInt a) = ((‖zOfInt a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hst, div_eq_mul_inv]
      have hmul_eq : zOfInt a * starRingEnd ℂ (zOfInt a) * (zOfInt u * (zOfInt a)⁻¹) =
          zOfInt u * starRingEnd ℂ (zOfInt a) * (zOfInt a * (zOfInt a)⁻¹) := by ring
      rw [hmul_eq, mul_inv_cancel₀ hza, mul_one]
    rw [← hmul_star]
    apply Complex.ext
    · simp [zOfInt]; ring
    · simp [zOfInt]; ring
  have hne : ∀ u : ℤ × ℤ, u ≠ (0, 0) →
      (a.1 * u.1 + a.2 * u.2, a.1 * u.2 - a.2 * u.1) ≠ (0, 0) := by
    intro u hu heq
    have hz : ((‖zOfInt a‖ ^ 2 : ℝ) : ℂ) * (zOfInt u / zOfInt a) = 0 :=
      (hmul u).symm.trans ((congrArg zOfInt heq).trans (by simp [zOfInt]))
    have h0 : zOfInt u / zOfInt a = 0 :=
      (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hnorm.ne')
    exact zOfInt_ne_zero hu (div_eq_zero_iff.mp h0 |>.resolve_right hza)
  have hccw : ∀ u : ℤ × ℤ, PlanarPacking.ccwAngle (zOfInt a) (zOfInt u) =
      PlanarPacking.ccwAngle 1 (zOfInt (a.1 * u.1 + a.2 * u.2, a.1 * u.2 - a.2 * u.1)) := by
    intro u
    have hdiv : zOfInt u / zOfInt a =
        zOfInt (a.1 * u.1 + a.2 * u.2, a.1 * u.2 - a.2 * u.1) /
          (((‖zOfInt a‖ ^ 2 : ℝ) : ℂ) * 1) := by
      rw [hmul u, mul_one]
      exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hnorm.ne')).symm
    have hsm := PlanarPacking.ccwAngle_pos_smul hnorm zero_lt_one (1 : ℂ)
      (zOfInt (a.1 * u.1 + a.2 * u.2, a.1 * u.2 - a.2 * u.1))
    rw [Complex.ofReal_one, one_mul, ← PlanarPacking.ccwAngle_eq_of_div_eq hdiv] at hsm
    exact hsm
  rw [hccw b, hccw c]
  exact ccwAngle_one_lt_of_angleLess (hne b hb) (hne c hc) h

end AngleHelpers

/-! ### 2. Open-Segment Separation and Bent Outer Boundary Arc -/

section SegmentHelpers

/-- Integer cross product `u₁ v₂ - u₂ v₁`. -/
def crossInt (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Boolean check that two closed/open 1D integer intervals `[p₁, q₁]` and `[p₂, q₂]` have
disjoint interiors (with non-degenerate open end strictly separated). -/
def disjoint1D (p₁ q₁ p₂ q₂ : ℕ) : Bool :=
  max p₁ q₁ < min p₂ q₂ || (max p₁ q₁ == min p₂ q₂ && (p₁ != q₁ || p₂ != q₂))

/-- Boolean certificate that open segments `(p₁, q₁)` and `(p₂, q₂)` are disjoint. -/
def segSep (p₁ q₁ p₂ q₂ : ℕ × ℕ) : Bool :=
  let a₁ : ℤ × ℤ := ((q₁.1 : ℤ) - p₁.1, (q₁.2 : ℤ) - p₁.2)
  let b₁ : ℤ × ℤ := ((p₂.1 : ℤ) - p₁.1, (p₂.2 : ℤ) - p₁.2)
  let c₁ : ℤ × ℤ := ((q₂.1 : ℤ) - p₁.1, (q₂.2 : ℤ) - p₁.2)
  let x₁ := crossInt a₁ b₁
  let y₁ := crossInt a₁ c₁
  let a₂ : ℤ × ℤ := ((q₂.1 : ℤ) - p₂.1, (q₂.2 : ℤ) - p₂.2)
  let b₂ : ℤ × ℤ := ((p₁.1 : ℤ) - p₂.1, (p₁.2 : ℤ) - p₂.2)
  let c₂ : ℤ × ℤ := ((q₁.1 : ℤ) - p₂.1, (q₁.2 : ℤ) - p₂.2)
  let x₂ := crossInt a₂ b₂
  let y₂ := crossInt a₂ c₂
  (0 ≤ x₁ && 0 ≤ y₁ && (0 < x₁ || 0 < y₁)) ||
  (x₁ ≤ 0 && y₁ ≤ 0 && (x₁ < 0 || y₁ < 0)) ||
  (0 ≤ x₂ && 0 ≤ y₂ && (0 < x₂ || 0 < y₂)) ||
  (x₂ ≤ 0 && y₂ ≤ 0 && (x₂ < 0 || y₂ < 0)) ||
  disjoint1D p₁.1 q₁.1 p₂.1 q₂.1 || disjoint1D p₂.1 q₂.1 p₁.1 q₁.1 ||
  disjoint1D p₁.2 q₁.2 p₂.2 q₂.2 || disjoint1D p₂.2 q₂.2 p₁.2 q₁.2

/-- Boolean certificate that integer vertex `w` does not lie on open segment `(p, q)`. -/
def ptNotOnSeg (w p q : ℕ × ℕ) : Bool :=
  crossInt ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) ((w.1 : ℤ) - p.1, (w.2 : ℤ) - p.2) != 0 ||
  (p.1 != q.1 && (w.1 ≤ min p.1 q.1 || max p.1 q.1 ≤ w.1)) ||
  (p.2 != q.2 && (w.2 ≤ min p.2 q.2 || max p.2 q.2 ≤ w.2))

private lemma cross_open_seg_contra {a b s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (heq : (1 - s) * a + s * b = 0)
    (h : (0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b)) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ (a < 0 ∨ b < 0))) : False := by
  rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;> rcases hab with ha' | hb' <;> nlinarith

private lemma seg_re_im {p q : ℕ × ℕ} {z : ℂ} {s : ℝ}
    (hz : (1 - s) • (zOfInt (p.1, p.2)) + s • (zOfInt (q.1, q.2)) = z) :
    z.re = (1 - s) * (p.1 : ℝ) + s * (q.1 : ℝ) ∧
    z.im = (1 - s) * (p.2 : ℝ) + s * (q.2 : ℝ) := by
  rw [← hz]
  constructor
  · simp [zOfInt, Complex.real_smul]
  · simp [zOfInt, Complex.real_smul]

/-- Soundness of `ptNotOnSeg`: `w` cannot lie in the open segment `(p, q)`. -/
theorem not_mem_open_seg_of_ptNotOnSeg {w p q : ℕ × ℕ}
    (h : ptNotOnSeg w p q = true) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {z : ℂ} (hz : (1 - s) • zOfInt (p.1, p.2) + s • zOfInt (q.1, q.2) = z)
    (hw : z = zOfInt (w.1, w.2)) : False := by
  have hxy := seg_re_im hz
  rw [hw] at hxy
  have hwx : (w.1 : ℝ) = (1 - s) * (p.1 : ℝ) + s * (q.1 : ℝ) := by simpa [zOfInt] using hxy.1
  have hwy : (w.2 : ℝ) = (1 - s) * (p.2 : ℝ) + s * (q.2 : ℝ) := by simpa [zOfInt] using hxy.2
  have open_bound : ∀ a b c : ℕ, a ≠ b → (c : ℝ) = (1 - s) * (a : ℝ) + s * (b : ℝ) →
      ¬ (c ≤ min a b ∨ max a b ≤ c) := by
    intro a b c hab hc hbd
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have haR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
      rcases hbd with hle | hle
      · rw [min_eq_left hlt.le] at hle
        have : (c : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hle
        nlinarith
      · rw [max_eq_right hlt.le] at hle
        have : (b : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hle
        nlinarith
    · have hbR : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hgt
      rcases hbd with hle | hle
      · rw [min_eq_right hgt.le] at hle
        have : (c : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hle
        nlinarith
      · rw [max_eq_left hgt.le] at hle
        have : (a : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hle
        nlinarith
  dsimp [ptNotOnSeg] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with (hcr | ⟨hxne, hxb⟩) | ⟨hyne, hyb⟩
  · have hcrR : (((q.1 : ℤ) - p.1) * ((w.2 : ℤ) - p.2) -
        ((q.2 : ℤ) - p.2) * ((w.1 : ℤ) - p.1) : ℝ) ≠ 0 := by exact_mod_cast hcr
    have h0 : ((q.1 : ℝ) - p.1) * ((w.2 : ℝ) - p.2) -
        ((q.2 : ℝ) - p.2) * ((w.1 : ℝ) - p.1) = 0 := by rw [hwx, hwy]; ring
    exact hcrR (by push_cast; exact h0)
  · exact open_bound p.1 q.1 w.1 hxne hwx hxb
  · exact open_bound p.2 q.2 w.2 hyne hwy hyb

private lemma not_both_seg1D {p₁ q₁ p₂ q₂ : ℕ} {r s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hl : disjoint1D p₁ q₁ p₂ q₂ = true)
    (h1 : r = (1 - s) * (p₁ : ℝ) + s * (q₁ : ℝ))
    (h2 : r = (1 - t) * (p₂ : ℝ) + t * (q₂ : ℝ)) : False := by
  dsimp [disjoint1D] at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hl
  have bnd : ∀ {a b : ℕ} {u : ℝ}, 0 < u → u < 1 →
      r = (1 - u) * (a : ℝ) + u * (b : ℝ) →
      ((min a b : ℕ) : ℝ) ≤ r ∧ r ≤ ((max a b : ℕ) : ℝ) ∧
        (a ≠ b → ((min a b : ℕ) : ℝ) < r ∧ r < ((max a b : ℕ) : ℝ)) := by
    intro a b u hu0 hu1 hr
    refine ⟨?_, ?_, fun hab ↦ ?_⟩
    · have ha : ((min a b : ℕ) : ℝ) ≤ a := Nat.cast_le.mpr (min_le_left _ _)
      have hb : ((min a b : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr (min_le_right _ _)
      nlinarith
    · have ha : (a : ℝ) ≤ ((max a b : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hb : (b : ℝ) ≤ ((max a b : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      nlinarith
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        have : (a : ℝ) < b := Nat.cast_lt.mpr hlt; exact ⟨by nlinarith, by nlinarith⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        have : (b : ℝ) < a := Nat.cast_lt.mpr hgt; exact ⟨by nlinarith, by nlinarith⟩
  have b1 := bnd hs0 hs1 h1
  have b2 := bnd ht0 ht1 h2
  rcases hl with hlt | ⟨heq, hp1 | hp2⟩
  · have : ((max p₁ q₁ : ℕ) : ℝ) < ((min p₂ q₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    linarith [b1.2.1, b2.1]
  · have : ((max p₁ q₁ : ℕ) : ℝ) = ((min p₂ q₂ : ℕ) : ℝ) := congrArg Nat.cast heq
    linarith [(b1.2.2 hp1).2, b2.1]
  · have : ((max p₁ q₁ : ℕ) : ℝ) = ((min p₂ q₂ : ℕ) : ℝ) := congrArg Nat.cast heq
    linarith [b1.2.1, (b2.2.2 hp2).1]

/-- Soundness of `segSep`: open segments `(p₁, q₁)` and `(p₂, q₂)` cannot meet. -/
theorem disjoint_open_seg_of_segSep {p₁ q₁ p₂ q₂ : ℕ × ℕ}
    (h : segSep p₁ q₁ p₂ q₂ = true) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) {z : ℂ}
    (hz1 : (1 - s) • zOfInt (p₁.1, p₁.2) + s • zOfInt (q₁.1, q₁.2) = z)
    (hz2 : (1 - t) • zOfInt (p₂.1, p₂.2) + t • zOfInt (q₂.1, q₂.2) = z) : False := by
  have hxy1 := seg_re_im hz1
  have hxy2 := seg_re_im hz2
  have cross_zero : ∀ (a₁ b₁ c₁ d₁ : ℕ × ℕ) (u v : ℝ),
      z.re = (1 - u) * (a₁.1 : ℝ) + u * (b₁.1 : ℝ) →
      z.im = (1 - u) * (a₁.2 : ℝ) + u * (b₁.2 : ℝ) →
      z.re = (1 - v) * (c₁.1 : ℝ) + v * (d₁.1 : ℝ) →
      z.im = (1 - v) * (c₁.2 : ℝ) + v * (d₁.2 : ℝ) →
      (1 - v) * (crossInt ((b₁.1 : ℤ) - a₁.1, (b₁.2 : ℤ) - a₁.2)
          ((c₁.1 : ℤ) - a₁.1, (c₁.2 : ℤ) - a₁.2) : ℝ) +
        v * (crossInt ((b₁.1 : ℤ) - a₁.1, (b₁.2 : ℤ) - a₁.2)
          ((d₁.1 : ℤ) - a₁.1, (d₁.2 : ℤ) - a₁.2) : ℝ) = 0 := by
    intro a₁ b₁ c₁ d₁ u v hxa hya hxc hyc
    have hx : (1 - v) * ((c₁.1 : ℝ) - a₁.1) + v * ((d₁.1 : ℝ) - a₁.1) =
        u * ((b₁.1 : ℝ) - a₁.1) := by linarith
    have hy : (1 - v) * ((c₁.2 : ℝ) - a₁.2) + v * ((d₁.2 : ℝ) - a₁.2) =
        u * ((b₁.2 : ℝ) - a₁.2) := by linarith
    dsimp [crossInt]
    push_cast
    calc (1 - v) * (((b₁.1 : ℝ) - a₁.1) * ((c₁.2 : ℝ) - a₁.2) -
            ((b₁.2 : ℝ) - a₁.2) * ((c₁.1 : ℝ) - a₁.1)) +
          v * (((b₁.1 : ℝ) - a₁.1) * ((d₁.2 : ℝ) - a₁.2) -
            ((b₁.2 : ℝ) - a₁.2) * ((d₁.1 : ℝ) - a₁.1))
        = ((b₁.1 : ℝ) - a₁.1) * ((1 - v) * ((c₁.2 : ℝ) - a₁.2) + v * ((d₁.2 : ℝ) - a₁.2)) -
            ((b₁.2 : ℝ) - a₁.2) * ((1 - v) * ((c₁.1 : ℝ) - a₁.1) + v * ((d₁.1 : ℝ) - a₁.1)) := by
          ring
      _ = 0 := by rw [hx, hy]; ring
  dsimp [segSep] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((h1 | h1') | h2) | h2') | hx1) | hx2) | hy1) | hy2)
  · refine cross_open_seg_contra ht0 ht1 (cross_zero p₁ q₁ p₂ q₂ s t hxy1.1 hxy1.2 hxy2.1 hxy2.2)
      (Or.inl ⟨by exact_mod_cast h1.1.1, by exact_mod_cast h1.1.2,
        h1.2.elim (fun h ↦ Or.inl (by exact_mod_cast h))
          (fun h ↦ Or.inr (by exact_mod_cast h))⟩)
  · refine cross_open_seg_contra ht0 ht1 (cross_zero p₁ q₁ p₂ q₂ s t hxy1.1 hxy1.2 hxy2.1 hxy2.2)
      (Or.inr ⟨by exact_mod_cast h1'.1.1, by exact_mod_cast h1'.1.2,
        h1'.2.elim (fun h ↦ Or.inl (by exact_mod_cast h))
          (fun h ↦ Or.inr (by exact_mod_cast h))⟩)
  · refine cross_open_seg_contra hs0 hs1 (cross_zero p₂ q₂ p₁ q₁ t s hxy2.1 hxy2.2 hxy1.1 hxy1.2)
      (Or.inl ⟨by exact_mod_cast h2.1.1, by exact_mod_cast h2.1.2,
        h2.2.elim (fun h ↦ Or.inl (by exact_mod_cast h))
          (fun h ↦ Or.inr (by exact_mod_cast h))⟩)
  · refine cross_open_seg_contra hs0 hs1 (cross_zero p₂ q₂ p₁ q₁ t s hxy2.1 hxy2.2 hxy1.1 hxy1.2)
      (Or.inr ⟨by exact_mod_cast h2'.1.1, by exact_mod_cast h2'.1.2,
        h2'.2.elim (fun h ↦ Or.inl (by exact_mod_cast h))
          (fun h ↦ Or.inr (by exact_mod_cast h))⟩)
  · exact not_both_seg1D hs0 hs1 ht0 ht1 hx1 hxy1.1 hxy2.1
  · exact not_both_seg1D ht0 ht1 hs0 hs1 hx2 hxy2.1 hxy1.1
  · exact not_both_seg1D hs0 hs1 ht0 ht1 hy1 hxy1.2 hxy2.2
  · exact not_both_seg1D ht0 ht1 hs0 hs1 hy2 hxy2.2 hxy1.2

/-- Two-segment outer arc `I → 1 + I → 1` forming the top and right edges of `[0, 1]^2`. -/
noncomputable def bentPoly12 : PolygonalPath :=
  polyAppend (PolygonalPath.ofPair Complex.I (1 + Complex.I))
    (PolygonalPath.ofPair (1 + Complex.I) 1)

theorem bentPoly12_pts : bentPoly12.pts = [Complex.I, 1 + Complex.I, 1] := by
  rw [bentPoly12, polyAppend_pts]; rfl
theorem bentPoly12_start : bentPoly12.start = Complex.I := by simp [bentPoly12]
theorem bentPoly12_finish : bentPoly12.finish = 1 := by simp [bentPoly12]

theorem bentPoly12_isSimple : bentPoly12.IsSimple := by
  refine isSimple_polyAppend
    (PolygonalPath.isSimple_ofPair (fun h ↦ by simpa using congrArg Complex.re h))
    (PolygonalPath.isSimple_ofPair (fun h ↦ by simpa using congrArg Complex.im h))
    rfl ?_
  ext z
  simp only [PolygonalPath.trace_ofPair, Set.mem_inter_iff, Set.mem_singleton_iff,
    segment_eq_image, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨⟨s, _, rfl⟩, ⟨t, _, ht⟩⟩
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im] at hre him
    apply Complex.ext <;> simp; linarith
  · rintro rfl
    exact ⟨⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩

theorem bentPoly12_trace :
    bentPoly12.trace = segment ℝ Complex.I (1 + Complex.I) ∪ segment ℝ (1 + Complex.I) 1 := by
  rw [bentPoly12, trace_polyAppend rfl, PolygonalPath.trace_ofPair, PolygonalPath.trace_ofPair]

theorem bentPoly12_open_sum_gt_one {z : ℂ} (hz : z ∈ bentPoly12.trace)
    (hzI : z ≠ Complex.I) (hz1 : z ≠ 1) : 1 < z.re + z.im := by
  rw [bentPoly12_trace] at hz
  rcases hz with hz' | hz' <;> rw [segment_eq_image] at hz' <;> rcases hz' with ⟨s, hs, rfl⟩
  · have hs0 : s ≠ 0 := fun h0 ↦ hzI (by simp [h0])
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    linarith
  · have hs1 : s ≠ 1 := fun h1 ↦ hz1 (by simp [h1])
    have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    linarith

theorem bentPoly12_subset_unitSquare : bentPoly12.trace ⊆ unitSquare := by
  rw [bentPoly12_trace]
  intro z hz
  rcases hz with h | h <;> rw [segment_eq_image] at h <;> rcases h with ⟨s, hs, rfl⟩
  · rw [TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc, Set.mem_Icc]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · rw [TopologicalSpace.mem_unitSquare_iff, Set.mem_Icc, Set.mem_Icc]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

end SegmentHelpers

end Papers.arxiv_2101_00966
