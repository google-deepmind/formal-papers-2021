module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic

/-!
# Algebraic Box-Vertex Soundness and `mesh_025` Exclusion Lemmas

This module develops pure algebraic concavity, hyper-rectangle vertex soundness, integer-grid
bridge lemmas, and `mesh_025` exclusion bounds for `arXiv:2104.10005v4` under standard Lean axioms,
using zero calculus:

- **Pure-algebraic concavity**: `sqrt_one_sub_sq_concave_3d`, `sqrt_one_sub_sq_concave_2d`, and
  `sqrt_one_sub_sq_concave_1d`, proved via Cauchy–Schwarz on `ℝ⁴` in squared form.
- **2D and 3D box-vertex soundness**: `box2_one_sub_sq_pos`, `box3_one_sub_sq_pos`,
  `box2_affine_div_sqrt_le`, `box2_affine_div_sqrt_neg`, `box3_affine_div_sqrt_le`, and
  `box3_affine_div_sqrt_neg`, lifting 4-corner and 8-corner inequalities to arbitrary points inside
  axis-aligned boxes.
- **Integer-to-real bridges**: `div_sqrt_le_of_int_sq`, `checkRatioInt`, `ceilRatioInt`, and
  their soundness lemmas for `decide +kernel` certification.
- **`mesh_025` exclusion-to-`a₄` upper bounds**: `a4_lt_one_sub_of_small_gap`,
  `a4_lt_one_sub_of_box3_bound`, and `box3_gap_le_of_int`.
-/

public section

namespace Papers.arxiv_2104_10005

/-! ### Concavity of `√(1 - ‖p‖²)` in 1D, 2D, and 3D -/

/-- Pure algebraic concavity of `p ↦ √(1 - ‖p‖²)` on the closed Euclidean unit ball in `ℝ³`. -/
theorem sqrt_one_sub_sq_concave_3d {u₁ u₂ u₃ v₁ v₂ v₃ t : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 ≤ 1) (hv : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) +
        t * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) ≤
      Real.sqrt (1 - ((1 - t) * u₁ + t * v₁) ^ 2 -
        ((1 - t) * u₂ + t * v₂) ^ 2 - ((1 - t) * u₃ + t * v₃) ^ 2) := by
  set su := Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2)
  set sv := Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)
  have hsu : su ^ 2 = 1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2 := Real.sq_sqrt (by linarith)
  have hsv : sv ^ 2 = 1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2 := Real.sq_sqrt (by linarith)
  have hcs : (u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + su * sv) ^ 2 ≤
      (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + su ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + sv ^ 2) := by
    have hsum :
        0 ≤ (u₁ * v₂ - u₂ * v₁) ^ 2 + (u₁ * v₃ - u₃ * v₁) ^ 2 +
            (u₂ * v₃ - u₃ * v₂) ^ 2 + (u₁ * sv - su * v₁) ^ 2 +
            (u₂ * sv - su * v₂) ^ 2 + (u₃ * sv - su * v₃) ^ 2 := by positivity
    linarith
  have hnorm_u : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + su ^ 2 = 1 := by linarith
  have hnorm_v : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 + sv ^ 2 = 1 := by linarith
  rw [hnorm_u, hnorm_v, mul_one] at hcs
  have hdot : u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + su * sv ≤ 1 := by nlinarith
  have hdiff :
      (1 - ((1 - t) * u₁ + t * v₁) ^ 2 - ((1 - t) * u₂ + t * v₂) ^ 2 -
          ((1 - t) * u₃ + t * v₃) ^ 2) -
        ((1 - t) * su + t * sv) ^ 2 =
      2 * t * (1 - t) * (1 - (u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + su * sv)) := by
    linear_combination -(1 - t) ^ 2 * hnorm_u - t ^ 2 * hnorm_v
  have hnonneg : 0 ≤ 2 * t * (1 - t) * (1 - (u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + su * sv)) := by
    have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hdot' : 0 ≤ 1 - (u₁ * v₁ + u₂ * v₂ + u₃ * v₃ + su * sv) := sub_nonneg.mpr hdot
    positivity
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Pure algebraic concavity of `p ↦ √(1 - ‖p‖²)` on the closed Euclidean unit disk in `ℝ²`. -/
theorem sqrt_one_sub_sq_concave_2d {u₁ u₂ v₁ v₂ t : ℝ}
    (hu : u₁ ^ 2 + u₂ ^ 2 ≤ 1) (hv : v₁ ^ 2 + v₂ ^ 2 ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2) + t * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2) ≤
      Real.sqrt (1 - ((1 - t) * u₁ + t * v₁) ^ 2 - ((1 - t) * u₂ + t * v₂) ^ 2) := by
  have h3 := sqrt_one_sub_sq_concave_3d (u₁ := u₁) (u₂ := u₂) (u₃ := 0)
    (v₁ := v₁) (v₂ := v₂) (v₃ := 0) (by linarith) (by linarith) ht0 ht1
  simpa using h3

/-- Pure algebraic concavity of `x ↦ √(1 - x²)` on `[-1, 1]`. -/
theorem sqrt_one_sub_sq_concave_1d {u v t : ℝ}
    (hu : u ^ 2 ≤ 1) (hv : v ^ 2 ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (1 - u ^ 2) + t * Real.sqrt (1 - v ^ 2) ≤
      Real.sqrt (1 - ((1 - t) * u + t * v) ^ 2) := by
  have h2 := sqrt_one_sub_sq_concave_2d (u₁ := u) (u₂ := 0) (v₁ := v) (v₂ := 0)
    (by linarith) (by linarith) ht0 ht1
  simpa using h2

/-! ### 2D and 3D Box-Vertex Soundness Lemmas -/

private theorem exists_convex_combo {l a u : ℝ} (hla : l ≤ a) (hau : a ≤ u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = (1 - t) * l + t * u := by
  by_cases hlu : u = l
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith
  · have hpos : 0 < u - l := lt_of_le_of_ne (sub_nonneg.mpr (le_trans hla hau)) (fun h ↦
      hlu (sub_eq_zero.mp h.symm))
    refine ⟨(a - l) / (u - l), div_nonneg (sub_nonneg.mpr hla) hpos.le, ?_, ?_⟩
    · rw [div_le_one hpos]
      linarith
    · field_simp
      ring

/-- Any point inside a 3D box whose 8 corners lie in the open unit ball also lies in the open unit
ball. -/
theorem box3_one_sub_sq_pos {l₁ u₁ l₂ u₂ l₃ u₃ a₁ a₂ a₃ : ℝ}
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (ha₃ : l₃ ≤ a₃) (hb₃ : a₃ ≤ u₃)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      ∀ z, z = l₃ ∨ z = u₃ → x ^ 2 + y ^ 2 + z ^ 2 < 1) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 := by
  have hsq : ∀ {l a u : ℝ}, l ≤ a → a ≤ u → ∃ v, (v = l ∨ v = u) ∧ a ^ 2 ≤ v ^ 2 := by
    intro l a u hla hau
    rcases le_total a 0 with ha0 | ha0
    · exact ⟨l, Or.inl rfl, by nlinarith⟩
    · exact ⟨u, Or.inr rfl, by nlinarith⟩
  obtain ⟨x, hx, hax⟩ := hsq ha₁ hb₁
  obtain ⟨y, hy, hay⟩ := hsq ha₂ hb₂
  obtain ⟨z, hz, haz⟩ := hsq ha₃ hb₃
  have hxyz := hball x hx y hy z hz
  linarith

/-- Any point inside a 2D box whose 4 corners lie in the open unit disk also lies in the open unit
disk. -/
theorem box2_one_sub_sq_pos {l₁ u₁ l₂ u₂ a₁ a₂ : ℝ}
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ → x ^ 2 + y ^ 2 < 1) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 := by
  have h3 := box3_one_sub_sq_pos (l₃ := 0) (u₃ := 0) (a₃ := 0)
    ha₁ hb₁ ha₂ hb₂ le_rfl le_rfl (fun x hx y hy z hz ↦ by
      rcases hz with rfl | rfl <;> simpa using hball x hx y hy)
  linarith

private theorem seg3_affine_le_sqrt {c0 c1 c2 c3 t : ℝ} (ht : 0 ≤ t)
    {u₁ u₂ u₃ v₁ v₂ v₃ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu_ball : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 < 1) (hv_ball : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 < 1)
    (hu : c0 + c1 * u₁ + c2 * u₂ + c3 * u₃ ≤ t * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2))
    (hv : c0 + c1 * v₁ + c2 * v₂ + c3 * v₃ ≤ t * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) :
    ((1 - s) * u₁ + s * v₁) ^ 2 + ((1 - s) * u₂ + s * v₂) ^ 2 +
        ((1 - s) * u₃ + s * v₃) ^ 2 < 1 ∧
      c0 + c1 * ((1 - s) * u₁ + s * v₁) + c2 * ((1 - s) * u₂ + s * v₂) +
          c3 * ((1 - s) * u₃ + s * v₃) ≤
        t * Real.sqrt (1 - ((1 - s) * u₁ + s * v₁) ^ 2 -
          ((1 - s) * u₂ + s * v₂) ^ 2 - ((1 - s) * u₃ + s * v₃) ^ 2) := by
  have hconc := sqrt_one_sub_sq_concave_3d hu_ball.le hv_ball.le hs0 hs1
  have hsqrt_u : 0 < Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsqrt_v : 0 < Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsqrt_pos :
      0 < Real.sqrt (1 - ((1 - s) * u₁ + s * v₁) ^ 2 -
        ((1 - s) * u₂ + s * v₂) ^ 2 - ((1 - s) * u₃ + s * v₃) ^ 2) := by
    have hpos_comb :
        0 < (1 - s) * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) +
          s * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2) := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simpa using hsqrt_u
      · have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        nlinarith
    exact lt_of_lt_of_le hpos_comb hconc
  have hrad_pos :
      0 < 1 - ((1 - s) * u₁ + s * v₁) ^ 2 -
        ((1 - s) * u₂ + s * v₂) ^ 2 - ((1 - s) * u₃ + s * v₃) ^ 2 :=
    Real.sqrt_pos.mp hsqrt_pos
  refine ⟨by linarith, ?_⟩
  have haff :
      c0 + c1 * ((1 - s) * u₁ + s * v₁) + c2 * ((1 - s) * u₂ + s * v₂) +
          c3 * ((1 - s) * u₃ + s * v₃) =
        (1 - s) * (c0 + c1 * u₁ + c2 * u₂ + c3 * u₃) +
          s * (c0 + c1 * v₁ + c2 * v₂ + c3 * v₃) := by ring
  rw [haff]
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  calc
    (1 - s) * (c0 + c1 * u₁ + c2 * u₂ + c3 * u₃) +
        s * (c0 + c1 * v₁ + c2 * v₂ + c3 * v₃)
      ≤ (1 - s) * (t * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2)) +
          s * (t * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) := by gcongr
    _ = t * ((1 - s) * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) +
          s * Real.sqrt (1 - v₁ ^ 2 - v₂ ^ 2 - v₃ ^ 2)) := by ring
    _ ≤ t * Real.sqrt (1 - ((1 - s) * u₁ + s * v₁) ^ 2 -
          ((1 - s) * u₂ + s * v₂) ^ 2 - ((1 - s) * u₃ + s * v₃) ^ 2) :=
        mul_le_mul_of_nonneg_left hconc ht

/-- 3D (8-vertex) affine-over-sqrt box soundness lemma: if `t ≥ 0` and all 8 corners of
`[l₁, u₁] × [l₂, u₂] × [l₃, u₃]` lie in the open unit ball and satisfy
`L(x, y, z) ≤ t * √(1 - x² - y² - z²)`, then every `(a₁, a₂, a₃)` in the box satisfies
`0 < 1 - a₁² - a₂² - a₃²` and `L(a₁, a₂, a₃) / √(1 - a₁² - a₂² - a₃²) ≤ t`. -/
theorem box3_affine_div_sqrt_le {c0 c1 c2 c3 l₁ u₁ l₂ u₂ l₃ u₃ t a₁ a₂ a₃ : ℝ}
    (ht : 0 ≤ t)
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (ha₃ : l₃ ≤ a₃) (hb₃ : a₃ ≤ u₃)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      ∀ z, z = l₃ ∨ z = u₃ → x ^ 2 + y ^ 2 + z ^ 2 < 1)
    (hcorner : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      ∀ z, z = l₃ ∨ z = u₃ →
        c0 + c1 * x + c2 * y + c3 * z ≤ t * Real.sqrt (1 - x ^ 2 - y ^ 2 - z ^ 2)) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 ∧
      (c0 + c1 * a₁ + c2 * a₂ + c3 * a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ≤ t := by
  obtain ⟨s₁, hs₁0, hs₁1, rfl⟩ := exists_convex_combo ha₁ hb₁
  obtain ⟨s₂, hs₂0, hs₂1, rfl⟩ := exists_convex_combo ha₂ hb₂
  obtain ⟨s₃, hs₃0, hs₃1, rfl⟩ := exists_convex_combo ha₃ hb₃
  have hx : ∀ y, y = l₂ ∨ y = u₂ → ∀ z, z = l₃ ∨ z = u₃ →
      ((1 - s₁) * l₁ + s₁ * u₁) ^ 2 + y ^ 2 + z ^ 2 < 1 ∧
        c0 + c1 * ((1 - s₁) * l₁ + s₁ * u₁) + c2 * y + c3 * z ≤
          t * Real.sqrt (1 - ((1 - s₁) * l₁ + s₁ * u₁) ^ 2 - y ^ 2 - z ^ 2) := by
    intro y hy z hz
    have h := seg3_affine_le_sqrt (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) ht hs₁0 hs₁1
      (hball l₁ (Or.inl rfl) y hy z hz) (hball u₁ (Or.inr rfl) y hy z hz)
      (hcorner l₁ (Or.inl rfl) y hy z hz) (hcorner u₁ (Or.inr rfl) y hy z hz)
    have hy' : (1 - s₁) * y + s₁ * y = y := by ring
    have hz' : (1 - s₁) * z + s₁ * z = z := by ring
    rwa [hy', hz'] at h
  have hy : ∀ z, z = l₃ ∨ z = u₃ →
      ((1 - s₁) * l₁ + s₁ * u₁) ^ 2 + ((1 - s₂) * l₂ + s₂ * u₂) ^ 2 + z ^ 2 < 1 ∧
        c0 + c1 * ((1 - s₁) * l₁ + s₁ * u₁) + c2 * ((1 - s₂) * l₂ + s₂ * u₂) + c3 * z ≤
          t * Real.sqrt (1 - ((1 - s₁) * l₁ + s₁ * u₁) ^ 2 -
            ((1 - s₂) * l₂ + s₂ * u₂) ^ 2 - z ^ 2) := by
    intro z hz
    have h0 := hx l₂ (Or.inl rfl) z hz
    have h1 := hx u₂ (Or.inr rfl) z hz
    have h := seg3_affine_le_sqrt (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) ht hs₂0 hs₂1
      h0.1 h1.1 h0.2 h1.2
    have hax : (1 - s₂) * ((1 - s₁) * l₁ + s₁ * u₁) + s₂ * ((1 - s₁) * l₁ + s₁ * u₁) =
        (1 - s₁) * l₁ + s₁ * u₁ := by ring
    have haz : (1 - s₂) * z + s₂ * z = z := by ring
    rwa [hax, haz] at h
  have h0 := hy l₃ (Or.inl rfl)
  have h1 := hy u₃ (Or.inr rfl)
  have hxyz := seg3_affine_le_sqrt (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) ht hs₃0 hs₃1
    h0.1 h1.1 h0.2 h1.2
  have hax : (1 - s₃) * ((1 - s₁) * l₁ + s₁ * u₁) + s₃ * ((1 - s₁) * l₁ + s₁ * u₁) =
      (1 - s₁) * l₁ + s₁ * u₁ := by ring
  have hay : (1 - s₃) * ((1 - s₂) * l₂ + s₂ * u₂) + s₃ * ((1 - s₂) * l₂ + s₂ * u₂) =
      (1 - s₂) * l₂ + s₂ * u₂ := by ring
  rw [hax, hay] at hxyz
  have hrad_pos :
      0 < 1 - ((1 - s₁) * l₁ + s₁ * u₁) ^ 2 -
        ((1 - s₂) * l₂ + s₂ * u₂) ^ 2 - ((1 - s₃) * l₃ + s₃ * u₃) ^ 2 := by linarith [hxyz.1]
  refine ⟨hrad_pos, ?_⟩
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mpr hxyz.2

/-- 3D (8-vertex) affine-over-sqrt strict negativity lemma on a box. -/
theorem box3_affine_div_sqrt_neg {c0 c1 c2 c3 l₁ u₁ l₂ u₂ l₃ u₃ a₁ a₂ a₃ : ℝ}
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (ha₃ : l₃ ≤ a₃) (hb₃ : a₃ ≤ u₃)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      ∀ z, z = l₃ ∨ z = u₃ → x ^ 2 + y ^ 2 + z ^ 2 < 1)
    (hcorner : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      ∀ z, z = l₃ ∨ z = u₃ → c0 + c1 * x + c2 * y + c3 * z < 0) :
    (c0 + c1 * a₁ + c2 * a₂ + c3 * a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) < 0 := by
  have hlin : ∀ {c l a u : ℝ}, l ≤ a → a ≤ u → ∃ v, (v = l ∨ v = u) ∧ c * a ≤ c * v := by
    intro c l a u hla hau
    rcases le_total c 0 with hc | hc
    · exact ⟨l, Or.inl rfl, mul_le_mul_of_nonpos_left hla hc⟩
    · exact ⟨u, Or.inr rfl, mul_le_mul_of_nonneg_left hau hc⟩
  obtain ⟨x, hx, hcx⟩ := hlin (c := c1) ha₁ hb₁
  obtain ⟨y, hy, hcy⟩ := hlin (c := c2) ha₂ hb₂
  obtain ⟨z, hz, hcz⟩ := hlin (c := c3) ha₃ hb₃
  have hnum : c0 + c1 * a₁ + c2 * a₂ + c3 * a₃ < 0 := by linarith [hcorner x hx y hy z hz]
  have hden : 0 < Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) :=
    Real.sqrt_pos.mpr (box3_one_sub_sq_pos ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hball)
  exact div_neg_of_neg_of_pos hnum hden

/-- 2D (4-vertex) affine-over-sqrt box soundness lemma: if `t ≥ 0` and all 4 corners of
`[l₁, u₁] × [l₂, u₂]` lie in the open unit disk and satisfy `L(x, y) ≤ t * √(1 - x² - y²)`,
then every `(a₁, a₂)` in the box satisfies `0 < 1 - a₁² - a₂²` and
`L(a₁, a₂) / √(1 - a₁² - a₂²) ≤ t`. -/
theorem box2_affine_div_sqrt_le {c0 c1 c2 l₁ u₁ l₂ u₂ t a₁ a₂ : ℝ}
    (ht : 0 ≤ t)
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ → x ^ 2 + y ^ 2 < 1)
    (hcorner : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ →
      c0 + c1 * x + c2 * y ≤ t * Real.sqrt (1 - x ^ 2 - y ^ 2)) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 ∧
      (c0 + c1 * a₁ + c2 * a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) ≤ t := by
  have h3 := box3_affine_div_sqrt_le (c3 := 0) (l₃ := 0) (u₃ := 0) (a₃ := 0)
    ht ha₁ hb₁ ha₂ hb₂ le_rfl le_rfl
    (fun x hx y hy z hz ↦ by rcases hz with rfl | rfl <;> simpa using hball x hx y hy)
    (fun x hx y hy z hz ↦ by rcases hz with rfl | rfl <;> simpa using hcorner x hx y hy)
  simpa using h3

/-- 2D (4-vertex) affine-over-sqrt strict negativity lemma on a box. -/
theorem box2_affine_div_sqrt_neg {c0 c1 c2 l₁ u₁ l₂ u₂ a₁ a₂ : ℝ}
    (ha₁ : l₁ ≤ a₁) (hb₁ : a₁ ≤ u₁) (ha₂ : l₂ ≤ a₂) (hb₂ : a₂ ≤ u₂)
    (hball : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ → x ^ 2 + y ^ 2 < 1)
    (hcorner : ∀ x, x = l₁ ∨ x = u₁ → ∀ y, y = l₂ ∨ y = u₂ → c0 + c1 * x + c2 * y < 0) :
    (c0 + c1 * a₁ + c2 * a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) < 0 := by
  have h3 := box3_affine_div_sqrt_neg (c3 := 0) (l₃ := 0) (u₃ := 0) (a₃ := 0)
    ha₁ hb₁ ha₂ hb₂ le_rfl le_rfl
    (fun x hx y hy z hz ↦ by rcases hz with rfl | rfl <;> simpa using hball x hx y hy)
    (fun x hx y hy z hz ↦ by rcases hz with rfl | rfl <;> simpa using hcorner x hx y hy)
  simpa using h3

/-! ### Pure-Integer-to-Real Bridge Lemmas for `decide +kernel` -/

/-- Bridges a pure integer squared check on `num / (c * M)` and `rad / M²` to the real vertex
inequality `num / (c * M) ≤ (k / 200) * √(rad / M²)`. -/
theorem div_sqrt_le_of_int_sq {num rad : ℤ} {c M k : ℕ}
    (hc : 0 < c) (hM : 0 < M) (hrad : 0 < rad)
    (h : num ≤ 0 ∨ 40000 * num ^ 2 ≤ (k : ℤ) ^ 2 * (c : ℤ) ^ 2 * rad) :
    (num : ℝ) / ((c : ℝ) * (M : ℝ)) ≤
      ((k : ℝ) / 200) * Real.sqrt ((rad : ℝ) / (M : ℝ) ^ 2) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hradR : (0 : ℝ) < (rad : ℝ) := Int.cast_pos.mpr hrad
  have hsqrt : Real.sqrt ((rad : ℝ) / (M : ℝ) ^ 2) = Real.sqrt (rad : ℝ) / (M : ℝ) := by
    rw [Real.sqrt_div hradR.le, Real.sqrt_sq hMR.le]
  rw [hsqrt]
  rcases h with hle0 | hsq
  · have hnumR : (num : ℝ) ≤ 0 := by exact_mod_cast hle0
    have hlhs : (num : ℝ) / ((c : ℝ) * (M : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnumR (by positivity)
    have hrhs : 0 ≤ ((k : ℝ) / 200) * (Real.sqrt (rad : ℝ) / (M : ℝ)) := by positivity
    exact le_trans hlhs hrhs
  · have hsqR :
        (200 * (num : ℝ)) ^ 2 ≤ ((k : ℝ) * (c : ℝ) * Real.sqrt (rad : ℝ)) ^ 2 := by
      have hcast : 40000 * (num : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (c : ℝ) ^ 2 * (rad : ℝ) := by
        exact_mod_cast hsq
      have hsr : Real.sqrt (rad : ℝ) ^ 2 = (rad : ℝ) := Real.sq_sqrt hradR.le
      nlinarith
    have hrhs_nonneg : 0 ≤ (k : ℝ) * (c : ℝ) * Real.sqrt (rad : ℝ) := by positivity
    have hlin : 200 * (num : ℝ) ≤ (k : ℝ) * (c : ℝ) * Real.sqrt (rad : ℝ) := by nlinarith
    have hmul_eq : ((k : ℝ) / 200) * (Real.sqrt (rad : ℝ) / (M : ℝ)) =
        ((k : ℝ) * Real.sqrt (rad : ℝ)) / (200 * (M : ℝ)) := by ring
    rw [hmul_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Decidable pure-integer check for `num / (c * M) ≤ (k / 200) * √(rad / M²)`. -/
@[expose] def checkRatioInt (num : ℤ) (c rad k : ℕ) : Bool :=
  decide (num ≤ 0) || decide (40000 * num ^ 2 ≤ (k : ℤ) ^ 2 * (c : ℤ) ^ 2 * (rad : ℤ))

/-- Definitional equality for `checkRatioInt`. -/
theorem checkRatioInt_def (num : ℤ) (c rad k : ℕ) :
    checkRatioInt num c rad k =
      (decide (num ≤ 0) ||
        decide (40000 * num ^ 2 ≤ (k : ℤ) ^ 2 * (c : ℤ) ^ 2 * (rad : ℤ))) := by
  exact rfl

/-- Boolean characterization of `checkRatioInt`. -/
@[simp, grind =]
theorem checkRatioInt_eq_true_iff (num : ℤ) (c rad k : ℕ) :
    checkRatioInt num c rad k = true ↔
      num ≤ 0 ∨ 40000 * num ^ 2 ≤ (k : ℤ) ^ 2 * (c : ℤ) ^ 2 * (rad : ℤ) := by
  simp [checkRatioInt]

/-- Soundness of `checkRatioInt` in `ℝ`. -/
theorem div_sqrt_le_of_checkRatioInt {num : ℤ} {c M rad k : ℕ}
    (hc : 0 < c) (hM : 0 < M) (hrad : 0 < rad)
    (h : checkRatioInt num c rad k = true) :
    (num : ℝ) / ((c : ℝ) * (M : ℝ)) ≤
      ((k : ℝ) / 200) * Real.sqrt ((rad : ℝ) / (M : ℝ) ^ 2) :=
  div_sqrt_le_of_int_sq hc hM (Nat.cast_pos.mpr hrad)
    (by exact_mod_cast (checkRatioInt_eq_true_iff _ _ _ _).mp h)

/-- Exact integer ceiling `⌈200 * num / (c * √rad)⌉` clamped below at `0`. -/
@[expose] def ceilRatioInt (num : ℤ) (c rad : ℕ) : ℕ :=
  if num ≤ 0 then 0
  else
    let q := 40000 * num.natAbs ^ 2
    let d := c ^ 2 * rad
    let s := Nat.sqrt (q / d)
    if q ≤ s ^ 2 * d then s else s + 1

/-- Definitional equality for `ceilRatioInt`. -/
theorem ceilRatioInt_def (num : ℤ) (c rad : ℕ) :
    ceilRatioInt num c rad =
      if num ≤ 0 then 0
      else
        let q := 40000 * num.natAbs ^ 2
        let d := c ^ 2 * rad
        let s := Nat.sqrt (q / d)
        if q ≤ s ^ 2 * d then s else s + 1 := by
  exact rfl

/-- `ceilRatioInt` always satisfies `checkRatioInt` whenever `0 < c` and `0 < rad`. -/
theorem checkRatioInt_ceilRatioInt {num : ℤ} {c rad : ℕ}
    (hc : 0 < c) (hrad : 0 < rad) :
    checkRatioInt num c rad (ceilRatioInt num c rad) = true := by
  rw [checkRatioInt_eq_true_iff, ceilRatioInt_def]
  split_ifs with hle0
  · exact Or.inl hle0
  · refine Or.inr ?_
    dsimp only
    split_ifs with hq
    · have hq' : 40000 * num.natAbs ^ 2 ≤
          Nat.sqrt (40000 * num.natAbs ^ 2 / (c ^ 2 * rad)) ^ 2 * c ^ 2 * rad := by
        simpa only [mul_assoc] using hq
      have hz : (40000 * (num.natAbs : ℤ) ^ 2) ≤
          (Nat.sqrt (40000 * num.natAbs ^ 2 / (c ^ 2 * rad)) : ℤ) ^ 2 *
            (c : ℤ) ^ 2 * (rad : ℤ) := by exact_mod_cast hq'
      simpa [Int.natAbs_sq] using hz
    · set q := 40000 * num.natAbs ^ 2
      set d := c ^ 2 * rad
      set s := Nat.sqrt (q / d)
      have hd : 0 < d := mul_pos (pow_pos hc 2) hrad
      have hlt : q / d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (q / d)
      have hle_succ : q / d + 1 ≤ (s + 1) ^ 2 := by
        have : (s + 1) ^ 2 = (s + 1) * (s + 1) := sq (s + 1)
        omega
      have hdiv : q < (q / d + 1) * d := by
        have hmod := Nat.div_add_mod q d
        have hrem : q % d < d := Nat.mod_lt q hd
        nlinarith
      have hnat : q ≤ (s + 1) ^ 2 * c ^ 2 * rad := by
        have h1 : q ≤ (s + 1) ^ 2 * d :=
          le_of_lt (lt_of_lt_of_le hdiv (Nat.mul_le_mul_right d hle_succ))
        simpa only [d, mul_assoc] using h1
      have hz : (40000 * (num.natAbs : ℤ) ^ 2) ≤
          ((s + 1 : ℕ) : ℤ) ^ 2 * (c : ℤ) ^ 2 * (rad : ℤ) := by exact_mod_cast hnat
      simpa [q, d, Int.natAbs_sq] using hz

/-- Soundness of `ceilRatioInt` in `ℝ`. -/
theorem div_sqrt_le_ceilRatioInt {num : ℤ} {c M rad : ℕ}
    (hc : 0 < c) (hM : 0 < M) (hrad : 0 < rad) :
    (num : ℝ) / ((c : ℝ) * (M : ℝ)) ≤
      ((ceilRatioInt num c rad : ℝ) / 200) * Real.sqrt ((rad : ℝ) / (M : ℝ) ^ 2) :=
  div_sqrt_le_of_checkRatioInt hc hM hrad (checkRatioInt_ceilRatioInt hc hrad)

/-- Negative integer numerator yields negative real quotient. -/
theorem div_neg_of_int_neg {num : ℤ} {c M : ℕ} (hc : 0 < c) (hM : 0 < M) (h : num < 0) :
    (num : ℝ) / ((c : ℝ) * (M : ℝ)) < 0 :=
  div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h)
    (mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hM))

/-- 2D grid open-unit-disk bridge from integer squares. -/
theorem ball2_lt_one_of_nat_sq {j₁ j₂ M : ℕ} (hM : 0 < M) (h : j₁ ^ 2 + j₂ ^ 2 < M ^ 2) :
    ((j₁ : ℝ) / M) ^ 2 + ((j₂ : ℝ) / M) ^ 2 < 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcast : (j₁ : ℝ) ^ 2 + (j₂ : ℝ) ^ 2 < (M : ℝ) ^ 2 := by exact_mod_cast h
  rw [div_pow, div_pow, ← add_div, div_lt_one (pow_pos hMR 2)]
  exact hcast

/-- 3D grid open-unit-ball bridge from integer squares. -/
theorem ball3_lt_one_of_nat_sq {j₁ j₂ j₃ M : ℕ}
    (hM : 0 < M) (h : j₁ ^ 2 + j₂ ^ 2 + j₃ ^ 2 < M ^ 2) :
    ((j₁ : ℝ) / M) ^ 2 + ((j₂ : ℝ) / M) ^ 2 + ((j₃ : ℝ) / M) ^ 2 < 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcast : (j₁ : ℝ) ^ 2 + (j₂ : ℝ) ^ 2 + (j₃ : ℝ) ^ 2 < (M : ℝ) ^ 2 := by exact_mod_cast h
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_lt_one (pow_pos hMR 2)]
  exact hcast

/-! ### `mesh_025` Exclusion-to-`a₄` Upper-Bound Lemmas -/

private theorem two_mul_one_sub_gt_of_not_lt {a₁ a₂ a₃ a₄ : ℝ}
    (hexcl : ¬ (1 - a₁ - a₃ ≤ a₄ ∧
      ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
        max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
          (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))))
    (hge : 1 - a₁ - a₃ ≤ a₄) :
    (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2) <
      2 * (1 - a₁ - a₂) := by
  have hnot_or : ¬ ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
      max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
        (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2)) :=
    fun h ↦ hexcl ⟨hge, h⟩
  have hlow : a₁ + a₂ + a₃ - 1 < a₄ := by
    by_contra hle; exact hnot_or (Or.inl (Or.inl (not_lt.mp hle)))
  have hhigh : a₄ < 1 - a₁ - a₂ + a₃ := by
    by_contra hle; exact hnot_or (Or.inl (Or.inr (not_lt.mp hle)))
  have hmax_gt : (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2) <
      max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) := by
    by_contra hle; exact hnot_or (Or.inr (not_lt.mp hle))
  exact lt_trans hmax_gt (max_lt (by linarith) (by linarith))

/-- Under the `mesh_025` ordering and exclusion hypotheses, if `1 - a₁ - a₂ ≤ 98 / 1649`, then
`a₄ < 1 - a₁ - a₃`. -/
theorem a4_lt_one_sub_of_small_gap {a₁ a₂ a₃ a₄ : ℝ}
    (ha₄ : 0 < a₄) (ha₄₃ : a₄ ≤ a₃) (ha₃₂ : a₃ ≤ a₂) (ha₂₁ : a₂ ≤ a₁)
    (h12 : a₁ + a₂ < 1)
    (hexcl : ¬ (1 - a₁ - a₃ ≤ a₄ ∧
      ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
        max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
          (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))))
    (hgap : 1 - a₁ - a₂ ≤ 98 / 1649) :
    a₄ < 1 - a₁ - a₃ := by
  by_contra hnot
  have hlt := two_mul_one_sub_gt_of_not_lt hexcl (not_lt.mp hnot)
  have ha₂_pos : 0 < a₂ := by linarith
  have hsq_rad :
      1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2 ≥
        (1 - a₁ - a₂) * (1 + a₁ + a₂) + 2 * a₂ * (a₁ - a₂) := by
    have h43 : a₄ ^ 2 ≤ a₃ ^ 2 := by nlinarith
    have h32 : a₃ ^ 2 ≤ a₂ ^ 2 := by nlinarith
    linarith [show 1 - a₁ ^ 2 - 3 * a₂ ^ 2 =
      (1 - a₁ - a₂) * (1 + a₁ + a₂) + 2 * a₂ * (a₁ - a₂) by ring]
  have hs_pos : 0 < 1 - a₁ - a₂ := by linarith
  have hquad :
      (200 / 35 * (1 - a₁ - a₂)) ^ 2 ≤
        (1 - a₁ - a₂) * (1 + a₁ + a₂) + 2 * a₂ * (a₁ - a₂) := by
    have hdiff : 0 ≤ 2 * a₂ * (a₁ - a₂) := mul_nonneg (by linarith) (sub_nonneg.mpr ha₂₁)
    have hmul := mul_le_mul_of_nonneg_left (show 1600 / 49 * (1 - a₁ - a₂) ≤ 1 + a₁ + a₂ by
      linarith) hs_pos.le
    nlinarith
  have hsqrt := Real.le_sqrt_of_sq_le (le_trans hquad hsq_rad)
  linarith

/-- Under the `mesh_025` ordering and exclusion hypotheses, if `(a₁, a₂, a₃)` lies in a 3D box
`[l₁, u₁] × [l₂, u₂] × [l₃, u₃]` satisfying `u₁² + u₂² + 2 u₃² ≤ 1` and
`2 * (1 - l₁ - l₂) ≤ (35 / 100) * √(1 - u₁² - u₂² - 2 u₃²)`, then `a₄ < 1 - a₁ - a₃`. -/
theorem a4_lt_one_sub_of_box3_bound {l₁ u₁ l₂ u₂ u₃ a₁ a₂ a₃ a₄ : ℝ}
    (ha₄ : 0 < a₄) (ha₄₃ : a₄ ≤ a₃) (ha₃₂ : a₃ ≤ a₂) (ha₂₁ : a₂ ≤ a₁)
    (hl₁ : l₁ ≤ a₁) (hu₁ : a₁ ≤ u₁) (hl₂ : l₂ ≤ a₂) (hu₂ : a₂ ≤ u₂)
    (hu₃ : a₃ ≤ u₃)
    (hu_ball : u₁ ^ 2 + u₂ ^ 2 + 2 * u₃ ^ 2 ≤ 1)
    (hexcl : ¬ (1 - a₁ - a₃ ≤ a₄ ∧
      ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
        max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
          (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))))
    (hbox : 2 * (1 - l₁ - l₂) ≤
      (35 / 100 : ℝ) * Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - 2 * u₃ ^ 2)) :
    a₄ < 1 - a₁ - a₃ := by
  by_contra hnot
  have hlt := two_mul_one_sub_gt_of_not_lt hexcl (not_lt.mp hnot)
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  have ha₃_pos : 0 < a₃ := by linarith
  have hrad_le : 1 - u₁ ^ 2 - u₂ ^ 2 - 2 * u₃ ^ 2 ≤ 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2 := by
    have h1 : a₁ ^ 2 ≤ u₁ ^ 2 := by nlinarith
    have h2 : a₂ ^ 2 ≤ u₂ ^ 2 := by nlinarith
    have h3 : a₃ ^ 2 ≤ u₃ ^ 2 := by nlinarith
    have h4 : a₄ ^ 2 ≤ u₃ ^ 2 := by nlinarith
    linarith
  have hsq_u : Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - 2 * u₃ ^ 2) ^ 2 =
      1 - u₁ ^ 2 - u₂ ^ 2 - 2 * u₃ ^ 2 := Real.sq_sqrt (by linarith)
  have hsqrt_le :
      Real.sqrt (1 - u₁ ^ 2 - u₂ ^ 2 - 2 * u₃ ^ 2) ≤
        Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- Integer-grid bridge for `a4_lt_one_sub_of_box3_bound`. -/
theorem box3_gap_le_of_int {il₁ iu₁ il₂ iu₂ iu₃ M : ℕ} (hM : 0 < M)
    (hu : iu₁ ^ 2 + iu₂ ^ 2 + 2 * iu₃ ^ 2 ≤ M ^ 2)
    (hgap : 40000 * ((M : ℤ) - il₁ - il₂) ^ 2 ≤
      1225 * ((M : ℤ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2)) :
    2 * (1 - (il₁ : ℝ) / M - (il₂ : ℝ) / M) ≤
      (35 / 100 : ℝ) *
        Real.sqrt (1 - ((iu₁ : ℝ) / M) ^ 2 - ((iu₂ : ℝ) / M) ^ 2 - 2 * ((iu₃ : ℝ) / M) ^ 2) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hu_cast : (iu₁ : ℝ) ^ 2 + (iu₂ : ℝ) ^ 2 + 2 * (iu₃ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast hu
  have hrad_nonneg : 0 ≤ (M : ℝ) ^ 2 - (iu₁ : ℝ) ^ 2 - (iu₂ : ℝ) ^ 2 - 2 * (iu₃ : ℝ) ^ 2 := by
    linarith
  have hsqrt_eq :
      Real.sqrt (1 - ((iu₁ : ℝ) / M) ^ 2 - ((iu₂ : ℝ) / M) ^ 2 - 2 * ((iu₃ : ℝ) / M) ^ 2) =
        Real.sqrt ((M : ℝ) ^ 2 - (iu₁ : ℝ) ^ 2 - (iu₂ : ℝ) ^ 2 - 2 * (iu₃ : ℝ) ^ 2) / M := by
    have hrew :
        1 - ((iu₁ : ℝ) / M) ^ 2 - ((iu₂ : ℝ) / M) ^ 2 - 2 * ((iu₃ : ℝ) / M) ^ 2 =
          ((M : ℝ) ^ 2 - (iu₁ : ℝ) ^ 2 - (iu₂ : ℝ) ^ 2 - 2 * (iu₃ : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      field_simp
    rw [hrew, Real.sqrt_div hrad_nonneg, Real.sqrt_sq hMR.le]
  rw [hsqrt_eq]
  have hgapR : 40000 * ((M : ℝ) - il₁ - il₂) ^ 2 ≤
      1225 * ((M : ℝ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2) := by exact_mod_cast hgap
  have hsr : Real.sqrt ((M : ℝ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2) ^ 2 =
      (M : ℝ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2 := Real.sq_sqrt hrad_nonneg
  have hlin : 200 * ((M : ℝ) - il₁ - il₂) ≤
      35 * Real.sqrt ((M : ℝ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2) := by
    have hrhs_nonneg : 0 ≤ 35 * Real.sqrt ((M : ℝ) ^ 2 - iu₁ ^ 2 - iu₂ ^ 2 - 2 * iu₃ ^ 2) := by
      positivity
    nlinarith
  have hlhs_eq : 2 * (1 - (il₁ : ℝ) / M - (il₂ : ℝ) / M) = (2 * ((M : ℝ) - il₁ - il₂)) / M := by
    field_simp
  have hrhs_eq :
      (35 / 100 : ℝ) *
          (Real.sqrt ((M : ℝ) ^ 2 - (iu₁ : ℝ) ^ 2 - (iu₂ : ℝ) ^ 2 - 2 * (iu₃ : ℝ) ^ 2) / M) =
        (35 * Real.sqrt ((M : ℝ) ^ 2 - (iu₁ : ℝ) ^ 2 - (iu₂ : ℝ) ^ 2 - 2 * (iu₃ : ℝ) ^ 2)) /
          (100 * M) := by ring
  rw [hlhs_eq, hrhs_eq, div_le_div_iff₀ hMR (by positivity)]
  nlinarith

end Papers.arxiv_2104_10005
