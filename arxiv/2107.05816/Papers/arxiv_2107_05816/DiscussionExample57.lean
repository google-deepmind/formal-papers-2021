module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Strict and Infinitely Many Local Non-Global Minimizers

Formalization of Observation 5.6 and Example 5.7 (`\label{ex:3}`, `\eqref{eq:ex3}`) in Section 5
(`HCDT_20200429.tex:1285-1308`, `arXiv:2107.05816v2`):

1. **Equality feasible set decomposition**: `qq2EqFeasibleSet ex57A₁ ex57A₂ = ex57C1 ∪ ex57C2`
   and `ex57C1 ∩ ex57C2 = {!₂[0, 0, 1], !₂[0, 0, -1]}` (`ex57_eqFeasibleSet_eq_union`,
   `ex57_c1_inter_c2`).
2. **Objective behavior on `C₁` and `C₂`**: `quadForm ex57A₀ = 0` on `ex57C1`
   (`ex57_c1_quadForm_eq_zero`), `quadForm ex57A₀` strictly increases with `|t|` on `ex57C2` with
   maximizers `!₂[0, 0, ±1]` (`ex57_c2_quadForm_eq`, `ex57_c2_strictMono_abs`, `ex57_c2_max`), and
   `±ex57Global = ±(1 / √3, -√2 / √3, 0)` are the global minimizers with value `-2 √2 / 3`
   (`ex57_eq_globalMin`, `ex57_globalMin`).
3. **Non-strict local non-global minimizers**: every point of `C₁ \ {(0, 0, ±1)}` is a non-strict
   local non-global minimizer on both `qq2EqFeasibleSet ex57A₁ ex57A₂` and
   `qq2FeasibleSet ex57A₁ ex57A₂`, yielding `Set.Infinite` local non-global minimizers and
   Observation 5.6 (`ex57_eq_c1_localNonGlobalMin_nonStrict`, `ex57_eq_infinite_localNonGlobalMin`,
   `ex57_c1_localNonGlobalMin_nonStrict`, `ex57_infinite_localNonGlobalMin`,
   `obs56_qq2_nonStrict_and_infinite_localNonGlobalMin`).

## Source correspondence & errata

Observation 5.6 and Example 5.7 (`\label{ex:3}`, `\eqref{eq:ex3}`) of `HCDT_20200429.tex`
(`arXiv:2107.05816v2`). Errata: None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

section Observation5_6_Example5_7

noncomputable section

/-- Objective matrix `A₀` for `q₀(x) = -√2 x₁² + x₁ x₂` in `\eqref{eq:ex3}`. -/
@[expose] def ex57A₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -Real.sqrt 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0

/-- First constraint matrix `A₁ = I` for `x₁² + x₂² + x₃² = 1` in `\eqref{eq:ex3}`. -/
@[expose] def ex57A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Second constraint matrix `A₂ = diag(2, 1 / 2, 1)` for `2 x₁² + (1 / 2) x₂² + x₃² = 1` in
`\eqref{eq:ex3}`. -/
@[expose] def ex57A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1 / 2, 1]

/-- Global minimizer `(1 / √3, -√2 / √3, 0)` of `\eqref{eq:ex3}`. -/
@[expose] def ex57Global : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / Real.sqrt 3, -(Real.sqrt 2 / Real.sqrt 3), 0]

/-- Parametrization `(1 / √(6 + t²)) (s √2, 2 s, t)` (`s = ±1`, `t ∈ ℝ`) of the punctured circle
`C₁ \ {(0, 0, ±1)}` in Example 5.7. -/
@[expose] def ex57Circle1Point (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (6 + t ^ 2)) • !₂[s * Real.sqrt 2, s * 2, t]

/-- Parametrization `(1 / √(6 + t²)) (-s √2, 2 s, t)` (`s = ±1`, `t ∈ ℝ`) of the punctured circle
`C₂ \ {(0, 0, ±1)}` in Example 5.7. -/
@[expose] def ex57Circle2Point (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (6 + t ^ 2)) • !₂[-s * Real.sqrt 2, s * 2, t]

/-- First circle `C₁` in the feasible set decomposition of `\eqref{eq:ex3}`. -/
@[expose] def ex57C1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (s t : ℝ), s ^ 2 = 1 ∧ x = ex57Circle1Point s t} ∪ {!₂[0, 0, 1], !₂[0, 0, -1]}

/-- Second circle `C₂` in the feasible set decomposition of `\eqref{eq:ex3}`. -/
@[expose] def ex57C2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (s t : ℝ), s ^ 2 = 1 ∧ x = ex57Circle2Point s t} ∪ {!₂[0, 0, 1], !₂[0, 0, -1]}

end

private lemma quadForm_ex57A₀ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex57A₀ x = -Real.sqrt 2 * x 0 ^ 2 + x 0 * x 1 := by
  simp [ex57A₀, quadForm_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma quadForm_ex57A₁ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex57A₁ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [ex57A₁, quadForm_apply, dotProduct, Fin.sum_univ_three]; ring

private lemma quadForm_ex57A₂ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex57A₂ x = 2 * x 0 ^ 2 + (1 / 2) * x 1 ^ 2 + x 2 ^ 2 := by
  simp [ex57A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]; ring

private lemma ex57_feasible_bounds {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ qq2FeasibleSet ex57A₁ ex57A₂) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 2 * x 0 ^ 2 ≤ x 1 ^ 2 ∧ 3 * x 0 ^ 2 ≤ 1 ∧
      Real.sqrt 2 * |x 0| ≤ |x 1| := by
  rw [mem_qq2FeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂] at hx
  obtain ⟨h1, h2⟩ := hx
  have h2x0 : 2 * x 0 ^ 2 ≤ x 1 ^ 2 := by linarith
  have h3x0 : 3 * x 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (x 2)]
  have habs : Real.sqrt 2 * |x 0| ≤ |x 1| := by
    have hsq : (Real.sqrt 2 * |x 0|) ^ 2 ≤ |x 1| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, sq_abs]; exact h2x0
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), Real.sqrt_nonneg 2]
  exact ⟨h1, h2x0, h3x0, habs⟩

private lemma ex57Circle1Point_mem_eq {s t : ℝ} (hs : s ^ 2 = 1) :
    ex57Circle1Point s t ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := by
  rw [mem_qq2EqFeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂]
  simp only [ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_div, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 6 + t ^ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h6 : 6 + t ^ 2 ≠ 0 := by positivity
  have h1 : (6 + t ^ 2)⁻¹ * (s ^ 2 * 2) + (6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = 1 := by
    rw [show (6 + t ^ 2)⁻¹ * (s ^ 2 * 2) + (6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = (s ^ 2 * 6 + t ^ 2) / (6 + t ^ 2) by ring, hs]; field_simp [h6]
  have h2 : 2 * ((6 + t ^ 2)⁻¹ * (s ^ 2 * 2)) + 2⁻¹ * ((6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2)) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = 1 := by linarith
  exact ⟨h1, h2⟩

private lemma ex57Circle2Point_mem_eq {s t : ℝ} (hs : s ^ 2 = 1) :
    ex57Circle2Point s t ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := by
  rw [mem_qq2EqFeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂]
  simp only [ex57Circle2Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_div, mul_pow, inv_pow, neg_sq,
    Real.sq_sqrt (by positivity : 0 ≤ 6 + t ^ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h6 : 6 + t ^ 2 ≠ 0 := by positivity
  have h1 : (6 + t ^ 2)⁻¹ * (s ^ 2 * 2) + (6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = 1 := by
    rw [show (6 + t ^ 2)⁻¹ * (s ^ 2 * 2) + (6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = (s ^ 2 * 6 + t ^ 2) / (6 + t ^ 2) by ring, hs]; field_simp [h6]
  have h2 : 2 * ((6 + t ^ 2)⁻¹ * (s ^ 2 * 2)) + 2⁻¹ * ((6 + t ^ 2)⁻¹ * (s ^ 2 * 2 ^ 2)) +
      (6 + t ^ 2)⁻¹ * t ^ 2 = 1 := by linarith
  exact ⟨h1, h2⟩

private lemma ex57_pole_mem_eq (s : ℝ) (hs : s ^ 2 = 1) :
    (!₂[0, 0, s] : EuclideanSpace ℝ (Fin 3)) ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := by
  rw [mem_qq2EqFeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂]
  simp [hs]

/-- **Feasible set decomposition of `\eqref{eq:ex3}`**:
`qq2EqFeasibleSet ex57A₁ ex57A₂ = ex57C1 ∪ ex57C2`. -/
theorem ex57_eqFeasibleSet_eq_union :
    qq2EqFeasibleSet ex57A₁ ex57A₂ = ex57C1 ∪ ex57C2 := by
  ext x; constructor
  · intro hx
    rw [mem_qq2EqFeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂] at hx
    obtain ⟨h1, h2⟩ := hx
    have hx12 : x 1 ^ 2 = 2 * x 0 ^ 2 := by linarith
    have hx02 : 3 * x 0 ^ 2 + x 2 ^ 2 = 1 := by linarith
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 = 0 := by rw [hx0] at hx12; nlinarith
      have hx2 : x 2 = 1 ∨ x 2 = -1 := sq_eq_one_iff.mp (by rw [hx0] at hx02; linarith)
      left; right
      rcases hx2 with h | h
      · left; ext i; fin_cases i <;> simp [hx0, hx1, h]
      · right; ext i; fin_cases i <;> simp [hx0, hx1, h]
    · let s : ℝ := if 0 < x 1 then 1 else -1
      have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hx1_ne : x 1 ≠ 0 := fun h ↦ hx0 (by rw [h] at hx12; nlinarith)
      have hx1_eq : x 1 = s * Real.sqrt 2 * |x 0| := by
        have habs : |x 1| = Real.sqrt 2 * |x 0| := by
          have hsq : |x 1| ^ 2 = (Real.sqrt 2 * |x 0|) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, sq_abs]; exact hx12
          exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq
        dsimp [s]; split_ifs with hpos
        · rw [← abs_of_pos hpos, habs, one_mul]
        · have hneg : x 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx1_ne
          rw [← neg_neg (x 1), ← abs_of_neg hneg, habs]; ring
      let t : ℝ := Real.sqrt 2 * x 2 / |x 0|
      have hden_pos : 0 < Real.sqrt (6 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h6t : 6 + t ^ 2 = 2 / x 0 ^ 2 := by
        have hx0_sq_ne : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        rw [show t ^ 2 = 2 * x 2 ^ 2 / x 0 ^ 2 by
          dsimp [t]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs],
          show 6 + 2 * x 2 ^ 2 / x 0 ^ 2 = 2 * (3 * x 0 ^ 2 + x 2 ^ 2) / x 0 ^ 2 by
            field_simp [hx0_sq_ne]; ring, hx02, mul_one]
      have hinv_sqrt : 1 / Real.sqrt (6 + t ^ 2) = |x 0| / Real.sqrt 2 := by
        rw [h6t, Real.sqrt_div (by norm_num), Real.sqrt_sq_eq_abs, one_div, inv_div]
      have hx2_eq : x 2 = t * (|x 0| / Real.sqrt 2) := by
        have h1 : |x 0| ≠ 0 := abs_ne_zero.mpr hx0
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        dsimp [t]; field_simp [h1, h2]
      rcases lt_or_gt_of_ne hx0 with hx0_neg | hx0_pos
      · have hx0_abs : x 0 = -|x 0| := by rw [abs_of_neg hx0_neg, neg_neg]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        by_cases hpos1 : 0 < x 1
        · right; left; refine ⟨s, t, hs, ?_⟩
          have hs1 : s = 1 := by simp [s, hpos1]
          ext i; fin_cases i
          · change x 0 = (1 / Real.sqrt (6 + t ^ 2)) * (-s * Real.sqrt 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx0_abs]
            field_simp [hsq2_ne]
          · change x 1 = (1 / Real.sqrt (6 + t ^ 2)) * (s * 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx1_eq, hs1]
            field_simp [hsq2_ne]; nlinarith [hsq2]
          · change x 2 = (1 / Real.sqrt (6 + t ^ 2)) * t
            rw [hinv_sqrt, hx2_eq, mul_comm]
        · left; left; refine ⟨s, t, hs, ?_⟩
          have hs1 : s = -1 := by simp [s, hpos1]
          ext i; fin_cases i
          · change x 0 = (1 / Real.sqrt (6 + t ^ 2)) * (s * Real.sqrt 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx0_abs]
            field_simp [hsq2_ne]
          · change x 1 = (1 / Real.sqrt (6 + t ^ 2)) * (s * 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx1_eq, hs1]
            field_simp [hsq2_ne]; nlinarith [hsq2]
          · change x 2 = (1 / Real.sqrt (6 + t ^ 2)) * t
            rw [hinv_sqrt, hx2_eq, mul_comm]
      · have hx0_abs : x 0 = |x 0| := (abs_of_pos hx0_pos).symm
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        by_cases hpos1 : 0 < x 1
        · left; left; refine ⟨s, t, hs, ?_⟩
          have hs1 : s = 1 := by simp [s, hpos1]
          ext i; fin_cases i
          · change x 0 = (1 / Real.sqrt (6 + t ^ 2)) * (s * Real.sqrt 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx0_abs]
            field_simp [hsq2_ne]
          · change x 1 = (1 / Real.sqrt (6 + t ^ 2)) * (s * 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx1_eq, hs1]
            field_simp [hsq2_ne]; nlinarith [hsq2]
          · change x 2 = (1 / Real.sqrt (6 + t ^ 2)) * t
            rw [hinv_sqrt, hx2_eq, mul_comm]
        · right; left; refine ⟨s, t, hs, ?_⟩
          have hs1 : s = -1 := by simp [s, hpos1]
          ext i; fin_cases i
          · change x 0 = (1 / Real.sqrt (6 + t ^ 2)) * (-s * Real.sqrt 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx0_abs]
            field_simp [hsq2_ne]
          · change x 1 = (1 / Real.sqrt (6 + t ^ 2)) * (s * 2)
            rw [hinv_sqrt, hs1]; conv_lhs => rw [hx1_eq, hs1]
            field_simp [hsq2_ne]; nlinarith [hsq2]
          · change x 2 = (1 / Real.sqrt (6 + t ^ 2)) * t
            rw [hinv_sqrt, hx2_eq, mul_comm]
  · rintro ((⟨s, t, hs, rfl⟩ | hpole) | (⟨s, t, hs, rfl⟩ | hpole))
    · exact ex57Circle1Point_mem_eq hs
    · rcases hpole with rfl | rfl
      · exact ex57_pole_mem_eq 1 (by norm_num)
      · exact ex57_pole_mem_eq (-1) (by norm_num)
    · exact ex57Circle2Point_mem_eq hs
    · rcases hpole with rfl | rfl
      · exact ex57_pole_mem_eq 1 (by norm_num)
      · exact ex57_pole_mem_eq (-1) (by norm_num)

/-- **Intersection of the two circles `C₁` and `C₂` in `\eqref{eq:ex3}`**:
`ex57C1 ∩ ex57C2 = {!₂[0, 0, 1], !₂[0, 0, -1]}`. -/
theorem ex57_c1_inter_c2 :
    ex57C1 ∩ ex57C2 = ({!₂[0, 0, 1], !₂[0, 0, -1]} : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext x; constructor
  · rintro ⟨⟨s, t, hs, rfl⟩ | h1, ⟨s', t', hs', h2⟩ | h2⟩
    · exfalso
      have hprod1 : 0 < (ex57Circle1Point s t) 0 * (ex57Circle1Point s t) 1 := by
        simp only [ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div]
        rw [show (Real.sqrt (6 + t ^ 2))⁻¹ * (s * Real.sqrt 2) *
            ((Real.sqrt (6 + t ^ 2))⁻¹ * (s * 2)) =
            (Real.sqrt (6 + t ^ 2))⁻¹ ^ 2 * s ^ 2 * (2 * Real.sqrt 2) by ring, hs, mul_one]
        positivity
      have hprod2 : (ex57Circle2Point s' t') 0 * (ex57Circle2Point s' t') 1 < 0 := by
        simp only [ex57Circle2Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div]
        rw [show (Real.sqrt (6 + t' ^ 2))⁻¹ * (-s' * Real.sqrt 2) *
            ((Real.sqrt (6 + t' ^ 2))⁻¹ * (s' * 2)) =
            -(Real.sqrt (6 + t' ^ 2))⁻¹ ^ 2 * s' ^ 2 * (2 * Real.sqrt 2) by ring, hs', mul_one]
        have hpos : 0 < (Real.sqrt (6 + t' ^ 2))⁻¹ ^ 2 * (2 * Real.sqrt 2) := by positivity
        linarith
      rw [h2] at hprod1; linarith
    · exact h2
    · exact h1
    · exact h1
  · intro hp; exact ⟨Or.inr hp, Or.inr hp⟩

/-- **Zero objective along `C₁` in `\eqref{eq:ex3}`**: `quadForm ex57A₀ x = 0` for all `x ∈ C₁`. -/
theorem ex57_c1_quadForm_eq_zero : ∀ x ∈ ex57C1, quadForm ex57A₀ x = 0 := by
  rintro x (⟨s, t, _, rfl⟩ | hpole)
  · rw [quadForm_ex57A₀]; simp only [ex57Circle1Point, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_div]
    rw [show -Real.sqrt 2 * ((Real.sqrt (6 + t ^ 2))⁻¹ * (s * Real.sqrt 2)) ^ 2 +
        (Real.sqrt (6 + t ^ 2))⁻¹ * (s * Real.sqrt 2) *
          ((Real.sqrt (6 + t ^ 2))⁻¹ * (s * 2)) =
        (Real.sqrt (6 + t ^ 2))⁻¹ ^ 2 * s ^ 2 *
          (-Real.sqrt 2 * Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2) by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · rcases hpole with rfl | rfl <;> rw [quadForm_ex57A₀] <;> simp

/-- **Objective formula along `C₂ \ {(0, 0, ±1)}` in `\eqref{eq:ex3}`**:
`quadForm ex57A₀ (ex57Circle2Point s t) = -(4 * Real.sqrt 2) / (6 + t ^ 2)` whenever `s ^ 2 = 1`. -/
theorem ex57_c2_quadForm_eq {s t : ℝ} (hs : s ^ 2 = 1) :
    quadForm ex57A₀ (ex57Circle2Point s t) = -(4 * Real.sqrt 2) / (6 + t ^ 2) := by
  rw [quadForm_ex57A₀]
  simp only [ex57Circle2Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_div]
  rw [show -Real.sqrt 2 * ((Real.sqrt (6 + t ^ 2))⁻¹ * (-s * Real.sqrt 2)) ^ 2 +
      (Real.sqrt (6 + t ^ 2))⁻¹ * (-s * Real.sqrt 2) *
        ((Real.sqrt (6 + t ^ 2))⁻¹ * (s * 2)) =
      (Real.sqrt (6 + t ^ 2))⁻¹ ^ 2 * s ^ 2 *
        (-Real.sqrt 2 * Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2) by ring,
    hs, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 6 + t ^ 2)]
  ring

/-- **Strict monotonicity in `|t|` on `C₂` in `\eqref{eq:ex3}`**:
for `s₁² = s₂² = 1` and `|t₁| < |t₂|`, `q₀(x(t₁)) < q₀(x(t₂))`. -/
theorem ex57_c2_strictMono_abs {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hlt : |t₁| < |t₂|) :
    quadForm ex57A₀ (ex57Circle2Point s₁ t₁) < quadForm ex57A₀ (ex57Circle2Point s₂ t₂) := by
  rw [ex57_c2_quadForm_eq hs₁, ex57_c2_quadForm_eq hs₂]
  have hsq : t₁ ^ 2 < t₂ ^ 2 := by
    rw [← sq_abs t₁, ← sq_abs t₂]
    exact pow_lt_pow_left₀ hlt (abs_nonneg t₁) two_ne_zero
  have hden : 6 + t₁ ^ 2 < 6 + t₂ ^ 2 := by linarith
  have hinv : (6 + t₂ ^ 2)⁻¹ < (6 + t₁ ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity : 0 < 6 + t₁ ^ 2) hden
  have hnum : 0 < 4 * Real.sqrt 2 := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  nlinarith

/-- **Maximizers over `C₂` in `\eqref{eq:ex3}`**:
`±(0, 0, 1)` achieve the maximum value `0` of `q₀` over `ex57C2`, while every other point of
`ex57C2` has strictly negative objective value. -/
theorem ex57_c2_max :
    IsMaxOn (quadForm ex57A₀) ex57C2 !₂[0, 0, 1] ∧
      IsMaxOn (quadForm ex57A₀) ex57C2 !₂[0, 0, -1] ∧
      ∀ x ∈ ex57C2, quadForm ex57A₀ x ≤ 0 ∧
        (x ∉ ({!₂[0, 0, 1], !₂[0, 0, -1]} : Set (EuclideanSpace ℝ (Fin 3))) →
          quadForm ex57A₀ x < 0) := by
  have hle : ∀ x ∈ ex57C2, quadForm ex57A₀ x ≤ 0 ∧
      (x ∉ ({!₂[0, 0, 1], !₂[0, 0, -1]} : Set (EuclideanSpace ℝ (Fin 3))) →
        quadForm ex57A₀ x < 0) := by
    rintro x (⟨s, t, hs, rfl⟩ | hpole)
    · have hval := ex57_c2_quadForm_eq (t := t) hs
      have hneg : quadForm ex57A₀ (ex57Circle2Point s t) < 0 := by
        have hpos : 0 < 4 * Real.sqrt 2 := by positivity
        rw [hval]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      exact ⟨hneg.le, fun _ ↦ hneg⟩
    · refine ⟨?_, fun hnot ↦ absurd hpole hnot⟩
      rcases hpole with rfl | rfl <;> rw [quadForm_ex57A₀] <;> simp
  have hp1 : quadForm ex57A₀ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [quadForm_ex57A₀]; simp
  have hm1 : quadForm ex57A₀ (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [quadForm_ex57A₀]; simp
  exact ⟨fun x hx ↦ hp1.symm ▸ (hle x hx).1, fun x hx ↦ hm1.symm ▸ (hle x hx).1, hle⟩

private lemma ex57_min_bound {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ qq2FeasibleSet ex57A₁ ex57A₂) :
    -(2 * Real.sqrt 2 / 3) ≤ quadForm ex57A₀ x := by
  obtain ⟨_, _, h3x0, _⟩ := ex57_feasible_bounds hx
  rw [quadForm_ex57A₀]
  have hx12 : x 1 ^ 2 ≤ 1 - x 0 ^ 2 := by
    have h1 := (ex57_feasible_bounds hx).1; linarith [sq_nonneg (x 2)]
  have hprod_sq : (x 0 * x 1) ^ 2 ≤ (Real.sqrt 2 / 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hx12 (sq_nonneg (x 0))]
  have hprod_lb := (abs_le_of_sq_le_sq' hprod_sq (by positivity)).1
  have hlead : Real.sqrt 2 * x 0 ^ 2 ≤ Real.sqrt 2 / 3 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- **Global minimizers of `\eqref{eq:ex3}` on the equality set**:
`±(1 / √3, -√2 / √3, 0)` are the unique global minimizers of `quadForm ex57A₀` on
`qq2EqFeasibleSet ex57A₁ ex57A₂`, with global minimum value `-(2 * Real.sqrt 2 / 3)`. -/
theorem ex57_eq_globalMin :
    IsGlobalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂) ex57Global ∧
      IsGlobalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂) (-ex57Global) ∧
      quadForm ex57A₀ ex57Global = -(2 * Real.sqrt 2 / 3) ∧
      quadForm ex57A₀ (-ex57Global) = -(2 * Real.sqrt 2 / 3) ∧
      ∀ x ∈ qq2EqFeasibleSet ex57A₁ ex57A₂,
        quadForm ex57A₀ x = -(2 * Real.sqrt 2 / 3) → x = ex57Global ∨ x = -ex57Global := by
  have hfeas : ex57Global ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := by
    rw [mem_qq2EqFeasibleSet_iff, quadForm_ex57A₁, quadForm_ex57A₂]
    simp only [ex57Global, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow,
      neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor <;> norm_num
  have hfeas_neg : -ex57Global ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := by
    simpa [mem_qq2EqFeasibleSet_iff, quadForm_apply, mulVec_neg, dotProduct_neg] using hfeas
  have hval : quadForm ex57A₀ ex57Global = -(2 * Real.sqrt 2 / 3) := by
    rw [quadForm_ex57A₀]; simp only [ex57Global, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -Real.sqrt 2 * (1 / Real.sqrt 3) ^ 2 +
        1 / Real.sqrt 3 * -(Real.sqrt 2 / Real.sqrt 3) =
      -Real.sqrt 2 * (2 / Real.sqrt 3 ^ 2) by ring, Real.sq_sqrt (by norm_num)]; ring
  have hval_neg : quadForm ex57A₀ (-ex57Global) = -(2 * Real.sqrt 2 / 3) := by
    simpa [quadForm_apply, mulVec_neg, dotProduct_neg] using hval
  have hmin : ∀ x ∈ qq2EqFeasibleSet ex57A₁ ex57A₂,
      -(2 * Real.sqrt 2 / 3) ≤ quadForm ex57A₀ x := fun x hx ↦
    ex57_min_bound ⟨hx.1, hx.2.le⟩
  refine ⟨⟨hfeas, fun x hx ↦ hval ▸ hmin x hx⟩, ⟨hfeas_neg, fun x hx ↦ hval_neg ▸ hmin x hx⟩,
    hval, hval_neg, fun x hx heq ↦ ?_⟩
  rw [ex57_eqFeasibleSet_eq_union] at hx
  rcases hx with hx1 | hx2
  · have h0 := ex57_c1_quadForm_eq_zero x hx1; rw [h0] at heq
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  · rcases hx2 with ⟨s, t, hs, rfl⟩ | hpole
    · have ht0 : t = 0 := by
        by_contra hne
        have hlt : |0| < |t| := by simpa using abs_pos.mpr hne
        have h1 := ex57_c2_strictMono_abs hs hs hlt
        have h0 : quadForm ex57A₀ (ex57Circle2Point s 0) = -(2 * Real.sqrt 2 / 3) := by
          rw [ex57_c2_quadForm_eq hs]; ring
        linarith
      rw [ht0]
      have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · right; ext i; fin_cases i
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * (-1 * Real.sqrt 2) = -(1 / Real.sqrt 3)
          rw [zero_pow two_ne_zero, add_zero, hsq6]; field_simp [hsq2_ne, hsq3_ne]
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * (1 * 2) = -(-(Real.sqrt 2 / Real.sqrt 3))
          rw [zero_pow two_ne_zero, add_zero, hsq6]; field_simp [hsq2_ne, hsq3_ne]; nlinarith [hsq2]
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * 0 = -(0 : ℝ)
          simp
      · left; ext i; fin_cases i
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * (-(-1) * Real.sqrt 2) = 1 / Real.sqrt 3
          rw [zero_pow two_ne_zero, add_zero, hsq6]; field_simp [hsq2_ne, hsq3_ne]
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * (-1 * 2) = -(Real.sqrt 2 / Real.sqrt 3)
          rw [zero_pow two_ne_zero, add_zero, hsq6]; field_simp [hsq2_ne, hsq3_ne]; nlinarith [hsq2]
        · change (1 / Real.sqrt (6 + 0 ^ 2)) * 0 = (0 : ℝ)
          simp
    · have h0 : quadForm ex57A₀ x = 0 := by
        rcases hpole with rfl | rfl <;> rw [quadForm_ex57A₀] <;> simp
      rw [h0] at heq; have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith

/-- **Global minimizers of `\eqref{eq:ex3}` on the inequality set `(QQ2)`**:
`±(1 / √3, -√2 / √3, 0)` are global minimizers of `quadForm ex57A₀` on
`qq2FeasibleSet ex57A₁ ex57A₂` with global minimum value `-(2 * Real.sqrt 2 / 3)`. -/
theorem ex57_globalMin :
    IsGlobalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) ex57Global ∧
      IsGlobalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) (-ex57Global) ∧
      quadForm ex57A₀ ex57Global = -(2 * Real.sqrt 2 / 3) ∧
      quadForm ex57A₀ (-ex57Global) = -(2 * Real.sqrt 2 / 3) :=
  let hg := ex57_eq_globalMin
  ⟨⟨⟨hg.1.mem.1, hg.1.mem.2.le⟩, fun _ hx ↦ hg.2.2.1 ▸ ex57_min_bound hx⟩,
    ⟨⟨hg.2.1.mem.1, hg.2.1.mem.2.le⟩, fun _ hx ↦ hg.2.2.2.1 ▸ ex57_min_bound hx⟩,
    hg.2.2.1, hg.2.2.2.1⟩

private lemma ex57Circle1Point_injective {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (ex57Circle1Point s) := by
  intro t₁ t₂ heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  simp only [ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val, one_div] at h0 h2
  have hden_eq : (Real.sqrt (6 + t₁ ^ 2))⁻¹ = (Real.sqrt (6 + t₂ ^ 2))⁻¹ :=
    mul_right_cancel₀ (mul_ne_zero hs (Real.sqrt_pos.mpr (by norm_num)).ne') h0
  rw [hden_eq] at h2
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') h2

/-- **Non-strict local non-global minimality on `C₁ \ {(0, 0, ±1)}` for `(QQ2)`**:
for `s ∈ {1, -1}` and `t : ℝ`, `ex57Circle1Point s t` lies in `qq2FeasibleSet ex57A₁ ex57A₂`
with objective value `0 > -(2 * Real.sqrt 2 / 3)`, and is a local minimizer of `quadForm ex57A₀`
that is not strict (every neighborhood contains distinct points of `C₁` with value `0`). -/
theorem ex57_c1_localNonGlobalMin_nonStrict {s t : ℝ} (hs : s ^ 2 = 1) :
    ex57Circle1Point s t ∈ qq2FeasibleSet ex57A₁ ex57A₂ ∧
      quadForm ex57A₀ (ex57Circle1Point s t) = 0 ∧
      IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂)
        (ex57Circle1Point s t) ∧
      ¬ IsStrictLocalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂)
        (ex57Circle1Point s t) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, sq] at hs; norm_num at hs
  have hden_pos : ∀ u : ℝ, 0 < Real.sqrt (6 + u ^ 2) := fun u ↦ Real.sqrt_pos.mpr (by positivity)
  have hc1_eq_feas : ∀ u : ℝ, ex57Circle1Point s u ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := fun u ↦
    ex57Circle1Point_mem_eq hs
  have hc1_feas : ∀ u : ℝ, ex57Circle1Point s u ∈ qq2FeasibleSet ex57A₁ ex57A₂ := fun u ↦
    ⟨(hc1_eq_feas u).1, (hc1_eq_feas u).2.le⟩
  have hc1_val : ∀ u : ℝ, quadForm ex57A₀ (ex57Circle1Point s u) = 0 := fun u ↦
    ex57_c1_quadForm_eq_zero _ (Or.inl ⟨s, u, hs, rfl⟩)
  set p := ex57Circle1Point s t
  have hp0_ne : p 0 ≠ 0 := by
    simp only [p, ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, one_div]
    exact mul_ne_zero (inv_ne_zero (hden_pos t).ne')
      (mul_ne_zero hs_ne (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hp1_ne : p 1 ≠ 0 := by
    simp only [p, ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, one_div]
    exact mul_ne_zero (inv_ne_zero (hden_pos t).ne') (mul_ne_zero hs_ne (by norm_num))
  have hp01_pos : 0 < p 0 * p 1 := by
    simp only [p, ex57Circle1Point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_div]
    rw [show (Real.sqrt (6 + t ^ 2))⁻¹ * (s * Real.sqrt 2) *
        ((Real.sqrt (6 + t ^ 2))⁻¹ * (s * 2)) =
        (Real.sqrt (6 + t ^ 2))⁻¹ ^ 2 * s ^ 2 * (2 * Real.sqrt 2) by ring, hs, mul_one]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr (hden_pos t)))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  have hloc : IsLocalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) p := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min |p 0| |p 1|, lt_min (abs_pos.mpr hp0_ne) (abs_pos.mpr hp1_ne),
      fun y hy hy_feas ↦ ?_⟩
    rw [dist_eq_norm] at hy
    have hsign_pos : ∀ a b : ℝ, a ≠ 0 → |b - a| < |a| → 0 < a * b := fun a b ha hlt ↦ by
      rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne ha with h | h
      · rw [abs_of_neg h] at hlo hhi; nlinarith
      · rw [abs_of_pos h] at hlo hhi; nlinarith
    have hp0y0 := hsign_pos (p 0) (y 0) hp0_ne
      ((PiLp.norm_apply_le (p := 2) (y - p) 0).trans_lt (hy.trans_le (min_le_left _ _)))
    have hp1y1 := hsign_pos (p 1) (y 1) hp1_ne
      ((PiLp.norm_apply_le (p := 2) (y - p) 1).trans_lt (hy.trans_le (min_le_right _ _)))
    have hy01_nn : 0 ≤ y 0 * y 1 := by
      have hprod : 0 < (p 0 * p 1) * (y 0 * y 1) := by
        rw [show (p 0 * p 1) * (y 0 * y 1) = (p 0 * y 0) * (p 1 * y 1) by ring]
        exact mul_pos hp0y0 hp1y1
      exact le_of_lt (pos_of_mul_pos_right hprod hp01_pos.le)
    obtain ⟨_, _, _, habs⟩ := ex57_feasible_bounds hy_feas
    rw [hc1_val t, quadForm_ex57A₀]
    have h2 : Real.sqrt 2 * y 0 ^ 2 ≤ y 0 * y 1 := by
      calc Real.sqrt 2 * y 0 ^ 2 = |y 0| * (Real.sqrt 2 * |y 0|) := by rw [← sq_abs (y 0)]; ring
        _ ≤ |y 0| * |y 1| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = y 0 * y 1 := by rw [← abs_mul, abs_of_nonneg hy01_nn]
    linarith
  have hng : IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) p := by
    refine ⟨hc1_feas t, hloc, ex57Global, ex57_globalMin.1.mem, ?_⟩
    rw [hc1_val t, ex57_globalMin.2.2.1]; exact neg_lt_zero.mpr (by positivity)
  have hnot_strict :
      ¬ IsStrictLocalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) p := by
    intro hstrict
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hstrict.2
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun δ ↦ ex57Circle1Point s (t + δ)
    have hγ_cont : Continuous γ :=
      (continuous_const.div
        (continuous_const.add ((continuous_const.add continuous_id).pow 2)).sqrt
          fun δ ↦ (hden_pos (t + δ)).ne').smul
        ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_const; exact continuous_const;
            exact continuous_const.add continuous_id]))
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt r hr_pos
    have hdist : dist (γ (η / 2)) p < r := by
      rw [show p = γ 0 by simp [γ, p]]
      exact hη_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]; linarith)
    have hne : γ (η / 2) ≠ p := fun heq ↦ by
      have := ex57Circle1Point_injective hs_ne heq; linarith
    have hlt := hball hdist (hc1_feas (t + η / 2)) hne
    rw [hc1_val t, hc1_val (t + η / 2)] at hlt; exact lt_irrefl 0 hlt
  exact ⟨hc1_feas t, hc1_val t, hng, hnot_strict⟩

/-- **Non-strict local non-global minimality on `C₁ \ {(0, 0, ±1)}` for equality-constrained
`\eqref{eq:ex3}`**:
for `s ∈ {1, -1}` and `t : ℝ`, `ex57Circle1Point s t` lies in `qq2EqFeasibleSet ex57A₁ ex57A₂`
with objective value `0 > -(2 * Real.sqrt 2 / 3)`, and is a non-strict local non-global minimizer
of `quadForm ex57A₀` on `qq2EqFeasibleSet ex57A₁ ex57A₂`. -/
theorem ex57_eq_c1_localNonGlobalMin_nonStrict {s t : ℝ} (hs : s ^ 2 = 1) :
    ex57Circle1Point s t ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ ∧
      quadForm ex57A₀ (ex57Circle1Point s t) = 0 ∧
      IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂)
        (ex57Circle1Point s t) ∧
      ¬ IsStrictLocalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂)
        (ex57Circle1Point s t) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, sq] at hs; norm_num at hs
  have hden_pos : ∀ u : ℝ, 0 < Real.sqrt (6 + u ^ 2) := fun u ↦ Real.sqrt_pos.mpr (by positivity)
  have hqq := ex57_c1_localNonGlobalMin_nonStrict (t := t) hs
  have hfeas : ex57Circle1Point s t ∈ qq2EqFeasibleSet ex57A₁ ex57A₂ := ex57Circle1Point_mem_eq hs
  have hsub : qq2EqFeasibleSet ex57A₁ ex57A₂ ⊆ qq2FeasibleSet ex57A₁ ex57A₂ := fun _ hx ↦
    ⟨hx.1, hx.2.le⟩
  have hloc : IsLocalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂)
      (ex57Circle1Point s t) := hqq.2.2.1.isLocalMinOn.mono hsub
  have hng : IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂)
      (ex57Circle1Point s t) := by
    refine ⟨hfeas, hloc, ex57Global, ex57_eq_globalMin.1.mem, ?_⟩
    rw [hqq.2.1, ex57_eq_globalMin.2.2.1]; exact neg_lt_zero.mpr (by positivity)
  have hnot_strict : ¬ IsStrictLocalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂)
      (ex57Circle1Point s t) := by
    intro hstrict
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hstrict.2
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun δ ↦ ex57Circle1Point s (t + δ)
    have hγ_cont : Continuous γ :=
      (continuous_const.div
        (continuous_const.add ((continuous_const.add continuous_id).pow 2)).sqrt
          fun δ ↦ (hden_pos (t + δ)).ne').smul
        ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_const; exact continuous_const;
            exact continuous_const.add continuous_id]))
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt r hr_pos
    have hdist : dist (γ (η / 2)) (ex57Circle1Point s t) < r := by
      rw [show ex57Circle1Point s t = γ 0 by simp [γ]]
      exact hη_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]; linarith)
    have hne : γ (η / 2) ≠ ex57Circle1Point s t := fun heq ↦ by
      have := ex57Circle1Point_injective hs_ne heq; linarith
    have hlt := hball hdist (ex57Circle1Point_mem_eq hs) hne
    rw [hqq.2.1, ex57_c1_quadForm_eq_zero _ (Or.inl ⟨s, t + η / 2, hs, rfl⟩)] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨hfeas, hqq.2.1, hng, hnot_strict⟩

/-- **Infinitely many local non-global minimizers of `\eqref{eq:ex3}` on the equality set**:
the set of local non-global minimizers of `quadForm ex57A₀` on `qq2EqFeasibleSet ex57A₁ ex57A₂` is
infinite, containing the entire punctured circle `C₁ \ {(0, 0, ±1)}`. -/
theorem ex57_eq_infinite_localNonGlobalMin :
    Set.Infinite {x : EuclideanSpace ℝ (Fin 3) |
      IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2EqFeasibleSet ex57A₁ ex57A₂) x} := by
  refine (Set.infinite_range_of_injective (ex57Circle1Point_injective one_ne_zero)).mono ?_
  rintro _ ⟨t, rfl⟩
  exact (ex57_eq_c1_localNonGlobalMin_nonStrict (by norm_num : (1 : ℝ) ^ 2 = 1)).2.2.1

/-- **Infinitely many local non-global minimizers in `\eqref{eq:ex3}` on `(QQ2)`**:
the set of local non-global minimizers of `quadForm ex57A₀` on `qq2FeasibleSet ex57A₁ ex57A₂` is
infinite, containing the entire punctured circle `C₁ \ {(0, 0, ±1)}`. -/
theorem ex57_infinite_localNonGlobalMin :
    Set.Infinite {x : EuclideanSpace ℝ (Fin 3) |
      IsLocalNonGlobalMinOn (quadForm ex57A₀) (qq2FeasibleSet ex57A₁ ex57A₂) x} := by
  refine (Set.infinite_range_of_injective (ex57Circle1Point_injective one_ne_zero)).mono ?_
  rintro _ ⟨t, rfl⟩
  exact (ex57_c1_localNonGlobalMin_nonStrict (by norm_num : (1 : ℝ) ^ 2 = 1)).2.2.1

/-- **Observation 5.6 (existence of non-strict and infinitely many local non-global minimizers)**:
there exists an instance of `(QQ2)` admitting a local non-global minimizer that is not strict, and
having infinitely many local non-global minimizers. -/
theorem obs56_qq2_nonStrict_and_infinite_localNonGlobalMin :
    ∃ (A₀ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ),
      (∃ x : EuclideanSpace ℝ (Fin 3),
        IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x ∧
        ¬ IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) ∧
      Set.Infinite {x : EuclideanSpace ℝ (Fin 3) |
        IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x} :=
  ⟨ex57A₀, ex57A₁, ex57A₂,
    ⟨ex57Circle1Point 1 0,
      (ex57_c1_localNonGlobalMin_nonStrict (by norm_num : (1 : ℝ) ^ 2 = 1)).2.2.1,
      (ex57_c1_localNonGlobalMin_nonStrict (by norm_num : (1 : ℝ) ^ 2 = 1)).2.2.2⟩,
    ex57_infinite_localNonGlobalMin⟩

end Observation5_6_Example5_7

end Papers.arxiv_2107_05816
