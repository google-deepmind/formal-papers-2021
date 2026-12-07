module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07604.PentagramDynamics

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Special Orbits of `T_3` and Anti-Diagonal Fixed-Point Polynomial

Formalizes Section 3.2 (`3proof.tex:141-211`) and the anti-diagonal fixed-point calculation of
Section 3.3 (`3proof.tex:236-246`):
* involution on the coordinate axes `{x = 0}` and `{y = 0}`,
* dynamics on the diagonal `\Delta = {y = x}` (fixed points `p_\pm = \pm (1/\sqrt{2}, 1/\sqrt{2})`,
  forward convergence in `\Delta \cap \mathcal{C}`, backward exit away from `p_+`),
* conjugate dynamics on the unit circle `S^1 = D(\Delta)` (backward stability, forward exit away
  from `p_+`),
* disjointness and `T_3^2`-order-`3` dynamics on all four components `L_{\pm 2, 1}, L_{\pm 2, 2}`
  of the singular level sets `\Psi = \pm 2`,
* the degree-`10` polynomial governing `T_3^2(x, -x) \in \{y = -x\}` for Lemma 3.1.

## Main declarations

* `Papers.arxiv_2108_07604.t3Map_axis_x`, `t3Map_axis_y`
* `Papers.arxiv_2108_07604.t3Map_diag`, `t3Map_diag_fixed_pos`, `t3Map_diag_fixed_neg`,
  `t3Map_diag_fixed_iff`, `tendsto_t3Map_diag_pos`, `exists_t3InvMap_exit_diag`
* `Papers.arxiv_2108_07604.t3InvMap_t3Map_of_mem_convexOctaRegion`,
  `t3InvMap_circle_iterate_mem_convexOctaRegion`, `exists_forward_exit_circle`
* `Papers.arxiv_2108_07604.psi_line_plus_two`, `psi_line_minus_two`,
  `psi_circle_plus_two`, `psi_circle_minus_two`,
  `t3Map_six_line_minus_two`, `t3Map_six_line_plus_two`,
  `t3Map_six_circle_minus_two`, `t3Map_six_circle_plus_two`
* `Papers.arxiv_2108_07604.antiDiagFixedPoly`, `t3Map_sq_antiDiag_sum`,
  `antiDiagFixedPoly_eq_zero_iff`, `psi_antiDiagFixed_antisymm`

## Source correspondence

* `3proof.tex` lines 141–211 (``), 236–246.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Filter
open scoped Topology

private lemma sigma1_iterate_t3Map (k : ℕ) (p : ℝ × ℝ) :
    sigma1 ((t3Map^[k]) p) = (t3Map^[k]) (sigma1 p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hs : sigma1 (sigma1 p) = p := by obtain ⟨a, b⟩ := p; rfl
    have h := sigma1_t3Map_sigma1 (sigma1 p)
    rw [hs] at h
    exact congrArg (t3Map^[k]) h

/-! ### 1. Coordinate Axes (`3proof.tex:141-148`) -/

/-- `T_3(x, 0) = (-x, 0)` (`3proof.tex:144`). -/
theorem t3Map_axis_x {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) : t3Map (x, 0) = (-x, 0) := by
  have hden : t3Denom x 0 = x ^ 2 * (x + 1) ^ 3 := by rw [t3Denom_factor]; ring
  simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden, Prod.mk.injEq]
  exact ⟨by field_simp [hx0, hx1]; ring, by ring⟩

/-- `T_3(0, y) = (0, -y)` (`3proof.tex:145`). -/
theorem t3Map_axis_y {y : ℝ} (hy0 : y ≠ 0) (hy1 : y + 1 ≠ 0) : t3Map (0, y) = (0, -y) := by
  have h := congr_arg sigma1 (t3Map_axis_x hy0 hy1)
  have hsig : sigma1 (t3Map (y, 0)) = t3Map (0, y) := sigma1_t3Map_sigma1 (0, y)
  rw [hsig] at h
  simp only [sigma1_def] at h
  exact h

/-- `T_3` is an involution on `{y = 0}` away from `{0, \pm 1}` (`3proof.tex:147`). -/
theorem t3Map_sq_axis_x {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) (hxm1 : -x + 1 ≠ 0) :
    (t3Map^[2]) (x, 0) = (x, 0) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, t3Map_axis_x hx0 hx1,
    t3Map_axis_x (neg_ne_zero.mpr hx0) hxm1, neg_neg]

/-- `T_3` is an involution on `{x = 0}` away from `{0, \pm 1}` (`3proof.tex:147`). -/
theorem t3Map_sq_axis_y {y : ℝ} (hy0 : y ≠ 0) (hy1 : y + 1 ≠ 0) (hym1 : -y + 1 ≠ 0) :
    (t3Map^[2]) (0, y) = (0, y) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, t3Map_axis_y hy0 hy1,
    t3Map_axis_y (neg_ne_zero.mpr hy0) hym1, neg_neg]

/-! ### 2. Diagonal Line `\Delta = \{y = x\}` (`3proof.tex:151-173`) -/

/-- `T_3(x, x) = ((1 + x)/(1 + 2x), (1 + x)/(1 + 2x))` (`3proof.tex:157`). -/
theorem t3Map_diag {x : ℝ} (hx0 : x ≠ 0) (hx1 : 2 * x + 1 ≠ 0) :
    t3Map (x, x) = ((1 + x) / (1 + 2 * x), (1 + x) / (1 + 2 * x)) := by
  have h1 : 1 + 2 * x ≠ 0 := fun h0 ↦ hx1 (by linear_combination h0)
  have hden : t3Denom x x = 4 * x ^ 4 * (1 + 2 * x) := by rw [t3Denom_factor]; ring
  simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden, Prod.mk.injEq]
  constructor <;> · field_simp [hx0, h1]; ring

/-- Fixed point `p_+ = (1/\sqrt{2}, 1/\sqrt{2})` on `\Delta` (`3proof.tex:162`). -/
theorem t3Map_diag_fixed_pos :
    t3Map (1 / Real.sqrt 2, 1 / Real.sqrt 2) = (1 / Real.sqrt 2, 1 / Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 + 2 * (1 / Real.sqrt 2) ≠ 0 := by positivity
  rw [t3Map_diag (by positivity) (by positivity)]
  have hval : (1 + 1 / Real.sqrt 2) / (1 + 2 * (1 / Real.sqrt 2)) = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff h1 hs]; field_simp [hs]; nlinarith
  rw [hval]

/-- Fixed point `p_- = (-1/\sqrt{2}, -1/\sqrt{2})` on `\Delta` (`3proof.tex:162`). -/
theorem t3Map_diag_fixed_neg :
    t3Map (-1 / Real.sqrt 2, -1 / Real.sqrt 2) = (-1 / Real.sqrt 2, -1 / Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 + 2 * (-1 / Real.sqrt 2) ≠ 0 := by intro h0; field_simp [hs] at h0; nlinarith
  rw [t3Map_diag (by positivity) (fun h0 ↦ h1 (by linear_combination h0))]
  have hval : (1 + -1 / Real.sqrt 2) / (1 + 2 * (-1 / Real.sqrt 2)) = -1 / Real.sqrt 2 := by
    rw [div_eq_div_iff h1 hs]; field_simp [hs]; nlinarith
  rw [hval]

/-- `p_\pm = \pm (1/\sqrt{2}, 1/\sqrt{2})` are the unique fixed points of `T_3` on `\Delta`
(`3proof.tex:160-163`). -/
theorem t3Map_diag_fixed_iff {x : ℝ} (hx0 : x ≠ 0) (hx1 : 2 * x + 1 ≠ 0) :
    t3Map (x, x) = (x, x) ↔ x = 1 / Real.sqrt 2 ∨ x = -1 / Real.sqrt 2 := by
  have h1 : 1 + 2 * x ≠ 0 := fun h0 ↦ hx1 (by linear_combination h0)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [t3Map_diag hx0 hx1, Prod.mk.injEq, and_self, div_eq_iff h1]
  have heq : (1 + x = x * (1 + 2 * x)) ↔ x ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by field_simp [hs]; linarith
    rw [hr]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, sq_eq_sq_iff_eq_or_eq_neg, neg_div]

theorem mem_convexOctaRegion_diag_iff {x : ℝ} :
    (x, x) ∈ convexOctaRegion ↔ 1 / 2 < x ∧ x < 1 := by
  rw [mem_convexOctaRegion_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith [sq_nonneg (x - 1)]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩⟩

/-- Inverse formula `T_3^{-1}(x, x) = ((1 - x)/(2x - 1), (1 - x)/(2x - 1))` on `\Delta`. -/
theorem t3InvMap_diag {x : ℝ} (hx0 : x ≠ 0) (hx1 : 1 - 2 * x ≠ 0) :
    t3InvMap (x, x) = ((1 - x) / (2 * x - 1), (1 - x) / (2 * x - 1)) := by
  simp only [t3InvMap_def, sigma2_def]
  rw [t3Map_diag (neg_ne_zero.mpr hx0) (fun h0 ↦ hx1 (by linear_combination h0))]
  have h21 : 2 * x - 1 ≠ 0 := fun h0 ↦ hx1 (by linear_combination -h0)
  have h12 : 1 + 2 * -x ≠ 0 := fun h0 ↦ hx1 (by linear_combination h0)
  simp only [Prod.mk.injEq, and_self]
  rw [neg_div', div_eq_div_iff h12 h21]
  ring

private lemma t3Map_diag_iterate {x : ℝ} (h : (x, x) ∈ convexOctaRegion) (k : ℕ) :
    ∃ xk : ℝ, (t3Map^[k]) (x, x) = (xk, xk) ∧ (xk, xk) ∈ convexOctaRegion := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl, h⟩
  | succ k ih =>
    obtain ⟨hx1, hx2⟩ := mem_convexOctaRegion_diag_iff.mp h
    have hx' : ((1 + x) / (1 + 2 * x), (1 + x) / (1 + 2 * x)) ∈ convexOctaRegion := by
      rw [mem_convexOctaRegion_diag_iff]
      exact ⟨by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith,
        by rw [div_lt_one (by linarith)]; linarith⟩
    obtain ⟨xk, heq, hxk⟩ := ih hx'
    refine ⟨xk, ?_, hxk⟩
    rw [Function.iterate_succ_apply, t3Map_diag (by linarith) (by linarith), heq]

/-- Forward stability of `\Delta \cap \mathcal{C}` under `T_3` (`3proof.tex:169`). -/
theorem t3Map_diag_iterate_mem_convexOctaRegion {x : ℝ} (h : (x, x) ∈ convexOctaRegion) (j : ℕ) :
    (t3Map^[j]) (x, x) ∈ convexOctaRegion := by
  obtain ⟨_, heq, hmem⟩ := t3Map_diag_iterate h j
  rwa [heq]

private lemma diag_step_diff (u r : ℝ) (hr : 2 * r ^ 2 = 1) (hu : 1 + 2 * u ≠ 0) :
    (1 + u) / (1 + 2 * u) - r = ((1 - 2 * r) / (1 + 2 * u)) * (u - r) := by
  apply mul_left_cancel₀ hu
  calc (1 + 2 * u) * ((1 + u) / (1 + 2 * u) - r)
      = (1 + 2 * u) * ((1 + u) / (1 + 2 * u)) - (1 + 2 * u) * r := by ring
    _ = (1 + u) - (1 + 2 * u) * r := by rw [mul_div_cancel₀ _ hu]
    _ = (1 - 2 * r) * (u - r) - (2 * r ^ 2 - 1) := by ring
    _ = ((1 + 2 * u) * ((1 - 2 * r) / (1 + 2 * u))) * (u - r) := by
        rw [hr, mul_div_cancel₀ _ hu]; ring
    _ = (1 + 2 * u) * (((1 - 2 * r) / (1 + 2 * u)) * (u - r)) := by ring

/-- Every forward orbit in `\Delta \cap \mathcal{C}` converges to `p_+` (`3proof.tex:165-169`). -/
theorem tendsto_t3Map_diag_pos {x : ℝ} (h : (x, x) ∈ convexOctaRegion) :
    Tendsto (fun j : ℕ ↦ ((t3Map^[j]) (x, x)).1) atTop (𝓝 (1 / Real.sqrt 2)) := by
  set r := 1 / Real.sqrt 2
  have hs_pos : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : 2 * r ^ 2 = 1 := by simp only [r]; field_simp [hs_pos.ne']; linarith
  have hr_half : 1 / 2 < r := by
    rw [div_lt_div_iff₀ (by norm_num) hs_pos]; nlinarith
  have hr1 : r < 1 := by simp only [r]; rw [div_lt_one hs_pos]; nlinarith
  have hstep : ∀ u : ℝ, (u, u) ∈ convexOctaRegion →
      |(t3Map (u, u)).1 - r| ≤ (1 / 2) * |u - r| := by
    intro u hu
    obtain ⟨hu1, _⟩ := mem_convexOctaRegion_diag_iff.mp hu
    have hden : 2 < 1 + 2 * u := by linarith
    rw [t3Map_diag (by linarith) (by linarith)]
    have hdiff := diag_step_diff u r hr2 (by linarith)
    have hcoeff : |(1 - 2 * r) / (1 + 2 * u)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + 2 * u), abs_of_neg (by linarith)]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hbound : ∀ j : ℕ, |((t3Map^[j]) (x, x)).1 - r| ≤ (1 / 2 : ℝ) ^ j * |x - r| := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨xj, hxj_eq, hxj_mem⟩ := t3Map_diag_iterate h j
      rw [Function.iterate_succ_apply', hxj_eq]
      have hs := hstep xj hxj_mem
      rw [hxj_eq] at ih
      calc |(t3Map (xj, xj)).1 - r| ≤ (1 / 2) * |xj - r| := hs
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * |x - r|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (j + 1) * |x - r| := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * |x - r|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const |x - r|
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hN' := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  exact lt_of_le_of_lt (hbound j) hN'

private lemma t3InvMap_diag_mem_eq {u : ℝ} (hu : (u, u) ∈ convexOctaRegion) :
    0 < (1 - u) / (2 * u - 1) ∧ t3InvMap (u, u) = ((1 - u) / (2 * u - 1), (1 - u) / (2 * u - 1)) ∧
      t3Map ((1 - u) / (2 * u - 1), (1 - u) / (2 * u - 1)) = (u, u) := by
  obtain ⟨hu1, hu2⟩ := mem_convexOctaRegion_diag_iff.mp hu
  have hden : 0 < 2 * u - 1 := by linarith
  have hpos : 0 < (1 - u) / (2 * u - 1) := div_pos (by linarith) hden
  refine ⟨hpos, t3InvMap_diag (by linarith) (by linarith), ?_⟩
  rw [t3Map_diag hpos.ne' (by positivity)]
  have hnum : 1 + (1 - u) / (2 * u - 1) = u / (2 * u - 1) := by
    rw [add_div' _ _ _ hden.ne']; congr 1; ring
  have hden' : 1 + 2 * ((1 - u) / (2 * u - 1)) = 1 / (2 * u - 1) := by
    rw [mul_div_assoc', add_div' _ _ _ hden.ne']; congr 1; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden.ne', div_one]

private lemma invDiag_step_diff (u r : ℝ) (hr : 2 * r ^ 2 = 1) (hu : 2 * u - 1 ≠ 0) :
    (1 - u) / (2 * u - 1) - r = -(1 + 2 * r) * (u - r) / (2 * u - 1) := by
  apply mul_left_cancel₀ hu
  calc (2 * u - 1) * ((1 - u) / (2 * u - 1) - r)
      = (2 * u - 1) * ((1 - u) / (2 * u - 1)) - (2 * u - 1) * r := by ring
    _ = (1 - u) - (2 * u - 1) * r := by rw [mul_div_cancel₀ _ hu]
    _ = -(1 + 2 * r) * (u - r) - (2 * r ^ 2 - 1) := by ring
    _ = -(1 + 2 * r) * (u - r) := by rw [hr]; ring
    _ = (2 * u - 1) * (-(1 + 2 * r) * (u - r) / (2 * u - 1)) := by
        rw [mul_div_cancel₀ _ hu]

private lemma first_exit_of_iterate {α : Type*} (f : α → α) (S : Set α) (x : α)
    (hx : ∃ m : ℕ, (f^[m]) x ∉ S) :
    ∃ m : ℕ, (∀ k < m, (f^[k]) x ∈ S) ∧ (f^[m]) x ∉ S := by
  classical
  exact ⟨Nat.find hx, fun k hk ↦ not_not.mp (Nat.find_min hx hk), Nat.find_spec hx⟩

/-- Backward exit from `\mathcal{C}` along `(\Delta \cap \mathcal{C}) \setminus \{p_+\}` under
`T_3^{-1}` (`3proof.tex:172-173`). -/
theorem exists_t3InvMap_exit_diag {x : ℝ} (h : (x, x) ∈ convexOctaRegion)
    (hne : x ≠ 1 / Real.sqrt 2) :
    ∃ m : ℕ, 0 < m ∧ (∀ k < m, (t3InvMap^[k]) (x, x) ∈ convexOctaRegion) ∧
      (t3InvMap^[m]) (x, x) ∉ convexOctaRegion := by
  let invD : ℝ → ℝ := fun u ↦ (1 - u) / (2 * u - 1)
  set r := 1 / Real.sqrt 2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : 2 * r ^ 2 = 1 := by simp only [r]; field_simp [hs.ne']; linarith
  have hr_half : 1 / 2 < r := by rw [div_lt_div_iff₀ (by norm_num) hs]; nlinarith
  have hr1 : r < 1 := by simp only [r]; rw [div_lt_one hs]; nlinarith
  have hgrow_step : ∀ u : ℝ, (u, u) ∈ convexOctaRegion → 2 * |u - r| ≤ |invD u - r| := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_convexOctaRegion_diag_iff.mp hu
    have hden : 0 < 2 * u - 1 := by linarith
    have hdiff : invD u - r = -(1 + 2 * r) * (u - r) / (2 * u - 1) :=
      invDiag_step_diff u r hr2 hden.ne'
    have hscale : 2 ≤ (1 + 2 * r) / (2 * u - 1) := by
      rw [le_div_iff₀ hden]; nlinarith
    rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + 2 * r),
      abs_of_pos hden]
    calc 2 * |u - r| ≤ ((1 + 2 * r) / (2 * u - 1)) * |u - r| :=
          mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
      _ = (1 + 2 * r) * |u - r| / (2 * u - 1) := by ring
  have hexit_invD : ∃ m : ℕ, (invD^[m] x, invD^[m] x) ∉ convexOctaRegion := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ n : ℕ, (2 : ℝ) ^ n * |x - r| ≤ |invD^[n] x - r| := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        calc (2 : ℝ) ^ (n + 1) * |x - r| = 2 * ((2 : ℝ) ^ n * |x - r|) := by ring
          _ ≤ 2 * |invD^[n] x - r| := by linarith
          _ ≤ |invD (invD^[n] x) - r| := hgrow_step _ (hall n)
    have hne_abs : 0 < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x - r|)
    have h1 : 1 < (n : ℝ) * |x - r| := (div_lt_iff₀ hne_abs).mp hn
    have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h3 : 1 < |invD^[n] x - r| := by nlinarith [hgrow n]
    obtain ⟨hu1, hu2⟩ := mem_convexOctaRegion_diag_iff.mp (hall n)
    have h4 : |invD^[n] x - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨m, hall_lt, hm_out⟩ := first_exit_of_iterate invD {u | (u, u) ∈ convexOctaRegion} x
    hexit_invD
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ hm_out ?_
    simpa [hm0] using h
  have hagree : ∀ k ≤ m, (t3InvMap^[k]) (x, x) = (invD^[k] x, invD^[k] x) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      rw [Function.iterate_succ_apply' t3InvMap, Function.iterate_succ_apply' invD, ih hk'.le,
        (t3InvMap_diag_mem_eq (hall_lt k hk')).2.1]
  refine ⟨m, hm_pos, fun k hk ↦ ?_, ?_⟩
  · rw [hagree k hk.le]; exact hall_lt k hk
  · rw [hagree m le_rfl]; exact hm_out

/-- Preimage exit formulation along `\Delta \setminus \{p_+\}` (`3proof.tex:172-173`). -/
theorem exists_backward_exit_diag {x : ℝ} (h : (x, x) ∈ convexOctaRegion)
    (hne : x ≠ 1 / Real.sqrt 2) :
    ∃ (m : ℕ) (q : ℝ × ℝ), 0 < m ∧ (t3Map^[m]) q = (x, x) ∧ q ∉ convexOctaRegion := by
  obtain ⟨m, hm_pos, hall_lt, hm_out⟩ := exists_t3InvMap_exit_diag h hne
  refine ⟨m, (t3InvMap^[m]) (x, x), hm_pos, ?_, hm_out⟩
  have hdiag : ∀ k < m, ∃ u : ℝ, (t3InvMap^[k]) (x, x) = (u, u) ∧ (u, u) ∈ convexOctaRegion := by
    intro k hk
    induction k with
    | zero => exact ⟨x, rfl, h⟩
    | succ k ih =>
      obtain ⟨uk, heq, huk⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
      have hmem := hall_lt (k + 1) hk
      rw [Function.iterate_succ_apply' t3InvMap, heq, (t3InvMap_diag_mem_eq huk).2.1] at hmem ⊢
      exact ⟨_, rfl, hmem⟩
  clear hm_out hm_pos
  induction m with
  | zero => rfl
  | succ k ih =>
    obtain ⟨uk, huk_eq, huk⟩ := hdiag k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply t3Map, Function.iterate_succ_apply' t3InvMap, huk_eq,
      (t3InvMap_diag_mem_eq huk).2.1, (t3InvMap_diag_mem_eq huk).2.2, ← huk_eq]
    exact ih (fun j hj ↦ hall_lt j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      (fun j hj ↦ hdiag j (Nat.lt_trans hj (Nat.lt_succ_self k)))

/-! ### 3. Unit Circle `S^1 = D(\Delta)` (`3proof.tex:176-192`) -/

private lemma sq_sub_one_add_sq_pos {x y : ℝ} (hy : y ≠ 0) : 0 < x ^ 2 - 2 * x + y ^ 2 + 1 := by
  have h : x ^ 2 - 2 * x + y ^ 2 + 1 = (x - 1) ^ 2 + y ^ 2 := by ring
  rw [h]; positivity

/-- `T_3^{-1}(T_3(p)) = p` whenever both `p` and `T_3(p)` lie in `convexOctaRegion`. -/
theorem t3InvMap_t3Map_of_mem_convexOctaRegion {p : ℝ × ℝ} (hp : p ∈ convexOctaRegion)
    (htp : t3Map p ∈ convexOctaRegion) : t3InvMap (t3Map p) = p := by
  obtain ⟨hx, hy⟩ := convexOctaRegion_pos hp
  obtain ⟨hsum, _⟩ := mem_convexOctaRegion_iff.mp hp
  obtain ⟨hx', hy'⟩ := convexOctaRegion_pos htp
  obtain ⟨hsum', hdisk'⟩ := mem_convexOctaRegion_iff.mp htp
  set q := sigma2 p
  have hinvq : t3InvMap q = sigma2 (t3Map p) := by
    simp only [t3InvMap_def, q, sigma2_def, neg_neg]
  have h1 : q.1 ≠ 0 := neg_ne_zero.mpr hx.ne'
  have h2 : q.2 ≠ 0 := neg_ne_zero.mpr hy.ne'
  have h3 : q.1 + q.2 - 1 ≠ 0 := by simp only [q, sigma2_def]; linarith
  have h4 : q.1 ^ 2 - q.1 + q.2 ^ 2 - q.2 ≠ 0 := by simp only [q, sigma2_def]; nlinarith
  have h5 : (t3InvMap q).1 ≠ 0 := by rw [hinvq]; exact neg_ne_zero.mpr hx'.ne'
  have h6 : (t3InvMap q).2 ≠ 0 := by rw [hinvq]; exact neg_ne_zero.mpr hy'.ne'
  have h7 : (t3InvMap q).1 + (t3InvMap q).2 + 1 ≠ 0 := by
    rw [hinvq]; simp only [sigma2_def, t3Map_def]; linarith
  have h8 : (t3InvMap q).1 ^ 2 + (t3InvMap q).1 + (t3InvMap q).2 ^ 2 + (t3InvMap q).2 ≠ 0 := by
    rw [hinvq]; simp only [sigma2_def, t3Map_def]; intro h0; nlinarith
  have hrec := t3Map_sigma2_t3Map_sigma2 h1 h2 h3 h4 h5 h6 h7 h8
  simp only [q, sigma2_def, neg_neg] at hrec
  have hs := congrArg sigma2 hrec
  simpa only [t3InvMap_def, sigma2_def, neg_neg] using hs

/-- `D(\Delta) \subseteq S^1` (`3proof.tex:183`). -/
theorem dualMap_diag_on_circle {u : ℝ} (hu : u ≠ 0) :
    (dualMap (u, u)).1 ^ 2 + (dualMap (u, u)).2 ^ 2 = 1 := by
  have hd : u ^ 2 - 2 * u + u ^ 2 + 1 ≠ 0 := (sq_sub_one_add_sq_pos hu).ne'
  simp only [dualMap_def]
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero hu hd))]
  ring

private lemma mem_convexOctaRegion_of_circle_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a ^ 2 + b ^ 2 = 1) : (a, b) ∈ convexOctaRegion := by
  rw [mem_convexOctaRegion_iff]
  have hab : 1 < a + b := by nlinarith [mul_pos ha hb]
  refine ⟨hab, ?_⟩
  have hid : (a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2 = a ^ 2 + b ^ 2 - (a + b) + 1 / 2 := by ring
  linarith

private lemma dualMap_diag_mem_convexOctaRegion {u : ℝ} (hu : (u, u) ∈ convexOctaRegion) :
    dualMap (u, u) ∈ convexOctaRegion ∧ (dualMap (u, u)).1 ^ 2 + (dualMap (u, u)).2 ^ 2 = 1 := by
  obtain ⟨hu1, hu2⟩ := mem_convexOctaRegion_diag_iff.mp hu
  have hd_pos : 0 < u * (u ^ 2 - 2 * u + u ^ 2 + 1) :=
    mul_pos (by linarith) (sq_sub_one_add_sq_pos (by linarith))
  have ha_pos : 0 < (dualMap (u, u)).1 := by
    simp only [dualMap_def]
    exact div_pos (mul_pos (by linarith) (by linarith)) hd_pos
  have hb_pos : 0 < (dualMap (u, u)).2 := by
    simp only [dualMap_def]
    refine div_pos ?_ hd_pos
    have hid : -u * (u ^ 2 - u + u ^ 2 - u) = 2 * u ^ 2 * (1 - u) := by ring
    rw [hid]; positivity
  have hc := dualMap_diag_on_circle (u := u) (by linarith)
  exact ⟨mem_convexOctaRegion_of_circle_pos ha_pos hb_pos hc, hc⟩

/-- `D` restricts to an involution between `S^1 \cap \mathcal{C}` and `\Delta \cap \mathcal{C}`
(`3proof.tex:181-183`). -/
theorem dualMap_circle_mem_diag {a b : ℝ} (h : (a, b) ∈ convexOctaRegion)
    (hc : a ^ 2 + b ^ 2 = 1) :
    ∃ u : ℝ, (u, u) ∈ convexOctaRegion ∧ dualMap (a, b) = (u, u) ∧ dualMap (u, u) = (a, b) := by
  obtain ⟨ha, hb⟩ := convexOctaRegion_pos h
  obtain ⟨hab, _⟩ := mem_convexOctaRegion_iff.mp h
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  have hd : a ^ 2 - 2 * a + b ^ 2 + 1 ≠ 0 := (sq_sub_one_add_sq_pos hb.ne').ne'
  let u := b * (a + b - 1) / (a * (a ^ 2 - 2 * a + b ^ 2 + 1))
  have h1 : a ^ 2 - a + b ^ 2 - b ≠ 0 := by linarith
  have h2 : a + b - 1 ≠ 0 := by linarith
  have hnum_eq : -b * (a ^ 2 - a + b ^ 2 - b) = b * (a + b - 1) := by linear_combination -b * hc
  have hdual : dualMap (a, b) = (u, u) := by
    simp only [dualMap_def, u, Prod.mk.injEq]
    exact ⟨trivial, by rw [hnum_eq]⟩
  have hu_mem : (u, u) ∈ convexOctaRegion := by
    rw [mem_convexOctaRegion_diag_iff]
    have hden : 0 < a * (a ^ 2 - 2 * a + b ^ 2 + 1) := mul_pos ha (sq_sub_one_add_sq_pos hb.ne')
    constructor
    · simp only [u]; rw [div_lt_div_iff₀ (by norm_num) hden]; nlinarith
    · simp only [u]; rw [div_lt_one hden]; nlinarith
  exact ⟨u, hu_mem, hdual, hdual ▸ dualMap_dualMap ha.ne' hb.ne' h1 h2⟩

/-- Conjugacy `T_3^{-1}(D(u, u)) = D(T_3(u, u))` on `\Delta \cap \mathcal{C}`
(`3proof.tex:184-186`). -/
theorem t3InvMap_dualMap_diag {u : ℝ} (hu : (u, u) ∈ convexOctaRegion) :
    t3InvMap (dualMap (u, u)) = dualMap (t3Map (u, u)) := by
  obtain ⟨u1, hu1_eq, hu1_mem⟩ := t3Map_diag_iterate hu 1
  rw [Function.iterate_one] at hu1_eq
  have hd_u1 : dualMap (t3Map (u, u)) ∈ convexOctaRegion := by
    rw [hu1_eq]; exact (dualMap_diag_mem_convexOctaRegion hu1_mem).1
  have hd_u : dualMap (u, u) ∈ convexOctaRegion :=
    (dualMap_diag_mem_convexOctaRegion hu).1
  have hconj := t3Map_dualMap_t3Map_of_pos (p := (u, u))
    (convexOctaRegion_pos hu).1 (convexOctaRegion_pos hu).2
    (by rw [hu1_eq]; exact (convexOctaRegion_pos hu1_mem).1.ne')
    (by rw [hu1_eq]; exact (convexOctaRegion_pos hu1_mem).2.ne')
  rw [← hconj]
  exact t3InvMap_t3Map_of_mem_convexOctaRegion hd_u1 (by rw [hconj]; exact hd_u)

/-- Backward stability of `S^1 \cap \mathcal{C}` under `T_3^{-1}` (`3proof.tex:187`). -/
theorem t3InvMap_circle_iterate_mem_convexOctaRegion {a b : ℝ} (h : (a, b) ∈ convexOctaRegion)
    (hc : a ^ 2 + b ^ 2 = 1) (j : ℕ) :
    (t3InvMap^[j]) (a, b) ∈ convexOctaRegion ∧
      ((t3InvMap^[j]) (a, b)).1 ^ 2 + ((t3InvMap^[j]) (a, b)).2 ^ 2 = 1 := by
  obtain ⟨u, hu_mem, _, hdu⟩ := dualMap_circle_mem_diag h hc
  have hformula : ∀ k : ℕ, (t3InvMap^[k]) (dualMap (u, u)) = dualMap ((t3Map^[k]) (u, u)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨uk, huk_eq, huk_mem⟩ := t3Map_diag_iterate hu_mem k
      rw [Function.iterate_succ_apply' t3InvMap, ih, huk_eq, t3InvMap_dualMap_diag huk_mem,
        ← huk_eq, ← Function.iterate_succ_apply' t3Map]
  rw [← hdu, hformula j]
  obtain ⟨uj, huj_eq, huj_mem⟩ := t3Map_diag_iterate hu_mem j
  rw [huj_eq]
  exact dualMap_diag_mem_convexOctaRegion huj_mem

/-- Backward stability of `S^1 \cap \mathcal{C}` stated via forward `T_3`-preimages
(`3proof.tex:187`). -/
theorem exists_backward_orbit_circle {a b : ℝ} (h : (a, b) ∈ convexOctaRegion)
    (hc : a ^ 2 + b ^ 2 = 1) (j : ℕ) :
    ∃ q : ℝ × ℝ, q ∈ convexOctaRegion ∧ q.1 ^ 2 + q.2 ^ 2 = 1 ∧ (t3Map^[j]) q = (a, b) := by
  obtain ⟨u, hu_mem, _, hdu⟩ := dualMap_circle_mem_diag h hc
  obtain ⟨uj, huj_eq, huj_mem⟩ := t3Map_diag_iterate hu_mem j
  refine ⟨dualMap (uj, uj), (dualMap_diag_mem_convexOctaRegion huj_mem).1,
    (dualMap_diag_mem_convexOctaRegion huj_mem).2, ?_⟩
  rw [← hdu, ← huj_eq]
  suffices hconj_iter : ∀ k : ℕ, ∀ v : ℝ, (v, v) ∈ convexOctaRegion →
      (t3Map^[k]) (dualMap ((t3Map^[k]) (v, v))) = dualMap (v, v) from
    hconj_iter j u hu_mem
  intro k
  induction k with
  | zero => intro v _; rfl
  | succ k ih =>
    intro v hv
    obtain ⟨vk, hvk_eq, hvk_mem⟩ := t3Map_diag_iterate hv k
    obtain ⟨vk1, hvk1_eq, hvk1_mem⟩ := t3Map_diag_iterate hvk_mem 1
    rw [Function.iterate_one] at hvk1_eq
    rw [Function.iterate_succ_apply t3Map k, Function.iterate_succ_apply' t3Map k]
    rw [hvk_eq, t3Map_dualMap_t3Map_of_pos
      (convexOctaRegion_pos hvk_mem).1 (convexOctaRegion_pos hvk_mem).2
      (by rw [hvk1_eq]; exact (convexOctaRegion_pos hvk1_mem).1.ne')
      (by rw [hvk1_eq]; exact (convexOctaRegion_pos hvk1_mem).2.ne'),
      ← hvk_eq]
    exact ih v hv

/-- Forward exit from `\mathcal{C}` along `(S^1 \cap \mathcal{C}) \setminus \{p_+\}`
(`3proof.tex:188`). -/
theorem exists_forward_exit_circle {a b : ℝ} (h : (a, b) ∈ convexOctaRegion)
    (hc : a ^ 2 + b ^ 2 = 1) (hne : (a, b) ≠ (1 / Real.sqrt 2, 1 / Real.sqrt 2)) :
    ∃ m : ℕ, 0 < m ∧ (∀ k < m, (t3Map^[k]) (a, b) ∈ convexOctaRegion) ∧
      (t3Map^[m]) (a, b) ∉ convexOctaRegion := by
  obtain ⟨u, hu_mem, _, hdu⟩ := dualMap_circle_mem_diag h hc
  have hu_ne : u ≠ 1 / Real.sqrt 2 := by
    intro heq; apply hne
    rw [← hdu, heq]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hd : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) ^ 2 - 2 * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) ^ 2 + 1) ≠ 0 :=
      mul_ne_zero (by positivity) (sq_sub_one_add_sq_pos (by positivity)).ne'
    simp only [dualMap_def, Prod.mk.injEq]
    have hcub : Real.sqrt 2 ^ 3 = Real.sqrt 2 * 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 := by ring
        _ = Real.sqrt 2 * 2 := by rw [hsq]
    constructor <;> (
      rw [div_eq_div_iff hd hs]; field_simp [hs]; ring_nf
      simp only [hsq, hcub]; ring)
  obtain ⟨m, hm_pos, hall_lt, hm_out⟩ := exists_t3InvMap_exit_diag hu_mem hu_ne
  have hdiag : ∀ k < m, ∃ uk : ℝ, (t3InvMap^[k]) (u, u) = (uk, uk) ∧
      (uk, uk) ∈ convexOctaRegion := by
    intro k hk
    induction k with
    | zero => exact ⟨u, rfl, hu_mem⟩
    | succ k ih =>
      obtain ⟨uk, heq, huk⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
      have hmem := hall_lt (k + 1) hk
      rw [Function.iterate_succ_apply' t3InvMap, heq, (t3InvMap_diag_mem_eq huk).2.1] at hmem ⊢
      exact ⟨_, rfl, hmem⟩
  have hconj : ∀ k ≤ m, (t3Map^[k]) (a, b) = dualMap ((t3InvMap^[k]) (u, u)) := by
    intro k hk
    induction k with
    | zero => simp [hdu]
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      obtain ⟨uk, huk_eq, huk_mem⟩ := hdiag k hk_lt
      obtain ⟨hv_pos, hinv_eq, hmap_eq⟩ := t3InvMap_diag_mem_eq huk_mem
      rw [Function.iterate_succ_apply' t3Map, ih hk_lt.le, Function.iterate_succ_apply' t3InvMap,
        huk_eq, hinv_eq]
      set v := (1 - uk) / (2 * uk - 1)
      have hconj1 := t3Map_dualMap_t3Map_of_pos (p := (v, v)) hv_pos hv_pos
        (by rw [hmap_eq]; exact (convexOctaRegion_pos huk_mem).1.ne')
        (by rw [hmap_eq]; exact (convexOctaRegion_pos huk_mem).2.ne')
      rw [hmap_eq] at hconj1
      exact hconj1
  have hexit : ∃ j : ℕ, (t3Map^[j]) (a, b) ∉ convexOctaRegion := by
    refine ⟨m, ?_⟩
    rw [hconj m le_rfl]
    intro hmem
    cases m with
    | zero => exact hm_out hu_mem
    | succ k =>
      obtain ⟨uk, huk_eq, huk_mem⟩ := hdiag k (Nat.lt_succ_self k)
      obtain ⟨hm_pos', hinv_eq, _⟩ := t3InvMap_diag_mem_eq huk_mem
      rw [Function.iterate_succ_apply' t3InvMap, huk_eq, hinv_eq] at hmem hm_out
      set w := (1 - uk) / (2 * uk - 1)
      obtain ⟨hq1, hq2⟩ := convexOctaRegion_pos hmem
      have hd : 0 < w * (w ^ 2 - 2 * w + w ^ 2 + 1) :=
        mul_pos hm_pos' (sq_sub_one_add_sq_pos hm_pos'.ne')
      have hnum1 : 0 < w * (w + w - 1) := (div_pos_iff_of_pos_right hd).mp hq1
      have hnum2 : 0 < -w * (w ^ 2 - w + w ^ 2 - w) := (div_pos_iff_of_pos_right hd).mp hq2
      apply hm_out
      rw [mem_convexOctaRegion_diag_iff]
      exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨k, hk_lt, hk_out⟩ := first_exit_of_iterate t3Map convexOctaRegion (a, b) hexit
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_out (by simpa [hk0] using h)
  exact ⟨k, hk_pos, hk_lt, hk_out⟩

/-! ### 4. Other Special Orbits `L_{\pm 2} = L_{\pm 2, 1} \cup L_{\pm 2, 2}` (`3proof.tex:195-211`)
-/

/-- `\Psi(x, x - 1) = +2` on `L_{+2, 1} = \{y = x - 1\}` (`3proof.tex:198-202`). -/
theorem psi_line_plus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : psi x (x - 1) = 2 := by
  simp only [psi_def]; field_simp [hx0, hx1]; ring

/-- `\Psi(x, x + 1) = -2` on `L_{-2, 1} = \{y = x + 1\}` (`3proof.tex:198-202`). -/
theorem psi_line_minus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) : psi x (x + 1) = -2 := by
  simp only [psi_def]; field_simp [hx0, hx1]; ring

/-- `\Psi(x, y) = +2` on `L_{+2, 2} = \{(x + 1/2)^2 + (y - 1/2)^2 = 1/2\}`
(`3proof.tex:199-202`). -/
theorem psi_circle_plus_two {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : (x + 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 = 1 / 2) : psi x y = 2 := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hq : x ^ 2 + x + y ^ 2 - y = 0 := by linear_combination hc
  simp only [psi_def, div_eq_iff hxy]
  linear_combination (x - y - 1) * hq

/-- `\Psi(x, y) = -2` on `L_{-2, 2} = \{(x - 1/2)^2 + (y + 1/2)^2 = 1/2\}`
(`3proof.tex:199-202`). -/
theorem psi_circle_minus_two {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : (x - 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 = 1 / 2) : psi x y = -2 := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hq : x ^ 2 - x + y ^ 2 + y = 0 := by linear_combination hc
  simp only [psi_def, div_eq_iff hxy]
  linear_combination (x - y + 1) * hq

/-- Exact decomposition `\Psi = +2 \iff L_{+2, 1} \cup L_{+2, 2}` (`3proof.tex:200-202`). -/
theorem psi_eq_two_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    psi x y = 2 ↔ y = x - 1 ∨ (x + 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 = 1 / 2 := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hid : (x - y) * (x ^ 2 + y ^ 2 - 1) - 2 * (x * y) =
      (x - y - 1) * ((x + 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 - 1 / 2) := by ring
  rw [psi_def, div_eq_iff hxy, ← sub_eq_zero, hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) Or.inr⟩

/-- Exact decomposition `\Psi = -2 \iff L_{-2, 1} \cup L_{-2, 2}` (`3proof.tex:200-202`). -/
theorem psi_eq_neg_two_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    psi x y = -2 ↔ y = x + 1 ∨ (x - 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 = 1 / 2 := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hid : (x - y) * (x ^ 2 + y ^ 2 - 1) - (-2) * (x * y) =
      (x - y + 1) * ((x - 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 - 1 / 2) := by ring
  rw [psi_def, div_eq_iff hxy, ← sub_eq_zero, hid, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) Or.inr⟩

/-- `L_{+2, 1}` and `L_{+2, 2}` are disjoint (`3proof.tex:204-205`). -/
theorem disjoint_level_plus_two (x y : ℝ) :
    ¬ (y = x - 1 ∧ (x + 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 = 1 / 2) := by
  rintro ⟨rfl, hc⟩
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- `L_{-2, 1}` and `L_{-2, 2}` are disjoint (`3proof.tex:204-205`). -/
theorem disjoint_level_minus_two (x y : ℝ) :
    ¬ (y = x + 1 ∧ (x - 1 / 2) ^ 2 + (y + 1 / 2) ^ 2 = 1 / 2) := by
  rintro ⟨rfl, hc⟩
  nlinarith [sq_nonneg (x + 1 / 2)]

/-- `T_3` maps `L_{-2, 1}` into `L_{-2, 2}` (`3proof.tex:206`). -/
theorem t3Map_line_minus_two {x : ℝ} (hx1 : x + 1 ≠ 0) :
    t3Map (x, x + 1) = (x * (x + 1) / (x ^ 2 + 1), -(x + 1) / (x ^ 2 + 1)) ∧
      ((t3Map (x, x + 1)).1 - 1 / 2) ^ 2 + ((t3Map (x, x + 1)).2 + 1 / 2) ^ 2 = 1 / 2 := by
  have hsq : x ^ 2 + 1 ≠ 0 := by positivity
  have hden : t3Denom x (x + 1) = 8 * (x + 1) ^ 3 * (x ^ 2 + 1) := by
    rw [t3Denom_factor]; ring
  have hstep : t3Map (x, x + 1) = (x * (x + 1) / (x ^ 2 + 1), -(x + 1) / (x ^ 2 + 1)) := by
    simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden, Prod.mk.injEq]
    constructor <;> · field_simp [hx1, hsq]; ring
  refine ⟨hstep, ?_⟩
  rw [hstep]
  field_simp [hsq]
  ring

/-- `T_3^2(x, x + 1) = ((-1 - x)/x, (-1 - x)/x + 1)` on `L_{-2, 1}` (`3proof.tex:209-210`). -/
theorem t3Map_sq_line_minus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    (t3Map^[2]) (x, x + 1) = ((-1 - x) / x, (-1 - x) / x + 1) := by
  have hsq : x ^ 2 + 1 ≠ 0 := by positivity
  have hstep1 := (t3Map_line_minus_two hx1).1
  have hden2 : t3Denom (x * (x + 1) / (x ^ 2 + 1)) (-(x + 1) / (x ^ 2 + 1)) =
      8 * x ^ 4 * (x + 1) ^ 4 / (x ^ 2 + 1) ^ 4 := by
    rw [t3Denom_factor]; field_simp [hsq]; ring
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    hstep1, t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden2, Prod.mk.injEq]
  constructor <;> · field_simp [hx0, hx1, hsq]; ring

/-- `T_3^2` has order `3` on `L_{-2, 1}` (`3proof.tex:206-210`). -/
theorem t3Map_six_line_minus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    (t3Map^[6]) (x, x + 1) = (x, x + 1) := by
  have hneg : -1 - x ≠ 0 := fun h0 ↦ hx1 (by linear_combination -h0)
  have h1 := t3Map_sq_line_minus_two hx0 hx1
  have hu1 : (-1 - x) / x ≠ 0 := div_ne_zero hneg hx0
  have hu1' : (-1 - x) / x + 1 ≠ 0 := by
    have hid : (-1 - x) / x + 1 = -1 / x := by field_simp [hx0]; ring
    rw [hid]; exact div_ne_zero (by norm_num) hx0
  have h2 := t3Map_sq_line_minus_two hu1 hu1'
  have hu2_id : (-1 - (-1 - x) / x) / ((-1 - x) / x) = -1 / (x + 1) := by
    field_simp [hx0, hx1, hneg]; ring
  rw [hu2_id] at h2
  have hv2 : -1 / (x + 1) ≠ 0 := div_ne_zero (by norm_num) hx1
  have hv2' : -1 / (x + 1) + 1 ≠ 0 := by
    have hid : -1 / (x + 1) + 1 = x / (x + 1) := by field_simp [hx1]; ring
    rw [hid]; exact div_ne_zero hx0 hx1
  have h3 := t3Map_sq_line_minus_two hv2 hv2'
  have hu3_id : (-1 - -1 / (x + 1)) / (-1 / (x + 1)) = x := by
    field_simp [hx1]; ring
  rw [hu3_id] at h3
  have hiter : (t3Map^[6]) (x, x + 1) = (t3Map^[2]) ((t3Map^[2]) ((t3Map^[2]) (x, x + 1))) := rfl
  rw [hiter, h1, h2, h3]

/-- `T_3^2` preserves `L_{+2, 1}` (`3proof.tex:206`). -/
theorem t3Map_sq_line_plus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) :
    (t3Map^[2]) (x, x - 1) = (-1 / (x - 1), -1 / (x - 1) - 1) := by
  have hs := sigma1_iterate_t3Map 2 (x, x - 1)
  have hsq := t3Map_sq_line_minus_two hx1 (by simpa using hx0)
  simp only [sigma1_def, sub_add_cancel] at hs hsq
  rw [hsq] at hs
  have h1 := congrArg sigma1 hs
  simp only [sigma1_def, Prod.mk.injEq] at h1
  refine Prod.ext (h1.1.trans ?_) (h1.2.trans ?_)
  · field_simp [hx1]; ring
  · field_simp [hx1]

/-- `T_3^2` has order `3` on `L_{+2, 1}` (`3proof.tex:206`). -/
theorem t3Map_six_line_plus_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) :
    (t3Map^[6]) (x, x - 1) = (x, x - 1) := by
  have hs := sigma1_iterate_t3Map 6 (x, x - 1)
  have h6 := t3Map_six_line_minus_two hx1 (by simpa using hx0)
  simp only [sigma1_def, sub_add_cancel] at hs h6
  rw [h6] at hs
  have h1 := congrArg sigma1 hs
  simpa [sigma1_def] using h1

private lemma eq_t3Map_line_minus_two_of_circle {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : (u - 1 / 2) ^ 2 + (v + 1 / 2) ^ 2 = 1 / 2) :
    (-u / v ≠ 0 ∧ -u / v + 1 ≠ 0) ∧ t3Map (-u / v, -u / v + 1) = (u, v) := by
  have hq : u ^ 2 - u + v ^ 2 + v = 0 := by linear_combination hc
  have huv : u - v ≠ 0 := by
    intro h0
    have heq : u = v := sub_eq_zero.mp h0
    rw [heq] at hq
    exact hv (by nlinarith)
  have hx0 : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
  have hx1 : -u / v + 1 ≠ 0 := by
    have hid : -u / v + 1 = (v - u) / v := by field_simp [hv]; ring
    rw [hid]; exact div_ne_zero (fun h0 ↦ huv (by linarith)) hv
  refine ⟨⟨hx0, hx1⟩, ?_⟩
  rw [(t3Map_line_minus_two hx1).1, Prod.mk.injEq]
  have hsq : (-u / v) ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff hsq]; field_simp [hv]; linear_combination -hq
  · rw [div_eq_iff hsq]; field_simp [hv]; linear_combination -hq

/-- `T_3` maps `L_{-2, 2}` into `L_{-2, 1}` (`3proof.tex:206`). -/
theorem t3Map_circle_minus_two {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : (u - 1 / 2) ^ 2 + (v + 1 / 2) ^ 2 = 1 / 2) :
    (t3Map (u, v)).2 = (t3Map (u, v)).1 + 1 ∧ (t3Map (u, v)).1 ≠ 0 ∧ (t3Map (u, v)).2 ≠ 0 := by
  obtain ⟨⟨hx0, hx1⟩, heq⟩ := eq_t3Map_line_minus_two_of_circle hu hv hc
  have h2 := t3Map_sq_line_minus_two hx0 hx1
  rw [Function.iterate_succ_apply' t3Map, Function.iterate_one, heq] at h2
  rw [h2]
  refine ⟨rfl, div_ne_zero (fun h0 ↦ hx1 (by linarith)) hx0, ?_⟩
  have hid : (-1 - (-u / v)) / (-u / v) + 1 = v / u := by field_simp [hu, hv]; ring
  rw [hid]
  exact div_ne_zero hv hu

/-- `T_3^2` preserves `L_{-2, 2}` and has order `3` there (`3proof.tex:206`). -/
theorem t3Map_six_circle_minus_two {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : (u - 1 / 2) ^ 2 + (v + 1 / 2) ^ 2 = 1 / 2) :
    (((t3Map^[2]) (u, v)).1 - 1 / 2) ^ 2 + (((t3Map^[2]) (u, v)).2 + 1 / 2) ^ 2 = 1 / 2 ∧
      (t3Map^[6]) (u, v) = (u, v) := by
  obtain ⟨⟨hx0, hx1⟩, heq⟩ := eq_t3Map_line_minus_two_of_circle hu hv hc
  refine ⟨?_, ?_⟩
  · have h2 : (t3Map^[2]) (u, v) = t3Map ((t3Map^[2]) (-u / v, -u / v + 1)) := by
      rw [← heq]; rfl
    rw [h2, t3Map_sq_line_minus_two hx0 hx1]
    have hx'' : (-1 - (-u / v)) / (-u / v) + 1 ≠ 0 := by
      have hid : (-1 - (-u / v)) / (-u / v) + 1 = v / u := by field_simp [hu, hv]; ring
      rw [hid]; exact div_ne_zero hv hu
    exact (t3Map_line_minus_two hx'').2
  · have h6 : (t3Map^[6]) (u, v) = t3Map ((t3Map^[6]) (-u / v, -u / v + 1)) := by
      rw [← heq, ← Function.iterate_succ_apply' t3Map 6, ← Function.iterate_succ_apply t3Map 6]
    rw [h6, t3Map_six_line_minus_two hx0 hx1, heq]

/-- `T_3^2` preserves `L_{+2, 2}` and has order `3` there (`3proof.tex:206`). -/
theorem t3Map_six_circle_plus_two {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : (u + 1 / 2) ^ 2 + (v - 1 / 2) ^ 2 = 1 / 2) :
    (((t3Map^[2]) (u, v)).1 + 1 / 2) ^ 2 + (((t3Map^[2]) (u, v)).2 - 1 / 2) ^ 2 = 1 / 2 ∧
      (t3Map^[6]) (u, v) = (u, v) := by
  have hc' : (v - 1 / 2) ^ 2 + (u + 1 / 2) ^ 2 = 1 / 2 := by linear_combination hc
  obtain ⟨hinv, hord⟩ := t3Map_six_circle_minus_two hv hu hc'
  have hs2 := sigma1_iterate_t3Map 2 (u, v)
  have hs6 := sigma1_iterate_t3Map 6 (u, v)
  simp only [sigma1_def] at hs2 hs6
  refine ⟨?_, ?_⟩
  · have hp1 : ((t3Map^[2]) (u, v)).1 = ((t3Map^[2]) (v, u)).2 := congrArg Prod.snd hs2
    have hp2 : ((t3Map^[2]) (u, v)).2 = ((t3Map^[2]) (v, u)).1 := congrArg Prod.fst hs2
    rw [hp1, hp2]
    linarith
  · rw [hord] at hs6
    have h1 := congrArg sigma1 hs6
    simpa [sigma1_def] using h1

/-! ### 5. Anti-Diagonal Fixed-Point Polynomial for Lemma 3.1 (`3proof.tex:236-246`) -/

/-- Degree-`10` fixed-point polynomial `-1 - 2x^2 + x^4 - 6x^6 + 32x^{10}` of `T_3^2` on `{y = -x}`
(`3proof.tex:238`). -/
@[expose] def antiDiagFixedPoly (x : ℝ) : ℝ := -1 - 2 * x ^ 2 + x ^ 4 - 6 * x ^ 6 + 32 * x ^ 10

theorem antiDiagFixedPoly_def (x : ℝ) :
    antiDiagFixedPoly x = -1 - 2 * x ^ 2 + x ^ 4 - 6 * x ^ 6 + 32 * x ^ 10 := rfl

theorem antiDiagFixedPoly_factor (x : ℝ) :
    antiDiagFixedPoly x = (4 * x ^ 4 - x ^ 2 - 1) * (8 * x ^ 6 + 2 * x ^ 4 + x ^ 2 + 1) := by
  simp only [antiDiagFixedPoly_def]; ring

/-- Coordinate sum of `T_3^2(x, -x)` (`3proof.tex:238-240`). -/
theorem t3Map_sq_antiDiag_sum {x : ℝ} (hx : x ≠ 0) :
    ((t3Map^[2]) (x, -x)).1 + ((t3Map^[2]) (x, -x)).2 =
      4 * x ^ 2 * antiDiagFixedPoly x /
        ((4 * x ^ 4 + x ^ 2 - 1) * (1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8)) := by
  have hden1 : t3Denom x (-x) = 4 * x ^ 2 * (1 + x ^ 2) := by
    rw [t3Denom_factor]; ring
  have hsq1 : 1 + x ^ 2 ≠ 0 := by positivity
  have hstep1 : t3Map (x, -x) =
      (-x ^ 2 * (1 + x + 2 * x ^ 2) / (1 + x ^ 2),
        -x ^ 2 * (1 - x + 2 * x ^ 2) / (1 + x ^ 2)) := by
    simp only [t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden1, Prod.mk.injEq]
    constructor <;> · field_simp [hx, hsq1]; ring
  have hden2_pos : 0 < 1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8 := by
    have hid : 1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8 =
        (1 - x ^ 2) ^ 2 + 24 * x ^ 6 + 16 * x ^ 8 := by ring
    rw [hid]; positivity
  have hden2 : t3Denom (-x ^ 2 * (1 + x + 2 * x ^ 2) / (1 + x ^ 2))
      (-x ^ 2 * (1 - x + 2 * x ^ 2) / (1 + x ^ 2)) =
      -4 * x ^ 6 * (4 * x ^ 4 + x ^ 2 - 1) *
        (1 - 2 * x ^ 2 + x ^ 4 + 24 * x ^ 6 + 16 * x ^ 8) / (1 + x ^ 2) ^ 4 := by
    rw [t3Denom_factor]; field_simp [hsq1]; ring
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    hstep1, t3Map_def, t3A_def, t3B_def, alphaSym_def, betaAlt_def, hden2, antiDiagFixedPoly_def]
  field_simp [hx, hsq1, hden2_pos.ne']; ring

/-- Real roots of `antiDiagFixedPoly` (`3proof.tex:241-242`). -/
theorem antiDiagFixedPoly_eq_zero_iff (x : ℝ) :
    antiDiagFixedPoly x = 0 ↔
      x = (1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2) ∨
      x = -((1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)) := by
  rw [antiDiagFixedPoly_factor, mul_eq_zero]
  have hpos : 0 < 8 * x ^ 6 + 2 * x ^ 4 + x ^ 2 + 1 := by positivity
  simp only [hpos.ne', or_false]
  have hs17_pos : 0 < Real.sqrt 17 := by positivity
  have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hrad_pos : 0 ≤ (1 + Real.sqrt 17) / 2 := by linarith
  have hrad_sq : ((1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)) ^ 2 =
      (1 + Real.sqrt 17) / 8 := by
    calc _ = (1 / 4) * Real.sqrt ((1 + Real.sqrt 17) / 2) ^ 2 := by ring
      _ = (1 / 4) * ((1 + Real.sqrt 17) / 2) := by rw [Real.sq_sqrt hrad_pos]
      _ = (1 + Real.sqrt 17) / 8 := by ring
  constructor
  · intro h4
    have hsq : (x ^ 2 - 1 / 8) ^ 2 = (Real.sqrt 17 / 8) ^ 2 := by linarith [hs17_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_b | hneg_b
    · have hx2 : x ^ 2 = ((1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)) ^ 2 := by
        linarith [hrad_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2
    · exfalso
      have hx2 : x ^ 2 = (1 - Real.sqrt 17) / 8 := by linarith
      have hs17_gt : 1 < Real.sqrt 17 := by nlinarith
      nlinarith [sq_nonneg x]
  · intro hroot
    have hx2 : x ^ 2 = (1 + Real.sqrt 17) / 8 := by
      rcases hroot with rfl | rfl
      · exact hrad_sq
      · rw [neg_sq]; exact hrad_sq
    linear_combination 4 * (x ^ 2 - (1 - Real.sqrt 17) / 8) * hx2 +
      (by nlinarith [hs17_sq] : 4 * ((1 + Real.sqrt 17) / 8) ^ 2 - (1 + Real.sqrt 17) / 8 - 1 = 0)

/-- Antisymmetry and nonvanishing of `\Psi` at the two roots `(x_1, -x_1)` and `(x_2, -x_2)`
(`3proof.tex:243-245`). -/
theorem psi_antiDiagFixed_antisymm :
    let x₁ := (1 / 2) * Real.sqrt ((1 + Real.sqrt 17) / 2)
    let x₂ := -x₁
    psi x₁ (-x₁) = -psi x₂ (-x₂) ∧ psi x₁ (-x₁) ≠ 0 := by
  intro x₁ x₂
  refine ⟨?_, ?_⟩
  · have h := psi_sigma2 (x₁, -x₁)
    simp only [sigma2_def, neg_neg] at h
    dsimp only [x₂]
    rw [neg_neg, h]
    ring
  · have hs17_pos : 0 < Real.sqrt 17 := by positivity
    have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hrad_pos : 0 < (1 + Real.sqrt 17) / 2 := by linarith
    have hx1_pos : 0 < x₁ := by simp only [x₁]; positivity
    have hx1_sq : x₁ ^ 2 = (1 + Real.sqrt 17) / 8 := by
      simp only [x₁]
      calc _ = (1 / 4) * Real.sqrt ((1 + Real.sqrt 17) / 2) ^ 2 := by ring
        _ = (1 / 4) * ((1 + Real.sqrt 17) / 2) := by rw [Real.sq_sqrt hrad_pos.le]
        _ = (1 + Real.sqrt 17) / 8 := by ring
    have hs17_gt : 3 < Real.sqrt 17 := by nlinarith
    simp only [psi_def, ne_eq, div_eq_zero_iff, mul_eq_zero, not_or]
    refine ⟨⟨by linarith, by linarith [hx1_sq]⟩, hx1_pos.ne', by intro h0; linarith⟩

end Papers.arxiv_2108_07604
