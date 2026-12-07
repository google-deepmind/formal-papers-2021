module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.GeodesicSkew

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Theory of $f$-Interpolation and Skew-Divergence Domination

Analytic theory of `fMeanGen`, `fMeanGenInv`, `fInterp`, and integrable domination for
`alphaGeodesicSkewIntegrand` and `skewDivergence` from Kimura and Hino,
*$\alpha$-Geodesical Skew Divergence*, `arXiv:2103.17060v4`, under standard Lean axioms.

## Source correspondence & errata

- `preprint.tex` lines 182–226: generator monotonicity, sandwich bounds, and $\alpha \to \pm\infty$
  limits (`fMeanGen_pos`, `min_le_fInterp`, `tendsto_fMeanGen_*`, `tendsto_fInterp_*`).
- `preprint.tex` line 238 (erratum): claims $f_\alpha^{-1}$ is concave for $\alpha > 1$; because
  $2/(1-\alpha) < 0$, it is strictly convex on $(0,\infty)$ (`convexOn_fMeanGenInv`,
  `not_concaveOn_fMeanGenInv_of_gt_one`).
- `preprint.tex` line 539 (`Proposition 3.1`, eq. 31): inverse $\alpha$-monotonicity
  (`fInterp_anti_alpha`, `fInterp_strictAnti_alpha`).
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_17060

section MonotonicityAndSandwich

/-- Positivity of $f_\alpha(x) > 0$ for $\alpha \neq 1$ and $x > 0$. -/
theorem fMeanGen_pos {α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) : 0 < fMeanGen α x := by
  rw [fMeanGen_of_ne_one hα]; exact Real.rpow_pos_of_pos hx _

/-- Strict monotonicity of $f_\alpha$ on $(0, \infty)$ for $\alpha \le 1$. -/
theorem fMeanGen_strictMonoOn_of_lt_one {α : ℝ} (hα : α ≤ 1) :
    StrictMonoOn (fMeanGen α) (Ioi 0) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact fun x hx y _ hxy ↦ by rw [fMeanGen_one, fMeanGen_one]; exact Real.log_lt_log hx hxy
  · exact fun x hx y _ hxy ↦ by
      rw [fMeanGen_of_ne_one hlt.ne, fMeanGen_of_ne_one hlt.ne]
      exact Real.rpow_lt_rpow hx.le hxy (by linarith)

/-- Strict antitonicity of $f_\alpha$ on $(0, \infty)$ for $\alpha > 1$. -/
theorem fMeanGen_strictAntiOn_of_gt_one {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (fMeanGen α) (Ioi 0) := fun x hx y hy hxy ↦ by
  rw [fMeanGen_of_ne_one hα.ne', fMeanGen_of_ne_one hα.ne']
  exact Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith) hx hy hxy

private theorem fMeanGenInv_strictMonoOn_of_lt_one {α : ℝ} (hα : α < 1) :
    StrictMonoOn (fMeanGenInv α) (Ioi 0) := fun x hx y _ hxy ↦ by
  rw [fMeanGenInv_of_ne_one hα.ne, fMeanGenInv_of_ne_one hα.ne]
  exact Real.rpow_lt_rpow hx.le hxy (div_pos two_pos (sub_pos.mpr hα))

private theorem fMeanGenInv_strictAntiOn_of_gt_one {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (fMeanGenInv α) (Ioi 0) := fun x hx y hy hxy ↦ by
  rw [fMeanGenInv_of_ne_one hα.ne', fMeanGenInv_of_ne_one hα.ne']
  exact Real.strictAntiOn_rpow_Ioi_of_exponent_neg
    (div_neg_of_pos_of_neg two_pos (sub_neg.mpr hα)) hx hy hxy

private theorem fInterp_two_sub {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : fInterp lam (2 - α) a b = (fInterp lam α a⁻¹ b⁻¹)⁻¹ := by
  rcases eq_or_ne α 1 with rfl | hα
  · rw [show (2 - (1 : ℝ)) = 1 by norm_num, fInterp_one, fInterp_one, Real.log_inv, Real.log_inv,
      ← Real.exp_neg]; congr 1; ring
  · have h2α : 2 - α ≠ 1 := fun h ↦ hα (by linarith)
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    have hpow {x : ℝ} (hx : 0 < x) : x ^ ((1 - (2 - α)) / 2) = (x⁻¹) ^ ((1 - α) / 2) := by
      rw [show (1 - (2 - α)) / 2 = -((1 - α) / 2) by ring, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
    have hy_pos : 0 < (1 - lam) * (a⁻¹) ^ ((1 - α) / 2) + lam * (b⁻¹) ^ ((1 - α) / 2) := by
      rcases eq_or_lt_of_le hlam.1 with rfl | hpos
      · simpa using Real.rpow_pos_of_pos (inv_pos.mpr ha) _
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hlam.2) (Real.rpow_pos_of_pos (inv_pos.mpr ha) _).le)
          (mul_pos hpos (Real.rpow_pos_of_pos (inv_pos.mpr hb) _))
    rw [fInterp_def, fInterp_def, fMeanGen_of_ne_one h2α, fMeanGen_of_ne_one h2α,
      fMeanGen_of_ne_one hα, fMeanGen_of_ne_one hα, hpow ha, hpow hb, fMeanGenInv_of_ne_one h2α,
      fMeanGenInv_of_ne_one hα, show 2 / (1 - (2 - α)) = -(2 / (1 - α)) by field_simp [hne]; ring]
    exact Real.rpow_neg hy_pos.le _

private theorem inv_min_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (min a⁻¹ b⁻¹)⁻¹ = max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_right (inv_anti₀ ha h), max_eq_right h, inv_inv]
  · rw [min_eq_left (inv_anti₀ hb h), max_eq_left h, inv_inv]

private theorem inv_max_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (max a⁻¹ b⁻¹)⁻¹ = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_left (inv_anti₀ ha h), min_eq_left h, inv_inv]
  · rw [max_eq_right (inv_anti₀ hb h), min_eq_right h, inv_inv]

private theorem le_convex_comb {lam m A B : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hmA : m ≤ A)
    (hmB : m ≤ B) : m ≤ (1 - lam) * A + lam * B :=
  calc m = (1 - lam) * m + lam * m := by ring
    _ ≤ (1 - lam) * A + lam * B := by gcongr; exacts [sub_nonneg.mpr hlam.2, hlam.1]

private theorem convex_comb_le {lam M A B : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hAM : A ≤ M)
    (hBM : B ≤ M) : (1 - lam) * A + lam * B ≤ M :=
  calc (1 - lam) * A + lam * B ≤ (1 - lam) * M + lam * M := by
        gcongr; exacts [sub_nonneg.mpr hlam.2, hlam.1]
    _ = M := by ring

/-- Lower sandwich bound $\min(a, b) \le m_f^{(\lambda,\alpha)}(a, b)$. -/
theorem min_le_fInterp {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (α : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : min a b ≤ fInterp lam α a b := by
  have hm_pos : 0 < min a b := lt_min ha hb
  rw [fInterp_def]
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · have hmono := (fMeanGen_strictMonoOn_of_lt_one hα.le).monotoneOn
    have hcomb := le_convex_comb hlam (hmono hm_pos ha (min_le_left a b))
      (hmono hm_pos hb (min_le_right a b))
    have hfm_pos := fMeanGen_pos hα.ne hm_pos
    simpa [fMeanGenInv_fMeanGen α hm_pos] using
      (fMeanGenInv_strictMonoOn_of_lt_one hα).monotoneOn hfm_pos (hfm_pos.trans_le hcomb) hcomb
  · rw [fMeanGenInv_one, fMeanGen_one, fMeanGen_one]
    simpa [Real.exp_log hm_pos] using Real.exp_le_exp.mpr (le_convex_comb hlam
      (Real.log_le_log hm_pos (min_le_left a b)) (Real.log_le_log hm_pos (min_le_right a b)))
  · have hanti := (fMeanGen_strictAntiOn_of_gt_one hα).antitoneOn
    have hcomb := convex_comb_le hlam (hanti hm_pos ha (min_le_left a b))
      (hanti hm_pos hb (min_le_right a b))
    have hcomb_pos : 0 < (1 - lam) * fMeanGen α a + lam * fMeanGen α b := by
      rcases eq_or_lt_of_le hlam.1 with rfl | hpos
      · simpa using fMeanGen_pos hα.ne' ha
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hlam.2) (fMeanGen_pos hα.ne' ha).le)
          (mul_pos hpos (fMeanGen_pos hα.ne' hb))
    simpa [fMeanGenInv_fMeanGen α hm_pos] using (fMeanGenInv_strictAntiOn_of_gt_one hα).antitoneOn
      hcomb_pos (fMeanGen_pos hα.ne' hm_pos) hcomb

/-- Upper sandwich bound $m_f^{(\lambda,\alpha)}(a, b) \le \max(a, b)$. -/
theorem fInterp_le_max {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (α : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : fInterp lam α a b ≤ max a b := by
  rw [show fInterp lam α a b = (fInterp lam (2 - α) a⁻¹ b⁻¹)⁻¹ by
    simpa using fInterp_two_sub hlam (2 - α) ha hb, ← inv_min_inv ha hb]
  exact inv_anti₀ (lt_min (inv_pos.mpr ha) (inv_pos.mpr hb))
    (min_le_fInterp hlam (2 - α) (inv_pos.mpr ha) (inv_pos.mpr hb))

/-- Positivity $m_f^{(\lambda,\alpha)}(a, b) > 0$ for $\lambda \in [0, 1]$ and $a, b > 0$. -/
theorem fInterp_pos {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (α : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : 0 < fInterp lam α a b :=
  (lt_min ha hb).trans_le (min_le_fInterp hlam α ha hb)

private theorem lt_fInterp_of_lt {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) : a < fInterp lam α a b := by
  have hlt_comb {x y : ℝ} (hxy : x < y) : x < (1 - lam) * x + lam * y := by
    linarith [mul_lt_mul_of_pos_left hxy hlam.1]
  rw [fInterp_def]
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · have hcomb := hlt_comb (fMeanGen_strictMonoOn_of_lt_one hα.le ha hb hab)
    simpa [fMeanGenInv_fMeanGen α ha] using fMeanGenInv_strictMonoOn_of_lt_one hα
      (fMeanGen_pos hα.ne ha) ((fMeanGen_pos hα.ne ha).trans hcomb) hcomb
  · rw [fMeanGenInv_one, fMeanGen_one, fMeanGen_one]
    simpa [Real.exp_log ha] using Real.exp_lt_exp.mpr (hlt_comb (Real.log_lt_log ha hab))
  · have hcomb : (1 - lam) * fMeanGen α a + lam * fMeanGen α b < fMeanGen α a := by
      linarith [mul_lt_mul_of_pos_left (fMeanGen_strictAntiOn_of_gt_one hα ha hb hab) hlam.1]
    simpa [fMeanGenInv_fMeanGen α ha] using fMeanGenInv_strictAntiOn_of_gt_one hα
      (add_pos (mul_pos (sub_pos.mpr hlam.2) (fMeanGen_pos hα.ne' ha))
        (mul_pos hlam.1 (fMeanGen_pos hα.ne' hb))) (fMeanGen_pos hα.ne' ha) hcomb

/-- Strict lower sandwich bound $\min(a, b) < m_f^{(\lambda,\alpha)}(a, b)$ for $a \neq b$. -/
theorem min_lt_fInterp_of_ne {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (α : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) : min a b < fInterp lam α a b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le]; exact lt_fInterp_of_lt hlam α ha hb hlt
  · rw [min_eq_right hgt.le, ← fInterp_one_sub]
    exact lt_fInterp_of_lt ⟨sub_pos.mpr hlam.2, by linarith [hlam.1]⟩ α hb ha hgt

/-- Strict upper sandwich bound $m_f^{(\lambda,\alpha)}(a, b) < \max(a, b)$ for $a \neq b$. -/
theorem fInterp_lt_max_of_ne {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (α : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) : fInterp lam α a b < max a b := by
  rw [show fInterp lam α a b = (fInterp lam (2 - α) a⁻¹ b⁻¹)⁻¹ by
    simpa using fInterp_two_sub ⟨hlam.1.le, hlam.2.le⟩ (2 - α) ha hb, ← inv_min_inv ha hb]
  exact inv_strictAnti₀ (lt_min (inv_pos.mpr ha) (inv_pos.mpr hb))
    (min_lt_fInterp_of_ne hlam (2 - α) (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_injective.ne hab))

end MonotonicityAndSandwich

section ConvexityAndConcavity

private theorem strictConvexOn_rpow_of_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ p) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)) fun x hx ↦ ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, Real.deriv_rpow_const',
    ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul p).deriv]
  exact mul_pos_of_neg_of_neg hp (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hx0 _))

/-- Convexity of $f_\alpha^{-1}$ on $(0, \infty)$ for all $\alpha \ge -1$. -/
theorem convexOn_fMeanGenInv {α : ℝ} (hα : -1 ≤ α) : ConvexOn ℝ (Ioi 0) (fMeanGenInv α) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [show fMeanGenInv α = fun y : ℝ ↦ y ^ (2 / (1 - α)) from
      funext (fMeanGenInv_of_ne_one hlt.ne)]
    exact (convexOn_rpow ((one_le_div (sub_pos.mpr hlt)).mpr (by linarith))).subset
      Ioi_subset_Ici_self (convex_Ioi 0)
  · rw [show fMeanGenInv 1 = Real.exp from funext fMeanGenInv_one]
    exact convexOn_exp.subset (subset_univ _) (convex_Ioi 0)
  · rw [show fMeanGenInv α = fun y : ℝ ↦ y ^ (2 / (1 - α)) from
      funext (fMeanGenInv_of_ne_one hgt.ne')]
    exact (strictConvexOn_rpow_of_neg (div_neg_of_pos_of_neg two_pos (sub_neg.mpr hgt))).convexOn

/-- Concavity of $f_\alpha^{-1}$ on $(0, \infty)$ for $\alpha \le -1$. -/
theorem concaveOn_fMeanGenInv {α : ℝ} (hα : α ≤ -1) : ConcaveOn ℝ (Ioi 0) (fMeanGenInv α) := by
  have hpos : 0 < 1 - α := by linarith
  rw [show fMeanGenInv α = fun y : ℝ ↦ y ^ (2 / (1 - α)) from
    funext (fMeanGenInv_of_ne_one (by linarith))]
  exact (Real.concaveOn_rpow (div_nonneg zero_le_two hpos.le)
    ((div_le_one hpos).mpr (by linarith))).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- Counterexample disproving concavity of $f_\alpha^{-1}$ on $(0, \infty)$ for $\alpha > 1$. -/
theorem not_concaveOn_fMeanGenInv_of_gt_one {α : ℝ} (hα : 1 < α) :
    ¬ ConcaveOn ℝ (Ioi 0) (fMeanGenInv α) := by
  intro hconc
  have hsc : StrictConvexOn ℝ (Ioi 0) (fMeanGenInv α) := by
    rw [show fMeanGenInv α = fun y : ℝ ↦ y ^ (2 / (1 - α)) from
      funext (fMeanGenInv_of_ne_one hα.ne')]
    exact strictConvexOn_rpow_of_neg (div_neg_of_pos_of_neg two_pos (sub_neg.mpr hα))
  linarith [hconc.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num),
    hsc.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num : (1 : ℝ) ≠ 2) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num)]

end ConvexityAndConcavity

section InverseMonotonicity

private theorem fInterp_one_lt_of_lt_one {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {α : ℝ}
    (hα : α < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    fInterp lam 1 a b < fInterp lam α a b := by
  let u : ℝ := (1 - α) / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have h1u : 2 / (1 - α) = u⁻¹ := by dsimp [u]; rw [inv_div]
  have hau := Real.rpow_pos_of_pos ha u; have hbu := Real.rpow_pos_of_pos hb u
  have hne : a ^ u ≠ b ^ u := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact (Real.rpow_lt_rpow ha.le h hu).ne
    · exact (Real.rpow_lt_rpow hb.le h hu).ne'
  have hconc := strictConcaveOn_log_Ioi.2 hau hbu hne (sub_pos.mpr hlam.2) hlam.1 (by ring)
  have hlog : u * ((1 - lam) * Real.log a + lam * Real.log b) <
      Real.log ((1 - lam) * a ^ u + lam * b ^ u) := by
    simpa [smul_eq_mul, Real.log_rpow ha u, Real.log_rpow hb u, mul_add, mul_left_comm,
      mul_comm] using hconc
  have hcomb_pos := add_pos (mul_pos (sub_pos.mpr hlam.2) hau) (mul_pos hlam.1 hbu)
  have hlog2 : (1 - lam) * Real.log a + lam * Real.log b <
      Real.log (((1 - lam) * a ^ u + lam * b ^ u) ^ u⁻¹) := by
    rw [Real.log_rpow hcomb_pos u⁻¹]
    calc (1 - lam) * Real.log a + lam * Real.log b
        = u⁻¹ * (u * ((1 - lam) * Real.log a + lam * Real.log b)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
      _ < u⁻¹ * Real.log ((1 - lam) * a ^ u + lam * b ^ u) :=
          mul_lt_mul_of_pos_left hlog (inv_pos.mpr hu)
  have hexp := Real.exp_lt_exp.mpr hlog2
  rw [Real.exp_log (Real.rpow_pos_of_pos hcomb_pos u⁻¹), ← fInterp_one lam a b] at hexp
  rwa [show ((1 - lam) * a ^ u + lam * b ^ u) ^ u⁻¹ = fInterp lam α a b by
    rw [fInterp_def, fMeanGen_of_ne_one hα.ne, fMeanGen_of_ne_one hα.ne,
      fMeanGenInv_of_ne_one hα.ne, ← h1u]] at hexp

private theorem fInterp_strictAnti_of_lt_one {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {α α' : ℝ}
    (hα : α < α') (hα' : α' < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    fInterp lam α' a b < fInterp lam α a b := by
  let u : ℝ := (1 - α) / 2; let u' : ℝ := (1 - α') / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hu' : 0 < u' := by dsimp [u']; linarith
  have hr : 1 < u / u' := (one_lt_div hu').mpr (by dsimp [u, u']; linarith)
  have hau' := Real.rpow_pos_of_pos ha u'; have hbu' := Real.rpow_pos_of_pos hb u'
  have hne : a ^ u' ≠ b ^ u' := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact (Real.rpow_lt_rpow ha.le h hu').ne
    · exact (Real.rpow_lt_rpow hb.le h hu').ne'
  have hconv := (strictConvexOn_rpow hr).2 hau'.le hbu'.le hne (sub_pos.mpr hlam.2) hlam.1 (by ring)
  have haur : (a ^ u') ^ (u / u') = a ^ u := by
    rw [← Real.rpow_mul ha.le, mul_div_cancel₀ _ hu'.ne']
  have hbur : (b ^ u') ^ (u / u') = b ^ u := by
    rw [← Real.rpow_mul hb.le, mul_div_cancel₀ _ hu'.ne']
  have hcomb_pos := add_pos (mul_pos (sub_pos.mpr hlam.2) hau') (mul_pos hlam.1 hbu')
  have hconv' : ((1 - lam) * a ^ u' + lam * b ^ u') ^ (u / u') <
      (1 - lam) * a ^ u + lam * b ^ u := by simpa [smul_eq_mul, haur, hbur] using hconv
  have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hcomb_pos (u / u')).le hconv'
    (inv_pos.mpr hu)
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 1 - α' ≠ 0 := by linarith
  have hlhs : (((1 - lam) * a ^ u' + lam * b ^ u') ^ (u / u')) ^ u⁻¹ = fInterp lam α' a b := by
    rw [← Real.rpow_mul hcomb_pos.le, fInterp_def, fMeanGen_of_ne_one hα'.ne,
      fMeanGen_of_ne_one hα'.ne, fMeanGenInv_of_ne_one hα'.ne]
    congr 1; dsimp [u, u']; field_simp [h1, h2]
  have hrhs : ((1 - lam) * a ^ u + lam * b ^ u) ^ u⁻¹ = fInterp lam α a b := by
    rw [fInterp_def, fMeanGen_of_ne_one (by linarith : α ≠ 1),
      fMeanGen_of_ne_one (by linarith : α ≠ 1), fMeanGenInv_of_ne_one (by linarith : α ≠ 1)]
    congr 1; dsimp [u]; field_simp [h1]
  rwa [hlhs, hrhs] at hpow

private theorem fInterp_lt_one_of_gt_one {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {α' : ℝ}
    (hα' : 1 < α') {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    fInterp lam α' a b < fInterp lam 1 a b := by
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  rw [show fInterp lam α' a b = (fInterp lam (2 - α') a⁻¹ b⁻¹)⁻¹ by
      simpa using fInterp_two_sub hlam' (2 - α') ha hb,
    show fInterp lam 1 a b = (fInterp lam 1 a⁻¹ b⁻¹)⁻¹ by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using fInterp_two_sub hlam' 1 ha hb]
  exact inv_strictAnti₀ (fInterp_pos hlam' 1 (inv_pos.mpr ha) (inv_pos.mpr hb))
    (fInterp_one_lt_of_lt_one hlam (by linarith : 2 - α' < 1)
      (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_injective.ne hab))

/-- Strict inverse monotonicity of $m_f^{(\lambda,\alpha)}(a, b)$ in $\alpha$ for $a \neq b$. -/
theorem fInterp_strictAnti_alpha {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {α α' : ℝ}
    (hα : α < α') {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    fInterp lam α' a b < fInterp lam α a b := by
  have hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.le⟩
  rcases lt_trichotomy α' 1 with hα'1 | rfl | hα'1
  · exact fInterp_strictAnti_of_lt_one hlam hα hα'1 ha hb hab
  · exact fInterp_one_lt_of_lt_one hlam hα ha hb hab
  · rcases lt_trichotomy α 1 with hα1 | rfl | hα1
    · exact (fInterp_lt_one_of_gt_one hlam hα'1 ha hb hab).trans
        (fInterp_one_lt_of_lt_one hlam hα1 ha hb hab)
    · exact fInterp_lt_one_of_gt_one hlam hα'1 ha hb hab
    · rw [show fInterp lam α' a b = (fInterp lam (2 - α') a⁻¹ b⁻¹)⁻¹ by
          simpa using fInterp_two_sub hlam' (2 - α') ha hb,
        show fInterp lam α a b = (fInterp lam (2 - α) a⁻¹ b⁻¹)⁻¹ by
          simpa using fInterp_two_sub hlam' (2 - α) ha hb]
      exact inv_strictAnti₀ (fInterp_pos hlam' (2 - α) (inv_pos.mpr ha) (inv_pos.mpr hb))
        (fInterp_strictAnti_of_lt_one hlam (by linarith : 2 - α' < 2 - α)
          (by linarith : 2 - α < 1) (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_injective.ne hab))

/-- Inverse monotonicity of $m_f^{(\lambda,\alpha)}(a, b)$ in $\alpha$. -/
theorem fInterp_anti_alpha {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {α α' : ℝ} (hα : α ≤ α')
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    fInterp lam α' a b ≤ fInterp lam α a b := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact le_rfl
  · by_cases hab : a = b
    · subst hab; simp [ha]
    · rcases eq_or_lt_of_le hlam.1 with rfl | h0
      · simp [ha]
      · rcases eq_or_lt_of_le hlam.2 with rfl | h1
        · simp [hb]
        · exact (fInterp_strictAnti_alpha ⟨h0, h1⟩ hlt ha hb hab).le

end InverseMonotonicity

section Asymptotics

private theorem tendsto_one_sub_div_two_atTop :
    Filter.Tendsto (fun α : ℝ ↦ (1 - α) / 2) Filter.atTop Filter.atBot :=
  Filter.tendsto_atBot.mpr fun b ↦
    (Filter.eventually_ge_atTop (1 - 2 * b)).mono fun _ h ↦ by linarith

private theorem tendsto_one_sub_div_two_atBot :
    Filter.Tendsto (fun α : ℝ ↦ (1 - α) / 2) Filter.atBot Filter.atTop :=
  Filter.tendsto_atTop.mpr fun b ↦
    (Filter.eventually_le_atBot (1 - 2 * b)).mono fun _ h ↦ by linarith

/-- Limit $\lim_{\alpha \to \infty} f_\alpha(x) = \infty$ for $0 < x < 1$. -/
theorem tendsto_fMeanGen_atTop_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Filter.Tendsto (fun α ↦ fMeanGen α x) Filter.atTop Filter.atTop :=
  Filter.Tendsto.congr'
    ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun _ hα ↦ (fMeanGen_of_ne_one hα.ne' x).symm)
    ((tendsto_rpow_atBot_of_base_lt_one x hx0 hx1).comp tendsto_one_sub_div_two_atTop)

/-- Limit $\lim_{\alpha \to \infty} f_\alpha(1) = 1$. -/
theorem tendsto_fMeanGen_atTop_one :
    Filter.Tendsto (fun α ↦ fMeanGen α 1) Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun _ hα ↦ by
    dsimp only; rw [fMeanGen_of_ne_one hα.ne', Real.one_rpow])

/-- Limit $\lim_{\alpha \to \infty} f_\alpha(x) = 0$ for $1 < x$. -/
theorem tendsto_fMeanGen_atTop_of_gt_one {x : ℝ} (hx1 : 1 < x) :
    Filter.Tendsto (fun α ↦ fMeanGen α x) Filter.atTop (nhds 0) :=
  Filter.Tendsto.congr'
    ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun _ hα ↦ (fMeanGen_of_ne_one hα.ne' x).symm)
    ((tendsto_rpow_atBot_of_base_gt_one x hx1).comp tendsto_one_sub_div_two_atTop)

/-- Limit $\lim_{\alpha \to -\infty} f_\alpha(x) = 0$ for $0 < x < 1$. -/
theorem tendsto_fMeanGen_atBot_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Filter.Tendsto (fun α ↦ fMeanGen α x) Filter.atBot (nhds 0) :=
  Filter.Tendsto.congr'
    ((Filter.eventually_lt_atBot (1 : ℝ)).mono fun _ hα ↦ (fMeanGen_of_ne_one hα.ne x).symm)
    ((tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1).comp tendsto_one_sub_div_two_atBot)

/-- Limit $\lim_{\alpha \to -\infty} f_\alpha(1) = 1$. -/
theorem tendsto_fMeanGen_atBot_one :
    Filter.Tendsto (fun α ↦ fMeanGen α 1) Filter.atBot (nhds 1) :=
  tendsto_const_nhds.congr' ((Filter.eventually_lt_atBot (1 : ℝ)).mono fun _ hα ↦ by
    dsimp only; rw [fMeanGen_of_ne_one hα.ne, Real.one_rpow])

/-- Limit $\lim_{\alpha \to -\infty} f_\alpha(x) = \infty$ for $1 < x$. -/
theorem tendsto_fMeanGen_atBot_of_gt_one {x : ℝ} (hx1 : 1 < x) :
    Filter.Tendsto (fun α ↦ fMeanGen α x) Filter.atBot Filter.atTop :=
  Filter.Tendsto.congr'
    ((Filter.eventually_lt_atBot (1 : ℝ)).mono fun _ hα ↦ (fMeanGen_of_ne_one hα.ne x).symm)
    ((tendsto_rpow_atTop_of_base_gt_one x hx1).comp tendsto_one_sub_div_two_atBot)

/-- Limit $\lim_{\alpha \to -\infty} m_f^{(\lambda,\alpha)}(a, b) = \max(a, b)$ for
$\lambda \in (0, 1)$ and $a, b > 0$. -/
theorem tendsto_fInterp_atBot {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : Filter.Tendsto (fun α ↦ fInterp lam α a b) Filter.atBot (nhds (max a b)) := by
  let c : ℝ := min lam (1 - lam); let M : ℝ := max a b
  have hc_pos : 0 < c := lt_min hlam.1 (sub_pos.mpr hlam.2)
  have hM_pos : 0 < M := lt_max_of_lt_left ha
  have hlower : ∀ᶠ α in Filter.atBot, c ^ (2 / (1 - α)) * M ≤ fInterp lam α a b := by
    filter_upwards [Filter.eventually_lt_atBot (1 : ℝ)] with α hα
    let u : ℝ := (1 - α) / 2
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hcomb_lower : c * M ^ u ≤ (1 - lam) * a ^ u + lam * b ^ u := by
      rcases le_total a b with hab | hba
      · rw [show M = b from max_eq_right hab]
        linarith [mul_nonneg (sub_nonneg.mpr hlam.2.le) (Real.rpow_pos_of_pos ha u).le,
          mul_le_mul_of_nonneg_right (min_le_left lam (1 - lam)) (Real.rpow_pos_of_pos hb u).le]
      · rw [show M = a from max_eq_left hba]
        linarith [mul_nonneg hlam.1.le (Real.rpow_pos_of_pos hb u).le,
          mul_le_mul_of_nonneg_right (min_le_right lam (1 - lam)) (Real.rpow_pos_of_pos ha u).le]
    have hpow := Real.rpow_le_rpow (mul_nonneg hc_pos.le (Real.rpow_pos_of_pos hM_pos u).le)
      hcomb_lower (inv_pos.mpr hu_pos).le
    rw [Real.mul_rpow hc_pos.le (Real.rpow_pos_of_pos hM_pos u).le, ← Real.rpow_mul hM_pos.le,
      mul_inv_cancel₀ hu_pos.ne', Real.rpow_one,
      ← show 2 / (1 - α) = u⁻¹ by dsimp [u]; rw [inv_div]] at hpow
    rwa [fInterp_def, fMeanGen_of_ne_one hα.ne, fMeanGen_of_ne_one hα.ne,
      fMeanGenInv_of_ne_one hα.ne]
  have h1sub : Filter.Tendsto (fun α : ℝ ↦ 1 - α) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      (Filter.eventually_le_atBot (1 - b)).mono fun _ h ↦ by linarith
  have hexp_tend : Filter.Tendsto (fun α : ℝ ↦ 2 / (1 - α)) Filter.atBot (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp h1sub)
  have hc_tend : Filter.Tendsto (fun α : ℝ ↦ c ^ (2 / (1 - α)) * M) Filter.atBot (nhds M) := by
    simpa using (((Continuous.rpow continuous_const continuous_id
      (fun _ ↦ Or.inl hc_pos.ne')).continuousAt (x := (0 : ℝ))).tendsto.comp hexp_tend).mul_const M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc_tend tendsto_const_nhds hlower
    (Filter.Eventually.of_forall fun α ↦ fInterp_le_max ⟨hlam.1.le, hlam.2.le⟩ α ha hb)

/-- Limit $\lim_{\alpha \to \infty} m_f^{(\lambda,\alpha)}(a, b) = \min(a, b)$ for
$\lambda \in (0, 1)$ and $a, b > 0$. -/
theorem tendsto_fInterp_atTop {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : Filter.Tendsto (fun α ↦ fInterp lam α a b) Filter.atTop (nhds (min a b)) := by
  have htwo : Filter.Tendsto (fun α : ℝ ↦ 2 - α) Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot.mpr fun b ↦
      (Filter.eventually_ge_atTop (2 - b)).mono fun _ h ↦ by linarith
  have hres := ((tendsto_fInterp_atBot hlam (inv_pos.mpr ha) (inv_pos.mpr hb)).comp htwo).inv₀
    (lt_max_of_lt_left (inv_pos.mpr ha)).ne'
  rw [inv_max_inv ha hb] at hres
  exact hres.congr fun α ↦ by
    simpa using (fInterp_two_sub ⟨hlam.1.le, hlam.2.le⟩ (2 - α) ha hb).symm

end Asymptotics

section JointContinuity

private theorem abs_log_fInterp_sub_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {α t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hsmall : |(1 - α) / 2| * |Real.log (a / b)| ≤ 1 / 2) :
    |Real.log (fInterp t α a b) - ((1 - t) * Real.log a + t * Real.log b)| ≤
      2 * |α - 1| * (Real.log (a / b)) ^ 2 := by
  rcases eq_or_ne α 1 with rfl | hα
  · rw [fInterp_one, Real.log_exp, sub_self, abs_zero]; simp
  · let u : ℝ := (1 - α) / 2; let L : ℝ := Real.log (a / b)
    let mlog : ℝ := (1 - t) * Real.log a + t * Real.log b
    let z₁ : ℝ := u * t * L; let z₂ : ℝ := -u * (1 - t) * L
    have hu_ne : u ≠ 0 := fun h ↦ hα (by dsimp [u] at h; linarith)
    have hL_eq : L = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    have hau : a ^ u = Real.exp (u * mlog) * Real.exp z₁ := by
      rw [Real.rpow_def_of_pos ha, ← Real.exp_add]; congr 1; dsimp [z₁, mlog]; rw [hL_eq]; ring
    have hbu : b ^ u = Real.exp (u * mlog) * Real.exp z₂ := by
      rw [Real.rpow_def_of_pos hb, ← Real.exp_add]; congr 1; dsimp [z₂, mlog]; rw [hL_eq]; ring
    let W : ℝ := (1 - t) * Real.exp z₁ + t * Real.exp z₂
    have hW_pos : 0 < W := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [W] using Real.exp_pos z₁
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (Real.exp_pos z₁).le)
          (mul_pos ht_pos (Real.exp_pos z₂))
    have hcomb : (1 - t) * a ^ u + t * b ^ u = Real.exp (u * mlog) * W := by
      rw [hau, hbu]; dsimp [W]; ring
    have hfInterp_eq : fInterp t α a b = Real.exp mlog * W ^ u⁻¹ := by
      rw [fInterp_def, fMeanGen_of_ne_one hα, fMeanGen_of_ne_one hα, fMeanGenInv_of_ne_one hα,
        ← show (1 - α) / 2 = u by rfl, hcomb, show 2 / (1 - α) = u⁻¹ by dsimp [u]; rw [inv_div],
        Real.mul_rpow (Real.exp_pos _).le hW_pos.le]
      congr 1; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hu_ne]
    have hlog_eq : Real.log (fInterp t α a b) - mlog = u⁻¹ * Real.log W := by
      rw [hfInterp_eq, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hW_pos _).ne',
        Real.log_exp, Real.log_rpow hW_pos]; ring
    have hz₁_le : z₁ ≤ 1 / 2 := (abs_le.mp (by
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      calc |z₁| = |u| * |t| * |L| := by dsimp [z₁]; rw [abs_mul, abs_mul]
        _ ≤ |u| * 1 * |L| := by gcongr
        _ ≤ 1 / 2 := by simpa using hsmall)).2
    have hz₂_le : z₂ ≤ 1 / 2 := (abs_le.mp (by
      have h1tabs : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc |z₂| = |u| * |1 - t| * |L| := by dsimp [z₂]; rw [abs_mul, abs_mul, abs_neg]
        _ ≤ |u| * 1 * |L| := by gcongr
        _ ≤ 1 / 2 := by simpa using hsmall)).2
    have hz_sum : (1 - t) * z₁ + t * z₂ = 0 := by dsimp [z₁, z₂]; ring
    have hW_lower : 1 ≤ W := by
      dsimp [W]; nlinarith [sub_nonneg.mpr ht.2, ht.1,
        Real.add_one_le_exp z₁, Real.add_one_le_exp z₂, hz_sum]
    have hexp1 : Real.exp z₁ ≤ (1 - z₁)⁻¹ := by
      simpa using inv_anti₀ (by linarith : 0 < 1 - z₁)
        (show 1 - z₁ ≤ (Real.exp z₁)⁻¹ by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-z₁)])
    have hexp2 : Real.exp z₂ ≤ (1 - z₂)⁻¹ := by
      simpa using inv_anti₀ (by linarith : 0 < 1 - z₂)
        (show 1 - z₂ ≤ (Real.exp z₂)⁻¹ by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-z₂)])
    have hW_le : W ≤ (1 - t) * (1 - z₁)⁻¹ + t * (1 - z₂)⁻¹ := by
      have h1 := sub_nonneg.mpr ht.2; have h2 := ht.1; dsimp [W]; gcongr
    have hfrac : (1 - t) * (1 - z₁)⁻¹ + t * (1 - z₂)⁻¹ =
        1 + (-z₁ * z₂) / ((1 - z₁) * (1 - z₂)) := by
      field_simp [show 1 - z₁ ≠ 0 by linarith, show 1 - z₂ ≠ 0 by linarith]
      linear_combination hz_sum
    have hnum : -z₁ * z₂ ≤ u ^ 2 * L ^ 2 := by
      rw [show -z₁ * z₂ = u ^ 2 * L ^ 2 * (t * (1 - t)) by dsimp [z₁, z₂]; ring]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg u) (sq_nonneg L))
        (by nlinarith [ht.1, ht.2])
    have hdiv_le : (-z₁ * z₂) / ((1 - z₁) * (1 - z₂)) ≤ 4 * u ^ 2 * L ^ 2 :=
      calc (-z₁ * z₂) / ((1 - z₁) * (1 - z₂))
          ≤ (u ^ 2 * L ^ 2) / (1 / 4) := div_le_div₀ (mul_nonneg (sq_nonneg u) (sq_nonneg L)) hnum
            (by norm_num) (by nlinarith [hz₁_le, hz₂_le])
        _ = 4 * u ^ 2 * L ^ 2 := by ring
    have hlogW_le : Real.log W ≤ 4 * u ^ 2 * L ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos hW_pos, hW_le, hfrac, hdiv_le]
    rw [hlog_eq, abs_mul, abs_inv, abs_of_nonneg (Real.log_nonneg hW_lower)]
    calc |u|⁻¹ * Real.log W ≤ |u|⁻¹ * (4 * u ^ 2 * L ^ 2) := by gcongr
      _ = 4 * |u| * L ^ 2 := by rw [← sq_abs u]; field_simp [abs_ne_zero.mpr hu_ne]
      _ = 2 * |α - 1| * L ^ 2 := by
          rw [show |u| = |α - 1| / 2 by dsimp [u]; rw [abs_div, abs_sub_comm α 1]; norm_num]; ring

/-- Joint continuity of $(\alpha, \lambda) \mapsto m_f^{(\lambda,\alpha)}(a, b)$ on
$\mathbb{R} \times [0, 1]$ for $a, b > 0$. -/
theorem continuousOn_fInterp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fInterp p.2 p.1 a b) (univ ×ˢ Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  intro p hp
  rcases ne_or_eq p.1 1 with hne | h1
  · let g : ℝ × ℝ → ℝ := fun q ↦ (1 - q.2) * a ^ ((1 - q.1) / 2) + q.2 * b ^ ((1 - q.1) / 2)
    have h1 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.1) / 2) :=
      (continuous_const.sub continuous_fst).div_const 2
    have hg_cont : Continuous g :=
      ((continuous_const.sub continuous_snd).mul
        (continuous_const.rpow h1 (fun _ ↦ Or.inl ha.ne'))).add
      (continuous_snd.mul (continuous_const.rpow h1 (fun _ ↦ Or.inl hb.ne')))
    have hp_pos : 0 < g p := by
      rcases eq_or_lt_of_le hp.2.1 with h0 | hpos
      · dsimp [g]; rw [← h0]; simpa using Real.rpow_pos_of_pos ha _
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hp.2.2) (Real.rpow_pos_of_pos ha _).le)
          (mul_pos hpos (Real.rpow_pos_of_pos hb _))
    have hexp_cont : ContinuousAt (fun q : ℝ × ℝ ↦ (2 : ℝ) / (1 - q.1)) p :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_fst) (sub_ne_zero.mpr hne.symm)
    refine (hg_cont.continuousAt.rpow hexp_cont (Or.inl hp_pos.ne')).continuousWithinAt
      |>.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage continuous_fst).mem_nhds hne)]
        with q hq
      rw [fInterp_def, fMeanGen_of_ne_one hq, fMeanGen_of_ne_one hq, fMeanGenInv_of_ne_one hq]
    · rw [fInterp_def, fMeanGen_of_ne_one hne, fMeanGen_of_ne_one hne, fMeanGenInv_of_ne_one hne]
  · let L : ℝ := Real.log (a / b)
    let g₀ : ℝ × ℝ → ℝ := fun q ↦ (1 - q.2) * Real.log a + q.2 * Real.log b
    have hg₀_cont : Continuous g₀ :=
      ((continuous_const.sub continuous_snd).mul continuous_const).add
        (continuous_snd.mul continuous_const)
    let V : Set (ℝ × ℝ) := {q : ℝ × ℝ | |(1 - q.1) / 2| * |L| < 1 / 2}
    have hV_open : IsOpen V :=
      isOpen_lt ((((continuous_const.sub continuous_fst).div_const 2).abs).mul continuous_const)
        continuous_const
    have hbound : ∀ᶠ q in nhdsWithin p S,
        ‖Real.log (fInterp q.2 q.1 a b) - g₀ q‖ ≤ 2 * |q.1 - 1| * L ^ 2 := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hV_open.mem_nhds (by dsimp [V]; rw [h1]; norm_num)))] with q hq
      exact abs_log_fInterp_sub_bound ha hb hq.1.2 (le_of_lt hq.2)
    have hzero_ub : Filter.Tendsto (fun q : ℝ × ℝ ↦ 2 * |q.1 - 1| * L ^ 2)
        (nhdsWithin p S) (nhds 0) := by
      have hcont : Continuous (fun q : ℝ × ℝ ↦ 2 * |q.1 - 1| * L ^ 2) :=
        (continuous_const.mul (continuous_fst.sub continuous_const).abs).mul continuous_const
      rw [← show 2 * |p.1 - 1| * L ^ 2 = 0 by rw [h1]; simp]
      exact hcont.continuousAt.continuousWithinAt
    have hlog_tend : Filter.Tendsto (fun q : ℝ × ℝ ↦ Real.log (fInterp q.2 q.1 a b))
        (nhdsWithin p S) (nhds (g₀ p)) := by
      simpa [add_sub_cancel] using Filter.Tendsto.add
        (hg₀_cont.continuousAt.continuousWithinAt (s := S))
        (tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero_ub))
    have hexp_tend := Real.continuous_exp.continuousAt.tendsto.comp hlog_tend
    rw [show Real.exp (g₀ p) = fInterp p.2 p.1 a b by rw [h1, fInterp_one]] at hexp_tend
    refine hexp_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact Real.exp_log (fInterp_pos hq.2 q.1 ha hb)

end JointContinuity

section DominationAndIntegrability

/-- Pointwise sandwich bounds for `alphaGeodesicSkewIntegrand`. -/
theorem alphaGeodesicSkewIntegrand_bounds {X : Type*} {α lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p q : X → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (x : X) :
    p x * Real.log (p x / max (p x) (q x)) ≤ alphaGeodesicSkewIntegrand α lam p q x ∧
      alphaGeodesicSkewIntegrand α lam p q x ≤ p x * Real.log (p x / min (p x) (q x)) := by
  have hm_pos := lt_min (hp x) (hq x); have hf_pos := fInterp_pos hlam α (hp x) (hq x)
  have hM_pos : 0 < max (p x) (q x) := lt_max_iff.mpr (Or.inl (hp x))
  rw [alphaGeodesicSkewIntegrand_apply]
  exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hp x) hM_pos)
      (div_le_div_of_nonneg_left (hp x).le hf_pos (fInterp_le_max hlam α (hp x) (hq x)))) (hp x).le,
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hp x) hf_pos)
      (div_le_div_of_nonneg_left (hp x).le hm_pos (min_le_fInterp hlam α (hp x) (hq x)))) (hp x).le⟩

private theorem mul_log_div_max_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -b ≤ a * Real.log (a / max a b) ∧ a * Real.log (a / max a b) ≤ 0 := by
  have hM : 0 < max a b := lt_max_iff.mpr (Or.inl ha)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha.le
    (Real.log_nonpos (div_pos ha hM).le ((div_le_one hM).mpr (le_max_left a b)))
  have hneg : -(a * Real.log (a / max a b)) = a * Real.log (max a b / a) := by
    rw [← mul_neg, ← Real.log_inv, inv_div]
  have hprod : a * (max a b / a - 1) ≤ b := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
    linarith [show max a b ≤ a + b from max_le (by linarith) (by linarith)]
  have hlower : -(a * Real.log (a / max a b)) ≤ b :=
    hneg ▸ (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hM ha)) ha.le).trans
      hprod
  exact ⟨by linarith, hnonpos⟩

private theorem aestronglyMeasurable_alphaGeodesicSkewIntegrand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (α lam : ℝ) (p q : PosProbDensity μ) :
    AEStronglyMeasurable (alphaGeodesicSkewIntegrand α lam p q) μ := by
  have hp := p.integrable.aemeasurable; have hq := q.integrable.aemeasurable
  have hf_aem : AEMeasurable (fun x ↦ fInterp lam α (p x) (q x)) μ := by
    rcases eq_or_ne α 1 with rfl | hα
    · rw [show (fun x ↦ fInterp lam 1 (p x) (q x)) =
          fun x ↦ Real.exp ((1 - lam) * Real.log (p x) + lam * Real.log (q x)) from
        funext fun x ↦ fInterp_one lam (p x) (q x)]
      exact Real.measurable_exp.comp_aemeasurable
        (((Real.measurable_log.comp_aemeasurable hp).const_mul _).add
          ((Real.measurable_log.comp_aemeasurable hq).const_mul _))
    · rw [show (fun x ↦ fInterp lam α (p x) (q x)) =
          fun x ↦ ((1 - lam) * (p x) ^ ((1 - α) / 2) +
            lam * (q x) ^ ((1 - α) / 2)) ^ (2 / (1 - α)) from funext fun x ↦ by
          rw [fInterp_def, fMeanGen_of_ne_one hα, fMeanGen_of_ne_one hα, fMeanGenInv_of_ne_one hα]]
      exact (((hp.pow_const _).const_mul _).add ((hq.pow_const _).const_mul _)).pow_const _
  rw [show alphaGeodesicSkewIntegrand α lam p q =
      fun x ↦ p x * Real.log (p x / fInterp lam α (p x) (q x)) from
    funext fun x ↦ alphaGeodesicSkewIntegrand_apply α lam p q x]
  exact (hp.mul (Real.measurable_log.comp_aemeasurable (hp.div hf_aem))).aestronglyMeasurable

/-- Unconditional $\mu$-integrability of $x \mapsto p(x) \log(p(x) / \max(p(x), q(x)))$. -/
theorem integrable_mul_log_div_max {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p q : PosProbDensity μ) :
    Integrable (fun x ↦ p x * Real.log (p x / max (p x) (q x))) μ := by
  have hmax := continuous_max.measurable.comp_aemeasurable
    (p.integrable.aemeasurable.prodMk q.integrable.aemeasurable)
  refine q.integrable.mono' ((p.integrable.aemeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        (p.integrable.aemeasurable.div hmax))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hb := mul_log_div_max_bounds (p.pos x) (q.pos x)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨hb.1, hb.2.trans (q.nonneg x)⟩

/-- Equivalence between integrability of $p \log(p / \min(p, q))$ and finite KL divergence. -/
theorem integrable_mul_log_div_min_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p q : PosProbDensity μ) :
    Integrable (fun x ↦ p x * Real.log (p x / min (p x) (q x))) μ ↔
      klDivergence p.toNonneg q ≠ ∞ := by
  have hsum : ∀ x, p x * Real.log (p x / min (p x) (q x)) +
      p x * Real.log (p x / max (p x) (q x)) = p x * Real.log (p x / q x) := fun x ↦ by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, max_eq_right h, div_self (p.ne_zero x), Real.log_one, mul_zero, zero_add]
    · rw [min_eq_right h, max_eq_left h, div_self (p.ne_zero x), Real.log_one, mul_zero, add_zero]
  rw [show (klDivergence p.toNonneg q ≠ ∞) ↔ Integrable (fun x ↦ p x * Real.log (p x / q x)) μ
    by simpa [PosProbDensity.toNonneg_apply] using klDivergence_ne_top_iff p.toNonneg q]
  exact ⟨fun hmin ↦ (hmin.add (integrable_mul_log_div_max p q)).congr
      (Filter.Eventually.of_forall hsum),
    fun hkl ↦ (hkl.sub (integrable_mul_log_div_max p q)).congr
      (Filter.Eventually.of_forall fun x ↦ by rw [Pi.sub_apply]; linarith [hsum x])⟩

/-- Pointwise absolute domination for `alphaGeodesicSkewIntegrand`. -/
theorem abs_alphaGeodesicSkewIntegrand_le {X : Type*} {α lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {p q : X → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (x : X) :
    |alphaGeodesicSkewIntegrand α lam p q x| ≤ q x + p x * Real.log (p x / min (p x) (q x)) := by
  have hb := alphaGeodesicSkewIntegrand_bounds hlam (α := α) hp hq x
  have hmax := mul_log_div_max_bounds (hp x) (hq x)
  have hmin_nn := mul_nonneg (hp x).le
    (Real.log_nonneg ((one_le_div (lt_min (hp x) (hq x))).mpr (min_le_left _ _)))
  rw [abs_le]; exact ⟨by linarith [hb.1, hmax.1, hmin_nn], by linarith [hb.2, hq x]⟩

/-- Integrability of `alphaGeodesicSkewIntegrand` when $D_{\mathrm{KL}}[p \Vert q] \neq \infty$. -/
theorem integrable_alphaGeodesicSkewIntegrand_of_kl_ne_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (α : ℝ) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {p q : PosProbDensity μ}
    (hfin : klDivergence p.toNonneg q ≠ ∞) :
    Integrable (alphaGeodesicSkewIntegrand α lam p q) μ :=
  (q.integrable.add ((integrable_mul_log_div_min_iff p q).mpr hfin)).mono'
    (aestronglyMeasurable_alphaGeodesicSkewIntegrand α lam p q)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_alphaGeodesicSkewIntegrand_le hlam p.pos q.pos x)

/-- Unconditional integrability of `alphaGeodesicSkewIntegrand` for $\alpha < 1$ and
$\lambda \in [0, 1)$. -/
theorem integrable_alphaGeodesicSkewIntegrand_of_lt_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α lam : ℝ} (hα : α < 1) (hlam : lam ∈ Ico (0 : ℝ) 1)
    (p q : PosProbDensity μ) :
    Integrable (alphaGeodesicSkewIntegrand α lam p q) μ := by
  let u : ℝ := (1 - α) / 2; let r : ℝ := 2 / (1 - α)
  have hr : 0 < r := div_pos two_pos (sub_pos.mpr hα)
  have hur : u * r = 1 := by dsimp [u, r]; field_simp [sub_ne_zero.mpr (by linarith : 1 - α ≠ 0)]
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  let c : ℝ := (1 - lam) ^ r; have hc_pos : 0 < c := Real.rpow_pos_of_pos h1lam_pos r
  let C : ℝ := Real.log c⁻¹
  have hC_nn : 0 ≤ C := Real.log_nonneg ((one_le_inv₀ hc_pos).mpr
    (Real.rpow_le_one h1lam_pos.le (by linarith [hlam.1]) hr.le))
  have hdom : Integrable (fun x ↦ q x + C * p x) μ :=
    q.integrable.add (p.integrable.const_mul C)
  refine hdom.mono' (aestronglyMeasurable_alphaGeodesicSkewIntegrand α lam p q) ?_
  filter_upwards with x
  have hlower : -q x ≤ alphaGeodesicSkewIntegrand α lam p q x := by
    have hb := alphaGeodesicSkewIntegrand_bounds ⟨hlam.1, hlam.2.le⟩ (α := α) p.pos q.pos x
    linarith [(mul_log_div_max_bounds (p.pos x) (q.pos x)).1]
  have hf_lower : c * p x ≤ fInterp lam α (p x) (q x) := by
    have hp_nn := mul_nonneg h1lam_pos.le (Real.rpow_pos_of_pos (p.pos x) u).le
    have hpow := Real.rpow_le_rpow hp_nn
      (le_add_of_nonneg_right (mul_nonneg hlam.1 (Real.rpow_pos_of_pos (q.pos x) u).le)) hr.le
    rw [Real.mul_rpow h1lam_pos.le (Real.rpow_pos_of_pos (p.pos x) u).le,
      ← Real.rpow_mul (p.pos x).le, hur, Real.rpow_one] at hpow
    rwa [fInterp_def, fMeanGen_of_ne_one hα.ne, fMeanGen_of_ne_one hα.ne,
      fMeanGenInv_of_ne_one hα.ne]
  have hdiv : p x / fInterp lam α (p x) (q x) ≤ c⁻¹ :=
    calc p x / fInterp lam α (p x) (q x) ≤ p x / (c * p x) :=
          div_le_div_of_nonneg_left (p.nonneg x) (mul_pos hc_pos (p.pos x)) hf_lower
      _ = c⁻¹ := by rw [mul_comm c (p x), div_mul_eq_div_div, div_self (p.ne_zero x), one_div]
  have hlog := Real.log_le_log
    (div_pos (p.pos x) (fInterp_pos ⟨hlam.1, hlam.2.le⟩ α (p.pos x) (q.pos x))) hdiv
  have hupper : alphaGeodesicSkewIntegrand α lam p q x ≤ C * p x := by
    rw [alphaGeodesicSkewIntegrand_apply]
    exact (mul_le_mul_of_nonneg_left hlog (p.nonneg x)).trans_eq (mul_comm _ _)
  have hCp_nn : 0 ≤ C * p x := mul_nonneg hC_nn (p.nonneg x)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith [q.nonneg x]⟩

/-- Universal finiteness of `skewDivergence` for $\lambda \in [0, 1)$. -/
theorem skewDivergence_ne_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {lam : ℝ}
    (hlam : lam ∈ Ico (0 : ℝ) 1) (p q : PosProbDensity μ) :
    skewDivergence lam ⟨hlam.1, hlam.2.le⟩ p q ≠ ∞ := by
  let hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1, hlam.2.le⟩
  change skewDivergence lam hlam' p q ≠ ∞
  rw [skewDivergence_def, klDivergence_ne_top_iff]
  exact (integrable_alphaGeodesicSkewIntegrand_of_lt_one (α := -1) (by norm_num) hlam p q).congr
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [alphaGeodesicSkewIntegrand_apply, fInterp_neg_one hlam' (p.pos x) (q.pos x),
        PosProbDensity.toNonneg_apply, PosProbDensity.mix_apply])

/-- Integral representation of `(skewDivergence lam _ p q).toReal` for $\lambda \in [0, 1)$. -/
theorem toReal_skewDivergence {X : Type*} [MeasurableSpace X] {μ : Measure X} {lam : ℝ}
    (hlam : lam ∈ Ico (0 : ℝ) 1) (p q : PosProbDensity μ) :
    (skewDivergence lam ⟨hlam.1, hlam.2.le⟩ p q).toReal = skewIntegral μ lam p q := by
  let hlam' : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam.1, hlam.2.le⟩
  change (skewDivergence lam hlam' p q).toReal = skewIntegral μ lam p q
  have hne : skewDivergence lam hlam' p q ≠ ∞ := skewDivergence_ne_top hlam p q
  rw [skewDivergence_def] at hne ⊢
  rw [toReal_klDivergence _ _ hne, densityKLDiv_def, skewIntegral_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [PosProbDensity.toNonneg_apply, PosProbDensity.mix_apply])

end DominationAndIntegrability

end Papers.arxiv_2103_17060
