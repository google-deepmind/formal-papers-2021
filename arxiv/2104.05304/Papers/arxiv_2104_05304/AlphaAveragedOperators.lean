module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.LpPowerConvexity
public import Papers.arxiv_2104_05304.Defs

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# $\alpha$-Averaged Operators, Hilbert Equivalence, and Separation Examples (`arXiv:2104.05304v3`)

This module formalizes Subsection 3.3 (Remark 3.4, Propositions 3.5–3.6, Examples 3.7–3.8) and
Appendix A of Arian Bërdëllima and Gabriele Steidl, *On $\alpha$-Firmly Nonexpansive Operators in
$r$-Uniformly Convex Spaces* (`arXiv:2104.05304v3`):

1. **Remark 3.4**: equivalence between $\alpha$-averaged operators and
   $\alpha$-firmly nonexpansive operators (`r = 2`, `c_2 = 2`) on real inner product spaces.
2. **Proposition 3.5 and Appendix A**: closure of $\alpha$-averaged operators
   on arbitrary real seminormed spaces under finite convex combinations (with constant
   $\sum_i w_i \alpha_i$) and finite compositions (with constant $1 - \prod_i (1 - \alpha_i)$).
3. **Proposition 3.6**: inclusion of $\alpha$-averaged operators in
   $\alpha$-firmly nonexpansive operators on every $r$-uniformly convex space.
4. **Examples 3.7 & 3.8**: concrete separation counterexamples on finite-dimensional $\ell^p_n$
   (`PiLp`) and sequence spaces $\ell^p(\mathbb{N})$ (`lp`, $p > 2$) showing that local and global
   $\alpha$-firmly nonexpansive operators need not be $\alpha$-averaged, including the
   counterexample and sharp residual repair for the intermediate strict inequality in Example 3.8.

## Main declarations

* `Papers.arxiv_2104_05304.IsAlphaAveraged.isAlphaFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.isAlphaAveraged_iff_isAlphaFirmlyNonexpansive_two_two`,
  `Papers.arxiv_2104_05304.isAlphaAveraged_iff_hilbert_ineq`.
* `Papers.arxiv_2104_05304.isAlphaAveraged_operatorConvComb`,
  `Papers.arxiv_2104_05304.IsAlphaAveraged.comp`,
  `Papers.arxiv_2104_05304.isAlphaAveraged_operatorFinComp`.
* `Papers.arxiv_2104_05304.radialBallCompanion`, `Papers.arxiv_2104_05304.radialBallAveragedOp`,
  `Papers.arxiv_2104_05304.not_lipschitzWith_one_radialBallCompanion_piLp`,
  `Papers.arxiv_2104_05304.not_isAlphaAveraged_radialBallAveragedOp_piLp`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp_clarkson`.
* `Papers.arxiv_2104_05304.lpFirstCoordProj`,
  `Papers.arxiv_2104_05304.norm_lpFirstCoordProj_sub_rpow_add_eq`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansive_lpFirstCoordProj`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansive_lpFirstCoordProj_clarkson`,
  `Papers.arxiv_2104_05304.norm_companion_of_lpFirstCoordProj_eq_on_firstCoord`,
  `Papers.arxiv_2104_05304.norm_lt_norm_companion_of_lpFirstCoordProj`,
  `Papers.arxiv_2104_05304.not_lipschitzWith_one_companion_of_lpFirstCoordProj`,
  `Papers.arxiv_2104_05304.not_isAlphaAveraged_lpFirstCoordProj`,
  `Papers.arxiv_2104_05304.not_isAlphaAveraged_lpFirstCoordProj_clarkson`.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Remark 3.4 (`\label{eq:firm_hilbert}`, lines 476–483):
    `isAlphaAveraged_iff_isAlphaFirmlyNonexpansive_two_two`,
    `isAlphaAveraged_iff_hilbert_ineq`.
  - Proposition 3.5 i) & ii) (`\label{p:avgcvx}`, lines 491–501) and Appendix A (lines 1220–1271):
    `isAlphaAveraged_operatorConvComb`, `IsAlphaAveraged.comp`,
    `isAlphaAveraged_operatorFinComp`.
  - Proposition 3.6 (`\label{prop:relation}`, lines 505–527):
    `IsAlphaAveraged.isAlphaFirmlyNonexpansive`.
  - Example 3.7 (`\label{l:T}`, lines 531–556):
    `radialBallCompanion`, `radialBallAveragedOp`,
    `not_lipschitzWith_one_radialBallCompanion_piLp`,
    `not_isAlphaAveraged_radialBallAveragedOp_piLp`,
    `isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp`,
    `isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp_clarkson`.
  - Example 3.8 (lines 558–588):
    `lpFirstCoordProj`, `norm_lpFirstCoordProj_sub_rpow_add_eq`,
    `isAlphaFirmlyNonexpansive_lpFirstCoordProj`,
    `isAlphaFirmlyNonexpansive_lpFirstCoordProj_clarkson`,
    `norm_companion_of_lpFirstCoordProj_eq_on_firstCoord`,
    `norm_lt_norm_companion_of_lpFirstCoordProj`,
    `not_lipschitzWith_one_companion_of_lpFirstCoordProj`,
    `not_isAlphaAveraged_lpFirstCoordProj`,
    `not_isAlphaAveraged_lpFirstCoordProj_clarkson`.

## Formalization Notes

* In Example 3.8 (lines 581–586 of `arXiv:2104.05304v3`), the intermediate strict inequality
  $\|x - y\|^r < \|R x - R y\|^r$ is stated for all $x, y \neq 0$, whereas when
  $(I - T) x = (I - T) y$ (for instance at the distinct nonzero pair $x = 2 e_0$ and $y = e_0$,
  see `norm_companion_of_lpFirstCoordProj_eq_on_firstCoord`), the penalty term vanishes and
  $\|R x - R y\|^r = \|x - y\|^r$. The strict inequality holds whenever $(I - T) x \neq (I - T) y$
  (`norm_lt_norm_companion_of_lpFirstCoordProj`, in particular at $x = e_1$ and $y = 0$), so the
  conclusion of Example 3.8 that $R$ is not nonexpansive and $T$ is not $\alpha_r$-averaged holds
  unconditionally (`not_isAlphaAveraged_lpFirstCoordProj`).
-/

public section

namespace Papers.arxiv_2104_05304

open Metric NormedSpace Real Set
open scoped ENNReal

/-! ### Section 3.3 & Appendix A: $\alpha$-averaged operators and Hilbert characterization -/

section AlphaAveragedCalculus

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma averaged_penalty_rpow_le {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r c α : ℝ} (hr : 2 ≤ r) (hc : 0 ≤ c) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (u : Y) :
    c / 2 * ((1 - α) / α) * ‖α • u‖ ^ r ≤ c / 2 * α * (1 - α) * ‖u‖ ^ r := by
  have hres_rpow : ‖α • u‖ ^ r = α ^ r * ‖u‖ ^ r := by
    rw [norm_smul, Real.norm_of_nonneg hα.1.le, Real.mul_rpow hα.1.le (norm_nonneg _)]
  have hα_pow_le : α ^ (r - 1) ≤ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hα.1 hα.2.le (by linarith : 1 ≤ r - 1)
  have hα_coeff : ((1 - α) / α) * α ^ r ≤ α * (1 - α) := by
    have hpow_split : α ^ r = α * α ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [Real.rpow_add hα.1, Real.rpow_one]
    rw [hpow_split, show (1 - α) / α * (α * α ^ (r - 1)) = (1 - α) * α ^ (r - 1) by
      field_simp [hα.1.ne']]
    nlinarith [sub_nonneg.mpr hα.2.le]
  rw [hres_rpow, show c / 2 * ((1 - α) / α) * (α ^ r * ‖u‖ ^ r) =
    c / 2 * (((1 - α) / α) * α ^ r) * ‖u‖ ^ r by ring,
    show c / 2 * α * (1 - α) * ‖u‖ ^ r = c / 2 * (α * (1 - α)) * ‖u‖ ^ r by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hα_coeff (by positivity))
    (Real.rpow_nonneg (norm_nonneg _) r)

/-- Proposition 3.6: in any $r$-uniformly convex space, every $\alpha$-averaged operator is
$\alpha$-firmly nonexpansive. -/
theorem IsAlphaAveraged.isAlphaFirmlyNonexpansive {r c α : ℝ} {T : X → X}
    (hX : IsRUniformConvexWith X r c) (hT : IsAlphaAveraged α T) :
    IsAlphaFirmlyNonexpansive r c α T := by
  obtain ⟨hr, hc_pos, huc⟩ := isRUniformConvexWith_iff.mp hX
  obtain ⟨hα, R, hR, hTR⟩ := isAlphaAveraged_iff.mp hT
  have hr0 : 0 < r := by linarith
  rw [isAlphaFirmlyNonexpansive_iff]
  refine ⟨hα, fun x y ↦ ?_⟩
  have hT_diff : T x - T y = (1 - α) • (x - y) + α • (R x - R y) := by
    rw [hTR x, hTR y]; module
  have hres_diff : (x - T x) - (y - T y) = α • ((x - y) - (R x - R y)) := by
    rw [hTR x, hTR y]; module
  have huc_xy := huc α ⟨hα.1.le, hα.2.le⟩ (x - y) (R x - R y)
  rw [← hT_diff] at huc_xy
  have hR_le : ‖R x - R y‖ ^ r ≤ ‖x - y‖ ^ r := by
    have hlip : ‖R x - R y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hR.dist_le_mul x y
    exact Real.rpow_le_rpow (norm_nonneg _) hlip hr0.le
  have hpen := averaged_penalty_rpow_le hr hc_pos.le hα ((x - y) - (R x - R y))
  rw [← hres_diff] at hpen
  nlinarith [hα.1]

/-- Remark 3.4: on any real inner product space, an operator `T` is $\alpha$-averaged if and only
if `T` is $\alpha$-firmly nonexpansive with `r = 2` and `c = 2`. -/
theorem isAlphaAveraged_iff_isAlphaFirmlyNonexpansive_two_two {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {α : ℝ} {T : H → H} :
    IsAlphaAveraged α T ↔ IsAlphaFirmlyNonexpansive 2 2 α T := by
  constructor
  · exact fun hT ↦ hT.isAlphaFirmlyNonexpansive InnerProductSpace.isRUniformConvexWith_two_two
  · intro hT
    obtain ⟨hα, hineq⟩ := isAlphaFirmlyNonexpansive_iff.mp hT
    rw [isAlphaAveraged_iff]
    let R : H → H := fun x ↦ α⁻¹ • (T x - (1 - α) • x)
    have hTR : ∀ x : H, T x = (1 - α) • x + α • R x := fun x ↦ by
      dsimp [R]
      rw [smul_smul, mul_inv_cancel₀ hα.1.ne', one_smul, add_sub_cancel]
    refine ⟨hα, R, ?_, hTR⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hT_diff : T x - T y = (1 - α) • (x - y) + α • (R x - R y) := by
      rw [hTR x, hTR y]; module
    have hres_diff : (x - T x) - (y - T y) = α • ((x - y) - (R x - R y)) := by
      rw [hTR x, hTR y]; module
    have hquad := InnerProductSpace.norm_one_sub_smul_add_smul_sq_real α (x - y) (R x - R y)
    rw [← hT_diff] at hquad
    have hres_sq : ‖(x - T x) - (y - T y)‖ ^ 2 = α ^ 2 * ‖(x - y) - (R x - R y)‖ ^ 2 := by
      rw [hres_diff, norm_smul, Real.norm_of_nonneg hα.1.le, mul_pow]
    have hxy := hineq x y
    simp only [Real.rpow_two] at hxy
    have hpen_eq : (2 : ℝ) / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ 2 =
        α * (1 - α) * ‖(x - y) - (R x - R y)‖ ^ 2 := by
      rw [hres_sq]; field_simp [hα.1.ne']
    rw [hpen_eq] at hxy
    have hsq_le : ‖R x - R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hmul : α * ‖R x - R y‖ ^ 2 ≤ α * ‖x - y‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_left hmul hα.1
    nlinarith [norm_nonneg (R x - R y), norm_nonneg (x - y)]

/-- Remark 3.4 (`\eqref{eq:firm_hilbert}`): Hilbert-space characterization of $\alpha$-averaged
operators in natural-power form: `α ∈ (0, 1)` and
`‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2`. -/
theorem isAlphaAveraged_iff_hilbert_ineq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : ℝ} {T : H → H} :
    IsAlphaAveraged α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x y : H,
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 := by
  rw [isAlphaAveraged_iff_isAlphaFirmlyNonexpansive_two_two, isAlphaFirmlyNonexpansive_iff]
  simp only [Real.rpow_two, div_self (two_ne_zero' ℝ), one_mul]

/-- Proposition 3.5 i) (Appendix A): finite convex combinations of $\alpha_i$-averaged operators on
any real seminormed space are $(\sum_i w_i \alpha_i)$-averaged. -/
theorem isAlphaAveraged_operatorConvComb {n : ℕ} {α w : Fin n → ℝ} {T : Fin n → X → X}
    (hT : ∀ i, IsAlphaAveraged (α i) (T i)) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hw_sum : ∑ i, w i = 1) :
    IsAlphaAveraged (∑ i, w i * α i) (operatorConvComb Finset.univ w T) := by
  have hex_pos : ∃ i : Fin n, 0 < w i := by
    by_contra! hnonpos
    have hzero : ∑ i : Fin n, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnonpos i) (hw i).1
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  let α_bar : ℝ := ∑ i, w i * α i
  have hα_i : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ (isAlphaAveraged_iff.mp (hT i)).1
  have hα_bar_pos : 0 < α_bar := by
    have hterm_pos : 0 < w i₀ * α i₀ := mul_pos hi₀ (hα_i i₀).1
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).1 (hα_i i).1.le) (Finset.mem_univ i₀))
  have hα_bar_lt : α_bar < 1 := by
    have hlt_sum : ∑ i, w i * α i < ∑ i, w i :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_of_le_one_right (hw i).1 (hα_i i).2.le)
        ⟨i₀, Finset.mem_univ i₀, mul_lt_of_lt_one_right hi₀ (hα_i i₀).2⟩
    rwa [hw_sum] at hlt_sum
  choose R hR_lip hTR using fun i ↦ (isAlphaAveraged_iff.mp (hT i)).2
  let R_bar : X → X := fun x ↦ ∑ i, (w i * α i / α_bar) • R i x
  rw [isAlphaAveraged_iff]
  refine ⟨⟨hα_bar_pos, hα_bar_lt⟩, R_bar, ?_, fun x ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, R_bar, ← Finset.sum_sub_distrib,
      ← smul_sub]
    calc ‖∑ i, (w i * α i / α_bar) • (R i x - R i y)‖
        ≤ ∑ i, ‖(w i * α i / α_bar) • (R i x - R i y)‖ := norm_sum_le _ _
      _ = ∑ i, (w i * α i / α_bar) * ‖R i x - R i y‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg
              (div_nonneg (mul_nonneg (hw i).1 (hα_i i).1.le) hα_bar_pos.le)]
      _ ≤ ∑ i, (w i * α i / α_bar) * ‖x - y‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using (hR_lip i).dist_le_mul x y)
            (div_nonneg (mul_nonneg (hw i).1 (hα_i i).1.le) hα_bar_pos.le)
      _ = ((∑ i, w i * α i) / α_bar) * ‖x - y‖ := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ = ‖x - y‖ := by rw [div_self hα_bar_pos.ne', one_mul]
  · rw [operatorConvComb_apply]
    have h1_sub : (1 - α_bar) • x = ∑ i, (w i * (1 - α i)) • x := by
      rw [← Finset.sum_smul]
      congr 1
      dsimp [α_bar]
      calc 1 - ∑ i, w i * α i = ∑ i, w i - ∑ i, w i * α i := by rw [hw_sum]
        _ = ∑ i, (w i - w i * α i) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i, w i * (1 - α i) := Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2_R : α_bar • R_bar x = ∑ i, (w i * α i) • R i x := by
      dsimp [R_bar]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_smul, mul_div_cancel₀ _ hα_bar_pos.ne']
    rw [h1_sub, h2_R, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hTR i x, smul_add, smul_smul, smul_smul]

/-- Appendix A (`n = 2` base step): the composition `T₂ ∘ T₁` of an $\alpha_1$-averaged operator
`T₁` and an $\alpha_2$-averaged operator `T₂` on a real seminormed space is
$(1 - (1 - \alpha_1)(1 - \alpha_2))$-averaged. -/
theorem IsAlphaAveraged.comp {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hT₁ : IsAlphaAveraged α₁ T₁) (hT₂ : IsAlphaAveraged α₂ T₂) :
    IsAlphaAveraged (1 - (1 - α₁) * (1 - α₂)) (T₂ ∘ T₁) := by
  have hT₁_lip : LipschitzWith 1 T₁ := hT₁.lipschitzWith_one
  obtain ⟨hα₁, R₁, hR₁, hTR₁⟩ := isAlphaAveraged_iff.mp hT₁
  obtain ⟨hα₂, R₂, hR₂, hTR₂⟩ := isAlphaAveraged_iff.mp hT₂
  let α : ℝ := 1 - (1 - α₁) * (1 - α₂)
  have hα_eq : α = α₁ * (1 - α₂) + α₂ := by dsimp [α]; ring
  have h1α₁_pos : 0 < 1 - α₁ := sub_pos.mpr hα₁.2
  have h1α₂_pos : 0 < 1 - α₂ := sub_pos.mpr hα₂.2
  have hα_pos : 0 < α := by
    rw [hα_eq]
    exact add_pos (mul_pos hα₁.1 h1α₂_pos) hα₂.1
  have hα_lt : α < 1 := by dsimp [α]; linarith [mul_pos h1α₁_pos h1α₂_pos]
  let R : X → X := fun x ↦ (α₁ * (1 - α₂) / α) • R₁ x + (α₂ / α) • R₂ (T₁ x)
  rw [isAlphaAveraged_iff]
  refine ⟨⟨hα_pos, hα_lt⟩, R, ?_, fun x ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, R]
    have hw1 : 0 ≤ α₁ * (1 - α₂) / α :=
      div_nonneg (mul_nonneg hα₁.1.le h1α₂_pos.le) hα_pos.le
    have hw2 : 0 ≤ α₂ / α := div_nonneg hα₂.1.le hα_pos.le
    have hsplit : (α₁ * (1 - α₂) / α) • R₁ x + (α₂ / α) • R₂ (T₁ x) -
        ((α₁ * (1 - α₂) / α) • R₁ y + (α₂ / α) • R₂ (T₁ y)) =
        (α₁ * (1 - α₂) / α) • (R₁ x - R₁ y) + (α₂ / α) • (R₂ (T₁ x) - R₂ (T₁ y)) := by module
    have hR₁_xy : ‖R₁ x - R₁ y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hR₁.dist_le_mul x y
    have hR₂_xy : ‖R₂ (T₁ x) - R₂ (T₁ y)‖ ≤ ‖x - y‖ := by
      have h1 : ‖R₂ (T₁ x) - R₂ (T₁ y)‖ ≤ ‖T₁ x - T₁ y‖ := by
        simpa [dist_eq_norm] using hR₂.dist_le_mul (T₁ x) (T₁ y)
      have h2 : ‖T₁ x - T₁ y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hT₁_lip.dist_le_mul x y
      exact h1.trans h2
    rw [hsplit]
    calc ‖(α₁ * (1 - α₂) / α) • (R₁ x - R₁ y) + (α₂ / α) • (R₂ (T₁ x) - R₂ (T₁ y))‖
        ≤ ‖(α₁ * (1 - α₂) / α) • (R₁ x - R₁ y)‖ +
            ‖(α₂ / α) • (R₂ (T₁ x) - R₂ (T₁ y))‖ := norm_add_le _ _
      _ = (α₁ * (1 - α₂) / α) * ‖R₁ x - R₁ y‖ + (α₂ / α) * ‖R₂ (T₁ x) - R₂ (T₁ y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hw1, Real.norm_of_nonneg hw2]
      _ ≤ (α₁ * (1 - α₂) / α) * ‖x - y‖ + (α₂ / α) * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hR₁_xy hw1) (mul_le_mul_of_nonneg_left hR₂_xy hw2)
      _ = ((α₁ * (1 - α₂) + α₂) / α) * ‖x - y‖ := by ring
      _ = ‖x - y‖ := by rw [← hα_eq, div_self hα_pos.ne', one_mul]
  · rw [Function.comp_apply, hTR₂ (T₁ x)]
    dsimp only [R, α]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hα_pos.ne',
      mul_div_cancel₀ _ hα_pos.ne', hTR₁ x]
    module

/-- Proposition 3.5 ii) (Appendix A): ordered finite compositions `operatorFinComp T` of $n \ge 1$
$\alpha_i$-averaged operators on any real seminormed space are
$(1 - \prod_i (1 - \alpha_i))$-averaged. -/
theorem isAlphaAveraged_operatorFinComp {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} {T : Fin n → X → X}
    (hT : ∀ i, IsAlphaAveraged (α i) (T i)) :
    IsAlphaAveraged (1 - ∏ i, (1 - α i)) (operatorFinComp T) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    rw [operatorFinComp_one, Fin.prod_univ_one, sub_sub_cancel]
    exact hT 0
  | succ m ih =>
    rw [operatorFinComp_succ_last, Fin.prod_univ_castSucc]
    have hinit := ih (Nat.succ_pos m) (α := Fin.init α) (T := Fin.init T)
      (fun i ↦ hT i.castSucc)
    have hcomp := hinit.comp (hT (Fin.last (m + 1)))
    have hconst : 1 - (1 - (1 - ∏ i : Fin (m + 1), (1 - Fin.init α i))) *
        (1 - α (Fin.last (m + 1))) =
        1 - (∏ i : Fin (m + 1), (1 - α i.castSucc)) * (1 - α (Fin.last (m + 1))) := by
      have hprod : (∏ i : Fin (m + 1), (1 - Fin.init α i)) =
          ∏ i : Fin (m + 1), (1 - α i.castSucc) := rfl
      rw [hprod]; ring
    rwa [hconst] at hcomp

end AlphaAveragedCalculus

/-! ### Example 3.7: Local $\alpha$-firmly nonexpansive operator on `PiLp` that is not averaged -/

section ExampleRadialBall

section GeneralRadialBall

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The discontinuous radial ball companion operator
`radialBallCompanion ρ x = -(ρ⁻¹ • x)` for `x ∈ Metric.closedBall 0 ρ` and `0` outside. -/
noncomputable def radialBallCompanion (ρ : ℝ) (x : X) : X := by
  classical
  exact if x ∈ Metric.closedBall (0 : X) ρ then -(ρ⁻¹ • x) else 0

/-- Definitional formula for `radialBallCompanion`. -/
theorem radialBallCompanion_def (ρ : ℝ) (x : X) :
    radialBallCompanion ρ x = by
      classical
      exact if x ∈ Metric.closedBall (0 : X) ρ then -(ρ⁻¹ • x) else 0 := by rfl

/-- Evaluation of `radialBallCompanion ρ x` inside `Metric.closedBall 0 ρ`. -/
theorem radialBallCompanion_of_mem {ρ : ℝ} {x : X} (hx : x ∈ Metric.closedBall (0 : X) ρ) :
    radialBallCompanion ρ x = -(ρ⁻¹ • x) := by
  rw [radialBallCompanion_def]; simp only [hx, ↓reduceIte]

/-- Evaluation of `radialBallCompanion ρ x` outside `Metric.closedBall 0 ρ`. -/
theorem radialBallCompanion_of_not_mem {ρ : ℝ} {x : X} (hx : x ∉ Metric.closedBall (0 : X) ρ) :
    radialBallCompanion ρ x = 0 := by
  rw [radialBallCompanion_def]; simp only [hx, ↓reduceIte]

/-- The operator `radialBallAveragedOp ρ α x = (1 - α) • x + α • radialBallCompanion ρ x`. -/
noncomputable def radialBallAveragedOp (ρ α : ℝ) (x : X) : X :=
  (1 - α) • x + α • radialBallCompanion ρ x

/-- Definitional formula for `radialBallAveragedOp`. -/
theorem radialBallAveragedOp_def (ρ α : ℝ) (x : X) :
    radialBallAveragedOp ρ α x = (1 - α) • x + α • radialBallCompanion ρ x := by rfl

/-- Pointwise evaluation formula for `radialBallAveragedOp`. -/
@[simp, grind =]
theorem radialBallAveragedOp_apply (ρ α : ℝ) (x : X) :
    radialBallAveragedOp ρ α x = (1 - α) • x + α • radialBallCompanion ρ x := by rfl

private lemma not_lipschitzWith_one_radialBallCompanion [Nontrivial X] {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ LipschitzWith 1 (radialBallCompanion ρ : X → X) := by
  intro hlip
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  let x : X := ρ • u
  have hx_norm : ‖x‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.1.le, hu, mul_one]
  have hx_mem : x ∈ Metric.closedBall (0 : X) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
  have h0_mem : (0 : X) ∈ Metric.closedBall (0 : X) ρ := by
    rw [Metric.mem_closedBall, dist_self]; exact hρ.1.le
  have hRx : radialBallCompanion ρ x = -u := by
    rw [radialBallCompanion_of_mem hx_mem]
    dsimp [x]
    rw [smul_smul, inv_mul_cancel₀ hρ.1.ne', one_smul]
  have hR0 : radialBallCompanion ρ (0 : X) = 0 := by
    rw [radialBallCompanion_of_mem h0_mem, smul_zero, neg_zero]
  have hdist : ‖radialBallCompanion ρ x - radialBallCompanion ρ 0‖ ≤ ‖x - 0‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul x 0
  rw [hRx, hR0, sub_zero, sub_zero, norm_neg, hu, hx_norm] at hdist
  linarith [hρ.2]

private lemma isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp {r c ρ α : ℝ}
    (hX : IsRUniformConvexWith X r c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAlphaFirmlyNonexpansiveOn r c α
      (Metric.closedBall (0 : X) ρ) {y : X | 1 + ρ < ‖y‖}
      (radialBallAveragedOp ρ α) := by
  obtain ⟨hr, hc_pos, huc⟩ := isRUniformConvexWith_iff.mp hX
  have hr0 : 0 < r := by linarith
  rw [isAlphaFirmlyNonexpansiveOn_iff]
  refine ⟨hα, fun x hx y hy ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_gt : 1 + ρ < ‖y‖ := hy
  have hy_not_mem : y ∉ Metric.closedBall (0 : X) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  let T : X → X := radialBallAveragedOp ρ α
  let v : X := -(ρ⁻¹ • x)
  have hRx : radialBallCompanion ρ x = v := radialBallCompanion_of_mem hx
  have hRy : radialBallCompanion ρ y = 0 := radialBallCompanion_of_not_mem hy_not_mem
  have hT_diff : T x - T y = (1 - α) • (x - y) + α • v := by
    dsimp only [T]
    rw [radialBallAveragedOp_apply, radialBallAveragedOp_apply, hRx, hRy, smul_zero, add_zero]
    module
  have hres_diff : (x - T x) - (y - T y) = α • ((x - y) - v) := by
    dsimp only [T]
    rw [radialBallAveragedOp_apply, radialBallAveragedOp_apply, hRx, hRy, smul_zero, add_zero]
    module
  have huc_xy := huc α ⟨hα.1.le, hα.2.le⟩ (x - y) v
  rw [← hT_diff] at huc_xy
  have hv_le_one : ‖v‖ ^ r ≤ 1 := by
    have hv_norm : ‖v‖ ≤ 1 := by
      dsimp [v]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.1.le)]
      exact (inv_mul_le_one₀ hρ.1).mpr hx_norm
    exact Real.rpow_le_rpow (norm_nonneg _) hv_norm hr0.le |>.trans (by rw [Real.one_rpow])
  have hxy_ge_one : 1 ≤ ‖x - y‖ ^ r := by
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
    have hxy1 : 1 ≤ ‖x - y‖ := by linarith
    calc (1 : ℝ) = 1 ^ r := (Real.one_rpow r).symm
      _ ≤ ‖x - y‖ ^ r := Real.rpow_le_rpow zero_le_one hxy1 hr0.le
  have hpen := averaged_penalty_rpow_le hr hc_pos.le hα ((x - y) - v)
  rw [← hres_diff] at hpen
  nlinarith [hα.1]

end GeneralRadialBall

section PiLpRadialBall

private lemma nontrivial_piLp_fin {n : ℕ} (p : ℝ≥0∞) (hn : 0 < n) :
    Nontrivial (PiLp p (fun _ : Fin n ↦ ℝ)) :=
  ⟨PiLp.single p ⟨0, hn⟩ 1, 0, by rw [Ne, PiLp.single_eq_zero_iff]; exact one_ne_zero⟩

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Example 3.7: on `PiLp p (fun _ : Fin n ↦ ℝ)` with `0 < n` and `ρ ∈ (0, 1)`,
`radialBallCompanion ρ` is not nonexpansive (`¬ LipschitzWith 1`). -/
theorem not_lipschitzWith_one_radialBallCompanion_piLp (hn : 0 < n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ LipschitzWith 1 (radialBallCompanion ρ :
      PiLp p (fun _ : Fin n ↦ ℝ) → PiLp p (fun _ : Fin n ↦ ℝ)) := by
  have := nontrivial_piLp_fin p hn
  exact not_lipschitzWith_one_radialBallCompanion hρ

/-- Example 3.7: on `PiLp p (fun _ : Fin n ↦ ℝ)` with `0 < n`, `ρ ∈ (0, 1)`, and `α ∈ (0, 1)`,
`radialBallAveragedOp ρ α` is not $\alpha$-averaged. -/
theorem not_isAlphaAveraged_radialBallAveragedOp_piLp (hn : 0 < n) {ρ α : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsAlphaAveraged α (radialBallAveragedOp ρ α :
      PiLp p (fun _ : Fin n ↦ ℝ) → PiLp p (fun _ : Fin n ↦ ℝ)) := by
  intro havg
  obtain ⟨_, R, hR_lip, hTR⟩ := isAlphaAveraged_iff.mp havg
  have hR_eq : R = radialBallCompanion ρ :=
    eq_of_averaged_representation hα.1.ne' hTR (radialBallAveragedOp_apply ρ α)
  rw [hR_eq] at hR_lip
  exact not_lipschitzWith_one_radialBallCompanion_piLp (p := p) hn hρ hR_lip

/-- Example 3.7: on `PiLp p (fun _ : Fin n ↦ ℝ)` (`2 ≤ p < ∞`, `ρ ∈ (0, 1)`, `α ∈ (0, 1)`), for
any constant `c` with `IsRUniformConvexWith (PiLp p (fun _ : Fin n ↦ ℝ)) p.toReal c`,
`radialBallAveragedOp ρ α` is $\alpha$-firmly nonexpansive on
`Metric.closedBall 0 ρ × {y | 1 + ρ < ‖y‖}`. -/
theorem isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp {c ρ α : ℝ}
    (hX : IsRUniformConvexWith (PiLp p (fun _ : Fin n ↦ ℝ)) p.toReal c)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAlphaFirmlyNonexpansiveOn p.toReal c α
      (Metric.closedBall (0 : PiLp p (fun _ : Fin n ↦ ℝ)) ρ)
      {y : PiLp p (fun _ : Fin n ↦ ℝ) | 1 + ρ < ‖y‖}
      (radialBallAveragedOp ρ α) :=
  isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp hX hρ hα

/-- Example 3.7 (Clarkson specialization): on `PiLp p (fun _ : Fin n ↦ ℝ)` (`2 ≤ p < ∞`),
`radialBallAveragedOp ρ α` is $\alpha$-firmly nonexpansive on
`Metric.closedBall 0 ρ × {y | 1 + ρ < ‖y‖}` with `c = 4 / 2 ^ p.toReal`, while failing to be
$\alpha$-averaged whenever `0 < n`. -/
theorem isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp_piLp_clarkson (hn : 0 < n)
    (hp : 2 ≤ p) (hp_top : p ≠ ∞) {ρ α : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsAlphaFirmlyNonexpansiveOn p.toReal (4 / 2 ^ p.toReal) α
        (Metric.closedBall (0 : PiLp p (fun _ : Fin n ↦ ℝ)) ρ)
        {y : PiLp p (fun _ : Fin n ↦ ℝ) | 1 + ρ < ‖y‖}
        (radialBallAveragedOp ρ α) ∧
      ¬ IsAlphaAveraged α (radialBallAveragedOp ρ α :
        PiLp p (fun _ : Fin n ↦ ℝ) → PiLp p (fun _ : Fin n ↦ ℝ)) :=
  ⟨isAlphaFirmlyNonexpansiveOn_radialBallAveragedOp (PiLp.isRUniformConvexWith hp hp_top) hρ hα,
    not_isAlphaAveraged_radialBallAveragedOp_piLp hn hρ hα⟩

end PiLpRadialBall

end ExampleRadialBall

/-! ### Example 3.8: Global $\alpha_r$-firmly nonexpansive projection on $\ell^p$ ($p > 2$) that
is not $\alpha_r$-averaged -/

section ExampleSequenceLp

section LpFirstCoordProjBasic

/-- The first-coordinate projection
`lpFirstCoordProj p : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p`
sending `x = (x₀, x₁, x₂, ...)` to `(x₀, 0, 0, ...)`. -/
def lpFirstCoordProj (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) p) : lp (fun _ : ℕ ↦ ℝ) p :=
  lp.single p 0 (x 0)

/-- Definitional formula for `lpFirstCoordProj`. -/
theorem lpFirstCoordProj_def (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) p) :
    lpFirstCoordProj p x = lp.single p 0 (x 0) := by rfl

/-- Coordinate evaluation formula for `lpFirstCoordProj`. -/
@[grind =]
theorem lpFirstCoordProj_apply (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) p) (i : ℕ) :
    lpFirstCoordProj p x i = Pi.single (M := fun _ : ℕ ↦ ℝ) 0 (x 0) i := by rfl

/-- At coordinate `0`, `lpFirstCoordProj p x 0 = x 0`. -/
@[simp, grind =]
theorem lpFirstCoordProj_apply_zero (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) p) :
    lpFirstCoordProj p x 0 = x 0 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) p 0 (x 0)

/-- At every nonzero coordinate `i ≠ 0`, `lpFirstCoordProj p x i = 0`. -/
theorem lpFirstCoordProj_apply_ne_zero (p : ℝ≥0∞) (x : lp (fun _ : ℕ ↦ ℝ) p) {i : ℕ}
    (hi : i ≠ 0) : lpFirstCoordProj p x i = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p 0 (x 0) hi

/-- Exact $\ell^p$ norm-power split for `T = lpFirstCoordProj p` (`0 < p < ∞`):
`‖T x - T y‖ ^ p.toReal + ‖(x - T x) - (y - T y)‖ ^ p.toReal = ‖x - y‖ ^ p.toReal`. -/
theorem norm_lpFirstCoordProj_sub_rpow_add_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (x y : lp (fun _ : ℕ ↦ ℝ) p) :
    ‖lpFirstCoordProj p x - lpFirstCoordProj p y‖ ^ p.toReal +
        ‖(x - lpFirstCoordProj p x) - (y - lpFirstCoordProj p y)‖ ^ p.toReal =
      ‖x - y‖ ^ p.toReal := by
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let u : lp (fun _ : ℕ ↦ ℝ) p := lpFirstCoordProj p x - lpFirstCoordProj p y
  let v : lp (fun _ : ℕ ↦ ℝ) p := (x - lpFirstCoordProj p x) - (y - lpFirstCoordProj p y)
  let z : lp (fun _ : ℕ ↦ ℝ) p := x - y
  have hu_sum : Summable (fun i : ℕ ↦ ‖u i‖ ^ p.toReal) := (lp.memℓp u).summable hr0
  have hv_sum : Summable (fun i : ℕ ↦ ‖v i‖ ^ p.toReal) := (lp.memℓp v).summable hr0
  rw [lp.norm_rpow_eq_tsum hr0 u, lp.norm_rpow_eq_tsum hr0 v, lp.norm_rpow_eq_tsum hr0 z,
    ← Summable.tsum_add hu_sum hv_sum]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i = 0
  · subst hi
    have hu0 : u 0 = z 0 := by
      change lpFirstCoordProj p x 0 - lpFirstCoordProj p y 0 = x 0 - y 0
      rw [lpFirstCoordProj_apply_zero, lpFirstCoordProj_apply_zero]
    have hv0 : v 0 = 0 := by
      change (x 0 - lpFirstCoordProj p x 0) - (y 0 - lpFirstCoordProj p y 0) = 0
      rw [lpFirstCoordProj_apply_zero, lpFirstCoordProj_apply_zero, sub_self, sub_self, sub_self]
    rw [hu0, hv0, norm_zero, Real.zero_rpow hr0.ne', add_zero]
  · have hui : u i = 0 := by
      change lpFirstCoordProj p x i - lpFirstCoordProj p y i = 0
      rw [lpFirstCoordProj_apply_ne_zero p x hi, lpFirstCoordProj_apply_ne_zero p y hi, sub_self]
    have hvi : v i = z i := by
      change (x i - lpFirstCoordProj p x i) - (y i - lpFirstCoordProj p y i) = x i - y i
      rw [lpFirstCoordProj_apply_ne_zero p x hi, lpFirstCoordProj_apply_ne_zero p y hi,
        sub_zero, sub_zero]
    rw [hui, hvi, norm_zero, Real.zero_rpow hr0.ne', zero_add]

end LpFirstCoordProjBasic

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Example 3.8: for `0 < p < ∞` (`1 ≤ p`) and any `c > 0`, `lpFirstCoordProj p` is
$\alpha_r$-firmly nonexpansive on `lp (fun _ : ℕ ↦ ℝ) p` with `r = p.toReal` and
`α_r = c / (c + 2)` (with exact equality in the defining bound). -/
theorem isAlphaFirmlyNonexpansive_lpFirstCoordProj (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {c : ℝ}
    (hc : 0 < c) :
    IsAlphaFirmlyNonexpansive p.toReal c (c / (c + 2)) (lpFirstCoordProj p) := by
  let α_r : ℝ := c / (c + 2)
  have hc2 : 0 < c + 2 := by linarith
  have hα_pos : 0 < α_r := div_pos hc hc2
  have hα_lt : α_r < 1 := (div_lt_one hc2).mpr (by linarith)
  have hcoeff : c / 2 * ((1 - α_r) / α_r) = 1 := by
    dsimp [α_r]; field_simp [hc.ne', hc2.ne']; ring
  rw [isAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_pos, hα_lt⟩, fun x y ↦ ?_⟩
  rw [hcoeff, one_mul]
  linarith [norm_lpFirstCoordProj_sub_rpow_add_eq (p := p) hp0 hp_top x y]

omit [Fact (1 ≤ p)] in
/-- Counterexample for the intermediate step in Example 3.8 (`fne_Berdellima--Steidl.tex:581-586`):
at the distinct nonzero vectors `x = lp.single p 0 2` and `y = lp.single p 0 1`, any companion `R`
satisfying `lpFirstCoordProj p = (1 - α_r) • id + α_r • R` (`c > 0`, `α_r = c / (c + 2)`) fixes
both `x` and `y`, so `‖R x - R y‖ ^ p.toReal = ‖x - y‖ ^ p.toReal` rather than strict inequality. -/
theorem norm_companion_of_lpFirstCoordProj_eq_on_firstCoord {c : ℝ} (hc : 0 < c)
    {R : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p}
    (hTR : ∀ z, lpFirstCoordProj p z = (1 - c / (c + 2)) • z + (c / (c + 2)) • R z) :
    let x : lp (fun _ : ℕ ↦ ℝ) p := lp.single (E := fun _ : ℕ ↦ ℝ) p 0 2
    let y : lp (fun _ : ℕ ↦ ℝ) p := lp.single (E := fun _ : ℕ ↦ ℝ) p 0 1
    x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      ¬ (‖x - y‖ ^ p.toReal < ‖R x - R y‖ ^ p.toReal) := by
  intro x y
  have hα_ne : c / (c + 2) ≠ 0 := (div_pos hc (by linarith)).ne'
  have hfix_eq := fixedPoints_eq_of_averaged hα_ne hTR
  have hsingle_fix (a : ℝ) :
      lp.single (E := fun _ : ℕ ↦ ℝ) p 0 a ∈ Function.fixedPoints R := by
    rw [← hfix_eq]
    change lpFirstCoordProj p (lp.single (E := fun _ : ℕ ↦ ℝ) p 0 a) =
      lp.single (E := fun _ : ℕ ↦ ℝ) p 0 a
    rw [lpFirstCoordProj_def, lp.single_apply_self]
  have hRx : R x = x := hsingle_fix 2
  have hRy : R y = y := hsingle_fix 1
  have hx0 : x ≠ 0 := by
    intro h; have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) h
    simp only [x, lp.single_apply_self] at h0; exact two_ne_zero h0
  have hy0 : y ≠ 0 := by
    intro h; have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) h
    simp only [y, lp.single_apply_self] at h0; exact one_ne_zero h0
  have hxy : x ≠ y := by
    intro h; have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 0) h
    simp only [x, y, lp.single_apply_self] at h0; norm_num at h0
  refine ⟨hx0, hy0, hxy, ?_⟩
  rw [hRx, hRy]
  exact lt_irrefl _

/-- Sharp repair for the intermediate step in Example 3.8: on `lp (fun _ : ℕ ↦ ℝ) p` with
`2 < p < ∞`, for any `c` satisfying `IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) p.toReal c` and
`α_r = c / (c + 2)`, any operator `R` satisfying `lpFirstCoordProj p = (1 - α_r) • id + α_r • R`
strictly expands every pair `x, y` with `x - T x ≠ y - T y`: `‖x - y‖ < ‖R x - R y‖`. -/
theorem norm_lt_norm_companion_of_lpFirstCoordProj (hp : 2 < p) (hp_top : p ≠ ∞) {c : ℝ}
    (hX : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) p.toReal c) {R : lp (fun _ : ℕ ↦ ℝ) p →
      lp (fun _ : ℕ ↦ ℝ) p}
    (hTR : ∀ x, lpFirstCoordProj p x = (1 - c / (c + 2)) • x + (c / (c + 2)) • R x)
    {x y : lp (fun _ : ℕ ↦ ℝ) p}
    (hres_ne : x - lpFirstCoordProj p x ≠ y - lpFirstCoordProj p y) :
    ‖x - y‖ < ‖R x - R y‖ := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_two hp).ne'
  have hr_gt2 : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set r : ℝ := p.toReal
  have hr0 : 0 < r := by linarith
  obtain ⟨_, hc_pos, huc⟩ := isRUniformConvexWith_iff.mp hX
  let α_r : ℝ := c / (c + 2)
  have hc2 : 0 < c + 2 := by linarith
  have hα_pos : 0 < α_r := div_pos hc_pos hc2
  have hα_lt : α_r < 1 := (div_lt_one hc2).mpr (by linarith)
  let T := lpFirstCoordProj p
  have hT_diff : T x - T y = (1 - α_r) • (x - y) + α_r • (R x - R y) := by
    dsimp [T, α_r]; rw [hTR x, hTR y]; module
  have hres_diff : (x - T x) - (y - T y) = α_r • ((x - y) - (R x - R y)) := by
    dsimp [T, α_r]; rw [hTR x, hTR y]; module
  have huc_xy := huc α_r ⟨hα_pos.le, hα_lt.le⟩ (x - y) (R x - R y)
  rw [← hT_diff] at huc_xy
  have hres_pos : 0 < ‖(x - T x) - (y - T y)‖ ^ r :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hres_ne)) r
  have hres_rpow : ‖(x - T x) - (y - T y)‖ ^ r = α_r ^ r * ‖(x - y) - (R x - R y)‖ ^ r := by
    rw [hres_diff, norm_smul, Real.norm_of_nonneg hα_pos.le,
      Real.mul_rpow hα_pos.le (norm_nonneg _)]
  have hα_pow_lt : α_r ^ (r - 1) < α_r := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hα_pos hα_lt (by linarith : 1 < r - 1)
  have hα_pow_pos : 0 < α_r ^ (r - 1) := Real.rpow_pos_of_pos hα_pos (r - 1)
  have hα_r_pos : 0 < α_r ^ r := Real.rpow_pos_of_pos hα_pos r
  have hpen_eq : c / 2 * α_r * (1 - α_r) * ‖(x - y) - (R x - R y)‖ ^ r =
      c / 2 * ((1 - α_r) / α_r ^ (r - 1)) * ‖(x - T x) - (y - T y)‖ ^ r := by
    have hpow_split : α_r ^ r = α_r * α_r ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [Real.rpow_add hα_pos, Real.rpow_one]
    have h1 : ‖(x - y) - (R x - R y)‖ ^ r = (α_r ^ r)⁻¹ * ‖(x - T x) - (y - T y)‖ ^ r := by
      rw [hres_rpow, inv_mul_cancel_left₀ hα_r_pos.ne']
    rw [h1, hpow_split]
    field_simp [hα_pos.ne', hα_pow_pos.ne']
  rw [hpen_eq] at huc_xy
  have hdiv_lt : (1 - α_r) / α_r < (1 - α_r) / α_r ^ (r - 1) :=
    div_lt_div_of_pos_left (sub_pos.mpr hα_lt) hα_pow_pos hα_pow_lt
  have hstrict_pen :
      c / 2 * ((1 - α_r) / α_r) * ‖(x - T x) - (y - T y)‖ ^ r <
        c / 2 * ((1 - α_r) / α_r ^ (r - 1)) * ‖(x - T x) - (y - T y)‖ ^ r :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv_lt (by positivity)) hres_pos
  have hcoeff1 : c / 2 * ((1 - α_r) / α_r) = 1 := by
    dsimp [α_r]; field_simp [hc_pos.ne', hc2.ne']; ring
  have hsplit_eq := norm_lpFirstCoordProj_sub_rpow_add_eq (p := p) hp0 hp_top x y
  have hrpow_lt : ‖x - y‖ ^ r < ‖R x - R y‖ ^ r := by
    have hmul_lt : α_r * (‖x - y‖ ^ r - ‖R x - R y‖ ^ r) < 0 := by
      rw [hcoeff1, one_mul] at hstrict_pen
      dsimp [T, r] at *
      linarith
    have hsub_neg : ‖x - y‖ ^ r - ‖R x - R y‖ ^ r < 0 :=
      neg_of_mul_neg_right hmul_lt hα_pos.le
    linarith
  by_contra! hle
  exact hrpow_lt.not_ge (Real.rpow_le_rpow (norm_nonneg _) hle hr0.le)

/-- Example 3.8: at the second standard basis vector `e₁ = lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1`
and `0`, any operator `R` satisfying `lpFirstCoordProj p = (1 - α_r) • id + α_r • R` (`2 < p < ∞`,
`α_r = c / (c + 2)`) satisfies `‖e₁ - 0‖ < ‖R e₁ - R 0‖`, so `¬ LipschitzWith 1 R`. -/
theorem not_lipschitzWith_one_companion_of_lpFirstCoordProj (hp : 2 < p) (hp_top : p ≠ ∞) {c : ℝ}
    (hX : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) p.toReal c)
    {R : lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p}
    (hTR : ∀ x, lpFirstCoordProj p x = (1 - c / (c + 2)) • x + (c / (c + 2)) • R x) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1 - 0‖ <
        ‖R (lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1) - R 0‖ ∧
      ¬ LipschitzWith 1 R := by
  let e₁ : lp (fun _ : ℕ ↦ ℝ) p := lp.single (E := fun _ : ℕ ↦ ℝ) p 1 1
  have hTe₁ : lpFirstCoordProj p e₁ = 0 := by
    rw [lpFirstCoordProj_def]
    have he₁0 : e₁ 0 = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) p 1 1 (by decide)
    rw [he₁0, lp.single_zero]
  have hT0 : lpFirstCoordProj p 0 = 0 := by
    rw [lpFirstCoordProj_def]
    have h00 : (0 : lp (fun _ : ℕ ↦ ℝ) p) 0 = 0 := rfl
    rw [h00, lp.single_zero]
  have he₁_ne : e₁ ≠ 0 := by
    intro heq
    have h1 : e₁ 1 = (0 : lp (fun _ : ℕ ↦ ℝ) p) 1 :=
      congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ f 1) heq
    have h1_val : e₁ 1 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) p 1 1
    rw [h1_val] at h1
    exact one_ne_zero h1
  have hres_ne : e₁ - lpFirstCoordProj p e₁ ≠ 0 - lpFirstCoordProj p 0 := by
    rw [hTe₁, hT0, sub_zero, sub_self]
    exact he₁_ne
  have hlt := norm_lt_norm_companion_of_lpFirstCoordProj hp hp_top hX hTR hres_ne
  refine ⟨hlt, fun hlip ↦ ?_⟩
  have hle : ‖R e₁ - R 0‖ ≤ ‖e₁ - 0‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul e₁ 0
  exact hlt.not_ge hle

/-- Example 3.8: on `lp (fun _ : ℕ ↦ ℝ) p` with `2 < p < ∞`, for any `c` with
`IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) p.toReal c` and `α_r = c / (c + 2)`,
`lpFirstCoordProj p` is NOT $\alpha_r$-averaged. -/
theorem not_isAlphaAveraged_lpFirstCoordProj (hp : 2 < p) (hp_top : p ≠ ∞) {c : ℝ}
    (hX : IsRUniformConvexWith (lp (fun _ : ℕ ↦ ℝ) p) p.toReal c) :
    ¬ IsAlphaAveraged (c / (c + 2)) (lpFirstCoordProj p) := by
  intro havg
  obtain ⟨_, R, hR_lip, hTR⟩ := isAlphaAveraged_iff.mp havg
  exact (not_lipschitzWith_one_companion_of_lpFirstCoordProj hp hp_top hX hTR).2 hR_lip

/-- Example 3.8 (Clarkson specialization): with `c = 4 / 2 ^ p.toReal` and `α_r = c / (c + 2)` on
`lp (fun _ : ℕ ↦ ℝ) p` (`2 < p < ∞`), `lpFirstCoordProj p` is globally $\alpha_r$-firmly
nonexpansive. -/
theorem isAlphaFirmlyNonexpansive_lpFirstCoordProj_clarkson (hp : 2 < p) (hp_top : p ≠ ∞) :
    IsAlphaFirmlyNonexpansive p.toReal (4 / 2 ^ p.toReal)
      ((4 / 2 ^ p.toReal) / (4 / 2 ^ p.toReal + 2)) (lpFirstCoordProj p) := by
  have hX := lp.isRUniformConvexWith (ι := ℕ) hp.le hp_top
  exact isAlphaFirmlyNonexpansive_lpFirstCoordProj (lt_trans zero_lt_two hp).ne' hp_top
    (isRUniformConvexWith_iff.mp hX).2.1

/-- Example 3.8 (Clarkson specialization): with `c = 4 / 2 ^ p.toReal` and `α_r = c / (c + 2)` on
`lp (fun _ : ℕ ↦ ℝ) p` (`2 < p < ∞`), `lpFirstCoordProj p` is not $\alpha_r$-averaged. -/
theorem not_isAlphaAveraged_lpFirstCoordProj_clarkson (hp : 2 < p) (hp_top : p ≠ ∞) :
    ¬ IsAlphaAveraged ((4 / 2 ^ p.toReal) / (4 / 2 ^ p.toReal + 2)) (lpFirstCoordProj p) :=
  not_isAlphaAveraged_lpFirstCoordProj hp hp_top (lp.isRUniformConvexWith (ι := ℕ) hp.le hp_top)

end ExampleSequenceLp

end Papers.arxiv_2104_05304
