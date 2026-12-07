module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import Papers.arxiv_2111_09623.BesselKSlit

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Holomorphic Two-Branch Modified Bessel Sums

This module formalizes in Lean with standard axioms the complex branch arguments
$X_k^\pm(a; \lambda) = ((2k + 1)\pi \pm i\lambda)a$ and
$\hat{X}_k^\pm(a; \lambda) = ((2k + 2)\pi \pm i\lambda)a$, the holomorphic two-branch modified
Bessel sums `besselSumMinusHol` and `besselSumPlusHol` extending $T_\mu(a; \lambda)$ and
$\hat{T}_\mu(a; \lambda)$ across the right half-plane sector $|\arg a| < \pi / 2$ for $\mu < 1$,
their absolute summability, exponential decay on Stokes subsectors, vanishing at infinity, and
$\lambda = 0$ reductions. Polar representations (``, ``) and numerical /
non-real counterexamples are in `Papers.arxiv_2111_09623.BesselSumsPolar`.

## Main declarations

* `Papers.arxiv_2111_09623.besselArgMinusPlus`, `Papers.arxiv_2111_09623.besselArgMinusMinus`,
  `Papers.arxiv_2111_09623.besselArgPlusPlus`, `Papers.arxiv_2111_09623.besselArgPlusMinus`:
  complex branch arguments $X_k^\pm(a; \lambda)$ and $\hat{X}_k^\pm(a; \lambda)$, together with
  unfolding formulas (`*_def`), slit-plane membership (`*_mem_slitPlane`), non-vanishing
  (`*_ne_zero`), and subsector / large-$k$ positive-real-part lemmas
  (`re_besselArg*_pos_of_lt`, `re_besselArg*_pos_of_mem_openSector`, `re_besselArg*_zero_pos`,
  `eventually_re_besselArgMinus_pos`, `eventually_re_besselArgPlus_pos`).
* `Papers.arxiv_2111_09623.besselSumMinusHolTerm`, `Papers.arxiv_2111_09623.besselSumMinusHol`,
  `Papers.arxiv_2111_09623.besselSumPlusHolTerm`, `Papers.arxiv_2111_09623.besselSumPlusHol`:
  holomorphic two-branch Bessel sums on $|\arg a| < \pi / 2$ for $\mu < 1$, with unfolding
  formulas (`*_def`), absolute summability (`summable_besselSumMinusHol_term`,
  `summable_besselSumPlusHol_term`), Stokes subsector exponential decay
  (`exists_norm_besselSumMinusHol_le_exp`, `exists_norm_besselSumPlusHol_le_exp`), vanishing at
  infinity (`tendsto_besselSumMinusHol_nhds_zero`, `tendsto_besselSumPlusHol_nhds_zero`), and
  $\lambda = 0$ evaluations (`summable_olversBesselMinus_term`, `summable_olversBesselPlus_term`,
  `besselSumMinusHol_zero_right`, `besselSumPlusHol_zero_right`).

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`):
  - Section 1 (``, line 110) and Section 4 (lines 477–481): $\lambda = 0$ series
    reductions `besselSumMinusHol_zero_right` and `besselSumPlusHol_zero_right`.
  - Section 2.2 (``, lines 259–263): `besselArgMinusPlus`, `besselArgMinusMinus`,
    `besselSumMinusHol`, `summable_besselSumMinusHol_term`,
    `exists_norm_besselSumMinusHol_le_exp`.
  - Section 3 (``, lines 340–345): `besselArgPlusPlus`, `besselArgPlusMinus`,
    `besselSumPlusHol`, `summable_besselSumPlusHol_term`, `exists_norm_besselSumPlusHol_le_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Complex Branch Arguments $X_k^\pm(a; \lambda)$ and $\hat{X}_k^\pm(a; \lambda)$ -/

/-- Upper-branch complex Bessel argument $X_k^+(a; \lambda) = ((2k + 1)\pi + i\lambda)a$. -/
noncomputable def besselArgMinusPlus (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a

/-- Unfolding formula for `besselArgMinusPlus`. -/
theorem besselArgMinusPlus_def (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselArgMinusPlus a lam k =
      ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a := by rfl

/-- Lower-branch complex Bessel argument $X_k^-(a; \lambda) = ((2k + 1)\pi - i\lambda)a$. -/
noncomputable def besselArgMinusMinus (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a

/-- Unfolding formula for `besselArgMinusMinus`. -/
theorem besselArgMinusMinus_def (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselArgMinusMinus a lam k =
      ((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a := by rfl

/-- Upper-branch complex Bessel argument $\hat{X}_k^+(a; \lambda) = ((2k + 2)\pi + i\lambda)a$. -/
noncomputable def besselArgPlusPlus (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a

/-- Unfolding formula for `besselArgPlusPlus`. -/
theorem besselArgPlusPlus_def (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselArgPlusPlus a lam k =
      ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a := by rfl

/-- Lower-branch complex Bessel argument $\hat{X}_k^-(a; \lambda) = ((2k + 2)\pi - i\lambda)a$. -/
noncomputable def besselArgPlusMinus (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a

/-- Unfolding formula for `besselArgPlusMinus`. -/
theorem besselArgPlusMinus_def (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselArgPlusMinus a lam k =
      ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a := by rfl

private lemma ofReal_add_I_mul_mem_slitPlane {c lam : ℝ} (hc : 0 < c) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ((c : ℂ) + Complex.I * (lam : ℂ)) * a ∈ Complex.slitPlane := by
  have hw : (c : ℂ) + Complex.I * (lam : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp [hc])
  have hmul := Complex.mul_mem_openSector_add hw ha (by linarith [Real.pi_pos])
  rw [add_halves] at hmul
  exact Complex.openSector_subset_slitPlane le_rfl hmul

private lemma besselArg_factor_add (m : ℕ) (a : ℂ) (lam : ℝ) :
    (m : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a =
      ((((m : ℝ) * Real.pi : ℝ) : ℂ) + Complex.I * (lam : ℂ)) * a := by push_cast; ring

private lemma besselArg_factor_sub (m : ℕ) (a : ℂ) (lam : ℝ) :
    (m : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a =
      ((((m : ℝ) * Real.pi : ℝ) : ℂ) + Complex.I * (-lam : ℝ)) * a := by push_cast; ring

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$X_k^+(a; \lambda) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem besselArgMinusPlus_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgMinusPlus a lam k ∈ Complex.slitPlane := by
  rw [besselArgMinusPlus_def, besselArg_factor_add]
  exact ofReal_add_I_mul_mem_slitPlane (by positivity) ha

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$X_k^+(a; \lambda) \ne 0$. -/
theorem besselArgMinusPlus_ne_zero {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgMinusPlus a lam k ≠ 0 :=
  Complex.slitPlane_ne_zero (besselArgMinusPlus_mem_slitPlane ha lam k)

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$X_k^-(a; \lambda) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem besselArgMinusMinus_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgMinusMinus a lam k ∈ Complex.slitPlane := by
  rw [besselArgMinusMinus_def, besselArg_factor_sub]
  exact ofReal_add_I_mul_mem_slitPlane (by positivity) ha

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$X_k^-(a; \lambda) \ne 0$. -/
theorem besselArgMinusMinus_ne_zero {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgMinusMinus a lam k ≠ 0 :=
  Complex.slitPlane_ne_zero (besselArgMinusMinus_mem_slitPlane ha lam k)

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$\hat{X}_k^+(a; \lambda) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem besselArgPlusPlus_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgPlusPlus a lam k ∈ Complex.slitPlane := by
  rw [besselArgPlusPlus_def, besselArg_factor_add]
  exact ofReal_add_I_mul_mem_slitPlane (by positivity) ha

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$\hat{X}_k^+(a; \lambda) \ne 0$. -/
theorem besselArgPlusPlus_ne_zero {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgPlusPlus a lam k ≠ 0 :=
  Complex.slitPlane_ne_zero (besselArgPlusPlus_mem_slitPlane ha lam k)

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$\hat{X}_k^-(a; \lambda) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem besselArgPlusMinus_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgPlusMinus a lam k ∈ Complex.slitPlane := by
  rw [besselArgPlusMinus_def, besselArg_factor_sub]
  exact ofReal_add_I_mul_mem_slitPlane (by positivity) ha

/-- For $a \in \Sigma_{\pi / 2}$, $\lambda \in \mathbb{R}$, and $k \in \mathbb{N}$,
$\hat{X}_k^-(a; \lambda) \ne 0$. -/
theorem besselArgPlusMinus_ne_zero {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (k : ℕ) : besselArgPlusMinus a lam k ≠ 0 :=
  Complex.slitPlane_ne_zero (besselArgPlusMinus_mem_slitPlane ha lam k)

private lemma re_ofReal_add_I_mul_pos_of_lt {c lam : ℝ} {a : ℂ}
    (hlt : |lam| * |a.im| < c * a.re) :
    0 < (((c : ℂ) + Complex.I * (lam : ℂ)) * a).re := by
  have hre : (((c : ℂ) + Complex.I * (lam : ℂ)) * a).re = c * a.re - lam * a.im := by
    simp [sub_eq_add_neg]
  have habs : lam * a.im ≤ |lam| * |a.im| := (le_abs_self _).trans_eq (abs_mul lam a.im)
  linarith

private lemma re_ofReal_add_I_mul_pos_of_mem_openSector {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {a : ℂ} (ha : a ∈ Complex.openSector (Real.arctan (c / lam))) :
    0 < (((c : ℂ) + Complex.I * (lam : ℂ)) * a).re := by
  set δ : ℝ := Real.pi / 2 - Real.arctan (c / lam)
  have hδ0 : 0 < δ := sub_pos.mpr (Real.arctan_lt_pi_div_two _)
  have hδ_pi : δ < Real.pi / 2 := by
    dsimp [δ]; linarith [Real.arctan_pos.mpr (div_pos hc hlam)]
  have ha' : a ∈ Complex.openSector (Real.pi / 2 - δ) := by convert ha using 2; dsimp [δ]; ring
  obtain ⟨_, ha_im⟩ := (Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ_pi).mp ha'
  have hcot : Real.cot δ = c / lam := by
    dsimp [δ]
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  rw [hcot, div_mul_eq_mul_div] at ha_im
  exact re_ofReal_add_I_mul_pos_of_lt
    (by rw [abs_of_pos hlam]; exact (lt_div_iff₀' hlam).mp ha_im)

private lemma re_ofReal_sub_I_mul_pos_of_mem_openSector {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {a : ℂ} (ha : a ∈ Complex.openSector (Real.arctan (c / lam))) :
    0 < (((c : ℂ) - Complex.I * (lam : ℂ)) * a).re := by
  have h := re_ofReal_add_I_mul_pos_of_mem_openSector hc hlam
    (Complex.conj_mem_openSector_iff.mpr ha)
  have hconj : starRingEnd ℂ (((c : ℂ) + Complex.I * (lam : ℂ)) * starRingEnd ℂ a) =
      ((c : ℂ) - Complex.I * (lam : ℂ)) * a := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rwa [← hconj, Complex.conj_re]

/-- When $|\lambda| |\mathrm{Im}\,a| < (2k + 1)\pi\,\mathrm{Re}\,a$,
$\mathrm{Re}\,X_k^+(a; \lambda) > 0$. -/
theorem re_besselArgMinusPlus_pos_of_lt {a : ℂ} {lam : ℝ} {k : ℕ}
    (hlt : |lam| * |a.im| < ((2 * k + 1 : ℕ) : ℝ) * Real.pi * a.re) :
    0 < (besselArgMinusPlus a lam k).re := by
  rw [besselArgMinusPlus_def, besselArg_factor_add]; exact re_ofReal_add_I_mul_pos_of_lt hlt

/-- When $|\lambda| |\mathrm{Im}\,a| < (2k + 1)\pi\,\mathrm{Re}\,a$,
$\mathrm{Re}\,X_k^-(a; \lambda) > 0$. -/
theorem re_besselArgMinusMinus_pos_of_lt {a : ℂ} {lam : ℝ} {k : ℕ}
    (hlt : |lam| * |a.im| < ((2 * k + 1 : ℕ) : ℝ) * Real.pi * a.re) :
    0 < (besselArgMinusMinus a lam k).re := by
  rw [besselArgMinusMinus_def, besselArg_factor_sub]
  exact re_ofReal_add_I_mul_pos_of_lt (by simpa [abs_neg] using hlt)

/-- When $|\lambda| |\mathrm{Im}\,a| < (2k + 2)\pi\,\mathrm{Re}\,a$,
$\mathrm{Re}\,\hat{X}_k^+(a; \lambda) > 0$. -/
theorem re_besselArgPlusPlus_pos_of_lt {a : ℂ} {lam : ℝ} {k : ℕ}
    (hlt : |lam| * |a.im| < ((2 * k + 2 : ℕ) : ℝ) * Real.pi * a.re) :
    0 < (besselArgPlusPlus a lam k).re := by
  rw [besselArgPlusPlus_def, besselArg_factor_add]; exact re_ofReal_add_I_mul_pos_of_lt hlt

/-- When $|\lambda| |\mathrm{Im}\,a| < (2k + 2)\pi\,\mathrm{Re}\,a$,
$\mathrm{Re}\,\hat{X}_k^-(a; \lambda) > 0$. -/
theorem re_besselArgPlusMinus_pos_of_lt {a : ℂ} {lam : ℝ} {k : ℕ}
    (hlt : |lam| * |a.im| < ((2 * k + 2 : ℕ) : ℝ) * Real.pi * a.re) :
    0 < (besselArgPlusMinus a lam k).re := by
  rw [besselArgPlusMinus_def, besselArg_factor_sub]
  exact re_ofReal_add_I_mul_pos_of_lt (by simpa [abs_neg] using hlt)

/-- For $\lambda > 0$ and $a \in \Sigma_{\arctan((2k + 1)\pi / \lambda)}$,
$\mathrm{Re}\,X_k^+(a; \lambda) > 0$. -/
theorem re_besselArgMinusPlus_pos_of_mem_openSector {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.arctan (((2 * k + 1 : ℕ) : ℝ) * Real.pi / lam))) :
    0 < (besselArgMinusPlus a lam k).re := by
  rw [besselArgMinusPlus_def, besselArg_factor_add]
  exact re_ofReal_add_I_mul_pos_of_mem_openSector (by positivity) hlam ha

/-- For $\lambda > 0$ and $a \in \Sigma_{\arctan((2k + 1)\pi / \lambda)}$,
$\mathrm{Re}\,X_k^-(a; \lambda) > 0$. -/
theorem re_besselArgMinusMinus_pos_of_mem_openSector {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.arctan (((2 * k + 1 : ℕ) : ℝ) * Real.pi / lam))) :
    0 < (besselArgMinusMinus a lam k).re := by
  have h := re_ofReal_sub_I_mul_pos_of_mem_openSector
    (by positivity : 0 < ((2 * k + 1 : ℕ) : ℝ) * Real.pi) hlam ha
  convert h using 2; rw [besselArgMinusMinus_def]; push_cast; ring

/-- For $\lambda > 0$ and $a \in \Sigma_{\arctan((2k + 2)\pi / \lambda)}$,
$\mathrm{Re}\,\hat{X}_k^+(a; \lambda) > 0$. -/
theorem re_besselArgPlusPlus_pos_of_mem_openSector {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.arctan (((2 * k + 2 : ℕ) : ℝ) * Real.pi / lam))) :
    0 < (besselArgPlusPlus a lam k).re := by
  rw [besselArgPlusPlus_def, besselArg_factor_add]
  exact re_ofReal_add_I_mul_pos_of_mem_openSector (by positivity) hlam ha

/-- For $\lambda > 0$ and $a \in \Sigma_{\arctan((2k + 2)\pi / \lambda)}$,
$\mathrm{Re}\,\hat{X}_k^-(a; \lambda) > 0$. -/
theorem re_besselArgPlusMinus_pos_of_mem_openSector {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.arctan (((2 * k + 2 : ℕ) : ℝ) * Real.pi / lam))) :
    0 < (besselArgPlusMinus a lam k).re := by
  have h := re_ofReal_sub_I_mul_pos_of_mem_openSector
    (by positivity : 0 < ((2 * k + 2 : ℕ) : ℝ) * Real.pi) hlam ha
  convert h using 2; rw [besselArgPlusMinus_def]; push_cast; ring

/-- At $\lambda = 0$, $\mathrm{Re}\,X_k^+(a; 0) > 0$ for all $a \in \Sigma_{\pi / 2}$. -/
theorem re_besselArgMinusPlus_zero_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (k : ℕ) : 0 < (besselArgMinusPlus a 0 k).re := by
  have ha_re := Complex.mem_openSector_pi_div_two_iff.mp ha
  exact re_besselArgMinusPlus_pos_of_lt (by rw [abs_zero, zero_mul]; positivity)

/-- At $\lambda = 0$, $\mathrm{Re}\,X_k^-(a; 0) > 0$ for all $a \in \Sigma_{\pi / 2}$. -/
theorem re_besselArgMinusMinus_zero_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (k : ℕ) : 0 < (besselArgMinusMinus a 0 k).re := by
  have ha_re := Complex.mem_openSector_pi_div_two_iff.mp ha
  exact re_besselArgMinusMinus_pos_of_lt (by rw [abs_zero, zero_mul]; positivity)

/-- At $\lambda = 0$, $\mathrm{Re}\,\hat{X}_k^+(a; 0) > 0$ for all $a \in \Sigma_{\pi / 2}$. -/
theorem re_besselArgPlusPlus_zero_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (k : ℕ) : 0 < (besselArgPlusPlus a 0 k).re := by
  have ha_re := Complex.mem_openSector_pi_div_two_iff.mp ha
  exact re_besselArgPlusPlus_pos_of_lt (by rw [abs_zero, zero_mul]; positivity)

/-- At $\lambda = 0$, $\mathrm{Re}\,\hat{X}_k^-(a; 0) > 0$ for all $a \in \Sigma_{\pi / 2}$. -/
theorem re_besselArgPlusMinus_zero_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (k : ℕ) : 0 < (besselArgPlusMinus a 0 k).re := by
  have ha_re := Complex.mem_openSector_pi_div_two_iff.mp ha
  exact re_besselArgPlusMinus_pos_of_lt (by rw [abs_zero, zero_mul]; positivity)

private lemma eventually_mul_pi_re_gt_abs_mul {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ k : ℕ in atTop, |lam| * |a.im| < ((2 * k + d : ℕ) : ℝ) * Real.pi * a.re := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hpi_re : 0 < Real.pi * a.re := mul_pos Real.pi_pos ha_re
  obtain ⟨K, hK⟩ := exists_nat_gt (|lam| * |a.im| / (Real.pi * a.re))
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk' : |lam| * |a.im| / (Real.pi * a.re) < ((2 * k + d : ℕ) : ℝ) :=
    hK.trans_le (by exact_mod_cast (by omega : K ≤ 2 * k + d))
  linarith [(div_lt_iff₀ hpi_re).mp hk']

/-- For any $a \in \Sigma_{\pi / 2}$ and $\lambda \in \mathbb{R}$, both $X_k^+(a; \lambda)$ and
$X_k^-(a; \lambda)$ have strictly positive real part for all sufficiently large $k$. -/
theorem eventually_re_besselArgMinus_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      0 < (besselArgMinusPlus a lam k).re ∧ 0 < (besselArgMinusMinus a lam k).re := by
  filter_upwards [eventually_mul_pi_re_gt_abs_mul ha lam 1 le_rfl] with k hlt
  exact ⟨re_besselArgMinusPlus_pos_of_lt hlt, re_besselArgMinusMinus_pos_of_lt hlt⟩

/-- For any $a \in \Sigma_{\pi / 2}$ and $\lambda \in \mathbb{R}$, both $\hat{X}_k^+(a; \lambda)$
and $\hat{X}_k^-(a; \lambda)$ have strictly positive real part for all sufficiently large $k$. -/
theorem eventually_re_besselArgPlus_pos {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2))
    (lam : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      0 < (besselArgPlusPlus a lam k).re ∧ 0 < (besselArgPlusMinus a lam k).re := by
  filter_upwards [eventually_mul_pi_re_gt_abs_mul ha lam 2 (by omega)] with k hlt
  exact ⟨re_besselArgPlusPlus_pos_of_lt hlt, re_besselArgPlusMinus_pos_of_lt hlt⟩

/-! ### 2. Holomorphic Two-Branch Bessel Sums on $|\arg a| < \pi / 2$ -/

/-- $k$-th summand of the holomorphic two-branch Bessel sum for $S_\mu^-(a; \lambda)$. -/
noncomputable def besselSumMinusHolTerm (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
    (besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k) /
      (besselArgMinusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
  Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
    (besselKSlit (1 / 2 - μ) (besselArgMinusMinus a lam k) /
      (besselArgMinusMinus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ))

/-- Unfolding formula for `besselSumMinusHolTerm`. -/
theorem besselSumMinusHolTerm_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselSumMinusHolTerm μ a lam k =
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (besselArgMinusPlus a lam k) /
          (besselArgMinusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (besselArgMinusMinus a lam k) /
          (besselArgMinusMinus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by rfl

/-- Holomorphic two-branch modified Bessel sum extending $T_\mu(a; \lambda)$ to all
$a \in \Sigma_{\pi / 2}$ and $\mu < 1$. -/
noncomputable def besselSumMinusHol (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  (Real.Gamma (1 - μ) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
    a ^ ((1 - 2 * μ : ℝ) : ℂ) *
    ∑' k : ℕ, besselSumMinusHolTerm μ a lam k

/-- Unfolding formula for `besselSumMinusHol`. -/
theorem besselSumMinusHol_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    besselSumMinusHol μ a lam =
      (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∑' k : ℕ, besselSumMinusHolTerm μ a lam k := by rfl

/-- $k$-th summand of the holomorphic two-branch Bessel sum for $S_\mu^+(a; \lambda)$. -/
noncomputable def besselSumPlusHolTerm (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
    (besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k) /
      (besselArgPlusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
  Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
    (besselKSlit (1 / 2 - μ) (besselArgPlusMinus a lam k) /
      (besselArgPlusMinus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ))

/-- Unfolding formula for `besselSumPlusHolTerm`. -/
theorem besselSumPlusHolTerm_def (μ : ℝ) (a : ℂ) (lam : ℝ) (k : ℕ) :
    besselSumPlusHolTerm μ a lam k =
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (besselArgPlusPlus a lam k) /
          (besselArgPlusPlus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (besselArgPlusMinus a lam k) /
          (besselArgPlusMinus a lam k) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by rfl

/-- Holomorphic two-branch modified Bessel sum extending $\hat{T}_\mu(a; \lambda)$ to all
$a \in \Sigma_{\pi / 2}$ and $\mu < 1$. -/
noncomputable def besselSumPlusHol (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  (Real.Gamma (1 - μ) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
    a ^ ((1 - 2 * μ : ℝ) : ℂ) *
    ∑' k : ℕ, besselSumPlusHolTerm μ a lam k

/-- Unfolding formula for `besselSumPlusHol`. -/
theorem besselSumPlusHol_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    besselSumPlusHol μ a lam =
      (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∑' k : ℕ, besselSumPlusHolTerm μ a lam k := by rfl

private lemma norm_besselKSlit_div_cpow_le (μ : ℝ) {X : ℂ} (hX : 1 ≤ X.re) :
    ‖besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2) *
        max 1 (‖X‖ ^ (μ - 1 / 2)) * Real.exp (-X.re) := by
  have hX_pos : 0 < X.re := by linarith
  rw [norm_div, besselKSlit_eq_besselK (1 / 2 - μ) hX_pos, Complex.norm_cpow_real,
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg X), show -(1 / 2 - μ) = μ - 1 / 2 by ring]
  have hK1 := Complex.norm_besselK_le (1 / 2 - μ) X
  have hK2 := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp (1 / 2 - μ) hX_pos
  have hsqrt := Real.sqrt_le_sqrt (div_le_self (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hX)
  have hexp : Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re)) ≤
      Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-X.re) := by
    have hdiv := div_le_div_of_nonneg_left
      (sq_nonneg (1 / 2 - μ)) two_pos (by linarith : 2 ≤ 2 * X.re)
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add _ _)
  have hpow : ‖X‖ ^ (μ - 1 / 2) ≤ max 1 (‖X‖ ^ (μ - 1 / 2)) := le_max_right _ _
  calc ‖Complex.besselK (1 / 2 - μ) X‖ * ‖X‖ ^ (μ - 1 / 2)
      ≤ (Real.sqrt (2 * Real.pi / X.re) *
          Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re))) *
          max 1 (‖X‖ ^ (μ - 1 / 2)) := by gcongr; exact hK1.trans hK2
    _ ≤ (Real.sqrt (2 * Real.pi) * (Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-X.re))) *
          max 1 (‖X‖ ^ (μ - 1 / 2)) := by gcongr
    _ = Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2) *
          max 1 (‖X‖ ^ (μ - 1 / 2)) * Real.exp (-X.re) := by ring

private lemma norm_branch_prefactor_pos (μ : ℝ) :
    ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 ∧
      ‖Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]

private lemma summable_rpow_add_one_mul_exp_neg (p c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-c * (k : ℝ))) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c / 2) (by positivity)
  have ht_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-(c / 2) * ((k : ℝ) + 1)))
      atTop (𝓝 0) :=
    ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_nat.eventually (eventually_le_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ ↦ Real.exp c * (Real.exp (-(c / 2))) ^ (k + N)) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective (add_left_injective N)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hexp : Real.exp (-c * ((k + N : ℕ) : ℝ)) =
      Real.exp c * Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) *
        Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 := hN (k + N) (Nat.le_add_left N k)
  have h2 : Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) ≤
      Real.exp (-(c / 2) * ((k + N : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (k + N)])
  calc (((k + N : ℕ) : ℝ) + 1) ^ p * Real.exp (-c * ((k + N : ℕ) : ℝ))
      = (Real.exp c * ((((k + N : ℕ) : ℝ) + 1) ^ p *
          Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)))) *
          Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) := by rw [hexp]; ring
    _ ≤ (Real.exp c * 1) * Real.exp (-(c / 2) * ((k + N : ℕ) : ℝ)) := by gcongr
    _ = Real.exp c * (Real.exp (-(c / 2))) ^ (k + N) := by
        rw [mul_one, ← Real.exp_nat_mul]; congr 2; ring

private lemma summable_besselKSlit_branch_of_bounds (μ : ℝ) {X : ℕ → ℂ} {c₀ C₁ : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hre : ∀ᶠ k : ℕ in atTop, c₀ * (k : ℝ) ≤ (X k).re)
    (hnorm : ∀ᶠ k : ℕ in atTop, ‖X k‖ ≤ C₁ * ((k : ℝ) + 1)) :
    Summable (fun k : ℕ ↦ ‖besselKSlit (1 / 2 - μ) (X k) /
      (X k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖) := by
  set p : ℝ := max 0 (μ - 1 / 2)
  have hp0 : 0 ≤ p := le_max_left _ _
  set B₁ : ℝ := max 1 (C₁ ^ p)
  set K₀ : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2)
  have h_ev1 : ∀ᶠ k : ℕ in atTop, 1 ≤ (X k).re := by
    have ht := Tendsto.const_mul_atTop hc₀ tendsto_natCast_atTop_atTop
    filter_upwards [hre, ht.eventually (eventually_ge_atTop (1 : ℝ))] with k hk1 hk2; linarith
  have hall : ∀ᶠ k : ℕ in atTop,
      ‖besselKSlit (1 / 2 - μ) (X k) / (X k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
        (K₀ * B₁) * (((k : ℝ) + 1) ^ p * Real.exp (-c₀ * (k : ℝ))) := by
    filter_upwards [h_ev1, hre, hnorm] with k hk_re hk_c0 hk_n
    have hXn_ge1 : 1 ≤ ‖X k‖ := hk_re.trans (Complex.re_le_norm _)
    have hpow_le : max 1 (‖X k‖ ^ (μ - 1 / 2)) ≤ B₁ * ((k : ℝ) + 1) ^ p := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hXn_ge1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
      have h2 : ‖X k‖ ^ p ≤ (C₁ * ((k : ℝ) + 1)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hk_n hp0
      rw [Real.mul_rpow hC₁.le (by positivity)] at h2
      have h2' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
        (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p)
      exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow (by linarith) hp0)) (h1.trans (h2.trans h2'))
    calc ‖besselKSlit (1 / 2 - μ) (X k) / (X k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
        ≤ K₀ * max 1 (‖X k‖ ^ (μ - 1 / 2)) * Real.exp (-(X k).re) :=
          norm_besselKSlit_div_cpow_le μ hk_re
      _ ≤ K₀ * (B₁ * ((k : ℝ) + 1) ^ p) * Real.exp (-c₀ * (k : ℝ)) := by gcongr; linarith
      _ = (K₀ * B₁) * (((k : ℝ) + 1) ^ p * Real.exp (-c₀ * (k : ℝ))) := by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (((summable_rpow_add_one_mul_exp_neg p c₀ hc₀).mul_left (K₀ * B₁)).comp_injective
      (add_left_injective N))

private lemma norm_natCast_mul_pi_mul_eq (m : ℕ) (a : ℂ) :
    ‖(m : ℂ) * (Real.pi : ℂ) * a‖ = (m : ℝ) * Real.pi * ‖a‖ := by
  have hc : (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma besselArg_norm_bound {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℂ) (lam : ℝ)
    {d : ℕ} (hd : d ≤ 2) (k : ℕ) :
    ‖(((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ ≤
      (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖a‖ := by
  have h1 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤
      (2 * Real.pi + |lam|) * ((k : ℝ) + 1) := by
    have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
  have hs_n : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
  calc ‖(((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) +
          (s : ℂ) * (Complex.I * (lam : ℂ) * a)‖
      ≤ ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a‖ +
          ‖(s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ := norm_add_le _ _
    _ = (((2 * k + d : ℕ) : ℝ) * Real.pi + |lam|) * ‖a‖ := by
        rw [norm_natCast_mul_pi_mul_eq, norm_mul, hs_n, one_mul]; simp [add_mul]
    _ ≤ (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖a‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg a)

private lemma summable_two_branch_hol_term (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    Summable (fun k : ℕ ↦ ‖
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ)
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a) ^
            ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ)
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a) ^
            ((1 / 2 - μ : ℝ) : ℂ))‖) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hpi_re : 0 < Real.pi * a.re := mul_pos Real.pi_pos ha_re
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ha_re
  set C₁ : ℝ := (2 * Real.pi + |lam|) * ‖a‖
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (|lam| * |a.im| / (Real.pi * a.re))
  have hev_lt : ∀ᶠ k : ℕ in atTop, |lam| * |a.im| < ((k : ℝ) + 1) * Real.pi * a.re := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk' : |lam| * |a.im| / (Real.pi * a.re) < (k : ℝ) + 1 :=
      hK.trans_le (by exact_mod_cast (by omega : K ≤ k + 1))
    linarith [(div_lt_iff₀ hpi_re).mp hk']
  have h2k : ∀ k : ℕ, ((k : ℝ) + 1) * Real.pi * a.re + (k : ℝ) * Real.pi * a.re ≤
      ((2 * k + d : ℕ) : ℝ) * Real.pi * a.re := fun k ↦ by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    push_cast; nlinarith [Real.pi_pos]
  have hre_plus : ∀ᶠ k : ℕ in atTop, Real.pi * a.re * (k : ℝ) ≤
      (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a).re := by
    filter_upwards [hev_lt] with k hlt
    have hre : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a).re =
        ((2 * k + d : ℕ) : ℝ) * Real.pi * a.re - lam * a.im := by simp [sub_eq_add_neg]
    have habs : lam * a.im ≤ |lam| * |a.im| := (le_abs_self _).trans_eq (abs_mul lam a.im)
    linarith [h2k k]
  have hre_minus : ∀ᶠ k : ℕ in atTop, Real.pi * a.re * (k : ℝ) ≤
      (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a).re := by
    filter_upwards [hev_lt] with k hlt
    have hre : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a).re =
        ((2 * k + d : ℕ) : ℝ) * Real.pi * a.re + lam * a.im := by simp
    have habs : -lam * a.im ≤ |lam| * |a.im| := by
      simpa [abs_neg] using (le_abs_self (-lam * a.im)).trans_eq (abs_mul (-lam) a.im)
    linarith [h2k k]
  have hnorm_plus : ∀ᶠ k : ℕ in atTop,
      ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a‖ ≤
        C₁ * ((k : ℝ) + 1) :=
    Eventually.of_forall fun k ↦ by
      simpa [C₁, mul_right_comm] using besselArg_norm_bound (Or.inl rfl) a lam hd2 k
  have hnorm_minus : ∀ᶠ k : ℕ in atTop,
      ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a‖ ≤
        C₁ * ((k : ℝ) + 1) :=
    Eventually.of_forall fun k ↦ by
      simpa [C₁, sub_eq_add_neg, mul_right_comm] using
        besselArg_norm_bound (Or.inr rfl) a lam hd2 k
  have hs1 := summable_besselKSlit_branch_of_bounds μ hpi_re hC₁ hre_plus hnorm_plus
  have hs2 := summable_besselKSlit_branch_of_bounds μ hpi_re hC₁ hre_minus hnorm_minus
  obtain ⟨hn1, hn2⟩ := norm_branch_prefactor_pos μ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs1.add hs2)
  set Xp : ℂ := ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a
  set Xm : ℂ := ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a
  set t1 : ℂ := besselKSlit (1 / 2 - μ) Xp / Xp ^ ((1 / 2 - μ : ℝ) : ℂ)
  set t2 : ℂ := besselKSlit (1 / 2 - μ) Xm / Xm ^ ((1 / 2 - μ : ℝ) : ℂ)
  calc ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * t1 -
          Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * t2‖
      ≤ ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * t1‖ +
          ‖Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) * t2‖ :=
        norm_sub_le _ _
    _ = ‖t1‖ + ‖t2‖ := by rw [norm_mul, hn1, one_mul, norm_mul, hn2, one_mul]

/-- Absolute summability of the holomorphic two-branch Bessel series `besselSumMinusHol` for all
$\mu \in \mathbb{R}$, $\lambda \in \mathbb{R}$, and $a \in \Sigma_{\pi / 2}$. -/
theorem summable_besselSumMinusHol_term (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    Summable (fun k : ℕ ↦ ‖besselSumMinusHolTerm μ a lam k‖) := by
  refine (summable_two_branch_hol_term μ ha lam 1 le_rfl (by omega)).congr fun k ↦ ?_
  rw [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def]

/-- Absolute summability of the holomorphic two-branch Bessel series `besselSumPlusHol` for all
$\mu \in \mathbb{R}$, $\lambda \in \mathbb{R}$, and $a \in \Sigma_{\pi / 2}$. -/
theorem summable_besselSumPlusHol_term (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    Summable (fun k : ℕ ↦ ‖besselSumPlusHolTerm μ a lam k‖) := by
  refine (summable_two_branch_hol_term μ ha lam 2 (by omega) le_rfl).congr fun k ↦ ?_
  rw [besselSumPlusHolTerm_def, besselArgPlusPlus_def, besselArgPlusMinus_def]

private lemma arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  obtain ⟨_, hw_lt⟩ := Complex.mem_openSector_iff.mp (Complex.mem_openSector_pi_div_two_iff.mpr hw)
  rw [← Complex.tan_arg w, Real.arctan_tan (by linarith [neg_abs_le w.arg])
    (by linarith [le_abs_self w.arg])]

private lemma sin_delta_mul_norm_le_re_of_stokes {c₀ c lam δ : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hlam : 0 < lam) (hδ0 : 0 < δ)
    (hδ : δ < Real.arctan (c₀ / lam)) {a : ℂ}
    (ha : a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ)) :
    Real.sin δ * ‖((c : ℂ) + Complex.I * (lam : ℂ)) * a‖ ≤
      (((c : ℂ) + Complex.I * (lam : ℂ)) * a).re := by
  have hc_pos : 0 < c := hc₀.trans_le hc
  set w : ℂ := (c : ℂ) + Complex.I * (lam : ℂ)
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha_arg : |a.arg| ≤ Real.arctan (c₀ / lam) - δ := by
      rcases Complex.mem_closedSector_iff.mp ha with h0 | harg
      · exact absurd h0 ha0
      · exact harg
    have harctan_sum : Real.arctan (lam / c₀) + Real.arctan (c₀ / lam) = Real.pi / 2 := by
      have h1 := Real.arctan_inv_of_pos (div_pos hc₀ hlam); rw [inv_div] at h1; linarith
    have hw_re : 0 < w.re := by simp [w, hc_pos]
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hw_arg : |w.arg| ≤ Real.arctan (lam / c₀) := by
      rw [arg_eq_arctan_of_re_pos hw_re, abs_le]
      have harg_val : w.im / w.re = lam / c := by simp [w]
      rw [harg_val]
      have h0 : 0 ≤ Real.arctan (lam / c) := Real.arctan_nonneg.mpr (by positivity)
      have h0' : 0 ≤ Real.arctan (lam / c₀) := Real.arctan_nonneg.mpr (by positivity)
      exact ⟨by linarith, Real.arctan_mono (div_le_div_of_nonneg_left hlam.le hc₀ hc)⟩
    have hwa_arg : |(w * a).arg| ≤ Real.pi / 2 - δ := by
      have hle1 : -Real.pi < w.arg + a.arg := by
        linarith [neg_abs_le w.arg, neg_abs_le a.arg, Real.pi_pos]
      have hle2 : w.arg + a.arg ≤ Real.pi := by
        linarith [le_abs_self w.arg, le_abs_self a.arg, Real.pi_pos]
      rw [Complex.arg_mul hw0 ha0 (Set.mem_Ioc.mpr ⟨hle1, hle2⟩)]
      exact (abs_add_le _ _).trans (by linarith)
    exact Complex.sin_mul_norm_le_re_of_mem_closedSector hδ0.le
      (by linarith [Real.arctan_lt_pi_div_two (c₀ / lam)])
      (Complex.mem_closedSector_iff.mpr (Or.inr hwa_arg))

private lemma exists_rpow_mul_exp_neg_le_const (p r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x → x ^ p * Real.exp (-r * x) ≤ M := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p r hr
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨B, hB⟩ := ht 1 zero_lt_one
  set R₁ : ℝ := max 1 B
  refine ⟨max 1 (R₁ ^ max 0 p), by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt B x with hBx | hxB
  · have h1 := hB x hBx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le.trans (le_max_left _ _)
  · have h1 : x ^ p ≤ R₁ ^ max 0 p :=
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)).trans
        (Real.rpow_le_rpow (by linarith) (hxB.le.trans (le_max_right 1 B)) (le_max_left _ _))
    have h2 : Real.exp (-r * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc x ^ p * Real.exp (-r * x) ≤ R₁ ^ max 0 p * 1 := by gcongr
      _ ≤ max 1 (R₁ ^ max 0 p) := by rw [mul_one]; exact le_max_right _ _

private lemma exists_stokes_branch_exp_bound (μ : ℝ) {c₀ lam δ : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (c₀ / lam))
    {X : ℂ → ℕ → ℂ}
    (hre_lb : ∀ (k : ℕ) (a : ℂ), a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ) →
      Real.sin δ * c₀ * ((k : ℝ) + 1) * ‖a‖ ≤ (X a k).re)
    (hnorm_ub : ∀ (k : ℕ) (a : ℂ), ‖X a k‖ ≤ (2 * Real.pi + lam) * ((k : ℝ) + 1) * ‖a‖) :
    ∃ (C c R₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
      ∀ (a : ℂ), a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ) → R₀ ≤ ‖a‖ →
        Summable (fun k : ℕ ↦ ‖besselKSlit (1 / 2 - μ) (X a k) /
            (X a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖) ∧
          ∑' k : ℕ, ‖besselKSlit (1 / 2 - μ) (X a k) / (X a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
            C * Real.exp (-c * ‖a‖) := by
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0
      (by linarith [Real.arctan_lt_pi_div_two (c₀ / lam), Real.pi_pos])
  set κ : ℝ := Real.sin δ * c₀
  have hκ : 0 < κ := mul_pos hsin_pos hc₀
  set R₀ : ℝ := max 1 κ⁻¹
  set p : ℝ := max 0 (μ - 1 / 2)
  have hp0 : 0 ≤ p := le_max_left _ _
  set C₁ : ℝ := 2 * Real.pi + lam
  set B₁ : ℝ := max 1 (C₁ ^ p)
  set K₀ : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2)
  have hseries_summable : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-(k : ℝ))) := by
    simpa using summable_rpow_add_one_mul_exp_neg p 1 zero_lt_one
  set S_const : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ p * Real.exp (-(k : ℝ))
  have hS_pos : 0 < S_const :=
    hseries_summable.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  obtain ⟨M, hM, hM_bd⟩ := exists_rpow_mul_exp_neg_le_const p (κ / 4) (by positivity)
  refine ⟨K₀ * B₁ * M * S_const, κ / 4, R₀, by positivity, by positivity, by positivity, ?_⟩
  intro a ha ha_norm
  have ha1 : 1 ≤ ‖a‖ := (le_max_left 1 κ⁻¹).trans ha_norm
  have hκa : 1 ≤ κ * ‖a‖ := by
    calc 1 = κ * κ⁻¹ := (mul_inv_cancel₀ hκ.ne').symm
      _ ≤ κ * ‖a‖ := mul_le_mul_of_nonneg_left ((le_max_right 1 κ⁻¹).trans ha_norm) hκ.le
  have hterm_le : ∀ k : ℕ,
      ‖besselKSlit (1 / 2 - μ) (X a k) / (X a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
        (K₀ * B₁ * (‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖))) *
          (((k : ℝ) + 1) ^ p * Real.exp (-(k : ℝ))) := by
    intro k
    have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hX_re : 1 ≤ (X a k).re := by
      have h1 := hre_lb k a ha; dsimp [κ] at hκa ⊢; nlinarith
    have hX_norm1 : 1 ≤ ‖X a k‖ := hX_re.trans (Complex.re_le_norm _)
    have hpow : max 1 (‖X a k‖ ^ (μ - 1 / 2)) ≤ B₁ * (((k : ℝ) + 1) ^ p * ‖a‖ ^ p) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hX_norm1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
      have h2 : ‖X a k‖ ^ p ≤ (C₁ * (((k : ℝ) + 1) * ‖a‖)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith [hnorm_ub k a]) hp0
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h2
      have h2' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
        (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p * ‖a‖ ^ p)
      have h3 : 1 ≤ B₁ * (((k : ℝ) + 1) ^ p * ‖a‖ ^ p) :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hk1 hp0) (Real.one_le_rpow ha1 hp0))
      exact max_le h3 (h1.trans (h2.trans h2'))
    have hexp_le : Real.exp (-(X a k).re) ≤
        Real.exp (-(κ / 2) * ‖a‖) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := hre_lb k a ha
      have h3 : (k : ℝ) ≤ (κ * ‖a‖) * (k : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg k) hκa
      dsimp [κ] at h1 h3; linarith
    calc ‖besselKSlit (1 / 2 - μ) (X a k) / (X a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
        ≤ K₀ * max 1 (‖X a k‖ ^ (μ - 1 / 2)) * Real.exp (-(X a k).re) :=
          norm_besselKSlit_div_cpow_le μ hX_re
      _ ≤ K₀ * (B₁ * (((k : ℝ) + 1) ^ p * ‖a‖ ^ p)) *
            (Real.exp (-(κ / 2) * ‖a‖) * Real.exp (-(k : ℝ))) := by gcongr
      _ = (K₀ * B₁ * (‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖))) *
            (((k : ℝ) + 1) ^ p * Real.exp (-(k : ℝ))) := by ring
  have hsum_rhs := hseries_summable.mul_left (K₀ * B₁ * (‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖)))
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  have hexp_split : ‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖) ≤ M * Real.exp (-(κ / 4) * ‖a‖) := by
    rw [show -(κ / 2) * ‖a‖ = -(κ / 4) * ‖a‖ + -(κ / 4) * ‖a‖ by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM_bd ‖a‖ ha1) (Real.exp_nonneg _)
  calc ∑' k : ℕ, ‖besselKSlit (1 / 2 - μ) (X a k) / (X a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
      ≤ ∑' k : ℕ, (K₀ * B₁ * (‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖))) *
          (((k : ℝ) + 1) ^ p * Real.exp (-(k : ℝ))) := hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = (K₀ * B₁ * (‖a‖ ^ p * Real.exp (-(κ / 2) * ‖a‖))) * S_const := tsum_mul_left
    _ ≤ (K₀ * B₁ * (M * Real.exp (-(κ / 4) * ‖a‖))) * S_const := by gcongr
    _ = K₀ * B₁ * M * S_const * Real.exp (-(κ / 4) * ‖a‖) := by ring

private lemma stokes_branch_re_lb {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {c₀ lam δ : ℝ}
    (hc₀ : c₀ = (d : ℝ) * Real.pi) (hlam : 0 < lam) (hδ0 : 0 < δ)
    (hδ : δ < Real.arctan (c₀ / lam)) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) {a : ℂ}
    (ha : a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ)) :
    Real.sin δ * c₀ * ((k : ℝ) + 1) * ‖a‖ ≤
      (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)).re := by
  have hc₀_pos : 0 < c₀ := by rw [hc₀]; positivity
  have hc : c₀ ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi := by
    have hk1 : (d : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * k + d)
    rw [hc₀]; nlinarith [Real.pi_pos]
  have hst : Real.sin δ * ‖(((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) +
      (s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ ≤
      (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)).re := by
    rcases hs with rfl | rfl
    · have h := sin_delta_mul_norm_le_re_of_stokes hc₀_pos hc hlam hδ0 hδ ha
      have heq : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a +
          ((1 : ℝ) : ℂ) * (Complex.I * (lam : ℂ) * a) =
          (((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) + Complex.I * (lam : ℂ)) * a := by
        push_cast; ring
      rwa [heq]
    · have h := sin_delta_mul_norm_le_re_of_stokes hc₀_pos hc hlam hδ0 hδ
        (Complex.conj_mem_closedSector_iff.mpr ha)
      have hconj : starRingEnd ℂ
          ((((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) + Complex.I * (lam : ℂ)) *
            starRingEnd ℂ a) =
          ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a +
            ((-1 : ℝ) : ℂ) * (Complex.I * (lam : ℂ) * a) := by
        simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
          Complex.ofReal_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
        push_cast; ring
      rwa [← hconj, Complex.conj_re, Complex.norm_conj]
  have hnorm : ((k : ℝ) + 1) * c₀ * ‖a‖ ≤
      ‖(((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ := by
    have heq : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a +
        (s : ℂ) * (Complex.I * (lam : ℂ) * a) =
        (((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) +
          (s : ℂ) * Complex.I * (lam : ℂ)) * a := by push_cast; ring
    rw [heq, norm_mul]
    have hw_re : (((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) +
        (s : ℂ) * Complex.I * (lam : ℂ)).re = ((2 * k + d : ℕ) : ℝ) * Real.pi := by simp
    have hk2 : ((k : ℝ) + 1) * c₀ ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi := by
      have hd_1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      have hk' : ((k : ℝ) + 1) * (d : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hc₀]; nlinarith [Real.pi_pos]
    rw [← hw_re] at hk2
    exact mul_le_mul_of_nonneg_right (hk2.trans (Complex.re_le_norm _)) (norm_nonneg a)
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0
      (by linarith [Real.arctan_lt_pi_div_two (c₀ / lam), Real.pi_pos])
  nlinarith

private lemma exists_norm_besselSum_le_exp_of_bounds (μ : ℝ) {c₀ lam δ : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (c₀ / lam))
    {Xplus Xminus : ℂ → ℕ → ℂ}
    (hre_plus : ∀ (k : ℕ) (a : ℂ), a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ) →
      Real.sin δ * c₀ * ((k : ℝ) + 1) * ‖a‖ ≤ (Xplus a k).re)
    (hre_minus : ∀ (k : ℕ) (a : ℂ), a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ) →
      Real.sin δ * c₀ * ((k : ℝ) + 1) * ‖a‖ ≤ (Xminus a k).re)
    (hnorm_plus : ∀ (k : ℕ) (a : ℂ), ‖Xplus a k‖ ≤ (2 * Real.pi + lam) * ((k : ℝ) + 1) * ‖a‖)
    (hnorm_minus : ∀ (k : ℕ) (a : ℂ), ‖Xminus a k‖ ≤ (2 * Real.pi + lam) * ((k : ℝ) + 1) * ‖a‖) :
    ∃ (C c R₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
      ∀ a ∈ Complex.closedSector (Real.arctan (c₀ / lam) - δ), R₀ ≤ ‖a‖ →
        ‖(Real.Gamma (1 - μ) : ℂ) /
            ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
          a ^ ((1 - 2 * μ : ℝ) : ℂ) *
          ∑' k : ℕ,
            (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
                (besselKSlit (1 / 2 - μ) (Xplus a k) /
                  (Xplus a k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
              Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
                (besselKSlit (1 / 2 - μ) (Xminus a k) /
                  (Xminus a k) ^ ((1 / 2 - μ : ℝ) : ℂ)))‖ ≤
          C * Real.exp (-c * ‖a‖) := by
  obtain ⟨C₁, c₁, R₁, hC₁, hc₁, hR₁, hbd₁⟩ :=
    exists_stokes_branch_exp_bound μ hc₀ hlam hδ0 hδ hre_plus hnorm_plus
  obtain ⟨C₂, c₂, R₂, hC₂, hc₂, hR₂, hbd₂⟩ :=
    exists_stokes_branch_exp_bound μ hc₀ hlam hδ0 hδ hre_minus hnorm_minus
  set c_min : ℝ := min c₁ c₂
  have hc_min : 0 < c_min := lt_min hc₁ hc₂
  set R₀ : ℝ := max 1 (max R₁ R₂)
  set P₀ : ℝ := ‖(Real.Gamma (1 - μ) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ))‖
  obtain ⟨M₀, hM₀, hM₀_bd⟩ :=
    exists_rpow_mul_exp_neg_le_const (1 - 2 * μ) (c_min / 2) (by positivity)
  set M : ℝ := max 1 (P₀ * M₀)
  refine ⟨M * (C₁ + C₂), c_min / 2, R₀, by positivity, by positivity, by positivity, ?_⟩
  intro a ha ha_norm
  have ha1 : 1 ≤ ‖a‖ := (le_max_left 1 _).trans ha_norm
  obtain ⟨hsum_f1, htsum_f1⟩ :=
    hbd₁ a ha ((le_max_left R₁ R₂).trans ((le_max_right 1 _).trans ha_norm))
  obtain ⟨hsum_f2, htsum_f2⟩ :=
    hbd₂ a ha ((le_max_right R₁ R₂).trans ((le_max_right 1 _).trans ha_norm))
  obtain ⟨hn1, hn2⟩ := norm_branch_prefactor_pos μ
  set f1 : ℕ → ℝ := fun k ↦ ‖besselKSlit (1 / 2 - μ) (Xplus a k) /
    (Xplus a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
  set f2 : ℕ → ℝ := fun k ↦ ‖besselKSlit (1 / 2 - μ) (Xminus a k) /
    (Xminus a k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
  set term : ℕ → ℂ := fun k ↦
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (Xplus a k) / (Xplus a k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (Xminus a k) / (Xminus a k) ^ ((1 / 2 - μ : ℝ) : ℂ))
  have hterm_le : ∀ k : ℕ, ‖term k‖ ≤ f1 k + f2 k := fun k ↦ by
    calc ‖term k‖
        ≤ ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ) (Xplus a k) / (Xplus a k) ^ ((1 / 2 - μ : ℝ) : ℂ))‖ +
            ‖Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ) (Xminus a k) / (Xminus a k) ^ ((1 / 2 - μ : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = f1 k + f2 k := by rw [norm_mul, hn1, one_mul, norm_mul, hn2, one_mul]
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum_f1.add hsum_f2)
  have hsum_bd : ‖∑' k : ℕ, term k‖ ≤ (C₁ + C₂) * Real.exp (-c_min * ‖a‖) := by
    calc ‖∑' k : ℕ, term k‖
        ≤ ∑' k : ℕ, ‖term k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (f1 k + f2 k) := hsum_norm.tsum_le_tsum hterm_le (hsum_f1.add hsum_f2)
      _ = (∑' k : ℕ, f1 k) + (∑' k : ℕ, f2 k) := hsum_f1.tsum_add hsum_f2
      _ ≤ C₁ * Real.exp (-c₁ * ‖a‖) + C₂ * Real.exp (-c₂ * ‖a‖) := add_le_add htsum_f1 htsum_f2
      _ ≤ C₁ * Real.exp (-c_min * ‖a‖) + C₂ * Real.exp (-c_min * ‖a‖) := by
          gcongr
          · exact min_le_left c₁ c₂
          · exact min_le_right c₁ c₂
      _ = (C₁ + C₂) * Real.exp (-c_min * ‖a‖) := by ring
  have hM_pref : P₀ * ‖a‖ ^ (1 - 2 * μ) * Real.exp (-(c_min / 2) * ‖a‖) ≤ M := by
    calc P₀ * ‖a‖ ^ (1 - 2 * μ) * Real.exp (-(c_min / 2) * ‖a‖)
        = P₀ * (‖a‖ ^ (1 - 2 * μ) * Real.exp (-(c_min / 2) * ‖a‖)) := by ring
      _ ≤ P₀ * M₀ := mul_le_mul_of_nonneg_left (hM₀_bd ‖a‖ ha1) (norm_nonneg _)
      _ ≤ M := le_max_right _ _
  rw [norm_mul, norm_mul, Complex.norm_cpow_real]
  calc P₀ * ‖a‖ ^ (1 - 2 * μ) * ‖∑' k : ℕ, term k‖
      ≤ P₀ * ‖a‖ ^ (1 - 2 * μ) * ((C₁ + C₂) * Real.exp (-c_min * ‖a‖)) := by gcongr
    _ = (P₀ * ‖a‖ ^ (1 - 2 * μ) * Real.exp (-(c_min / 2) * ‖a‖)) *
          ((C₁ + C₂) * Real.exp (-(c_min / 2) * ‖a‖)) := by
        rw [show -c_min * ‖a‖ = -(c_min / 2) * ‖a‖ + -(c_min / 2) * ‖a‖ by ring, Real.exp_add]
        ring
    _ ≤ M * ((C₁ + C₂) * Real.exp (-(c_min / 2) * ‖a‖)) := by gcongr
    _ = M * (C₁ + C₂) * Real.exp (-(c_min / 2) * ‖a‖) := by ring

/-- Exponential decay of `besselSumMinusHol μ a lam` as $\|a\| \to \infty$ on any Stokes
subsector $\overline{\Sigma}_{\arctan(\pi / \lambda) - \delta}$ ($0 < \lambda$,
$0 < \delta < \arctan(\pi / \lambda)$). -/
theorem exists_norm_besselSumMinusHol_le_exp (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (Real.pi / lam)) :
    ∃ (C c R₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
      ∀ a ∈ Complex.closedSector (Real.arctan (Real.pi / lam) - δ), R₀ ≤ ‖a‖ →
        ‖besselSumMinusHol μ a lam‖ ≤ C * Real.exp (-c * ‖a‖) := by
  simpa only [besselSumMinusHol_def, besselSumMinusHolTerm_def] using
    exists_norm_besselSum_le_exp_of_bounds μ Real.pi_pos hlam hδ0 hδ
      (fun k a ha ↦ by
        have h := stokes_branch_re_lb le_rfl (by omega)
          (by simp : Real.pi = ((1 : ℕ) : ℝ) * Real.pi) hlam hδ0 hδ (Or.inl rfl) k ha
        convert h using 2; rw [besselArgMinusPlus_def]; simp)
      (fun k a ha ↦ by
        have h := stokes_branch_re_lb le_rfl (by omega)
          (by simp : Real.pi = ((1 : ℕ) : ℝ) * Real.pi) hlam hδ0 hδ (Or.inr rfl) k ha
        convert h using 2; rw [besselArgMinusMinus_def]; push_cast; ring)
      (fun k a ↦ by
        simpa [besselArgMinusPlus_def, abs_of_pos hlam] using
          besselArg_norm_bound (Or.inl rfl) a lam (d := 1) (by omega) k)
      (fun k a ↦ by
        simpa [besselArgMinusMinus_def, sub_eq_add_neg, abs_of_pos hlam] using
          besselArg_norm_bound (Or.inr rfl) a lam (d := 1) (by omega) k)

/-- Exponential decay of `besselSumPlusHol μ a lam` as $\|a\| \to \infty$ on any Stokes
subsector $\overline{\Sigma}_{\arctan(2\pi / \lambda) - \delta}$ ($0 < \lambda$,
$0 < \delta < \arctan(2\pi / \lambda)$). -/
theorem exists_norm_besselSumPlusHol_le_exp (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (2 * Real.pi / lam)) :
    ∃ (C c R₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
      ∀ a ∈ Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ), R₀ ≤ ‖a‖ →
        ‖besselSumPlusHol μ a lam‖ ≤ C * Real.exp (-c * ‖a‖) := by
  simpa only [besselSumPlusHol_def, besselSumPlusHolTerm_def] using
    exists_norm_besselSum_le_exp_of_bounds μ (by positivity) hlam hδ0 hδ
      (fun k a ha ↦ by
        have h := stokes_branch_re_lb (by omega) le_rfl
          (by norm_num : 2 * Real.pi = ((2 : ℕ) : ℝ) * Real.pi) hlam hδ0 hδ (Or.inl rfl) k ha
        convert h using 2; rw [besselArgPlusPlus_def]; simp)
      (fun k a ha ↦ by
        have h := stokes_branch_re_lb (by omega) le_rfl
          (by norm_num : 2 * Real.pi = ((2 : ℕ) : ℝ) * Real.pi) hlam hδ0 hδ (Or.inr rfl) k ha
        convert h using 2; rw [besselArgPlusMinus_def]; push_cast; ring)
      (fun k a ↦ by
        simpa [besselArgPlusPlus_def, abs_of_pos hlam] using
          besselArg_norm_bound (Or.inl rfl) a lam (d := 2) le_rfl k)
      (fun k a ↦ by
        simpa [besselArgPlusMinus_def, sub_eq_add_neg, abs_of_pos hlam] using
          besselArg_norm_bound (Or.inr rfl) a lam (d := 2) le_rfl k)

private lemma tendsto_nhds_zero_of_exp_bound {S : Set ℂ} {f : ℂ → ℂ}
    (hbd : ∃ (C c R₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
      ∀ a ∈ S, R₀ ≤ ‖a‖ → ‖f a‖ ≤ C * Real.exp (-c * ‖a‖)) :
    Tendsto f (Filter.comap norm atTop ⊓ 𝓟 S) (𝓝 0) := by
  obtain ⟨C, c, R₀, _, hc, _, hle⟩ := hbd
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun a ↦ C * Real.exp (-c * ‖a‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [mem_inf_of_left (mem_comap.mpr ⟨Ici R₀, mem_atTop R₀, fun _ h ↦ h⟩),
      mem_inf_of_right (mem_principal_self _)] with a haR haS
    exact hle a haS haR
  · have hexp : Tendsto (fun r : ℝ ↦ C * Real.exp (-c * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) tendsto_id)).const_mul C
    exact hexp.comp (tendsto_comap.mono_left inf_le_left)

/-- Vanishing of `besselSumMinusHol μ a lam` as $\|a\| \to \infty$ along any Stokes subsector
$\overline{\Sigma}_{\arctan(\pi / \lambda) - \delta}$. -/
theorem tendsto_besselSumMinusHol_nhds_zero (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (Real.pi / lam)) :
    Tendsto (fun a : ℂ ↦ besselSumMinusHol μ a lam)
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (Real.pi / lam) - δ)))
      (𝓝 0) :=
  tendsto_nhds_zero_of_exp_bound (exists_norm_besselSumMinusHol_le_exp μ hlam hδ0 hδ)

/-- Vanishing of `besselSumPlusHol μ a lam` as $\|a\| \to \infty$ along any Stokes subsector
$\overline{\Sigma}_{\arctan(2\pi / \lambda) - \delta}$. -/
theorem tendsto_besselSumPlusHol_nhds_zero (μ : ℝ) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ < Real.arctan (2 * Real.pi / lam)) :
    Tendsto (fun a : ℂ ↦ besselSumPlusHol μ a lam)
      (Filter.comap norm atTop ⊓ 𝓟 (Complex.closedSector (Real.arctan (2 * Real.pi / lam) - δ)))
      (𝓝 0) :=
  tendsto_nhds_zero_of_exp_bound (exists_norm_besselSumPlusHol_le_exp μ hlam hδ0 hδ)

/-! #### $\lambda = 0$ Reductions (`` and Section 4) -/

private lemma I_mul_exp_neg_sub_I_mul_exp (μ : ℝ) :
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) =
      2 * (Real.sin (Real.pi * μ) : ℂ) := by
  have hsin : Complex.sin ((Real.pi : ℂ) * (μ : ℂ)) =
      (Complex.exp (-((Real.pi : ℂ) * (μ : ℂ)) * Complex.I) -
        Complex.exp ((Real.pi : ℂ) * (μ : ℂ) * Complex.I)) * Complex.I / 2 := rfl
  rw [Complex.ofReal_sin, Complex.ofReal_mul, hsin,
    show -Complex.I * (Real.pi : ℂ) * (μ : ℂ) = -((Real.pi : ℂ) * (μ : ℂ)) * Complex.I by ring,
    show Complex.I * (Real.pi : ℂ) * (μ : ℂ) = (Real.pi : ℂ) * (μ : ℂ) * Complex.I by ring]
  ring

private lemma olvers_prefactor_eq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {a : ℂ} :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ) * (2 * (Real.sin (Real.pi * μ) : ℂ)) =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * μ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hμ0) (by nlinarith [Real.pi_pos])
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
  have href := Real.Gamma_mul_Gamma_one_sub μ
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h2pow : (2 : ℝ) ^ (3 / 2 - μ) = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ := by
    rw [show (3 / 2 - μ : ℝ) = 1 + (1 / 2 - μ) by ring, Real.rpow_add two_pos, Real.rpow_one,
      show 1 / 2 - μ = -(μ - 1 / 2) by ring, Real.rpow_neg zero_le_two]
  have hreal : Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
      (2 * Real.sin (Real.pi * μ)) =
      (2 : ℝ) ^ (3 / 2 - μ) * Real.sqrt Real.pi / Real.Gamma μ := by
    have hG1 : Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) = Real.pi / Real.Gamma μ := by
      rw [eq_div_iff hGμ]
      calc Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) * Real.Gamma μ
          = (Real.Gamma μ * Real.Gamma (1 - μ)) * Real.sin (Real.pi * μ) := by ring
        _ = Real.pi := by rw [href, div_mul_cancel₀ _ hsin_pos.ne']
    rw [h2pow]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2mu_ne : (2 : ℝ) ^ (μ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    calc Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
          (2 * Real.sin (Real.pi * μ))
        = (Real.Gamma (1 - μ) * Real.sin (Real.pi * μ)) * 2 /
            (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by ring
      _ = (Real.pi / Real.Gamma μ) * 2 / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by
          rw [hG1]
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi / Real.Gamma μ) * 2 /
            (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by rw [hpi_sq]
      _ = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ * Real.sqrt Real.pi / Real.Gamma μ := by
          field_simp [hGμ, hsqrt_ne, h2mu_ne]
  have hc := congrArg Complex.ofReal hreal
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
    ← Complex.ofReal_cpow zero_le_two]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hc
  rw [show ((1 - 2 * μ : ℝ) : ℂ) = -((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg]
  calc (Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (((2 : ℝ) ^ (μ - 1 / 2) : ℝ) : ℂ)) *
          (a ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ * (2 * (Real.sin (Real.pi * μ) : ℂ))
      = ((Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (((2 : ℝ) ^ (μ - 1 / 2) : ℝ) : ℂ)) *
          (2 * (Real.sin (Real.pi * μ) : ℂ))) * (a ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ := by ring
    _ = (((2 : ℝ) ^ (3 / 2 - μ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (Real.Gamma μ : ℂ) *
          (a ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹ := by rw [hc]
    _ = (((2 : ℝ) ^ (3 / 2 - μ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by ring

private lemma re_natCast_mul_pi_mul_eq (m : ℕ) (a : ℂ) :
    ((m : ℂ) * (Real.pi : ℂ) * a).re = (m : ℝ) * Real.pi * a.re := by
  rw [show (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]

private lemma summable_olversBessel_aux (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    Summable (fun k : ℕ ↦
      Complex.besselK (1 / 2 - μ) (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hpi_re : 0 < Real.pi * a.re := mul_pos Real.pi_pos ha_re
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at ha_re
  have hre : ∀ᶠ k : ℕ in atTop,
      Real.pi * a.re * (k : ℝ) ≤ (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a).re := by
    filter_upwards with k
    rw [re_natCast_mul_pi_mul_eq]
    have hk1 : (k : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + d)
    nlinarith [Real.pi_pos]
  have hnorm : ∀ᶠ k : ℕ in atTop,
      ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a‖ ≤ (2 * Real.pi * ‖a‖) * ((k : ℝ) + 1) := by
    filter_upwards with k
    rw [norm_natCast_mul_pi_mul_eq]
    have hk1 : ((2 * k + d : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      push_cast; linarith
    calc ((2 * k + d : ℕ) : ℝ) * Real.pi * ‖a‖
        ≤ (2 * ((k : ℝ) + 1)) * Real.pi * ‖a‖ := by gcongr
      _ = (2 * Real.pi * ‖a‖) * ((k : ℝ) + 1) := by ring
  have hs := summable_besselKSlit_branch_of_bounds μ hpi_re (by positivity) hre hnorm
  refine Summable.of_norm (hs.congr fun k ↦ ?_)
  have hpos : 0 < (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a).re := by
    rw [re_natCast_mul_pi_mul_eq]
    have hd_r : (0 : ℝ) < ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + d)
    positivity
  rw [besselKSlit_eq_besselK (1 / 2 - μ) hpos]

/-- Summability of Olver's $\lambda = 0$ Bessel series for $S_\mu^-(a; 0)$ on
$a \in \Sigma_{\pi / 2}$ for all $\mu \in \mathbb{R}$. -/
theorem summable_olversBesselMinus_term (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (fun k : ℕ ↦
      Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
        (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) :=
  summable_olversBessel_aux μ ha 1 le_rfl (by omega)

/-- Summability of the $\lambda = 0$ Bessel series for $S_\mu^+(a; 0)$ on
$a \in \Sigma_{\pi / 2}$ for all $\mu \in \mathbb{R}$. -/
theorem summable_olversBesselPlus_term (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (fun k : ℕ ↦
      Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
        (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) :=
  summable_olversBessel_aux μ ha 2 (by omega) le_rfl

private lemma besselSumHol_zero_right_aux {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (d : ℕ) (hd : 1 ≤ d)
    {term : ℕ → ℂ}
    (hterm : ∀ k : ℕ, term k =
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        (besselKSlit (1 / 2 - μ) (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ))) :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ) * ∑' k : ℕ, term k =
      ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hfun : term = fun k : ℕ ↦
      (2 * (Real.sin (Real.pi * μ) : ℂ)) *
        (Complex.besselK (1 / 2 - μ) (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
    ext k
    have hpos : 0 < (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a).re := by
      rw [re_natCast_mul_pi_mul_eq]
      have hd_r : (0 : ℝ) < ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + d)
      positivity
    rw [hterm k, besselKSlit_eq_besselK (1 / 2 - μ) hpos, ← sub_mul, I_mul_exp_neg_sub_I_mul_exp]
  rw [hfun, tsum_mul_left, ← mul_assoc, olvers_prefactor_eq hμ0 hμ1 (a := a)]

/-- $\lambda = 0$ reduction of `besselSumMinusHol` to Olver's modified Bessel series (``)
for $0 < \mu < 1$ and $a \in \Sigma_{\pi / 2}$. -/
theorem besselSumMinusHol_zero_right {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    besselSumMinusHol μ a 0 =
      ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  rw [besselSumMinusHol_def]
  exact besselSumHol_zero_right_aux hμ0 hμ1 ha 1 le_rfl fun k ↦ by
    simp [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def]

/-- $\lambda = 0$ reduction of `besselSumPlusHol` to the even-multiple modified Bessel series
(Section 4, line 480) for $0 < \mu < 1$ and $a \in \Sigma_{\pi / 2}$. -/
theorem besselSumPlusHol_zero_right {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    besselSumPlusHol μ a 0 =
      ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  rw [besselSumPlusHol_def]
  exact besselSumHol_zero_right_aux hμ0 hμ1 ha 2 (by omega) fun k ↦ by
    simp [besselSumPlusHolTerm_def, besselArgPlusPlus_def, besselArgPlusMinus_def]

end Papers.arxiv_2111_09623

end
