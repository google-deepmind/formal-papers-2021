module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.KomarMass4D

import Mathlib.Topology.Order.IntermediateValue

/-!
# 4D Two-Body Unbalance, Three-Body Balancing, and Headline Theorem 1

Complete formalization of Sections 4.1–4.2 and Theorem 1 (``) of Khuri–Weinstein–
Yamada:
1. Any two-body superposition of signed-mass 4D Schwarzschild black holes exhibits a nonzero conical
   singularity and strut force $F$ along the separating axis rod, satisfying the exact formula
   (``, `\eqref{forceformula4}`) with $F > 0$ for equal signs, $F < 0$ for opposite
   signs, Newtonian $\ell^{-2}$ decay as $\ell \to \infty$, and non-singular limit $F \to -1/4$
   as $\ell \to 0^+$ when $m_1 m_2 < 0$.
2. Symmetric three-body configurations $(+, -, +)$ with $m_{\mathrm{ADM}} > 0$ and $(-, +, -)$ with
   $m_{\mathrm{ADM}} < 0$ admit balanced static vacuum solutions ($b_1 = b_2 = b_3 = b_4 = 0$) via
   the Intermediate Value Theorem.
3. Bundling of the general $N$-body existence/Komar-mass results with Parts (i) and (ii) into
   `thm_fourDim_signedMass_balancing`.

## Main declarations

- **Two-body configuration & Proposition ``**: `twoBodyRods4D`,
  `hasAxisOrder4D_twoBodyRods4D`, `twoBodyRods4D_north_defect`, `twoBodyRods4D_south_defect`,
  `twoBodyRods4D_middle_defect`, `twoBodyRods4D_middle_defect_ne_zero`, `wp4AxisForce_twoBody`,
  `wp4AxisForce_twoBody_pos`, `wp4AxisForce_twoBody_neg`, `wp4AxisForce_twoBody_ne_zero`,
  `hasAxisOrder4D_twoBody_defect_and_force`, `tendsto_sq_mul_wp4AxisForce_twoBody_atTop`,
  `tendsto_wp4AxisForce_twoBody_nhdsWithin_zero`.
- **Three-body balanced configurations**: `threeBodySymmRods4D`,
  `hasAxisOrder4D_threeBodySymmRods4D`, `wp4SuperpositionMass_threeBodySymmRods4D`,
  `threeBodySymmRods4D_north_defect`, `threeBodySymmRods4D_south_defect`,
  `threeBodySymmRods4D_defect_eq_log`, `exists_balanced_threeBody_posADM_4D`,
  `exists_balanced_threeBody_negADM_4D`.
- **Headline Theorem 1**: `thm_fourDim_signedMass_balancing`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 4.1 (``, ``), Proposition `` (``),
  and Newtonian / $\ell \to 0^+$ asymptotic remarks (lines 599–622): `twoBodyRods4D`,
  `twoBodyRods4D_middle_defect`, `wp4AxisForce_twoBody`,
  `hasAxisOrder4D_twoBody_defect_and_force`, `tendsto_sq_mul_wp4AxisForce_twoBody_atTop`,
  `tendsto_wp4AxisForce_twoBody_nhdsWithin_zero`.
- Section 4.2 (``, lines 686–716): `threeBodySymmRods4D`,
  `threeBodySymmRods4D_defect_eq_log`, `exists_balanced_threeBody_posADM_4D`,
  `exists_balanced_threeBody_negADM_4D`.
- Section 1, Theorem 1 (``, lines 164–171): `thm_fourDim_signedMass_balancing`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Two Signed Masses Are Unbalanced -/

section TwoBodyUnbalance4D

/-- Canonical north-to-south ordered rod pair `(rods 0, rods 1)` for two signed masses
$m_1, m_2 \neq 0$ separated by an axis rod of Euclidean length $\ell > 0$, with poles
$s_2 = -|m_2|$, $n_2 = |m_2|$, $s_1 = \ell + |m_2|$, $n_1 = \ell + |m_2| + 2|m_1|$. -/
noncomputable def twoBodyRods4D (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Fin 2 → SignedMassRod4D
  | 0 =>
    { south := ℓ + |m₂|
      north := ℓ + |m₂| + 2 * |m₁|
      mass := m₁
      mass_ne_zero := hm₁
      length_eq := by ring }
  | 1 =>
    { south := -|m₂|
      north := |m₂|
      mass := m₂
      mass_ne_zero := hm₂
      length_eq := by ring }

theorem twoBodyRods4D_zero (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 0 =
      ⟨ℓ + |m₂|, ℓ + |m₂| + 2 * |m₁|, m₁, hm₁, by ring⟩ := by rfl

theorem twoBodyRods4D_one (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 1 = ⟨-|m₂|, |m₂|, m₂, hm₂, by ring⟩ := by rfl

/-- When $\ell > 0$, `twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂` satisfies strict north-to-south axis ordering
`HasAxisOrder4D`. -/
theorem hasAxisOrder4D_twoBodyRods4D {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ) :
    HasAxisOrder4D (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂) := by
  rw [hasAxisOrder4D_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  change (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north < (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
  rw [twoBodyRods4D_zero, twoBodyRods4D_one]
  dsimp only; linarith

/-- Vanishing logarithmic angle defect ($b_1 = 0$) on the semi-infinite north axis rod
$z > \ell + |m_2| + 2|m_1|$ of `twoBodyRods4D`. -/
theorem twoBodyRods4D_north_defect {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (_hℓ : 0 < ℓ)
    {z : ℝ} (hz : ℓ + |m₂| + 2 * |m₁| < z) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂))
      (wp4SuperpositionAlpha (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂)) z 0 := by
  refine hasWp4LogAngleDefectAt_wp4Superposition_north _ fun k ↦ ?_
  fin_cases k
  · change (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 0).north < z
    rw [twoBodyRods4D_zero]; exact hz
  · change (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north < z
    rw [twoBodyRods4D_one]; dsimp only
    linarith [abs_nonneg m₁, abs_nonneg m₂]

/-- Vanishing logarithmic angle defect ($b_3 = 0$) on the semi-infinite south axis rod
$z < -|m_2|$ of `twoBodyRods4D`. -/
theorem twoBodyRods4D_south_defect {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (_hℓ : 0 < ℓ)
    {z : ℝ} (hz : z < -|m₂|) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂))
      (wp4SuperpositionAlpha (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂)) z 0 := by
  refine hasWp4LogAngleDefectAt_wp4Superposition_south _ fun k ↦ ?_
  fin_cases k
  · change z < (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
    rw [twoBodyRods4D_zero]; dsimp only; linarith [abs_nonneg m₂]
  · change z < (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 1).south
    rw [twoBodyRods4D_one]; exact hz

/-- Exact logarithmic angle defect $b_2$ along the separating axis rod $\Gamma_2 = (|m_2|,
\ell + |m_2|)$ of a two-body signed-mass superposition:
$$b_2 = \mathrm{sign}(m_1 m_2)\log\left[\frac{\ell(\ell + 2|m_1| + 2|m_2|)}
{(\ell + 2|m_1|)(\ell + 2|m_2|)}\right].$$ -/
theorem twoBodyRods4D_middle_defect {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (_hℓ : 0 < ℓ)
    {z : ℝ} (hz1 : |m₂| < z) (hz2 : z < ℓ + |m₂|) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂))
      (wp4SuperpositionAlpha (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂)) z
      (realSign (m₁ * m₂) *
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) := by
  have hdef := hasWp4LogAngleDefectAt_wp4Superposition (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂)
    (z := z) fun k ↦ by
      fin_cases k
      · left; change z < (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
        rw [twoBodyRods4D_zero]; exact hz2
      · right; change (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north < z
        rw [twoBodyRods4D_one]; exact hz1
  have hval : wp4SuperpositionDefectAt (twoBodyRods4D m₁ m₂ ℓ hm₁ hm₂) z =
      realSign (m₁ * m₂) *
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) := by
    rw [wp4SuperpositionDefectAt_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [twoBodyRods4D_zero, twoBodyRods4D_one]
    have h0n : ¬ℓ + |m₂| + 2 * |m₁| < z := by linarith [abs_nonneg m₁]
    have h1s : ¬z < -|m₂| := by linarith [abs_nonneg m₂]
    simp only [h0n, h1s, false_and, and_false, hz1, hz2, and_self, ↓reduceIte, add_zero,
      zero_add, wp4RodPairLog_def]
    have hsign : realSign m₂ * realSign m₁ = realSign (m₁ * m₂) := by
      rcases hm₁.lt_or_gt with h1 | h1 <;> rcases hm₂.lt_or_gt with h2 | h2
      · simp [realSign_of_neg h1, realSign_of_neg h2, realSign_of_pos (mul_pos_of_neg_of_neg h1 h2)]
      · simp [realSign_of_neg h1, realSign_of_pos h2, realSign_of_neg (mul_neg_of_neg_of_pos h1 h2)]
      · simp [realSign_of_pos h1, realSign_of_neg h2, realSign_of_neg (mul_neg_of_pos_of_neg h1 h2)]
      · simp [realSign_of_pos h1, realSign_of_pos h2, realSign_of_pos (mul_pos h1 h2)]
    have hquot : (((ℓ + |m₂|) - (-|m₂|)) * ((ℓ + |m₂| + 2 * |m₁|) - |m₂|)) /
        (((ℓ + |m₂| + 2 * |m₁|) - (-|m₂|)) * ((ℓ + |m₂|) - |m₂|)) =
        ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)) / (ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) := by
      ring
    rw [hquot, hsign,
      show -(realSign (m₁ * m₂) * Real.log (((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)) /
        (ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)))) =
        realSign (m₁ * m₂) * (-Real.log (((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)) /
          (ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)))) by ring,
      ← Real.log_inv, inv_div]
  rwa [hval] at hdef

private theorem twoBodyRods4D_log_neg {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ) :
    Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) < 0 := by
  have hm1 : 0 < |m₁| := abs_pos.mpr hm₁
  have hm2 : 0 < |m₂| := abs_pos.mpr hm₂
  have ha : 0 < ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|) := by positivity
  have hb : 0 < (ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|) := by positivity
  have hlt : ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|) < (ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|) := by nlinarith
  exact Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hlt)

/-- Nonvanishing of the separating-axis logarithmic angle defect $b_2 \neq 0$ for any two nonzero
masses $m_1, m_2 \neq 0$ and separation length $\ell > 0$. -/
theorem twoBodyRods4D_middle_defect_ne_zero {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hℓ : 0 < ℓ) :
    realSign (m₁ * m₂) *
      Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) ≠ 0 := by
  have hlog : Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) /
      ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) ≠ 0 := (twoBodyRods4D_log_neg hm₁ hm₂ hℓ).ne
  have hs : realSign (m₁ * m₂) ≠ 0 := by
    rcases (mul_ne_zero hm₁ hm₂).lt_or_gt with h | h
    · rw [realSign_of_neg h]; norm_num
    · rw [realSign_of_pos h]; norm_num
  exact mul_ne_zero hs hlog

/-- Explicit two-body axis strut force formula: for $b_2 = \mathrm{sign}(m_1 m_2) \log[\ell(\ell +
2|m_1| + 2|m_2|) / ((\ell + 2|m_1|)(\ell + 2|m_2|))]$,
$$F = \frac{1}{4}(e^{-b_2} - 1) = \begin{cases}
\frac{|m_1 m_2|}{\ell(\ell + 2|m_1| + 2|m_2|)} & \text{if } m_1 m_2 > 0,\\
-\frac{|m_1 m_2|}{(\ell + 2|m_1|)(\ell + 2|m_2|)} & \text{if } m_1 m_2 < 0.
\end{cases}$$ -/
theorem wp4AxisForce_twoBody {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ) :
    wp4AxisForce (realSign (m₁ * m₂) *
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) =
      if 0 < m₁ * m₂ then
        |m₁ * m₂| / (ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|))
      else
        -(|m₁ * m₂| / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) := by
  have ha : 0 < ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|) := by positivity [abs_nonneg m₁, abs_nonneg m₂]
  have hb : 0 < (ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|) := by positivity [abs_nonneg m₁, abs_nonneg m₂]
  rw [wp4AxisForce_def]
  rcases (mul_ne_zero hm₁ hm₂).lt_or_gt with hneg | hpos
  · rw [realSign_of_neg hneg, ite_eq_right_iff.mpr (fun h ↦ absurd hneg (not_lt.mpr h.le))]
    rw [show -((-1 : ℝ) * Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) /
        ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) =
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))) by ring,
      Real.exp_log (div_pos ha hb), abs_mul]
    field_simp [hb.ne']
    ring
  · rw [realSign_of_pos hpos, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    rw [one_mul, Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div, abs_mul]
    field_simp [ha.ne']
    ring

/-- Repulsive (positive) strut force on the separating axis rod between two masses of the same
sign ($m_1 m_2 > 0$). -/
theorem wp4AxisForce_twoBody_pos {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ)
    (hs : 0 < m₁ * m₂) :
    0 < wp4AxisForce (realSign (m₁ * m₂) *
      Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) := by
  rw [wp4AxisForce_twoBody hm₁ hm₂ hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
  exact div_pos (abs_pos.mpr (mul_ne_zero hm₁ hm₂)) (by positivity [abs_nonneg m₁, abs_nonneg m₂])

/-- Attractive (negative) strut force on the separating axis rod between two masses of opposite
signs ($m_1 m_2 < 0$). -/
theorem wp4AxisForce_twoBody_neg {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ)
    (hs : m₁ * m₂ < 0) :
    wp4AxisForce (realSign (m₁ * m₂) *
      Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) < 0 := by
  rw [wp4AxisForce_twoBody hm₁ hm₂ hℓ, ite_eq_right_iff.mpr (fun h ↦ absurd hs (not_lt.mpr h.le))]
  rw [neg_lt_zero]
  exact div_pos (abs_pos.mpr (mul_ne_zero hm₁ hm₂)) (by positivity [abs_nonneg m₁, abs_nonneg m₂])

/-- Nonvanishing of the two-body axis strut force for all $m_1, m_2 \neq 0$ and $\ell > 0$. -/
theorem wp4AxisForce_twoBody_ne_zero {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hℓ : 0 < ℓ) :
    wp4AxisForce (realSign (m₁ * m₂) *
      Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) ≠ 0 :=
  wp4AxisForce_eq_zero_iff.not.mpr (twoBodyRods4D_middle_defect_ne_zero hm₁ hm₂ hℓ)

/-- Translation-general two-body defect and force theorem: for any strictly north-to-south ordered
pair `rods : Fin 2 → SignedMassRod4D` (`HasAxisOrder4D rods`) with masses $m_1, m_2 \neq 0$ and
axis separation $\ell = s_0 - n_1 > 0$, the separating axis rod $(n_1, s_0)$ carries the nonzero
logarithmic angle defect
$$b_2 = \mathrm{sign}(m_1 m_2)\log\left[\frac{\ell(\ell + 2|m_1| + 2|m_2|)}
{(\ell + 2|m_1|)(\ell + 2|m_2|)}\right] \neq 0,$$
and strut force $F = \frac{1}{4}(e^{-b_2} - 1) \neq 0$ matching `\eqref{forceformula4}`, with
$F > 0$ when $m_1 m_2 > 0$ and $F < 0$ when $m_1 m_2 < 0$. -/
theorem hasAxisOrder4D_twoBody_defect_and_force (rods : Fin 2 → SignedMassRod4D)
    (hord : HasAxisOrder4D rods) :
    let ℓ := (rods 0).south - (rods 1).north
    let m₁ := (rods 0).mass
    let m₂ := (rods 1).mass
    let b₂ := realSign (m₁ * m₂) *
      Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))
    b₂ ≠ 0 ∧
      (∀ z ∈ Ioo (rods 1).north (rods 0).south,
        HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z b₂) ∧
      wp4AxisForce b₂ =
        (if 0 < m₁ * m₂ then
          |m₁ * m₂| / (ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|))
        else
          -(|m₁ * m₂| / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))) ∧
      wp4AxisForce b₂ ≠ 0 ∧
      (0 < m₁ * m₂ → 0 < wp4AxisForce b₂) ∧
      (m₁ * m₂ < 0 → wp4AxisForce b₂ < 0) := by
  dsimp only
  have hm₁ : (rods 0).mass ≠ 0 := (rods 0).mass_ne_zero
  have hm₂ : (rods 1).mass ≠ 0 := (rods 1).mass_ne_zero
  have hℓ : 0 < (rods 0).south - (rods 1).north :=
    sub_pos.mpr ((hasAxisOrder4D_def rods).mp hord 0 1 (by decide))
  refine ⟨twoBodyRods4D_middle_defect_ne_zero hm₁ hm₂ hℓ, ?_,
    wp4AxisForce_twoBody hm₁ hm₂ hℓ, wp4AxisForce_twoBody_ne_zero hm₁ hm₂ hℓ,
    wp4AxisForce_twoBody_pos hm₁ hm₂ hℓ, wp4AxisForce_twoBody_neg hm₁ hm₂ hℓ⟩
  intro z hz
  have hdef := hasWp4LogAngleDefectAt_wp4Superposition rods (z := z) fun k ↦ by
    fin_cases k
    · exact Or.inl hz.2
    · exact Or.inr hz.1
  have hval : wp4SuperpositionDefectAt rods z =
      realSign ((rods 0).mass * (rods 1).mass) *
        Real.log ((((rods 0).south - (rods 1).north) *
          (((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass| + 2 * |(rods 1).mass|)) /
          ((((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass|) *
            (((rods 0).south - (rods 1).north) + 2 * |(rods 1).mass|))) := by
    rw [wp4SuperpositionDefectAt_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0n : ¬(rods 0).north < z := not_lt.mpr (hz.2.le.trans (rods 0).south_lt_north.le)
    have h1s : ¬z < (rods 1).south := not_lt.mpr ((rods 1).south_lt_north.le.trans hz.1.le)
    simp only [h0n, h1s, false_and, and_false, hz.1, hz.2, and_self, ↓reduceIte, add_zero,
      zero_add, wp4RodPairLog_def]
    have hsign : realSign (rods 1).mass * realSign (rods 0).mass =
        realSign ((rods 0).mass * (rods 1).mass) := by
      rcases hm₁.lt_or_gt with h1 | h1 <;> rcases hm₂.lt_or_gt with h2 | h2
      · simp [realSign_of_neg h1, realSign_of_neg h2,
          realSign_of_pos (mul_pos_of_neg_of_neg h1 h2)]
      · simp [realSign_of_neg h1, realSign_of_pos h2,
          realSign_of_neg (mul_neg_of_neg_of_pos h1 h2)]
      · simp [realSign_of_pos h1, realSign_of_neg h2,
          realSign_of_neg (mul_neg_of_pos_of_neg h1 h2)]
      · simp [realSign_of_pos h1, realSign_of_pos h2, realSign_of_pos (mul_pos h1 h2)]
    have hl0 : (rods 0).north = (rods 0).south + 2 * |(rods 0).mass| := by
      linarith [(rods 0).length_eq]
    have hl1 : (rods 1).south = (rods 1).north - 2 * |(rods 1).mass| := by
      linarith [(rods 1).length_eq]
    have hquot : (((rods 0).south - (rods 1).south) * ((rods 0).north - (rods 1).north)) /
        (((rods 0).north - (rods 1).south) * ((rods 0).south - (rods 1).north)) =
        ((((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass|) *
          (((rods 0).south - (rods 1).north) + 2 * |(rods 1).mass|)) /
          (((rods 0).south - (rods 1).north) *
            (((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass| +
              2 * |(rods 1).mass|)) := by
      rw [hl0, hl1]; ring
    rw [hquot, hsign,
      show -(realSign ((rods 0).mass * (rods 1).mass) *
          Real.log (((((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass|) *
            (((rods 0).south - (rods 1).north) + 2 * |(rods 1).mass|)) /
            (((rods 0).south - (rods 1).north) *
              (((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass| +
                2 * |(rods 1).mass|)))) =
        realSign ((rods 0).mass * (rods 1).mass) *
          (-Real.log (((((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass|) *
            (((rods 0).south - (rods 1).north) + 2 * |(rods 1).mass|)) /
            (((rods 0).south - (rods 1).north) *
              (((rods 0).south - (rods 1).north) + 2 * |(rods 0).mass| +
                2 * |(rods 1).mass|)))) by ring,
      ← Real.log_inv, inv_div]
  rwa [hval] at hdef

/-- Newtonian inverse-square asymptotic law as $\ell \to \infty$:
$\ell^2 F(\ell) \to \mathrm{sign}(m_1 m_2)\,|m_1 m_2| = m_1 m_2$ for any $m_1, m_2 \neq 0$. -/
theorem tendsto_sq_mul_wp4AxisForce_twoBody_atTop {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Tendsto (fun ℓ ↦ ℓ ^ 2 * wp4AxisForce (realSign (m₁ * m₂) *
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))))
      atTop (𝓝 (m₁ * m₂)) := by
  have h1 : Tendsto (fun ℓ : ℝ ↦ 1 + (2 * |m₁| + 2 * |m₂|) * ℓ⁻¹) atTop
      (𝓝 (1 + (2 * |m₁| + 2 * |m₂|) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have h2a : Tendsto (fun ℓ : ℝ ↦ 1 + 2 * |m₁| * ℓ⁻¹) atTop (𝓝 (1 + 2 * |m₁| * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have h2b : Tendsto (fun ℓ : ℝ ↦ 1 + 2 * |m₂| * ℓ⁻¹) atTop (𝓝 (1 + 2 * |m₂| * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  simp only [mul_zero, add_zero] at h1 h2a h2b
  rcases (mul_ne_zero hm₁ hm₂).lt_or_gt with hneg | hpos
  · have hlim : Tendsto
        (fun ℓ : ℝ ↦ -(|m₁ * m₂| / ((1 + 2 * |m₁| * ℓ⁻¹) * (1 + 2 * |m₂| * ℓ⁻¹))))
        atTop (𝓝 (-(|m₁ * m₂| / (1 * 1)))) :=
      (tendsto_const_nhds.div (h2a.mul h2b) (by norm_num)).neg
    have habs : |m₁ * m₂| = -(m₁ * m₂) := abs_of_neg hneg
    rw [mul_one, div_one, habs, neg_neg] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    rw [wp4AxisForce_twoBody hm₁ hm₂ hℓ,
      ite_eq_right_iff.mpr (fun h ↦ absurd hneg (not_lt.mpr h.le)), habs]
    have hden : 0 < (ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|) := by positivity [abs_nonneg m₁, abs_nonneg m₂]
    have hden2 : 0 < (1 + 2 * |m₁| * ℓ⁻¹) * (1 + 2 * |m₂| * ℓ⁻¹) := by
      positivity [abs_nonneg m₁, abs_nonneg m₂]
    field_simp [hℓ.ne', hden.ne', hden2.ne']
  · have hlim : Tendsto (fun ℓ : ℝ ↦ |m₁ * m₂| / (1 + (2 * |m₁| + 2 * |m₂|) * ℓ⁻¹))
        atTop (𝓝 (|m₁ * m₂| / 1)) :=
      tendsto_const_nhds.div h1 one_ne_zero
    have habs : |m₁ * m₂| = m₁ * m₂ := abs_of_pos hpos
    rw [div_one, habs] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    rw [wp4AxisForce_twoBody hm₁ hm₂ hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), habs]
    have hden : 0 < ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|) := by positivity [abs_nonneg m₁, abs_nonneg m₂]
    have hden2 : 0 < 1 + (2 * |m₁| + 2 * |m₂|) * ℓ⁻¹ := by
      positivity [abs_nonneg m₁, abs_nonneg m₂]
    rw [mul_div_assoc', div_eq_div_iff hden2.ne' hden.ne']
    field_simp [hℓ.ne']; ring

/-- Non-singular short-distance force limit $F(\ell) \to -1/4$ as $\ell \to 0^+$ when $m_1$ and
$m_2$ have opposite signs ($m_1 m_2 < 0$), independent of the magnitudes $|m_1|, |m_2|$. -/
theorem tendsto_wp4AxisForce_twoBody_nhdsWithin_zero {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hs : m₁ * m₂ < 0) :
    Tendsto (fun ℓ ↦ wp4AxisForce (realSign (m₁ * m₂) *
        Real.log ((ℓ * (ℓ + 2 * |m₁| + 2 * |m₂|)) / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|)))))
      (𝓝[>] 0) (𝓝 (-(1 / 4))) := by
  have hm1 : 0 < |m₁| := abs_pos.mpr hm₁
  have hm2 : 0 < |m₂| := abs_pos.mpr hm₂
  have hlim : Tendsto (fun ℓ : ℝ ↦ -(|m₁ * m₂| / ((ℓ + 2 * |m₁|) * (ℓ + 2 * |m₂|))))
      (𝓝[>] 0) (𝓝 (-(|m₁ * m₂| / ((0 + 2 * |m₁|) * (0 + 2 * |m₂|))))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (tendsto_const_nhds.div
      ((tendsto_id.add tendsto_const_nhds).mul (tendsto_id.add tendsto_const_nhds))
      (by positivity)).neg
  have hval : -(|m₁ * m₂| / ((0 + 2 * |m₁|) * (0 + 2 * |m₂|))) = -(1 / 4) := by
    rw [abs_mul, zero_add, zero_add, mul_div_mul_comm]; field_simp [hm1.ne', hm2.ne']; norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
  rw [wp4AxisForce_twoBody hm₁ hm₂ hℓ, ite_eq_right_iff.mpr (fun h ↦ absurd hs (not_lt.mpr h.le))]

end TwoBodyUnbalance4D

/-! ### 2. Symmetric Three-Body Balancing and Headline Theorem 1 -/

section ThreeBodyBalancing4D

/-- Reflection-symmetric three-body rod configuration `(rods 0, rods 1, rods 2)` with outer masses
$m_1 = m_3 \neq 0$, central mass $m_2 \neq 0$, and equal axis-rod separations $\ell_2 = \ell_3 =
\ell > 0$, ordered north-to-south from $n_1 = 2\ell + 3|m_1| + 2|m_2|$ down to $s_3 = -|m_1|$. -/
noncomputable def threeBodySymmRods4D (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Fin 3 → SignedMassRod4D
  | 0 =>
    { south := 2 * ℓ + |m₁| + 2 * |m₂|
      north := 2 * ℓ + 3 * |m₁| + 2 * |m₂|
      mass := m₁
      mass_ne_zero := hm₁
      length_eq := by ring }
  | 1 =>
    { south := ℓ + |m₁|
      north := ℓ + |m₁| + 2 * |m₂|
      mass := m₂
      mass_ne_zero := hm₂
      length_eq := by ring }
  | 2 =>
    { south := -|m₁|
      north := |m₁|
      mass := m₁
      mass_ne_zero := hm₁
      length_eq := by ring }

theorem threeBodySymmRods4D_zero (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0 =
      ⟨2 * ℓ + |m₁| + 2 * |m₂|, 2 * ℓ + 3 * |m₁| + 2 * |m₂|, m₁, hm₁, by ring⟩ := by rfl

theorem threeBodySymmRods4D_one (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1 =
      ⟨ℓ + |m₁|, ℓ + |m₁| + 2 * |m₂|, m₂, hm₂, by ring⟩ := by rfl

theorem threeBodySymmRods4D_two (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2 = ⟨-|m₁|, |m₁|, m₁, hm₁, by ring⟩ := by rfl

/-- When $\ell > 0$, `threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂` satisfies strict north-to-south axis
ordering `HasAxisOrder4D`. -/
theorem hasAxisOrder4D_threeBodySymmRods4D {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hℓ : 0 < ℓ) : HasAxisOrder4D (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂) := by
  rw [hasAxisOrder4D_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north <
        (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
    rw [threeBodySymmRods4D_zero, threeBodySymmRods4D_one]; dsimp only; linarith
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).north <
        (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
    rw [threeBodySymmRods4D_zero, threeBodySymmRods4D_two]; dsimp only
    linarith [abs_nonneg m₂]
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).north <
        (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).south
    rw [threeBodySymmRods4D_one, threeBodySymmRods4D_two]; dsimp only; linarith

/-- Total ADM/Komar mass of `threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂` equals $2 m_1 + m_2$. -/
theorem wp4SuperpositionMass_threeBodySymmRods4D {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    wp4SuperpositionMass (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂) = 2 * m₁ + m₂ := by
  rw [wp4SuperpositionMass_def, Fin.sum_univ_three, threeBodySymmRods4D_zero,
    threeBodySymmRods4D_one, threeBodySymmRods4D_two]
  dsimp only; ring

/-- Vanishing logarithmic angle defect ($b_1 = 0$) on the semi-infinite north axis rod
$z > 2\ell + 3|m_1| + 2|m_2|$ of `threeBodySymmRods4D`. -/
theorem threeBodySymmRods4D_north_defect {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (_hℓ : 0 < ℓ)
    {z : ℝ} (hz : 2 * ℓ + 3 * |m₁| + 2 * |m₂| < z) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂))
      (wp4SuperpositionAlpha (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)) z 0 := by
  refine hasWp4LogAngleDefectAt_wp4Superposition_north _ fun k ↦ ?_
  fin_cases k
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).north < z
    rw [threeBodySymmRods4D_zero]; exact hz
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north < z
    rw [threeBodySymmRods4D_one]; dsimp only; linarith [abs_nonneg m₁]
  · change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).north < z
    rw [threeBodySymmRods4D_two]; dsimp only; linarith [abs_nonneg m₁, abs_nonneg m₂]

/-- Vanishing logarithmic angle defect ($b_4 = 0$) on the semi-infinite south axis rod
$z < -|m_1|$ of `threeBodySymmRods4D`. -/
theorem threeBodySymmRods4D_south_defect {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (_hℓ : 0 < ℓ)
    {z : ℝ} (hz : z < -|m₁|) :
    HasWp4LogAngleDefectAt (wp4SuperpositionU (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂))
      (wp4SuperpositionAlpha (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)) z 0 := by
  refine hasWp4LogAngleDefectAt_wp4Superposition_south _ fun k ↦ ?_
  fin_cases k
  · change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
    rw [threeBodySymmRods4D_zero]; dsimp only; linarith [abs_nonneg m₁, abs_nonneg m₂]
  · change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).south
    rw [threeBodySymmRods4D_one]; dsimp only; linarith [abs_nonneg m₁]
  · change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).south
    rw [threeBodySymmRods4D_two]; exact hz

/-- Exact logarithmic angle defect $b_2 = b_3$ along both intermediate finite axis rods
$\Gamma_2 = (\ell + |m_1| + 2|m_2|, 2\ell + |m_1| + 2|m_2|)$ and $\Gamma_3 = (|m_1|, \ell + |m_1|)$
of the symmetric alternating-sign three-body configuration ($m_1 m_2 < 0$), expressed in the
dimensionless ratios $\mu_1 = |m_1| / \ell$ and $\mu_2 = |m_2| / \ell$:
$$b_2 = b_3 = \log\left[\frac{(1 + 2\mu_2)(1 + 2\mu_1)(1 + \mu_2)(1 + 2\mu_1 + \mu_2)}
{(1 + 2\mu_1 + 2\mu_2)(1 + \mu_1 + \mu_2)^2}\right].$$ -/
theorem threeBodySymmRods4D_defect_eq_log {m₁ m₂ ℓ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hℓ : 0 < ℓ) (hs : m₁ * m₂ < 0) :
    let μ₁ := |m₁| / ℓ
    let μ₂ := |m₂| / ℓ
    let b := Real.log (((1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) /
      ((1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2))
    (∀ z ∈ Ioo (ℓ + |m₁| + 2 * |m₂|) (2 * ℓ + |m₁| + 2 * |m₂|),
      HasWp4LogAngleDefectAt (wp4SuperpositionU (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂))
        (wp4SuperpositionAlpha (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)) z b) ∧
    (∀ z ∈ Ioo |m₁| (ℓ + |m₁|),
      HasWp4LogAngleDefectAt (wp4SuperpositionU (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂))
        (wp4SuperpositionAlpha (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)) z b) := by
  have hs_12 : realSign m₁ * realSign m₂ = -1 := by
    rcases hm₁.lt_or_gt with h1 | h1 <;> rcases hm₂.lt_or_gt with h2 | h2
    · exact absurd (mul_pos_of_neg_of_neg h1 h2) (not_lt.mpr hs.le)
    · simp [realSign_of_neg h1, realSign_of_pos h2]
    · simp [realSign_of_pos h1, realSign_of_neg h2]
    · exact absurd (mul_pos h1 h2) (not_lt.mpr hs.le)
  have hs_21 : realSign m₂ * realSign m₁ = -1 := by rw [mul_comm]; exact hs_12
  have hs_11 : realSign m₁ * realSign m₁ = 1 := by
    rw [← sq]; exact realSign_sq_of_ne_zero hm₁
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  set μ₁ := |m₁| / ℓ
  set μ₂ := |m₂| / ℓ
  have hm1_eq : |m₁| = ℓ * μ₁ := by dsimp only [μ₁]; field_simp [hℓne]
  have hm2_eq : |m₂| = ℓ * μ₂ := by dsimp only [μ₂]; field_simp [hℓne]
  have hμ1 : 0 < μ₁ := div_pos (abs_pos.mpr hm₁) hℓ
  have hμ2 : 0 < μ₂ := div_pos (abs_pos.mpr hm₂) hℓ
  have hA1 : 0 < (1 + 2 * μ₂) * (1 + 2 * μ₁) := by positivity
  have hB1 : 0 < 1 + 2 * μ₁ + 2 * μ₂ := by positivity
  have hA2 : 0 < (1 + μ₁ + μ₂) ^ 2 := by positivity
  have hB2 : 0 < (1 + μ₂) * (1 + 2 * μ₁ + μ₂) := by positivity
  have hlog_eq : -((-1 : ℝ) * Real.log (((1 + 2 * μ₂) * (1 + 2 * μ₁)) /
        (1 * (1 + 2 * μ₁ + 2 * μ₂))) +
      (1 : ℝ) * Real.log (((1 + μ₁ + μ₂) ^ 2) / ((1 + μ₂) * (1 + 2 * μ₁ + μ₂)))) =
      Real.log (((1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) /
        ((1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2)) := by
    rw [one_mul (1 + 2 * μ₁ + 2 * μ₂), one_mul (Real.log _),
      Real.log_div hA1.ne' hB1.ne', Real.log_div hA2.ne' hB2.ne',
      mul_assoc ((1 + 2 * μ₂) * (1 + 2 * μ₁)) (1 + μ₂) (1 + 2 * μ₁ + μ₂),
      Real.log_div (mul_pos hA1 hB2).ne' (mul_pos hB1 hA2).ne',
      Real.log_mul hA1.ne' hB2.ne', Real.log_mul hB1.ne' hA2.ne']
    ring
  have hq20 : (((2 * ℓ + |m₁| + 2 * |m₂|) - (-|m₁|)) *
        ((2 * ℓ + 3 * |m₁| + 2 * |m₂|) - |m₁|)) /
      (((2 * ℓ + 3 * |m₁| + 2 * |m₂|) - (-|m₁|)) *
        ((2 * ℓ + |m₁| + 2 * |m₂|) - |m₁|)) =
      ((1 + μ₁ + μ₂) ^ 2) / ((1 + μ₂) * (1 + 2 * μ₁ + μ₂)) := by
    rw [hm1_eq, hm2_eq]
    have hd : (((2 * ℓ + 3 * (ℓ * μ₁) + 2 * (ℓ * μ₂)) - (-(ℓ * μ₁))) *
        ((2 * ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (ℓ * μ₁))) ≠ 0 := by
      rw [show (((2 * ℓ + 3 * (ℓ * μ₁) + 2 * (ℓ * μ₂)) - (-(ℓ * μ₁))) *
          ((2 * ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (ℓ * μ₁))) =
          4 * ℓ ^ 2 * ((1 + 2 * μ₁ + μ₂) * (1 + μ₂)) by ring]
      positivity
    rw [div_eq_div_iff hd hB2.ne']; ring
  constructor
  · intro z hz
    have hdef := hasWp4LogAngleDefectAt_wp4Superposition (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)
      (z := z) fun k ↦ by
        fin_cases k
        · left; change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
          rw [threeBodySymmRods4D_zero]; exact hz.2
        · right; change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).north < z
          rw [threeBodySymmRods4D_one]; exact hz.1
        · right; change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).north < z
          rw [threeBodySymmRods4D_two]; dsimp only; linarith [hz.1, abs_nonneg m₂]
    have hval : wp4SuperpositionDefectAt (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂) z =
        Real.log (((1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) /
          ((1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2)) := by
      rw [wp4SuperpositionDefectAt_def, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, threeBodySymmRods4D_zero, threeBodySymmRods4D_one,
        threeBodySymmRods4D_two]
      have h0n : ¬2 * ℓ + 3 * |m₁| + 2 * |m₂| < z := by linarith [hz.2, abs_nonneg m₁]
      have h1s : ¬z < ℓ + |m₁| := by linarith [hz.1, abs_nonneg m₂]
      have h2s : ¬z < -|m₁| := by linarith [hz.1, abs_nonneg m₁, abs_nonneg m₂]
      have h1n : ℓ + |m₁| + 2 * |m₂| < z := hz.1
      have h2n : |m₁| < z := by linarith [hz.1, abs_nonneg m₂]
      have h0s : z < 2 * ℓ + |m₁| + 2 * |m₂| := hz.2
      simp only [h0n, h1s, h2s, h1n, h2n, h0s, false_and, and_false, and_self, ↓reduceIte,
        add_zero, zero_add, wp4RodPairLog_def]
      have hq10 : (((2 * ℓ + |m₁| + 2 * |m₂|) - (ℓ + |m₁|)) *
            ((2 * ℓ + 3 * |m₁| + 2 * |m₂|) - (ℓ + |m₁| + 2 * |m₂|))) /
          (((2 * ℓ + 3 * |m₁| + 2 * |m₂|) - (ℓ + |m₁|)) *
            ((2 * ℓ + |m₁| + 2 * |m₂|) - (ℓ + |m₁| + 2 * |m₂|))) =
          ((1 + 2 * μ₂) * (1 + 2 * μ₁)) / (1 * (1 + 2 * μ₁ + 2 * μ₂)) := by
        rw [hm1_eq, hm2_eq]
        have hd : (((2 * ℓ + 3 * (ℓ * μ₁) + 2 * (ℓ * μ₂)) - (ℓ + ℓ * μ₁)) *
            ((2 * ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)))) ≠ 0 := by
          rw [show (((2 * ℓ + 3 * (ℓ * μ₁) + 2 * (ℓ * μ₂)) - (ℓ + ℓ * μ₁)) *
              ((2 * ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)))) =
              ℓ ^ 2 * (1 + 2 * μ₁ + 2 * μ₂) by ring]
          positivity
        rw [div_eq_div_iff hd (by positivity)]; ring
      rw [hq10, hq20, hs_21, hs_11, hlog_eq]
    rwa [hval] at hdef
  · intro z hz
    have hdef := hasWp4LogAngleDefectAt_wp4Superposition (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂)
      (z := z) fun k ↦ by
        fin_cases k
        · left; change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 0).south
          rw [threeBodySymmRods4D_zero]; dsimp only; linarith [hz.2, abs_nonneg m₂]
        · left; change z < (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 1).south
          rw [threeBodySymmRods4D_one]; exact hz.2
        · right; change (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂ 2).north < z
          rw [threeBodySymmRods4D_two]; exact hz.1
    have hval : wp4SuperpositionDefectAt (threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂) z =
        Real.log (((1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) /
          ((1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2)) := by
      rw [wp4SuperpositionDefectAt_def, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, threeBodySymmRods4D_zero, threeBodySymmRods4D_one,
        threeBodySymmRods4D_two]
      have h0n : ¬2 * ℓ + 3 * |m₁| + 2 * |m₂| < z := by
        linarith [hz.2, abs_nonneg m₁, abs_nonneg m₂]
      have h1n : ¬ℓ + |m₁| + 2 * |m₂| < z := by linarith [hz.2, abs_nonneg m₂]
      have h2s : ¬z < -|m₁| := by linarith [hz.1, abs_nonneg m₁]
      have h2n : |m₁| < z := hz.1
      have h1s : z < ℓ + |m₁| := hz.2
      have h0s : z < 2 * ℓ + |m₁| + 2 * |m₂| := by linarith [hz.2, abs_nonneg m₂]
      simp only [h0n, h1n, h2s, h2n, h1s, h0s, false_and, and_false, and_self, ↓reduceIte,
        add_zero, zero_add, wp4RodPairLog_def]
      have hq21 : (((ℓ + |m₁|) - (-|m₁|)) * ((ℓ + |m₁| + 2 * |m₂|) - |m₁|)) /
          (((ℓ + |m₁| + 2 * |m₂|) - (-|m₁|)) * ((ℓ + |m₁|) - |m₁|)) =
          ((1 + 2 * μ₁) * (1 + 2 * μ₂)) / (1 * (1 + 2 * μ₁ + 2 * μ₂)) := by
        rw [hm1_eq, hm2_eq]
        have hd : (((ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (-(ℓ * μ₁))) *
            ((ℓ + ℓ * μ₁) - ℓ * μ₁)) ≠ 0 := by
          rw [show (((ℓ + ℓ * μ₁ + 2 * (ℓ * μ₂)) - (-(ℓ * μ₁))) *
              ((ℓ + ℓ * μ₁) - ℓ * μ₁)) =
              ℓ ^ 2 * (1 + 2 * μ₁ + 2 * μ₂) by ring]
          positivity
        rw [div_eq_div_iff hd (by positivity)]; ring
      rw [hq21, hq20, hs_12, hs_11, mul_comm (1 + 2 * μ₁) (1 + 2 * μ₂), add_comm, hlog_eq]
    rwa [hval] at hdef

private noncomputable def threeBodyRatio4D (μ₁ μ₂ : ℝ) : ℝ :=
  ((1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂)) /
    ((1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2)

private theorem exists_threeBodyRatio_eq_one {μ₁ : ℝ} (hμ1 : 0 < μ₁) :
    ∃ μ₂ ∈ Ioo 0 (2 * μ₁), Real.log (threeBodyRatio4D μ₁ μ₂) = 0 := by
  let f : ℝ → ℝ := fun μ₂ ↦ Real.log (threeBodyRatio4D μ₁ μ₂)
  have hden_pos : ∀ μ₂ ∈ Icc 0 (2 * μ₁), 0 < (1 + 2 * μ₁ + 2 * μ₂) * (1 + μ₁ + μ₂) ^ 2 :=
    fun μ₂ hμ2 ↦ by have := hμ2.1; positivity
  have hnum_pos : ∀ μ₂ ∈ Icc 0 (2 * μ₁),
      0 < (1 + 2 * μ₂) * (1 + 2 * μ₁) * (1 + μ₂) * (1 + 2 * μ₁ + μ₂) :=
    fun μ₂ hμ2 ↦ by have := hμ2.1; positivity
  have hf_cont : ContinuousOn f (Icc 0 (2 * μ₁)) := by
    have hq : ContinuousOn (threeBodyRatio4D μ₁) (Icc 0 (2 * μ₁)) := by
      refine ContinuousOn.div ?_ ?_ (fun μ₂ hμ2 ↦ (hden_pos μ₂ hμ2).ne')
      · exact (((continuous_const.add (continuous_const.mul continuous_id)).mul
            continuous_const).mul (continuous_const.add continuous_id)).mul
          (continuous_const.add continuous_id) |>.continuousOn
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
          ((continuous_const.add continuous_id).pow 2)).continuousOn
    exact hq.log fun μ₂ hμ2 ↦ (div_pos (hnum_pos μ₂ hμ2) (hden_pos μ₂ hμ2)).ne'
  have hf_zero : f 0 < 0 := by
    have h0 : threeBodyRatio4D μ₁ 0 = (1 + 2 * μ₁) / (1 + μ₁) ^ 2 := by
      dsimp only [threeBodyRatio4D]
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [show f 0 = Real.log (threeBodyRatio4D μ₁ 0) from rfl, h0]
    exact Real.log_neg (div_pos (by positivity) (by positivity))
      ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hf_top : 0 < f (2 * μ₁) := by
    have hden : 0 < (1 + 6 * μ₁) * (1 + 3 * μ₁) ^ 2 := by positivity
    have htop : threeBodyRatio4D μ₁ (2 * μ₁) =
        ((1 + 4 * μ₁) * (1 + 2 * μ₁) * (1 + 2 * μ₁) * (1 + 4 * μ₁)) /
          ((1 + 6 * μ₁) * (1 + 3 * μ₁) ^ 2) := by
      dsimp only [threeBodyRatio4D]; ring
    have hgt : (1 + 6 * μ₁) * (1 + 3 * μ₁) ^ 2 <
        (1 + 4 * μ₁) * (1 + 2 * μ₁) * (1 + 2 * μ₁) * (1 + 4 * μ₁) := by
      nlinarith [sq_pos_of_pos hμ1]
    rw [show f (2 * μ₁) = Real.log (threeBodyRatio4D μ₁ (2 * μ₁)) from rfl, htop]
    exact Real.log_pos ((one_lt_div hden).mpr hgt)
  obtain ⟨μ₂, hμ2_mem, hμ2_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * μ₁) hf_cont
    ⟨hf_zero.le, hf_top.le⟩
  refine ⟨μ₂, ⟨?_, ?_⟩, hμ2_eq⟩
  · rcases eq_or_lt_of_le hμ2_mem.1 with h0 | hpos
    · rw [← h0] at hμ2_eq; exact absurd hμ2_eq hf_zero.ne
    · exact hpos
  · rcases eq_or_lt_of_le hμ2_mem.2 with h1 | hlt
    · rw [h1] at hμ2_eq; exact absurd hμ2_eq hf_top.ne'
    · exact hlt

private theorem threeBodySymmRods4D_axis_balanced_of_ratio {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (hm₂ : m₂ ≠ 0) (hs : m₁ * m₂ < 0) (hm1_abs : |m₁| = 1)
    (hlog : Real.log (threeBodyRatio4D 1 |m₂|) = 0) :
    let rods := threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂
    ∀ z : ℝ, (∀ k : Fin 3, z < (rods k).south ∨ (rods k).north < z) →
      HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 ∧
        IsBalancedRod 0 ∧ wp4AxisForce 0 = 0 := by
  dsimp only
  have hdef := threeBodySymmRods4D_defect_eq_log hm₁ hm₂ zero_lt_one hs
  dsimp only at hdef
  have hlog' : Real.log (((1 + 2 * (|m₂| / 1)) * (1 + 2 * (|m₁| / 1)) * (1 + |m₂| / 1) *
      (1 + 2 * (|m₁| / 1) + |m₂| / 1)) /
      ((1 + 2 * (|m₁| / 1) + 2 * (|m₂| / 1)) * (1 + |m₁| / 1 + |m₂| / 1) ^ 2)) = 0 := by
    simpa [threeBodyRatio4D, hm1_abs] using hlog
  rw [hlog'] at hdef
  intro z hz
  have h0 : z < (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 0).south ∨
      (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 0).north < z := hz 0
  have h1 : z < (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 1).south ∨
      (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 1).north < z := hz 1
  have h2 : z < (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 2).south ∨
      (threeBodySymmRods4D m₁ m₂ 1 hm₁ hm₂ 2).north < z := hz 2
  rw [threeBodySymmRods4D_zero] at h0; rw [threeBodySymmRods4D_one] at h1
  rw [threeBodySymmRods4D_two] at h2
  dsimp only at h0 h1 h2
  rw [hm1_abs] at h0 h1 h2 hdef
  refine ⟨?_, isBalancedRod_iff.mpr rfl, wp4AxisForce_zero⟩
  rcases h0 with h0s | h0n
  · rcases h1 with h1s | h1n
    · rcases h2 with h2s | h2n
      · exact threeBodySymmRods4D_south_defect _ _ zero_lt_one (by linarith)
      · exact hdef.2 z ⟨by linarith, by linarith⟩
    · exact hdef.1 z ⟨by linarith, by linarith⟩
  · exact threeBodySymmRods4D_north_defect _ _ zero_lt_one (by linarith)

/-- Existence of a balanced 4D $(+, -, +)$ three-body static vacuum Weyl–Papapetrou spacetime
($m_1 = m_3 > 0$, $m_2 < 0$, equal rod separations $\ell > 0$) having vanishing logarithmic angle
defect $b = 0$ and zero strut force on all four axis rods and strictly positive ADM/Komar mass
$\lim_{r \to \infty} M_{\mathrm{Komar}}(r) = 2 m_1 + m_2 > 0$. -/
theorem exists_balanced_threeBody_posADM_4D :
    ∃ (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0),
      0 < m₁ ∧ m₂ < 0 ∧ 0 < ℓ ∧
      let rods := threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂
      HasAxisOrder4D rods ∧
      IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) ∧
      (∀ z : ℝ, (∀ k : Fin 3, z < (rods k).south ∨ (rods k).north < z) →
        HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 ∧
          IsBalancedRod 0 ∧ wp4AxisForce 0 = 0) ∧
      0 < wp4SuperpositionMass rods ∧
      Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods))
        atTop (𝓝 (wp4SuperpositionMass rods)) := by
  obtain ⟨μ₂, hμ2, hlog⟩ := exists_threeBodyRatio_eq_one (μ₁ := 1) zero_lt_one
  have hm2 : (-μ₂ : ℝ) ≠ 0 := neg_ne_zero.mpr hμ2.1.ne'
  have habs2 : |-μ₂| = μ₂ := by rw [abs_neg, abs_of_pos hμ2.1]
  refine ⟨1, -μ₂, 1, one_ne_zero, hm2, zero_lt_one, neg_lt_zero.mpr hμ2.1, zero_lt_one,
    hasAxisOrder4D_threeBodySymmRods4D _ _ zero_lt_one, isWp4VacuumOn_wp4Superposition _,
    threeBodySymmRods4D_axis_balanced_of_ratio one_ne_zero hm2 (by linarith [hμ2.1])
      (by norm_num) (by rw [habs2]; exact hlog),
    ?_, tendsto_wp4KomarMassAtRadius_superposition _⟩
  rw [wp4SuperpositionMass_threeBodySymmRods4D]; linarith [hμ2.2]

/-- Existence of a balanced 4D $(-, +, -)$ three-body static vacuum Weyl–Papapetrou spacetime
($m_1 = m_3 < 0$, $m_2 > 0$, equal rod separations $\ell > 0$) having vanishing logarithmic angle
defect $b = 0$ and zero strut force on all four axis rods and strictly negative ADM/Komar mass
$\lim_{r \to \infty} M_{\mathrm{Komar}}(r) = 2 m_1 + m_2 < 0$. -/
theorem exists_balanced_threeBody_negADM_4D :
    ∃ (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0),
      m₁ < 0 ∧ 0 < m₂ ∧ 0 < ℓ ∧
      let rods := threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂
      HasAxisOrder4D rods ∧
      IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) ∧
      (∀ z : ℝ, (∀ k : Fin 3, z < (rods k).south ∨ (rods k).north < z) →
        HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 ∧
          IsBalancedRod 0 ∧ wp4AxisForce 0 = 0) ∧
      wp4SuperpositionMass rods < 0 ∧
      Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods))
        atTop (𝓝 (wp4SuperpositionMass rods)) := by
  obtain ⟨μ₂, hμ2, hlog⟩ := exists_threeBodyRatio_eq_one (μ₁ := 1) zero_lt_one
  have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hm2 : μ₂ ≠ 0 := hμ2.1.ne'
  have habs2 : |μ₂| = μ₂ := abs_of_pos hμ2.1
  refine ⟨-1, μ₂, 1, hm1, hm2, by norm_num, hμ2.1, zero_lt_one,
    hasAxisOrder4D_threeBodySymmRods4D _ _ zero_lt_one, isWp4VacuumOn_wp4Superposition _,
    threeBodySymmRods4D_axis_balanced_of_ratio hm1 hm2 (by linarith [hμ2.1])
      (by norm_num) (by rw [habs2]; exact hlog),
    ?_, tendsto_wp4KomarMassAtRadius_superposition _⟩
  rw [wp4SuperpositionMass_threeBodySymmRods4D]; linarith [hμ2.2]

/-- Headline theorem on balancing 4D signed-mass Schwarzschild black holes:
1. Any finite collection of signed-mass Schwarzschild rods defines an asymptotically flat,
   axisymmetric static vacuum Weyl–Papapetrou spacetime (`IsWp4VacuumOn meridionalHalfPlane` and
   vanishing `wp4RicciTensor` on `wp4Domain`) with vanishing angle defects on both semi-infinite
   axes and 4D Komar mass converging to $\sum_k m_k$.
2. Every strictly north-to-south ordered two-body superposition (`rods : Fin 2 → SignedMassRod4D`
   with `HasAxisOrder4D rods`) has a nonzero conical singularity along the separating axis rod
   `((rods 1).north, (rods 0).south)`, with strut force $F > 0$ when $m_1 m_2 > 0$ and $F < 0$
   when $m_1 m_2 < 0$.
3. There exist balanced three-body configurations with $b = 0$ and $F = 0$ on all four axis rods:
   both a $(+, -, +)$ configuration of strictly positive ADM/Komar mass and a $(-, +, -)$
   configuration of strictly negative ADM/Komar mass. -/
theorem thm_fourDim_signedMass_balancing :
    (∀ {n : ℕ} (rods : Fin n → SignedMassRod4D),
      IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) ∧
        (∀ x ∈ wp4Domain, ∀ j k : Fin 4,
          wp4RicciTensor (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) x j k = 0) ∧
        (∀ z : ℝ, (∀ k : Fin n, (rods k).north < z) →
          HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0) ∧
        (∀ z : ℝ, (∀ k : Fin n, z < (rods k).south) →
          HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0) ∧
        Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods))
          atTop (𝓝 (wp4SuperpositionMass rods))) ∧
    (∀ (rods : Fin 2 → SignedMassRod4D), HasAxisOrder4D rods →
      let m₁ := (rods 0).mass
      let m₂ := (rods 1).mass
      ∃ b₂ : ℝ, b₂ ≠ 0 ∧
        (∀ z ∈ Ioo (rods 1).north (rods 0).south,
          HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z b₂) ∧
        wp4AxisForce b₂ ≠ 0 ∧
        (0 < m₁ * m₂ → 0 < wp4AxisForce b₂) ∧
        (m₁ * m₂ < 0 → wp4AxisForce b₂ < 0)) ∧
    ((∃ (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0),
        0 < m₁ ∧ m₂ < 0 ∧ 0 < ℓ ∧
        let rods := threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂
        IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) ∧
        (∀ z : ℝ, (∀ k : Fin 3, z < (rods k).south ∨ (rods k).north < z) →
          HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 ∧
            wp4AxisForce 0 = 0) ∧
        0 < wp4SuperpositionMass rods ∧
        Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods))
          atTop (𝓝 (wp4SuperpositionMass rods))) ∧
      (∃ (m₁ m₂ ℓ : ℝ) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0),
        m₁ < 0 ∧ 0 < m₂ ∧ 0 < ℓ ∧
        let rods := threeBodySymmRods4D m₁ m₂ ℓ hm₁ hm₂
        IsWp4VacuumOn meridionalHalfPlane (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) ∧
        (∀ z : ℝ, (∀ k : Fin 3, z < (rods k).south ∨ (rods k).north < z) →
          HasWp4LogAngleDefectAt (wp4SuperpositionU rods) (wp4SuperpositionAlpha rods) z 0 ∧
            wp4AxisForce 0 = 0) ∧
        wp4SuperpositionMass rods < 0 ∧
        Tendsto (wp4KomarMassAtRadius (wp4SuperpositionUBar rods) (wp4SuperpositionAlpha rods))
          atTop (𝓝 (wp4SuperpositionMass rods)))) := by
  refine ⟨fun rods ↦ ⟨isWp4VacuumOn_wp4Superposition rods,
      fun _ hx j k ↦ wp4RicciTensor_wp4Superposition_eq_zero rods hx j k,
      fun _ hz ↦ hasWp4LogAngleDefectAt_wp4Superposition_north rods hz,
      fun _ hz ↦ hasWp4LogAngleDefectAt_wp4Superposition_south rods hz,
      tendsto_wp4KomarMassAtRadius_superposition rods⟩,
    fun rods hord ↦ ?_,
    ⟨?_, ?_⟩⟩
  · obtain ⟨hb2, hdef, _, hf_ne, hf_pos, hf_neg⟩ :=
      hasAxisOrder4D_twoBody_defect_and_force rods hord
    exact ⟨_, hb2, hdef, hf_ne, hf_pos, hf_neg⟩
  · obtain ⟨m₁, m₂, ℓ, hm₁, hm₂, h1, h2, hℓ, _, hvac, hdef, hmass, hlim⟩ :=
      exists_balanced_threeBody_posADM_4D
    exact ⟨m₁, m₂, ℓ, hm₁, hm₂, h1, h2, hℓ, hvac,
      fun z hz ↦ ⟨(hdef z hz).1, (hdef z hz).2.2⟩, hmass, hlim⟩
  · obtain ⟨m₁, m₂, ℓ, hm₁, hm₂, h1, h2, hℓ, _, hvac, hdef, hmass, hlim⟩ :=
      exists_balanced_threeBody_negADM_4D
    exact ⟨m₁, m₂, ℓ, hm₁, hm₂, h1, h2, hℓ, hvac,
      fun z hz ↦ ⟨(hdef z hz).1, (hdef z hz).2.2⟩, hmass, hlim⟩

end ThreeBodyBalancing4D

end Papers.arxiv_2105_13260
