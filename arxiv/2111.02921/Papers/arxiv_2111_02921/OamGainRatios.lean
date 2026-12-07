module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wang, Chen Gong, Nuo Huang, Zhengyuan
   Xu, "Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS
   Environment", arXiv:2111.02921 (v5), https://arxiv.org/abs/2111.02921. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02921.OamChannel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic

/-!
# Link Gain Ratios, Radial Unimodality, and Boundary Decay Asymmetry

This module formalizes the analytical properties of the Laguerre–Gaussian (LG) OAM link gain
ratios, radial unimodality, and left-vs-right boundary decay asymmetry from Section IV-C of
Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu,
*Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment*
(`arXiv:2111.02921v5`).

## Main declarations

- `Papers.arxiv_2111_02921.wavelengthGainRatio_eq` and
  `Papers.arxiv_2111_02921.wavelengthGainRatio_zero_eq`: exact inter-wavelength link gain
  ratios $a_{i,j}^l(\beta, z)$ for $l \neq 0$ and $l = 0$.
- `Papers.arxiv_2111_02921.wavelengthGainRatio_zFactor_strictMono` and
  `Papers.arxiv_2111_02921.wavelengthGainRatio_zFactor_tendsto`: strict monotonicity and exact
  asymptotic limit in $z$ of the axial distance factor in $a_{i,j}^l(\beta, z)$.
- `Papers.arxiv_2111_02921.modeGainRatio_eq`,
  `Papers.arxiv_2111_02921.modeGainRatio_zero_eq`, and
  `Papers.arxiv_2111_02921.modeGainRatio_one_zero_at_betaMax`: exact inter-mode link gain
  ratios $a_i^{l_1, l_2}(\beta, z)$.
- `Papers.arxiv_2111_02921.wavelengthGainRatio_posRatio_eq` and
  `Papers.arxiv_2111_02921.modeGainRatio_posRatio_eq`: exact two-position link gain ratios.
- `Papers.arxiv_2111_02921.oamLinkGain_strictMonoOn_left`,
  `Papers.arxiv_2111_02921.oamLinkGain_strictAntiOn_right`, and
  `Papers.arxiv_2111_02921.oamLinkGain_zero_strictAntiOn`: radial unimodality for $l \neq 0$
  and radial strict decrease for $l = 0$.
- `Papers.arxiv_2111_02921.modeGainRatio_strictMonoOn`: strict monotonicity of
  $a_i^{l_1, l_2}(\beta, z)$ in $\beta > 0$ when $|l_1| > |l_2|$.
- `Papers.arxiv_2111_02921.boundaryGainRatio_eq`,
  `Papers.arxiv_2111_02921.hasDerivAt_boundaryGainRatio`,
  `Papers.arxiv_2111_02921.boundaryGainRatio_strictMonoOn`, and
  `Papers.arxiv_2111_02921.one_lt_boundaryGainRatio`: corrected left-vs-right boundary decay
  ratio $a_r(\Delta\beta)$, its positive derivative, strict monotonicity, and
  $a_r(\Delta\beta) > 1$.

## Source correspondence

- `chapters/Sec4_Constellation.tex`: Equations `\eqref{equ.gi_gj}`–`\eqref{equ.aij1_aij2}`
  (lines 103–120) and `\eqref{equ.OAM_link_gain_new}`–`\eqref{equ.OAM_link_gain_deltabeta}`
  (lines 143–156).

## Formalization Notes

- In `\eqref{equ.gi_gj}` and `\eqref{equ.aij1_aij2}` (`chapters/Sec4_Constellation.tex`, lines
  106 and 115), the exponential omits the reference-wavelength factor $\lambda_a / \lambda_i$,
  and `\eqref{equ.aij1_aij2}` omits the $z$-dependent distance factor when $l \neq 0$ and
  $z_1 \neq z_2$.
- In `chapters/Sec4_Constellation.tex`, line 108, the axial distance factor increases toward
  $(1 + \omega_j^2 |l| / (2 z_R^2)) / (1 + \omega_i^2 |l| / (2 z_R^2)) < 1$ rather than $1$ when
  $\lambda_i > \lambda_j$ and $l \neq 0$.
- In `\eqref{equ.OAM_link_gain_deltabeta}` (`chapters/Sec4_Constellation.tex`, line 153), the
  exponential factor has a missing minus sign; `one_lt_boundaryGainRatio` and
  `boundaryGainRatio_strictMonoOn` hold with the corrected negative exponent.
-/

public section

namespace Papers.arxiv_2111_02921

/-! ### Inter-Wavelength and Inter-Mode Link Gain Ratios -/

/-- Exact inter-wavelength link gain ratio $a_{i,j}^l(\beta, z) =
g_i^l(\beta r_{a,\max}^{l_m}(z), z) / g_j^l(\beta r_{a,\max}^{l_m}(z), z)$ for $l \neq 0$,
correcting the missing $\lambda_a / \lambda_i$ factor in `\eqref{equ.gi_gj}`. -/
theorem wavelengthGainRatio_eq {lam_i ω_i lam_j ω_j lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_j : 0 < lam_j) (hω_j : 0 < ω_j)
    (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR)
    (hzR_j : Real.pi * ω_j ^ 2 / lam_j = zR)
    (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) {β : ℝ} (hβ : β ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_j ω_j zR l (β * maxStrengthRadius ω_a zR l_m z) z =
      (lam_i / lam_j) ^ (2 : ℤ) * (lam_j / lam_i) ^ l.natAbs *
        ((ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
          (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2)) *
        Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
  rw [oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β z,
    oamLinkGain_radial hlam_j hω_j hlam_a hzR_j hzR_a hl hlm β z]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm_i : 0 < maxStrengthDist ω_i zR l z := maxStrengthDist_pos ω_i zR l hz
  have hdm_j : 0 < maxStrengthDist ω_j zR l z := maxStrengthDist_pos ω_j zR l hz
  have hpow_ratio :
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs /
        (lam_a * (l_m.natAbs : ℝ) / (lam_j * (l.natAbs : ℝ))) ^ l.natAbs =
        (lam_j / lam_i) ^ l.natAbs := by
    rw [← div_pow]
    congr 1
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_j, ne_of_gt hlam_a,
      ne_of_gt hl_pos, ne_of_gt hlm_pos]
  have hexp_ratio :
      Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) /
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2) =
        Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_j]
    ring
  have hdist_ratio :
      (maxStrengthDist ω_j zR l z) ^ 2 / (maxStrengthDist ω_i zR l z) ^ 2 =
        (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
          (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) := by
    rw [maxStrengthDist_sq, maxStrengthDist_sq, maxStrengthRadius_sq, maxStrengthRadius_sq]
    congr 1 <;> ring
  have hβpow : β ^ (2 * l.natAbs) ≠ 0 := pow_ne_zero _ hβ
  have hexp_l : Real.exp (l.natAbs : ℝ) ≠ 0 := Real.exp_ne_zero _
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  calc
    ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
        β ^ (2 * l.natAbs) * Real.exp (l.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2)) /
      ((lam_j ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_j zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_j * (l.natAbs : ℝ))) ^ l.natAbs *
        β ^ (2 * l.natAbs) * Real.exp (l.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2))
      = (lam_i / lam_j) ^ 2 *
          ((maxStrengthDist ω_j zR l z) ^ 2 / (maxStrengthDist ω_i zR l z) ^ 2) *
          ((lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs /
            (lam_a * (l_m.natAbs : ℝ) / (lam_j * (l.natAbs : ℝ))) ^ l.natAbs) *
          (Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) /
            Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2)) := by
          field_simp [hpi, ne_of_gt hlam_j, ne_of_gt hdm_i, ne_of_gt hdm_j, hβpow, hexp_l]
    _ = (lam_i / lam_j) ^ (2 : ℤ) * (lam_j / lam_i) ^ l.natAbs *
          ((ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
            (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2)) *
          Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
          rw [hdist_ratio, hpow_ratio, hexp_ratio, zpow_two]
          ring

/-- Exact inter-wavelength link gain ratio $a_{i,j}^0(\beta, z)$ for plane-wave mode $l = 0$,
which is completely independent of the axial distance $z \neq 0$. -/
theorem wavelengthGainRatio_zero_eq {lam_i ω_i lam_j ω_j lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_j : 0 < lam_j) (hω_j : 0 < ω_j)
    (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR)
    (hzR_j : Real.pi * ω_j ^ 2 / lam_j = zR)
    (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    (l_m : ℤ) (β : ℝ) {z : ℝ} (hz : z ≠ 0) :
    oamLinkGain lam_i ω_i zR 0 (β * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_j ω_j zR 0 (β * maxStrengthRadius ω_a zR l_m z) z =
      (lam_i / lam_j) ^ 2 *
        Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
  rw [oamLinkGain_radial_zero hlam_i hω_i hlam_a hzR_i hzR_a l_m β z,
    oamLinkGain_radial_zero hlam_j hω_j hlam_a hzR_j hzR_a l_m β z]
  have hexp :
      Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) /
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2) =
        Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_j]
    ring
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  calc
    (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * z ^ 2) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2)) /
      (lam_j ^ 2 / ((4 * Real.pi) ^ 2 * z ^ 2) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2))
      = (lam_i / lam_j) ^ 2 *
          (Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) /
            Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_j) * β ^ 2)) := by
          field_simp [hpi, hz, ne_of_gt hlam_j]
    _ = (lam_i / lam_j) ^ 2 *
          Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) := by
          rw [hexp]

/-- Monotonicity in axial distance $z \ge 0$ of the distance ratio factor in
`wavelengthGainRatio_eq` when $\omega_j < \omega_i$ (equivalently $\lambda_j < \lambda_i$) and
$l \neq 0$. -/
theorem wavelengthGainRatio_zFactor_strictMono {ω_i ω_j zR : ℝ}
    (hω_j : 0 < ω_j) (hω_ij : ω_j < ω_i) (hzR : zR ≠ 0) {l : ℤ} (hl : l ≠ 0)
    {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂) :
    (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₁ ^ 2 / zR ^ 2) + z₁ ^ 2) /
      (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₁ ^ 2 / zR ^ 2) + z₁ ^ 2) <
    (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) /
      (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) := by
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hω_pos : 0 < ω_i := lt_trans hω_j hω_ij
  have hden₁ : 0 < ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₁ ^ 2 / zR ^ 2) + z₁ ^ 2 := by
    positivity
  have hden₂ : 0 < ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2 := by
    positivity
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have hsq : z₁ ^ 2 < z₂ ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_nonneg hz₁, abs_of_pos (lt_of_le_of_lt hz₁ hz₁₂)])
  have hωsq : ω_j ^ 2 < ω_i ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_pos hω_j, abs_of_pos hω_pos])
  have hdiff :
      (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) *
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₁ ^ 2 / zR ^ 2) + z₁ ^ 2) -
      (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₁ ^ 2 / zR ^ 2) + z₁ ^ 2) *
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) =
      ((l.natAbs : ℝ) / 2) * (ω_i ^ 2 - ω_j ^ 2) * (z₂ ^ 2 - z₁ ^ 2) := by ring
  have hpos : 0 < ((l.natAbs : ℝ) / 2) * (ω_i ^ 2 - ω_j ^ 2) * (z₂ ^ 2 - z₁ ^ 2) := by
    positivity
  linarith

/-- Exact large-$z$ limit of the axial distance factor in `wavelengthGainRatio_eq`: as $z \to
\infty$, it converges to $(1 + \omega_j^2 |l| / (2 z_R^2)) / (1 + \omega_i^2 |l| / (2 z_R^2))$,
which is strictly less than $1$ whenever $\omega_j < \omega_i$ and $l \neq 0$. -/
theorem wavelengthGainRatio_zFactor_tendsto {ω_i ω_j zR : ℝ}
    (hzR : zR ≠ 0) (l : ℤ) :
    Filter.Tendsto
      (fun z : ℝ ↦
        (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
          (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2))
      Filter.atTop
      (nhds ((1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2) /
        (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2))) := by
  have hinv : Filter.Tendsto (fun z : ℝ ↦ (z ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num))
  have hnum : Filter.Tendsto
      (fun z : ℝ ↦ ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (z ^ 2)⁻¹ +
        (1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2))
      Filter.atTop (nhds (1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2)) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds)
  have hden : Filter.Tendsto
      (fun z : ℝ ↦ ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (z ^ 2)⁻¹ +
        (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2))
      Filter.atTop (nhds (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2)) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds)
  have hden_ne : 1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2 ≠ 0 := by positivity
  have hdiv : Filter.Tendsto
      (fun z : ℝ ↦
        (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (z ^ 2)⁻¹ +
          (1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2)) /
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (z ^ 2)⁻¹ +
          (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2)))
      Filter.atTop
      (nhds ((1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2) /
        (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2))) := hnum.div hden hden_ne
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hz)
  field_simp [hz2, hzR]
  ring

theorem wavelengthGainRatio_zFactor_limit_lt_one {ω_i ω_j zR : ℝ}
    (hω_j : 0 ≤ ω_j) (hω_ij : ω_j < ω_i) (hzR : zR ≠ 0) {l : ℤ} (hl : l ≠ 0) :
    (1 + ω_j ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2) /
      (1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2) < 1 := by
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hden : 0 < 1 + ω_i ^ 2 * ((l.natAbs : ℝ) / 2) / zR ^ 2 := by positivity
  rw [div_lt_one hden]
  have hωsq : ω_j ^ 2 < ω_i ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_nonneg hω_j, abs_of_pos (lt_of_le_of_lt hω_j hω_ij)])
  have hzR2 : 0 < zR ^ 2 := sq_pos_of_ne_zero hzR
  gcongr

/-- Exact inter-mode link gain ratio $a_i^{l_1, l_2}(\beta, z) =
g_i^{l_1}(\beta r_{a,\max}^{l_m}(z), z) / g_i^{l_2}(\beta r_{a,\max}^{l_m}(z), z)$ for
nonzero modes $l_1, l_2$ on the same wavelength $\lambda_i$ (Equation `\eqref{equ.gl1_gl2}`). -/
theorem modeGainRatio_eq {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l₁ l₂ l_m : ℤ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hlm : l_m ≠ 0)
    (hle : l₂.natAbs ≤ l₁.natAbs) {β : ℝ} (hβ : β ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    oamLinkGain lam_i ω_i zR l₁ (β * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_i ω_i zR l₂ (β * maxStrengthRadius ω_a zR l_m z) z =
      ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
        (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) *
        (β ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
        ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
        Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) := by
  rw [oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hlm β z,
    oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl₂ hlm β z]
  have hl₁_pos : (0 : ℝ) < l₁.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₁)
  have hl₂_pos : (0 : ℝ) < l₂.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₂)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm₁ : 0 < maxStrengthDist ω_i zR l₁ z := maxStrengthDist_pos ω_i zR l₁ hz
  have hdm₂ : 0 < maxStrengthDist ω_i zR l₂ z := maxStrengthDist_pos ω_i zR l₂ hz
  have hexp_gauss : Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) ≠ 0 :=
    Real.exp_ne_zero _
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlam_ne : lam_i ≠ 0 := ne_of_gt hlam_i
  have hexp_l :
      Real.exp (l₁.natAbs : ℝ) / Real.exp (l₂.natAbs : ℝ) =
        Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) := by
    rw [← Real.exp_sub, Nat.cast_sub hle]
  have hβ_ratio :
      β ^ (2 * l₁.natAbs) / β ^ (2 * l₂.natAbs) = (β ^ 2) ^ (l₁.natAbs - l₂.natAbs) := by
    rw [pow_mul, pow_mul, div_eq_mul_inv, ← pow_sub₀ _ (pow_ne_zero 2 hβ) hle]
  have hbase_ratio :
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs /
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₂.natAbs : ℝ))) ^ l₂.natAbs =
        ((lam_a / lam_i) * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
          ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) := by
    set u : ℝ := (lam_a / lam_i) * (l_m.natAbs : ℝ)
    have h1 : lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ)) =
        u * (l₁.natAbs : ℝ)⁻¹ := by
      dsimp [u]; field_simp [hlam_ne, ne_of_gt hl₁_pos]
    have h2 : lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₂.natAbs : ℝ)) =
        u * (l₂.natAbs : ℝ)⁻¹ := by
      dsimp [u]; field_simp [hlam_ne, ne_of_gt hl₂_pos]
    have hu : u ≠ 0 := by dsimp [u]; positivity
    rw [h1, h2]
    simp only [mul_pow, inv_pow]
    rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    calc
      u ^ l₁.natAbs * ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ *
          ((u ^ l₂.natAbs)⁻¹ * (l₂.natAbs : ℝ) ^ l₂.natAbs)
        = (u ^ l₁.natAbs * (u ^ l₂.natAbs)⁻¹) *
          ((l₂.natAbs : ℝ) ^ l₂.natAbs * ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹) := by ring
      _ = u ^ (l₁.natAbs - l₂.natAbs) *
          ((l₂.natAbs : ℝ) ^ l₂.natAbs * ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹) := by
          rw [pow_sub₀ _ hu hle]
  calc
    ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l₁ z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs *
        β ^ (2 * l₁.natAbs) * Real.exp (l₁.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2)) /
      ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l₂ z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₂.natAbs : ℝ))) ^ l₂.natAbs *
        β ^ (2 * l₂.natAbs) * Real.exp (l₂.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2))
      = ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
          ((lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs /
            (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₂.natAbs : ℝ))) ^ l₂.natAbs) *
          (β ^ (2 * l₁.natAbs) / β ^ (2 * l₂.natAbs)) *
          (Real.exp (l₁.natAbs : ℝ) / Real.exp (l₂.natAbs : ℝ)) := by
          field_simp [hpi, hlam_ne, ne_of_gt hdm₁, ne_of_gt hdm₂, hexp_gauss]
    _ = ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
          (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) *
          (β ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
          ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
          Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) := by
          rw [hbase_ratio, hβ_ratio, hexp_l, mul_pow]
          ring

/-- Exact inter-mode link gain ratio $a_i^{l_1, 0}(\beta, z)$ against the plane-wave mode $l_2 =
0$ for $l_1 \neq 0$ (Equation `\eqref{equ.gl1_gl2}` with $l_2 = 0$). -/
theorem modeGainRatio_zero_eq {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l₁ l_m : ℤ} (hl₁ : l₁ ≠ 0) (hlm : l_m ≠ 0) (β : ℝ) {z : ℝ} (hz : z ≠ 0) :
    oamLinkGain lam_i ω_i zR l₁ (β * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_i ω_i zR 0 (β * maxStrengthRadius ω_a zR l_m z) z =
      (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
        (lam_a / lam_i) ^ l₁.natAbs *
        (β ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
        ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ *
        Real.exp (l₁.natAbs : ℝ) := by
  rw [oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hlm β z,
    oamLinkGain_radial_zero hlam_i hω_i hlam_a hzR_i hzR_a l_m β z]
  have hl₁_pos : (0 : ℝ) < l₁.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₁)
  have hdm₁ : 0 < maxStrengthDist ω_i zR l₁ z := maxStrengthDist_pos ω_i zR l₁ hz
  have hexp_gauss : Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) ≠ 0 :=
    Real.exp_ne_zero _
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlam_ne : lam_i ≠ 0 := ne_of_gt hlam_i
  have hbase :
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs * β ^ (2 * l₁.natAbs) =
        (lam_a / lam_i) ^ l₁.natAbs * (β ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
          ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ := by
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, pow_mul]
    field_simp [hlam_ne, ne_of_gt hl₁_pos]
  calc
    ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l₁ z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs *
        β ^ (2 * l₁.natAbs) * Real.exp (l₁.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2)) /
      ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * z ^ 2)) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2))
      = (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
          ((lam_a * (l_m.natAbs : ℝ) / (lam_i * (l₁.natAbs : ℝ))) ^ l₁.natAbs *
            β ^ (2 * l₁.natAbs)) * Real.exp (l₁.natAbs : ℝ) := by
          field_simp [hpi, hlam_ne, hz, ne_of_gt hdm₁, hexp_gauss]
    _ = (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
          (lam_a / lam_i) ^ l₁.natAbs *
          (β ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
          ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ *
          Real.exp (l₁.natAbs : ℝ) := by
          rw [hbase]
          ring

/-- Specialization of `modeGainRatio_zero_eq` at $|l_1| = 1$, $l_2 = 0$, and $\beta =
\beta_{i,\max}^{l_1}$ (`chapters/Sec4_Constellation.tex`, line 148), showing the exact ratio
equals $(z^2 / (d_{i,m}^{l_1}(z))^2) e$. -/
theorem modeGainRatio_one_zero_at_betaMax {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l₁ l_m : ℤ} (hl₁ : l₁.natAbs = 1) (hlm : l_m ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    let bmax := betaMax lam_i lam_a l₁ l_m
    oamLinkGain lam_i ω_i zR l₁ (bmax * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_i ω_i zR 0 (bmax * maxStrengthRadius ω_a zR l_m z) z =
      (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) * Real.exp 1 := by
  dsimp only
  have hl₁_ne : l₁ ≠ 0 := fun h ↦ by simp [h] at hl₁
  rw [modeGainRatio_zero_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁_ne hlm _ hz]
  rw [hl₁, betaMax_sq hlam_i hlam_a l₁ l_m, hl₁]
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  field_simp [ne_of_gt hlam_i, ne_of_gt hlam_a, ne_of_gt hlm_pos]
  simp

/-- Two-position inter-wavelength link gain ratio $a_{i,j}^l(\beta_1, z_1) /
a_{i,j}^l(\beta_2, z_2)$ for $l \neq 0$, generalizing `\eqref{equ.aij1_aij2}` by retaining both
the $\lambda_a / \lambda_i$ factor and the exact $z$-distance ratio. When $\beta_1 = \beta_2$ and
$z_1 = z_2$, this ratio is identically $1$. -/
theorem wavelengthGainRatio_posRatio_eq {lam_i ω_i lam_j ω_j lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_j : 0 < lam_j) (hω_j : 0 < ω_j)
    (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR)
    (hzR_j : Real.pi * ω_j ^ 2 / lam_j = zR)
    (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0)
    {β₁ β₂ z₁ z₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    let a := fun β z ↦
      oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z /
        oamLinkGain lam_j ω_j zR l (β * maxStrengthRadius ω_a zR l_m z) z
    let zRatio := fun z ↦
      (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2)
    a β₁ z₁ / a β₂ z₂ =
      (zRatio z₁ / zRatio z₂) *
        Real.exp ((l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1) *
          (β₁ ^ 2 - β₂ ^ 2)) := by
  dsimp only
  rw [wavelengthGainRatio_eq hlam_i hω_i hlam_j hω_j hlam_a hzR_i hzR_j hzR_a hl hlm hβ₁ hz₁,
    wavelengthGainRatio_eq hlam_i hω_i hlam_j hω_j hlam_a hzR_i hzR_j hzR_a hl hlm hβ₂ hz₂]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hpref : (lam_i / lam_j) ^ (2 : ℤ) * (lam_j / lam_i) ^ l.natAbs ≠ 0 := by positivity
  have hzRatio₂ :
      (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) /
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2) ≠ 0 := by
    have hnum : 0 < ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2 := by
      positivity
    have hden : 0 < ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z₂ ^ 2 / zR ^ 2) + z₂ ^ 2 := by
      positivity
    exact div_ne_zero (ne_of_gt hnum) (ne_of_gt hden)
  have hexp :
      Real.exp (β₁ ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) /
        Real.exp (β₂ ^ 2 * (l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1)) =
        Real.exp ((l_m.natAbs : ℝ) * (lam_a / lam_i) * (lam_i / lam_j - 1) *
          (β₁ ^ 2 - β₂ ^ 2)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [← hexp]
  field_simp [hpref, hzRatio₂]

/-- Exact two-position inter-mode link gain ratio $a_i^{l_1, l_2}(\beta_1, z_1) /
a_i^{l_1, l_2}(\beta_2, z_2)$ for nonzero modes (`\eqref{equ.aij1_aij2}`, second line). When
$\beta_1 = \beta_2$ and $z_1 = z_2$, this ratio equals $1$. -/
theorem modeGainRatio_posRatio_eq {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l₁ l₂ l_m : ℤ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hlm : l_m ≠ 0)
    (hle : l₂.natAbs ≤ l₁.natAbs)
    {β₁ β₂ z₁ z₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    let a := fun β z ↦
      oamLinkGain lam_i ω_i zR l₁ (β * maxStrengthRadius ω_a zR l_m z) z /
        oamLinkGain lam_i ω_i zR l₂ (β * maxStrengthRadius ω_a zR l_m z) z
    let dRatio := fun z ↦
      (maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2
    a β₁ z₁ / a β₂ z₂ =
      (dRatio z₁ / dRatio z₂) * (β₁ / β₂) ^ (2 * (l₁.natAbs - l₂.natAbs)) := by
  dsimp only
  rw [modeGainRatio_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hl₂ hlm hle hβ₁ hz₁,
    modeGainRatio_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hl₂ hlm hle hβ₂ hz₂]
  have hl₁_pos : (0 : ℝ) < l₁.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₁)
  have hl₂_pos : (0 : ℝ) < l₂.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₂)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm₁₂ : 0 < maxStrengthDist ω_i zR l₁ z₂ := maxStrengthDist_pos ω_i zR l₁ hz₂
  have hdm₂₂ : 0 < maxStrengthDist ω_i zR l₂ z₂ := maxStrengthDist_pos ω_i zR l₂ hz₂
  have hdRatio₂ :
      (maxStrengthDist ω_i zR l₂ z₂) ^ 2 / (maxStrengthDist ω_i zR l₁ z₂) ^ 2 ≠ 0 := by
    positivity
  have hconst :
      (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) *
        ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
        Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) ≠ 0 := by positivity
  have hlm_pow : (l_m.natAbs : ℝ) ^ (l₁.natAbs - l₂.natAbs) ≠ 0 := by positivity
  have hβ_pow : (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) /
      (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) =
      (β₁ / β₂) ^ (2 * (l₁.natAbs - l₂.natAbs)) := by
    rw [mul_pow, mul_pow, mul_div_mul_right _ _ hlm_pow, ← div_pow, ← div_pow, ← pow_mul,
      mul_comm 2 (l₁.natAbs - l₂.natAbs)]
  rw [← hβ_pow]
  field_simp [hdRatio₂, hconst, hβ₂, hlm_pow]

/-! ### Radial Unimodality and Monotonicity of Inter-Mode Ratios -/

private lemma oamLinkGain_radial_factor {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) (β z : ℝ) :
    oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z =
      ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
        Real.exp (l.natAbs : ℝ)) *
        (β ^ (2 * l.natAbs) * Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2)) := by
  rw [oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β z]
  ring

/-- Radial unimodality (increasing branch, line 148): for $l \neq 0$, the link gain
$\beta \mapsto g_i^l(\beta r_{a,\max}^{l_m}(z), z)$ is strictly increasing on
$(0, \beta_{i,\max}^l]$. -/
theorem oamLinkGain_strictMonoOn_left {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    StrictMonoOn (fun β ↦ oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z)
      (Set.Ioc 0 (betaMax lam_i lam_a l l_m)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  rw [oamLinkGain_radial_factor hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β₁ z,
    oamLinkGain_radial_factor hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β₂ z]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm_i : 0 < maxStrengthDist ω_i zR l z := maxStrengthDist_pos ω_i zR l hz
  have hpref : 0 < (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
      Real.exp (l.natAbs : ℝ) := by positivity
  apply mul_lt_mul_of_pos_left _ hpref
  set c : ℝ := lam_a * (l_m.natAbs : ℝ) / lam_i
  have hc : 0 < c := by positivity
  have hbmax2 : (betaMax lam_i lam_a l l_m) ^ 2 = (l.natAbs : ℝ) / c := by
    rw [betaMax_sq hlam_i hlam_a l l_m]
    dsimp [c]
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_a, ne_of_gt hlm_pos]
  have hsq_lt : β₁ ^ 2 < β₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hβ₁.1, abs_of_pos hβ₂.1]; exact hlt)
  have hsq_le : β₂ ^ 2 ≤ (l.natAbs : ℝ) / c := by
    rw [← hbmax2]
    exact sq_le_sq.mpr (by
      rw [abs_of_pos hβ₂.1, abs_of_pos (betaMax_pos hlam_i hlam_a hl hlm)]; exact hβ₂.2)
  have hpos1 : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁.1
  have hpos2 : 0 < β₂ ^ 2 := sq_pos_of_pos hβ₂.1
  rw [← Real.log_lt_log_iff (mul_pos (pow_pos hβ₁.1 _) (Real.exp_pos _))
    (mul_pos (pow_pos hβ₂.1 _) (Real.exp_pos _))]
  simp only [Real.log_mul (pow_ne_zero _ (ne_of_gt hβ₁.1)) (Real.exp_ne_zero _),
    Real.log_mul (pow_ne_zero _ (ne_of_gt hβ₂.1)) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hlog_bound : Real.log (β₂ ^ 2 / β₁ ^ 2) > 1 - β₁ ^ 2 / β₂ ^ 2 := by
    have hinv : β₁ ^ 2 / β₂ ^ 2 < 1 := (div_lt_one hpos2).mpr hsq_lt
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 hpos2) (ne_of_lt hinv)
    rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
    rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
    linarith
  have hc_bound : c * (β₂ ^ 2 - β₁ ^ 2) ≤ (l.natAbs : ℝ) * (1 - β₁ ^ 2 / β₂ ^ 2) := by
    have h1 : β₂ ^ 2 - β₁ ^ 2 = β₂ ^ 2 * (1 - β₁ ^ 2 / β₂ ^ 2) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ (β₁ ^ 2) (ne_of_gt hpos2)]
    rw [h1]
    have hnonneg : 0 ≤ 1 - β₁ ^ 2 / β₂ ^ 2 := by
      have : β₁ ^ 2 / β₂ ^ 2 ≤ 1 := (div_le_one hpos2).mpr (le_of_lt hsq_lt)
      linarith
    calc
      c * (β₂ ^ 2 * (1 - β₁ ^ 2 / β₂ ^ 2)) = (c * β₂ ^ 2) * (1 - β₁ ^ 2 / β₂ ^ 2) := by ring
      _ ≤ (l.natAbs : ℝ) * (1 - β₁ ^ 2 / β₂ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hnonneg
          exact (le_div_iff₀' hc).mp hsq_le
  rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hlog_bound
  have hlog_sq : Real.log (β₂ ^ 2) - Real.log (β₁ ^ 2) =
      2 * Real.log β₂ - 2 * Real.log β₁ := by
    simp only [Real.log_pow, Nat.cast_ofNat]
  nlinarith

/-- Radial unimodality (decreasing branch, line 148): for $l \neq 0$, the link gain
$\beta \mapsto g_i^l(\beta r_{a,\max}^{l_m}(z), z)$ is strictly decreasing on
$[\beta_{i,\max}^l, \infty)$. -/
theorem oamLinkGain_strictAntiOn_right {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    StrictAntiOn (fun β ↦ oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z)
      (Set.Ici (betaMax lam_i lam_a l l_m)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le (betaMax_pos hlam_i hlam_a hl hlm) hβ₁
  have hβ₂_pos : 0 < β₂ := lt_trans hβ₁_pos hlt
  rw [oamLinkGain_radial_factor hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β₁ z,
    oamLinkGain_radial_factor hlam_i hω_i hlam_a hzR_i hzR_a hl hlm β₂ z]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm_i : 0 < maxStrengthDist ω_i zR l z := maxStrengthDist_pos ω_i zR l hz
  have hpref : 0 < (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
      Real.exp (l.natAbs : ℝ) := by positivity
  apply mul_lt_mul_of_pos_left _ hpref
  set c : ℝ := lam_a * (l_m.natAbs : ℝ) / lam_i
  have hc : 0 < c := by positivity
  have hbmax2 : (betaMax lam_i lam_a l l_m) ^ 2 = (l.natAbs : ℝ) / c := by
    rw [betaMax_sq hlam_i hlam_a l l_m]
    dsimp [c]
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_a, ne_of_gt hlm_pos]
  have hsq_lt : β₁ ^ 2 < β₂ ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hβ₁_pos, abs_of_pos hβ₂_pos]; exact hlt)
  have hsq_ge : (l.natAbs : ℝ) / c ≤ β₁ ^ 2 := by
    rw [← hbmax2]
    exact sq_le_sq.mpr (by
      rw [abs_of_pos (betaMax_pos hlam_i hlam_a hl hlm), abs_of_pos hβ₁_pos]; exact hβ₁)
  have hpos1 : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁_pos
  have hpos2 : 0 < β₂ ^ 2 := sq_pos_of_pos hβ₂_pos
  rw [← Real.log_lt_log_iff (mul_pos (pow_pos hβ₂_pos _) (Real.exp_pos _))
    (mul_pos (pow_pos hβ₁_pos _) (Real.exp_pos _))]
  simp only [Real.log_mul (pow_ne_zero _ (ne_of_gt hβ₂_pos)) (Real.exp_ne_zero _),
    Real.log_mul (pow_ne_zero _ (ne_of_gt hβ₁_pos)) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hlog_bound : Real.log (β₂ ^ 2 / β₁ ^ 2) < β₂ ^ 2 / β₁ ^ 2 - 1 := by
    have hgt : 1 < β₂ ^ 2 / β₁ ^ 2 := (one_lt_div hpos1).mpr hsq_lt
    exact Real.log_lt_sub_one_of_pos (div_pos hpos2 hpos1) (ne_of_gt hgt)
  have hc_bound : (l.natAbs : ℝ) * (β₂ ^ 2 / β₁ ^ 2 - 1) ≤ c * (β₂ ^ 2 - β₁ ^ 2) := by
    have h1 : β₂ ^ 2 - β₁ ^ 2 = β₁ ^ 2 * (β₂ ^ 2 / β₁ ^ 2 - 1) := by
      field_simp [ne_of_gt hpos1]
    rw [h1]
    have hnonneg : 0 ≤ β₂ ^ 2 / β₁ ^ 2 - 1 := by
      have : 1 ≤ β₂ ^ 2 / β₁ ^ 2 := (one_le_div hpos1).mpr (le_of_lt hsq_lt)
      linarith
    calc
      (l.natAbs : ℝ) * (β₂ ^ 2 / β₁ ^ 2 - 1) ≤ (c * β₁ ^ 2) * (β₂ ^ 2 / β₁ ^ 2 - 1) := by
        apply mul_le_mul_of_nonneg_right _ hnonneg
        exact (div_le_iff₀' hc).mp hsq_ge
      _ = c * (β₁ ^ 2 * (β₂ ^ 2 / β₁ ^ 2 - 1)) := by ring
  rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hlog_bound
  have hlog_sq : Real.log (β₂ ^ 2) - Real.log (β₁ ^ 2) =
      2 * Real.log β₂ - 2 * Real.log β₁ := by
    simp only [Real.log_pow, Nat.cast_ofNat]
  nlinarith

/-- Plane-wave radial decay (`chapters/Sec4_Constellation.tex`, line 148): for $l = 0$, the link
gain $\beta \mapsto g_i^0(\beta r_{a,\max}^{l_m}(z), z)$ is strictly decreasing on $[0, \infty)$. -/
theorem oamLinkGain_zero_strictAntiOn {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l_m : ℤ} (hlm : l_m ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    StrictAntiOn (fun β ↦ oamLinkGain lam_i ω_i zR 0 (β * maxStrengthRadius ω_a zR l_m z) z)
      (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  rw [oamLinkGain_radial_zero hlam_i hω_i hlam_a hzR_i hzR_a l_m β₁ z,
    oamLinkGain_radial_zero hlam_i hω_i hlam_a hzR_i hzR_a l_m β₂ z]
  have hpref : 0 < lam_i ^ 2 / ((4 * Real.pi) ^ 2 * z ^ 2) := by positivity
  apply mul_lt_mul_of_pos_left _ hpref
  rw [Real.exp_lt_exp]
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hc : 0 < lam_a * (l_m.natAbs : ℝ) / lam_i := by positivity
  have hsq : β₁ ^ 2 < β₂ ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_nonneg hβ₁, abs_of_pos (lt_of_le_of_lt hβ₁ hlt)])
  nlinarith

/-- Monotonicity of inter-mode gain ratios (`chapters/Sec4_Constellation.tex`, line 148): for
any two OAM modes $l_1, l_2$ with $|l_1| > |l_2|$, $a_i^{l_1, l_2}(\beta, z)$ is strictly
increasing in $\beta > 0$ (both when $l_2 \neq 0$ and when $l_2 = 0$). -/
theorem modeGainRatio_strictMonoOn {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l₁ l₂ l_m : ℤ} (hlm : l_m ≠ 0) (hlt : l₂.natAbs < l₁.natAbs) {z : ℝ} (hz : z ≠ 0) :
    StrictMonoOn
      (fun β ↦
        oamLinkGain lam_i ω_i zR l₁ (β * maxStrengthRadius ω_a zR l_m z) z /
          oamLinkGain lam_i ω_i zR l₂ (β * maxStrengthRadius ω_a zR l_m z) z)
      (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hβlt
  dsimp only
  have hl₁ : l₁ ≠ 0 := fun h ↦ by simp [h] at hlt
  have hle : l₂.natAbs ≤ l₁.natAbs := le_of_lt hlt
  have hdiff_pos : 0 < l₁.natAbs - l₂.natAbs := Nat.sub_pos_of_lt hlt
  have hl₁_pos : (0 : ℝ) < l₁.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₁)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm₁ : 0 < maxStrengthDist ω_i zR l₁ z := maxStrengthDist_pos ω_i zR l₁ hz
  have hsq_lt : β₁ ^ 2 * (l_m.natAbs : ℝ) < β₂ ^ 2 * (l_m.natAbs : ℝ) := by
    have hsq : β₁ ^ 2 < β₂ ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hβ₁, abs_of_pos hβ₂]; exact hβlt)
    exact mul_lt_mul_of_pos_right hsq hlm_pos
  have hpow_lt : (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) <
      (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) := by
    gcongr
  by_cases hl₂ : l₂ = 0
  · subst hl₂
    rw [modeGainRatio_zero_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hlm β₁ hz,
      modeGainRatio_zero_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hlm β₂ hz]
    simp only [Int.natAbs_zero, Nat.sub_zero] at hpow_lt ⊢
    have hc1 : 0 < (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
        (lam_a / lam_i) ^ l₁.natAbs := by positivity
    have hc2 : 0 < ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ * Real.exp (l₁.natAbs : ℝ) := by positivity
    calc
      (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) * (lam_a / lam_i) ^ l₁.natAbs *
          (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
          ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ * Real.exp (l₁.natAbs : ℝ)
        = ((z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) * (lam_a / lam_i) ^ l₁.natAbs) *
            (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
            (((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ * Real.exp (l₁.natAbs : ℝ)) := by ring
      _ < ((z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) * (lam_a / lam_i) ^ l₁.natAbs) *
            (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
            (((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ * Real.exp (l₁.natAbs : ℝ)) := by gcongr
      _ = (z ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) * (lam_a / lam_i) ^ l₁.natAbs *
            (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ l₁.natAbs *
            ((l₁.natAbs : ℝ) ^ l₁.natAbs)⁻¹ * Real.exp (l₁.natAbs : ℝ) := by ring
  · rw [modeGainRatio_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hl₂ hlm hle (ne_of_gt hβ₁) hz,
      modeGainRatio_eq hlam_i hω_i hlam_a hzR_i hzR_a hl₁ hl₂ hlm hle (ne_of_gt hβ₂) hz]
    have hl₂_pos : (0 : ℝ) < l₂.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl₂)
    have hdm₂ : 0 < maxStrengthDist ω_i zR l₂ z := maxStrengthDist_pos ω_i zR l₂ hz
    have hc1 : 0 < ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
        (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) := by positivity
    have hc2 : 0 < ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
        Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) := by positivity
    calc
      ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
          (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) *
          (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
          ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
          Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ)
        = (((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
            (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs)) *
            (β₁ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
            (((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
            Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ)) := by ring
      _ < (((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
            (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs)) *
            (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
            (((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
            Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ)) := by gcongr
      _ = ((maxStrengthDist ω_i zR l₂ z) ^ 2 / (maxStrengthDist ω_i zR l₁ z) ^ 2) *
            (lam_a / lam_i) ^ (l₁.natAbs - l₂.natAbs) *
            (β₂ ^ 2 * (l_m.natAbs : ℝ)) ^ (l₁.natAbs - l₂.natAbs) *
            ((l₂.natAbs : ℝ) ^ l₂.natAbs / (l₁.natAbs : ℝ) ^ l₁.natAbs) *
            Real.exp ((l₁.natAbs - l₂.natAbs : ℕ) : ℝ) := by ring

/-! ### Left-vs-Right Boundary Decay Asymmetry -/

/-- Exact left-vs-right boundary link gain ratio
$a_r(\Delta\beta) = g_i^l((\beta_{i,\max}^l + \Delta\beta) r_{a,\max}^{l_m}(z), z) /
g_i^l((\beta_{i,\max}^l - \Delta\beta) r_{a,\max}^{l_m}(z), z)$ for $0 < \Delta\beta <
\beta_{i,\max}^l$, correcting the sign of the exponent in
`\eqref{equ.OAM_link_gain_deltabeta}`. -/
theorem boundaryGainRatio_eq {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0)
    {dβ : ℝ} (hdβ_lt : dβ < betaMax lam_i lam_a l l_m) {z : ℝ} (hz : z ≠ 0) :
    let bmax := betaMax lam_i lam_a l l_m
    oamLinkGain lam_i ω_i zR l ((bmax + dβ) * maxStrengthRadius ω_a zR l_m z) z /
      oamLinkGain lam_i ω_i zR l ((bmax - dβ) * maxStrengthRadius ω_a zR l_m z) z =
      (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
        Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax) := by
  dsimp only
  set bmax := betaMax lam_i lam_a l l_m
  have hb_sub : 0 < bmax - dβ := sub_pos.mpr hdβ_lt
  rw [oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl hlm (bmax + dβ) z,
    oamLinkGain_radial hlam_i hω_i hlam_a hzR_i hzR_a hl hlm (bmax - dβ) z]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hdm_i : 0 < maxStrengthDist ω_i zR l z := maxStrengthDist_pos ω_i zR l hz
  have hpref_ne : (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
      (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
      Real.exp (l.natAbs : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * (bmax - dβ) ^ 2) ≠ 0 :=
    Real.exp_ne_zero _
  have hfrac : (bmax + dβ) / (bmax - dβ) = 1 + 2 * dβ / (bmax - dβ) := by
    field_simp [ne_of_gt hb_sub]; ring
  have hpow_div : ((bmax + dβ) / (bmax - dβ)) ^ (2 * l.natAbs) =
      (bmax + dβ) ^ (2 * l.natAbs) / (bmax - dβ) ^ (2 * l.natAbs) := div_pow _ _ _
  calc
    ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
        (bmax + dβ) ^ (2 * l.natAbs) * Real.exp (l.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * (bmax + dβ) ^ 2)) /
      ((lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
        (bmax - dβ) ^ (2 * l.natAbs) * Real.exp (l.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * (bmax - dβ) ^ 2))
      = ((bmax + dβ) / (bmax - dβ)) ^ (2 * l.natAbs) *
          (Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * (bmax + dβ) ^ 2) /
            Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * (bmax - dβ) ^ 2)) := by
          rw [hpow_div, div_eq_mul_inv, div_eq_mul_inv]
          field_simp [hpref_ne, hexp_ne, ne_of_gt hb_sub]
    _ = (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
          Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax) := by
          rw [hfrac, ← Real.exp_sub]
          congr 2
          ring

private lemma boundaryExponent_rewrite {lam_i lam_a : ℝ}
    (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) (dβ : ℝ) :
    let bmax := betaMax lam_i lam_a l l_m
    (-((l_m.natAbs : ℝ) * lam_a / lam_i)) * 4 * dβ * bmax =
      -(l.natAbs : ℝ) * (4 * (dβ / bmax)) := by
  dsimp only
  set bmax := betaMax lam_i lam_a l l_m
  have hb_pos : 0 < bmax := betaMax_pos hlam_i hlam_a hl hlm
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hcoeff : ((l_m.natAbs : ℝ) * lam_a / lam_i) * bmax ^ 2 = (l.natAbs : ℝ) := by
    rw [betaMax_sq hlam_i hlam_a l l_m]
    field_simp [ne_of_gt hlam_i, ne_of_gt hlam_a, ne_of_gt hlm_pos]
  calc
    (-((l_m.natAbs : ℝ) * lam_a / lam_i)) * 4 * dβ * bmax
      = -(((l_m.natAbs : ℝ) * lam_a / lam_i) * bmax ^ 2) * (4 * (dβ / bmax)) := by
          field_simp [ne_of_gt hb_pos]
    _ = -(l.natAbs : ℝ) * (4 * (dβ / bmax)) := by rw [hcoeff]

private lemma logRatio_sub_two_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t) (Set.Ico 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun t : ℝ ↦ 1 / (1 + t) - (-1) / (1 - t) - 2) (convex_Ico 0 1) ?_ (fun t ht ↦ ?_) ?_
  · intro t ht
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id)
        (fun x hx ↦ by dsimp at hx ⊢; linarith [hx.1])
    have h2 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        (fun x hx ↦ by dsimp at hx ⊢; linarith [hx.2])
    have h3 : ContinuousOn (fun x : ℝ ↦ 2 * x) (Set.Ico 0 1) :=
      continuousOn_const.mul continuousOn_id
    exact ((h1.sub h2).sub h3).continuousWithinAt ht
  · rw [interior_Ico] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log ht2
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact ((hd1.sub hd2).sub hd3).hasDerivWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have ht_pos : 0 < t := ht.1
    have h1 : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      field_simp [ne_of_gt h1pt, ne_of_gt h1mt]
      ring
    rw [h1]
    positivity

/-- Positive derivative of the corrected boundary gain ratio $a_r(\Delta\beta)$ with respect to
$\Delta\beta$ on $(0, \beta_{i,\max}^l)$ (`chapters/Sec4_Constellation.tex`, line 155). -/
theorem hasDerivAt_boundaryGainRatio {lam_i lam_a : ℝ}
    (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0)
    {dβ : ℝ} (hdβ_pos : 0 < dβ) (hdβ_lt : dβ < betaMax lam_i lam_a l l_m) :
    let bmax := betaMax lam_i lam_a l l_m
    let ar : ℝ → ℝ := fun x ↦
      (1 + 2 * x / (bmax - x)) ^ (2 * l.natAbs) *
        Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * x * bmax)
    HasDerivAt ar
      (ar dβ * (4 * (l.natAbs : ℝ) * dβ ^ 2 / (bmax * (bmax + dβ) * (bmax - dβ)))) dβ := by
  dsimp only
  set bmax := betaMax lam_i lam_a l l_m
  have hb_pos : 0 < bmax := betaMax_pos hlam_i hlam_a hl hlm
  have hb_sub : 0 < bmax - dβ := sub_pos.mpr hdβ_lt
  have hb_add : 0 < bmax + dβ := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / (bmax - x))
      ((2 * (bmax - dβ) - 2 * dβ * (-1)) / (bmax - dβ) ^ 2) dβ := by
    have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 dβ := by
      simpa using (hasDerivAt_id dβ).const_mul 2
    have hd_den : HasDerivAt (fun x : ℝ ↦ bmax - x) (-1) dβ := by
      simpa using (hasDerivAt_id dβ).const_sub bmax
    simpa using (hd_num.div hd_den (ne_of_gt hb_sub)).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x / (bmax - x)) ^ (2 * l.natAbs))
      (((2 * l.natAbs : ℕ) : ℝ) * (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs - 1) *
        ((2 * (bmax - dβ) - 2 * dβ * (-1)) / (bmax - dβ) ^ 2)) dβ :=
    h1.pow (2 * l.natAbs)
  set c : ℝ := -((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * bmax
  have h3 : HasDerivAt
      (fun x : ℝ ↦ Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * x * bmax))
      (Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax) * c) dβ := by
    have hexp_fn : (fun x : ℝ ↦ Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * x * bmax)) =
        (fun x : ℝ ↦ Real.exp (c * x)) := by
      ext x; dsimp [c]; ring_nf
    rw [hexp_fn]
    have hd_lin : HasDerivAt (fun x : ℝ ↦ c * x) c dβ := by
      simpa using (hasDerivAt_id dβ).const_mul c
    simpa [c, mul_comm, mul_left_comm, mul_assoc] using hd_lin.exp
  have hmul := h2.mul h3
  convert hmul using 1
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hbase_eq : 1 + 2 * dβ / (bmax - dβ) = (bmax + dβ) / (bmax - dβ) := by
    field_simp [ne_of_gt hb_sub]; ring
  have hbase_ne : (bmax + dβ) / (bmax - dβ) ≠ 0 :=
    div_ne_zero (ne_of_gt hb_add) (ne_of_gt hb_sub)
  have hpow_split :
      ((bmax + dβ) / (bmax - dβ)) ^ (2 * l.natAbs) =
        ((bmax + dβ) / (bmax - dβ)) ^ (2 * l.natAbs - 1) * ((bmax + dβ) / (bmax - dβ)) := by
    have hge : 1 ≤ 2 * l.natAbs := by
      have : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl
      omega
    conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ]
  have hc_eq : c = -4 * (l.natAbs : ℝ) / bmax := by
    dsimp [c]
    have hcoeff : ((l_m.natAbs : ℝ) * lam_a / lam_i) * bmax ^ 2 = (l.natAbs : ℝ) := by
      rw [betaMax_sq hlam_i hlam_a l l_m]
      field_simp [ne_of_gt hlam_i, ne_of_gt hlam_a, ne_of_gt hlm_pos]
    calc
      -((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * bmax
        = -(((l_m.natAbs : ℝ) * lam_a / lam_i) * bmax ^ 2) * (4 / bmax) := by
            field_simp [ne_of_gt hb_pos]
      _ = -(l.natAbs : ℝ) * (4 / bmax) := by rw [hcoeff]
      _ = -4 * (l.natAbs : ℝ) / bmax := by ring
  rw [hbase_eq, hpow_split, hc_eq]
  push_cast
  field_simp [ne_of_gt hb_pos, ne_of_gt hb_add, ne_of_gt hb_sub]
  ring

/-- Strict monotonicity of the corrected boundary gain ratio $a_r(\Delta\beta)$ on
$[0, \beta_{i,\max}^l)$ (`chapters/Sec4_Constellation.tex`, line 155: $\partial a_r /
\partial \Delta\beta > 0$). -/
theorem boundaryGainRatio_strictMonoOn {lam_i lam_a : ℝ}
    (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) :
    let bmax := betaMax lam_i lam_a l l_m
    StrictMonoOn
      (fun dβ ↦ (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
        Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax))
      (Set.Ico 0 bmax) := by
  dsimp only
  set bmax := betaMax lam_i lam_a l l_m
  have hb_pos : 0 < bmax := betaMax_pos hlam_i hlam_a hl hlm
  intro dβ₁ hdβ₁ dβ₂ hdβ₂ hlt
  have ht₁_mem : dβ₁ / bmax ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hdβ₁.1 (le_of_lt hb_pos), (div_lt_one hb_pos).mpr hdβ₁.2⟩
  have ht₂_mem : dβ₂ / bmax ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hdβ₂.1 (le_of_lt hb_pos), (div_lt_one hb_pos).mpr hdβ₂.2⟩
  have ht_lt : dβ₁ / bmax < dβ₂ / bmax := div_lt_div_of_pos_right hlt hb_pos
  have hlog_lt := logRatio_sub_two_strictMonoOn ht₁_mem ht₂_mem ht_lt
  have hpos_val : ∀ dβ ∈ Set.Ico 0 bmax,
      0 < (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
        Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax) := by
    intro dβ hdβ
    have hsub : 0 < bmax - dβ := sub_pos.mpr hdβ.2
    have hbase : 0 < 1 + 2 * dβ / (bmax - dβ) := by
      have : 0 ≤ 2 * dβ / (bmax - dβ) := div_nonneg (by linarith [hdβ.1]) (le_of_lt hsub)
      linarith
    exact mul_pos (pow_pos hbase _) (Real.exp_pos _)
  rw [← Real.log_lt_log_iff (hpos_val dβ₁ hdβ₁) (hpos_val dβ₂ hdβ₂)]
  have hlog_eq : ∀ dβ ∈ Set.Ico 0 bmax,
      Real.log ((1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
        Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax)) =
        2 * (l.natAbs : ℝ) *
          (Real.log (1 + dβ / bmax) - Real.log (1 - dβ / bmax) - 2 * (dβ / bmax)) := by
    intro dβ hdβ
    have hsub : 0 < bmax - dβ := sub_pos.mpr hdβ.2
    have ht_lt1 : dβ / bmax < 1 := (div_lt_one hb_pos).mpr hdβ.2
    have h1pt : 0 < 1 + dβ / bmax := by linarith [div_nonneg hdβ.1 (le_of_lt hb_pos)]
    have h1mt : 0 < 1 - dβ / bmax := sub_pos.mpr ht_lt1
    have hbase : 1 + 2 * dβ / (bmax - dβ) = (1 + dβ / bmax) / (1 - dβ / bmax) := by
      field_simp [ne_of_gt hsub, ne_of_gt hb_pos]
      ring
    rw [hbase, boundaryExponent_rewrite hlam_i hlam_a hl hlm dβ]
    rw [Real.log_mul (pow_ne_zero _ (ne_of_gt (div_pos h1pt h1mt))) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp, Real.log_div (ne_of_gt h1pt) (ne_of_gt h1mt)]
    push_cast
    ring
  rw [hlog_eq dβ₁ hdβ₁, hlog_eq dβ₂ hdβ₂]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  exact mul_lt_mul_of_pos_left hlog_lt (by positivity)

/-- Boundary decay asymmetry (line 155): for any $l \neq 0$ and $0 < \Delta\beta <
\beta_{i,\max}^l$, the corrected boundary ratio satisfies $a_r(\Delta\beta) > 1$, confirming
that link gain decays faster on the inner boundary $(0, \beta_{i,\max}^l)$ than on the outer
boundary $(\beta_{i,\max}^l, \infty)$. -/
theorem one_lt_boundaryGainRatio {lam_i lam_a : ℝ}
    (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0)
    {dβ : ℝ} (hdβ_pos : 0 < dβ) (hdβ_lt : dβ < betaMax lam_i lam_a l l_m) :
    let bmax := betaMax lam_i lam_a l l_m
    1 < (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
      Real.exp (-((l_m.natAbs : ℝ) * lam_a / lam_i) * 4 * dβ * bmax) := by
  dsimp only
  set bmax := betaMax lam_i lam_a l l_m
  have hb_pos : 0 < bmax := betaMax_pos hlam_i hlam_a hl hlm
  have hmono := boundaryGainRatio_strictMonoOn hlam_i hlam_a hl hlm
    ⟨le_refl 0, hb_pos⟩ ⟨le_of_lt hdβ_pos, hdβ_lt⟩ hdβ_pos
  simpa using hmono

end Papers.arxiv_2111_02921
