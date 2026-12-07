module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Jun Wang, Yuanwei Liu, Xin Sun,
Anna Li, and Bo Ai, "A Joint Design for STAR-RIS enhanced NOMA-CoMP Networks: A
Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design", arXiv:2105.00404 (v3),
https://arxiv.org/abs/2105.00404. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# System Model for STAR-RIS Enhanced NOMA-CoMP Networks

This module formalizes the channel, path-loss, and Rician fading primitives from Section II
("System Model", Subsection II-A, lines 78–158) of Tianwei Hou, Jun Wang, Yuanwei Liu, Xin Sun,
Anna Li, and Bo Ai, *A Joint Design for STAR-RIS enhanced NOMA-CoMP Networks: A
Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design*
(`STAR_RIS_CoMP_SSEC_letter.tex`, `arXiv:2105.00404v3`).

## Main declarations

- `Papers.arxiv_2105_00404.rayleighFadingPdf`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_def`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_pos`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_nonneg`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_zero`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_antitone`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_le_one`,
  `Papers.arxiv_2105_00404.integrableOn_rayleighFadingPdf_Ioi`,
  `Papers.arxiv_2105_00404.integral_rayleighFadingPdf_Ioi`: standard exponential PDF for Rayleigh
  channel power gains, positivity, monotonicity, integrability, and unit integral on $(0, \infty)$.
- `Papers.arxiv_2105_00404.directPathLoss`, `Papers.arxiv_2105_00404.directPathLoss_def`,
  `Papers.arxiv_2105_00404.directPathLoss_pos`,
  `Papers.arxiv_2105_00404.directPathLoss_nonneg`,
  `Papers.arxiv_2105_00404.directPathLoss_one`,
  `Papers.arxiv_2105_00404.directPathLoss_zero_exp`,
  `Papers.arxiv_2105_00404.directPathLoss_anti_dist`,
  `Papers.arxiv_2105_00404.directPathLoss_strictAnti_exp`: single-hop large-scale path loss
  $d^{-\alpha}$ and its monotonicity in distance and exponent.
- `Papers.arxiv_2105_00404.interCellInterferenceLink`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_def`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_zero_left`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_one_dist`,
  `Papers.arxiv_2105_00404.norm_interCellInterferenceLink`: inter-cell interference channel
  $w d^{-\alpha_4}$ and its Euclidean norm.
- `Papers.arxiv_2105_00404.bsToRisColMatrix`,
  `Papers.arxiv_2105_00404.bsToRisColMatrix_def`,
  `Papers.arxiv_2105_00404.bsToRisColMatrix_apply`,
  `Papers.arxiv_2105_00404.risToUserRowMatrix`,
  `Papers.arxiv_2105_00404.risToUserRowMatrix_def`,
  `Papers.arxiv_2105_00404.risToUserRowMatrix_apply`: $L \times 1$ BS-to-RIS column matrix and
  $1 \times L$ RIS-to-user row matrix constructors.
- `Papers.arxiv_2105_00404.ricianLosWeight`, `Papers.arxiv_2105_00404.ricianNlosWeight`,
  `Papers.arxiv_2105_00404.ricianLosWeight_def`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_def`,
  `Papers.arxiv_2105_00404.ricianLosWeight_nonneg`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_nonneg`,
  `Papers.arxiv_2105_00404.ricianLosWeight_zero`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_zero`,
  `Papers.arxiv_2105_00404.sq_ricianLosWeight_add_sq_ricianNlosWeight`,
  `Papers.arxiv_2105_00404.ricianChannelGain`,
  `Papers.arxiv_2105_00404.ricianChannelGain_def`,
  `Papers.arxiv_2105_00404.ricianChannelGain_zero`,
  `Papers.arxiv_2105_00404.ricianWeightedEnergy_eq_one`,
  `Papers.arxiv_2105_00404.ricianChannelVec`, `Papers.arxiv_2105_00404.ricianChannelVec_def`,
  `Papers.arxiv_2105_00404.ricianChannelVec_apply`: Rician LoS/NLoS weights, unit-energy
  conservation, and elementwise Rician channel vectors for reflected and transmitted RIS links.
- `Papers.arxiv_2105_00404.cascadedPathLoss`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_def`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_eq_mul_directPathLoss`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_pos`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_nonneg`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_one_one`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_zero_exp`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_strictAnti_alpha2`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_strictAnti_alpha3`: cascaded BS-RIS-user large-scale
  path loss $d_{\mathrm{BR}}^{-\alpha_2} d_{\mathrm{RU}}^{-\alpha_3}$ and exponent strict
  antitonicity.
- `Papers.arxiv_2105_00404.pathLossRatioSqrt`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_def`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_pos`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_nonneg`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_zero_left`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_zero_right`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_one_one`,
  `Papers.arxiv_2105_00404.sq_pathLossRatioSqrt`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_strictMono_alpha2`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_strictMono_alpha3`: square-root path-loss ratio
  $\sqrt{\varepsilon_{\mathrm{direct}} / \varepsilon_{\mathrm{cascaded}}}$ and its strict
  monotonicity in the cascaded path-loss exponents.

## Source correspondence

Source file: `STAR_RIS_CoMP_SSEC_letter.tex` (`arXiv:2105.00404v3`,
Section II, lines 78–158):

- Eq. (1) (`STAR_RIS_CoMP_SSEC_letter.tex:96–99`):
  `Papers.arxiv_2105_00404.rayleighFadingPdf`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_def`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_pos`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_nonneg`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_zero`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_antitone`,
  `Papers.arxiv_2105_00404.rayleighFadingPdf_le_one`,
  `Papers.arxiv_2105_00404.integrableOn_rayleighFadingPdf_Ioi`,
  `Papers.arxiv_2105_00404.integral_rayleighFadingPdf_Ioi`.
- Eq. (2) (`STAR_RIS_CoMP_SSEC_letter.tex:101–105`):
  `Papers.arxiv_2105_00404.directPathLoss`, `Papers.arxiv_2105_00404.directPathLoss_def`,
  `Papers.arxiv_2105_00404.directPathLoss_pos`,
  `Papers.arxiv_2105_00404.directPathLoss_nonneg`,
  `Papers.arxiv_2105_00404.directPathLoss_one`,
  `Papers.arxiv_2105_00404.directPathLoss_zero_exp`,
  `Papers.arxiv_2105_00404.directPathLoss_anti_dist`,
  `Papers.arxiv_2105_00404.directPathLoss_strictAnti_exp`.
- Eq. (3) (`STAR_RIS_CoMP_SSEC_letter.tex:107–111`):
  `Papers.arxiv_2105_00404.interCellInterferenceLink`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_def`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_zero_left`,
  `Papers.arxiv_2105_00404.interCellInterferenceLink_one_dist`,
  `Papers.arxiv_2105_00404.norm_interCellInterferenceLink`.
- Eq. (4) (`STAR_RIS_CoMP_SSEC_letter.tex:113–121`):
  `Papers.arxiv_2105_00404.bsToRisColMatrix`,
  `Papers.arxiv_2105_00404.bsToRisColMatrix_def`,
  `Papers.arxiv_2105_00404.bsToRisColMatrix_apply`.
- Eqs. (5)–(6) (`STAR_RIS_CoMP_SSEC_letter.tex:123–134`; source subscript $r_{l,c,l}$ in
  Eq. (6) denotes $r_{1,c,l}$):
  `Papers.arxiv_2105_00404.risToUserRowMatrix`,
  `Papers.arxiv_2105_00404.risToUserRowMatrix_def`,
  `Papers.arxiv_2105_00404.risToUserRowMatrix_apply`,
  `Papers.arxiv_2105_00404.ricianLosWeight`, `Papers.arxiv_2105_00404.ricianNlosWeight`,
  `Papers.arxiv_2105_00404.ricianLosWeight_def`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_def`,
  `Papers.arxiv_2105_00404.ricianLosWeight_nonneg`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_nonneg`,
  `Papers.arxiv_2105_00404.ricianLosWeight_zero`,
  `Papers.arxiv_2105_00404.ricianNlosWeight_zero`,
  `Papers.arxiv_2105_00404.sq_ricianLosWeight_add_sq_ricianNlosWeight`,
  `Papers.arxiv_2105_00404.ricianChannelGain`,
  `Papers.arxiv_2105_00404.ricianChannelGain_def`,
  `Papers.arxiv_2105_00404.ricianChannelGain_zero`,
  `Papers.arxiv_2105_00404.ricianWeightedEnergy_eq_one`,
  `Papers.arxiv_2105_00404.ricianChannelVec`, `Papers.arxiv_2105_00404.ricianChannelVec_def`,
  `Papers.arxiv_2105_00404.ricianChannelVec_apply`.
- Eq. (7) (`STAR_RIS_CoMP_SSEC_letter.tex:136–140`):
  `Papers.arxiv_2105_00404.cascadedPathLoss`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_def`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_eq_mul_directPathLoss`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_pos`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_nonneg`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_one_one`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_zero_exp`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_strictAnti_alpha2`,
  `Papers.arxiv_2105_00404.cascadedPathLoss_strictAnti_alpha3`.
- Eqs. (8)–(9) (`STAR_RIS_CoMP_SSEC_letter.tex:142–152`):
  `Papers.arxiv_2105_00404.risToUserRowMatrix`,
  `Papers.arxiv_2105_00404.ricianChannelGain`,
  `Papers.arxiv_2105_00404.ricianChannelVec`.
- Eq. (10) (`STAR_RIS_CoMP_SSEC_letter.tex:153–157`; source places `=` inside subscript
  `\varepsilon_{1,\mathrm{T},c =}` for $\varepsilon_{1,\mathrm{T},c} =$), together with the
  path-loss ratio underlying element-count feasibility:
  `Papers.arxiv_2105_00404.cascadedPathLoss`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_def`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_pos`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_nonneg`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_zero_left`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_zero_right`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_one_one`,
  `Papers.arxiv_2105_00404.sq_pathLossRatioSqrt`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_strictMono_alpha2`,
  `Papers.arxiv_2105_00404.pathLossRatioSqrt_strictMono_alpha3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_00404

/-! ### Rayleigh fading channel power gain PDF -/

/-- Standard unit-rate exponential probability density function `x ↦ Real.exp (-x)` modeling
Rayleigh fading channel power gains on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def rayleighFadingPdf (x : ℝ) : ℝ :=
  Real.exp (-x)

/-- Definitional unfolding of `rayleighFadingPdf`. -/
theorem rayleighFadingPdf_def (x : ℝ) : rayleighFadingPdf x = Real.exp (-x) := by
  rw [rayleighFadingPdf]

/-- The Rayleigh fading power gain PDF is strictly positive everywhere on `ℝ`. -/
theorem rayleighFadingPdf_pos (x : ℝ) : 0 < rayleighFadingPdf x :=
  Real.exp_pos (-x)

/-- The Rayleigh fading power gain PDF is nonnegative everywhere on `ℝ`. -/
theorem rayleighFadingPdf_nonneg (x : ℝ) : 0 ≤ rayleighFadingPdf x :=
  (rayleighFadingPdf_pos x).le

/-- Value of the Rayleigh fading power gain PDF at `0`. -/
@[simp, grind =]
theorem rayleighFadingPdf_zero : rayleighFadingPdf 0 = 1 := by
  simp [rayleighFadingPdf_def]

/-- The Rayleigh fading power gain PDF is antitone on `ℝ`. -/
theorem rayleighFadingPdf_antitone : Antitone rayleighFadingPdf := by
  intro a b hab
  rw [rayleighFadingPdf_def, rayleighFadingPdf_def]
  exact Real.exp_le_exp.mpr (neg_le_neg hab)

/-- On `[0, ∞)`, the Rayleigh fading power gain PDF is bounded above by `1`. -/
theorem rayleighFadingPdf_le_one {x : ℝ} (hx : 0 ≤ x) : rayleighFadingPdf x ≤ 1 :=
  rayleighFadingPdf_zero ▸ rayleighFadingPdf_antitone hx

/-- The Rayleigh fading power gain PDF is integrable on `(0, ∞)`. -/
theorem integrableOn_rayleighFadingPdf_Ioi :
    MeasureTheory.IntegrableOn rayleighFadingPdf (Set.Ioi (0 : ℝ)) := by
  simpa only [funext rayleighFadingPdf_def] using integrableOn_exp_neg_Ioi 0

/-- The Rayleigh fading power gain PDF integrates to `1` over `(0, ∞)`. -/
theorem integral_rayleighFadingPdf_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), rayleighFadingPdf x = 1 := by
  simpa only [rayleighFadingPdf_def] using integral_exp_neg_Ioi_zero

/-! ### Direct path loss and inter-cell interference links -/

/-- Large-scale power-law path loss `d ^ (-α)` for link distance `d` and path-loss exponent `α`. -/
@[nolint defsWithUnderscore]
noncomputable def directPathLoss (d α : ℝ) : ℝ :=
  d ^ (-α)

/-- Definitional unfolding of `directPathLoss`. -/
theorem directPathLoss_def (d α : ℝ) : directPathLoss d α = d ^ (-α) := by
  rfl

/-- Direct path loss is strictly positive for strictly positive distance `d`. -/
theorem directPathLoss_pos {d : ℝ} (hd : 0 < d) (α : ℝ) : 0 < directPathLoss d α :=
  Real.rpow_pos_of_pos hd (-α)

/-- Direct path loss is nonnegative for nonnegative distance `d`. -/
theorem directPathLoss_nonneg {d : ℝ} (hd : 0 ≤ d) (α : ℝ) : 0 ≤ directPathLoss d α :=
  Real.rpow_nonneg hd (-α)

/-- Direct path loss at unit distance `d = 1` equals `1`. -/
@[simp, grind =]
theorem directPathLoss_one (α : ℝ) : directPathLoss 1 α = 1 := by
  rw [directPathLoss_def, Real.one_rpow]

/-- Direct path loss with zero path-loss exponent equals `1`. -/
@[simp, grind =]
theorem directPathLoss_zero_exp (d : ℝ) : directPathLoss d 0 = 1 := by
  rw [directPathLoss_def, neg_zero, Real.rpow_zero]

/-- Direct path loss is antitone in distance for positive distances and nonnegative exponents. -/
theorem directPathLoss_anti_dist {d₁ d₂ α : ℝ} (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hα : 0 ≤ α) :
    directPathLoss d₂ α ≤ directPathLoss d₁ α := by
  rw [directPathLoss_def, directPathLoss_def]
  exact Real.rpow_le_rpow_of_nonpos hd₁ hd (neg_nonpos.mpr hα)

/-- Direct path loss is strictly antitone in the path-loss exponent when `1 < d`. -/
theorem directPathLoss_strictAnti_exp {d α₁ α₂ : ℝ} (hd : 1 < d) (hα : α₁ < α₂) :
    directPathLoss d α₂ < directPathLoss d α₁ := by
  rw [directPathLoss_def, directPathLoss_def]
  exact Real.rpow_lt_rpow_of_exponent_lt hd (neg_lt_neg hα)

/-- Inter-cell interference link gain `w * d ^ (-α₄)` combining complex small-scale fading `w`
with large-scale path loss at distance `d` and exponent `α₄`. -/
noncomputable def interCellInterferenceLink (w : ℂ) (d α₄ : ℝ) : ℂ :=
  w * (directPathLoss d α₄ : ℂ)

/-- Definitional unfolding of `interCellInterferenceLink`. -/
theorem interCellInterferenceLink_def (w : ℂ) (d α₄ : ℝ) :
    interCellInterferenceLink w d α₄ = w * (directPathLoss d α₄ : ℂ) := by
  rfl

/-- Zero small-scale fading yields zero inter-cell interference link gain. -/
@[simp, grind =]
theorem interCellInterferenceLink_zero_left (d α₄ : ℝ) :
    interCellInterferenceLink 0 d α₄ = 0 := by
  simp [interCellInterferenceLink_def]

/-- At unit distance `d = 1`, the inter-cell interference link reduces to `w`. -/
@[simp, grind =]
theorem interCellInterferenceLink_one_dist (w : ℂ) (α₄ : ℝ) :
    interCellInterferenceLink w 1 α₄ = w := by
  simp [interCellInterferenceLink_def]

/-- Magnitude of the inter-cell interference link gain for nonnegative distance `d`. -/
theorem norm_interCellInterferenceLink (w : ℂ) {d : ℝ} (hd : 0 ≤ d) (α₄ : ℝ) :
    ‖interCellInterferenceLink w d α₄‖ = ‖w‖ * directPathLoss d α₄ := by
  rw [interCellInterferenceLink_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (directPathLoss_nonneg hd α₄)]

/-! ### BS-to-RIS and RIS-to-user matrix vectors and Rician fading -/

/-- Column matrix representation (`L × 1`) of a length-`L` BS-to-RIS small-scale channel vector. -/
def bsToRisColMatrix {L : ℕ} (h : Fin L → ℂ) : Matrix (Fin L) (Fin 1) ℂ :=
  Matrix.of fun l _ ↦ h l

/-- Definitional unfolding of `bsToRisColMatrix`. -/
theorem bsToRisColMatrix_def {L : ℕ} (h : Fin L → ℂ) :
    bsToRisColMatrix h = Matrix.of fun l _ ↦ h l := by
  rfl

/-- Entry evaluation for the BS-to-RIS column matrix. -/
@[simp, grind =]
theorem bsToRisColMatrix_apply {L : ℕ} (h : Fin L → ℂ) (l : Fin L) (i : Fin 1) :
    bsToRisColMatrix h l i = h l := by
  rfl

/-- Row matrix representation (`1 × L`) of a length-`L` RIS-to-user reflected or transmitted
small-scale channel vector. -/
def risToUserRowMatrix {L : ℕ} (r : Fin L → ℂ) : Matrix (Fin 1) (Fin L) ℂ :=
  Matrix.of fun _ l ↦ r l

/-- Definitional unfolding of `risToUserRowMatrix`. -/
theorem risToUserRowMatrix_def {L : ℕ} (r : Fin L → ℂ) :
    risToUserRowMatrix r = Matrix.of fun _ l ↦ r l := by
  rfl

/-- Entry evaluation for the RIS-to-user row matrix. -/
@[simp, grind =]
theorem risToUserRowMatrix_apply {L : ℕ} (r : Fin L → ℂ) (i : Fin 1) (l : Fin L) :
    risToUserRowMatrix r i l = r l := by
  rfl

/-- Line-of-sight amplitude weight `√(K / (K + 1))` for Rician fading with factor `K`. -/
noncomputable def ricianLosWeight (K : ℝ) : ℝ :=
  Real.sqrt (K / (K + 1))

/-- Non-line-of-sight amplitude weight `√(1 / (K + 1))` for Rician fading with factor `K`. -/
noncomputable def ricianNlosWeight (K : ℝ) : ℝ :=
  Real.sqrt (1 / (K + 1))

/-- Definitional unfolding of `ricianLosWeight`. -/
theorem ricianLosWeight_def (K : ℝ) : ricianLosWeight K = Real.sqrt (K / (K + 1)) := by
  rfl

/-- Definitional unfolding of `ricianNlosWeight`. -/
theorem ricianNlosWeight_def (K : ℝ) : ricianNlosWeight K = Real.sqrt (1 / (K + 1)) := by
  rfl

/-- The Rician LoS weight is always nonnegative. -/
theorem ricianLosWeight_nonneg (K : ℝ) : 0 ≤ ricianLosWeight K :=
  Real.sqrt_nonneg _

/-- The Rician NLoS weight is always nonnegative. -/
theorem ricianNlosWeight_nonneg (K : ℝ) : 0 ≤ ricianNlosWeight K :=
  Real.sqrt_nonneg _

/-- When the Rician factor `K` is `0`, the LoS weight vanishes. -/
@[simp, grind =]
theorem ricianLosWeight_zero : ricianLosWeight 0 = 0 := by
  simp [ricianLosWeight_def]

/-- When the Rician factor `K` is `0`, the NLoS weight equals `1`. -/
@[simp, grind =]
theorem ricianNlosWeight_zero : ricianNlosWeight 0 = 1 := by
  simp [ricianNlosWeight_def]

/-- For nonnegative Rician factor `K`, the squared LoS and NLoS weights sum to `1`. -/
theorem sq_ricianLosWeight_add_sq_ricianNlosWeight {K : ℝ} (hK : 0 ≤ K) :
    ricianLosWeight K ^ 2 + ricianNlosWeight K ^ 2 = 1 := by
  have hden : 0 < K + 1 := by linarith
  rw [ricianLosWeight_def, ricianNlosWeight_def,
    Real.sq_sqrt (div_nonneg hK hden.le),
    Real.sq_sqrt (div_nonneg zero_le_one hden.le),
    ← add_div, div_self hden.ne']

/-- Rician fading channel gain combining LoS and NLoS components with weights determined by `K`. -/
noncomputable def ricianChannelGain (K : ℝ) (gLos gNlos : ℂ) : ℂ :=
  (ricianLosWeight K : ℂ) * gLos + (ricianNlosWeight K : ℂ) * gNlos

/-- Definitional unfolding of `ricianChannelGain`. -/
theorem ricianChannelGain_def (K : ℝ) (gLos gNlos : ℂ) :
    ricianChannelGain K gLos gNlos =
      (ricianLosWeight K : ℂ) * gLos + (ricianNlosWeight K : ℂ) * gNlos := by
  rfl

/-- For `K = 0` (pure NLoS), the Rician channel gain reduces to the NLoS component. -/
@[simp, grind =]
theorem ricianChannelGain_zero (gLos gNlos : ℂ) : ricianChannelGain 0 gLos gNlos = gNlos := by
  simp [ricianChannelGain_def]

/-- Weighted energy conservation for normalized LoS and NLoS components under `0 ≤ K`. -/
theorem ricianWeightedEnergy_eq_one {K : ℝ} (hK : 0 ≤ K) {gLos gNlos : ℂ}
    (hLos : ‖gLos‖ = 1) (hNlos : ‖gNlos‖ = 1) :
    ricianLosWeight K ^ 2 * ‖gLos‖ ^ 2 + ricianNlosWeight K ^ 2 * ‖gNlos‖ ^ 2 = 1 := by
  rw [hLos, hNlos]
  simpa only [one_pow, mul_one] using sq_ricianLosWeight_add_sq_ricianNlosWeight hK

/-- Elementwise Rician fading channel vector across `L` RIS elements. -/
noncomputable def ricianChannelVec {L : ℕ} (K : ℝ) (gLos gNlos : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ ricianChannelGain K (gLos l) (gNlos l)

/-- Definitional unfolding of `ricianChannelVec`. -/
theorem ricianChannelVec_def {L : ℕ} (K : ℝ) (gLos gNlos : Fin L → ℂ) :
    ricianChannelVec K gLos gNlos = fun l ↦ ricianChannelGain K (gLos l) (gNlos l) := by
  rfl

/-- Coordinatewise evaluation of `ricianChannelVec`. -/
@[simp, grind =]
theorem ricianChannelVec_apply {L : ℕ} (K : ℝ) (gLos gNlos : Fin L → ℂ) (l : Fin L) :
    ricianChannelVec K gLos gNlos l = ricianChannelGain K (gLos l) (gNlos l) := by
  rfl

/-! ### Cascaded path loss and path-loss square-root ratio -/

/-- Cascaded BS-RIS-user large-scale path loss `dBsRis ^ (-α₂) * dRisUser ^ (-α₃)`. -/
noncomputable def cascadedPathLoss (dBsRis α₂ dRisUser α₃ : ℝ) : ℝ :=
  dBsRis ^ (-α₂) * dRisUser ^ (-α₃)

/-- Definitional unfolding of `cascadedPathLoss`. -/
theorem cascadedPathLoss_def (dBsRis α₂ dRisUser α₃ : ℝ) :
    cascadedPathLoss dBsRis α₂ dRisUser α₃ = dBsRis ^ (-α₂) * dRisUser ^ (-α₃) := by
  rfl

/-- Product decomposition of `cascadedPathLoss` in terms of `directPathLoss`. -/
theorem cascadedPathLoss_eq_mul_directPathLoss (dBsRis α₂ dRisUser α₃ : ℝ) :
    cascadedPathLoss dBsRis α₂ dRisUser α₃ =
      directPathLoss dBsRis α₂ * directPathLoss dRisUser α₃ := by
  rfl

/-- Cascaded path loss is strictly positive for strictly positive hop distances. -/
theorem cascadedPathLoss_pos {dBsRis dRisUser : ℝ} (h₁ : 0 < dBsRis) (h₂ : 0 < dRisUser)
    (α₂ α₃ : ℝ) : 0 < cascadedPathLoss dBsRis α₂ dRisUser α₃ := by
  rw [cascadedPathLoss_eq_mul_directPathLoss]
  exact mul_pos (directPathLoss_pos h₁ α₂) (directPathLoss_pos h₂ α₃)

/-- Cascaded path loss is nonnegative for nonnegative hop distances. -/
theorem cascadedPathLoss_nonneg {dBsRis dRisUser : ℝ} (h₁ : 0 ≤ dBsRis) (h₂ : 0 ≤ dRisUser)
    (α₂ α₃ : ℝ) : 0 ≤ cascadedPathLoss dBsRis α₂ dRisUser α₃ := by
  rw [cascadedPathLoss_eq_mul_directPathLoss]
  exact mul_nonneg (directPathLoss_nonneg h₁ α₂) (directPathLoss_nonneg h₂ α₃)

/-- Cascaded path loss at unit hop distances equals `1`. -/
@[simp, grind =]
theorem cascadedPathLoss_one_one (α₂ α₃ : ℝ) : cascadedPathLoss 1 α₂ 1 α₃ = 1 := by
  simp [cascadedPathLoss_eq_mul_directPathLoss]

/-- Cascaded path loss with zero path-loss exponents equals `1`. -/
@[simp, grind =]
theorem cascadedPathLoss_zero_exp (dBsRis dRisUser : ℝ) :
    cascadedPathLoss dBsRis 0 dRisUser 0 = 1 := by
  simp [cascadedPathLoss_eq_mul_directPathLoss]

/-- Cascaded path loss is strictly antitone in the BS-RIS path-loss exponent `α₂` when
`1 < dBsRis` and `0 < dRisUser`. -/
theorem cascadedPathLoss_strictAnti_alpha2 {dBsRis dRisUser α₂ α₂' α₃ : ℝ}
    (h₁ : 1 < dBsRis) (h₂ : 0 < dRisUser) (hα : α₂ < α₂') :
    cascadedPathLoss dBsRis α₂' dRisUser α₃ < cascadedPathLoss dBsRis α₂ dRisUser α₃ := by
  rw [cascadedPathLoss_eq_mul_directPathLoss, cascadedPathLoss_eq_mul_directPathLoss]
  exact mul_lt_mul_of_pos_right (directPathLoss_strictAnti_exp h₁ hα) (directPathLoss_pos h₂ α₃)

/-- Cascaded path loss is strictly antitone in the RIS-user path-loss exponent `α₃` when
`0 < dBsRis` and `1 < dRisUser`. -/
theorem cascadedPathLoss_strictAnti_alpha3 {dBsRis dRisUser α₂ α₃ α₃' : ℝ}
    (h₁ : 0 < dBsRis) (h₂ : 1 < dRisUser) (hα : α₃ < α₃') :
    cascadedPathLoss dBsRis α₂ dRisUser α₃' < cascadedPathLoss dBsRis α₂ dRisUser α₃ := by
  rw [cascadedPathLoss_eq_mul_directPathLoss, cascadedPathLoss_eq_mul_directPathLoss]
  exact mul_lt_mul_of_pos_left (directPathLoss_strictAnti_exp h₂ hα) (directPathLoss_pos h₁ α₂)

/-- Square root of the path-loss ratio `√(εDirect / εCascaded)`. -/
noncomputable def pathLossRatioSqrt (εDirect εCascaded : ℝ) : ℝ :=
  Real.sqrt (εDirect / εCascaded)

/-- Definitional unfolding of `pathLossRatioSqrt`. -/
theorem pathLossRatioSqrt_def (εDirect εCascaded : ℝ) :
    pathLossRatioSqrt εDirect εCascaded = Real.sqrt (εDirect / εCascaded) := by
  rfl

/-- The path-loss ratio square root is strictly positive when both path losses are strictly
positive. -/
theorem pathLossRatioSqrt_pos {εDirect εCascaded : ℝ} (h₁ : 0 < εDirect) (h₂ : 0 < εCascaded) :
    0 < pathLossRatioSqrt εDirect εCascaded := by
  rw [pathLossRatioSqrt_def]
  exact Real.sqrt_pos.mpr (div_pos h₁ h₂)

/-- The path-loss ratio square root is always nonnegative. -/
theorem pathLossRatioSqrt_nonneg (εDirect εCascaded : ℝ) :
    0 ≤ pathLossRatioSqrt εDirect εCascaded := by
  rw [pathLossRatioSqrt_def]
  exact Real.sqrt_nonneg _

/-- Zero direct path loss gives zero path-loss ratio square root. -/
@[simp, grind =]
theorem pathLossRatioSqrt_zero_left (εCascaded : ℝ) : pathLossRatioSqrt 0 εCascaded = 0 := by
  simp [pathLossRatioSqrt_def]

/-- Zero cascaded path loss gives zero path-loss ratio square root (totalized division). -/
@[simp, grind =]
theorem pathLossRatioSqrt_zero_right (εDirect : ℝ) : pathLossRatioSqrt εDirect 0 = 0 := by
  simp [pathLossRatioSqrt_def]

/-- Unit path losses give unit path-loss ratio square root. -/
@[simp, grind =]
theorem pathLossRatioSqrt_one_one : pathLossRatioSqrt 1 1 = 1 := by
  simp [pathLossRatioSqrt_def]

/-- Squaring `pathLossRatioSqrt` recovers `εDirect / εCascaded` when both path losses are
nonnegative (including the totalized zero-denominator case `0 = 0`). -/
theorem sq_pathLossRatioSqrt {εDirect εCascaded : ℝ} (h₁ : 0 ≤ εDirect) (h₂ : 0 ≤ εCascaded) :
    pathLossRatioSqrt εDirect εCascaded ^ 2 = εDirect / εCascaded := by
  rw [pathLossRatioSqrt_def]
  exact Real.sq_sqrt (div_nonneg h₁ h₂)

/-- `pathLossRatioSqrt` is strictly monotone in the BS-RIS path-loss exponent `α₂` when
`0 < dInt`, `1 < dBsRis`, and `0 < dRisUser`. -/
theorem pathLossRatioSqrt_strictMono_alpha2 {dInt α₄ dBsRis α₂ α₂' dRisUser α₃ : ℝ}
    (hdInt : 0 < dInt) (hdBs : 1 < dBsRis) (hdUser : 0 < dRisUser) (hα : α₂ < α₂') :
    pathLossRatioSqrt (directPathLoss dInt α₄) (cascadedPathLoss dBsRis α₂ dRisUser α₃) <
      pathLossRatioSqrt (directPathLoss dInt α₄) (cascadedPathLoss dBsRis α₂' dRisUser α₃) := by
  rw [pathLossRatioSqrt_def, pathLossRatioSqrt_def]
  refine Real.sqrt_lt_sqrt
    (div_nonneg (directPathLoss_nonneg hdInt.le α₄)
      (cascadedPathLoss_nonneg (zero_lt_one.trans hdBs).le hdUser.le α₂ α₃)) ?_
  exact div_lt_div_of_pos_left (directPathLoss_pos hdInt α₄)
    (cascadedPathLoss_pos (zero_lt_one.trans hdBs) hdUser α₂' α₃)
    (cascadedPathLoss_strictAnti_alpha2 hdBs hdUser hα)

/-- `pathLossRatioSqrt` is strictly monotone in the RIS-user path-loss exponent `α₃` when
`0 < dInt`, `0 < dBsRis`, and `1 < dRisUser`. -/
theorem pathLossRatioSqrt_strictMono_alpha3 {dInt α₄ dBsRis α₂ dRisUser α₃ α₃' : ℝ}
    (hdInt : 0 < dInt) (hdBs : 0 < dBsRis) (hdUser : 1 < dRisUser) (hα : α₃ < α₃') :
    pathLossRatioSqrt (directPathLoss dInt α₄) (cascadedPathLoss dBsRis α₂ dRisUser α₃) <
      pathLossRatioSqrt (directPathLoss dInt α₄) (cascadedPathLoss dBsRis α₂ dRisUser α₃') := by
  rw [pathLossRatioSqrt_def, pathLossRatioSqrt_def]
  refine Real.sqrt_lt_sqrt
    (div_nonneg (directPathLoss_nonneg hdInt.le α₄)
      (cascadedPathLoss_nonneg hdBs.le (zero_lt_one.trans hdUser).le α₂ α₃)) ?_
  exact div_lt_div_of_pos_left (directPathLoss_pos hdInt α₄)
    (cascadedPathLoss_pos hdBs (zero_lt_one.trans hdUser) α₂ α₃')
    (cascadedPathLoss_strictAnti_alpha3 hdBs hdUser hα)

attribute [nolint defsWithUnderscore]
  interCellInterferenceLink
  bsToRisColMatrix
  risToUserRowMatrix
  ricianLosWeight
  ricianNlosWeight
  ricianChannelGain
  ricianChannelVec
  cascadedPathLoss
  pathLossRatioSqrt

end Papers.arxiv_2105_00404
