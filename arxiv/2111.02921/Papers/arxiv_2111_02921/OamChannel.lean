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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Laguerre–Gaussian OAM Channel Response and Link Gain

This module formalizes the Laguerre–Gaussian (LG) orbital angular momentum (OAM) beam geometry,
complex channel response, real link gain, inter-mode azimuthal orthogonality, and normalized
radial representation from Section II and Section IV-C of
Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu,
*Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment*
(`arXiv:2111.02921v5`).

## Main declarations

- `Papers.arxiv_2111_02921.beamSpot`: fundamental Gaussian beam spot radius $\omega_i(z)$.
- `Papers.arxiv_2111_02921.curvatureRadius`: wavefront curvature radius $R_i^l(z)$.
- `Papers.arxiv_2111_02921.maxStrengthRadius`: maximum energy strength radius
  $r_{i,\max}^l(z)$.
- `Papers.arxiv_2111_02921.maxStrengthDist`: propagation distance $d_{i,m}^l(z)$.
- `Papers.arxiv_2111_02921.oamChannelResponse`: complex LG-OAM channel response
  $h_i^l(r, \phi, z)$.
- `Papers.arxiv_2111_02921.oamChannelResponse_azimuthal` and
  `Papers.arxiv_2111_02921.oamAzimuthal_inner_integral`: azimuthal factorization
  $h_i^l(r, \phi, z) = h_i^l(r, 0, z) e^{-jl\phi}$ and inter-mode orthogonality.
- `Papers.arxiv_2111_02921.oamLinkGain`: real link gain $g_i^l(r, z) = |h_i^l(r, \phi, z)|^2$.
- `Papers.arxiv_2111_02921.oamLinkGain_radial` and
  `Papers.arxiv_2111_02921.oamLinkGain_radial_zero`: normalized radial representation of
  $g_i^l(\beta r_{a,\max}^{l_m}(z), z)$ for $l \neq 0$ and $l = 0$.
- `Papers.arxiv_2111_02921.betaMax`: dimensionless peak-gain radius $\beta_{i,\max}^l$.

## Source correspondence

- `chapters/Sec2_SystemModel.tex`: Equations `\eqref{equ.OAM_channel_response}` and
  `\eqref{equ.OAM_link_gain}` (lines 19–29).
- `chapters/Sec4_Constellation.tex`: Equation `\eqref{equ.OAM_link_gain_new}` (lines 143–147).

## Formalization Notes

- None in Section II (`\eqref{equ.OAM_channel_response}` and `\eqref{equ.OAM_link_gain}`) or
  `\eqref{equ.OAM_link_gain_new}`; note that for $l = 0$, the degenerate $(r / 0)^0$ power
  convention in `\eqref{equ.OAM_channel_response}`–`\eqref{equ.OAM_link_gain}` is represented
  explicitly as `1`.
-/

@[expose] public section

namespace Papers.arxiv_2111_02921

/-! ### Laguerre–Gaussian Beam Geometry (Section II) -/

/-- Fundamental Gaussian beam spot radius $\omega_i(z) = \omega_i \sqrt{1 + (z / z_R)^2}$ at
axial distance $z$, with beam waist radius $\omega_i$ and Rayleigh distance $z_R$. -/
noncomputable def beamSpot (ω zR z : ℝ) : ℝ :=
  ω * Real.sqrt (1 + (z / zR) ^ 2)

theorem beamSpot_def (ω zR z : ℝ) :
    beamSpot ω zR z = ω * Real.sqrt (1 + (z / zR) ^ 2) := rfl

lemma beamSpot_pos {ω zR : ℝ} (hω : 0 < ω) (z : ℝ) : 0 < beamSpot ω zR z := by
  rw [beamSpot_def]
  exact mul_pos hω (Real.sqrt_pos.mpr (by positivity))

lemma beamSpot_sq (ω zR z : ℝ) :
    (beamSpot ω zR z) ^ 2 = ω ^ 2 * (1 + (z / zR) ^ 2) := by
  rw [beamSpot_def, mul_pow, Real.sq_sqrt (by positivity)]

/-- Wavefront curvature radius $R_i^l(z) = z \left(1 + \left(\frac{\pi \omega_i^2}{\lambda_i z}
\right)^2\right)$ of an LG beam at axial distance $z$. -/
noncomputable def curvatureRadius (ω lam z : ℝ) : ℝ :=
  z * (1 + (Real.pi * ω ^ 2 / (lam * z)) ^ 2)

theorem curvatureRadius_def (ω lam z : ℝ) :
    curvatureRadius ω lam z = z * (1 + (Real.pi * ω ^ 2 / (lam * z)) ^ 2) := rfl

lemma curvatureRadius_ne_zero {ω lam z : ℝ} (hz : z ≠ 0) :
    curvatureRadius ω lam z ≠ 0 := by
  rw [curvatureRadius_def]
  exact mul_ne_zero hz (by positivity)

/-- Radius of the maximum energy strength region
$r_{i,\max}^l(z) = \sqrt{|l|/2} \, \omega_i(z)$. -/
noncomputable def maxStrengthRadius (ω zR : ℝ) (l : ℤ) (z : ℝ) : ℝ :=
  Real.sqrt ((l.natAbs : ℝ) / 2) * beamSpot ω zR z

theorem maxStrengthRadius_def (ω zR : ℝ) (l : ℤ) (z : ℝ) :
    maxStrengthRadius ω zR l z = Real.sqrt ((l.natAbs : ℝ) / 2) * beamSpot ω zR z := rfl

@[simp]
lemma maxStrengthRadius_zero (ω zR z : ℝ) : maxStrengthRadius ω zR 0 z = 0 := by
  simp [maxStrengthRadius_def]

lemma maxStrengthRadius_pos {ω zR : ℝ} (hω : 0 < ω) {l : ℤ} (hl : l ≠ 0) (z : ℝ) :
    0 < maxStrengthRadius ω zR l z := by
  rw [maxStrengthRadius_def]
  have hlpos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (beamSpot_pos hω z)

lemma maxStrengthRadius_sq (ω zR : ℝ) (l : ℤ) (z : ℝ) :
    (maxStrengthRadius ω zR l z) ^ 2 =
      ((l.natAbs : ℝ) / 2) * ω ^ 2 * (1 + (z / zR) ^ 2) := by
  rw [maxStrengthRadius_def, mul_pow, Real.sq_sqrt (by positivity), beamSpot_sq]
  ring

/-- Distance $d_{i,m}^l(z) = \sqrt{(r_{i,\max}^l(z))^2 + z^2}$ from the transmitter aperture
center to the maximum-energy ring at axial distance $z$. -/
noncomputable def maxStrengthDist (ω zR : ℝ) (l : ℤ) (z : ℝ) : ℝ :=
  Real.sqrt ((maxStrengthRadius ω zR l z) ^ 2 + z ^ 2)

theorem maxStrengthDist_def (ω zR : ℝ) (l : ℤ) (z : ℝ) :
    maxStrengthDist ω zR l z = Real.sqrt ((maxStrengthRadius ω zR l z) ^ 2 + z ^ 2) := rfl

lemma maxStrengthDist_pos (ω zR : ℝ) (l : ℤ) {z : ℝ} (hz : z ≠ 0) :
    0 < maxStrengthDist ω zR l z := by
  rw [maxStrengthDist_def]
  apply Real.sqrt_pos.mpr
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  linarith [sq_nonneg (maxStrengthRadius ω zR l z)]

lemma maxStrengthDist_sq (ω zR : ℝ) (l : ℤ) (z : ℝ) :
    (maxStrengthDist ω zR l z) ^ 2 = (maxStrengthRadius ω zR l z) ^ 2 + z ^ 2 := by
  rw [maxStrengthDist_def, Real.sq_sqrt (by positivity)]

/-! ### Complex Channel Response, Orthogonality, and Link Gain (Section II) -/

/-- Complex LG-OAM channel response $h_i^l(r, \phi, z)$ in cylindrical coordinates $(r, \phi, z)$
from Equation `\eqref{equ.OAM_channel_response}`. For $l = 0$, the plane-wave factor
$(r / r_{i,\max}^0)^0$ is defined directly as $1$ without dividing by $0$. -/
noncomputable def oamChannelResponse (zeta lam ω zR : ℝ) (l : ℤ) (r phi z : ℝ) : ℂ :=
  let rmax := maxStrengthRadius ω zR l z
  let dm := maxStrengthDist ω zR l z
  let w := beamSpot ω zR z
  let curv := curvatureRadius ω lam z
  let radPow : ℝ := if l = 0 then 1 else (r / rmax) ^ l.natAbs
  let amp : ℝ := (Real.sqrt zeta * lam / (4 * Real.pi * dm)) *
    radPow * Real.exp ((rmax ^ 2 - r ^ 2) / w ^ 2)
  let phase : ℝ := -(Real.pi * (r ^ 2 - rmax ^ 2) / (lam * curv)) -
    (2 * Real.pi / lam) * dm - (l : ℝ) * phi
  (amp : ℂ) * Complex.exp ((phase : ℂ) * Complex.I)

theorem oamChannelResponse_def (zeta lam ω zR : ℝ) (l : ℤ) (r phi z : ℝ) :
    oamChannelResponse zeta lam ω zR l r phi z =
      let rmax := maxStrengthRadius ω zR l z
      let dm := maxStrengthDist ω zR l z
      let w := beamSpot ω zR z
      let curv := curvatureRadius ω lam z
      let radPow : ℝ := if l = 0 then 1 else (r / rmax) ^ l.natAbs
      let amp : ℝ := (Real.sqrt zeta * lam / (4 * Real.pi * dm)) *
        radPow * Real.exp ((rmax ^ 2 - r ^ 2) / w ^ 2)
      let phase : ℝ := -(Real.pi * (r ^ 2 - rmax ^ 2) / (lam * curv)) -
        (2 * Real.pi / lam) * dm - (l : ℝ) * phi
      (amp : ℂ) * Complex.exp ((phase : ℂ) * Complex.I) := rfl

/-- Azimuthal phase factorization $h_i^l(r, \phi, z) = h_i^l(r, 0, z) e^{-jl\phi}$ from
Section II (`chapters/Sec2_SystemModel.tex`, line 29). -/
theorem oamChannelResponse_azimuthal (zeta lam ω zR : ℝ) (l : ℤ) (r phi z : ℝ) :
    oamChannelResponse zeta lam ω zR l r phi z =
      oamChannelResponse zeta lam ω zR l r 0 z *
        Complex.exp (-((l : ℝ) : ℂ) * (phi : ℂ) * Complex.I) := by
  rw [oamChannelResponse_def, oamChannelResponse_def]
  dsimp only
  rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Inter-mode orthogonality over $\phi \in [0, 2\pi]$ (`chapters/Sec2_SystemModel.tex`, line 29):
distinct OAM modes $l_1 \neq l_2$ have zero inner product integral on any coaxial receiver circle,
and matching modes $l_1 = l_2$ integrate to $2\pi \, h_i^{l_1}(r_1, 0, z_1)
\overline{h_j^{l_2}(r_2, 0, z_2)}$. -/
theorem oamAzimuthal_inner_integral (zeta₁ lam₁ ω₁ r₁ z₁ zeta₂ lam₂ ω₂ r₂ z₂ zR : ℝ)
    (l₁ l₂ : ℤ) :
    (∫ phi in (0 : ℝ)..(2 * Real.pi),
      oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ phi z₁ *
        starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ phi z₂)) =
      if l₁ = l₂ then
        (2 * Real.pi : ℂ) * (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
          starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂))
      else 0 := by
  have hintegrand : ∀ phi : ℝ,
      oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ phi z₁ *
        starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ phi z₂) =
      (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
        starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂)) *
        Complex.exp ((((l₂ - l₁ : ℤ) : ℂ) * Complex.I) * (phi : ℂ)) := by
    intro phi
    rw [oamChannelResponse_azimuthal zeta₁ lam₁ ω₁ zR l₁ r₁ phi z₁,
      oamChannelResponse_azimuthal zeta₂ lam₂ ω₂ zR l₂ r₂ phi z₂,
      map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-((l₂ : ℝ) : ℂ) * (phi : ℂ) * Complex.I) =
        ((l₂ : ℝ) : ℂ) * (phi : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hconj]
    calc
      (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
          Complex.exp (-((l₁ : ℝ) : ℂ) * (phi : ℂ) * Complex.I)) *
          (starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂) *
            Complex.exp (((l₂ : ℝ) : ℂ) * (phi : ℂ) * Complex.I))
        = (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
            starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂)) *
          (Complex.exp (-((l₁ : ℝ) : ℂ) * (phi : ℂ) * Complex.I) *
            Complex.exp (((l₂ : ℝ) : ℂ) * (phi : ℂ) * Complex.I)) := by ring
      _ = (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
            starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂)) *
          Complex.exp ((((l₂ - l₁ : ℤ) : ℂ) * Complex.I) * (phi : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hcongr :
      (∫ phi in (0 : ℝ)..(2 * Real.pi),
        oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ phi z₁ *
          starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ phi z₂)) =
      ∫ phi in (0 : ℝ)..(2 * Real.pi),
        (oamChannelResponse zeta₁ lam₁ ω₁ zR l₁ r₁ 0 z₁ *
          starRingEnd ℂ (oamChannelResponse zeta₂ lam₂ ω₂ zR l₂ r₂ 0 z₂)) *
          Complex.exp ((((l₂ - l₁ : ℤ) : ℂ) * Complex.I) * (phi : ℂ)) :=
    intervalIntegral.integral_congr (fun phi _ ↦ hintegrand phi)
  rw [hcongr, intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  · set c : ℂ := ((l₂ - l₁ : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      apply mul_ne_zero
      · exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
      · exact Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : c * (2 * (Real.pi : ℂ)) =
          ((l₂ - l₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero,
      Complex.exp_zero, hper, sub_self, zero_div]

/-- Real LG-OAM sub-channel link gain $g_i^l(r, z) = |h_i^l(r, \phi, z)|^2$ (for unit antenna
gain $\zeta_i^l = 1$) from Equation `\eqref{equ.OAM_link_gain}`. For $l = 0$, the plane-wave
factor $(r / r_{i,\max}^0)^{2|0|}$ is defined directly as $1$. -/
noncomputable def oamLinkGain (lam ω zR : ℝ) (l : ℤ) (r z : ℝ) : ℝ :=
  let rmax := maxStrengthRadius ω zR l z
  let dm := maxStrengthDist ω zR l z
  let w := beamSpot ω zR z
  let radPow : ℝ := if l = 0 then 1 else (r / rmax) ^ (2 * l.natAbs)
  (lam ^ 2 / ((4 * Real.pi) ^ 2 * dm ^ 2)) *
    radPow * Real.exp (2 * (rmax ^ 2 - r ^ 2) / w ^ 2)

theorem oamLinkGain_def (lam ω zR : ℝ) (l : ℤ) (r z : ℝ) :
    oamLinkGain lam ω zR l r z =
      let rmax := maxStrengthRadius ω zR l z
      let dm := maxStrengthDist ω zR l z
      let w := beamSpot ω zR z
      let radPow : ℝ := if l = 0 then 1 else (r / rmax) ^ (2 * l.natAbs)
      (lam ^ 2 / ((4 * Real.pi) ^ 2 * dm ^ 2)) *
        radPow * Real.exp (2 * (rmax ^ 2 - r ^ 2) / w ^ 2) := rfl

lemma oamLinkGain_nonneg (lam ω zR : ℝ) (l : ℤ) (r z : ℝ) :
    0 ≤ oamLinkGain lam ω zR l r z := by
  rw [oamLinkGain_def]
  dsimp only
  have h1 : 0 ≤ lam ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω zR l z) ^ 2) := by positivity
  have h2 : 0 ≤ (if l = 0 then (1 : ℝ) else (r / maxStrengthRadius ω zR l z) ^ (2 * l.natAbs)) := by
    split_ifs
    · norm_num
    · exact Even.pow_nonneg (even_two_mul _) _
  have h3 : 0 ≤ Real.exp (2 * ((maxStrengthRadius ω zR l z) ^ 2 - r ^ 2) / (beamSpot ω zR z) ^ 2) :=
    le_of_lt (Real.exp_pos _)
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma oamLinkGain_pos {lam ω zR r z : ℝ} (hlam : 0 < lam) (hω : 0 < ω) (hz : z ≠ 0) (l : ℤ)
    (hnonzero : l = 0 ∨ r ≠ 0) :
    0 < oamLinkGain lam ω zR l r z := by
  rw [oamLinkGain_def]
  dsimp only
  have hdm : 0 < maxStrengthDist ω zR l z := maxStrengthDist_pos ω zR l hz
  have h1 : 0 < lam ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω zR l z) ^ 2) := by positivity
  have h3 : 0 < Real.exp (2 * ((maxStrengthRadius ω zR l z) ^ 2 - r ^ 2) / (beamSpot ω zR z) ^ 2) :=
    Real.exp_pos _
  rcases hnonzero with rfl | hr
  · simp only [↓reduceIte, mul_one]
    exact mul_pos h1 h3
  · by_cases hl : l = 0
    · subst hl
      simp only [↓reduceIte, mul_one]
      exact mul_pos h1 h3
    · have hrmax : 0 < maxStrengthRadius ω zR l z := maxStrengthRadius_pos hω hl z
      have hpow : 0 < (r / maxStrengthRadius ω zR l z) ^ (2 * l.natAbs) :=
        Even.pow_pos (even_two_mul _) (div_ne_zero hr (ne_of_gt hrmax))
      simp only [hl, ↓reduceIte]
      exact mul_pos (mul_pos h1 hpow) h3

/-- Squared magnitude of the complex channel response equals the link gain
(`|h_i^l(r, \phi, z)|^2 = g_i^l(r, z)` when $\zeta_i^l = 1$). -/
theorem normSq_oamChannelResponse (lam ω zR : ℝ) (l : ℤ) (r phi z : ℝ) :
    ‖oamChannelResponse 1 lam ω zR l r phi z‖ ^ 2 = oamLinkGain lam ω zR l r z := by
  rw [oamChannelResponse_def, oamLinkGain_def]
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
    sq_abs, Real.sqrt_one, one_mul]
  have hexp : (Real.exp (((maxStrengthRadius ω zR l z) ^ 2 - r ^ 2) / (beamSpot ω zR z) ^ 2)) ^ 2 =
      Real.exp (2 * ((maxStrengthRadius ω zR l z) ^ 2 - r ^ 2) / (beamSpot ω zR z) ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, mul_pow, div_pow, hexp]
  by_cases hl : l = 0
  · simp [hl, mul_pow]
  · simp only [hl, ↓reduceIte]
    rw [← pow_mul, mul_comm l.natAbs 2, mul_pow]

/-! ### Normalized Radial Representation (Section IV-C) -/

private lemma waist_sq_ratio {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR) :
    ω_a ^ 2 / ω_i ^ 2 = lam_a / lam_i := by
  have h1 : Real.pi * ω_i ^ 2 = zR * lam_i := (div_eq_iff (ne_of_gt hlam_i)).mp hzR_i
  have h2 : Real.pi * ω_a ^ 2 = zR * lam_a := (div_eq_iff (ne_of_gt hlam_a)).mp hzR_a
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hωi2 : ω_i ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hω_i)
  field_simp [hpi, hωi2, ne_of_gt hlam_i] at h1 h2 ⊢
  nlinarith [Real.pi_pos]

/-- Normalized radial representation of the link gain at $r = \beta r_{a,\max}^{l_m}(z)$ under
the common Rayleigh distance condition $\pi \omega_i^2 / \lambda_i = z_R = \pi \omega_a^2 /
\lambda_a$ (Equation `\eqref{equ.OAM_link_gain_new}`). -/
theorem oamLinkGain_radial {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) (β z : ℝ) :
    oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z =
      (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * (maxStrengthDist ω_i zR l z) ^ 2)) *
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
        β ^ (2 * l.natAbs) * Real.exp (l.natAbs : ℝ) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) := by
  have hω_ratio := waist_sq_ratio hlam_i hω_i hlam_a hzR_i hzR_a
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  have hrad_sq :
      (maxStrengthRadius ω_a zR l_m z / maxStrengthRadius ω_i zR l z) ^ 2 =
        lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ)) := by
    rw [div_pow, maxStrengthRadius_sq, maxStrengthRadius_sq]
    have h1z : (1 + (z / zR) ^ 2) ≠ 0 := by positivity
    have hωi2 : ω_i ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hω_i)
    calc
      ((l_m.natAbs : ℝ) / 2 * ω_a ^ 2 * (1 + (z / zR) ^ 2)) /
          ((l.natAbs : ℝ) / 2 * ω_i ^ 2 * (1 + (z / zR) ^ 2))
        = (ω_a ^ 2 / ω_i ^ 2) * ((l_m.natAbs : ℝ) / (l.natAbs : ℝ)) := by
            field_simp [h1z, hωi2]
      _ = (lam_a / lam_i) * ((l_m.natAbs : ℝ) / (l.natAbs : ℝ)) := by rw [hω_ratio]
      _ = lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ)) := by ring
  have hpow :
      (β * maxStrengthRadius ω_a zR l_m z / maxStrengthRadius ω_i zR l z) ^ (2 * l.natAbs) =
        (lam_a * (l_m.natAbs : ℝ) / (lam_i * (l.natAbs : ℝ))) ^ l.natAbs *
          β ^ (2 * l.natAbs) := by
    have hrew : β * maxStrengthRadius ω_a zR l_m z / maxStrengthRadius ω_i zR l z =
        (maxStrengthRadius ω_a zR l_m z / maxStrengthRadius ω_i zR l z) * β := by ring
    rw [hrew, mul_pow, pow_mul, hrad_sq, mul_comm]
  have hexp_arg :
      2 * ((maxStrengthRadius ω_i zR l z) ^ 2 - (β * maxStrengthRadius ω_a zR l_m z) ^ 2) /
        (beamSpot ω_i zR z) ^ 2 =
        (l.natAbs : ℝ) + (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) := by
    rw [mul_pow, maxStrengthRadius_sq, maxStrengthRadius_sq, beamSpot_sq]
    have h1z : (1 + (z / zR) ^ 2) ≠ 0 := by positivity
    have hωi2 : ω_i ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hω_i)
    calc
      2 * ((l.natAbs : ℝ) / 2 * ω_i ^ 2 * (1 + (z / zR) ^ 2) -
          β ^ 2 * ((l_m.natAbs : ℝ) / 2 * ω_a ^ 2 * (1 + (z / zR) ^ 2))) /
          (ω_i ^ 2 * (1 + (z / zR) ^ 2))
        = (l.natAbs : ℝ) - (l_m.natAbs : ℝ) * (ω_a ^ 2 / ω_i ^ 2) * β ^ 2 := by
            field_simp [h1z, hωi2]
      _ = (l.natAbs : ℝ) + (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) := by
            rw [hω_ratio]; ring
  rw [oamLinkGain_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hl h)), hpow, hexp_arg, Real.exp_add]
  ring

/-- Normalized radial link gain for the plane-wave mode $l = 0$ at $r = \beta r_{a,\max}^{l_m}(z)$,
showing pure Gaussian radial decay $\exp(-(\lambda_a |l_m| / \lambda_i) \beta^2)$. -/
theorem oamLinkGain_radial_zero {lam_i ω_i lam_a ω_a zR : ℝ}
    (hlam_i : 0 < lam_i) (hω_i : 0 < ω_i) (hlam_a : 0 < lam_a)
    (hzR_i : Real.pi * ω_i ^ 2 / lam_i = zR) (hzR_a : Real.pi * ω_a ^ 2 / lam_a = zR)
    (l_m : ℤ) (β z : ℝ) :
    oamLinkGain lam_i ω_i zR 0 (β * maxStrengthRadius ω_a zR l_m z) z =
      (lam_i ^ 2 / ((4 * Real.pi) ^ 2 * z ^ 2)) *
        Real.exp (-(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2) := by
  have hω_ratio := waist_sq_ratio hlam_i hω_i hlam_a hzR_i hzR_a
  rw [oamLinkGain_def]
  dsimp only
  simp only [↓reduceIte, maxStrengthDist_sq, maxStrengthRadius_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, zero_sub, mul_one]
  have hexp :
      2 * -(β * maxStrengthRadius ω_a zR l_m z) ^ 2 / (beamSpot ω_i zR z) ^ 2 =
        -(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2 := by
    rw [mul_pow, maxStrengthRadius_sq, beamSpot_sq]
    have h1z : (1 + (z / zR) ^ 2) ≠ 0 := by positivity
    have hωi2 : ω_i ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hω_i)
    calc
      2 * -(β ^ 2 * ((l_m.natAbs : ℝ) / 2 * ω_a ^ 2 * (1 + (z / zR) ^ 2))) /
          (ω_i ^ 2 * (1 + (z / zR) ^ 2))
        = -(l_m.natAbs : ℝ) * (ω_a ^ 2 / ω_i ^ 2) * β ^ 2 := by field_simp [h1z, hωi2]
      _ = -(lam_a * (l_m.natAbs : ℝ) / lam_i) * β ^ 2 := by rw [hω_ratio]; ring
  rw [hexp]

/-- Dimensionless maximum-gain normalized radius $\beta_{i,\max}^l =
\sqrt{\frac{\lambda_i |l|}{\lambda_a |l_m|}}$ of mode $l$ on carrier $\lambda_i$. -/
noncomputable def betaMax (lam_i lam_a : ℝ) (l l_m : ℤ) : ℝ :=
  Real.sqrt (lam_i * (l.natAbs : ℝ) / (lam_a * (l_m.natAbs : ℝ)))

theorem betaMax_def (lam_i lam_a : ℝ) (l l_m : ℤ) :
    betaMax lam_i lam_a l l_m =
      Real.sqrt (lam_i * (l.natAbs : ℝ) / (lam_a * (l_m.natAbs : ℝ))) := rfl

lemma betaMax_pos {lam_i lam_a : ℝ} (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    {l l_m : ℤ} (hl : l ≠ 0) (hlm : l_m ≠ 0) : 0 < betaMax lam_i lam_a l l_m := by
  rw [betaMax_def]
  have hl_pos : (0 : ℝ) < l.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hl)
  have hlm_pos : (0 : ℝ) < l_m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hlm)
  exact Real.sqrt_pos.mpr (by positivity)

lemma betaMax_sq {lam_i lam_a : ℝ} (hlam_i : 0 < lam_i) (hlam_a : 0 < lam_a)
    (l l_m : ℤ) :
    (betaMax lam_i lam_a l l_m) ^ 2 = lam_i * (l.natAbs : ℝ) / (lam_a * (l_m.natAbs : ℝ)) := by
  rw [betaMax_def, Real.sq_sqrt (by positivity)]

end Papers.arxiv_2111_02921
