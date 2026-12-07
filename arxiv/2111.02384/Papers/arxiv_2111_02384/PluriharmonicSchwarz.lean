module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2111_02384.HilbertHalfSpace

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pluriharmonic Boundary Schwarz Lemmas in Hilbert and Banach Spaces (`arxiv-2111.02384`)

Formalization of the planar real-strip Schwarz lemma and the Hilbert- and Banach-space
pluriharmonic boundary Schwarz lemmas from M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz
lemma for harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`,
source `SchNM_MM_Malay.tex`):

1. **Real strip Schwarz lemma & Proposition 2.4 (`\label{pr_g2}`)**: Sharp hyperbolic-strip estimate
   and radial boundary derivative lower bound for harmonic functions `𝔻 → (-1, 1)` and `𝔻 → 𝔻`.
2. **Proposition 2.5 (`\label{4.3}`), Theorem 1.1 (`\label{GHKTheorem}`), and Proposition 1.2
   (`\label{propCHPR}`)**: Hilbert-space pluriharmonic boundary Schwarz lemmas with sharp lower
   bounds `s⁻(Re ⟪f 0, f z₀⟫)`, `(1 - Re ⟪f 0, f z₀⟫) / 2`, and `max (2/π - ‖f 0‖) ...`.
3. **Holomorphic-curve invariance & Proposition 2.9 (`\label{ProLi}`)**: Pullback of Hilbert
   pluriharmonicity along holomorphic curves and Möbius automorphisms `Complex.unitBallMobius`, and
   the general base-point Hilbert pluriharmonic Schwarz lemma when `f ξ = 0`.
4. **Banach-space pluriharmonic Schwarz lemmas — Theorem 3.1 (`\label{NMbanach}`) & Theorem 1.3
   (`Theorem 3.3 \cite{CHPRbanach}`)**: Sharp lower bounds `s⁻(‖f 0‖)` and
   `max (2/π - ‖f 0‖) ((1 - ‖f 0‖) / 2)` for `‖Df(b) b‖`.

## Main declarations

* `Papers.«arxiv-2111.02384».harmonicOnNhd_real_strip_tan_le`,
  `Papers.«arxiv-2111.02384».harmonicOnNhd_real_strip_le`,
  `Papers.«arxiv-2111.02384».harmonicOnNhd_real_strip_radial_quotient_ge`,
  `Papers.«arxiv-2111.02384».harmonicOnNhd_real_strip_radial_deriv_ge`,
  `Papers.«arxiv-2111.02384».proposition_2_4`,
  `Papers.«arxiv-2111.02384».proposition_2_4_fderiv`,
  `Papers.«arxiv-2111.02384».proposition_2_4_differentiableAt`: real-strip Schwarz lemma and
  Proposition 2.4 (`\label{pr_g2}`).
* `Papers.«arxiv-2111.02384».proposition_2_5`, `Papers.«arxiv-2111.02384».theorem_1_1`,
  `Papers.«arxiv-2111.02384».proposition_1_2`: Hilbert-space pluriharmonic Schwarz lemmas.
* `Papers.«arxiv-2111.02384».IsHilbertPluriharmonicOn.harmonicOnNhd_comp_holomorphic`,
  `Papers.«arxiv-2111.02384».IsHilbertPluriharmonicOn.comp_unitBallMobius`,
  `Papers.«arxiv-2111.02384».proposition_2_9`: holomorphic pullback and Proposition 2.9.
* `Papers.«arxiv-2111.02384».theorem_3_1`, `Papers.«arxiv-2111.02384».theorem_1_3`: Banach-space
  pluriharmonic boundary Schwarz lemmas.

## Source correspondence

* `SchNM_MM_Malay.tex:460-471`: Proposition 2.4 (`\label{pr_g2}`).
* `SchNM_MM_Malay.tex:474-496`: Proposition 2.5 (`\label{4.3}`).
* `SchNM_MM_Malay.tex:218-244`: Theorem 1.1 (`\label{GHKTheorem}`) and Proposition 1.2
  (`\label{propCHPR}`).
* `SchNM_MM_Malay.tex:601-660`: Proposition 2.9 (`\label{ProLi}`).
* `SchNM_MM_Malay.tex:254-262`, `L902-927`: Theorem 1.3 (`Thm 3.3 \cite{CHPRbanach}`) and
  Theorem 3.1 (`\label{NMbanach}`).

## Formalization notes

* `SchNM_MM_Malay.tex:466`: writes `s⁻(|P_c b|) = (1 - |a|) / (1 + |a|)`, omitting the factor
  `2 / π` present in `L464` and `sMinus` (`L483`); witnessed at `b = 0` by
  `proposition_2_4_line466_counterexample`.
* `SchNM_MM_Malay.tex:621` (proof of Proposition 2.9): writes `φ_ξ(z₀) = p ∈ ∂𝔹₂` instead of
  `p ∈ ∂𝔹₁`; the statement itself (`L601-612`) is true and proved using `p ∈ ∂𝔹₁`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open InnerProductSpace Laplacian Metric Set Filter
open scoped ComplexConjugate ContDiff Topology

/-! ### 1. Real Strip Schwarz Lemma and Proposition 2.4 -/

section RealStripSchwarz

private lemma abs_tan_pi_div_four_lt_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    |Real.tan (Real.pi * x / 4)| < 1 := by
  have hlo : -(Real.pi / 4) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhi : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_mem : Real.pi * x / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
  have hlt : Real.tan (Real.pi * x / 4) < 1 := by
    simpa [Real.tan_pi_div_four] using
      Real.strictMonoOn_tan hx_mem hhi (by nlinarith [Real.pi_pos, hx.2])
  have hgt : -1 < Real.tan (Real.pi * x / 4) := by
    have hn : Real.tan (-(Real.pi / 4)) = -1 := by rw [Real.tan_neg, Real.tan_pi_div_four]
    simpa [hn] using Real.strictMonoOn_tan hlo hx_mem (by nlinarith [Real.pi_pos, hx.1])
  exact abs_lt.mpr ⟨hgt, hlt⟩

private lemma tan_sub_div_sq_eq_cos {θ θ₀ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4))
    (hθ₀ : θ₀ ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    ((Real.tan θ - Real.tan θ₀) / (1 - Real.tan θ₀ * Real.tan θ)) ^ 2 =
      (1 - Real.cos (2 * θ - 2 * θ₀)) / (1 + Real.cos (2 * θ + 2 * θ₀)) := by
  have hcθ : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
      by linarith [Real.pi_pos, hθ.2]⟩).ne'
  have hcθ₀ : Real.cos θ₀ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₀.1],
      by linarith [Real.pi_pos, hθ₀.2]⟩).ne'
  have hcsum : Real.cos (θ + θ₀) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ₀.1], by linarith [hθ.2, hθ₀.2]⟩).ne'
  have h1m : Real.cos θ * Real.cos θ₀ - Real.sin θ * Real.sin θ₀ ≠ 0 := by rwa [← Real.cos_add]
  have hnum : 1 - Real.cos (2 * θ - 2 * θ₀) = 2 * Real.sin (θ - θ₀) ^ 2 := by
    rw [show 2 * θ - 2 * θ₀ = 2 * (θ - θ₀) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (θ - θ₀)]
    ring
  have hden : 1 + Real.cos (2 * θ + 2 * θ₀) = 2 * Real.cos (θ + θ₀) ^ 2 := by
    rw [show 2 * θ + 2 * θ₀ = 2 * (θ + θ₀) by ring, Real.cos_two_mul]; ring
  rw [hnum, hden, Real.sin_sub, Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hdt : 1 - (Real.sin θ₀ / Real.cos θ₀) * (Real.sin θ / Real.cos θ) ≠ 0 := by
    rw [show 1 - (Real.sin θ₀ / Real.cos θ₀) * (Real.sin θ / Real.cos θ) =
        (Real.cos θ * Real.cos θ₀ - Real.sin θ * Real.sin θ₀) / (Real.cos θ * Real.cos θ₀) by
      field_simp [hcθ, hcθ₀]]
    exact div_ne_zero h1m (mul_ne_zero hcθ hcθ₀)
  field_simp [hcθ, hcθ₀, hcsum, h1m, hdt]

private lemma re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp only [Complex.zero_re] at this; linarith

private lemma strip_cayley_norm_sq {E e₀ : ℂ} (hE : 0 < E.re) (he₀ : 0 < e₀.re) :
    let Ψ : ℂ → ℂ := fun w ↦ (w - 1) / (w + 1)
    TauCeti.pseudoHyperbolicExpr (Ψ E) (Ψ e₀) ^ 2 =
      ‖E - e₀‖ ^ 2 / ‖E + starRingEnd ℂ e₀‖ ^ 2 := by
  intro Ψ
  have hE1 : E + 1 ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have he1 : e₀ + 1 ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have hec1 : starRingEnd ℂ e₀ + 1 ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have hEec : E + starRingEnd ℂ e₀ ≠ 0 := re_pos_ne_zero (by simp; linarith)
  have hsub : Ψ E - Ψ e₀ = 2 * (E - e₀) / ((E + 1) * (e₀ + 1)) := by
    dsimp [Ψ]; field_simp [hE1, he1]; ring
  have hden : 1 - starRingEnd ℂ (Ψ e₀) * Ψ E =
      2 * (E + starRingEnd ℂ e₀) / ((E + 1) * (starRingEnd ℂ e₀ + 1)) := by
    dsimp [Ψ]; rw [map_div₀, map_sub, map_add, map_one]; field_simp [hE1, hec1]; ring
  have hfrac : (Ψ E - Ψ e₀) / (1 - starRingEnd ℂ (Ψ e₀) * Ψ E) =
      ((E - e₀) / (E + starRingEnd ℂ e₀)) * ((starRingEnd ℂ e₀ + 1) / (e₀ + 1)) := by
    rw [hsub, hden]; field_simp [hE1, he1, hec1, hEec]
  have hc : ‖starRingEnd ℂ e₀ + 1‖ = ‖e₀ + 1‖ := by
    rw [show starRingEnd ℂ e₀ + 1 = starRingEnd ℂ (e₀ + 1) by simp, Complex.norm_conj]
  rw [TauCeti.pseudoHyperbolicExpr_def, hfrac, norm_mul, norm_div, norm_div, hc,
    div_self (norm_ne_zero_iff.mpr he1), mul_one, div_pow]

/-- **Planar real-strip Schwarz–Pick inequality**: if `v : ℂ → ℝ` is harmonic on the unit disc
with values in `(-1, 1)`, then
`|(tan (π v z / 4) - tan (π v 0 / 4)) / (1 - tan (π v 0 / 4) tan (π v z / 4))| ≤ ‖z‖`
for all `z ∈ Metric.ball 0 1`. -/
theorem harmonicOnNhd_real_strip_tan_le {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (hv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(Real.tan (Real.pi * v z / 4) - Real.tan (Real.pi * v 0 / 4)) /
        (1 - Real.tan (Real.pi * v 0 / 4) * Real.tan (Real.pi * v z / 4))| ≤ ‖z‖ := by
  obtain ⟨F, hF_an, hF_re⟩ := hv.exists_analyticOnNhd_ball_re_eq
  let Φ : ℂ → ℂ := fun w ↦ F w - Complex.I * ((F 0).im : ℂ)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) :=
    hF_an.differentiableOn.sub (differentiableOn_const _)
  have hΦ_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, (Φ w).re = v w := fun w hw ↦ by
    simpa [Φ] using hF_re hw
  have hΦ0 : Φ 0 = ((v 0 : ℝ) : ℂ) :=
    Complex.ext (hΦ_re 0 (mem_ball_self zero_lt_one)) (by simp [Φ])
  let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * Φ w)
  let Ψ : ℂ → ℂ := fun w ↦ (E w - 1) / (E w + 1)
  have harg : ∀ w, (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * Φ w).re = -(Real.pi / 2) * (Φ w).im ∧
      (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * Φ w).im = (Real.pi / 2) * (Φ w).re := fun w ↦ by
    simp [mul_assoc]
  have hE_re_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (E w).re := fun w hw ↦ by
    change 0 < (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * Φ w)).re
    rw [Complex.exp_re, (harg w).1, (harg w).2, hΦ_re w hw]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, (hv_mem w hw).1], by nlinarith [Real.pi_pos, (hv_mem w hw).2]⟩)
  have hE_add_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, E w + 1 ≠ 0 := fun w hw ↦
    re_pos_ne_zero (by simp; linarith [hE_re_pos w hw])
  have hΨ_diff : DifferentiableOn ℂ Ψ (Metric.ball (0 : ℂ) 1) :=
    ((((differentiableOn_const _).mul hΦ_diff).cexp.sub_const 1).div
      (((differentiableOn_const _).mul hΦ_diff).cexp.add_const 1) hE_add_ne)
  have hΨ_maps : MapsTo Ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    change ‖(E w - 1) / (E w + 1)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hE_add_ne w hw))]
    have hsq : ‖E w - 1‖ ^ 2 < ‖E w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; linarith [hE_re_pos w hw]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hΨ_diff hΨ_maps hz (mem_ball_self zero_lt_one)
  rw [TauCeti.pseudoHyperbolicExpr_zero_right] at hsp
  have hsp_sq : TauCeti.pseudoHyperbolicExpr (Ψ z) (Ψ 0) ^ 2 ≤ ‖z‖ ^ 2 :=
    (sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) (norm_nonneg z)).mpr hsp
  have hcay := strip_cayley_norm_sq (hE_re_pos z hz) (hE_re_pos 0 (mem_ball_self zero_lt_one))
  change TauCeti.pseudoHyperbolicExpr (Ψ z) (Ψ 0) ^ 2 =
    ‖E z - E 0‖ ^ 2 / ‖E z + starRingEnd ℂ (E 0)‖ ^ 2 at hcay
  set ρ : ℝ := Real.exp (-(Real.pi / 2) * (Φ z).im)
  set φ : ℝ := Real.pi / 2 * v z
  set φ₀ : ℝ := Real.pi / 2 * v 0
  have hE0_eq : E 0 = Complex.exp (((φ₀ : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * Φ 0) = _
    rw [hΦ0]; congr 1; simp only [φ₀]; push_cast; ring
  have hEz_re : (E z).re = ρ * Real.cos φ := by
    change (Complex.exp _).re = _; rw [Complex.exp_re, (harg z).1, (harg z).2, hΦ_re z hz]
  have hEz_im : (E z).im = ρ * Real.sin φ := by
    change (Complex.exp _).im = _; rw [Complex.exp_im, (harg z).1, (harg z).2, hΦ_re z hz]
  have hnum_sq : ‖E z - E 0‖ ^ 2 = ρ ^ 2 + 1 - 2 * ρ * Real.cos (φ - φ₀) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hEz_re, hEz_im, hE0_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_sub]
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq φ₀
  have hden_sq : ‖E z + starRingEnd ℂ (E 0)‖ ^ 2 = ρ ^ 2 + 1 + 2 * ρ * Real.cos (φ + φ₀) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, hEz_re, hEz_im, hE0_eq, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_add]
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq φ₀
  have hden_pos : 0 < ρ ^ 2 + 1 + 2 * ρ * Real.cos (φ + φ₀) := by
    rw [← hden_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (re_pos_ne_zero
      (by simp; linarith [hE_re_pos z hz, hE_re_pos 0 (mem_ball_self zero_lt_one)])))
  have hθ : Real.pi * v z / 4 ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by nlinarith [Real.pi_pos, (hv_mem z hz).1], by nlinarith [Real.pi_pos, (hv_mem z hz).2]⟩
  have hθ₀ : Real.pi * v 0 / 4 ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by nlinarith [Real.pi_pos, (hv_mem 0 (mem_ball_self zero_lt_one)).1],
      by nlinarith [Real.pi_pos, (hv_mem 0 (mem_ball_self zero_lt_one)).2]⟩
  have htan_sq := tan_sub_div_sq_eq_cos hθ hθ₀
  rw [show 2 * (Real.pi * v z / 4) - 2 * (Real.pi * v 0 / 4) = φ - φ₀ by dsimp [φ, φ₀]; ring,
    show 2 * (Real.pi * v z / 4) + 2 * (Real.pi * v 0 / 4) = φ + φ₀ by dsimp [φ, φ₀]; ring]
    at htan_sq
  have h1c_pos : 0 < 1 + Real.cos (φ + φ₀) := by
    have hc : 0 < Real.cos (Real.pi * v z / 4 + Real.pi * v 0 / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ₀.1], by linarith [hθ.2, hθ₀.2]⟩
    have hd : 1 + Real.cos (φ + φ₀) =
        2 * Real.cos (Real.pi * v z / 4 + Real.pi * v 0 / 4) ^ 2 := by
      rw [show φ + φ₀ = 2 * (Real.pi * v z / 4 + Real.pi * v 0 / 4) by dsimp [φ, φ₀]; ring,
        Real.cos_two_mul]; ring
    rw [hd]; positivity
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [φ]; nlinarith [Real.pi_pos, (hv_mem z hz).1],
      by dsimp [φ]; nlinarith [Real.pi_pos, (hv_mem z hz).2]⟩
  have hcφ₀ : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [φ₀]; nlinarith [Real.pi_pos, (hv_mem 0 (mem_ball_self zero_lt_one)).1],
      by dsimp [φ₀]; nlinarith [Real.pi_pos, (hv_mem 0 (mem_ball_self zero_lt_one)).2]⟩
  have hcos_sum : Real.cos (φ + φ₀) + Real.cos (φ - φ₀) = 2 * Real.cos φ * Real.cos φ₀ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hle_div : (1 - Real.cos (φ - φ₀)) / (1 + Real.cos (φ + φ₀)) ≤
      (ρ ^ 2 + 1 - 2 * ρ * Real.cos (φ - φ₀)) / (ρ ^ 2 + 1 + 2 * ρ * Real.cos (φ + φ₀)) := by
    rw [div_le_div_iff₀ h1c_pos hden_pos]
    have hdiff : (ρ ^ 2 + 1 - 2 * ρ * Real.cos (φ - φ₀)) * (1 + Real.cos (φ + φ₀)) -
        (1 - Real.cos (φ - φ₀)) * (ρ ^ 2 + 1 + 2 * ρ * Real.cos (φ + φ₀)) =
        (ρ - 1) ^ 2 * (2 * Real.cos φ * Real.cos φ₀) := by
      linear_combination (ρ - 1) ^ 2 * hcos_sum
    have hnn : 0 ≤ (ρ - 1) ^ 2 * (2 * Real.cos φ * Real.cos φ₀) := by positivity
    linarith
  have hsq_final :
      ((Real.tan (Real.pi * v z / 4) - Real.tan (Real.pi * v 0 / 4)) /
        (1 - Real.tan (Real.pi * v 0 / 4) * Real.tan (Real.pi * v z / 4))) ^ 2 ≤ ‖z‖ ^ 2 := by
    calc _ = (1 - Real.cos (φ - φ₀)) / (1 + Real.cos (φ + φ₀)) := htan_sq
      _ ≤ (ρ ^ 2 + 1 - 2 * ρ * Real.cos (φ - φ₀)) /
          (ρ ^ 2 + 1 + 2 * ρ * Real.cos (φ + φ₀)) := hle_div
      _ = TauCeti.pseudoHyperbolicExpr (Ψ z) (Ψ 0) ^ 2 := by rw [hcay, hnum_sq, hden_sq]
      _ ≤ ‖z‖ ^ 2 := hsp_sq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_final (norm_nonneg z))

/-- **Planar real-strip Schwarz inequality**: if `v : ℂ → ℝ` is harmonic on the unit disc with
values in `(-1, 1)`, then for every `z ∈ Metric.ball 0 1`,
`v z ≤ (4 / π) * arctan ((‖z‖ + tan (π v 0 / 4)) / (1 + tan (π v 0 / 4) * ‖z‖))`. -/
theorem harmonicOnNhd_real_strip_le {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (hv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    v z ≤ (4 / Real.pi) * Real.arctan ((‖z‖ + Real.tan (Real.pi * v 0 / 4)) /
      (1 + Real.tan (Real.pi * v 0 / 4) * ‖z‖)) := by
  have htan := harmonicOnNhd_real_strip_tan_le hv hv_mem hz
  have ha₀ := abs_tan_pi_div_four_lt_one (hv_mem 0 (mem_ball_self zero_lt_one))
  have haz := abs_tan_pi_div_four_lt_one (hv_mem z hz)
  have hden1 : 0 < 1 - Real.tan (Real.pi * v 0 / 4) * Real.tan (Real.pi * v z / 4) := by
    nlinarith [abs_lt.mp ha₀, abs_lt.mp haz]
  have hden2 : 0 < 1 + Real.tan (Real.pi * v 0 / 4) * ‖z‖ := by
    rw [mem_ball_zero_iff] at hz
    nlinarith [abs_lt.mp ha₀, norm_nonneg z]
  have hmul1 : Real.tan (Real.pi * v z / 4) - Real.tan (Real.pi * v 0 / 4) ≤
      ‖z‖ * (1 - Real.tan (Real.pi * v 0 / 4) * Real.tan (Real.pi * v z / 4)) :=
    (div_le_iff₀ hden1).mp (abs_le.mp htan).2
  have htan_le : Real.tan (Real.pi * v z / 4) ≤
      (‖z‖ + Real.tan (Real.pi * v 0 / 4)) / (1 + Real.tan (Real.pi * v 0 / 4) * ‖z‖) :=
    (le_div_iff₀ hden2).mpr (by linarith)
  have harctan : Real.pi * v z / 4 ≤ Real.arctan ((‖z‖ + Real.tan (Real.pi * v 0 / 4)) /
      (1 + Real.tan (Real.pi * v 0 / 4) * ‖z‖)) := by
    calc Real.pi * v z / 4
        = Real.arctan (Real.tan (Real.pi * v z / 4)) :=
          (Real.arctan_tan (by nlinarith [Real.pi_pos, (hv_mem z hz).1])
            (by nlinarith [Real.pi_pos, (hv_mem z hz).2])).symm
      _ ≤ _ := Real.arctan_mono htan_le
  have hscaled := mul_le_mul_of_nonneg_left harctan (by positivity : (0 : ℝ) ≤ 4 / Real.pi)
  rwa [show (4 / Real.pi) * (Real.pi * v z / 4) = v z by field_simp [Real.pi_ne_zero]] at hscaled

private lemma tendsto_stripUpperBound_quot {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let a₀ := Real.tan (Real.pi * x / 4)
    let B : ℝ → ℝ := fun r ↦ (4 / Real.pi) * Real.arctan ((r + a₀) / (1 + a₀ * r))
    Tendsto (fun r : ℝ ↦ (1 - B r) / (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 (sMinus x)) := by
  intro a₀ B
  have ha₀ : a₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (abs_tan_pi_div_four_lt_one hx)
  have h1a : 1 + a₀ ≠ 0 := by linarith [ha₀.1]
  have hB1 : B 1 = 1 := by
    dsimp [B]; rw [mul_one, div_self h1a, Real.arctan_one]; field_simp [Real.pi_ne_zero]
  have hq : HasDerivAt (fun r : ℝ ↦ (r + a₀) / (1 + a₀ * r)) ((1 - a₀) / (1 + a₀)) 1 := by
    have hnum : HasDerivAt (fun r : ℝ ↦ r + a₀) 1 1 := (hasDerivAt_id 1).add_const a₀
    have hden : HasDerivAt (fun r : ℝ ↦ 1 + a₀ * r) a₀ 1 := by
      simpa using ((hasDerivAt_id 1).const_mul a₀).const_add 1
    refine (hnum.div hden (by simpa using h1a)).congr_deriv ?_
    field_simp [h1a]
  have hB_deriv : HasDerivAt B (sMinus x) 1 := by
    have harc := (hq.arctan).const_mul (4 / Real.pi)
    rw [sMinus_eq_two_div_pi_mul_tan hx, show x * Real.pi / 4 = Real.pi * x / 4 by ring]
    refine harc.congr_deriv ?_
    change (4 / Real.pi) * (1 / (1 + ((1 + a₀) / (1 + a₀ * 1)) ^ 2) * ((1 - a₀) / (1 + a₀))) =
      2 / Real.pi * ((1 - a₀) / (1 + a₀))
    rw [mul_one, div_self h1a]; field_simp [Real.pi_ne_zero, h1a]; ring
  have hsl := hasDerivAt_iff_tendsto_slope.mp hB_deriv
  refine (hsl.mono_left (nhdsWithin_mono 1 fun _ hr ↦ ne_of_lt hr)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
  rw [slope_def_field, hB1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hne' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
  field_simp [hne, hne']; ring

/-- **Radial difference-quotient lower bound for harmonic maps `𝔻 → (-1, 1)`**: for any
`z₀ ∈ Metric.sphere 0 1` and `ε > 0`, `(1 - v (r • z₀)) / (1 - r) > sMinus (v 0) - ε` for
`r < 1` sufficiently close to `1`. -/
theorem harmonicOnNhd_real_strip_radial_quotient_ge {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (hv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ∈ Ioo (-1 : ℝ) 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), sMinus (v 0) - ε < (1 - v (r • z₀)) / (1 - r) := by
  intro ε hε
  have htend := tendsto_stripUpperBound_quot (hv_mem 0 (mem_ball_self zero_lt_one))
  filter_upwards [htend (Ioi_mem_nhds (sub_lt_self _ hε)), Ico_mem_nhdsLT zero_lt_one] with r hBr hr
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
  have hr_ball : r • z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one, Real.norm_of_nonneg hr.1]; exact hr.2
  have hv_le := harmonicOnNhd_real_strip_le hv hv_mem hr_ball
  rw [norm_smul, hz₀_norm, mul_one, Real.norm_of_nonneg hr.1] at hv_le
  exact lt_of_lt_of_le hBr (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hr.2.le))

/-- **Planar real-strip boundary Schwarz lemma (radial derivative form)**: if `v : ℂ → ℝ` is
harmonic on `ball 0 1` with values in `(-1, 1)`, `z₀ ∈ sphere 0 1`, `v z₀ = 1`, and
`r ↦ v (r • z₀)` has derivative `d` within `Icc 0 1` at `1`, then `sMinus (v 0) ≤ d`. -/
theorem harmonicOnNhd_real_strip_radial_deriv_ge {v : ℂ → ℝ} {z₀ : ℂ} {d : ℝ}
    (hv : HarmonicOnNhd v (Metric.ball (0 : ℂ) 1))
    (hv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, v z ∈ Ioo (-1 : ℝ) 1)
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) (hv1 : v z₀ = 1)
    (hd : HasDerivWithinAt (fun r : ℝ ↦ v (r • z₀)) d (Set.Icc 0 1) 1) :
    sMinus (v 0) ≤ d := by
  have htend_d : Tendsto (fun r : ℝ ↦ (1 - v (r • z₀)) / (1 - r)) (𝓝[<] (1 : ℝ)) (𝓝 d) := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hle_filter : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc 0 1 \ {1}] (1 : ℝ) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) fun _ hr ↦
        ⟨⟨hr.1, hr.2.le⟩, ne_of_lt hr.2⟩)
    refine (hsl.mono_left hle_filter).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    rw [slope_def_field, one_smul, hv1]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
    have hne' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
    field_simp [hne, hne']; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle : sMinus (v 0) - ε ≤ d :=
    ge_of_tendsto htend_d ((harmonicOnNhd_real_strip_radial_quotient_ge hv hv_mem hz₀ ε hε).mono
      fun _ h ↦ h.le)
  linarith

private lemma hasDerivWithinAt_ray_closedBall {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → E₂} {L : E₁ →L[ℝ] E₂} {z₀ : E₁} (hz₀ : ‖z₀‖ = 1)
    (hf : HasFDerivWithinAt f L (Metric.closedBall (0 : E₁) 1) z₀) :
    HasDerivWithinAt (fun r : ℝ ↦ f (r • z₀)) (L z₀) (Set.Icc 0 1) 1 := by
  have hmaps : MapsTo (fun r : ℝ ↦ r • z₀) (Set.Icc (0 : ℝ) 1) (Metric.closedBall (0 : E₁) 1) :=
    fun r hr ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, hz₀, mul_one, Real.norm_of_nonneg hr.1]; exact hr.2
  have hray : HasDerivWithinAt (fun r : ℝ ↦ r • z₀) z₀ (Set.Icc 0 1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.smul_const z₀
  exact hf.comp_hasDerivWithinAt_of_eq 1 hray hmaps (by simp)

/-- **Planar harmonic boundary Schwarz lemma** (`Proposition 2.4`, radial derivative form): if
`u : ℂ → ℂ` is harmonic on `ball 0 1` mapping `ball 0 1` into `ball 0 1`, `z₀, c ∈ sphere 0 1`,
`u z₀ = c`, and `r ↦ u (r • z₀)` has derivative `d` within `Icc 0 1` at `1`, then
`sMinus (inner ℝ (u 0) c) ≤ inner ℝ d c` and `(2 / π) * ((1 - |a|) / (1 + |a|)) ≤ ‖d‖`,
where `a = tan (|inner ℝ (u 0) c| * π / 4)`. -/
theorem proposition_2_4 {u : ℂ → ℂ} {z₀ c d : ℂ}
    (hu : HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo u (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) (hc : c ∈ Metric.sphere (0 : ℂ) 1)
    (huz₀ : u z₀ = c)
    (hd : HasDerivWithinAt (fun r : ℝ ↦ u (r • z₀)) d (Set.Icc 0 1) 1) :
    let a := Real.tan (|inner ℝ (u 0) c| * Real.pi / 4)
    sMinus (inner ℝ (u 0) c) ≤ inner ℝ d c ∧
      (2 / Real.pi) * ((1 - |a|) / (1 + |a|)) ≤ ‖d‖ := by
  intro a
  have hc_norm : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  let φ : ℂ →L[ℝ] ℝ := innerSL ℝ c
  let v : ℂ → ℝ := φ ∘ u
  have hv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, v w ∈ Ioo (-1 : ℝ) 1 := fun w hw ↦
    abs_lt.mp (by calc |v w| = |inner ℝ c (u w)| := rfl
      _ ≤ ‖c‖ * ‖u w‖ := abs_real_inner_le_norm c (u w)
      _ = ‖u w‖ := by rw [hc_norm, one_mul]
      _ < 1 := mem_ball_zero_iff.mp (hmaps hw))
  have hv1 : v z₀ = 1 := by
    simp only [v, φ, Function.comp_apply, innerSL_apply_apply, huz₀, real_inner_self_eq_norm_sq,
      hc_norm, one_pow]
  have hvd : HasDerivWithinAt (fun r : ℝ ↦ v (r • z₀)) (inner ℝ d c) (Set.Icc 0 1) 1 :=
    (φ.hasFDerivAt.comp_hasDerivWithinAt 1 hd).congr_deriv (by simp [φ, real_inner_comm])
  have hs_le : sMinus (inner ℝ (u 0) c) ≤ inner ℝ d c := by
    have h := harmonicOnNhd_real_strip_radial_deriv_ge (hu.comp_CLM φ) hv_mem hz₀ hv1 hvd
    simpa [v, φ, real_inner_comm] using h
  have hu0_abs : |inner ℝ (u 0) c| < 1 := by
    rw [real_inner_comm]; exact abs_lt.mpr (hv_mem 0 (mem_ball_self zero_lt_one))
  have ha_nn : 0 ≤ a := by
    change 0 ≤ Real.tan (|inner ℝ (u 0) c| * Real.pi / 4)
    set t : ℝ := |inner ℝ (u 0) c| * Real.pi / 4
    have hnn : 0 ≤ t := mul_nonneg (mul_nonneg (abs_nonneg _) Real.pi_pos.le) (by norm_num)
    have hhi : t < Real.pi / 2 := by
      have h1 : |inner ℝ (u 0) c| * Real.pi < 1 * Real.pi :=
        mul_lt_mul_of_pos_right hu0_abs Real.pi_pos
      change |inner ℝ (u 0) c| * Real.pi / 4 < Real.pi / 2
      linarith [Real.pi_pos]
    have hlo : -(Real.pi / 2) < t := by linarith [Real.pi_pos]
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).le
  have hs_abs_eq : sMinus |inner ℝ (u 0) c| = (2 / Real.pi) * ((1 - |a|) / (1 + |a|)) := by
    rw [sMinus_eq_two_div_pi_mul_tan ⟨by linarith [abs_nonneg (inner ℝ (u 0) c)], hu0_abs⟩,
      abs_of_nonneg ha_nn]
  have hs_mono : sMinus |inner ℝ (u 0) c| ≤ sMinus (inner ℝ (u 0) c) :=
    sMinus_strictAntiOn.antitoneOn
      ⟨(abs_lt.mp hu0_abs).1, (abs_lt.mp hu0_abs).2.le⟩
      ⟨by linarith [abs_nonneg (inner ℝ (u 0) c)], hu0_abs.le⟩ (le_abs_self _)
  have hnorm_ge : (2 / Real.pi) * ((1 - |a|) / (1 + |a|)) ≤ ‖d‖ := by
    rw [← hs_abs_eq]
    exact hs_mono.trans (hs_le.trans (by simpa [hc_norm] using real_inner_le_norm d c))
  exact ⟨hs_le, hnorm_ge⟩

/-- Fréchet-within-`closedBall` corollary of `proposition_2_4`. -/
theorem proposition_2_4_fderiv {u : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z₀ c : ℂ}
    (hu : HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo u (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) (hc : c ∈ Metric.sphere (0 : ℂ) 1)
    (huz₀ : u z₀ = c)
    (hf : HasFDerivWithinAt u L (Metric.closedBall (0 : ℂ) 1) z₀) :
    let a := Real.tan (|inner ℝ (u 0) c| * Real.pi / 4)
    sMinus (inner ℝ (u 0) c) ≤ inner ℝ (L z₀) c ∧
      (2 / Real.pi) * ((1 - |a|) / (1 + |a|)) ≤ ‖L z₀‖ :=
  proposition_2_4 hu hmaps hz₀ hc huz₀
    (hasDerivWithinAt_ray_closedBall (mem_sphere_zero_iff_norm.mp hz₀) hf)

/-- `DifferentiableAt ℝ` corollary of `proposition_2_4`. -/
theorem proposition_2_4_differentiableAt {u : ℂ → ℂ} {z₀ c : ℂ}
    (hu : HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hmaps : MapsTo u (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) (hc : c ∈ Metric.sphere (0 : ℂ) 1)
    (huz₀ : u z₀ = c) (hf : DifferentiableAt ℝ u z₀) :
    let a := Real.tan (|inner ℝ (u 0) c| * Real.pi / 4)
    sMinus (inner ℝ (u 0) c) ≤ inner ℝ (fderiv ℝ u z₀ z₀) c ∧
      (2 / Real.pi) * ((1 - |a|) / (1 + |a|)) ≤ ‖fderiv ℝ u z₀ z₀‖ :=
  proposition_2_4_fderiv hu hmaps hz₀ hc huz₀ hf.hasFDerivAt.hasFDerivWithinAt

/-- Counterexample to the remark on `SchNM_MM_Malay.tex:466` writing
`s⁻(|P_c b|) = (1 - |a|) / (1 + |a|)` without `2 / π`: for `b = 0` and `c = 1`, `a = 0` and
`(1 - |a|) / (1 + |a|) = 1 ≠ 2 / π = sMinus |inner ℝ (0 : ℂ) 1|`. -/
theorem proposition_2_4_line466_counterexample :
    let b : ℂ := 0
    let c : ℂ := 1
    let a : ℝ := Real.tan (|inner ℝ b c| * Real.pi / 4)
    b ∈ Metric.ball (0 : ℂ) 1 ∧ c ∈ Metric.sphere (0 : ℂ) 1 ∧
      sMinus |inner ℝ b c| ≠ (1 - |a|) / (1 + |a|) := by
  intro b c a
  refine ⟨mem_ball_self zero_lt_one, by simp [c], ?_⟩
  have hpi : (2 / Real.pi) ≠ 1 := by
    intro h
    have h2 : Real.pi / 2 = 1 := by
      have := congrArg (· * Real.pi / 2) h
      field_simp [Real.pi_ne_zero] at this
      linarith
    have hlt : (1 : ℝ) < 1 := calc
      (1 : ℝ) = Real.sin (Real.pi / 2) := Real.sin_pi_div_two.symm
      _ = Real.sin 1 := by rw [h2]
      _ < 1 := Real.sin_lt zero_lt_one
    exact lt_irrefl (1 : ℝ) hlt
  simpa [b, c, a] using hpi

end RealStripSchwarz

/-! ### 2. Hilbert-Space Pluriharmonic Schwarz Lemmas -/

section HilbertPluriharmonic

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
private lemma abs_re_inner_le_of_sphere {x w : H₂} (hw : ‖w‖ = 1) :
    |(inner ℂ x w).re| ≤ ‖x‖ := by
  calc |(inner ℂ x w).re| ≤ ‖inner ℂ x w‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [hw, mul_one]

/-- Sharp boundary Schwarz lemma for pluriharmonic mappings between unit balls of complex Hilbert
spaces (`sMinus` lower bound). -/
theorem proposition_2_5 {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) z₀) :
    ∃ lam : ℝ, realAdjoint L (f z₀) = lam • z₀ ∧
      sMinus (inner ℂ (f 0) (f z₀)).re ≤ lam ∧ 0 < lam := by
  obtain ⟨lam, -, hcol, -, -, -, hd⟩ :=
    boundary_normal_eq_smul_ball hmaps hz₀ hfz₀ hf_diff
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
  have hfz₀_norm : ‖f z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hfz₀
  let v : ℂ → ℝ := fun t ↦ (inner ℂ (f z₀) (f (t • z₀))).re
  have hv_mem : ∀ t ∈ Metric.ball (0 : ℂ) 1, v t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have ht_ball : t • z₀ ∈ Metric.ball (0 : H₁) 1 := by
      rw [mem_ball_zero_iff] at ht ⊢; simpa [norm_smul, hz₀_norm] using ht
    have hre : |v t| < 1 := by
      calc |v t| = |(inner ℂ (f (t • z₀)) (f z₀)).re| := by
            dsimp [v]; rw [← inner_conj_symm (f (t • z₀)) (f z₀), Complex.conj_re]
        _ ≤ ‖f (t • z₀)‖ := abs_re_inner_le_of_sphere hfz₀_norm
        _ < 1 := mem_ball_zero_iff.mp (hmaps ht_ball)
    exact abs_lt.mp hre
  have hv1 : v 1 = 1 := by simp [v, inner_self_eq_norm_sq_to_K, hfz₀_norm]
  have hvd : HasDerivWithinAt (fun r : ℝ ↦ v (r • (1 : ℂ))) lam (Set.Icc 0 1) 1 := by
    refine hd.congr (fun r _ ↦ ?_) (by simp [v])
    simp [v]
  have hs_le := harmonicOnNhd_real_strip_radial_deriv_ge
    (hf_ph.harmonicOnNhd_re_slice hz₀_norm (f z₀)) hv_mem (by simp) hv1 hvd
  have hv0 : (inner ℂ (f z₀) (f ((0 : ℂ) • z₀))).re = (inner ℂ (f 0) (f z₀)).re := by
    rw [zero_smul, ← inner_conj_symm (f 0) (f z₀), Complex.conj_re]
  change sMinus (inner ℂ (f z₀) (f ((0 : ℂ) • z₀))).re ≤ lam at hs_le
  rw [hv0] at hs_le
  have hb_mem : (inner ℂ (f 0) (f z₀)).re ∈ Ioo (-1 : ℝ) 1 := by
    simpa [v] using hv0 ▸ hv_mem 0 (mem_ball_self zero_lt_one)
  exact ⟨lam, hcol, hs_le, lt_of_lt_of_le (sMinus_pos hb_mem) hs_le⟩

/-- `DifferentiableAt ℝ` corollary of `proposition_2_5`. -/
theorem proposition_2_5_differentiableAt {f : H₁ → H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : DifferentiableAt ℝ f z₀) :
    ∃ lam : ℝ, realAdjoint (fderiv ℝ f z₀) (f z₀) = lam • z₀ ∧
      sMinus (inner ℂ (f 0) (f z₀)).re ≤ lam ∧ 0 < lam :=
  proposition_2_5 hf_ph hmaps hz₀ hfz₀ hf_diff.hasFDerivAt.hasFDerivWithinAt

/-- Graham–Hamada–Kohr boundary Schwarz lemma for pluriharmonic mappings between Hilbert unit
balls. -/
theorem theorem_1_1 {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) z₀) :
    ∃ lam : ℝ, realAdjoint L (f z₀) = lam • z₀ ∧
      (1 - (inner ℂ (f 0) (f z₀)).re) / 2 ≤ lam ∧
      0 < (1 - (inner ℂ (f 0) (f z₀)).re) / 2 := by
  obtain ⟨lam, hcol, hs_le, -⟩ := proposition_2_5 hf_ph hmaps hz₀ hfz₀ hf_diff
  have hre_abs : |(inner ℂ (f 0) (f z₀)).re| < 1 :=
    (abs_re_inner_le_of_sphere (mem_sphere_zero_iff_norm.mp hfz₀)).trans_lt
      (mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one)))
  refine ⟨lam, hcol, (sMinus_ge_one_sub_div_two
    ⟨(abs_lt.mp hre_abs).1, (abs_lt.mp hre_abs).2.le⟩).trans hs_le, ?_⟩
  linarith [(abs_lt.mp hre_abs).2]

/-- `ContDiffAt ℝ 1` corollary of `theorem_1_1`. -/
theorem theorem_1_1_contDiffAt {f : H₁ → H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_c1 : ContDiffAt ℝ 1 f z₀) :
    ∃ lam : ℝ, realAdjoint (fderiv ℝ f z₀) (f z₀) = lam • z₀ ∧
      (1 - (inner ℂ (f 0) (f z₀)).re) / 2 ≤ lam ∧
      0 < (1 - (inner ℂ (f 0) (f z₀)).re) / 2 :=
  theorem_1_1 hf_ph hmaps hz₀ hfz₀
    (hf_c1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

/-- Chen–Hamada–Ponnusamy–Vijayakumar boundary Schwarz estimate for Hilbert pluriharmonic
mappings. -/
theorem proposition_1_2 {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) z₀) :
    ∃ lam : ℝ, realAdjoint L (f z₀) = lam • z₀ ∧
      max (2 / Real.pi - ‖f 0‖) ((1 - (inner ℂ (f 0) (f z₀)).re) / 2) ≤ lam ∧ 0 < lam := by
  obtain ⟨lam, hcol, hs_le, hlam_pos⟩ := proposition_2_5 hf_ph hmaps hz₀ hfz₀ hf_diff
  have hf0_norm : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  have hre_abs : |(inner ℂ (f 0) (f z₀)).re| ≤ ‖f 0‖ :=
    abs_re_inner_le_of_sphere (mem_sphere_zero_iff_norm.mp hfz₀)
  have hmem_re : (inner ℂ (f 0) (f z₀)).re ∈ Ioc (-1 : ℝ) 1 := by
    have hlt := lt_of_le_of_lt hre_abs hf0_norm
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have hmem_norm : ‖f 0‖ ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (f 0)], hf0_norm.le⟩
  exact ⟨lam, hcol, max_le
    ((sMinus_ge_two_div_pi_sub (norm_nonneg _) hf0_norm).trans
      ((sMinus_strictAntiOn.antitoneOn hmem_re hmem_norm (le_trans (le_abs_self _) hre_abs)).trans
        hs_le))
    ((sMinus_ge_one_sub_div_two hmem_re).trans hs_le), hlam_pos⟩

/-- `DifferentiableAt ℝ` corollary of `proposition_1_2`. -/
theorem proposition_1_2_differentiableAt {f : H₁ → H₂} {z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : DifferentiableAt ℝ f z₀) :
    ∃ lam : ℝ, realAdjoint (fderiv ℝ f z₀) (f z₀) = lam • z₀ ∧
      max (2 / Real.pi - ‖f 0‖) ((1 - (inner ℂ (f 0) (f z₀)).re) / 2) ≤ lam ∧ 0 < lam :=
  proposition_1_2 hf_ph hmaps hz₀ hfz₀ hf_diff.hasFDerivAt.hasFDerivWithinAt

end HilbertPluriharmonic

/-! ### 3. Holomorphic-Curve Invariance and Proposition 2.9 -/

section HolomorphicCurveInvariance

private lemma laplacian_complex_contDiffAt_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {γ : ℂ → E} {t : ℂ} (hγ : ContDiffAt ℂ 2 γ t) : Δ γ t = 0 := by
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ γ) t :=
    ((hγ.restrict_scalars ℝ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf_diff]
  have hγ_c_ev : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ γ w :=
    (hγ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt two_ne_zero
  have hfd_one : (fun w ↦ fderiv ℝ γ w 1) =ᶠ[𝓝 t] deriv γ :=
    hγ_c_ev.mono fun w hw ↦ by
      dsimp only; rw [hw.fderiv_restrictScalars ℝ]; simp
  have hfd_I : (fun w ↦ fderiv ℝ γ w Complex.I) =ᶠ[𝓝 t] fun w ↦ Complex.I • deriv γ w :=
    hγ_c_ev.mono fun w hw ↦ by
      dsimp only; rw [hw.fderiv_restrictScalars ℝ]; simp
  have hdγ_c : DifferentiableAt ℂ (deriv γ) t := by
    have hfd_c : DifferentiableAt ℂ (fderiv ℂ γ) t :=
      (hγ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hderiv_eq : deriv γ = fun w ↦ fderiv ℂ γ w 1 := by
      ext w; exact fderiv_apply_one_eq_deriv.symm
    rw [hderiv_eq]; exact hfd_c.clm_apply (differentiableAt_const (1 : ℂ))
  have hd_one := hdγ_c.hasFDerivAt.restrictScalars ℝ
  have hd_I : HasFDerivAt (fun w ↦ Complex.I • deriv γ w)
      ((Complex.I • fderiv ℂ (deriv γ) t).restrictScalars ℝ) t :=
    (hdγ_c.hasFDerivAt.const_smul Complex.I).restrictScalars ℝ
  rw [hfd_one.fderiv_eq, hfd_I.fderiv_eq, hd_one.fderiv, hd_I.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply]
  have hmulI : fderiv ℂ (deriv γ) t Complex.I = Complex.I • fderiv ℂ (deriv γ) t 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hmulI, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

private lemma laplacian_comp_complex_eq {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    {u : H₁ → ℂ} {γ : ℂ → H₁} {t : ℂ} (hu : ContDiffAt ℝ 2 u (γ t))
    (hγ : ContDiffAt ℝ 2 γ t) :
    Δ (u ∘ γ) t = fderiv ℝ u (γ t) (Δ γ t) +
      fderiv ℝ (fderiv ℝ u) (γ t) (fderiv ℝ γ t 1) (fderiv ℝ γ t 1) +
      fderiv ℝ (fderiv ℝ u) (γ t) (fderiv ℝ γ t Complex.I) (fderiv ℝ γ t Complex.I) := by
  have hcomp_diff : DifferentiableAt ℝ (fderiv ℝ (u ∘ γ)) t :=
    ((hu.comp t hγ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hγ_fd_diff : DifferentiableAt ℝ (fderiv ℝ γ) t :=
    (hγ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd_comp : (fun w ↦ fderiv ℝ (u ∘ γ) w) =ᶠ[𝓝 t]
      fun w ↦ (fderiv ℝ u (γ w)).comp (fderiv ℝ γ w) := by
    have hu_ev := hγ.continuousAt.eventually ((hu.eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt two_ne_zero)
    have hγ_ev := (hγ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt two_ne_zero
    filter_upwards [hu_ev, hγ_ev] with w huw hγw
    exact fderiv_comp w huw hγw
  have hduγ_at : HasFDerivAt (fun w ↦ fderiv ℝ u (γ w))
      ((fderiv ℝ (fderiv ℝ u) (γ t)).comp (fderiv ℝ γ t)) t :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp t
      (hγ.differentiableAt two_ne_zero).hasFDerivAt
  have hterm (ξ : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ γ) w ξ) t ξ =
      fderiv ℝ u (γ t) (fderiv ℝ (fun w ↦ fderiv ℝ γ w ξ) t ξ) +
        fderiv ℝ (fderiv ℝ u) (γ t) (fderiv ℝ γ t ξ) (fderiv ℝ γ t ξ) := by
    have hev_ξ : (fun w ↦ fderiv ℝ (u ∘ γ) w ξ) =ᶠ[𝓝 t]
        fun w ↦ fderiv ℝ u (γ w) (fderiv ℝ γ w ξ) := hfd_comp.mono fun w hw ↦ by simp [hw]
    have hd_γξ := (hγ_fd_diff.clm_apply (differentiableAt_const ξ)).hasFDerivAt
    rw [hev_ξ.fderiv_eq, (hduγ_at.clm_apply hd_γξ).fderiv]; simp
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hcomp_diff,
    hterm 1, hterm Complex.I,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hγ_fd_diff, map_add]
  abel

private lemma harmonicOnNhd_comp_contDiffOn_complex {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {f : H₁ → H₂} {Ω : Set H₁} {U : Set ℂ} {γ : ℂ → H₁}
    (hf : IsHilbertPluriharmonicOn f Ω) (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hγ : ContDiffOn ℂ 2 γ U) (hmaps : MapsTo γ U Ω) (w : H₂) :
    HarmonicOnNhd (fun t : ℂ ↦ inner ℂ w (f (γ t))) U := by
  rw [isHilbertPluriharmonicOn_def] at hf
  let u : H₁ → ℂ := fun z ↦ inner ℂ w (f z)
  have hu_cd : ContDiffOn ℝ 2 u Ω :=
    ((innerSL ℂ w).restrictScalars ℝ).contDiff.comp_contDiffOn hf.1
  have hΔ_zero : ∀ t ∈ U, Δ (u ∘ γ) t = 0 := fun t ht ↦ by
    have hγ_t : ContDiffAt ℂ 2 γ t := hγ.contDiffAt (hU.mem_nhds ht)
    have hu_t : ContDiffAt ℝ 2 u (γ t) := hu_cd.contDiffAt (hΩ.mem_nhds (hmaps ht))
    have h1 := laplacian_comp_complex_eq hu_t (hγ_t.restrict_scalars ℝ)
    rw [laplacian_complex_contDiffAt_eq_zero hγ_t, map_zero, zero_add] at h1
    let v : H₁ := fderiv ℝ γ t 1
    let ℓ : ℂ → H₁ := fun s ↦ γ t + s • v
    have hℓ_cd : ContDiff ℂ 2 ℓ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hℓ_real : HasFDerivAt ℓ
        (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (0 : ℂ)).smul_const v).const_add (γ t)).restrictScalars ℝ
    have hℓ1 : fderiv ℝ ℓ 0 1 = v := by simp [hℓ_real.fderiv]
    have hℓI : fderiv ℝ ℓ 0 Complex.I = fderiv ℝ γ t Complex.I := by
      have hγ_c : DifferentiableAt ℂ γ t := hγ_t.differentiableAt two_ne_zero
      have hγ_I : fderiv ℝ γ t Complex.I = Complex.I • v := by
        rw [hγ_c.fderiv_restrictScalars ℝ]
        simp only [v, hγ_c.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']
        rw [← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
      simp [hℓ_real.fderiv, hγ_I]
    have hℓ0 : ℓ 0 = γ t := by simp [ℓ]
    have h2 := laplacian_comp_complex_eq (hℓ0 ▸ hu_t) (hℓ_cd.contDiffAt.restrict_scalars ℝ)
    rw [laplacian_complex_contDiffAt_eq_zero hℓ_cd.contDiffAt, map_zero, zero_add, hℓ1, hℓI,
      hℓ0] at h2
    have hΔℓ0 : Δ (u ∘ ℓ) 0 = 0 :=
      ((hf.2 (γ t) v w) 0 (by simpa using hmaps ht)).2.eq_of_nhds
    dsimp only [v] at h2
    linear_combination h1 - h2 + hΔℓ0
  intro t₀ ht₀
  exact ⟨(hu_cd.contDiffAt (hΩ.mem_nhds (hmaps ht₀))).comp t₀
    ((hγ.contDiffAt (hU.mem_nhds ht₀)).restrict_scalars ℝ),
    Filter.eventually_of_mem (hU.mem_nhds ht₀) hΔ_zero⟩

/-- **Holomorphic-curve invariance of Hilbert pluriharmonicity**: if `f` is pluriharmonic on an
open set `Ω ⊆ H₁` and `γ : U → Ω` is holomorphic on an open set `U ⊆ ℂ`, then `t ↦ ⟪w, f (γ t)⟫`
is harmonic on `U` for every `w ∈ H₂`. -/
theorem IsHilbertPluriharmonicOn.harmonicOnNhd_comp_holomorphic {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {f : H₁ → H₂} {Ω : Set H₁} {U : Set ℂ} {γ : ℂ → H₁}
    (hf : IsHilbertPluriharmonicOn f Ω) (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hγ : DifferentiableOn ℂ γ U) (hmaps : MapsTo γ U Ω) (w : H₂) :
    HarmonicOnNhd (fun t : ℂ ↦ inner ℂ w (f (γ t))) U :=
  harmonicOnNhd_comp_contDiffOn_complex hf hΩ hU (hγ.contDiffOn hU) hmaps w

/-- **Möbius invariance of Hilbert pluriharmonicity**: precomposing a pluriharmonic map on
`ball 0 1` with `Complex.unitBallMobius ξ` (`ξ ∈ ball 0 1`) yields a pluriharmonic map on
`ball 0 1`. -/
theorem IsHilbertPluriharmonicOn.comp_unitBallMobius {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {f : H₁ → H₂} (hf : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    {ξ : H₁} (hξ : ξ ∈ Metric.ball (0 : H₁) 1) :
    IsHilbertPluriharmonicOn (f ∘ Complex.unitBallMobius ξ) (Metric.ball (0 : H₁) 1) := by
  have hf' := hf
  rw [isHilbertPluriharmonicOn_def] at hf' ⊢
  refine ⟨fun z hz ↦ ?_, fun z₀ v w ↦ ?_⟩
  · exact ((hf'.1.contDiffAt (isOpen_ball.mem_nhds (Complex.mapsTo_unitBallMobius hξ hz))).comp z
      ((Complex.contDiffAt_unitBallMobius hξ hz).restrict_scalars ℝ)).contDiffWithinAt
  · let U : Set ℂ := {t : ℂ | z₀ + t • v ∈ Metric.ball (0 : H₁) 1}
    have hU : IsOpen U :=
      isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    let γ : ℂ → H₁ := fun t ↦ Complex.unitBallMobius ξ (z₀ + t • v)
    have hγ : ContDiffOn ℂ 2 γ U := fun t ht ↦ ((Complex.contDiffAt_unitBallMobius hξ ht).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
    exact harmonicOnNhd_comp_contDiffOn_complex hf isOpen_ball hU hγ
      (fun _ ht ↦ Complex.mapsTo_unitBallMobius hξ ht) w

/-- **General-basepoint Hilbert pluriharmonic boundary Schwarz lemma** (`Proposition 2.9`): if
`f : 𝔹₁ → 𝔹₂` is pluriharmonic, `ξ ∈ 𝔹₁` with `f ξ = 0`, `z₀ ∈ ∂𝔹₁`, `f z₀ ∈ ∂𝔹₂`, and `f` is
differentiable within `closedBall 0 1` at `z₀`, then there exists `λ ≥ 2 / π` such that
`realAdjoint L (f z₀) = (λ * ((1 - ‖ξ‖²) / ‖1 - ⟪z₀, ξ⟫‖²)) • z₀`. -/
theorem proposition_2_9 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {ξ z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hfξ : f ξ = 0)
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) z₀) :
    ∃ lam : ℝ, 2 / Real.pi ≤ lam ∧
      realAdjoint L (f z₀) =
        (lam * ((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ z₀ ξ‖ ^ 2)) • z₀ := by
  let φ : H₁ → H₁ := Complex.unitBallMobius ξ
  let p : H₁ := φ z₀
  let g : H₁ → H₂ := f ∘ φ
  obtain ⟨hU_open, hU_sub, -, hU_inv⟩ := isBiholomorphicOn_nhd_closedBall_unitBallMobius hξ
  have hφ_diff : ∀ z ∈ Metric.closedBall (0 : H₁) 1, DifferentiableAt ℂ φ z := fun z hz ↦
    (hasFDerivAt_unitBallMobius_of_ne_zero_denom hξ (hU_sub hz)).differentiableAt
  have hφ_maps_cb : MapsTo φ (Metric.closedBall (0 : H₁) 1) (Metric.closedBall (0 : H₁) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rcases eq_or_lt_of_le hz with hz1 | hz1
    · have hcont : ContinuousAt φ z := (hφ_diff z (mem_closedBall_zero_iff.mpr hz)).continuousAt
      have hray : Tendsto (fun r : ℝ ↦ r • z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
        have hc : Continuous (fun r : ℝ ↦ r • z) := continuous_id.smul continuous_const
        simpa only [one_smul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun r : ℝ ↦ ‖φ (r • z)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖φ z‖) :=
        hcont.norm.tendsto.comp hray
      refine le_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hmem : r • z ∈ Metric.ball (0 : H₁) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1, hz1, mul_one]
        exact hr.2
      exact (mem_ball_zero_iff.mp (Complex.mapsTo_unitBallMobius hξ hmem)).le
    · exact (mem_ball_zero_iff.mp (Complex.mapsTo_unitBallMobius hξ (mem_ball_zero_iff.mpr hz1))).le
  have hp_sphere : p ∈ Metric.sphere (0 : H₁) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hp_le : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp (hφ_maps_cb (sphere_subset_closedBall hz₀))
    refine le_antisymm hp_le ?_
    by_contra! hp_lt
    have hφp_ball : φ p ∈ Metric.ball (0 : H₁) 1 :=
      Complex.mapsTo_unitBallMobius hξ (mem_ball_zero_iff.mpr hp_lt)
    have hp_inv : φ p = z₀ := hU_inv z₀ (hU_sub (sphere_subset_closedBall hz₀))
    rw [hp_inv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz₀] at hφp_ball
    exact lt_irrefl (1 : ℝ) hφp_ball
  have hp_inv : φ p = z₀ := hU_inv z₀ (hU_sub (sphere_subset_closedBall hz₀))
  have hg0 : g 0 = 0 := by simp [g, φ, hfξ]
  have hgp : g p = f z₀ := by simp [g, hp_inv]
  have hφp_c : HasFDerivAt φ (fderiv ℂ φ p) p :=
    (hφ_diff p (sphere_subset_closedBall hp_sphere)).hasFDerivAt
  have hφz₀_c : HasFDerivAt φ (fderiv ℂ φ z₀) z₀ :=
    (hφ_diff z₀ (sphere_subset_closedBall hz₀)).hasFDerivAt
  let Dφp : H₁ →L[ℝ] H₁ := (fderiv ℂ φ p).restrictScalars ℝ
  let Dφz₀ : H₁ →L[ℝ] H₁ := (fderiv ℂ φ z₀).restrictScalars ℝ
  have hf_diff' : HasFDerivWithinAt f L (Metric.closedBall (0 : H₁) 1) (φ p) :=
    hp_inv.symm ▸ hf_diff
  have hg_diff : HasFDerivWithinAt g (L.comp Dφp) (Metric.closedBall (0 : H₁) 1) p :=
    hf_diff'.comp p (hφp_c.restrictScalars ℝ).hasFDerivWithinAt hφ_maps_cb
  obtain ⟨lam, hadj_g, hs_lam, -⟩ := proposition_2_5 (hf_ph.comp_unitBallMobius hξ)
    (hmaps.comp (Complex.mapsTo_unitBallMobius hξ)) hp_sphere
    (by change g p ∈ Metric.sphere (0 : H₂) 1; rw [hgp]; exact hfz₀) hg_diff
  have hg0' : (f ∘ Complex.unitBallMobius ξ) 0 = 0 := hg0
  have hlam_ge : 2 / Real.pi ≤ lam := by
    rwa [hg0', inner_zero_left, Complex.zero_re, sMinus_zero] at hs_lam
  have hev_id : φ ∘ φ =ᶠ[𝓝 z₀] id :=
    Filter.eventually_of_mem (hU_open.mem_nhds (hU_sub (sphere_subset_closedBall hz₀))) hU_inv
  have hcomp_c : (fderiv ℂ φ p).comp (fderiv ℂ φ z₀) = ContinuousLinearMap.id ℂ H₁ :=
    (((show HasFDerivAt φ (fderiv ℂ φ p) (φ z₀) from hφp_c).comp z₀ hφz₀_c).congr_of_eventuallyEq
      hev_id.symm).unique (hasFDerivAt_id z₀)
  have hcomp_r : Dφp.comp Dφz₀ = ContinuousLinearMap.id ℝ H₁ := by
    ext v; exact congrArg (· v) hcomp_c
  have hadj_id : (realAdjoint Dφz₀).comp (realAdjoint Dφp) = ContinuousLinearMap.id ℝ H₁ := by
    rw [← realAdjoint_comp, hcomp_r, realAdjoint_id]
  change realAdjoint (L.comp Dφp) (g p) = lam • p at hadj_g
  rw [hgp, realAdjoint_comp] at hadj_g
  have happlied := congrArg (realAdjoint Dφz₀) hadj_g
  change ((realAdjoint Dφz₀).comp (realAdjoint Dφp)) (realAdjoint L (f z₀)) =
    realAdjoint Dφz₀ (lam • p) at happlied
  rw [hadj_id, ContinuousLinearMap.id_apply, map_smul] at happlied
  have hmob := realAdjoint_fderiv_unitBallMobius_sphere hξ hz₀
  change realAdjoint Dφz₀ p = ((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ ξ z₀‖ ^ 2) • z₀ at hmob
  have hinner_norm : ‖1 - inner ℂ ξ z₀‖ = ‖1 - inner ℂ z₀ ξ‖ := by
    rw [show 1 - inner ℂ z₀ ξ = starRingEnd ℂ (1 - inner ℂ ξ z₀) by simp [inner_conj_symm],
      Complex.norm_conj]
  rw [hmob, smul_smul, hinner_norm] at happlied
  exact ⟨lam, hlam_ge, happlied⟩

/-- `DifferentiableAt ℝ` corollary of `proposition_2_9`. -/
theorem proposition_2_9_differentiableAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {f : H₁ → H₂} {ξ z₀ : H₁}
    (hf_ph : IsHilbertPluriharmonicOn f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hξ : ξ ∈ Metric.ball (0 : H₁) 1) (hfξ : f ξ = 0)
    (hz₀ : z₀ ∈ Metric.sphere (0 : H₁) 1) (hfz₀ : f z₀ ∈ Metric.sphere (0 : H₂) 1)
    (hf_diff : DifferentiableAt ℝ f z₀) :
    ∃ lam : ℝ, 2 / Real.pi ≤ lam ∧
      realAdjoint (fderiv ℝ f z₀) (f z₀) =
        (lam * ((1 - ‖ξ‖ ^ 2) / ‖1 - inner ℂ z₀ ξ‖ ^ 2)) • z₀ :=
  proposition_2_9 hf_ph hmaps hξ hfξ hz₀ hfz₀ hf_diff.hasFDerivAt.hasFDerivWithinAt

end HolomorphicCurveInvariance

/-! ### 4. Banach-Space Pluriharmonic Schwarz Lemmas -/

section BanachPluriharmonic

/-- **Banach-space pluriharmonic boundary Schwarz lemma** (`Theorem 3.1`): if `f : B_X → B_Y` is
pluriharmonic from the unit ball of a complex normed space `X` into the unit ball of a `𝕜`-normed
space `Y` (`𝕜 = ℝ` or `ℂ`), `b ∈ ∂B_X`, `‖f b‖ = 1`, and `f` has Fréchet derivative `L` within
`closedBall 0 1` at `b`, then `sMinus ‖f 0‖ ≤ ‖L b‖`. -/
theorem theorem_3_1 {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    {f : X → Y} {L : X →L[ℝ] Y} {b : X}
    (hf_ph : IsBanachPluriharmonicOn 𝕜 f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hb : b ∈ Metric.sphere (0 : X) 1) (hfb : ‖f b‖ = 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : X) 1) b) :
    sMinus ‖f 0‖ ≤ ‖L b‖ := by
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  obtain ⟨l, hl_norm, hl_val⟩ := exists_dual_vector 𝕜 (f b) (by rw [hfb]; exact one_ne_zero)
  let p : ℂ → ℝ := fun t ↦ RCLike.re (l (f (t • b)))
  have hp_mem : ∀ t ∈ Metric.ball (0 : ℂ) 1, p t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have ht_ball : t • b ∈ Metric.ball (0 : X) 1 := by
      rw [mem_ball_zero_iff] at ht ⊢; simpa [norm_smul, hb_norm] using ht
    exact abs_lt.mp (by calc |p t| = |RCLike.re (l (f (t • b)))| := rfl
      _ ≤ ‖l (f (t • b))‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖l‖ * ‖f (t • b)‖ := l.le_opNorm _
      _ = ‖f (t • b)‖ := by rw [hl_norm, one_mul]
      _ < 1 := mem_ball_zero_iff.mp (hmaps ht_ball))
  have hp1 : p 1 = 1 := by simp [p, hl_val, hfb]
  let φ : Y →L[ℝ] ℝ := (RCLike.reCLM (K := 𝕜)).comp (l.restrictScalars ℝ)
  have hpd : HasDerivWithinAt (fun r : ℝ ↦ p (r • (1 : ℂ))) (RCLike.re (l (L b)))
      (Set.Icc 0 1) 1 := by
    have hcomp :=
      φ.hasFDerivAt.comp_hasDerivWithinAt 1 (hasDerivWithinAt_ray_closedBall hb_norm hf_diff)
    refine hcomp.congr (fun r _ ↦ ?_) (by simp [p, φ])
    dsimp [p, φ]
    congr 1; congr 1; congr 1
    simp
  have hs_le := harmonicOnNhd_real_strip_radial_deriv_ge
    (hf_ph.harmonicOnNhd_re_slice hb_norm l) hp_mem (by simp) hp1 hpd
  have hp0_le : p 0 ≤ ‖f 0‖ := by
    dsimp [p]
    rw [zero_smul]
    calc RCLike.re (l (f 0)) ≤ |RCLike.re (l (f 0))| := le_abs_self _
      _ ≤ ‖l (f 0)‖ := RCLike.abs_re_le_norm (l (f 0))
      _ ≤ ‖l‖ * ‖f 0‖ := l.le_opNorm _
      _ = ‖f 0‖ := by rw [hl_norm, one_mul]
  have hf0_lt : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  have hanti : sMinus ‖f 0‖ ≤ sMinus (p 0) := sMinus_strictAntiOn.antitoneOn
    ⟨(hp_mem 0 (mem_ball_self zero_lt_one)).1, (hp_mem 0 (mem_ball_self zero_lt_one)).2.le⟩
    ⟨by linarith [norm_nonneg (f 0)], hf0_lt.le⟩ hp0_le
  have hnorm_le : RCLike.re (l (L b)) ≤ ‖L b‖ := by
    calc RCLike.re (l (L b)) ≤ |RCLike.re (l (L b))| := le_abs_self _
      _ ≤ ‖l (L b)‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖l‖ * ‖L b‖ := l.le_opNorm _
      _ = ‖L b‖ := by rw [hl_norm, one_mul]
  exact hanti.trans (hs_le.trans hnorm_le)

/-- `DifferentiableAt ℝ` corollary of `theorem_3_1`. -/
theorem theorem_3_1_differentiableAt {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    {f : X → Y} {b : X}
    (hf_ph : IsBanachPluriharmonicOn 𝕜 f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hb : b ∈ Metric.sphere (0 : X) 1) (hfb : ‖f b‖ = 1)
    (hf_diff : DifferentiableAt ℝ f b) :
    sMinus ‖f 0‖ ≤ ‖fderiv ℝ f b b‖ :=
  theorem_3_1 hf_ph hmaps hb hfb hf_diff.hasFDerivAt.hasFDerivWithinAt

/-- Chen–Hamada–Ponnusamy–Vijayakumar Banach-space pluriharmonic boundary Schwarz lemma
(`Theorem 1.3`). -/
theorem theorem_1_3 {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    {f : X → Y} {L : X →L[ℝ] Y} {b : X}
    (hf_ph : IsBanachPluriharmonicOn 𝕜 f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hb : b ∈ Metric.sphere (0 : X) 1) (hfb : ‖f b‖ = 1)
    (hf_diff : HasFDerivWithinAt f L (Metric.closedBall (0 : X) 1) b) :
    max (2 / Real.pi - ‖f 0‖) ((1 - ‖f 0‖) / 2) ≤ ‖L b‖ := by
  have hs := theorem_3_1 hf_ph hmaps hb hfb hf_diff
  have hf0_lt : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
  exact max_le
    ((sMinus_ge_two_div_pi_sub (norm_nonneg _) hf0_lt).trans hs)
    ((sMinus_ge_one_sub_div_two ⟨by linarith [norm_nonneg (f 0)], hf0_lt.le⟩).trans hs)

/-- `DifferentiableAt ℝ` corollary of `theorem_1_3`. -/
theorem theorem_1_3_differentiableAt {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    {f : X → Y} {b : X}
    (hf_ph : IsBanachPluriharmonicOn 𝕜 f (Metric.ball 0 1))
    (hmaps : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hb : b ∈ Metric.sphere (0 : X) 1) (hfb : ‖f b‖ = 1)
    (hf_diff : DifferentiableAt ℝ f b) :
    max (2 / Real.pi - ‖f 0‖) ((1 - ‖f 0‖) / 2) ≤ ‖fderiv ℝ f b b‖ :=
  theorem_1_3 hf_ph hmaps hb hfb hf_diff.hasFDerivAt.hasFDerivWithinAt

end BanachPluriharmonic

end Papers.arxiv_2111_02384
end
