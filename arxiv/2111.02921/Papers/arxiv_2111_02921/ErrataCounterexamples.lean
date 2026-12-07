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

public import Papers.arxiv_2111_02921.OamGainRatios

/-!
# Counterexamples to Compiled Source Formula Discrepancies

This module establishes concrete numerical counterexamples disproving four literal algebraic
typos in the compiled TeX of
Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu,
*Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment*
(`arXiv:2111.02921v5`), confirming the corrected formulas formalized in
`Papers.arxiv_2111_02921.OamGainRatios`.

## Main declarations

- `Papers.arxiv_2111_02921.erratum_gi_gj_missing_factor_counterexample`: disproves the raw
  exponent in `\eqref{equ.gi_gj}` (`chapters/Sec4_Constellation.tex`, line 106), which omits the
  reference-wavelength factor $\lambda_a / \lambda_i$.
- `Papers.arxiv_2111_02921.erratum_aij1_aij2_z_dependence_counterexample`: disproves the raw
  two-position ratio `\eqref{equ.aij1_aij2}` (`chapters/Sec4_Constellation.tex`, line 115), which
  claims $a_{i,j}^l(\beta_1, z_1) / a_{i,j}^l(\beta_2, z_2) = 1$ whenever $\beta_1 = \beta_2$ even
  for $l \neq 0$ and $z_1 \neq z_2$.
- `Papers.arxiv_2111_02921.erratum_zFactor_limit_ne_one_counterexample`: disproves the claim
  (`chapters/Sec4_Constellation.tex`, line 108) that the axial distance factor in
  `\eqref{equ.gi_gj}` converges to $1$ as $z \to \infty$ when $\lambda_i > \lambda_j$ and
  $l \neq 0$.
- `Papers.arxiv_2111_02921.erratum_boundaryGainRatio_sign_counterexample`: disproves the raw
  positive exponent sign in `\eqref{equ.OAM_link_gain_deltabeta}`
  (`chapters/Sec4_Constellation.tex`, line 153).

## Source correspondence

- `chapters/Sec4_Constellation.tex`: `\eqref{equ.gi_gj}` (line 106), line 108,
  `\eqref{equ.aij1_aij2}` (line 115), and `\eqref{equ.OAM_link_gain_deltabeta}` (line 153).

## Formalization Notes

- Each theorem in this file provides a verified witness showing that the literal raw expression in
  the compiled TeX differs from the exact Laguerre–Gaussian link gain ratio derived from
  `\eqref{equ.OAM_link_gain}`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2111_02921

/-- Counterexample to the raw exponent in Equation `\eqref{equ.gi_gj}`
(`chapters/Sec4_Constellation.tex`, line 106): for $l = 1$, $l_m = 1$, $\lambda_a = 1$,
$\lambda_i = 2$, $\lambda_j = 1$, $\beta = 1$, $z = 1$, $z_R = \pi$, the true link gain ratio
$a_{i,j}^l(\beta, z)$ has exponent $\beta^2 |l_m| (\lambda_a / \lambda_i)(\lambda_i / \lambda_j - 1)
= 1/2$, whereas the raw paper formula omits $\lambda_a / \lambda_i$ and yields exponent $1$. -/
theorem erratum_gi_gj_missing_factor_counterexample :
    let lam_i : ℝ := 2
    let lam_j : ℝ := 1
    let zR : ℝ := Real.pi
    let ω_a : ℝ := 1
    let ω_i : ℝ := Real.sqrt 2
    let ω_j : ℝ := 1
    let l : ℤ := 1
    let l_m : ℤ := 1
    let β : ℝ := 1
    let z : ℝ := 1
    let trueRatio :=
      oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z /
        oamLinkGain lam_j ω_j zR l (β * maxStrengthRadius ω_a zR l_m z) z
    let rawPaperFormula :=
      (lam_j / lam_i) ^ ((l.natAbs : ℤ) - 2) *
        ((ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
          (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2)) *
        Real.exp (β ^ 2 * (l_m.natAbs : ℝ) * (lam_i / lam_j - 1))
    trueRatio ≠ rawPaperFormula := by
  dsimp only
  have hzR_i : Real.pi * (Real.sqrt 2) ^ 2 / 2 = Real.pi := by
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hzR_j : Real.pi * (1 : ℝ) ^ 2 / 1 = Real.pi := by ring
  rw [wavelengthGainRatio_eq (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hzR_i hzR_j hzR_j
    (by decide) (by decide) (by norm_num) (by norm_num)]
  simp only [Int.natAbs_one, Nat.cast_one]
  have hpref :
      ((2 : ℝ) / 1) ^ (2 : ℤ) * ((1 : ℝ) / 2) ^ (1 : ℕ) = ((1 : ℝ) / 2) ^ ((1 : ℤ) - 2) := by
    norm_num
  have hdist_pos :
      0 < ((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2) /
        ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2) := by
    positivity
  have hpow_ne : (((1 : ℝ) / 2) ^ ((1 : ℤ) - 2)) ≠ 0 := by norm_num
  intro heq
  rw [hpref] at heq
  simp only [mul_assoc] at heq
  have hexp_eq :
      Real.exp ((1 : ℝ) ^ 2 * (1 * (1 / 2 * (2 / 1 - 1)))) =
        Real.exp ((1 : ℝ) ^ 2 * (1 * (2 / 1 - 1))) := by
    have hmul := mul_left_cancel₀ hpow_ne heq
    have hdist_pos' :
        0 < ((1 : ℝ) ^ 2 * (1 / 2 * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2)) + (1 : ℝ) ^ 2) /
          ((Real.sqrt 2) ^ 2 * (1 / 2 * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2)) + (1 : ℝ) ^ 2) := by
      positivity
    exact mul_left_cancel₀ (ne_of_gt hdist_pos') hmul
  have harg := Real.exp_injective hexp_eq
  linarith

/-- Counterexample to the first line of Equation `\eqref{equ.aij1_aij2}`
(`chapters/Sec4_Constellation.tex`, line 115): for $l = 1 \neq 0$, $\beta_1 = \beta_2 = 1$,
$z_1 = 1$, and $z_2 = 2$, the true ratio $a_{i,j}^l(\beta_1, z_1) / a_{i,j}^l(\beta_2, z_2)$
depends on $z_1, z_2$ and is strictly less than $1$, refuting the paper's claim that it equals
$\exp(|l_m|(\lambda_i/\lambda_j - 1)(\beta_1^2 - \beta_2^2)) = 1$. -/
theorem erratum_aij1_aij2_z_dependence_counterexample :
    let lam_i : ℝ := 2
    let lam_j : ℝ := 1
    let zR : ℝ := Real.pi
    let ω_a : ℝ := 1
    let ω_i : ℝ := Real.sqrt 2
    let ω_j : ℝ := 1
    let l : ℤ := 1
    let l_m : ℤ := 1
    let β : ℝ := 1
    let z₁ : ℝ := 1
    let z₂ : ℝ := 2
    let a := fun z ↦
      oamLinkGain lam_i ω_i zR l (β * maxStrengthRadius ω_a zR l_m z) z /
        oamLinkGain lam_j ω_j zR l (β * maxStrengthRadius ω_a zR l_m z) z
    a z₁ / a z₂ ≠ Real.exp ((l_m.natAbs : ℝ) * (lam_i / lam_j - 1) * (β ^ 2 - β ^ 2)) := by
  dsimp only
  have hzR_i : Real.pi * (Real.sqrt 2) ^ 2 / 2 = Real.pi := by
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hzR_j : Real.pi * (1 : ℝ) ^ 2 / 1 = Real.pi := by ring
  rw [wavelengthGainRatio_posRatio_eq (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hzR_i hzR_j hzR_j
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, Int.natAbs_one, Nat.cast_one]
  intro heq
  have hω : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hstrict :
      ((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2) /
          ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2) <
        ((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) + (2 : ℝ) ^ 2) /
          ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) + (2 : ℝ) ^ 2) := by
    have hmono := wavelengthGainRatio_zFactor_strictMono (by norm_num) hω Real.pi_ne_zero
      (l := 1) (by decide) (z₁ := 1) (z₂ := 2) (by norm_num) (by norm_num)
    simp only [Int.natAbs_one, Nat.cast_one] at hmono
    exact hmono
  have hpos₂ :
      0 < ((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) + (2 : ℝ) ^ 2) /
        ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) + (2 : ℝ) ^ 2) := by
    positivity
  have hdiv :
      (((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2) /
          ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (1 : ℝ) ^ 2 / Real.pi ^ 2) + (1 : ℝ) ^ 2)) /
        (((1 : ℝ) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) + (2 : ℝ) ^ 2) /
          ((Real.sqrt 2) ^ 2 * ((1 : ℝ) / 2) * (1 + (2 : ℝ) ^ 2 / Real.pi ^ 2) +
            (2 : ℝ) ^ 2)) < 1 :=
    (div_lt_one hpos₂).mpr hstrict
  linarith

/-- Counterexample to the asymptotic limit claim in `chapters/Sec4_Constellation.tex`, line 108:
for $l = 2$, $\lambda_i = 2 > \lambda_j = 1$, $\omega_i = \sqrt{2}$, $\omega_j = 1$, $z_R = \pi$,
the axial distance factor is strictly bounded above by $(1 + 1/\pi^2) / (1 + 2/\pi^2) < 1$ for
all $z \neq 0$, so it cannot converge to $1$ as $z \to \infty$. -/
theorem erratum_zFactor_limit_ne_one_counterexample (z : ℝ) (hz : z ≠ 0) :
    let ω_i : ℝ := Real.sqrt 2
    let ω_j : ℝ := 1
    let zR : ℝ := Real.pi
    let l : ℤ := 2
    let zFactor :=
      (ω_j ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2) /
        (ω_i ^ 2 * ((l.natAbs : ℝ) / 2) * (1 + z ^ 2 / zR ^ 2) + z ^ 2)
    zFactor < (1 + (1 : ℝ) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) /
      (1 + (Real.sqrt 2) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) ∧
    (1 + (1 : ℝ) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) /
      (1 + (Real.sqrt 2) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) < 1 := by
  dsimp only
  change ((1 : ℝ) ^ 2 * ((2 : ℝ) / 2) * (1 + z ^ 2 / Real.pi ^ 2) + z ^ 2) /
      ((Real.sqrt 2) ^ 2 * ((2 : ℝ) / 2) * (1 + z ^ 2 / Real.pi ^ 2) + z ^ 2) <
    (1 + (1 : ℝ) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) /
      (1 + (Real.sqrt 2) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) ∧
    (1 + (1 : ℝ) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) /
      (1 + (Real.sqrt 2) ^ 2 * ((2 : ℝ) / 2) / Real.pi ^ 2) < 1
  have hω : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_,
    wavelengthGainRatio_zFactor_limit_lt_one (by norm_num) hω Real.pi_ne_zero (l := 2) (by decide)⟩
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hpi2 : (Real.pi : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hrew :
      ((1 : ℝ) ^ 2 * (2 / 2) * (1 + z ^ 2 / Real.pi ^ 2) + z ^ 2) /
        ((Real.sqrt 2) ^ 2 * (2 / 2) * (1 + z ^ 2 / Real.pi ^ 2) + z ^ 2) =
      ((1 : ℝ) ^ 2 * (2 / 2) * (z ^ 2)⁻¹ + (1 + (1 : ℝ) ^ 2 * (2 / 2) / Real.pi ^ 2)) /
        ((Real.sqrt 2) ^ 2 * (2 / 2) * (z ^ 2)⁻¹ +
          (1 + (Real.sqrt 2) ^ 2 * (2 / 2) / Real.pi ^ 2)) := by
    field_simp [hz2, hpi2]
    ring
  rw [hrew]
  have hden₁ : 0 < (Real.sqrt 2) ^ 2 * (2 / 2) * (z ^ 2)⁻¹ +
      (1 + (Real.sqrt 2) ^ 2 * (2 / 2) / Real.pi ^ 2) := by positivity
  have hden₂ : 0 < 1 + (Real.sqrt 2) ^ 2 * (2 / 2) / Real.pi ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden₁ hden₂]
  field_simp [hpi2, hz2]
  rw [div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hz)]
  have hpi2_pos : 0 < (Real.pi : ℝ) ^ 2 := sq_pos_of_ne_zero Real.pi_ne_zero
  have hωsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [sq_pos_of_pos hpi2_pos]

/-- Counterexample to the positive exponent sign in Equation `\eqref{equ.OAM_link_gain_deltabeta}`
(`chapters/Sec4_Constellation.tex`, line 153): for $l = 1$, $l_m = 1$, $\lambda_a = 1$,
$\lambda_i = 1$, $z_R = \pi$, $\omega_i = \omega_a = 1$, $z = 1$, and $\Delta\beta = 1/2 < 1 =
\beta_{i,\max}^l$, the true boundary gain ratio $a_r$ equals $9 e^{-2}$, whereas the raw paper
formula has $+4\Delta\beta \beta_{i,\max}^l$ in the exponent and yields $9 e^2$. -/
theorem erratum_boundaryGainRatio_sign_counterexample :
    let lam : ℝ := 1
    let ω : ℝ := 1
    let zR : ℝ := Real.pi
    let l : ℤ := 1
    let l_m : ℤ := 1
    let z : ℝ := 1
    let bmax := betaMax lam lam l l_m
    let dβ : ℝ := 1 / 2
    let r_max := maxStrengthRadius ω zR l_m z
    let trueAr :=
      oamLinkGain lam ω zR l ((bmax + dβ) * r_max) z /
        oamLinkGain lam ω zR l ((bmax - dβ) * r_max) z
    let rawPaperFormula :=
      (1 + 2 * dβ / (bmax - dβ)) ^ (2 * l.natAbs) *
        Real.exp (((l_m.natAbs : ℝ) * lam / lam) * 4 * dβ * bmax)
    trueAr ≠ rawPaperFormula := by
  dsimp only
  have hzR : Real.pi * (1 : ℝ) ^ 2 / 1 = Real.pi := by ring
  have hbmax : betaMax 1 1 1 1 = 1 := by
    rw [betaMax_def]
    simp
  rw [boundaryGainRatio_eq (by norm_num) (by norm_num) (by norm_num) hzR hzR
    (by decide) (by decide) (by rw [hbmax]; norm_num) (by norm_num)]
  rw [hbmax]
  simp only [Int.natAbs_one, Nat.cast_one]
  intro heq
  have hpref :
      ((1 + 2 * ((1 : ℝ) / 2) / (1 - 1 / 2)) ^ (2 * 1)) ≠ 0 := by norm_num
  have hexp_eq := mul_left_cancel₀ hpref heq
  have harg := Real.exp_injective hexp_eq
  linarith

end Papers.arxiv_2111_02921
