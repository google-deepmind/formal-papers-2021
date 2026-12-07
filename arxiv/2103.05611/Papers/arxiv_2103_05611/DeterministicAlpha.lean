module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.Deterministic

import Mathlib.Topology.Order.IntermediateValue

/-!
# General-$\alpha$ Deterministic Regime Ratio Properties (Lemma D.1)

This module formalizes the general-$\alpha$ deterministic regime functions $\tilde{v}_\alpha$,
$\underline{q}_\alpha$, $R_{1,\alpha}$, $R_{2,\alpha}$, $R_{3,\alpha}$, and Lemma D.1
(`ratio_alpha_properties`, `Main_MS_paper_R1.tex:2886--2958, 3247--3339`) for all
$\alpha \in [0, 1]$ and $q \in (0, 1)$ (Items 1–3) as well as $\alpha \in \{0, 1\}$ (Item 4),
building on `Papers.arxiv_2103_05611.DeterministicRegular` and
`Papers.arxiv_2103_05611.Deterministic`.

## Main definitions

* `Papers.arxiv_2103_05611.vTilde`: threshold $\tilde{v}_\alpha$ (`eq:vtilde`).
* `Papers.arxiv_2103_05611.qLower`: critical conversion rate $\underline{q}_\alpha$ (`eq:qlow`).
* `Papers.arxiv_2103_05611.alphaRatio1`, `Papers.arxiv_2103_05611.alphaRatio2`,
  `Papers.arxiv_2103_05611.alphaRatio3`: general-$\alpha$ regime ratios
  $R_{1,\alpha}(p, q), R_{2,\alpha}(p, q), R_{3,\alpha}(p, q)$.

## Main results

* `Papers.arxiv_2103_05611.qLower_lt_gammaAlpha_vTilde`: $\underline{q}_\alpha <
  \Gamma_\alpha(\tilde{v}_\alpha)$ for all $\alpha \in [0, 1]$.
* `Papers.arxiv_2103_05611.ratio_alpha_item1`, `Papers.arxiv_2103_05611.ratio_alpha_item2`,
  `Papers.arxiv_2103_05611.ratio_alpha_item3`: Items 1–3 of Lemma D.1
  (`ratio_alpha_properties`) for all $\alpha \in [0, 1]$ and $q \in (0, 1)$.
* `Papers.arxiv_2103_05611.ratio_alpha_properties`: unified statement of Lemma D.1 (Items 1–3
  for all $\alpha \in [0, 1]$, $q \in (0, 1)$; Item 4 for $\alpha \in \{0, 1\}$).

## Formalization notes

* At $p = 1$, `alphaRatio1` uses the continuous left-hand limit $q$ (matching `detRatioPb` and
  `Main_MS_paper_R1.tex:3299`).
* In the proof of Item 2 (`Main_MS_paper_R1.tex:3322`), the source text writes
  $\lim_{p \to 1} R_{12,\alpha,q}(p) = 0$; the actual limit is $q < 1$, which still strictly
  separates $R_{12,\alpha,q}(1) = q < 1$ from $R_{12,\alpha,q}(\underline{r}_\alpha(1, q)) =
  1 + \Gamma_\alpha^{-1}(q) > 1$ for $q \in (0, 1)$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2103_05611

/-! ### Thresholds $\tilde{v}_\alpha$, $\underline{q}_\alpha$, and regime ratios
$R_{1,\alpha}, R_{2,\alpha}, R_{3,\alpha}$ -/

/-- Threshold $\tilde{v}_\alpha = \max_{x \ge 0} x \Gamma_\alpha(x)$ (`eq:vtilde`,
`Main_MS_paper_R1.tex:2888--2892`), equal to $1$ for $\alpha = 0$, $\alpha^{\alpha/(1-\alpha)}$
for $\alpha \in (0, 1)$, and $e^{-1}$ for $\alpha = 1$. -/
def vTilde (α : ℝ) : ℝ :=
  if α = 0 then 1 else if α < 1 then α ^ (α / (1 - α)) else Real.exp (-1)

theorem vTilde_def (α : ℝ) :
    vTilde α = if α = 0 then 1 else if α < 1 then α ^ (α / (1 - α)) else Real.exp (-1) := by
  rfl

@[simp]
theorem vTilde_zero : vTilde 0 = 1 := by simp [vTilde_def]

@[simp]
theorem vTilde_one : vTilde 1 = Real.exp (-1) := by simp [vTilde_def]

theorem vTilde_pos {α : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) : 0 < vTilde α := by
  rw [vTilde_def]
  split_ifs with h0 _
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (lt_of_le_of_ne hα0 (Ne.symm h0)) _
  · exact Real.exp_pos (-1)

/-- Critical conversion rate $\underline{q}_\alpha$ (`eq:qlow`,
`Main_MS_paper_R1.tex:2893--2896`), equal to $0$ for $\alpha = 0$ and
$\Gamma_\alpha(1/\alpha)$ for $\alpha \in (0, 1]$. -/
def qLower (α : ℝ) : ℝ :=
  if α = 0 then 0 else gammaAlpha α (1 / α)

theorem qLower_def (α : ℝ) :
    qLower α = if α = 0 then 0 else gammaAlpha α (1 / α) := by
  rfl

@[simp]
theorem qLower_zero : qLower 0 = 0 := by simp [qLower_def]

@[simp]
theorem qLower_one : qLower 1 = Real.exp (-1) := by simp [qLower_def]

theorem qLower_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 0 ≤ qLower α := by
  rw [qLower_def]
  split_ifs
  · exact le_rfl
  · exact (gammaAlpha_pos hα1 (div_nonneg zero_le_one hα0)).le

theorem qLower_lt_gammaAlpha_vTilde {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qLower α < gammaAlpha α (vTilde α) := by
  rw [qLower_def, vTilde_def]
  split_ifs with h0 h1
  · subst h0
    simp [gammaAlpha_zero_alpha (by norm_num : (-1 : ℝ) < 1)]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    have hv_lt_one : α ^ (α / (1 - α)) < 1 :=
      Real.rpow_lt_one hα0 h1 (div_pos hα_pos (sub_pos.2 h1))
    have hv_lt_inv : α ^ (α / (1 - α)) < 1 / α :=
      hv_lt_one.trans ((one_lt_div hα_pos).2 h1)
    exact gammaAlpha_strictAntiOn hα1
      (Real.rpow_nonneg hα0 _) (div_nonneg zero_le_one hα0) hv_lt_inv
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 h1)
    subst hα_eq
    have hexp_lt : Real.exp (-1) < 1 / 1 := by simp
    exact gammaAlpha_strictAntiOn le_rfl (Real.exp_pos (-1)).le (by norm_num) hexp_lt

/-- Left-regime worst-case ratio $R_{1,\alpha}(p, q)$ (`Main_MS_paper_R1.tex:2943`) using the
continuous left-hand limit $q$ at $p = 1$. -/
def alphaRatio1 (α p q : ℝ) : ℝ :=
  if p < 1 then p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else p * q

theorem alphaRatio1_def (α p q : ℝ) :
    alphaRatio1 α p q =
      if p < 1 then p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else p * q := by
  rfl

/-- Incumbent-mass worst-case ratio $R_{2,\alpha}(p, q) = p$ (`Main_MS_paper_R1.tex:2944`). -/
def alphaRatio2 (_α p _q : ℝ) : ℝ := p

theorem alphaRatio2_def (α p q : ℝ) : alphaRatio2 α p q = p := by
  rfl

/-- Right-regime worst-case ratio $R_{3,\alpha}(p, q)$ (`Main_MS_paper_R1.tex:2945`). -/
def alphaRatio3 (α p q : ℝ) : ℝ :=
  p * detPbRightConst α q * condSurvivalH α p 0 1 1 q

theorem alphaRatio3_def (α p q : ℝ) :
    alphaRatio3 α p q = p * detPbRightConst α q * condSurvivalH α p 0 1 1 q := by
  rfl

theorem detRatioPb_eq_min_alphaRatio {α q p : ℝ} (hp0 : 0 ≤ p) :
    detRatioPb α q p = min (alphaRatio1 α p q) (min (alphaRatio2 α p q) (alphaRatio3 α p q)) := by
  rw [detRatioPb_def, mul_min_of_nonneg _ _ hp0, mul_min_of_nonneg _ _ hp0, mul_one,
    min_comm (p * (detPbRightConst α q * condSurvivalH α p 0 1 1 q)) p]
  simp only [alphaRatio1_def, alphaRatio2_def, alphaRatio3_def]
  congr 1
  · split_ifs <;> ring
  · rw [mul_assoc]

theorem alphaRatio1_zero {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hpq : q ≤ p) (hp1 : p ≤ 1) :
    alphaRatio1 0 p q = regRatio1 p q := by
  have hp_pos : 0 < p := hq0.trans_le hpq
  have hη : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq1
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp [alphaRatio1_def, regRatio1_def]
  · rw [alphaRatio1_def, ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h]
    have hmu : muAlpha 0 q p = 1 - Real.sqrt ((1 - p) * (1 - q)) := by
      rw [muAlpha_def, gammaAlphaInv_zero_alpha]
      have hpow : q ^ ((0 : ℝ) - 1) = q⁻¹ := by norm_num [Real.rpow_neg_one]
      dsimp only
      rw [hpow]
      simp only [zero_mul, sub_zero]
      have h1_eq : (0 : ℝ) ^ 2 + 4 * (q⁻¹ - 1) * (1 - p) * q⁻¹ =
          (1 - p) * (1 - q) * (2 * q⁻¹) ^ 2 := by
        field_simp [hq0.ne']; ring
      rw [h1_eq, Real.sqrt_mul (mul_nonneg (sub_pos.2 hp_lt1).le h1q_pos.le),
        Real.sqrt_sq (by positivity), mul_div_cancel_right₀ _ (by positivity)]
    rw [hmu]
    set x : ℝ := Real.sqrt (1 - p); set y : ℝ := Real.sqrt (1 - q)
    have hx0 : 0 < x := Real.sqrt_pos.2 (sub_pos.2 hp_lt1)
    have hy0 : 0 < y := Real.sqrt_pos.2 h1q_pos
    have hx_sq : x ^ 2 = 1 - p := Real.sq_sqrt (sub_pos.2 hp_lt1).le
    have hy_sq : y ^ 2 = 1 - q := Real.sq_sqrt h1q_pos.le
    have hxy : x ≤ y := Real.sqrt_le_sqrt (sub_le_sub_left hpq 1)
    have hy1 : y < 1 := by nlinarith
    have hμ_pos : 0 < 1 - x * y := sub_pos.2 (by nlinarith)
    rw [Real.sqrt_mul (sub_pos.2 hp_lt1).le (1 - q)]
    rcases eq_or_lt_of_le hpq with hp_eq | hqp
    · have hxy_eq : x * y = 1 - p := by
        have hxy' : x = y := by dsimp [x, y]; rw [hp_eq]
        rw [← hxy', ← sq]; exact hx_sq
      rw [show 1 - x * y = p by linarith, condSurvivalH_self, mul_one, regRatio1_def,
        Real.sqrt_mul (sub_pos.2 hp_lt1).le, show x * y = 1 - p from hxy_eq,
        show 1 - (1 - p) = p by ring, ← hp_eq]
      field_simp [hp_pos.ne']
    · have hxy_lt : x < y := Real.sqrt_lt_sqrt (sub_pos.2 hp_lt1).le (sub_lt_sub_left hqp 1)
      have hμp : 1 - x * y < p := by nlinarith
      have harg : (-1 : ℝ) < (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) := by
        have : 0 ≤ (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) :=
          mul_nonneg hη.le (div_nonneg (sub_pos.2 hμp).le (by linarith [mul_pos hx0 hy0]))
        linarith
      rw [condSurvivalH_of_gt hμp hq0, one_mul, div_one, gammaAlphaInv_zero_alpha,
        gammaAlpha_zero_alpha harg, regRatio1_def, Real.sqrt_mul (sub_pos.2 hp_lt1).le]
      have hp' : p = 1 - x ^ 2 := by linarith
      have hq' : q = 1 - y ^ 2 := by linarith
      have hden : 0 < 1 + (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) := by linarith
      change p * (1 + (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))))⁻¹ /
          (1 - x * y) = p * q / (1 - x * y) ^ 2
      have hden' : 0 < 1 + ((1 - y ^ 2)⁻¹ - 1) *
          ((1 - x ^ 2 - (1 - x * y)) / (1 - (1 - x * y))) := by rw [← hp', ← hq']; exact hden
      rw [hp', hq']
      have hxy_ne : x * y - x ^ 2 * y ^ 2 ≠ 0 := by nlinarith [hx0, hy0, hμ_pos]
      field_simp [hden'.ne', (show (1 - y ^ 2 : ℝ) ≠ 0 by linarith), hx0.ne', hy0.ne',
        hμ_pos.ne']
      rw [show (1 - y ^ 2) * (1 - (1 - x * y)) +
            (1 - (1 - y ^ 2)) * (1 - x ^ 2 - (1 - x * y)) = x * y - x ^ 2 * y ^ 2 by ring,
        div_eq_iff hxy_ne]
      ring

theorem alphaRatio3_zero {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) :
    alphaRatio3 0 p q = regRatio3 p q := by
  have hη0 : 0 ≤ q⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hq0).2 hq1)
  have harg : (-1 : ℝ) < (q⁻¹ - 1) * p := by linarith [mul_nonneg hη0 hp0]
  rw [alphaRatio3_def, detPbRightConst_def, ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h,
    zero_div, Real.rpow_zero, one_mul, condSurvivalH_zero_one_eq hq0 hp0, div_one,
    gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha harg, regRatio3_def]
  have hden1 : 0 < 1 + (q⁻¹ - 1) * p := by linarith
  have hden2 : 0 < 1 - (1 - q) * (1 - p) := by
    have hEq : 1 - (1 - q) * (1 - p) = q * (1 + (q⁻¹ - 1) * p) := by
      field_simp [hq0.ne']; ring
    rw [hEq]; exact mul_pos hq0 hden1
  field_simp [hq0.ne', hden1.ne', hden2.ne']
  ring

theorem alphaRatio3_one {p q : ℝ} (hq0 : 0 < q) (hp0 : 0 ≤ p) :
    alphaRatio3 1 p q = mhrRatio2 p q := by
  rw [alphaRatio3_def, detPbRightConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
    condSurvivalH_zero_one_eq hq0 hp0, div_one, gammaAlphaInv_one_eq, gammaAlpha_one,
    mhrRatio2_def, Real.rpow_def_of_pos hq0, show -(-Real.log q * p) = Real.log q * p by ring]
  ring

/-! ### Threshold identities and maximum of $x \Gamma_\alpha(x)$ -/

theorem detPbRightConst_eq_div_vTilde {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    detPbRightConst α q = gammaAlphaInv α q / vTilde α := by
  rw [detPbRightConst_def, vTilde_def]
  by_cases h0 : α = 0
  · subst h0; simp [gammaAlphaInv_def]
  · by_cases hlt : α < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have h1α : (1 - α) ≠ 0 := (sub_pos.2 hlt).ne'
      have ha1 : (α - 1) ≠ 0 := sub_ne_zero.2 hlt.ne
      rw [show α / (α - 1) = -(α / (1 - α)) by field_simp [h1α, ha1]; ring, Real.rpow_neg hα0]
      ring
    · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 hlt)
      subst hα_eq
      simp [gammaAlphaInv_one_eq, Real.exp_neg, mul_comm]

theorem gammaAlpha_vTilde_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < gammaAlpha α (vTilde α) :=
  gammaAlpha_pos hα1 (vTilde_pos hα0 hα1).le

theorem gammaAlpha_vTilde_lt_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    gammaAlpha α (vTilde α) < 1 := by
  simpa using gammaAlpha_strictAntiOn hα1 le_rfl (vTilde_pos hα0 hα1).le (vTilde_pos hα0 hα1)

theorem x_mul_gammaAlpha_le_vTilde {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx0 : 0 ≤ x) :
    x * gammaAlpha α x ≤ vTilde α := by
  by_cases h0 : α = 0
  · subst h0
    rw [gammaAlpha_zero_alpha (by linarith), vTilde_zero, ← div_eq_mul_inv,
      div_le_one (by linarith)]
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    have hv : α < 1 → 0 - 1 / ((1 - α) * 1) < x := fun h1 ↦ by
      have : 0 < 1 / ((1 - α) * 1) := div_pos zero_lt_one (mul_pos (sub_pos.2 h1) zero_lt_one)
      linarith
    have hmax := mul_gammaAlpha_sub_le_max_of_pos hα_pos hα1 zero_lt_one hv
      (by norm_num : (0 : ℝ) < 1 - (1 - α) * 1 * 0)
    simp only [sub_zero, one_mul, mul_one, mul_zero] at hmax
    refine hmax.trans_eq ?_
    rw [vTilde_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases hlt : α < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, gammaAlpha_of_lt_one hlt]
      have h1α : 0 < 1 - α := sub_pos.2 hlt
      have hbase : 1 + (1 - α) * (1 / α) = α⁻¹ := by field_simp [hα_pos.ne']; ring
      rw [one_div, ← one_div α, hbase, Real.inv_rpow hα0, ← Real.rpow_neg hα0, neg_neg, one_div,
        ← Real.rpow_neg_one α, ← Real.rpow_add hα_pos]
      congr 1
      field_simp [h1α.ne']
      ring
    · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 hlt)
      subst hα_eq
      simp

theorem qLower_le_iff {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) :
    qLower α ≤ q ↔ α * gammaAlphaInv α q ≤ 1 := by
  by_cases h0 : α = 0
  · subst h0
    simp [qLower_zero, hq0.le]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    rw [qLower_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      gammaAlpha_gammaAlphaInv_le_iff hα1 (div_nonneg zero_le_one hα0) hq0,
      le_div_iff₀' hα_pos]

/-! ### General-$\alpha$ properties of $\mu_{\alpha, q}$ and regime ratios on
$[\underline{r}_\alpha, 1]$ -/

/-- Inverse of $\mu_{\alpha, q}$ on $[\underline{r}_\alpha(1, q), 1]$
(`Main_MS_paper_R1.tex:3265`). -/
def muAlphaInv (α q μ : ℝ) : ℝ :=
  1 - q ^ (α - 1) * (1 - μ) ^ 2 / (gammaAlphaInv α q * (1 - α * (1 - μ)))

theorem muAlphaInv_def (α q μ : ℝ) :
    muAlphaInv α q μ =
      1 - q ^ (α - 1) * (1 - μ) ^ 2 / (gammaAlphaInv α q * (1 - α * (1 - μ))) := by
  rfl

theorem muAlpha_one (α q : ℝ) : muAlpha α q 1 = 1 := by
  simp [muAlpha_def]

theorem muAlpha_rLower {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    muAlpha α q (rLower α 1 q) = rLower α 1 q := by
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hr0 : 0 ≤ rLower α 1 q := (rLower_pos hα1 zero_lt_one hq0 hq1.le).le
  have hr1 : rLower α 1 q ≤ 1 := (rLower_lt_w zero_lt_one hq0 hq1).le
  obtain ⟨_, _, _, hbounds, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hr0 hr1
  obtain ⟨hlo, hhi⟩ := hbounds le_rfl
  have hr_sub : 1 - rLower α 1 q = gammaAlphaInv α q / (1 + gammaAlphaInv α q) := by
    rw [rLower_def]
    field_simp [(by positivity : gammaAlphaInv α q + 1 ≠ 0)]
    ring
  linarith

theorem muAlpha_mem_Icc {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    muAlpha α q p ∈ Set.Icc (rLower α 1 q) p := by
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hp0 : 0 ≤ p := (rLower_pos hα1 zero_lt_one hq0 hq1.le).le.trans hp.1
  obtain ⟨_, _, _, hbounds, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp.2
  obtain ⟨hlo, hhi⟩ := hbounds hp.1
  have hr_sub : 1 - rLower α 1 q = gammaAlphaInv α q / (1 + gammaAlphaInv α q) := by
    rw [rLower_def]
    field_simp [(by positivity : gammaAlphaInv α q + 1 ≠ 0)]
    ring
  exact ⟨by linarith, by linarith⟩

theorem muAlpha_inv_eq {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p = muAlphaInv α q (muAlpha α q p) := by
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  obtain ⟨hX0, hX1, hroot, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp1
  have h1αX : 0 < 1 - α * (1 - muAlpha α q p) := by nlinarith
  have h1p : 1 - p = q ^ (α - 1) * (1 - muAlpha α q p) ^ 2 /
      (gammaAlphaInv α q * (1 - α * (1 - muAlpha α q p))) := by
    field_simp [hη.ne', h1αX.ne']
    linear_combination -hroot
  rw [muAlphaInv_def]
  linarith

private lemma muAlphaInv_strictMonoOn {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (muAlphaInv α q) (Set.Ioc 0 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hqpow : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
  let X₁ : ℝ := 1 - μ₁
  let X₂ : ℝ := 1 - μ₂
  have hX₁_lt1 : X₁ < 1 := by dsimp [X₁]; linarith [hμ₁.1]
  have hX₂_nn : 0 ≤ X₂ := by dsimp [X₂]; linarith [hμ₂.2]
  have hX_lt : X₂ < X₁ := by dsimp [X₁, X₂]; linarith
  have h1αX₁ : 0 < 1 - α * X₁ := by dsimp [X₁]; nlinarith [hμ₁.1]
  have h1αX₂ : 0 < 1 - α * X₂ := by dsimp [X₂]; nlinarith [hμ₂.1, hμ₂.2]
  rw [muAlphaInv_def, muAlphaInv_def]
  change 1 - q ^ (α - 1) * X₁ ^ 2 / (gammaAlphaInv α q * (1 - α * X₁)) <
    1 - q ^ (α - 1) * X₂ ^ 2 / (gammaAlphaInv α q * (1 - α * X₂))
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (mul_pos hη h1αX₂) (mul_pos hη h1αX₁)]
  have hdiff : X₁ ^ 2 * (1 - α * X₂) - X₂ ^ 2 * (1 - α * X₁) =
      (X₁ - X₂) * (X₁ * (1 - α * X₂) + X₂) := by ring
  have hpos : 0 < (X₁ - X₂) * (X₁ * (1 - α * X₂) + X₂) :=
    mul_pos (sub_pos.2 hX_lt) (add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1αX₂) hX₂_nn)
  have hlt' : X₂ ^ 2 * (1 - α * X₁) < X₁ ^ 2 * (1 - α * X₂) := by linarith
  have hmul := mul_lt_mul_of_pos_left hlt' (mul_pos hqpow hη)
  linarith

theorem muAlpha_strictMonoOn {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (muAlpha α q) (Set.Icc (rLower α 1 q) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp12
  by_contra! hle
  have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hμ₁ := muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₁
  have hμ₂ := muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₂
  have hμ₁_ioc : muAlpha α q p₁ ∈ Set.Ioc 0 1 := ⟨hr_pos.trans_le hμ₁.1, hμ₁.2.trans hp₁.2⟩
  have hμ₂_ioc : muAlpha α q p₂ ∈ Set.Ioc 0 1 := ⟨hr_pos.trans_le hμ₂.1, hμ₂.2.trans hp₂.2⟩
  have hinv1 := muAlpha_inv_eq hα0 hα1 hq0 hq1 (hr_pos.le.trans hp₁.1) hp₁.2
  have hinv2 := muAlpha_inv_eq hα0 hα1 hq0 hq1 (hr_pos.le.trans hp₂.1) hp₂.2
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : p₁ = p₂ := by rw [hinv1, hinv2, heq]
    exact hp12.ne this
  · have := muAlphaInv_strictMonoOn hα0 hα1 hq0 hq1 hμ₂_ioc hμ₁_ioc hlt
    linarith

theorem muAlpha_monotoneOn {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    MonotoneOn (muAlpha α q) (Set.Icc (rLower α 1 q) 1) :=
  (muAlpha_strictMonoOn hα0 hα1 hq0 hq1).monotoneOn

theorem muAlpha_continuous (α q : ℝ) : Continuous (muAlpha α q) := by
  have hfun : muAlpha α q = fun p ↦
      1 - (Real.sqrt ((α * gammaAlphaInv α q * (1 - p)) ^ 2 +
          4 * gammaAlphaInv α q * (1 - p) * q ^ (α - 1)) -
        α * gammaAlphaInv α q * (1 - p)) / (2 * q ^ (α - 1)) :=
    funext fun p ↦ muAlpha_def α q p
  rw [hfun]
  fun_prop

/-- Reduced Pareto kernel argument $\Gamma_\alpha^{-1}(q) - q^{\alpha-1}(1 - \mu_{\alpha,q}(p))
/ (1 - \alpha(1 - \mu_{\alpha,q}(p)))$. -/
def alphaU (α q p : ℝ) : ℝ :=
  gammaAlphaInv α q - q ^ (α - 1) * (1 - muAlpha α q p) / (1 - α * (1 - muAlpha α q p))

theorem alphaU_def (α q p : ℝ) :
    alphaU α q p =
      gammaAlphaInv α q -
        q ^ (α - 1) * (1 - muAlpha α q p) / (1 - α * (1 - muAlpha α q p)) := by
  rfl

private lemma one_sub_alpha_mul_one_sub_mu_pos {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 1 - α * (1 - muAlpha α q p) := by
  obtain ⟨hX0, hX1, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp1
  nlinarith

private lemma eta_mul_one_sub_eq {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gammaAlphaInv α q * (1 - p) =
      q ^ (α - 1) * (1 - muAlpha α q p) ^ 2 / (1 - α * (1 - muAlpha α q p)) := by
  obtain ⟨_, _, hroot, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp1
  have h1αX := one_sub_alpha_mul_one_sub_mu_pos hα0 hα1 hq0 hq1 hp0 hp1
  rw [eq_div_iff h1αX.ne']
  linear_combination -hroot

private lemma alphaU_bounds {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    0 ≤ alphaU α q p ∧ alphaU α q p ≤ gammaAlphaInv α q * p := by
  have hqpow : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
  have hqpow_eq := one_add_one_sub_mul_gammaAlphaInv hα1 hq0
  have hp0 : 0 ≤ p := (rLower_pos hα1 zero_lt_one hq0 hq1.le).le.trans hp.1
  obtain ⟨hX0, hX1, _, hbounds, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp.2
  have h1αX := one_sub_alpha_mul_one_sub_mu_pos hα0 hα1 hq0 hq1 hp0 hp.2
  have h1 : 0 ≤ gammaAlphaInv α q * (1 - α * (1 - muAlpha α q p)) -
      q ^ (α - 1) * (1 - muAlpha α q p) := by
    rw [show gammaAlphaInv α q * (1 - α * (1 - muAlpha α q p)) -
        q ^ (α - 1) * (1 - muAlpha α q p) =
        gammaAlphaInv α q - (1 + gammaAlphaInv α q) * (1 - muAlpha α q p) by
      rw [← hqpow_eq]; ring]
    have h1η : 0 < 1 + gammaAlphaInv α q := add_pos zero_lt_one (gammaAlphaInv_pos hq0 hq1)
    rw [le_div_iff₀ h1η] at hbounds
    linarith [(hbounds hp.1).2]
  have hu_nn : 0 ≤ alphaU α q p := by
    rw [alphaU_def, sub_nonneg, div_le_iff₀ h1αX]
    linarith
  have hu_le : alphaU α q p ≤ gammaAlphaInv α q * p := by
    rw [alphaU_def, sub_le_iff_le_add]
    have hηP := eta_mul_one_sub_eq hα0 hα1 hq0 hq1 hp0 hp.2
    have hdiv : q ^ (α - 1) * (1 - muAlpha α q p) ^ 2 / (1 - α * (1 - muAlpha α q p)) ≤
        q ^ (α - 1) * (1 - muAlpha α q p) / (1 - α * (1 - muAlpha α q p)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hqpow.le) h1αX.le
    linarith
  exact ⟨hu_nn, hu_le⟩

theorem alphaRatio1_eq_gammaAlpha {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    alphaRatio1 α p q = (p / muAlpha α q p) * gammaAlpha α (alphaU α q p) := by
  let η : ℝ := gammaAlphaInv α q
  let qpow : ℝ := q ^ (α - 1)
  have hη : 0 < η := gammaAlphaInv_pos hq0 hq1
  have hqpow_eq : 1 + (1 - α) * η = qpow := one_add_one_sub_mul_gammaAlphaInv hα1 hq0
  have hp0 : 0 ≤ p := (rLower_pos hα1 zero_lt_one hq0 hq1.le).le.trans hp.1
  obtain ⟨_, _, hroot, hbounds, _⟩ := muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp.2
  have h1αX := one_sub_alpha_mul_one_sub_mu_pos hα0 hα1 hq0 hq1 hp0 hp.2
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
  · rw [alphaRatio1_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1),
      muAlpha_one, div_one, alphaU_def, muAlpha_one, sub_self, mul_zero, zero_div, sub_zero,
      gammaAlpha_gammaAlphaInv hq0]
  · rw [alphaRatio1_def, ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h]
    have hμp : muAlpha α q p ≤ p := by linarith [(hbounds hp.1).1]
    rcases eq_or_lt_of_le hμp with hμ_eq | hμ_lt
    · have hrl_eq : p = rLower α 1 q := by
        have hquad : (1 - p) * ((1 + η) * (1 - p) - η) = 0 := by
          have h1 : qpow * (1 - muAlpha α q p) ^ 2 + α * η * (1 - p) * (1 - muAlpha α q p) -
              η * (1 - p) = (1 - p) * ((1 + η) * (1 - p) - η) := by
            rw [hμ_eq, ← hqpow_eq]; ring
          linarith
        have h2 : (1 + η) * (1 - p) - η = 0 :=
          (mul_eq_zero.1 hquad).resolve_left (sub_pos.2 hp_lt1).ne'
        rw [rLower_def]
        exact eq_div_of_mul_eq (by positivity) (by linarith)
      have h1η_pos : 0 < 1 + η := add_pos zero_lt_one hη
      have hX_val : 1 - muAlpha α q p = η / (1 + η) := by
        rw [hμ_eq, hrl_eq, rLower_def, add_comm η 1, one_sub_div h1η_pos.ne']; ring
      have hu0 : alphaU α q p = 0 := by
        rw [alphaU_def, hX_val]
        change η - qpow * (η / (1 + η)) / (1 - α * (η / (1 + η))) = 0
        rw [← hqpow_eq]
        have hden : 1 - α * (η / (1 + η)) = (1 + (1 - α) * η) / (1 + η) := by
          field_simp [h1η_pos.ne']; ring
        have hqp_ne : 1 + (1 - α) * η ≠ 0 := by nlinarith [sub_nonneg.2 hα1, hη.le]
        rw [hden]
        field_simp [h1η_pos.ne', hqp_ne]
        ring
      have hcs : condSurvivalH α p (muAlpha α q p) 1 1 q = 1 := by
        rw [hμ_eq, condSurvivalH_self]
      rw [hu0, gammaAlpha_zero, mul_one, hcs, mul_one]
    · rw [condSurvivalH_of_gt hμ_lt hq0, one_mul, div_one]
      have harg_eq : η * ((p - muAlpha α q p) / (1 - muAlpha α q p)) = alphaU α q p := by
        rw [alphaU_def]
        have hX_pos : 0 < 1 - muAlpha α q p := sub_pos.2 (hμ_lt.trans hp_lt1)
        have h1 := eta_mul_one_sub_eq hα0 hα1 hq0 hq1 hp0 hp.2
        have h2 : η * ((p - muAlpha α q p) / (1 - muAlpha α q p)) =
            η - η * (1 - p) / (1 - muAlpha α q p) := by
          have h3 : (p - muAlpha α q p) / (1 - muAlpha α q p) =
              1 - (1 - p) / (1 - muAlpha α q p) := by
            field_simp [hX_pos.ne']; ring
          rw [h3]; ring
        rw [h2, h1, div_div, mul_comm (1 - α * (1 - muAlpha α q p)) (1 - muAlpha α q p),
          ← div_div, show qpow * (1 - muAlpha α q p) ^ 2 / (1 - muAlpha α q p) =
            qpow * (1 - muAlpha α q p) by
            rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ hX_pos.ne']]
      rw [show gammaAlphaInv α q * ((p - muAlpha α q p) / (1 - muAlpha α q p)) =
          η * ((p - muAlpha α q p) / (1 - muAlpha α q p)) from rfl, harg_eq]
      ring

theorem alphaRatio1_pos {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    0 < alphaRatio1 α p q := by
  rw [alphaRatio1_eq_gammaAlpha hα0 hα1 hq0 hq1 hp]
  have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hp_pos : 0 < p := hr_pos.trans_le hp.1
  have hμ_pos : 0 < muAlpha α q p := hr_pos.trans_le (muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp).1
  exact mul_pos (div_pos hp_pos hμ_pos)
    (gammaAlpha_pos hα1 (alphaU_bounds hα0 hα1 hq0 hq1 hp).1)

theorem alphaRatio1_one {q : ℝ} :
    alphaRatio1 1 1 q = mhrRatio1 1 q := by
  rw [alphaRatio1_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1), mhrRatio1_def,
    show muQ q 1 = 1 by simp [muQ_def]]
  field_simp [(Real.exp_pos 1).ne']

theorem alphaRatio1_one_eq_mhrRatio1 {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpl : 1 / (1 - Real.log q) ≤ p) (hp1 : p ≤ 1) :
    alphaRatio1 1 p q = mhrRatio1 p q := by
  have hrl : rLower 1 1 q ≤ p := by rwa [rLower_def, gammaAlphaInv_one_eq, add_comm]
  rw [alphaRatio1_eq_gammaAlpha zero_le_one le_rfl hq0 hq1 ⟨hrl, hp1⟩, alphaU_def]
  simp only [sub_self, Real.rpow_zero, one_mul, gammaAlphaInv_one_eq, gammaAlpha_one]
  let η : ℝ := -Real.log q
  have hη : 0 < η := neg_pos.2 (Real.log_neg hq0 hq1)
  let μ : ℝ := muAlpha 1 q p
  have hμ_mem := muAlpha_mem_Icc zero_le_one le_rfl hq0 hq1 ⟨hrl, hp1⟩
  have hμ_pos : 0 < μ := (rLower_pos le_rfl zero_lt_one hq0 hq1.le).trans_le hμ_mem.1
  have hprod : μ * muQ q p = 1 := by
    have hD0 : 0 ≤ (η * (1 - p)) ^ 2 + 4 * η * (1 - p) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hη.le) (sub_nonneg.2 hp1))
    have hmu_eq : muAlpha 1 q p =
        1 - (Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p)) - η * (1 - p)) / 2 := by
      rw [muAlpha_def]
      simp [η]
    have hmuQ_eq : muQ q p =
        (2 + η * (1 - p) + Real.sqrt ((η * (1 - p)) ^ 2 + 4 * η * (1 - p))) / 2 := by
      rw [muQ_def]
    have hsq := Real.sq_sqrt hD0
    dsimp only [μ]
    rw [hmu_eq, hmuQ_eq]
    linear_combination -hsq / 4
  have hμ_inv : μ⁻¹ = muQ q p := (eq_inv_of_mul_eq_one_right hprod).symm
  rw [show 1 - (1 - μ) = μ by ring,
    show -(-Real.log q - (1 - μ) / μ) = Real.log q + (μ⁻¹ - 1) by
      field_simp [hμ_pos.ne']; ring,
    hμ_inv, show Real.log q + (muQ q p - 1) = Real.log q - 1 + muQ q p by ring,
    Real.exp_add, Real.exp_sub, Real.exp_log hq0, mhrRatio1_def, div_eq_mul_inv,
    show (muAlpha 1 q p)⁻¹ = muQ q p from hμ_inv]
  ring

theorem alphaRatio3_div_alphaRatio1_eq {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    alphaRatio3 α p q / alphaRatio1 α p q =
      (gammaAlphaInv α q / vTilde α) * muAlpha α q p * gammaAlpha α (1 - muAlpha α q p) := by
  have hqpow : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
  have hqpow_eq := one_add_one_sub_mul_gammaAlphaInv hα1 hq0
  have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hp_pos : 0 < p := hr_pos.trans_le hp.1
  have hμ_pos : 0 < muAlpha α q p := hr_pos.trans_le (muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp).1
  have h1αX := one_sub_alpha_mul_one_sub_mu_pos hα0 hα1 hq0 hq1 hp_pos.le hp.2
  obtain ⟨hu_nn, hu_le⟩ := alphaU_bounds hα0 hα1 hq0 hq1 hp
  have hgam_pos : 0 < gammaAlpha α (alphaU α q p) := gammaAlpha_pos hα1 hu_nn
  have hR3 : alphaRatio3 α p q =
      p * (gammaAlphaInv α q / vTilde α) * gammaAlpha α (gammaAlphaInv α q * p) := by
    rw [alphaRatio3_def, detPbRightConst_eq_div_vTilde hα0 hα1,
      condSurvivalH_zero_one_eq hq0 hp_pos.le, div_one]
  rw [hR3, alphaRatio1_eq_gammaAlpha hα0 hα1 hq0 hq1 hp]
  have hdiv : gammaAlpha α (gammaAlphaInv α q * p) / gammaAlpha α (alphaU α q p) =
      gammaAlpha α (1 - muAlpha α q p) := by
    rw [gammaAlpha_div_gammaAlpha hα1 hu_le hu_nn]
    congr 1
    have hηP := eta_mul_one_sub_eq hα0 hα1 hq0 hq1 hp_pos.le hp.2
    have hnum : gammaAlphaInv α q * p - alphaU α q p =
        q ^ (α - 1) * (1 - muAlpha α q p) * muAlpha α q p /
          (1 - α * (1 - muAlpha α q p)) := by
      rw [alphaU_def, show gammaAlphaInv α q * p =
        gammaAlphaInv α q - gammaAlphaInv α q * (1 - p) by ring, hηP]
      ring
    have hden : 1 + (1 - α) * alphaU α q p =
        q ^ (α - 1) * muAlpha α q p / (1 - α * (1 - muAlpha α q p)) := by
      have hsub : alphaU α q p * (1 - α * (1 - muAlpha α q p)) =
          gammaAlphaInv α q * (1 - α * (1 - muAlpha α q p)) -
            q ^ (α - 1) * (1 - muAlpha α q p) := by
        rw [alphaU_def, sub_mul, div_mul_cancel₀ _ h1αX.ne']
      rw [eq_div_iff h1αX.ne', add_mul, one_mul, mul_assoc (1 - α), hsub, ← hqpow_eq]
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ h1αX.ne', mul_div_mul_right _ _ hμ_pos.ne',
      mul_div_cancel_left₀ _ hqpow.ne']
  calc
    p * (gammaAlphaInv α q / vTilde α) * gammaAlpha α (gammaAlphaInv α q * p) /
        (p / muAlpha α q p * gammaAlpha α (alphaU α q p))
      = (gammaAlphaInv α q / vTilde α) * muAlpha α q p *
          (gammaAlpha α (gammaAlphaInv α q * p) / gammaAlpha α (alphaU α q p)) := by
          field_simp [hp_pos.ne', hμ_pos.ne', hgam_pos.ne']
    _ = (gammaAlphaInv α q / vTilde α) * muAlpha α q p * gammaAlpha α (1 - muAlpha α q p) := by
          rw [hdiv]

theorem alphaRatio1_div_alphaRatio2_eq {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : p ∈ Set.Icc (rLower α 1 q) 1) :
    alphaRatio1 α p q / alphaRatio2 α p q =
      (muAlpha α q p)⁻¹ * gammaAlpha α (alphaU α q p) := by
  have hp_pos : 0 < p := (rLower_pos hα1 zero_lt_one hq0 hq1.le).trans_le hp.1
  rw [alphaRatio1_eq_gammaAlpha hα0 hα1 hq0 hq1 hp, alphaRatio2_def]
  field_simp [hp_pos.ne']

/-! ### Lemma D.1 (`ratio_alpha_properties`) for general $\alpha \in [0, 1]$ -/

theorem ratio_alpha_item1 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (_hql : qLower α ≤ q) :
    (q < gammaAlpha α (vTilde α) →
      ∃ p₁₃ ∈ Set.Icc (rLower α 1 q) 1,
        (∀ p ∈ Set.Icc (rLower α 1 q) p₁₃, alphaRatio3 α p q ≤ alphaRatio1 α p q) ∧
        (∀ p ∈ Set.Icc p₁₃ 1, alphaRatio1 α p q ≤ alphaRatio3 α p q)) ∧
    (gammaAlpha α (vTilde α) ≤ q →
      ∀ p ∈ Set.Icc (rLower α 1 q) 1, alphaRatio3 α p q ≤ alphaRatio1 α p q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
  · have hv_lt := gammaAlpha_vTilde_lt_one hα0 hα1
    refine ⟨fun hlt ↦ absurd hlt hv_lt.not_gt, fun _ p hp ↦ ?_⟩
    have hr1 : rLower α 1 1 = 1 := by simp [rLower_def]
    rw [hr1, Set.Icc_self, Set.mem_singleton_iff] at hp
    subst hp
    simp [alphaRatio3_def, detPbRightConst_eq_div_vTilde hα0 hα1, alphaRatio1_def]
  · set I : Set ℝ := Set.Icc (rLower α 1 q) 1
    set g : ℝ → ℝ := fun p ↦ alphaRatio3 α p q / alphaRatio1 α p q
    set h : ℝ → ℝ := fun p ↦
      (gammaAlphaInv α q / vTilde α) * muAlpha α q p * gammaAlpha α (1 - muAlpha α q p)
    have hI_nonempty : rLower α 1 q ≤ 1 := (rLower_lt_w zero_lt_one hq0 hq_lt1).le
    have hgh : EqOn g h I := fun p hp ↦ alphaRatio3_div_alphaRatio1_eq hα0 hα1 hq0 hq_lt1 hp
    have hμ_mono : MonotoneOn (muAlpha α q) I := muAlpha_monotoneOn hα0 hα1 hq0 hq_lt1
    have hgam_mono : MonotoneOn (fun p ↦ gammaAlpha α (1 - muAlpha α q p)) I := by
      intro p₁ hp₁ p₂ hp₂ hp12
      have h1 : 0 ≤ 1 - muAlpha α q p₂ :=
        sub_nonneg.2 ((muAlpha_mem_Icc hα0 hα1 hq0 hq_lt1 hp₂).2.trans hp₂.2)
      have h2 : 0 ≤ 1 - muAlpha α q p₁ :=
        sub_nonneg.2 ((muAlpha_mem_Icc hα0 hα1 hq0 hq_lt1 hp₁).2.trans hp₁.2)
      exact gammaAlpha_antitoneOn hα1 h1 h2 (sub_le_sub_left (hμ_mono hp₁ hp₂ hp12) 1)
    have h_const_pos : 0 < gammaAlphaInv α q / vTilde α :=
      div_pos (gammaAlphaInv_pos hq0 hq_lt1) (vTilde_pos hα0 hα1)
    have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq_lt1.le
    have hh_mono : MonotoneOn h I := by
      intro p₁ hp₁ p₂ hp₂ hp12
      have h1 : (gammaAlphaInv α q / vTilde α) * muAlpha α q p₁ ≤
          (gammaAlphaInv α q / vTilde α) * muAlpha α q p₂ :=
        mul_le_mul_of_nonneg_left (hμ_mono hp₁ hp₂ hp12) h_const_pos.le
      exact mul_le_mul h1 (hgam_mono hp₁ hp₂ hp12)
        (gammaAlpha_pos hα1
          (sub_nonneg.2 ((muAlpha_mem_Icc hα0 hα1 hq0 hq_lt1 hp₁).2.trans hp₁.2))).le
        (mul_nonneg h_const_pos.le (hr_pos.le.trans (muAlpha_mem_Icc hα0 hα1 hq0 hq_lt1 hp₂).1))
    have hg_mono : MonotoneOn g I := hh_mono.congr hgh.symm
    have hh_cont : ContinuousOn h I := by
      refine ContinuousOn.mul (continuousOn_const.mul (muAlpha_continuous α q).continuousOn) ?_
      have hgam_cont : ContinuousOn (gammaAlpha α) (Set.Ici 0) :=
        fun v hv ↦ (hasDerivAt_gammaAlpha hα1 hv).continuousAt.continuousWithinAt
      exact hgam_cont.comp (continuousOn_const.sub (muAlpha_continuous α q).continuousOn)
        fun y hy ↦ sub_nonneg.2 ((muAlpha_mem_Icc hα0 hα1 hq0 hq_lt1 hy).2.trans hy.2)
    have hg_cont : ContinuousOn g I := hh_cont.congr hgh
    have hg_rl : g (rLower α 1 q) ≤ 1 := by
      rw [hgh ⟨le_rfl, hI_nonempty⟩]
      dsimp [h]
      rw [muAlpha_rLower hα0 hα1 hq0 hq_lt1]
      have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq_lt1
      have h1η_pos : 0 < 1 + gammaAlphaInv α q := add_pos zero_lt_one hη
      set x : ℝ := gammaAlphaInv α q / (1 + gammaAlphaInv α q)
      have hx_nn : 0 ≤ x := div_nonneg hη.le h1η_pos.le
      have h_sub : 1 - rLower α 1 q = x := by
        rw [rLower_def, add_comm (gammaAlphaInv α q) 1, one_sub_div h1η_pos.ne']
        dsimp [x]; ring
      have h_mul : gammaAlphaInv α q * rLower α 1 q = x := by
        rw [rLower_def, add_comm (gammaAlphaInv α q) 1]; dsimp [x]; ring
      rw [h_sub, show gammaAlphaInv α q / vTilde α * rLower α 1 q * gammaAlpha α x =
          (x * gammaAlpha α x) / vTilde α by rw [← h_mul]; ring,
        div_le_one (vTilde_pos hα0 hα1)]
      exact x_mul_gammaAlpha_le_vTilde hα0 hα1 hx_nn
    have hg_one : g 1 = gammaAlphaInv α q / vTilde α := by
      rw [hgh ⟨hI_nonempty, le_rfl⟩]
      dsimp [h]
      rw [muAlpha_one, sub_self, gammaAlpha_zero, mul_one, mul_one]
    constructor
    · intro hq_lt
      have h_v_lt : vTilde α < gammaAlphaInv α q := by
        have h1 : gammaAlphaInv α (gammaAlpha α (vTilde α)) < gammaAlphaInv α q :=
          gammaAlphaInv_lt_iff α (gammaAlpha_vTilde_pos hα0 hα1) hq0 |>.2 hq_lt
        rwa [gammaAlphaInv_gammaAlpha hα1 (vTilde_pos hα0 hα1).le] at h1
      have hg_one_gt : 1 < g 1 := by
        rw [hg_one, one_lt_div (vTilde_pos hα0 hα1)]
        exact h_v_lt
      obtain ⟨p₁₃, hp₁₃, hp₁₃_eq⟩ :=
        intermediate_value_Icc hI_nonempty hg_cont ⟨hg_rl, hg_one_gt.le⟩
      refine ⟨p₁₃, hp₁₃, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · have hpI : p ∈ I := ⟨hp.1, hp.2.trans hp₁₃.2⟩
        have hR1_pos : 0 < alphaRatio1 α p q := alphaRatio1_pos hα0 hα1 hq0 hq_lt1 hpI
        have hle : g p ≤ 1 := (hg_mono hpI hp₁₃ hp.2).trans_eq hp₁₃_eq
        exact (div_le_one hR1_pos).1 hle
      · have hpI : p ∈ I := ⟨hp₁₃.1.trans hp.1, hp.2⟩
        have hR1_pos : 0 < alphaRatio1 α p q := alphaRatio1_pos hα0 hα1 hq0 hq_lt1 hpI
        have hge : 1 ≤ g p := hp₁₃_eq.symm.trans_le (hg_mono hp₁₃ hpI hp.1)
        exact (one_le_div hR1_pos).1 hge
    · intro hq_ge p hp
      have h_le_v : gammaAlphaInv α q ≤ vTilde α := by
        have h1 : gammaAlphaInv α q ≤ gammaAlphaInv α (gammaAlpha α (vTilde α)) :=
          (gammaAlphaInv_le_iff α hq0 (gammaAlpha_vTilde_pos hα0 hα1)).2 hq_ge
        rwa [gammaAlphaInv_gammaAlpha hα1 (vTilde_pos hα0 hα1).le] at h1
      have hg_one_le : g 1 ≤ 1 := by
        rw [hg_one, div_le_one (vTilde_pos hα0 hα1)]
        exact h_le_v
      have hR1_pos : 0 < alphaRatio1 α p q := alphaRatio1_pos hα0 hα1 hq0 hq_lt1 hp
      have hle : g p ≤ 1 := (hg_mono hp ⟨hI_nonempty, le_rfl⟩ hp.2).trans hg_one_le
      exact (div_le_one hR1_pos).1 hle

theorem ratio_alpha_item2 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ p₁₂ ∈ Set.Icc (rLower α 1 q) 1,
      (∀ p ∈ Set.Icc (rLower α 1 q) p₁₂, alphaRatio2 α p q ≤ alphaRatio1 α p q) ∧
      (∀ p ∈ Set.Icc p₁₂ 1, alphaRatio1 α p q ≤ alphaRatio2 α p q) := by
  set I : Set ℝ := Set.Icc (rLower α 1 q) 1
  set g : ℝ → ℝ := fun p ↦ alphaRatio1 α p q / alphaRatio2 α p q
  set h : ℝ → ℝ := fun p ↦ (muAlpha α q p)⁻¹ * gammaAlpha α (alphaU α q p)
  have hI_nonempty : rLower α 1 q ≤ 1 := (rLower_lt_w zero_lt_one hq0 hq1).le
  have hgh : EqOn g h I := fun p hp ↦ alphaRatio1_div_alphaRatio2_eq hα0 hα1 hq0 hq1 hp
  have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hμ_mono : MonotoneOn (muAlpha α q) I := muAlpha_monotoneOn hα0 hα1 hq0 hq1
  have hu_mono : MonotoneOn (alphaU α q) I := by
    intro p₁ hp₁ p₂ hp₂ hp12
    have hμ₁ := muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₁
    have hμ₂ := muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₂
    let X₁ : ℝ := 1 - muAlpha α q p₁
    let X₂ : ℝ := 1 - muAlpha α q p₂
    have hX₂_nn : 0 ≤ X₂ := sub_nonneg.2 (hμ₂.2.trans hp₂.2)
    have hX₁_lt1 : X₁ < 1 := by dsimp [X₁]; linarith [hr_pos, hμ₁.1]
    have hX_le : X₂ ≤ X₁ := sub_le_sub_left (hμ_mono hp₁ hp₂ hp12) 1
    have h1αX₁ : 0 < 1 - α * X₁ := by dsimp [X₁]; nlinarith [hr_pos, hμ₁.1]
    have h1αX₂ : 0 < 1 - α * X₂ := by dsimp [X₂]; nlinarith [hr_pos, hμ₂.1, hμ₂.2, hp₂.2]
    have hqpow : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
    rw [alphaU_def, alphaU_def, sub_le_sub_iff_left]
    change q ^ (α - 1) * X₂ / (1 - α * X₂) ≤ q ^ (α - 1) * X₁ / (1 - α * X₁)
    rw [div_le_div_iff₀ h1αX₂ h1αX₁]
    have hdiff : X₁ * (1 - α * X₂) - X₂ * (1 - α * X₁) = X₁ - X₂ := by ring
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.2 hX_le) hqpow.le
    rw [← hdiff] at hmul
    linarith
  have hh_anti : AntitoneOn h I := by
    intro p₁ hp₁ p₂ hp₂ hp12
    have hμ₁_pos : 0 < muAlpha α q p₁ :=
      hr_pos.trans_le (muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₁).1
    have hμ₂_pos : 0 < muAlpha α q p₂ :=
      hr_pos.trans_le (muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp₂).1
    have hinv_le : (muAlpha α q p₂)⁻¹ ≤ (muAlpha α q p₁)⁻¹ :=
      (inv_le_inv₀ hμ₂_pos hμ₁_pos).2 (hμ_mono hp₁ hp₂ hp12)
    have hu₁_nn : 0 ≤ alphaU α q p₁ := (alphaU_bounds hα0 hα1 hq0 hq1 hp₁).1
    have hu₂_nn : 0 ≤ alphaU α q p₂ := (alphaU_bounds hα0 hα1 hq0 hq1 hp₂).1
    have hgam_le : gammaAlpha α (alphaU α q p₂) ≤ gammaAlpha α (alphaU α q p₁) :=
      gammaAlpha_antitoneOn hα1 hu₁_nn hu₂_nn (hu_mono hp₁ hp₂ hp12)
    exact mul_le_mul hinv_le hgam_le (gammaAlpha_pos hα1 hu₂_nn).le (inv_nonneg.2 hμ₁_pos.le)
  have hg_anti : AntitoneOn g I := hh_anti.congr hgh.symm
  have hu_cont : ContinuousOn (alphaU α q) I := by
    have hfun : alphaU α q = fun p ↦ gammaAlphaInv α q -
        q ^ (α - 1) * (1 - muAlpha α q p) / (1 - α * (1 - muAlpha α q p)) :=
      funext fun p ↦ alphaU_def α q p
    rw [hfun]
    refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_)
    · exact continuousOn_const.mul (continuousOn_const.sub (muAlpha_continuous α q).continuousOn)
    · exact continuousOn_const.sub
        (continuousOn_const.mul (continuousOn_const.sub (muAlpha_continuous α q).continuousOn))
    · have hμ := muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp
      have hX1 : 1 - muAlpha α q p < 1 := by linarith [hr_pos, hμ.1]
      have hX0 : 0 ≤ 1 - muAlpha α q p := sub_nonneg.2 (hμ.2.trans hp.2)
      nlinarith
  have hh_cont : ContinuousOn h I := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.inv₀ (muAlpha_continuous α q).continuousOn fun p hp ↦ ?_
      exact (hr_pos.trans_le (muAlpha_mem_Icc hα0 hα1 hq0 hq1 hp).1).ne'
    · intro p hp
      have hu_nn : 0 ≤ alphaU α q p := (alphaU_bounds hα0 hα1 hq0 hq1 hp).1
      have hcd : ContinuousWithinAt (gammaAlpha α) (Set.Ici 0) (alphaU α q p) :=
        (hasDerivAt_gammaAlpha hα1 hu_nn).continuousAt.continuousWithinAt
      exact hcd.comp (hu_cont p hp) fun y hy ↦ (alphaU_bounds hα0 hα1 hq0 hq1 hy).1
  have hg_cont : ContinuousOn g I := hh_cont.congr hgh
  have hg_rl : 1 < g (rLower α 1 q) := by
    rw [hgh ⟨le_rfl, hI_nonempty⟩]
    dsimp [h]
    rw [muAlpha_rLower hα0 hα1 hq0 hq1]
    have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    have hqpow_eq : 1 + (1 - α) * gammaAlphaInv α q = q ^ (α - 1) :=
      one_add_one_sub_mul_gammaAlphaInv hα1 hq0
    have h1η_pos : 0 < 1 + gammaAlphaInv α q := add_pos zero_lt_one hη
    have hr_sub : 1 - rLower α 1 q = gammaAlphaInv α q / (1 + gammaAlphaInv α q) := by
      rw [rLower_def, add_comm (gammaAlphaInv α q) 1, one_sub_div h1η_pos.ne']
      ring
    have hu0 : alphaU α q (rLower α 1 q) = 0 := by
      rw [alphaU_def, muAlpha_rLower hα0 hα1 hq0 hq1, hr_sub, ← hqpow_eq]
      have hden : 1 - α * (gammaAlphaInv α q / (1 + gammaAlphaInv α q)) =
          (1 + (1 - α) * gammaAlphaInv α q) / (1 + gammaAlphaInv α q) := by
        field_simp [h1η_pos.ne']; ring
      have hqp_ne : 1 + (1 - α) * gammaAlphaInv α q ≠ 0 := by
        nlinarith [sub_nonneg.2 hα1, hη.le]
      rw [hden]
      field_simp [h1η_pos.ne', hqp_ne]
      ring
    rw [hu0, gammaAlpha_zero, mul_one, rLower_def, one_div, inv_inv]
    linarith
  have hg_one : g 1 < 1 := by
    rw [hgh ⟨hI_nonempty, le_rfl⟩]
    dsimp [h]
    rw [muAlpha_one, inv_one, one_mul, alphaU_def, muAlpha_one, sub_self, mul_zero, zero_div,
      sub_zero, gammaAlpha_gammaAlphaInv hq0]
    exact hq1
  obtain ⟨p₁₂, hp₁₂, hp₁₂_eq⟩ :=
    intermediate_value_Icc' hI_nonempty hg_cont ⟨hg_one.le, hg_rl.le⟩
  refine ⟨p₁₂, hp₁₂, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpI : p ∈ I := ⟨hp.1, hp.2.trans hp₁₂.2⟩
    have hR2_pos : 0 < alphaRatio2 α p q := by
      rw [alphaRatio2_def]; exact hr_pos.trans_le hpI.1
    have hge : 1 ≤ g p := hp₁₂_eq.symm.trans_le (hg_anti hpI hp₁₂ hp.2)
    exact (one_le_div hR2_pos).1 hge
  · have hpI : p ∈ I := ⟨hp₁₂.1.trans hp.1, hp.2⟩
    have hR2_pos : 0 < alphaRatio2 α p q := by
      rw [alphaRatio2_def]; exact hr_pos.trans_le hpI.1
    have hle : g p ≤ 1 := (hg_anti hp₁₂ hpI hp.1).trans_eq hp₁₂_eq
    exact (div_le_one hR2_pos).1 hle

theorem ratio_alpha_item3 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hql : qLower α ≤ q) :
    MonotoneOn (fun p ↦ alphaRatio3 α p q) (Set.Icc (rLower α 1 q) 1) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
  · intro p₁ hp₁ p₂ hp₂ _
    have hconst : ∀ p, alphaRatio3 α p 1 = 0 := fun p ↦ by
      simp [alphaRatio3_def, detPbRightConst_eq_div_vTilde hα0 hα1]
    dsimp only
    rw [hconst p₁, hconst p₂]
  · have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq_lt1
    have hr_pos : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq_lt1.le
    have hhv₀ : α < 1 → 0 - 1 / ((1 - α) * gammaAlphaInv α q) < rLower α 1 q := fun hlt ↦ by
      have hpos : 0 < 1 / ((1 - α) * gammaAlphaInv α q) :=
        div_pos zero_lt_one (mul_pos (sub_pos.2 hlt) hη)
      linarith
    have hhr : α * gammaAlphaInv α q * 1 ≤ 1 - (1 - α) * gammaAlphaInv α q * 0 := by
      simpa using (qLower_le_iff hα0 hα1 hq0).1 hql
    have hm := monotoneOn_mul_gammaAlpha_sub hα0 hα1 hη hhv₀ hhr
    intro p₁ hp₁ p₂ hp₂ hp12
    have hR3 : ∀ p ∈ Set.Icc (rLower α 1 q) 1,
        alphaRatio3 α p q =
          detPbRightConst α q * (p * gammaAlpha α (gammaAlphaInv α q * (p - 0))) :=
      fun p hp ↦ by
        rw [alphaRatio3_def, condSurvivalH_zero_one_eq hq0 (hr_pos.le.trans hp.1), div_one,
          sub_zero]
        ring
    dsimp only
    rw [hR3 p₁ hp₁, hR3 p₂ hp₂]
    exact mul_le_mul_of_nonneg_left (hm hp₁ hp₂ hp12)
      (detPbRightConst_pos hα0 hα1 hq0 hq_lt1).le

theorem ratio_alpha_item4 {α : ℝ} (hα : α = 0 ∨ α = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun p ↦ alphaRatio1 α p q) (Set.Icc (rLower α 1 q) 1) ∧
      MonotoneOn (fun p ↦ alphaRatio2 α p q) (Set.Icc (rLower α 1 q) 1) := by
  refine ⟨?_, fun p₁ _ p₂ _ hp12 ↦ by simpa [alphaRatio2_def] using hp12⟩
  rcases hα with rfl | rfl
  · have hEq : EqOn (fun p ↦ alphaRatio1 0 p q) (fun p ↦ regRatio1 p q)
        (Set.Icc (rLower 0 1 q) 1) :=
      fun p hp ↦ by
        rw [rLower_def, gammaAlphaInv_zero_alpha, sub_add_cancel, div_inv_eq_mul, one_mul] at hp
        exact alphaRatio1_zero hq0 hq1 hp.1 hp.2
    have hrl : rLower 0 1 q = q := by
      rw [rLower_def, gammaAlphaInv_zero_alpha]; norm_num
    rw [hrl] at hEq ⊢
    exact (regRatio1_antitoneOn hq0 hq1).congr hEq.symm
  · have hrl : rLower 1 1 q = 1 / (1 - Real.log q) := by
      rw [rLower_def, gammaAlphaInv_one_eq]; ring_nf
    have hEq : EqOn (fun p ↦ alphaRatio1 1 p q) (fun p ↦ mhrRatio1 p q)
        (Set.Icc (1 / (1 - Real.log q)) 1) :=
      fun p hp ↦ alphaRatio1_one_eq_mhrRatio1 hq0 hq1 hp.1 hp.2
    rw [hrl]
    exact (mhrRatio1_antitoneOn hq0 hq1).congr hEq.symm

/-- General-$\alpha$ deterministic regime ratio properties (`ratio_alpha_properties`,
`Main_MS_paper_R1.tex:2950--2958`): Items 1–3 for all $\alpha \in [0, 1]$, and Item 4 for
$\alpha \in \{0, 1\}$. -/
theorem ratio_alpha_properties {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    (qLower α ≤ q →
      (q < gammaAlpha α (vTilde α) →
        ∃ p₁₃ ∈ Set.Icc (rLower α 1 q) 1,
          (∀ p ∈ Set.Icc (rLower α 1 q) p₁₃, alphaRatio3 α p q ≤ alphaRatio1 α p q) ∧
          (∀ p ∈ Set.Icc p₁₃ 1, alphaRatio1 α p q ≤ alphaRatio3 α p q)) ∧
      (gammaAlpha α (vTilde α) ≤ q →
        ∀ p ∈ Set.Icc (rLower α 1 q) 1, alphaRatio3 α p q ≤ alphaRatio1 α p q)) ∧
    (∃ p₁₂ ∈ Set.Icc (rLower α 1 q) 1,
      (∀ p ∈ Set.Icc (rLower α 1 q) p₁₂, alphaRatio2 α p q ≤ alphaRatio1 α p q) ∧
      (∀ p ∈ Set.Icc p₁₂ 1, alphaRatio1 α p q ≤ alphaRatio2 α p q)) ∧
    (qLower α ≤ q → MonotoneOn (fun p ↦ alphaRatio3 α p q) (Set.Icc (rLower α 1 q) 1)) ∧
    ((α = 0 ∨ α = 1) →
      AntitoneOn (fun p ↦ alphaRatio1 α p q) (Set.Icc (rLower α 1 q) 1) ∧
        MonotoneOn (fun p ↦ alphaRatio2 α p q) (Set.Icc (rLower α 1 q) 1)) :=
  ⟨fun hql ↦ ratio_alpha_item1 hα0 hα1 hq0 hq1.le hql,
    ratio_alpha_item2 hα0 hα1 hq0 hq1,
    fun hql ↦ ratio_alpha_item3 hα0 hα1 hq0 hq1.le hql,
    fun hα ↦ ratio_alpha_item4 hα hq0 hq1⟩

end Papers.arxiv_2103_05611
