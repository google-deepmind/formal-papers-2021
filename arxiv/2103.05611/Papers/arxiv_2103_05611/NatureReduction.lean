module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.RegularRevenue
public import Papers.arxiv_2103_05611.TwoPiecePareto

/-!
# Reduction of Nature's Adversarial Pricing Problem to a One-Dimensional Family

This module formalizes Section 3 and Appendix C (`section:naturepbreduction` and
`apx:naturepbreduction`) of Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with
a Single Point* (`arXiv:2103.05611v2`), reducing Nature's worst-case minimization over
$\mathcal{F}_\alpha(w, \{q\})$ to the one-parameter family $\mathcal{S}_{\alpha, w, q}$.

## Main definitions

* `Papers.arxiv_2103_05611.rLower`, `Papers.arxiv_2103_05611.rUpper`: envelope bounds
  $\underline{r}_\alpha(w, q) = w / (\Gamma_\alpha^{-1}(q) + 1)$ and
  $\overline{r}_\alpha(w, q) \in \mathrm{WithTop}\ \mathbb{R}$.
* `Papers.arxiv_2103_05611.worstCaseDistF`, `Papers.arxiv_2103_05611.reducedParamSet`,
  `Papers.arxiv_2103_05611.reducedDistSet`: one-parameter extremal generalized Pareto laws
  $F_{\alpha, r, w, q}$ and candidate set $\mathcal{S}_{\alpha, w, q}$.
* `Papers.arxiv_2103_05611.feasibleReservePairSet`: feasible optimal-reserve/quantity pairs
  $\mathcal{B}_\alpha(w, q)$.

## Main results

* `Papers.arxiv_2103_05611.mem_feasibleReservePairSet_iff_twoPiece`: two-piece sufficiency
  theorem (`lem:G`) avoiding any reserve-price uniqueness assumption.
* `Papers.arxiv_2103_05611.competitiveRatio_twoPieceMeasure_antitoneOn_q`: monotonicity of the
  competitive ratio in $q^*$ on $\{q^* : (r, q^*) \in \mathcal{B}_\alpha(w, q)\}$
  (`lem:decreasingqs`).
* `Papers.arxiv_2103_05611.mem_feasibleReservePairSet_iff`: repaired characterization of
  $\mathcal{B}_\alpha(w, q)$ (`lem:opt_feas`).
* `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_eq_reduced`: Fundamental Reduction
  $\mathcal{R}(\mathcal{P}', \mathcal{F}_\alpha(w, \{q\})) =
  \mathcal{R}(\mathcal{P}', \mathcal{S}_{\alpha, w, q})$ (`thm:LB_1D`), plus explicit
  epigraph integral representations.

## Formalization notes

* `eq:subset` (`Main_MS_paper_R1.tex:924`) uses $[\underline{r}_\alpha, w) \cup [w,
  \overline{r}_\alpha]$ (empty right branch when $\overline{r}_\alpha < w$); `reducedParamSet`
  encodes `{r ≥ rLower α w q | r < w ∨ r ≤ rUpper α w q}` directly.
* `worstCaseDistF` uses the two-piece form of `eq:F_al` (`l. 900--905`) with continuous value at
  $r = w$.
* `lem:opt_feas` (`l. 2688--2689`) moves $r^* = w$ to $\mathcal{B}_h$ in `v2` without the
  condition $w \le \overline{r}_\alpha(w, q)$; `mem_feasibleReservePairSet_iff` includes
  $q^* = q \land w \le \overline{r}_\alpha(w, q)$ at $r^* = w$.
* In the proof of `lem:G` (`l. 2643`), reserve-price uniqueness is false in general and is
  replaced by direct comparison of expected revenues.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_05611

private lemma ae_nonneg_of_mem_mechSet {μ : Measure ℝ} (hμ : μ ∈ mechSet) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [ae_iff, hset]; exact hμ.2

private lemma isOptimalReserve_of_forall_le {μ : Measure ℝ} (hm : μ ∈ mechSet)
    (hint : Integrable id μ) {r : ℝ} (hr0 : 0 ≤ r)
    (hle : ∀ v ≥ 0, v * survival μ v ≤ r * survival μ r) :
    IsOptimalReserve μ r := by
  refine ⟨hr0, le_antisymm (mul_survival_le_oracleOpt hm hint hr0) ?_⟩
  rw [oracleOpt_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hle v hv

private lemma exists_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivAt g d a) (hd0 : 0 < d) : ∃ t ∈ Set.Ioo a b, g a < g t := by
  have : (nhdsWithin a (Set.Ioo a b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have htend : Tendsto (slope g a) (nhdsWithin a (Set.Ioo a b)) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono a fun _ ht ↦ ht.1.ne')
  obtain ⟨t, ht_pos, ht_mem⟩ :=
    ((htend.eventually (Ioi_mem_nhds hd0)).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht_pos
  exact ⟨t, ht_mem, sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 ht_mem.1)).1 ht_pos)⟩

private lemma exists_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivAt g d b) (hd0 : d < 0) : ∃ t ∈ Set.Ioo a b, g b < g t := by
  have : (nhdsWithin b (Set.Ioo a b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  have htend : Tendsto (slope g b) (nhdsWithin b (Set.Ioo a b)) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono b fun _ ht ↦ ht.2.ne)
  obtain ⟨t, ht_neg, ht_mem⟩ :=
    ((htend.eventually (Iio_mem_nhds hd0)).and self_mem_nhdsWithin).exists
  rw [slope_def_field] at ht_neg
  have hgt : 0 < g t - g b := by
    rcases div_neg_iff.1 ht_neg with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd (sub_neg.2 ht_mem.2) h.not_gt
  exact ⟨t, ht_mem, sub_pos.1 hgt⟩

/-! ### Envelope bounds `rLower`, `rUpper`, and `condSurvivalH` identities -/

/-- Lower optimal-reserve envelope $\underline{r}_\alpha(w, q) = w / (\Gamma_\alpha^{-1}(q) + 1)$.
-/
def rLower (α w q : ℝ) : ℝ :=
  w / (gammaAlphaInv α q + 1)

theorem rLower_def (α w q : ℝ) :
    rLower α w q = w / (gammaAlphaInv α q + 1) := by
  rfl

theorem rLower_pos {α w q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < rLower α w q := by
  rw [rLower_def]
  exact div_pos hw (by linarith [gammaAlphaInv_nonneg hα1 hq0 hq1])

theorem rLower_lt_w {α w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    rLower α w q < w := by
  rw [rLower_def]
  exact div_lt_self hw (by linarith [gammaAlphaInv_pos (α := α) hq0 hq1])

/-- Upper optimal-reserve envelope $\overline{r}_\alpha(w, q) = w / (\alpha \Gamma_\alpha^{-1}(q))$
for $\alpha \ne 0$, and $\top$ for $\alpha = 0$. -/
def rUpper (α w q : ℝ) : WithTop ℝ :=
  if α = 0 then ⊤ else ((w / (α * gammaAlphaInv α q) : ℝ) : WithTop ℝ)

theorem rUpper_def (α w q : ℝ) :
    rUpper α w q = if α = 0 then ⊤ else ((w / (α * gammaAlphaInv α q) : ℝ) : WithTop ℝ) := by
  rfl

@[simp]
theorem rUpper_zero (w q : ℝ) : rUpper 0 w q = ⊤ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem rUpper_of_pos {α : ℝ} (hα : 0 < α) (w q : ℝ) :
    rUpper α w q = ((w / (α * gammaAlphaInv α q) : ℝ) : WithTop ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne'

private lemma coe_le_rUpper_iff {α w q r : ℝ} (hα0 : 0 ≤ α) (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (r : WithTop ℝ) ≤ rUpper α w q ↔ α * gammaAlphaInv α q * r ≤ w := by
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · simp only [rUpper_zero, le_top, gammaAlphaInv_zero_alpha, zero_mul, true_iff]
    exact hw.le
  · have hinv : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    rw [rUpper_of_pos hα, WithTop.coe_le_coe, le_div_iff₀ (mul_pos hα hinv), mul_comm r]

theorem rLower_lt_rUpper {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ((rLower α w q : ℝ) : WithTop ℝ) < rUpper α w q := by
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · rw [rUpper_zero]; exact WithTop.coe_lt_top _
  · have hinv : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    rw [rUpper_of_pos hα, WithTop.coe_lt_coe, rLower_def]
    refine div_lt_div_of_pos_left hw (mul_pos hα hinv) ?_
    nlinarith

theorem coe_w_le_rUpper_iff {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ((w : WithTop ℝ) ≤ rUpper α w q) ↔ (0 < α → gammaAlpha α (1 / α) ≤ q) := by
  rw [coe_le_rUpper_iff hα0 hw hq0 hq1]
  constructor
  · intro h hα
    have h1 : gammaAlphaInv α q ≤ 1 / α := by
      rw [le_div_iff₀' hα]
      exact (mul_le_mul_iff_left₀ hw).1 (by nlinarith)
    exact (gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hα0) hq0).2 h1
  · intro h
    rcases eq_or_lt_of_le hα0 with rfl | hα
    · simp [hw.le]
    · have h1 := (gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hα0) hq0).1 (h hα)
      have h2 : α * gammaAlphaInv α q ≤ 1 := (le_div_iff₀' hα).1 h1
      nlinarith

theorem condSurvivalH_zero_one_trans {α v w r q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w) (hwr : w ≤ r)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : 0 ≤ v) :
    condSurvivalH α v 0 1 r (condSurvivalH α r 0 1 w q) = condSurvivalH α v 0 1 w q := by
  have hr : 0 < r := hw.trans_le hwr
  have hqr_pos : 0 < condSurvivalH α r 0 1 w q := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
  rw [condSurvivalH_zero_one_eq hqr_pos hv, condSurvivalH_zero_one_eq hq0 hv,
    condSurvivalH_zero_one_eq hq0 hr.le]
  have harg : 0 ≤ gammaAlphaInv α q * (r / w) :=
    mul_nonneg (gammaAlphaInv_nonneg hα1 hq0 hq1) (div_nonneg hr.le hw.le)
  rw [gammaAlphaInv_gammaAlpha hα1 harg]
  congr 1; field_simp [hr.ne']

theorem condSurvivalH_mid_trans {α v w r q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w) (hwr : w < r)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : w ≤ v) :
    condSurvivalH α v w q r (condSurvivalH α r 0 1 w q) = condSurvivalH α v 0 1 w q := by
  have hr : 0 < r := hw.trans hwr
  have hqr_pos : 0 < condSurvivalH α r 0 1 w q := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
  rw [condSurvivalH_zero_one_eq hq0 (hw.le.trans hv)]
  rcases eq_or_lt_of_le hv with rfl | hwv
  · rw [condSurvivalH_self, div_self hw.ne', mul_one, gammaAlpha_gammaAlphaInv hq0]
  · rw [condSurvivalH_of_gt hwv hqr_pos, condSurvivalH_zero_one_eq hq0 hr.le]
    set u₀ : ℝ := gammaAlphaInv α q
    have hu₀ : 0 ≤ u₀ := gammaAlphaInv_nonneg hα1 hq0 hq1
    have hu₁ : u₀ ≤ u₀ * (r / w) := le_mul_of_one_le_right hu₀ ((one_le_div hw).2 hwr.le)
    have hden : 0 < 1 + (1 - α) * u₀ := by linarith [mul_nonneg (sub_nonneg.2 hα1) hu₀]
    have hdiv1 : gammaAlpha α (u₀ * (r / w)) / q =
        gammaAlpha α ((u₀ * (r / w) - u₀) / (1 + (1 - α) * u₀)) := by
      conv_lhs => rw [show q = gammaAlpha α u₀ from (gammaAlpha_gammaAlphaInv hq0).symm]
      exact gammaAlpha_div_gammaAlpha hα1 hu₁ hu₀
    have hnn1 : 0 ≤ (u₀ * (r / w) - u₀) / (1 + (1 - α) * u₀) :=
      div_nonneg (sub_nonneg.2 hu₁) hden.le
    rw [hdiv1, gammaAlphaInv_gammaAlpha hα1 hnn1]
    have harg_eq : ((u₀ * (r / w) - u₀) / (1 + (1 - α) * u₀)) * ((v - w) / (r - w)) =
        (u₀ * (v / w) - u₀) / (1 + (1 - α) * u₀) := by
      field_simp [hw.ne', (sub_pos.2 hwr).ne', hden.ne']
    rw [harg_eq, ← gammaAlpha_div_gammaAlpha hα1
      (le_mul_of_one_le_right hu₀ ((one_le_div hw).2 hv)) hu₀, gammaAlpha_gammaAlphaInv hq0]
    field_simp [hq0.ne']

theorem condSurvivalH_zero_one_symm_iff {α w r q q' : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w < r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hq'0 : 0 < q') (hq'1 : q' ≤ 1) :
    condSurvivalH α w 0 1 r q' ≤ q ↔ q' ≤ condSurvivalH α r 0 1 w q := by
  have hr : 0 < r := hw.trans hwr
  rw [condSurvivalH_zero_one_eq hq'0 hw.le, condSurvivalH_zero_one_eq hq0 hr.le]
  have h1 : 0 ≤ gammaAlphaInv α q' * (w / r) :=
    mul_nonneg (gammaAlphaInv_nonneg hα1 hq'0 hq'1) (div_nonneg hw.le hr.le)
  have h2 : 0 ≤ gammaAlphaInv α q * (r / w) :=
    mul_nonneg (gammaAlphaInv_nonneg hα1 hq0 hq1) (div_nonneg hr.le hw.le)
  rw [gammaAlpha_gammaAlphaInv_le_iff hα1 h1 hq0, le_gammaAlpha_gammaAlphaInv_iff hα1 h2 hq'0]
  have heq : gammaAlphaInv α q * (r / w) ≤ gammaAlphaInv α q' ↔
      gammaAlphaInv α q ≤ gammaAlphaInv α q' * (w / r) := by
    rw [← le_div_iff₀ (div_pos hr hw)]
    field_simp [hw.ne', hr.ne']
  exact heq.symm

/-- For $\alpha \le 1$ and $s \in [0, 1]$, the ratio
$u \mapsto \Gamma_\alpha(su)/\Gamma_\alpha(u)$ is monotone non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_gammaAlpha_mul_div_gammaAlpha {α s : ℝ} (hα1 : α ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    MonotoneOn (fun u ↦ gammaAlpha α (s * u) / gammaAlpha α u) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  dsimp only
  have hratio (u : ℝ) (hu : 0 ≤ u) :
      gammaAlpha α u / gammaAlpha α (s * u) =
        gammaAlpha α ((1 - s) * u / (1 + (1 - α) * (s * u))) := by
    rw [gammaAlpha_div_gammaAlpha hα1 (mul_le_of_le_one_left hu hs1) (mul_nonneg hs0 hu)]
    congr 2; ring
  have hnum1 : 0 ≤ (1 - s) * u₁ / (1 + (1 - α) * (s * u₁)) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hs1) hu₁)
      (by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hs0 hu₁)])
  have hnum2 : 0 ≤ (1 - s) * u₂ / (1 + (1 - α) * (s * u₂)) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hs1) hu₂)
      (by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hs0 hu₂)])
  have hden1 : 0 < 1 + (1 - α) * (s * u₁) :=
    by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hs0 hu₁)]
  have hden2 : 0 < 1 + (1 - α) * (s * u₂) :=
    by linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hs0 hu₂)]
  have harg_le : (1 - s) * u₁ / (1 + (1 - α) * (s * u₁)) ≤
      (1 - s) * u₂ / (1 + (1 - α) * (s * u₂)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hu₁₂)]
  have hanti := gammaAlpha_antitoneOn hα1 hnum1 hnum2 harg_le
  rw [← hratio u₁ hu₁, ← hratio u₂ hu₂] at hanti
  have hpos1 : 0 < gammaAlpha α u₁ := gammaAlpha_pos hα1 hu₁
  have hpos2 : 0 < gammaAlpha α u₂ := gammaAlpha_pos hα1 hu₂
  have hpos_s1 : 0 < gammaAlpha α (s * u₁) := gammaAlpha_pos hα1 (mul_nonneg hs0 hu₁)
  have hpos_s2 : 0 < gammaAlpha α (s * u₂) := gammaAlpha_pos hα1 (mul_nonneg hs0 hu₂)
  rw [div_le_div_iff₀ hpos1 hpos2]
  rw [div_le_div_iff₀ hpos_s2 hpos_s1] at hanti
  linarith

/-! ### Worst-case distribution $F_{\alpha, r, w, q}$ and repaired reduced set
$\mathcal{S}_{\alpha, w, q}$ -/

/-- One-parameter extremal generalized Pareto distribution $F_{\alpha, r, w, q}$. -/
def worstCaseDistF (α r w q : ℝ) : Measure ℝ :=
  if r < w then twoPieceMeasure α r 1 w q
  else twoPieceMeasure α 0 1 r (condSurvivalH α r 0 1 w q)

theorem worstCaseDistF_def (α r w q : ℝ) :
    worstCaseDistF α r w q =
      if r < w then twoPieceMeasure α r 1 w q
      else twoPieceMeasure α 0 1 r (condSurvivalH α r 0 1 w q) := by
  rfl

theorem worstCaseDistF_of_lt {α r w q : ℝ} (hrw : r < w) :
    worstCaseDistF α r w q = twoPieceMeasure α r 1 w q :=
  ite_eq_left_iff.mpr fun h ↦ absurd hrw h

theorem worstCaseDistF_of_ge {α r w q : ℝ} (hwr : w ≤ r) :
    worstCaseDistF α r w q = twoPieceMeasure α 0 1 r (condSurvivalH α r 0 1 w q) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hwr (not_le.2 h)

theorem worstCaseDistF_self {α w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) :
    worstCaseDistF α w w q = twoPieceMeasure α 0 1 w q := by
  rw [worstCaseDistF_of_ge le_rfl, condSurvivalH_right hw zero_lt_one hq0]

private lemma twoPieceMeasure_eq_of_cdf_eq {α w₁ q₁ w₂ q₂ α' w₁' q₁' w₂' q₂' : ℝ}
    (h : α ≤ 1 ∧ 0 ≤ min w₁ w₂ ∧ 0 < max w₁ w₂ ∧ 0 < min q₁ q₂ ∧ max q₁ q₂ ≤ 1)
    (h' : α' ≤ 1 ∧ 0 ≤ min w₁' w₂' ∧ 0 < max w₁' w₂' ∧ 0 < min q₁' q₂' ∧ max q₁' q₂' ≤ 1)
    (hcdf : twoPieceCdf α w₁ q₁ w₂ q₂ = twoPieceCdf α' w₁' q₁' w₂' q₂') :
    twoPieceMeasure α w₁ q₁ w₂ q₂ = twoPieceMeasure α' w₁' q₁' w₂' q₂' := by
  rw [twoPieceMeasure_eq_measure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
    twoPieceMeasure_eq_measure h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2]
  have h1 := isCdf_twoPieceCdf h.1 h.2.1 h.2.2.2.1 h.2.2.2.2
  have h2 := isCdf_twoPieceCdf h'.1 h'.2.1 h'.2.2.2.1 h'.2.2.2.2
  have := h1.isProbabilityMeasure_measure; have := h2.isProbabilityMeasure_measure
  refine (Measure.cdf_eq_iff _ _).1 ?_; ext v; rw [h1.cdf_measure, h2.cdf_measure, hcdf]

theorem twoPieceMeasure_eq_worstCaseDistF_of_lt {α w q r : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w < r) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    twoPieceMeasure α w q r (condSurvivalH α r 0 1 w q) = worstCaseDistF α r w q := by
  rw [worstCaseDistF_of_ge hwr.le]
  set qr := condSurvivalH α r 0 1 w q
  have hr : 0 < r := hw.trans hwr
  have hqr_pos : 0 < qr := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
  have hqr_le : qr ≤ q :=
    (condSurvivalH_antitoneOn hα1 hw zero_lt_one hq1 hw.le hr.le hwr.le).trans_eq
      (condSurvivalH_right hw zero_lt_one hq0)
  refine twoPieceMeasure_eq_of_cdf_eq
    ⟨hα1, by rw [min_eq_left hwr.le]; exact hw.le, by rw [max_eq_right hwr.le]; exact hr,
      by rwa [min_eq_right hqr_le], by rw [max_eq_left hqr_le]; exact hq1⟩
    ⟨hα1, by rw [min_eq_left hr.le], by rwa [max_eq_right hr.le],
      by rw [min_eq_right (hqr_le.trans hq1)]; exact hqr_pos,
      by rw [max_eq_left (hqr_le.trans hq1)]⟩ ?_
  ext v
  by_cases hv0 : v < 0
  · rw [twoPieceCdf_of_lt_zero hv0, twoPieceCdf_of_lt_zero hv0]
  have hv0' : 0 ≤ v := not_lt.1 hv0
  rcases lt_or_ge v w with hvw | hwv
  · rw [twoPieceCdf_of_mem_Ico_left hv0' (by rw [min_eq_left hwr.le]; exact hvw),
      twoPieceCdf_of_mem_Ico_mid (by rw [min_eq_left hr.le])
        (by rw [min_eq_left hr.le]; exact hv0') (by rw [max_eq_right hr.le]; exact hvw.trans hwr),
      min_eq_left hwr.le, max_eq_left hqr_le, min_eq_left hr.le, max_eq_right hr.le,
      max_eq_left (hqr_le.trans hq1), min_eq_right (hqr_le.trans hq1),
      condSurvivalH_zero_one_trans hα1 hw hwr.le hq0 hq1 hv0']
  · rcases lt_or_ge v r with hvr | hrv
    · rw [twoPieceCdf_of_mem_Ico_mid (by rw [min_eq_left hwr.le]; exact hw.le)
        (by rw [min_eq_left hwr.le]; exact hwv) (by rw [max_eq_right hwr.le]; exact hvr),
        twoPieceCdf_of_mem_Ico_mid (by rw [min_eq_left hr.le])
          (by rw [min_eq_left hr.le]; exact hv0') (by rw [max_eq_right hr.le]; exact hvr),
        min_eq_left hwr.le, max_eq_right hwr.le, max_eq_left hqr_le, min_eq_right hqr_le,
        min_eq_left hr.le, max_eq_right hr.le, max_eq_left (hqr_le.trans hq1),
        min_eq_right (hqr_le.trans hq1), condSurvivalH_mid_trans hα1 hw hwr hq0 hq1 hwv,
        condSurvivalH_zero_one_trans hα1 hw hwr.le hq0 hq1 hv0']
    · rw [twoPieceCdf_of_le_right (by rw [min_eq_left hwr.le]; exact hw.le)
        (by rw [max_eq_right hwr.le]; exact hrv),
        twoPieceCdf_of_le_right (by rw [min_eq_left hr.le]) (by rw [max_eq_right hr.le]; exact hrv)]

private lemma condSurvivalH_right_one (α v a b : ℝ) : condSurvivalH α v a 1 b 1 = 1 := by
  by_cases hv : v ≤ a
  · exact condSurvivalH_le hv
  · rw [condSurvivalH_of_gt (lt_of_not_ge hv) zero_lt_one, div_one, gammaAlphaInv_one,
      zero_mul, gammaAlpha_zero, mul_one]

theorem survival_worstCaseDistF_le_zero {α r w q v : ℝ} (hα1 : α ≤ 1) (hr0 : 0 ≤ r)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : v ≤ 0) :
    survival (worstCaseDistF α r w q) v = 1 := by
  by_cases hrw : r < w
  · rw [worstCaseDistF_of_lt hrw]
    exact survival_twoPieceMeasure_of_le_zero hα1 (by rwa [min_eq_left hrw.le])
      (by rwa [max_eq_right hrw.le]) (by rwa [min_eq_right hq1]) (by rw [max_eq_left hq1]) hv
  · have hwr : w ≤ r := not_lt.1 hrw
    have hr : 0 < r := hw.trans_le hwr
    have hqr0 : 0 < condSurvivalH α r 0 1 w q := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
    have hqr1 : condSurvivalH α r 0 1 w q ≤ 1 :=
      condSurvivalH_le_left hα1 hw zero_lt_one hq1
    rw [worstCaseDistF_of_ge hwr]
    exact survival_twoPieceMeasure_of_le_zero hα1 (by rw [min_eq_left hr.le])
      (by rwa [max_eq_right hr.le]) (by rwa [min_eq_right hqr1])
      (by rw [max_eq_left hqr1]) hv

theorem survival_worstCaseDistF_of_lt_le_left {α r w q v : ℝ} (hα1 : α ≤ 1) (hr0 : 0 ≤ r)
    (hrw : r < w) (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : v ≤ r) :
    survival (worstCaseDistF α r w q) v = 1 := by
  have hw : 0 < w := hr0.trans_lt hrw
  rcases le_or_gt v 0 with hv0 | hv0
  · exact survival_worstCaseDistF_le_zero hα1 hr0 hw hq0 hq1 hv0
  · rw [worstCaseDistF_of_lt hrw, survival_twoPieceMeasure_of_Ioc_left hα1
      (by rwa [min_eq_left hrw.le]) (by rwa [max_eq_right hrw.le]) (by rwa [min_eq_right hq1])
      (by rw [max_eq_left hq1]) hv0 (by rwa [min_eq_left hrw.le]), min_eq_left hrw.le,
      max_eq_left hq1, condSurvivalH_right_one]

theorem survival_worstCaseDistF_of_lt_mid {α r w q v : ℝ} (hα1 : α ≤ 1) (hr0 : 0 ≤ r)
    (hrw : r < w) (hq0 : 0 < q) (hq1 : q ≤ 1) (hrv : r < v) (hvw : v ≤ w) :
    survival (worstCaseDistF α r w q) v = condSurvivalH α v r 1 w q := by
  have hw : 0 < w := hr0.trans_lt hrw
  rw [worstCaseDistF_of_lt hrw, survival_twoPieceMeasure_of_Ioc_mid hα1
    (by rwa [min_eq_left hrw.le]) (by rwa [max_eq_right hrw.le]) (by rwa [min_eq_right hq1])
    (by rw [max_eq_left hq1]) (by rwa [min_eq_left hrw.le]) (by rwa [max_eq_right hrw.le]),
    min_eq_left hrw.le, max_eq_right hrw.le, max_eq_left hq1, min_eq_right hq1]

theorem survival_worstCaseDistF_of_lt_gt {α r w q v : ℝ} (hα1 : α ≤ 1) (hr0 : 0 ≤ r)
    (hrw : r < w) (hq0 : 0 < q) (hq1 : q ≤ 1) (hwv : w < v) :
    survival (worstCaseDistF α r w q) v = 0 := by
  have hw : 0 < w := hr0.trans_lt hrw
  rw [worstCaseDistF_of_lt hrw]
  exact survival_twoPieceMeasure_of_gt_right hα1 (by rwa [min_eq_left hrw.le])
    (by rwa [max_eq_right hrw.le]) (by rwa [min_eq_right hq1]) (by rw [max_eq_left hq1])
    (by rwa [max_eq_right hrw.le])

theorem survival_worstCaseDistF_of_ge_le {α r w q v : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w ≤ r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hv : v ≤ r) :
    survival (worstCaseDistF α r w q) v = condSurvivalH α v 0 1 w q := by
  have hr : 0 < r := hw.trans_le hwr
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [survival_worstCaseDistF_le_zero hα1 hr.le hw hq0 hq1 hv0, condSurvivalH_le hv0]
  · have hqr0 : 0 < condSurvivalH α r 0 1 w q := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
    have hqr1 : condSurvivalH α r 0 1 w q ≤ 1 := condSurvivalH_le_left hα1 hw zero_lt_one hq1
    rw [worstCaseDistF_of_ge hwr, survival_twoPieceMeasure_of_Ioc_mid hα1
      (by rw [min_eq_left hr.le]) (by rwa [max_eq_right hr.le]) (by rwa [min_eq_right hqr1])
      (by rw [max_eq_left hqr1]) (by rwa [min_eq_left hr.le]) (by rwa [max_eq_right hr.le]),
      min_eq_left hr.le, max_eq_right hr.le, max_eq_left hqr1, min_eq_right hqr1]
    exact condSurvivalH_zero_one_trans hα1 hw hwr hq0 hq1 hv0.le

theorem survival_worstCaseDistF_of_ge_gt {α r w q v : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w ≤ r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hrv : r < v) :
    survival (worstCaseDistF α r w q) v = 0 := by
  have hr : 0 < r := hw.trans_le hwr
  have hqr0 : 0 < condSurvivalH α r 0 1 w q := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1
  have hqr1 : condSurvivalH α r 0 1 w q ≤ 1 := condSurvivalH_le_left hα1 hw zero_lt_one hq1
  rw [worstCaseDistF_of_ge hwr]
  exact survival_twoPieceMeasure_of_gt_right hα1 (by rw [min_eq_left hr.le])
    (by rwa [max_eq_right hr.le]) (by rwa [min_eq_right hqr1]) (by rw [max_eq_left hqr1])
    (by rwa [max_eq_right hr.le])

/-- Repaired 1D parameter interval $\{r \ge \underline{r}_\alpha(w, q) : r < w \lor
r \le \overline{r}_\alpha(w, q)\}$. -/
def reducedParamSet (α w q : ℝ) : Set ℝ :=
  {r : ℝ | rLower α w q ≤ r ∧ (r < w ∨ (r : WithTop ℝ) ≤ rUpper α w q)}

theorem reducedParamSet_def (α w q : ℝ) :
    reducedParamSet α w q =
      {r : ℝ | rLower α w q ≤ r ∧ (r < w ∨ (r : WithTop ℝ) ≤ rUpper α w q)} := by
  rfl

theorem mem_reducedParamSet_iff {α w q r : ℝ} :
    r ∈ reducedParamSet α w q ↔
      rLower α w q ≤ r ∧ (r < w ∨ (r : WithTop ℝ) ≤ rUpper α w q) :=
  Iff.rfl

/-- One-dimensional reduced distribution family $\mathcal{S}_{\alpha, w, q}$. -/
def reducedDistSet (α w q : ℝ) : Set (Measure ℝ) :=
  (fun r ↦ worstCaseDistF α r w q) '' reducedParamSet α w q

theorem reducedDistSet_def (α w q : ℝ) :
    reducedDistSet α w q = (fun r ↦ worstCaseDistF α r w q) '' reducedParamSet α w q := by
  rfl

theorem reducedDistSet_nonempty {α w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    (reducedDistSet α w q).Nonempty :=
  ⟨worstCaseDistF α (rLower α w q) w q, rLower α w q,
    ⟨le_rfl, Or.inl (rLower_lt_w hw hq0 hq1)⟩, rfl⟩

private lemma alphaRegularDistSet_change_point {α w₁ w₂ : ℝ} {I₁ I₂ : Set ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ alphaRegularDistSet α w₁ I₁) (hw₂ : survival μ w₂ ∈ I₂) :
    μ ∈ alphaRegularDistSet α w₂ I₂ :=
  ⟨⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.1, hw₂⟩, hμ.2⟩

theorem worstCaseDistF_mem_alphaRegularDistSet {α r w q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) (hr : r ∈ reducedParamSet α w q) :
    worstCaseDistF α r w q ∈ alphaRegularDistSet α w {q} := by
  have hr0 : 0 < r := (rLower_pos hα1 hw hq0 hq1.le).trans_le hr.1
  rcases lt_or_ge r w with hrw | hwr
  · rw [worstCaseDistF_of_lt hrw]
    have hmem := (twoPieceMeasure_mem_alphaRegularDistSet_iff hα1 hr0.le hrw hq0 hq1.le le_rfl).2
      (condSurvivalH_le_left hα1 hw zero_lt_one hq1.le)
    exact hmem.2
  · have hsw := survival_worstCaseDistF_of_ge_le hα1 hw hwr hq0 hq1.le hwr
    rw [worstCaseDistF_of_ge hwr] at hsw ⊢
    set qr := condSurvivalH α r 0 1 w q
    have hqr0 : 0 < qr := condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1.le
    have hqr1 : qr ≤ 1 := condSurvivalH_le_left hα1 hw zero_lt_one hq1.le
    have hmem := (twoPieceMeasure_mem_alphaRegularDistSet_iff hα1 le_rfl hr0 hqr0 hqr1 le_rfl).2
      (by rw [condSurvivalH_self])
    refine alphaRegularDistSet_change_point hmem.2 ?_
    rw [hsw, condSurvivalH_right hw zero_lt_one hq0]; rfl

theorem reducedDistSet_subset_alphaRegularDistSet {α w q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) :
    reducedDistSet α w q ⊆ alphaRegularDistSet α w {q} := by
  rintro _ ⟨r, hr, rfl⟩
  exact worstCaseDistF_mem_alphaRegularDistSet hα1 hw hq0 hq1 hr

theorem isOptimalReserve_worstCaseDistF {α r w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) (hr : r ∈ reducedParamSet α w q) :
    IsOptimalReserve (worstCaseDistF α r w q) r := by
  have hmem := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hq0 hq1 hr
  have hr0 : 0 < r := (rLower_pos hα1 hw hq0 hq1.le).trans_le hr.1
  refine isOptimalReserve_of_forall_le hmem.1.1 hmem.1.2.1 hr0.le fun v hv ↦ ?_
  rcases lt_or_ge r w with hrw | hwr
  · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq0 hq1.le le_rfl, mul_one]
    rcases le_or_gt v r with hvr | hrv
    · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq0 hq1.le hvr, mul_one]; exact hvr
    · rcases le_or_gt v w with hvw | hwv
      · rw [survival_worstCaseDistF_of_lt_mid hα1 hr0.le hrw hq0 hq1.le hrv hvw]
        have hcond : (w - r) / gammaAlphaInv α (q / 1) - (1 - α) * r ≤ α * r := by
          rw [div_one]
          have hinv : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
          have h1 : w - r ≤ r * gammaAlphaInv α q := by
            have hmul := mul_le_mul_of_nonneg_right hr.1 (add_pos hinv zero_lt_one).le
            rw [rLower_def, div_mul_cancel₀ _ (add_pos hinv zero_lt_one).ne'] at hmul
            linarith
          have h2 : (w - r) / gammaAlphaInv α q ≤ r := (div_le_iff₀ hinv).2 h1
          linarith
        have hanti := antitoneOn_mul_condSurvivalH hα0 hα1 hrw zero_lt_one hq0 hq1 le_rfl hcond
        have hres := hanti le_rfl hrv.le hrv.le
        dsimp only at hres; rwa [condSurvivalH_self, mul_one] at hres
      · rw [survival_worstCaseDistF_of_lt_gt hα1 hr0.le hrw hq0 hq1.le hwv, mul_zero]; exact hr0.le
  · have hru : (r : WithTop ℝ) ≤ rUpper α w q := hr.2.resolve_left (not_lt.2 hwr)
    rw [survival_worstCaseDistF_of_ge_le hα1 hw hwr hq0 hq1.le le_rfl]
    rcases le_or_gt v r with hvr | hrv
    · rw [survival_worstCaseDistF_of_ge_le hα1 hw hwr hq0 hq1.le hvr]
      have hcond : α * r ≤ (w - 0) / gammaAlphaInv α (q / 1) - (1 - α) * 0 := by
        rw [sub_zero, div_one, mul_zero, sub_zero]
        have hle := (coe_le_rUpper_iff hα0 hw hq0 hq1).1 hru
        rw [le_div_iff₀ (gammaAlphaInv_pos hq0 hq1)]; linarith
      have hmono := monotoneOn_mul_condSurvivalH hα0 hα1 hw zero_lt_one hq0 hq1 hcond
      exact hmono ⟨hv, hvr⟩ ⟨hr0.le, le_rfl⟩ hvr
    · rw [survival_worstCaseDistF_of_ge_gt hα1 hw hwr hq0 hq1.le hrv, mul_zero]
      exact mul_nonneg hr0.le (condSurvivalH_nonneg hα1 hw zero_lt_one hq1.le)

theorem oracleOpt_worstCaseDistF {α r w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) (hr : r ∈ reducedParamSet α w q) :
    oracleOpt (worstCaseDistF α r w q) =
      if r < w then r else r * condSurvivalH α r 0 1 w q := by
  have hr0 : 0 < r := (rLower_pos hα1 hw hq0 hq1.le).trans_le hr.1
  rw [← (isOptimalReserve_worstCaseDistF hα0 hα1 hw hq0 hq1 hr).2]
  split_ifs with hrw
  · rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq0 hq1.le le_rfl, mul_one]
  · rw [survival_worstCaseDistF_of_ge_le hα1 hw (not_lt.1 hrw) hq0 hq1.le le_rfl]

/-! ### Feasible reserve-quantity pairs (`lem:G`, `lem:decreasingqs`, `lem:opt_feas`) -/

/-- Set $\mathcal{B}_\alpha(w, q)$ of feasible optimal-reserve/quantity pairs $(r^*, q^*)$
attained by distributions in $\mathcal{F}_\alpha(w, \{q\})$. -/
def feasibleReservePairSet (α w q : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 1 ∧
    ∃ μ ∈ alphaRegularDistSet α w {q}, IsOptimalReserve μ p.1 ∧ survival μ p.1 = p.2}

theorem feasibleReservePairSet_def (α w q : ℝ) :
    feasibleReservePairSet α w q =
      {p | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        ∃ μ ∈ alphaRegularDistSet α w {q}, IsOptimalReserve μ p.1 ∧ survival μ p.1 = p.2} := by
  rfl

private lemma feasible_pair_bounds {α w q r qs : ℝ} (hw : 0 < w) (_hq0 : 0 < q) (_hq1 : q < 1)
    {μ : Measure ℝ} (hμ : μ ∈ alphaRegularDistSet α w {q}) (hopt : IsOptimalReserve μ r)
    (hqs : survival μ r = qs) :
    0 < r ∧ qs ∈ Set.Ioc 0 1 ∧ (r = w → qs = q) ∧
      ((w ≤ r ∧ qs ≤ q) ∨ (r ≤ w ∧ q ≤ qs)) := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hopt_pos : 0 < oracleOpt μ := oracleOpt_pos_of_mem_generalDistSet hμ.1
  obtain ⟨_, a, b, f, ha0, _, hle, hgt, _, _, _, _, _⟩ := hμ.2
  obtain ⟨hr_pos, _, _, hsr_pos⟩ := isOptimalReserve_support_bounds ha0 hle hgt hopt hopt_pos
  have hqs_pos : 0 < qs := hqs ▸ hsr_pos
  have hqs_le1 : qs ≤ 1 := hqs ▸ survival_le_one μ r
  have hsw : survival μ w = q := hμ.1.2.2.2
  have heq : r = w → qs = q := fun h ↦ by subst h; rw [← hqs, hsw]
  have hord : (w ≤ r ∧ qs ≤ q) ∨ (r ≤ w ∧ q ≤ qs) := by
    rcases le_total w r with hwr | hrw
    · exact Or.inl ⟨hwr, hqs ▸ hsw ▸ survival_antitone μ hwr⟩
    · exact Or.inr ⟨hrw, hqs ▸ hsw ▸ survival_antitone μ hrw⟩
  exact ⟨hr_pos, ⟨hqs_pos, hqs_le1⟩, heq, hord⟩

/-- Survival domination by the two-piece Pareto law (`lem:G` helper): for any
$\mu \in \mathcal{F}_\alpha(w, \{q\})$ with optimal reserve $r^*$ and $q^* = \overline{F}_\mu(r^*)$,
$\overline{G}_{w, q, r^*, q^*}(v) \le \overline{F}_\mu(v)$ for all $v \ge 0$. -/
theorem survival_twoPieceMeasure_le_of_mem {α w q r qs v : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) {μ : Measure ℝ} (hμ : μ ∈ alphaRegularDistSet α w {q})
    (hopt : IsOptimalReserve μ r) (hqs : survival μ r = qs) (hv : 0 ≤ v) :
    survival (twoPieceMeasure α w q r qs) v ≤ survival μ v := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  obtain ⟨hr_pos, ⟨hqs_pos, hqs_le1⟩, _, hord⟩ :=
    feasible_pair_bounds hw hq0 hq1 hμ hopt hqs
  have h0 : survival μ 0 = 1 := survival_eq_one_of_le μ hμ.1.1.2 le_rfl
  have hsw : survival μ w = q := hμ.1.2.2.2
  have hw0 : 0 ≤ min w r := le_min hw.le hr_pos.le
  have hw2 : 0 < max w r := lt_max_of_lt_left hw
  have hq0m : 0 < min q qs := lt_min hq0 hqs_pos
  have hq1m : max q qs ≤ 1 := max_le hq1.le hqs_le1
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [survival_twoPieceMeasure_of_le_zero hα1 hw0 hw2 hq0m hq1m le_rfl, h0]
  · rcases lt_trichotomy r w with hrw | rfl | hwr
    · have hqle : q ≤ qs := hord.elim (fun h ↦ absurd h.1 hrw.not_ge) (fun h ↦ h.2)
      rcases le_or_gt v r with hvr | hrv
      · rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m hv_pos
          (by rwa [min_eq_right hrw.le]), min_eq_right hrw.le, max_eq_right hqle, ← hqs]
        have hsc := singleCrossing_alphaRegular_le hα1 hμ.2 hr_pos (by rw [h0]; exact zero_lt_one)
          ⟨hv, hvr⟩
        rwa [h0] at hsc
      · rcases le_or_gt v w with hvw | hwv
        · rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
            (by rwa [min_eq_right hrw.le]) (by rwa [max_eq_left hrw.le]),
            min_eq_right hrw.le, max_eq_left hrw.le, max_eq_right hqle, min_eq_left hqle,
            ← hqs, ← hsw]
          exact singleCrossing_alphaRegular_le hα1 hμ.2 hrw (hqs ▸ hqs_pos) ⟨hrv.le, hvw⟩
        · rw [survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 hq0m hq1m
            (by rwa [max_eq_left hrw.le])]
          exact survival_nonneg μ v
    · obtain rfl : qs = q := hqs.symm.trans hsw
      rcases le_or_gt v r with hvr | hrv
      · rw [survival_twoPieceMeasure_of_Ioc_left hα1 (by rw [min_self]; exact hr_pos.le)
          (by rwa [max_self]) (by rwa [min_self]) (by rw [max_self]; exact hq1.le)
          hv_pos (by rwa [min_self]), min_self, max_self]
        have hsc := singleCrossing_alphaRegular_le hα1 hμ.2 hr_pos (by rw [h0]; exact zero_lt_one)
          ⟨hv, hvr⟩
        rwa [h0, hsw] at hsc
      · rw [survival_twoPieceMeasure_of_gt_right hα1 (by rw [min_self]; exact hr_pos.le)
          (by rwa [max_self]) (by rwa [min_self]) (by rw [max_self]; exact hq1.le)
          (by rwa [max_self])]
        exact survival_nonneg μ v
    · have hqle : qs ≤ q := hord.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hwr.not_ge)
      rcases le_or_gt v w with hvw | hwv
      · rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m hv_pos
          (by rwa [min_eq_left hwr.le]), min_eq_left hwr.le, max_eq_left hqle]
        have hsc := singleCrossing_alphaRegular_le hα1 hμ.2 hw (by rw [h0]; exact zero_lt_one)
          ⟨hv, hvw⟩
        rwa [h0, hsw] at hsc
      · rcases le_or_gt v r with hvr | hrv
        · rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
            (by rwa [min_eq_left hwr.le]) (by rwa [max_eq_right hwr.le]),
            min_eq_left hwr.le, max_eq_right hwr.le, max_eq_left hqle, min_eq_right hqle,
            ← hqs, ← hsw]
          exact singleCrossing_alphaRegular_le hα1 hμ.2 hwr (hsw ▸ hq0) ⟨hwv.le, hvr⟩
        · rw [survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 hq0m hq1m
            (by rwa [max_eq_right hwr.le])]
          exact survival_nonneg μ v

/-- Two-piece sufficiency characterization of $\mathcal{B}_\alpha(w, q)$ (`lem:G`). -/
theorem mem_feasibleReservePairSet_iff_twoPiece {α w q : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ × ℝ) :
    p ∈ feasibleReservePairSet α w q ↔
      0 < p.1 ∧ p.2 ∈ Set.Ioc 0 1 ∧ (p.1 = w → p.2 = q) ∧
        ((w ≤ p.1 ∧ p.2 ≤ q) ∨ (p.1 ≤ w ∧ q ≤ p.2)) ∧
        twoPieceMeasure α w q p.1 p.2 ∈ alphaRegularDistSet α w {q} ∧
        IsOptimalReserve (twoPieceMeasure α w q p.1 p.2) p.1 ∧
        survival (twoPieceMeasure α w q p.1 p.2) p.1 = p.2 := by
  rcases p with ⟨r, qs⟩; dsimp only
  constructor
  · rintro ⟨_, _, μ, hμ, hopt, hqs⟩
    dsimp only at hopt hqs
    have : IsProbabilityMeasure μ := hμ.1.1.1
    obtain ⟨hr_pos, hqs_ioc, heq, hord⟩ := feasible_pair_bounds hw hq0 hq1 hμ hopt hqs
    have hw0 : 0 ≤ min w r := le_min hw.le hr_pos.le
    have hw2 : 0 < max w r := lt_max_of_lt_left hw
    have hq0m : 0 < min q qs := lt_min hq0 hqs_ioc.1
    have hq1m : max q qs ≤ 1 := max_le hq1.le hqs_ioc.2
    have h0 : survival μ 0 = 1 := survival_eq_one_of_le μ hμ.1.1.2 le_rfl
    have hsw : survival μ w = q := hμ.1.2.2.2
    have hcond : condSurvivalH α (min w r) 0 1 (max w r) (min q qs) ≤ max q qs := by
      rcases lt_trichotomy w r with hwr | rfl | hrw
      · have hqle : qs ≤ q := hord.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hwr.not_ge)
        rw [min_eq_left hwr.le, max_eq_right hwr.le, min_eq_right hqle, max_eq_left hqle]
        have hsc := singleCrossing_alphaRegular_le hα1 hμ.2 hr_pos (by rw [h0]; exact zero_lt_one)
          ⟨hw.le, hwr.le⟩
        rwa [h0, hsw, hqs] at hsc
      · rw [min_self, max_self, heq rfl, min_self, max_self,
          condSurvivalH_right hw zero_lt_one hq0]
      · have hqle : q ≤ qs := hord.elim (fun h ↦ absurd h.1 hrw.not_ge) (fun h ↦ h.2)
        rw [min_eq_right hrw.le, max_eq_left hrw.le, min_eq_left hqle, max_eq_right hqle]
        have hsc := singleCrossing_alphaRegular_le hα1 hμ.2 hw (by rw [h0]; exact zero_lt_one)
          ⟨hr_pos.le, hrw.le⟩
        rwa [h0, hsw, hqs] at hsc
    have hG_mem := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
      (fun h ↦ (heq h.symm).symm) hord).2 hcond
    have hG_surv : survival (twoPieceMeasure α w q r qs) r = qs :=
      survival_twoPieceMeasure_right hα1 hw0 hw2 hq0m hq1m (fun h ↦ absurd h hr_pos.ne')
        (fun h ↦ (heq h.symm).symm) hord
    have hG_opt : IsOptimalReserve (twoPieceMeasure α w q r qs) r := by
      refine isOptimalReserve_of_forall_le hG_mem.1.1.1 hG_mem.1.1.2.1 hr_pos.le fun v hv ↦ ?_
      have hdom := survival_twoPieceMeasure_le_of_mem hα1 hw hq0 hq1 hμ hopt hqs hv
      calc
        v * survival (twoPieceMeasure α w q r qs) v ≤ v * survival μ v :=
          mul_le_mul_of_nonneg_left hdom hv
        _ ≤ oracleOpt μ := mul_survival_le_oracleOpt hμ.1.1 hμ.1.2.1 hv
        _ = r * survival μ r := hopt.2.symm
        _ = r * survival (twoPieceMeasure α w q r qs) r := by rw [hqs, hG_surv]
    exact ⟨hr_pos, hqs_ioc, heq, hord, hG_mem.1, hG_opt, hG_surv⟩
  · rintro ⟨hr_pos, hqs_ioc, _, _, hG_mem, hG_opt, hG_surv⟩
    exact ⟨hr_pos.le, ⟨hqs_ioc.1.le, hqs_ioc.2⟩, twoPieceMeasure α w q r qs, hG_mem, hG_opt,
      hG_surv⟩

private lemma integrable_mul_survival_div_of_support {Ψ μ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    (hμ : IsProbabilityMeasure μ) {M c : ℝ} (hM : 0 ≤ M)
    (hs0 : ∀ p, M < p → survival μ p = 0) :
    Integrable (fun p ↦ p * survival μ p / c) Ψ := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  refine (Integrable.of_bound
    (measurable_id.mul (measurable_survival μ)).aestronglyMeasurable M ?_).div_const _
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
  change ‖p * survival μ p‖ ≤ M
  rw [Real.norm_of_nonneg (mul_nonneg hp (survival_nonneg μ p))]
  rcases le_or_gt p M with hpM | hMp
  · exact (mul_le_of_le_one_right hp (survival_le_one μ p)).trans hpM
  · rw [hs0 p hMp, mul_zero]; exact hM

private lemma expectedRevenue_div_twoPieceMeasure_antitoneOn_lt {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q r : ℝ} (hα1 : α ≤ 1) (hr0 : 0 < r) (hrw : r < w) (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun qs ↦ expectedRevenue Ψ (twoPieceMeasure α w q r qs) / (r * qs))
      (Set.Icc q 1) := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  intro qs₁ hqs1 qs₂ hqs2 h12
  dsimp only
  have hqs1_pos : 0 < qs₁ := hq0.trans_le hqs1.1
  have hqs2_pos : 0 < qs₂ := hqs1_pos.trans_le h12
  have hw0 : 0 ≤ min w r := le_min (hr0.trans hrw).le hr0.le
  have hw2 : 0 < max w r := lt_max_of_lt_left (hr0.trans hrw)
  have hq_min (qs : ℝ) (hqs : qs ∈ Set.Icc q 1) :
      0 < min q qs ∧ max q qs ≤ 1 := ⟨lt_min hq0 (hq0.trans_le hqs.1), max_le hq1.le hqs.2⟩
  have hpt : ∀ p ≥ 0,
      p * survival (twoPieceMeasure α w q r qs₂) p / (r * qs₂) ≤
        p * survival (twoPieceMeasure α w q r qs₁) p / (r * qs₁) := by
    intro p hp
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · rcases le_or_gt p r with hpr | hrp
      · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Icc q 1) :
            survival (twoPieceMeasure α w q r qs) p =
              gammaAlpha α (gammaAlphaInv α qs * (p / r)) := by
          rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 (hq_min qs hqs).1
            (hq_min qs hqs).2 hp_pos (by rwa [min_eq_right hrw.le]),
            min_eq_right hrw.le, max_eq_right hqs.1,
            condSurvivalH_zero_one_eq (hq0.trans_le hqs.1) hp]
        rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2]
        have hs0 : 0 ≤ p / r := div_nonneg hp hr0.le
        have hs1 : p / r ≤ 1 := (div_le_one hr0).2 hpr
        have hu₂ : 0 ≤ gammaAlphaInv α qs₂ := gammaAlphaInv_nonneg hα1 hqs2_pos hqs2.2
        have hu₁ : 0 ≤ gammaAlphaInv α qs₁ := gammaAlphaInv_nonneg hα1 hqs1_pos hqs1.2
        have hu21 : gammaAlphaInv α qs₂ ≤ gammaAlphaInv α qs₁ :=
          (gammaAlphaInv_le_iff α hqs2_pos hqs1_pos).2 h12
        have hmono := monotoneOn_gammaAlpha_mul_div_gammaAlpha hα1 hs0 hs1 hu₂ hu₁ hu21
        dsimp only at hmono
        rw [gammaAlpha_gammaAlphaInv hqs2_pos, gammaAlpha_gammaAlphaInv hqs1_pos] at hmono
        simp_rw [mul_comm (p / r)] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hp hr0.le)
        have hL : (p / r) * (gammaAlpha α (gammaAlphaInv α qs₂ * (p / r)) / qs₂) =
            p * gammaAlpha α (gammaAlphaInv α qs₂ * (p / r)) / (r * qs₂) := by ring
        have hR : (p / r) * (gammaAlpha α (gammaAlphaInv α qs₁ * (p / r)) / qs₁) =
            p * gammaAlpha α (gammaAlphaInv α qs₁ * (p / r)) / (r * qs₁) := by ring
        rwa [hL, hR] at hmul
      · rcases le_or_gt p w with hpw | hwp
        · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Icc q 1) :
              survival (twoPieceMeasure α w q r qs) p =
                qs * gammaAlpha α (gammaAlphaInv α (q / qs) * ((p - r) / (w - r))) := by
            rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 (hq_min qs hqs).1
              (hq_min qs hqs).2 (by rwa [min_eq_right hrw.le]) (by rwa [max_eq_left hrw.le]),
              min_eq_right hrw.le, max_eq_left hrw.le, max_eq_right hqs.1, min_eq_left hqs.1,
              condSurvivalH_of_gt hrp hq0]
          rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2,
            show p * (qs₂ * gammaAlpha α (gammaAlphaInv α (q / qs₂) * ((p - r) / (w - r)))) /
              (r * qs₂) = (p / r) * gammaAlpha α (gammaAlphaInv α (q / qs₂) *
              ((p - r) / (w - r))) by field_simp [hr0.ne', hqs2_pos.ne'],
            show p * (qs₁ * gammaAlpha α (gammaAlphaInv α (q / qs₁) * ((p - r) / (w - r)))) /
              (r * qs₁) = (p / r) * gammaAlpha α (gammaAlphaInv α (q / qs₁) *
              ((p - r) / (w - r))) by field_simp [hr0.ne', hqs1_pos.ne']]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp hr0.le)
          have hqdiv1 : 0 < q / qs₁ := div_pos hq0 hqs1_pos
          have hqdiv2 : 0 < q / qs₂ := div_pos hq0 hqs2_pos
          have harg1 : 0 ≤ gammaAlphaInv α (q / qs₁) * ((p - r) / (w - r)) :=
            mul_nonneg (gammaAlphaInv_nonneg hα1 hqdiv1 ((div_le_one hqs1_pos).2 hqs1.1))
              (div_nonneg (sub_pos.2 hrp).le (sub_pos.2 hrw).le)
          have harg2 : 0 ≤ gammaAlphaInv α (q / qs₂) * ((p - r) / (w - r)) :=
            mul_nonneg (gammaAlphaInv_nonneg hα1 hqdiv2 ((div_le_one hqs2_pos).2 hqs2.1))
              (div_nonneg (sub_pos.2 hrp).le (sub_pos.2 hrw).le)
          refine gammaAlpha_antitoneOn hα1 harg1 harg2 ?_
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sub_pos.2 hrp).le (sub_pos.2 hrw).le)
          exact (gammaAlphaInv_le_iff α hqdiv1 hqdiv2).2
            (div_le_div_of_nonneg_left hq0.le hqs1_pos h12)
        · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Icc q 1) :
              survival (twoPieceMeasure α w q r qs) p = 0 :=
            survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 (hq_min qs hqs).1
              (hq_min qs hqs).2 (by rwa [max_eq_left hrw.le])
          rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2]; simp
  have hint (qs : ℝ) (hqs : qs ∈ Set.Icc q 1) :
      Integrable (fun p ↦ p * survival (twoPieceMeasure α w q r qs) p / (r * qs)) Ψ :=
    integrable_mul_survival_div_of_support hΨ (isProbabilityMeasure_twoPieceMeasure α w q r qs)
      (hr0.trans hrw).le fun _ hp ↦ survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2
        (hq_min qs hqs).1 (hq_min qs hqs).2 (by rwa [max_eq_left hrw.le])
  rw [expectedRevenue_def, expectedRevenue_def, ← integral_div, ← integral_div]
  refine integral_mono_ae (hint qs₂ hqs2) (hint qs₁ hqs1) ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
  exact hpt p hp

private lemma expectedRevenue_div_twoPieceMeasure_antitoneOn_gt {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q r : ℝ} (hα1 : α ≤ 1) (hw : 0 < w) (hwr : w < r) (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun qs ↦ expectedRevenue Ψ (twoPieceMeasure α w q r qs) / (r * qs))
      (Set.Ioc 0 q) := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hr0 : 0 < r := hw.trans hwr
  intro qs₁ hqs1 qs₂ hqs2 h12
  dsimp only
  have hqs1_pos : 0 < qs₁ := hqs1.1
  have hqs2_pos : 0 < qs₂ := hqs1_pos.trans_le h12
  have hw0 : 0 ≤ min w r := le_min hw.le hr0.le
  have hw2 : 0 < max w r := lt_max_of_lt_left hw
  have hq_min (qs : ℝ) (hqs : qs ∈ Set.Ioc 0 q) :
      0 < min q qs ∧ max q qs ≤ 1 := ⟨lt_min hq0 hqs.1, max_le hq1.le (hqs.2.trans hq1.le)⟩
  have hpt : ∀ p ≥ 0,
      p * survival (twoPieceMeasure α w q r qs₂) p / (r * qs₂) ≤
        p * survival (twoPieceMeasure α w q r qs₁) p / (r * qs₁) := by
    intro p hp
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · rcases le_or_gt p w with hpw | hwp
      · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Ioc 0 q) :
            survival (twoPieceMeasure α w q r qs) p = condSurvivalH α p 0 1 w q := by
          rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 (hq_min qs hqs).1
            (hq_min qs hqs).2 hp_pos (by rwa [min_eq_left hwr.le]),
            min_eq_left hwr.le, max_eq_left hqs.2]
        rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2]
        have hnn : 0 ≤ p * condSurvivalH α p 0 1 w q :=
          mul_nonneg hp (condSurvivalH_nonneg hα1 hw zero_lt_one hq1.le)
        exact div_le_div_of_nonneg_left hnn (mul_pos hr0 hqs1_pos)
          (mul_le_mul_of_nonneg_left h12 hr0.le)
      · rcases le_or_gt p r with hpr | hrp
        · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Ioc 0 q) :
              survival (twoPieceMeasure α w q r qs) p =
                q * gammaAlpha α (gammaAlphaInv α (qs / q) * ((p - w) / (r - w))) := by
            rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 (hq_min qs hqs).1
              (hq_min qs hqs).2 (by rwa [min_eq_left hwr.le]) (by rwa [max_eq_right hwr.le]),
              min_eq_left hwr.le, max_eq_right hwr.le, max_eq_left hqs.2, min_eq_right hqs.2,
              condSurvivalH_of_gt hwp hqs.1]
          rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2]
          have hs0 : 0 ≤ (p - w) / (r - w) := div_nonneg (sub_pos.2 hwp).le (sub_pos.2 hwr).le
          have hs1 : (p - w) / (r - w) ≤ 1 :=
            (div_le_one (sub_pos.2 hwr)).2 (sub_le_sub_right hpr w)
          have hu₂ : 0 ≤ gammaAlphaInv α (qs₂ / q) :=
            gammaAlphaInv_nonneg hα1 (div_pos hqs2_pos hq0) ((div_le_one hq0).2 hqs2.2)
          have hu₁ : 0 ≤ gammaAlphaInv α (qs₁ / q) :=
            gammaAlphaInv_nonneg hα1 (div_pos hqs1_pos hq0) ((div_le_one hq0).2 hqs1.2)
          have hu21 : gammaAlphaInv α (qs₂ / q) ≤ gammaAlphaInv α (qs₁ / q) :=
            (gammaAlphaInv_le_iff α (div_pos hqs2_pos hq0) (div_pos hqs1_pos hq0)).2
              (div_le_div_of_nonneg_right h12 hq0.le)
          have hmono := monotoneOn_gammaAlpha_mul_div_gammaAlpha hα1 hs0 hs1 hu₂ hu₁ hu21
          dsimp only at hmono
          rw [gammaAlpha_gammaAlphaInv (div_pos hqs2_pos hq0),
            gammaAlpha_gammaAlphaInv (div_pos hqs1_pos hq0)] at hmono
          simp_rw [mul_comm ((p - w) / (r - w))] at hmono
          have hmul := mul_le_mul_of_nonneg_left hmono (div_nonneg hp hr0.le)
          have hL : (p / r) * (gammaAlpha α (gammaAlphaInv α (qs₂ / q) * ((p - w) / (r - w))) /
              (qs₂ / q)) = p * (q * gammaAlpha α (gammaAlphaInv α (qs₂ / q) *
              ((p - w) / (r - w)))) / (r * qs₂) := by field_simp [hr0.ne', hqs2_pos.ne', hq0.ne']
          have hR : (p / r) * (gammaAlpha α (gammaAlphaInv α (qs₁ / q) * ((p - w) / (r - w))) /
              (qs₁ / q)) = p * (q * gammaAlpha α (gammaAlphaInv α (qs₁ / q) *
              ((p - w) / (r - w)))) / (r * qs₁) := by field_simp [hr0.ne', hqs1_pos.ne', hq0.ne']
          rwa [hL, hR] at hmul
        · have hsurv (qs : ℝ) (hqs : qs ∈ Set.Ioc 0 q) :
              survival (twoPieceMeasure α w q r qs) p = 0 :=
            survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 (hq_min qs hqs).1
              (hq_min qs hqs).2 (by rwa [max_eq_right hwr.le])
          rw [hsurv qs₁ hqs1, hsurv qs₂ hqs2]; simp
  have hint (qs : ℝ) (hqs : qs ∈ Set.Ioc 0 q) :
      Integrable (fun p ↦ p * survival (twoPieceMeasure α w q r qs) p / (r * qs)) Ψ :=
    integrable_mul_survival_div_of_support hΨ (isProbabilityMeasure_twoPieceMeasure α w q r qs)
      hr0.le fun _ hp ↦ survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2
        (hq_min qs hqs).1 (hq_min qs hqs).2 (by rwa [max_eq_right hwr.le])
  rw [expectedRevenue_def, expectedRevenue_def, ← integral_div, ← integral_div]
  refine integral_mono_ae (hint qs₂ hqs2) (hint qs₁ hqs1) ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
  exact hpt p hp

/-- Antitonicity of the competitive ratio in $q^*$ on $\{q^* : (r, q^*) \in
\mathcal{B}_\alpha(w, q)\}$ (`lem:decreasingqs`). -/
theorem competitiveRatio_twoPieceMeasure_antitoneOn_q {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun qs ↦ competitiveRatio Ψ (twoPieceMeasure α w q r qs))
      {qs | (r, qs) ∈ feasibleReservePairSet α w q} := by
  intro qs₁ hqs1 qs₂ hqs2 h12
  dsimp only
  obtain ⟨hr1, hqs1_ioc, heq1, hord1, _, hopt1, hsurv1⟩ :=
    (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs₁)).1 hqs1
  obtain ⟨_, hqs2_ioc, heq2, hord2, _, hopt2, hsurv2⟩ :=
    (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs₂)).1 hqs2
  dsimp only at hr1 hqs1_ioc heq1 hord1 hopt1 hsurv1 hqs2_ioc heq2 hord2 hopt2 hsurv2
  have hcr (qs : ℝ) (hopt : IsOptimalReserve (twoPieceMeasure α w q r qs) r)
      (hsurv : survival (twoPieceMeasure α w q r qs) r = qs) :
      competitiveRatio Ψ (twoPieceMeasure α w q r qs) =
        expectedRevenue Ψ (twoPieceMeasure α w q r qs) / (r * qs) := by
    rw [competitiveRatio_def, ← hopt.2, hsurv]
  rw [hcr qs₁ hopt1 hsurv1, hcr qs₂ hopt2 hsurv2]
  rcases lt_trichotomy r w with hrw | rfl | hwr
  · have hq1_le : q ≤ qs₁ := hord1.elim (fun h ↦ absurd h.1 hrw.not_ge) (fun h ↦ h.2)
    have hq2_le : q ≤ qs₂ := hq1_le.trans h12
    exact expectedRevenue_div_twoPieceMeasure_antitoneOn_lt hΨ hα1 hr1 hrw hq0 hq1
      ⟨hq1_le, hqs1_ioc.2⟩ ⟨hq2_le, hqs2_ioc.2⟩ h12
  · rw [heq1 rfl, heq2 rfl]
  · have hqs2_le : qs₂ ≤ q := hord2.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hwr.not_ge)
    exact expectedRevenue_div_twoPieceMeasure_antitoneOn_gt hΨ hα1 hw hwr hq0 hq1
      ⟨hqs1_ioc.1, h12.trans hqs2_le⟩ ⟨hqs2_ioc.1, hqs2_le⟩ h12

private lemma condSurvivalH_zero_one_lt {α w r q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w < r) (hq0 : 0 < q) (hq1 : q < 1) :
    condSurvivalH α r 0 1 w q < q := by
  rw [condSurvivalH_zero_one_eq hq0 (hw.trans hwr).le]
  conv_rhs => rw [← gammaAlpha_gammaAlphaInv (α := α) hq0]
  exact gammaAlpha_strictAntiOn hα1
    (gammaAlphaInv_nonneg hα1 hq0 hq1.le)
    (mul_nonneg (gammaAlphaInv_nonneg hα1 hq0 hq1.le) (div_nonneg (hw.trans hwr).le hw.le))
    (lt_mul_of_one_lt_right (gammaAlphaInv_pos (α := α) hq0 hq1) ((one_lt_div hw).2 hwr))

private lemma mul_sub_div_gammaAlphaInv_le {α w q r qs : ℝ} (hα1 : α ≤ 1) (hwr : w < r)
    (hq0 : 0 < q) (hqs0 : 0 < qs) (hqs_lt : qs < q)
    (hden : 0 < α + w / (r - w))
    (hqs_lb : q * gammaAlpha α (1 / (α + w / (r - w))) ≤ qs) :
    α * (r - w) + w ≤ (r - w) / gammaAlphaInv α (qs / q) := by
  have hrw : 0 < r - w := sub_pos.2 hwr
  have hqdiv0 : 0 < qs / q := div_pos hqs0 hq0
  have hinv : 0 < gammaAlphaInv α (qs / q) :=
    gammaAlphaInv_pos hqdiv0 ((div_lt_one hq0).2 hqs_lt)
  have hinv_le : gammaAlphaInv α (qs / q) ≤ 1 / (α + w / (r - w)) :=
    (gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hden.le) hqdiv0).1
      ((le_div_iff₀' hq0).2 hqs_lb)
  have hmul : α + w / (r - w) ≤ 1 / gammaAlphaInv α (qs / q) :=
    (le_div_iff₀ hinv).2 ((mul_comm _ _).trans_le ((le_div_iff₀ hden).1 hinv_le))
  have hmul' := mul_le_mul_of_nonneg_right hmul hrw.le
  have heq_l : (α + w / (r - w)) * (r - w) = α * (r - w) + w := by field_simp [hrw.ne']
  have heq_r : 1 / gammaAlphaInv α (qs / q) * (r - w) =
      (r - w) / gammaAlphaInv α (qs / q) := by ring
  linarith

private lemma rUpper_bound_of_bh {α w q r qs : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hwr : w < r) (hq0 : 0 < q) (hq1 : q < 1) (hqs0 : 0 < qs)
    (h1 : qs ≤ condSurvivalH α r 0 1 w q)
    (h2 : q * gammaAlpha α (1 / (α + w / (r - w))) ≤ qs) :
    (r : WithTop ℝ) ≤ rUpper α w q := by
  have hqs_lt : qs < q := h1.trans_lt (condSurvivalH_zero_one_lt hα1 hw hwr hq0 hq1)
  have hqdiv0 : 0 < qs / q := div_pos hqs0 hq0
  have hqdiv1 : qs / q < 1 := (div_lt_one hq0).2 hqs_lt
  have hinv_q : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hinv_ratio : 0 < gammaAlphaInv α (qs / q) := gammaAlphaInv_pos hqdiv0 hqdiv1
  have hden_pos : 0 < α + w / (r - w) := by positivity [sub_pos.2 hwr]
  have hb1 : gammaAlphaInv α q * (r / w) ≤ gammaAlphaInv α qs := by
    rw [condSurvivalH_zero_one_eq hq0 (hw.trans hwr).le] at h1
    exact (le_gammaAlpha_gammaAlphaInv_iff hα1
      (mul_nonneg hinv_q.le (div_nonneg (hw.trans hwr).le hw.le)) hqs0).1 h1
  rw [show qs = q * (qs / q) by field_simp [hq0.ne'],
    gammaAlphaInv_mul hα1 hq0 hqdiv0] at hb1
  have hb2' : α * (r - w) + w ≤ (r - w) / gammaAlphaInv α (qs / q) :=
    mul_sub_div_gammaAlphaInv_le hα1 hwr hq0 hqs0 hqs_lt hden_pos h2
  have hcomb : gammaAlphaInv α q * (r - w) ≤
      gammaAlphaInv α (qs / q) * (1 + (1 - α) * gammaAlphaInv α q) * w := by
    have heq1 : gammaAlphaInv α q * (r - w) =
        w * (gammaAlphaInv α q * (r / w) - gammaAlphaInv α q) := by field_simp [hw.ne']
    have heq2 : gammaAlphaInv α (qs / q) * (1 + (1 - α) * gammaAlphaInv α q) * w =
        w * (gammaAlphaInv α (qs / q) +
          (1 - α) * gammaAlphaInv α q * gammaAlphaInv α (qs / q)) := by ring
    rw [heq1, heq2]; exact mul_le_mul_of_nonneg_left (by linarith) hw.le
  have hcomb2 : gammaAlphaInv α q * (α * (r - w) + w) ≤
      (1 + (1 - α) * gammaAlphaInv α q) * w := by
    have hmul := mul_le_mul_of_nonneg_left hb2' hinv_q.le
    have hcomb' : gammaAlphaInv α q * (r - w) ≤
        ((1 + (1 - α) * gammaAlphaInv α q) * w) * gammaAlphaInv α (qs / q) :=
      hcomb.trans_eq (by ring)
    have hdiv := (div_le_iff₀ hinv_ratio).2 hcomb'
    have heq : gammaAlphaInv α q * ((r - w) / gammaAlphaInv α (qs / q)) =
        (gammaAlphaInv α q * (r - w)) / gammaAlphaInv α (qs / q) := by ring
    linarith
  exact (coe_le_rUpper_iff hα0 hw hq0 hq1).2 (by linarith)

private lemma exists_lt_mul_gammaAlpha_sub {α β w₀ a v₀ : ℝ} (hα1 : α ≤ 1) (hβ : 0 < β)
    (hw₀ : w₀ ≤ a) (hav : a < v₀) (hneg : 1 < (1 - α) * β * w₀ + α * β * v₀) :
    ∃ t ∈ Set.Ioo a v₀,
      v₀ * gammaAlpha α (β * (v₀ - w₀)) < t * gammaAlpha α (β * (t - w₀)) := by
  have hd := hasDerivAt_mul_gammaAlpha_sub (w := w₀) (v := v₀) hα1 hβ fun h ↦ by
    have : 0 < 1 / ((1 - α) * β) := one_div_pos.2 (mul_pos (sub_pos.2 h) hβ)
    linarith
  have harg_nn : 0 ≤ β * (v₀ - w₀) := mul_nonneg hβ.le (sub_nonneg.2 (hw₀.trans hav.le))
  have hfac_pos : 0 < (if α < 1 then (1 + (1 - α) * (β * (v₀ - w₀))) ^ (-(1 / (1 - α)) - 1)
      else Real.exp (-(β * (v₀ - w₀)))) := by
    split_ifs with h
    · exact Real.rpow_pos_of_pos (by linarith [mul_nonneg (sub_nonneg.2 hα1) harg_nn]) _
    · exact Real.exp_pos _
  have hderiv_neg : (1 - (1 - α) * β * w₀ - α * β * v₀) * (if α < 1 then
      (1 + (1 - α) * (β * (v₀ - w₀))) ^ (-(1 / (1 - α)) - 1)
      else Real.exp (-(β * (v₀ - w₀)))) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hfac_pos
  exact exists_lt_of_hasDerivAt_neg hav hd hderiv_neg

private lemma gammaAlpha_one_div_le_of_rev_le {α r qs : ℝ} {μ : Measure ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hr0 : 0 < r) (hqs0 : 0 < qs) (hqs1 : qs ≤ 1)
    (hrev_le : ∀ v ≥ 0, v * survival μ v ≤ r * qs)
    (hsurv_Ioo : ∀ t ∈ Set.Ioo 0 r,
      survival μ t = gammaAlpha α (gammaAlphaInv α qs / r * t))
    (hα : 0 < α) :
    gammaAlpha α (1 / α) ≤ qs := by
  rcases eq_or_lt_of_le hqs1 with rfl | hqs_lt
  · exact gammaAlpha_le_one hα1 (one_div_nonneg.2 hα0)
  · have hinv : 0 < gammaAlphaInv α qs := gammaAlphaInv_pos hqs0 hqs_lt
    have hcond : α * gammaAlphaInv α qs ≤ 1 := by
      by_contra! hgt
      have hneg : 1 < (1 - α) * (gammaAlphaInv α qs / r) * 0 +
          α * (gammaAlphaInv α qs / r) * r := by
        rw [mul_zero, zero_add, show α * (gammaAlphaInv α qs / r) * r =
          α * gammaAlphaInv α qs by field_simp [hr0.ne']]; exact hgt
      obtain ⟨t, ht, hgt_t⟩ :=
        exists_lt_mul_gammaAlpha_sub hα1 (div_pos hinv hr0) le_rfl hr0 hneg
      simp_rw [sub_zero] at hgt_t
      rw [div_mul_cancel₀ _ hr0.ne', gammaAlpha_gammaAlphaInv hqs0] at hgt_t
      have hrev_t := hrev_le t ht.1.le
      rw [hsurv_Ioo t ht] at hrev_t
      linarith
    exact (gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hα0) hqs0).2
      ((le_div_iff₀' hα).2 hcond)

private lemma mul_condSurvivalH_zero_one_le {α u p v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu : 0 < u) (hp0 : 0 < p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hα_cond : p < 1 → α * gammaAlphaInv α p ≤ 1) :
    v * condSurvivalH α v 0 1 u p ≤ u * p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · rw [condSurvivalH_right_one, mul_one, mul_one]; exact hvu
  · have hinv : 0 < gammaAlphaInv α p := gammaAlphaInv_pos hp0 hp_lt
    have hcond : α * u ≤ (u - 0) / gammaAlphaInv α (p / 1) - (1 - α) * 0 := by
      rw [sub_zero, div_one, mul_zero, sub_zero, le_div_iff₀ hinv]
      calc
        α * u * gammaAlphaInv α p = (α * gammaAlphaInv α p) * u := by ring
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right (hα_cond hp_lt) hu.le
        _ = u := one_mul u
    have hmono := monotoneOn_mul_condSurvivalH hα0 hα1 hu zero_lt_one hp0 hp_lt hcond
    have hres := hmono ⟨hv0, hvu⟩ ⟨hu.le, le_rfl⟩ hvu
    dsimp only at hres
    rwa [condSurvivalH_right hu zero_lt_one hp0] at hres

/-- Characterization of feasible pairs $\mathcal{B}_\alpha(w, q)$ (`lem:opt_feas`). -/
theorem mem_feasibleReservePairSet_iff {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ × ℝ) :
    p ∈ feasibleReservePairSet α w q ↔
      (p.1 < w ∧ 0 < p.1 ∧ p.2 ≤ 1 ∧ condSurvivalH α p.1 0 1 w q ≤ p.2 ∧
        (0 < α → gammaAlpha α (1 / α) ≤ p.2) ∧ q / gammaAlpha α (w / p.1 - 1) ≤ p.2) ∨
      (p.1 = w ∧ p.2 = q ∧ (w : WithTop ℝ) ≤ rUpper α w q) ∨
      (w < p.1 ∧ p.2 ≤ condSurvivalH α p.1 0 1 w q ∧
        q * gammaAlpha α (1 / (α + w / (p.1 - w))) ≤ p.2) := by
  rcases p with ⟨r, qs⟩; dsimp only
  constructor
  · intro hmem
    obtain ⟨hr0, ⟨hqs0, hqs1⟩, heq, hord, hG, hopt, hsurv⟩ :=
      (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs)).1 hmem
    dsimp only at hr0 hqs0 hqs1 heq hord hG hopt hsurv
    have hw0 : 0 ≤ min w r := le_min hw.le hr0.le
    have hw2 : 0 < max w r := lt_max_of_lt_left hw
    have hq0m : 0 < min q qs := lt_min hq0 hqs0
    have hq1m : max q qs ≤ 1 := max_le hq1.le hqs1
    have hrev_le : ∀ v ≥ 0, v * survival (twoPieceMeasure α w q r qs) v ≤ r * qs := fun v hv ↦
      calc
        v * survival (twoPieceMeasure α w q r qs) v ≤ oracleOpt (twoPieceMeasure α w q r qs) :=
          mul_survival_le_oracleOpt hG.1.1 hG.1.2.1 hv
        _ = r * survival (twoPieceMeasure α w q r qs) r := hopt.2.symm
        _ = r * qs := by rw [hsurv]
    rcases lt_trichotomy r w with hrw | hrw_eq | hwr
    · have hqle : q ≤ qs := hord.elim (fun h ↦ absurd h.1 hrw.not_ge) (fun h ↦ h.2)
      refine Or.inl ⟨hrw, hr0, hqs1, ?_, ?_, ?_⟩
      · have hcond := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
          (fun h ↦ (heq h.symm).symm) hord).1
            ⟨hG, alphaRegularDistSet_change_point hG (by rw [hsurv]; rfl)⟩
        rwa [min_eq_right hrw.le, max_eq_left hrw.le, min_eq_left hqle, max_eq_right hqle] at hcond
      · refine gammaAlpha_one_div_le_of_rev_le hα0 hα1 hr0 hqs0 hqs1 hrev_le fun t ht ↦ ?_
        rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m ht.1
          (by rw [min_eq_right hrw.le]; exact ht.2.le), min_eq_right hrw.le,
          max_eq_right hqle, condSurvivalH_zero_one_eq hqs0 ht.1.le]
        congr 1; ring
      · have hq_lt : q < qs := by
          refine lt_of_le_of_ne hqle fun he ↦ ?_
          have hsw : survival (twoPieceMeasure α w q r qs) w = q :=
            survival_twoPieceMeasure_left hα1 hw0 hw2 hq0m hq1m (fun h ↦ absurd h hw.ne')
              (fun h ↦ (heq h.symm).symm) hord
          have := hrev_le w hw.le; rw [hsw] at this; nlinarith
        have hinv : 0 < gammaAlphaInv α (q / qs) :=
          gammaAlphaInv_pos (div_pos hq0 hqs0) ((div_lt_one hqs0).2 hq_lt)
        set β : ℝ := gammaAlphaInv α (q / qs) / (w - r)
        have hβ : 0 < β := div_pos hinv (sub_pos.2 hrw)
        have hcond : w / r - 1 ≤ gammaAlphaInv α (q / qs) := by
          by_contra! hlt
          have hd := hasDerivAt_mul_gammaAlpha_sub (w := r) (v := r) hα1 hβ fun h ↦ by
            have : 0 < 1 / ((1 - α) * β) := one_div_pos.2 (mul_pos (sub_pos.2 h) hβ); linarith
          have hfac_pos : 0 < (if α < 1 then (1 + (1 - α) * (β * (r - r))) ^ (-(1 / (1 - α)) - 1)
              else Real.exp (-(β * (r - r)))) := by split_ifs <;> simp
          have hderiv_pos : 0 < (1 - (1 - α) * β * r - α * β * r) * (if α < 1 then
              (1 + (1 - α) * (β * (r - r))) ^ (-(1 / (1 - α)) - 1)
              else Real.exp (-(β * (r - r)))) := by
            refine mul_pos ?_ hfac_pos
            have hmul : β * r < 1 := by
              rw [div_mul_eq_mul_div, div_lt_one (sub_pos.2 hrw)]
              rw [show w / r - 1 = (w - r) / r by field_simp [hr0.ne']] at hlt
              exact (lt_div_iff₀ hr0).1 hlt
            linarith
          obtain ⟨t, ht, hgt_t⟩ := exists_lt_of_hasDerivAt_pos hrw hd hderiv_pos
          have hsurv_t : survival (twoPieceMeasure α w q r qs) t =
              qs * gammaAlpha α (β * (t - r)) := by
            rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
              (by rw [min_eq_right hrw.le]; exact ht.1)
              (by rw [max_eq_left hrw.le]; exact ht.2.le), min_eq_right hrw.le,
              max_eq_left hrw.le, max_eq_right hqle, min_eq_left hqle,
              condSurvivalH_of_gt ht.1 hq0]
            congr 2; dsimp [β]; ring
          rw [sub_self, mul_zero, gammaAlpha_zero, mul_one] at hgt_t
          have hmul := mul_lt_mul_of_pos_left hgt_t hqs0
          have heq_t : qs * (t * gammaAlpha α (β * (t - r))) =
              t * survival (twoPieceMeasure α w q r qs) t := by rw [hsurv_t]; ring
          linarith [hrev_le t (hr0.trans ht.1).le, heq_t]
        have hg := (le_gammaAlpha_gammaAlphaInv_iff hα1
          (sub_nonneg.2 ((one_le_div hr0).2 hrw.le)) (div_pos hq0 hqs0)).2 hcond
        have hg_pos : 0 < gammaAlpha α (w / r - 1) :=
          gammaAlpha_pos hα1 (sub_nonneg.2 ((one_le_div hr0).2 hrw.le))
        exact (div_le_iff₀ hg_pos).2 (by linarith [(div_le_iff₀ hqs0).1 hg])
    · refine Or.inr (Or.inl ⟨hrw_eq, heq hrw_eq,
        (coe_w_le_rUpper_iff hα0 hα1 hw hq0 hq1).2 fun hα ↦ ?_⟩)
      have hqs_eq : qs = q := heq hrw_eq
      subst r; subst qs
      refine gammaAlpha_one_div_le_of_rev_le hα0 hα1 hw hq0 hq1.le hrev_le (fun t ht ↦ ?_) hα
      rw [survival_twoPieceMeasure_of_Ioc_left hα1 (by rw [min_self]; exact hw.le)
        (by rwa [max_self]) (by rwa [min_self]) (by rw [max_self]; exact hq1.le) ht.1
        (by rw [min_self]; exact ht.2.le), min_self, max_self,
        condSurvivalH_zero_one_eq hq0 ht.1.le]
      congr 1; ring
    · have hqle : qs ≤ q := hord.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hwr.not_ge)
      have hqs_ub : qs ≤ condSurvivalH α r 0 1 w q := by
        have hcond := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
          (fun h ↦ (heq h.symm).symm) hord).1
            ⟨hG, alphaRegularDistSet_change_point hG (by rw [hsurv]; rfl)⟩
        rw [min_eq_left hwr.le, max_eq_right hwr.le, min_eq_right hqle, max_eq_left hqle] at hcond
        exact (condSurvivalH_zero_one_symm_iff hα1 hw hwr hq0 hq1.le hqs0 hqs1).1 hcond
      refine Or.inr (Or.inr ⟨hwr, hqs_ub, ?_⟩)
      have hqs_lt : qs < q := hqs_ub.trans_lt (condSurvivalH_zero_one_lt hα1 hw hwr hq0 hq1)
      have hinv : 0 < gammaAlphaInv α (qs / q) :=
        gammaAlphaInv_pos (div_pos hqs0 hq0) ((div_lt_one hq0).2 hqs_lt)
      have hrw0 : 0 < r - w := sub_pos.2 hwr
      have hden : 0 < α + w / (r - w) := by positivity
      set β : ℝ := gammaAlphaInv α (qs / q) / (r - w)
      have hcond : gammaAlphaInv α (qs / q) ≤ 1 / (α + w / (r - w)) := by
        by_contra! hgt
        have hneg : 1 < (1 - α) * β * w + α * β * r := by
          have h1 : 1 < gammaAlphaInv α (qs / q) * (α + w / (r - w)) := (div_lt_iff₀ hden).1 hgt
          have h2 : (1 - α) * β * w + α * β * r =
              gammaAlphaInv α (qs / q) * (α + w / (r - w)) := by
            dsimp [β]; field_simp [hrw0.ne']; ring
          linarith
        obtain ⟨t, ht, hgt_t⟩ :=
          exists_lt_mul_gammaAlpha_sub hα1 (div_pos hinv hrw0) le_rfl hwr hneg
        have hsurv_t : survival (twoPieceMeasure α w q r qs) t =
            q * gammaAlpha α (β * (t - w)) := by
          rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
            (by rw [min_eq_left hwr.le]; exact ht.1)
            (by rw [max_eq_right hwr.le]; exact ht.2.le), min_eq_left hwr.le,
            max_eq_right hwr.le, max_eq_left hqle, min_eq_right hqle,
            condSurvivalH_of_gt ht.1 hqs0]
          congr 2; dsimp [β]; ring
        have hsurv_r : q * (r * gammaAlpha α (β * (r - w))) = r * qs := by
          dsimp [β]
          rw [div_mul_cancel₀ _ hrw0.ne', gammaAlpha_gammaAlphaInv (div_pos hqs0 hq0)]
          field_simp [hq0.ne']
        have hmul := mul_lt_mul_of_pos_left hgt_t hq0
        have heq_t : q * (t * gammaAlpha α (β * (t - w))) =
            t * survival (twoPieceMeasure α w q r qs) t := by rw [hsurv_t]; ring
        linarith [hrev_le t (hw.trans ht.1).le, hsurv_r, hmul, heq_t]
      have hg := (gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hden.le)
        (div_pos hqs0 hq0)).2 hcond
      exact (le_div_iff₀' hq0).1 hg
  · rintro (⟨hrw, hr0, hqs1, hcond, hα_lb, hrev_lb⟩ | ⟨hr_eq, hqs_eq, hw_ub⟩ |
      ⟨hwr, hqs_ub, hqs_lb⟩)
    · have hqs0 : 0 < qs :=
        (condSurvivalH_pos hα1 hw zero_lt_one hq0 hq1.le).trans_le hcond
      have hqle : q ≤ qs :=
        ((condSurvivalH_right hw zero_lt_one hq0).symm.trans_le
          (condSurvivalH_antitoneOn hα1 hw zero_lt_one hq1.le hr0.le hw.le hrw.le)).trans hcond
      have hw0 : 0 ≤ min w r := le_min hw.le hr0.le
      have hw2 : 0 < max w r := lt_max_of_lt_left hw
      have hq0m : 0 < min q qs := lt_min hq0 hqs0
      have hq1m : max q qs ≤ 1 := max_le hq1.le hqs1
      have hG_mem := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
        (fun h ↦ absurd h hrw.ne') (Or.inr ⟨hrw.le, hqle⟩)).2 (by
        rwa [min_eq_right hrw.le, max_eq_left hrw.le, min_eq_left hqle, max_eq_right hqle])
      have hG_surv : survival (twoPieceMeasure α w q r qs) r = qs :=
        survival_twoPieceMeasure_right hα1 hw0 hw2 hq0m hq1m (fun h ↦ absurd h hr0.ne')
          (fun h ↦ absurd h hrw.ne') (Or.inr ⟨hrw.le, hqle⟩)
      refine (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs)).2
        ⟨hr0, ⟨hqs0, hqs1⟩, fun h ↦ absurd h hrw.ne, Or.inr ⟨hrw.le, hqle⟩, hG_mem.1, ?_, hG_surv⟩
      refine isOptimalReserve_of_forall_le hG_mem.1.1.1 hG_mem.1.1.2.1 hr0.le fun v hv ↦ ?_
      rw [hG_surv]
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · rw [zero_mul]; exact mul_nonneg hr0.le hqs0.le
      · rcases le_or_gt v r with hvr | hrv
        · rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m hv_pos
            (by rwa [min_eq_right hrw.le]), min_eq_right hrw.le, max_eq_right hqle]
          refine mul_condSurvivalH_zero_one_le hα0 hα1 hr0 hqs0 hqs1 hv hvr fun _ ↦ ?_
          rcases eq_or_lt_of_le hα0 with rfl | hα
          · rw [zero_mul]; exact zero_le_one
          · exact (le_div_iff₀' hα).1
              ((gammaAlpha_gammaAlphaInv_le_iff hα1 (one_div_nonneg.2 hα0) hqs0).1 (hα_lb hα))
        · rcases le_or_gt v w with hvw | hwv
          · rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
              (by rwa [min_eq_right hrw.le]) (by rwa [max_eq_left hrw.le]),
              min_eq_right hrw.le, max_eq_left hrw.le, max_eq_right hqle, min_eq_left hqle]
            have harg_pos : 0 < w / r - 1 := sub_pos.2 ((one_lt_div hr0).2 hrw)
            have hg_pos : 0 < gammaAlpha α (w / r - 1) := gammaAlpha_pos hα1 harg_pos.le
            have hg_lt : gammaAlpha α (w / r - 1) < 1 := by
              conv_rhs => rw [← gammaAlpha_zero α]
              exact gammaAlpha_strictAntiOn hα1 le_rfl harg_pos.le harg_pos
            have hq_lt : q < qs := ((lt_div_iff₀ hg_pos).2 (by nlinarith)).trans_le hrev_lb
            have hqdiv0 : 0 < q / qs := div_pos hq0 hqs0
            have hinv := gammaAlphaInv_pos (α := α) hqdiv0 ((div_lt_one hqs0).2 hq_lt)
            have hg_le : q / qs ≤ gammaAlpha α (w / r - 1) :=
              (div_le_iff₀ hqs0).2 (by linarith [(div_le_iff₀ hg_pos).1 hrev_lb])
            have hinv_ge := (le_gammaAlpha_gammaAlphaInv_iff hα1 harg_pos.le hqdiv0).1 hg_le
            rw [show w / r - 1 = (w - r) / r by field_simp [hr0.ne'], div_le_iff₀ hr0] at hinv_ge
            have hcond_anti : (w - r) / gammaAlphaInv α (q / qs) - (1 - α) * r ≤ α * r := by
              rw [sub_le_iff_le_add, show α * r + (1 - α) * r = r by ring, div_le_iff₀ hinv]
              linarith [hinv_ge]
            have hres := antitoneOn_mul_condSurvivalH hα0 hα1 hrw hqs0 hq0 hq_lt le_rfl hcond_anti
              le_rfl hrv.le hrv.le
            dsimp only at hres; rwa [condSurvivalH_self] at hres
          · rw [survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 hq0m hq1m
              (by rwa [max_eq_left hrw.le]), mul_zero]
            exact mul_nonneg hr0.le hqs0.le
    · subst r; subst qs
      have hw0 : 0 ≤ min w w := (min_self w).symm ▸ hw.le
      have hw2 : 0 < max w w := (max_self w).symm ▸ hw
      have hq0m : 0 < min q q := (min_self q).symm ▸ hq0
      have hq1m : max q q ≤ 1 := (max_self q).symm ▸ hq1.le
      have hG_mem := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
        (fun _ ↦ rfl) (Or.inl ⟨le_rfl, le_rfl⟩)).2 (by
          rw [min_self, min_self, max_self, max_self, condSurvivalH_right hw zero_lt_one hq0])
      have hG_surv : survival (twoPieceMeasure α w q w q) w = q :=
        survival_twoPieceMeasure_right hα1 hw0 hw2 hq0m hq1m (fun h ↦ absurd h hw.ne')
          (fun _ ↦ rfl) (Or.inl ⟨le_rfl, le_rfl⟩)
      refine (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (w, q)).2
        ⟨hw, ⟨hq0, hq1.le⟩, fun _ ↦ rfl, Or.inl ⟨le_rfl, le_rfl⟩, hG_mem.1, ?_, hG_surv⟩
      refine isOptimalReserve_of_forall_le hG_mem.1.1.1 hG_mem.1.1.2.1 hw.le fun v hv ↦ ?_
      rw [hG_surv]
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · rw [zero_mul]; exact mul_nonneg hw.le hq0.le
      · rcases le_or_gt v w with hvw | hwv
        · rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m hv_pos
            (by rwa [min_self]), min_self, max_self]
          refine mul_condSurvivalH_zero_one_le hα0 hα1 hw hq0 hq1.le hv hvw fun _ ↦ ?_
          have hup := (coe_le_rUpper_iff hα0 hw hq0 hq1).1 hw_ub
          exact le_of_mul_le_mul_right (by linarith) hw
        · rw [survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 hq0m hq1m
            (by rwa [max_self]), mul_zero]
          exact mul_nonneg hw.le hq0.le
    · have hr0 : 0 < r := hw.trans hwr
      have hden : 0 < α + w / (r - w) := by positivity [sub_pos.2 hwr]
      have hqs0 : 0 < qs :=
        (mul_pos hq0 (gammaAlpha_pos hα1 (one_div_nonneg.2 hden.le))).trans_le hqs_lb
      have hqs_lt : qs < q := hqs_ub.trans_lt (condSurvivalH_zero_one_lt hα1 hw hwr hq0 hq1)
      have hqs1 : qs ≤ 1 := hqs_lt.le.trans hq1.le
      have hw0 : 0 ≤ min w r := le_min hw.le hr0.le
      have hw2 : 0 < max w r := lt_max_of_lt_left hw
      have hq0m : 0 < min q qs := lt_min hq0 hqs0
      have hq1m : max q qs ≤ 1 := max_le hq1.le hqs1
      have hG_mem := (twoPieceMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 hq0m hq1m
        (fun h ↦ absurd h hwr.ne) (Or.inl ⟨hwr.le, hqs_lt.le⟩)).2 (by
          rw [min_eq_left hwr.le, max_eq_right hwr.le, min_eq_right hqs_lt.le,
            max_eq_left hqs_lt.le]
          exact (condSurvivalH_zero_one_symm_iff hα1 hw hwr hq0 hq1.le hqs0 hqs1).2 hqs_ub)
      have hG_surv : survival (twoPieceMeasure α w q r qs) r = qs :=
        survival_twoPieceMeasure_right hα1 hw0 hw2 hq0m hq1m (fun h ↦ absurd h hr0.ne')
          (fun h ↦ absurd h hwr.ne) (Or.inl ⟨hwr.le, hqs_lt.le⟩)
      have hru : (r : WithTop ℝ) ≤ rUpper α w q :=
        rUpper_bound_of_bh hα0 hα1 hw hwr hq0 hq1 hqs0 hqs_ub hqs_lb
      have hcond_wr : α * r ≤ (r - w) / gammaAlphaInv α (qs / q) - (1 - α) * w := by
        linarith [mul_sub_div_gammaAlphaInv_le hα1 hwr hq0 hqs0 hqs_lt hden hqs_lb]
      have hmono_wr := monotoneOn_mul_condSurvivalH hα0 hα1 hwr hq0 hqs0 hqs_lt hcond_wr
      have hwq_le : w * q ≤ r * qs := by
        have hres := hmono_wr ⟨le_rfl, hwr.le⟩ ⟨hwr.le, le_rfl⟩ hwr.le
        dsimp only at hres; rwa [condSurvivalH_self, condSurvivalH_right hwr hq0 hqs0] at hres
      refine (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs)).2
        ⟨hr0, ⟨hqs0, hqs1⟩, fun h ↦ absurd h hwr.ne', Or.inl ⟨hwr.le, hqs_lt.le⟩, hG_mem.1, ?_,
          hG_surv⟩
      refine isOptimalReserve_of_forall_le hG_mem.1.1.1 hG_mem.1.1.2.1 hr0.le fun v hv ↦ ?_
      rw [hG_surv]
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · rw [zero_mul]; exact mul_nonneg hr0.le hqs0.le
      · rcases le_or_gt v w with hvw | hwv
        · rw [survival_twoPieceMeasure_of_Ioc_left hα1 hw0 hw2 hq0m hq1m hv_pos
            (by rwa [min_eq_left hwr.le]), min_eq_left hwr.le, max_eq_left hqs_lt.le]
          refine (mul_condSurvivalH_zero_one_le hα0 hα1 hw hq0 hq1.le hv hvw fun _ ↦ ?_).trans
            hwq_le
          have hup := (coe_le_rUpper_iff hα0 hw hq0 hq1).1 hru
          have hle_wr : α * gammaAlphaInv α q * w ≤ α * gammaAlphaInv α q * r :=
            mul_le_mul_of_nonneg_left hwr.le (mul_nonneg hα0 (gammaAlphaInv_pos hq0 hq1).le)
          exact le_of_mul_le_mul_right (by linarith [hle_wr.trans hup]) hw
        · rcases le_or_gt v r with hvr | hrv
          · rw [survival_twoPieceMeasure_of_Ioc_mid hα1 hw0 hw2 hq0m hq1m
              (by rwa [min_eq_left hwr.le]) (by rwa [max_eq_right hwr.le]),
              min_eq_left hwr.le, max_eq_right hwr.le, max_eq_left hqs_lt.le,
              min_eq_right hqs_lt.le]
            have hres := hmono_wr ⟨hwv.le, hvr⟩ ⟨hwr.le, le_rfl⟩ hvr
            dsimp only at hres; rwa [condSurvivalH_right hwr hq0 hqs0] at hres
          · rw [survival_twoPieceMeasure_of_gt_right hα1 hw0 hw2 hq0m hq1m
              (by rwa [max_eq_right hwr.le]), mul_zero]
            exact mul_nonneg hr0.le hqs0.le

theorem mem_reducedParamSet_of_mem_feasibleReservePairSet {α w q r qs : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    (hmem : (r, qs) ∈ feasibleReservePairSet α w q) :
    r ∈ reducedParamSet α w q := by
  have hmem' := (mem_feasibleReservePairSet_iff hα0 hα1 hw hq0 hq1 (r, qs)).1 hmem
  dsimp only at hmem'
  rcases hmem' with ⟨hrw, hr0, hqs1, _, _, hrev_lb⟩ | ⟨hr_eq, _, hw_ub⟩ | ⟨hwr, hqs_ub, hqs_lb⟩
  · refine ⟨?_, Or.inl hrw⟩
    have harg : 0 ≤ w / r - 1 := sub_nonneg.2 ((one_le_div hr0).2 hrw.le)
    have hq_le : q ≤ gammaAlpha α (w / r - 1) :=
      (div_le_one (gammaAlpha_pos hα1 harg)).1 (hrev_lb.trans hqs1)
    have hinv_le : w / r - 1 ≤ gammaAlphaInv α q :=
      (le_gammaAlpha_gammaAlphaInv_iff hα1 harg hq0).1 hq_le
    have hden : 0 < gammaAlphaInv α q + 1 := by linarith [gammaAlphaInv_nonneg hα1 hq0 hq1.le]
    rw [rLower_def, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_right (show w / r ≤ gammaAlphaInv α q + 1 by linarith)
      hr0.le
    rwa [div_mul_cancel₀ _ hr0.ne', mul_comm] at hmul
  · subst r; exact ⟨(rLower_lt_w hw hq0 hq1).le, Or.inr hw_ub⟩
  · have hden : 0 < α + w / (r - w) := by positivity [sub_pos.2 hwr]
    have hqs0 : 0 < qs :=
      (mul_pos hq0 (gammaAlpha_pos hα1 (one_div_nonneg.2 hden.le))).trans_le hqs_lb
    exact ⟨(rLower_lt_w hw hq0 hq1).le.trans hwr.le,
      Or.inr (rUpper_bound_of_bh hα0 hα1 hw hwr hq0 hq1 hqs0 hqs_ub hqs_lb)⟩

/-! ### Fundamental Reduction (`thm:LB_1D`) and epigraph integral representations -/

theorem worstCaseRatio_alphaRegularDistSet_eq_reduced {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    worstCaseRatio Ψ (alphaRegularDistSet α w {q}) = worstCaseRatio Ψ (reducedDistSet α w q) := by
  have hne_red : (reducedDistSet α w q).Nonempty := reducedDistSet_nonempty hw hq0 hq1
  have hsub : reducedDistSet α w q ⊆ alphaRegularDistSet α w {q} :=
    reducedDistSet_subset_alphaRegularDistSet hα1 hw hq0 hq1
  refine le_antisymm (worstCaseRatio_antitone hΨ hne_red hsub) ?_
  refine (le_worstCaseRatio_iff hΨ (hne_red.mono hsub)).2 fun μ hμ ↦ ?_
  obtain ⟨r, hr_pos, hopt⟩ := exists_isOptimalReserve_of_mem_generalDistSet hμ.1
  set qs : ℝ := survival μ r
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hmem_pair : (r, qs) ∈ feasibleReservePairSet α w q :=
    ⟨hr_pos.le, ⟨survival_nonneg μ r, survival_le_one μ r⟩, μ, hμ, hopt, rfl⟩
  have hwc_le : worstCaseRatio Ψ (reducedDistSet α w q) ≤
      competitiveRatio Ψ (worstCaseDistF α r w q) :=
    worstCaseRatio_le hΨ ⟨r, mem_reducedParamSet_of_mem_feasibleReservePairSet hα0 hα1 hw hq0 hq1
      hmem_pair, rfl⟩
  obtain ⟨_, _, _, _, hG_mem, hG_opt, hG_surv⟩ :=
    (mem_feasibleReservePairSet_iff_twoPiece hα0 hα1 hw hq0 hq1 (r, qs)).1 hmem_pair
  dsimp only at hG_mem hG_opt hG_surv
  have hG_le_μ : competitiveRatio Ψ (twoPieceMeasure α w q r qs) ≤ competitiveRatio Ψ μ := by
    rw [competitiveRatio_def, competitiveRatio_def, ← hG_opt.2, hG_surv, ← hopt.2]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg hr_pos.le (survival_nonneg μ r))
    rw [expectedRevenue_def, expectedRevenue_def]
    refine integral_mono_ae (integrable_mul_survival hΨ hG_mem.1.1 hG_mem.1.2.1)
      (integrable_mul_survival hΨ hμ.1.1 hμ.1.2.1) ?_
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
    exact mul_le_mul_of_nonneg_left
      (survival_twoPieceMeasure_le_of_mem hα1 hw hq0 hq1 hμ hopt rfl hp) hp
  have hF_le_G :
      competitiveRatio Ψ (worstCaseDistF α r w q) ≤
        competitiveRatio Ψ (twoPieceMeasure α w q r qs) := by
    have hmem' := (mem_feasibleReservePairSet_iff hα0 hα1 hw hq0 hq1 (r, qs)).1 hmem_pair
    dsimp only at hmem'
    rcases hmem' with ⟨hrw, _, hqs1, _, _, hrev_lb⟩ | ⟨hr_eq, hqs_eq, _⟩ |
      ⟨hwr, hqs_ub, hqs_lb⟩
    · have hpair1 : (r, (1 : ℝ)) ∈ feasibleReservePairSet α w q :=
        (mem_feasibleReservePairSet_iff hα0 hα1 hw hq0 hq1 (r, 1)).2 <|
          Or.inl ⟨hrw, hr_pos, le_rfl, condSurvivalH_le_left hα1 hw zero_lt_one hq1.le,
            fun _ ↦ gammaAlpha_le_one hα1 (one_div_nonneg.2 hα0), hrev_lb.trans hqs1⟩
      rw [worstCaseDistF_of_lt hrw, twoPieceMeasure_symm]
      exact competitiveRatio_twoPieceMeasure_antitoneOn_q hΨ hα0 hα1 hw hq0 hq1
        hmem_pair hpair1 hqs1
    · subst r
      rw [hqs_eq, worstCaseDistF_self hw hq0, twoPieceMeasure_of_eq rfl rfl hw hq1.le]
    · set qr : ℝ := condSurvivalH α r 0 1 w q
      have hpair_qr : (r, qr) ∈ feasibleReservePairSet α w q :=
        (mem_feasibleReservePairSet_iff hα0 hα1 hw hq0 hq1 (r, qr)).2 <|
          Or.inr (Or.inr ⟨hwr, le_rfl, hqs_lb.trans hqs_ub⟩)
      rw [← twoPieceMeasure_eq_worstCaseDistF_of_lt hα1 hw hwr hq0 hq1.le]
      exact competitiveRatio_twoPieceMeasure_antitoneOn_q hΨ hα0 hα1 hw hq0 hq1
        hmem_pair hpair_qr hqs_ub
  exact hwc_le.trans (hF_le_G.trans hG_le_μ)

/-- Fundamental Reduction (`thm:LB_1D`): for any $\alpha \in [0, 1]$, $w > 0$, $q \in (0, 1)$, and
mechanism subclass $\mathcal{P}' \subseteq \mathcal{P}$,
$\mathcal{R}(\mathcal{P}', \mathcal{F}_\alpha(w, \{q\})) =
\mathcal{R}(\mathcal{P}', \mathcal{S}_{\alpha, w, q})$. -/
theorem maximinRatio_alphaRegularDistSet_eq_reduced {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) {P' : Set (Measure ℝ)} (hP' : P' ⊆ mechSet) :
    maximinRatio P' (alphaRegularDistSet α w {q}) = maximinRatio P' (reducedDistSet α w q) := by
  rw [maximinRatio_def, maximinRatio_def]
  congr 1
  exact Set.image_congr fun Ψ hΨ ↦
    worstCaseRatio_alphaRegularDistSet_eq_reduced (hP' hΨ) hα0 hα1 hw hq0 hq1

theorem competitiveRatio_worstCaseDistF_lt {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {α w q r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    (hrl : rLower α w q ≤ r) (hrw : r < w) :
    competitiveRatio Ψ (worstCaseDistF α r w q) =
      (1 / r) * (∫ u in Set.Ico 0 r, u ∂Ψ +
        ∫ u in Set.Icc r w, u * condSurvivalH α u r 1 w q ∂Ψ) := by
  have hr0 : 0 < r := (rLower_pos hα1 hw hq0 hq1.le).trans_le hrl
  have hr_red : r ∈ reducedParamSet α w q := ⟨hrl, Or.inl hrw⟩
  have hmem := worstCaseDistF_mem_alphaRegularDistSet hα1 hw hq0 hq1 hr_red
  have hint : Integrable (fun u ↦ u * survival (worstCaseDistF α r w q) u) Ψ :=
    integrable_mul_survival hΨ hmem.1.1 hmem.1.2.1
  have hopt : oracleOpt (worstCaseDistF α r w q) = r := by
    rw [oracleOpt_worstCaseDistF hα0 hα1 hw hq0 hq1 hr_red]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hrw h
  rw [competitiveRatio_def, hopt, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  have hsupp : expectedRevenue Ψ (worstCaseDistF α r w q) =
      ∫ u in Set.Icc 0 w, u * survival (worstCaseDistF α r w q) u ∂Ψ := by
    rw [expectedRevenue_def, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with u hu
    by_cases huw : u ≤ w
    · rw [Set.indicator_of_mem (⟨hu, huw⟩ : u ∈ Set.Icc 0 w)]
    · have hs0 : survival (worstCaseDistF α r w q) u = 0 :=
        survival_worstCaseDistF_of_lt_gt hα1 hr0.le hrw hq0 hq1.le (lt_of_not_ge huw)
      rw [Set.indicator_of_notMem (fun h : u ∈ Set.Icc 0 w ↦ huw h.2), hs0, mul_zero]
  have hdisj : Disjoint (Set.Ico 0 r) (Set.Icc r w) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2.1
  rw [hsupp, ← Set.Ico_union_Icc_eq_Icc hr0.le hrw.le,
    setIntegral_union hdisj measurableSet_Icc hint.integrableOn hint.integrableOn]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
    rw [survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq0 hq1.le hu.2.le, mul_one]
  · refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with hru | hru
    · rw [← hru, survival_worstCaseDistF_of_lt_le_left hα1 hr0.le hrw hq0 hq1.le le_rfl,
        condSurvivalH_self]
    · rw [survival_worstCaseDistF_of_lt_mid hα1 hr0.le hrw hq0 hq1.le hru hu.2]

theorem competitiveRatio_worstCaseDistF_ge {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {α w q r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    (hwr : w ≤ r) (hru : (r : WithTop ℝ) ≤ rUpper α w q) :
    competitiveRatio Ψ (worstCaseDistF α r w q) =
      (1 / (r * condSurvivalH α r 0 1 w q)) *
        ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 w q ∂Ψ := by
  have hr_red : r ∈ reducedParamSet α w q := ⟨(rLower_lt_w hw hq0 hq1).le.trans hwr, Or.inr hru⟩
  have hopt : oracleOpt (worstCaseDistF α r w q) = r * condSurvivalH α r 0 1 w q := by
    rw [oracleOpt_worstCaseDistF hα0 hα1 hw hq0 hq1 hr_red]
    exact ite_eq_right_iff.mpr fun h ↦ absurd hwr (not_le.2 h)
  rw [competitiveRatio_def, hopt, div_eq_mul_inv, mul_comm, one_div]
  congr 1
  rw [expectedRevenue_def, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with u hu
  by_cases hur : u ≤ r
  · rw [Set.indicator_of_mem (⟨hu, hur⟩ : u ∈ Set.Icc 0 r),
      survival_worstCaseDistF_of_ge_le hα1 hw hwr hq0 hq1.le hur]
  · have hs0 : survival (worstCaseDistF α r w q) u = 0 :=
      survival_worstCaseDistF_of_ge_gt hα1 hw hwr hq0 hq1.le (lt_of_not_ge hur)
    rw [Set.indicator_of_notMem (fun h : u ∈ Set.Icc 0 r ↦ hur h.2), hs0, mul_zero]

theorem le_worstCaseRatio_reducedDistSet_iff {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet) {α w q c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    c ≤ worstCaseRatio Ψ (reducedDistSet α w q) ↔
      (∀ r, rLower α w q ≤ r → r < w →
        c ≤ (1 / r) * (∫ u in Set.Ico 0 r, u ∂Ψ +
          ∫ u in Set.Icc r w, u * condSurvivalH α u r 1 w q ∂Ψ)) ∧
      (∀ r, w ≤ r → (r : WithTop ℝ) ≤ rUpper α w q →
        c ≤ (1 / (r * condSurvivalH α r 0 1 w q)) *
          ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 w q ∂Ψ) := by
  rw [le_worstCaseRatio_iff hΨ (reducedDistSet_nonempty hw hq0 hq1), reducedDistSet_def,
    Set.forall_mem_image]
  simp_rw [mem_reducedParamSet_iff]
  constructor
  · intro h
    refine ⟨fun r hrl hrw ↦ ?_, fun r hwr hru ↦ ?_⟩
    · rw [← competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hq0 hq1 hrl hrw]
      exact h ⟨hrl, Or.inl hrw⟩
    · rw [← competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw hq0 hq1 hwr hru]
      exact h ⟨(rLower_lt_w hw hq0 hq1).le.trans hwr, Or.inr hru⟩
  · rintro ⟨hlt, hge⟩ r ⟨hrl, hdisj⟩
    rcases lt_or_ge r w with hrw | hwr
    · rw [competitiveRatio_worstCaseDistF_lt hΨ hα0 hα1 hw hq0 hq1 hrl hrw]
      exact hlt r hrl hrw
    · have hru : (r : WithTop ℝ) ≤ rUpper α w q := hdisj.resolve_left (not_lt.2 hwr)
      rw [competitiveRatio_worstCaseDistF_ge hΨ hα0 hα1 hw hq0 hq1 hwr hru]
      exact hge r hwr hru

end Papers.arxiv_2103_05611
