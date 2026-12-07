module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.SingleCrossing

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRightLim

/-!
# Two-Piece Pareto Distributions $G_{\alpha, t}$ and $\alpha$-Strong Regularity

This module formalizes the two-piece generalized Pareto distributions
$G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ (and the $t = \max\{w_1, w_2\}$ specialization
$G_{w_1, q_1, w_2, q_2}$) and the necessary and sufficient regularity characterization
`lem:alpharegG` from Section 3 (`eq:G`) and Appendix C (`Main_MS_paper_R1.tex:2556`) of Amine
Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*
(`arXiv:2103.05611v2`).

## Main definitions

* `Papers.arxiv_2103_05611.twoPieceTruncCdf`, `Papers.arxiv_2103_05611.twoPieceTruncMeasure`:
  general two-piece generalized Pareto cumulative distribution function and induced Borel
  probability measure $G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ with arbitrary upper
  truncation $t \ge \max\{w_1, w_2\}$.
* `Papers.arxiv_2103_05611.twoPieceCdf`, `Papers.arxiv_2103_05611.twoPieceMeasure`: symmetric
  $t = \max\{w_1, w_2\}$ specialization $G_{w_1, q_1, w_2, q_2}$.

## Main results

* `Papers.arxiv_2103_05611.isCdf_twoPieceTruncCdf`, `Papers.arxiv_2103_05611.isCdf_twoPieceCdf`:
  CDF validity of `twoPieceTruncCdf` and `twoPieceCdf`.
* `Papers.arxiv_2103_05611.survival_twoPieceTruncMeasure_left`,
  `Papers.arxiv_2103_05611.survival_twoPieceTruncMeasure_right`: exact evaluation of the survival
  curve of $G_{\alpha, t}$ at $w_1$ and $w_2$.
* `Papers.arxiv_2103_05611.singlePieceTrunc_mem_alphaRegularDistSet`,
  `Papers.arxiv_2103_05611.singlePiece_mem_alphaRegularDistSet`: regularity of single-piece
  truncated generalized Pareto laws.
* `Papers.arxiv_2103_05611.twoPieceTruncMeasure_mem_alphaRegularDistSet_iff`,
  `Papers.arxiv_2103_05611.twoPieceTruncMeasure_mem_alphaRegularDistSet_symm_iff`,
  `Papers.arxiv_2103_05611.twoPieceMeasure_mem_alphaRegularDistSet_iff`,
  `Papers.arxiv_2103_05611.twoPieceMeasure_mem_alphaRegularDistSet_symm_iff`: characterization
  of when $G_{\alpha, t}$ belongs to
  $\mathcal{F}_\alpha(w_1, \{q_1\}) \cap \mathcal{F}_\alpha(w_2, \{q_2\})$ (`lem:alpharegG`).

## Formalization notes

* When $w_1 = w_2$ and $t > w_1$, Eq. (3.2) (`Main_MS_paper_R1.tex:877`) divides by $s' - s = 0$
  on $[s, t]$, so the general-$t$ characterization
  `twoPieceTruncMeasure_mem_alphaRegularDistSet_iff` requires $w_1 < w_2$ (and
  `twoPieceTruncMeasure_mem_alphaRegularDistSet_symm_iff` requires
  $w_1 = w_2 \implies q_1 = q_2 \land t = w_1$).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_05611

/-! ### Two-piece Pareto distributions $G_{\alpha, t}$ and `lem:alpharegG` -/

/-- Evaluation of $\overline{H}_\alpha(v \mid (0, 1), (w, q))$ at $v \ge 0$ and $q > 0$. -/
theorem condSurvivalH_zero_one_eq {α v w q : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    condSurvivalH α v 0 1 w q = gammaAlpha α (gammaAlphaInv α q * (v / w)) := by
  rcases eq_or_lt_of_le hv with rfl | hv0
  · simp
  · rw [condSurvivalH_of_gt hv0 hq]; simp

private lemma condSurvivalH_nonneg' {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w ≤ w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    0 ≤ condSurvivalH α v w qw w' qw' := by
  rcases eq_or_lt_of_le hww' with rfl | hlt
  · by_cases hv : v ≤ w
    · rw [condSurvivalH_le hv]; exact hqw.le
    · rw [condSurvivalH_def, ite_eq_right (fun h ↦ absurd h hv)]
      split_ifs
      · exact le_rfl
      · simp [hqw.le]
  · exact condSurvivalH_nonneg hα1 hlt hqw hqw'

private lemma condSurvivalH_le_left' {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w ≤ w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    condSurvivalH α v w qw w' qw' ≤ qw := by
  rcases eq_or_lt_of_le hww' with rfl | hlt
  · by_cases hv : v ≤ w
    · rw [condSurvivalH_le hv]
    · rw [condSurvivalH_def, ite_eq_right (fun h ↦ absurd h hv)]
      split_ifs
      · exact hqw.le
      · simp
  · exact condSurvivalH_le_left hα1 hlt hqw hqw'

private lemma condSurvivalH_antitoneOn' {α w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w ≤ w') (hqw : 0 < qw) (hqw' : qw' ≤ qw) :
    AntitoneOn (fun v ↦ condSurvivalH α v w qw w' qw') (Set.Ici w) := by
  rcases eq_or_lt_of_le hww' with rfl | hlt
  · intro x _ y _ hxy
    have hconst : ∀ z, w ≤ z → condSurvivalH α z w qw w qw' =
        if qw' ≤ 0 ∧ w < z then 0 else qw := fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hltz
      · rw [condSurvivalH_self, ite_eq_right (fun h ↦ absurd h.2 (lt_irrefl _))]
      · rw [condSurvivalH_def, ite_eq_right (fun h ↦ absurd h hltz.not_ge)]
        split_ifs with hq h1 h1
        · rfl
        · exact absurd ⟨hq, hltz⟩ h1
        · exact absurd h1.1 hq
        · simp
    dsimp only
    rw [hconst x ‹_›, hconst y ‹_›]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hqw.le
    · exact absurd ⟨h2.1, lt_of_lt_of_le h2.2 hxy⟩ h1
    · exact le_rfl
  · exact condSurvivalH_antitoneOn hα1 hlt hqw hqw'

private lemma continuousOn_condSurvivalH' {α w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w ≤ w') (hqw : 0 < qw) (hqw' : 0 < qw') (hle : qw' ≤ qw) :
    ContinuousOn (fun v ↦ condSurvivalH α v w qw w' qw') (Set.Ici w) := by
  rcases eq_or_lt_of_le hww' with rfl | hlt
  · refine (continuousOn_const (c := qw)).congr fun v _ ↦ ?_
    by_cases hv : v ≤ w
    · exact condSurvivalH_le hv
    · rw [condSurvivalH_of_gt (lt_of_not_ge hv) hqw', sub_self, div_zero, mul_zero,
        gammaAlpha_zero, mul_one]
  · exact continuousOn_condSurvivalH hα1 hlt hqw hqw' hle

/-- Two-piece generalized Pareto cumulative distribution function
$G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ interpolating $(0, 1)$,
$(\min\{w_1, w_2\}, \max\{q_1, q_2\})$, and $(\max\{w_1, w_2\}, \min\{q_1, q_2\})$ with upper
truncation mass at $t \ge \max\{w_1, w_2\}$ (`Main_MS_paper_R1.tex:874`). -/
def twoPieceTruncCdf (α w₁ q₁ w₂ q₂ t v : ℝ) : ℝ :=
  if v < 0 then 0
  else if v < min w₁ w₂ then 1 - condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂)
  else if v < t then
    1 - condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂)
  else 1

theorem twoPieceTruncCdf_def (α w₁ q₁ w₂ q₂ t v : ℝ) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v =
      if v < 0 then 0
      else if v < min w₁ w₂ then 1 - condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂)
      else if v < t then
        1 - condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂)
      else 1 := by
  rfl

theorem twoPieceTruncCdf_symm (α w₁ q₁ w₂ q₂ t v : ℝ) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = twoPieceTruncCdf α w₂ q₂ w₁ q₁ t v := by
  rw [twoPieceTruncCdf_def, twoPieceTruncCdf_def, min_comm w₁ w₂, max_comm w₁ w₂,
    max_comm q₁ q₂, min_comm q₁ q₂]

theorem twoPieceTruncCdf_of_lt_zero {α w₁ q₁ w₂ q₂ t v : ℝ} (hv : v < 0) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = 0 := by
  rw [twoPieceTruncCdf_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

theorem twoPieceTruncCdf_of_mem_Ico_left {α w₁ q₁ w₂ q₂ t v : ℝ} (hv0 : 0 ≤ v)
    (hvu : v < min w₁ w₂) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = 1 - condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂) := by
  rw [twoPieceTruncCdf_def]; split_ifs <;> first | rfl | linarith

theorem twoPieceTruncCdf_of_mem_Ico_mid {α w₁ q₁ w₂ q₂ t v : ℝ} (hw0 : 0 ≤ min w₁ w₂)
    (huv : min w₁ w₂ ≤ v) (hvt : v < t) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v =
      1 - condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂) := by
  rw [twoPieceTruncCdf_def]; split_ifs <;> first | rfl | linarith

theorem twoPieceTruncCdf_of_le_right {α w₁ q₁ w₂ q₂ t v : ℝ} (hw0 : 0 ≤ min w₁ w₂)
    (hwt : max w₁ w₂ ≤ t) (hv : t ≤ v) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = 1 := by
  have := min_le_max (a := w₁) (b := w₂)
  rw [twoPieceTruncCdf_def]; split_ifs <;> first | rfl | linarith

private lemma twoPieceTruncCdf_bounds {α w₁ q₁ w₂ q₂ t v : ℝ} (hα1 : α ≤ 1)
    (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1) :
    0 ≤ twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v ∧ twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v ≤ 1 := by
  have hp21 : min q₁ q₂ ≤ max q₁ q₂ := min_le_max
  have hp1_pos : 0 < max q₁ q₂ := hq0.trans_le hp21
  rw [twoPieceTruncCdf_def]; split_ifs with h1 h2 h3
  · exact ⟨le_rfl, zero_le_one⟩
  · have hu1 : 0 < min w₁ w₂ := (not_lt.1 h1).trans_lt h2
    exact ⟨sub_nonneg.2 (condSurvivalH_le_left hα1 hu1 zero_lt_one hq1),
      sub_le_self 1 (condSurvivalH_nonneg hα1 hu1 zero_lt_one hq1)⟩
  · exact ⟨sub_nonneg.2 ((condSurvivalH_le_left' hα1 min_le_max hp1_pos hp21).trans hq1),
      sub_le_self 1 (condSurvivalH_nonneg' hα1 min_le_max hp1_pos hp21)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The truncated two-piece Pareto function `twoPieceTruncCdf α w₁ q₁ w₂ q₂ t` is a valid
cumulative distribution function whenever $\alpha \le 1$, $0 \le \min\{w_1, w_2\}$,
$\max\{w_1, w_2\} \le t$, $\min\{q_1, q_2\} > 0$, and $\max\{q_1, q_2\} \le 1$. -/
theorem isCdf_twoPieceTruncCdf {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1) (hw0 : 0 ≤ min w₁ w₂)
    (hwt : max w₁ w₂ ≤ t) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1) :
    IsCdf (twoPieceTruncCdf α w₁ q₁ w₂ q₂ t) := by
  let u₁ := min w₁ w₂; let u₂ := max w₁ w₂; let p₁ := max q₁ q₂; let p₂ := min q₁ q₂
  have hp21 : p₂ ≤ p₁ := min_le_max; have hp1_pos : 0 < p₁ := hq0.trans_le hp21
  have hu12 : u₁ ≤ u₂ := min_le_max
  have hu1t : u₁ ≤ t := hu12.trans hwt
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rcases lt_or_ge x 0 with hx0 | hx0
    · rw [twoPieceTruncCdf_of_lt_zero hx0]; exact (twoPieceTruncCdf_bounds hα1 hq0 hq1).1
    · rcases lt_or_ge x u₁ with hxu1 | hxu1
      · have hu1 : 0 < u₁ := hx0.trans_lt hxu1
        rw [twoPieceTruncCdf_of_mem_Ico_left hx0 hxu1]
        rcases lt_or_ge y u₁ with hyu1 | hyu1
        · rw [twoPieceTruncCdf_of_mem_Ico_left (hx0.trans hxy) hyu1]
          exact sub_le_sub_left
            (condSurvivalH_antitoneOn hα1 hu1 zero_lt_one hq1 hx0 (hx0.trans hxy) hxy) 1
        · have hx_le : 1 - condSurvivalH α x 0 1 u₁ p₁ ≤ 1 - p₁ := by
            have h1 := condSurvivalH_antitoneOn hα1 hu1 zero_lt_one hq1 hx0 hw0 hxu1.le
            dsimp only at h1; rw [condSurvivalH_right hu1 zero_lt_one hp1_pos] at h1; linarith
          rcases lt_or_ge y t with hyt | hyt
          · rw [twoPieceTruncCdf_of_mem_Ico_mid hw0 hyu1 hyt]
            linarith [condSurvivalH_le_left' (v := y) hα1 hu12 hp1_pos hp21]
          · rw [twoPieceTruncCdf_of_le_right hw0 hwt hyt]
            exact hx_le.trans (sub_le_self 1 hp1_pos.le)
      · rcases lt_or_ge x t with hxt | hxt
        · rw [twoPieceTruncCdf_of_mem_Ico_mid hw0 hxu1 hxt]
          rcases lt_or_ge y t with hyt | hyt
          · rw [twoPieceTruncCdf_of_mem_Ico_mid hw0 (hxu1.trans hxy) hyt]
            exact sub_le_sub_left
              (condSurvivalH_antitoneOn' hα1 hu12 hp1_pos hp21 hxu1 (hxu1.trans hxy) hxy) 1
          · rw [twoPieceTruncCdf_of_le_right hw0 hwt hyt]
            linarith [condSurvivalH_nonneg' (v := x) hα1 hu12 hp1_pos hp21]
        · rw [twoPieceTruncCdf_of_le_right hw0 hwt hxt,
            twoPieceTruncCdf_of_le_right hw0 hwt (hxt.trans hxy)]
  · rcases lt_or_ge x 0 with hx0 | hx0
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx0)) fun _ hy ↦
          twoPieceTruncCdf_of_lt_zero hy) (twoPieceTruncCdf_of_lt_zero hx0)
    · rcases lt_or_ge x u₁ with hxu1 | hxu1
      · refine (continuousWithinAt_const.sub ((continuousOn_condSurvivalH hα1 (hx0.trans_lt hxu1)
          zero_lt_one hp1_pos hq1 x hx0).mono (Set.Ici_subset_Ici.2 hx0))).congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Iio_mem_nhds hxu1)
            fun y hy hyx ↦ twoPieceTruncCdf_of_mem_Ico_left (hx0.trans hyx) hy))
          (twoPieceTruncCdf_of_mem_Ico_left hx0 hxu1)
      · rcases lt_or_ge x t with hxt | hxt
        · refine (continuousWithinAt_const.sub ((continuousOn_condSurvivalH' hα1
            hu12 hp1_pos hq0 hp21 x hxu1).mono
            (Set.Ici_subset_Ici.2 hxu1))).congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Iio_mem_nhds hxt)
              fun y hy hyx ↦ twoPieceTruncCdf_of_mem_Ico_mid hw0 (hxu1.trans hyx) hy))
            (twoPieceTruncCdf_of_mem_Ico_mid hw0 hxu1 hxt)
        · exact continuousWithinAt_const.congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun y hyx ↦
              twoPieceTruncCdf_of_le_right hw0 hwt (hxt.trans hyx)))
            (twoPieceTruncCdf_of_le_right hw0 hwt hxt)
  · exact tendsto_const_nhds.congr' <| Filter.eventually_of_mem (Iio_mem_atBot (0 : ℝ))
      fun _ hv ↦ (twoPieceTruncCdf_of_lt_zero hv).symm
  · exact tendsto_const_nhds.congr' <| Filter.eventually_of_mem (Ici_mem_atTop t)
      fun _ hv ↦ (twoPieceTruncCdf_of_le_right hw0 hwt hv).symm

/-- Borel probability measure $G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ induced by
`twoPieceTruncCdf` on the admissible parameter domain (defaulting to $\delta_1$ outside). -/
def twoPieceTruncMeasure (α w₁ q₁ w₂ q₂ t : ℝ) : Measure ℝ := by
  classical
  exact if h : α ≤ 1 ∧ 0 ≤ min w₁ w₂ ∧ max w₁ w₂ ≤ t ∧ 0 < t ∧
      0 < min q₁ q₂ ∧ max q₁ q₂ ≤ 1 then
    (isCdf_twoPieceTruncCdf h.1 h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).toStieltjesFunction.measure
  else Measure.dirac 1

theorem twoPieceTruncMeasure_eq_measure {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) :
    twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t =
      (isCdf_twoPieceTruncCdf hα1 hw0 hwt hq0 hq1).toStieltjesFunction.measure := by
  classical
  exact dite_eq_left ⟨hα1, hw0, hwt, ht, hq0, hq1⟩

private lemma twoPieceTruncMeasure_eq_of_cdf_eq {α w₁ q₁ w₂ q₂ t α' w₁' q₁' w₂' q₂' t' : ℝ}
    (h : α ≤ 1 ∧ 0 ≤ min w₁ w₂ ∧ max w₁ w₂ ≤ t ∧ 0 < t ∧ 0 < min q₁ q₂ ∧ max q₁ q₂ ≤ 1)
    (h' : α' ≤ 1 ∧ 0 ≤ min w₁' w₂' ∧ max w₁' w₂' ≤ t' ∧ 0 < t' ∧
      0 < min q₁' q₂' ∧ max q₁' q₂' ≤ 1)
    (hcdf : twoPieceTruncCdf α w₁ q₁ w₂ q₂ t = twoPieceTruncCdf α' w₁' q₁' w₂' q₂' t') :
    twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t = twoPieceTruncMeasure α' w₁' q₁' w₂' q₂' t' := by
  rw [twoPieceTruncMeasure_eq_measure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
    twoPieceTruncMeasure_eq_measure h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2]
  have h1 := isCdf_twoPieceTruncCdf h.1 h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have h2 := isCdf_twoPieceTruncCdf h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2
  have := h1.isProbabilityMeasure_measure; have := h2.isProbabilityMeasure_measure
  refine (Measure.cdf_eq_iff _ _).1 ?_; ext v; rw [h1.cdf_measure, h2.cdf_measure, hcdf]

theorem twoPieceTruncMeasure_symm (α w₁ q₁ w₂ q₂ t : ℝ) :
    twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t = twoPieceTruncMeasure α w₂ q₂ w₁ q₁ t := by
  classical
  have hc : (α ≤ 1 ∧ 0 ≤ min w₁ w₂ ∧ max w₁ w₂ ≤ t ∧ 0 < t ∧
      0 < min q₁ q₂ ∧ max q₁ q₂ ≤ 1) ↔
      (α ≤ 1 ∧ 0 ≤ min w₂ w₁ ∧ max w₂ w₁ ≤ t ∧ 0 < t ∧
      0 < min q₂ q₁ ∧ max q₂ q₁ ≤ 1) := by
    rw [min_comm w₁ w₂, max_comm w₁ w₂, min_comm q₁ q₂, max_comm q₁ q₂]
  by_cases h : α ≤ 1 ∧ 0 ≤ min w₁ w₂ ∧ max w₁ w₂ ≤ t ∧ 0 < t ∧
      0 < min q₁ q₂ ∧ max q₁ q₂ ≤ 1
  · exact twoPieceTruncMeasure_eq_of_cdf_eq h (hc.1 h)
      (funext (twoPieceTruncCdf_symm α w₁ q₁ w₂ q₂ t))
  · rw [twoPieceTruncMeasure, dite_eq_right h, twoPieceTruncMeasure, dite_eq_right (mt hc.2 h)]

theorem isProbabilityMeasure_twoPieceTruncMeasure (α w₁ q₁ w₂ q₂ t : ℝ) :
    IsProbabilityMeasure (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) := by
  classical
  rw [twoPieceTruncMeasure]; split_ifs with h
  · exact (isCdf_twoPieceTruncCdf h.1 h.2.1 h.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2).isProbabilityMeasure_measure
  · infer_instance

private lemma survival_twoPieceTruncMeasure_of_tendsto {α w₁ q₁ w₂ q₂ t v s : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1)
    (hlim : Tendsto (twoPieceTruncCdf α w₁ q₁ w₂ q₂ t) (nhdsWithin v (Set.Iio v)) (nhds (1 - s))) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v = s := by
  rw [twoPieceTruncMeasure_eq_measure hα1 hw0 hwt ht hq0 hq1,
    survival_measure_of_isCdf (isCdf_twoPieceTruncCdf hα1 hw0 hwt hq0 hq1),
    leftLim_eq_of_tendsto hlim]
  ring

private lemma tendsto_one_sub_condSurvivalH {α w qw w' qw' v : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' ≤ qw) (hwv : w < v) :
    Tendsto (fun t ↦ 1 - condSurvivalH α t w qw w' qw') (nhdsWithin v (Set.Iio v))
      (nhds (1 - condSurvivalH α v w qw w' qw')) :=
  ((continuousAt_const.sub ((continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt).continuousAt
    (Ici_mem_nhds hwv))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio v)))

private lemma tendsto_one_sub_condSurvivalH' {α w qw w' qw' v : ℝ} (hα1 : α ≤ 1) (hww' : w ≤ w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' ≤ qw) (hwv : w < v) :
    Tendsto (fun t ↦ 1 - condSurvivalH α t w qw w' qw') (nhdsWithin v (Set.Iio v))
      (nhds (1 - condSurvivalH α v w qw w' qw')) :=
  ((continuousAt_const.sub ((continuousOn_condSurvivalH' hα1 hww' hqw hqw' hqlt).continuousAt
    (Ici_mem_nhds hwv))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio v)))

theorem survival_twoPieceTruncMeasure_of_le_zero {α w₁ q₁ w₂ q₂ t v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (hv : v ≤ 0) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v = 1 :=
  survival_twoPieceTruncMeasure_of_tendsto hα1 hw0 hwt ht hq0 hq1 <| by
    rw [sub_self]
    exact tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <|
      Eventually.of_forall fun x hx ↦ (twoPieceTruncCdf_of_lt_zero (hx.trans_le hv)).symm

theorem survival_twoPieceTruncMeasure_of_Ioc_left {α w₁ q₁ w₂ q₂ t v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (hv0 : 0 < v) (hvu : v ≤ min w₁ w₂) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v =
      condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂) :=
  survival_twoPieceTruncMeasure_of_tendsto hα1 hw0 hwt ht hq0 hq1 <|
    (tendsto_one_sub_condSurvivalH hα1 (hv0.trans_le hvu) zero_lt_one (hq0.trans_le min_le_max)
      hq1 hv0).congr' <| eventually_nhdsWithin_iff.2 <| Filter.eventually_of_mem
        (Ioi_mem_nhds hv0) fun _ hx0 hxv ↦
          (twoPieceTruncCdf_of_mem_Ico_left hx0.le (hxv.trans_le hvu)).symm

theorem survival_twoPieceTruncMeasure_of_Ioc_mid {α w₁ q₁ w₂ q₂ t v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (huv : min w₁ w₂ < v) (hvt : v ≤ t) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v =
      condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂) :=
  survival_twoPieceTruncMeasure_of_tendsto hα1 hw0 hwt ht hq0 hq1 <|
    (tendsto_one_sub_condSurvivalH' hα1 min_le_max (hq0.trans_le min_le_max) hq0 min_le_max
      huv).congr' <| eventually_nhdsWithin_iff.2 <| Filter.eventually_of_mem
        (Ioi_mem_nhds huv) fun _ hxu hxv ↦ (twoPieceTruncCdf_of_mem_Ico_mid hw0 hxu.le
          (hxv.trans_le hvt)).symm

theorem survival_twoPieceTruncMeasure_of_gt_right {α w₁ q₁ w₂ q₂ t v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (hv : t < v) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v = 0 :=
  survival_twoPieceTruncMeasure_of_tendsto hα1 hw0 hwt ht hq0 hq1 <| by
    rw [sub_zero]
    exact tendsto_const_nhds.congr' <| eventually_nhdsWithin_iff.2 <|
      Filter.eventually_of_mem (Ioi_mem_nhds hv) fun x hx _ ↦
        (twoPieceTruncCdf_of_le_right hw0 hwt hx.le).symm

theorem survival_twoPieceTruncMeasure_left {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (hw0_eq : w₁ = 0 → q₁ = 1) (heq : w₁ = w₂ → q₁ = q₂)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) w₁ = q₁ := by
  rcases eq_or_lt_of_le (hw0.trans (min_le_left _ _)) with rfl | hw1_pos
  · have hq1_eq : q₁ = 1 := hw0_eq rfl; subst hq1_eq
    exact survival_twoPieceTruncMeasure_of_le_zero hα1 hw0 hwt ht hq0 hq1 le_rfl
  · rcases le_or_gt w₁ w₂ with h12 | h21
    · have hq21 : q₂ ≤ q₁ := hord.elim (fun h ↦ h.2) fun h ↦ (heq (le_antisymm h12 h.1)).ge
      rw [survival_twoPieceTruncMeasure_of_Ioc_left hα1 hw0 hwt ht hq0 hq1 hw1_pos
          (min_eq_left h12).ge,
        min_eq_left h12, max_eq_left hq21]
      exact condSurvivalH_right hw1_pos zero_lt_one (hq0.trans_le (min_le_left _ _))
    · have hq12 : q₁ ≤ q₂ := hord.elim (fun h ↦ absurd h.1 h21.not_ge) (fun h ↦ h.2)
      rw [survival_twoPieceTruncMeasure_of_Ioc_mid hα1 hw0 hwt ht hq0 hq1
        (by rw [min_eq_right h21.le]; exact h21) ((le_max_left _ _).trans hwt),
        min_eq_right h21.le, max_eq_left h21.le, max_eq_right hq12, min_eq_left hq12]
      exact condSurvivalH_right h21 (hq0.trans_le (min_le_right _ _))
        (hq0.trans_le (min_le_left _ _))

theorem survival_twoPieceTruncMeasure_right {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (hw0_eq : w₂ = 0 → q₂ = 1) (heq : w₁ = w₂ → q₁ = q₂)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) w₂ = q₂ := by
  rw [twoPieceTruncMeasure_symm]
  exact survival_twoPieceTruncMeasure_left hα1 (min_comm w₁ w₂ ▸ hw0)
    (max_comm w₁ w₂ ▸ hwt) ht (min_comm q₁ q₂ ▸ hq0) (max_comm q₁ q₂ ▸ hq1)
    hw0_eq (fun h ↦ (heq h.symm).symm) hord.symm

/-- Symmetric two-piece generalized Pareto cumulative distribution function $G_{w_1, q_1, w_2, q_2}$
interpolating $(0, 1)$, $(\min\{w_1, w_2\}, \max\{q_1, q_2\})$, and
$(\max\{w_1, w_2\}, \min\{q_1, q_2\})$ with truncation mass at $\max\{w_1, w_2\}$. -/
def twoPieceCdf (α w₁ q₁ w₂ q₂ v : ℝ) : ℝ :=
  twoPieceTruncCdf α w₁ q₁ w₂ q₂ (max w₁ w₂) v

theorem twoPieceCdf_def (α w₁ q₁ w₂ q₂ v : ℝ) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v =
      if v < 0 then 0
      else if v < min w₁ w₂ then 1 - condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂)
      else if v < max w₁ w₂ then
        1 - condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂)
      else 1 := by
  rfl

theorem twoPieceCdf_symm (α w₁ q₁ w₂ q₂ v : ℝ) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v = twoPieceCdf α w₂ q₂ w₁ q₁ v := by
  rw [twoPieceCdf_def, twoPieceCdf_def, min_comm w₁ w₂, max_comm w₁ w₂,
    max_comm q₁ q₂, min_comm q₁ q₂]

theorem twoPieceCdf_of_lt_zero {α w₁ q₁ w₂ q₂ v : ℝ} (hv : v < 0) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v = 0 :=
  twoPieceTruncCdf_of_lt_zero hv

theorem twoPieceCdf_of_mem_Ico_left {α w₁ q₁ w₂ q₂ v : ℝ} (hv0 : 0 ≤ v)
    (hvu : v < min w₁ w₂) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v = 1 - condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂) :=
  twoPieceTruncCdf_of_mem_Ico_left hv0 hvu

theorem twoPieceCdf_of_mem_Ico_mid {α w₁ q₁ w₂ q₂ v : ℝ} (hw0 : 0 ≤ min w₁ w₂)
    (huv : min w₁ w₂ ≤ v) (hvu : v < max w₁ w₂) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v =
      1 - condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂) :=
  twoPieceTruncCdf_of_mem_Ico_mid hw0 huv hvu

theorem twoPieceCdf_of_le_right {α w₁ q₁ w₂ q₂ v : ℝ} (hw0 : 0 ≤ min w₁ w₂)
    (hv : max w₁ w₂ ≤ v) :
    twoPieceCdf α w₁ q₁ w₂ q₂ v = 1 :=
  twoPieceTruncCdf_of_le_right hw0 le_rfl hv

/-- The two-piece Pareto function `twoPieceCdf α w₁ q₁ w₂ q₂` is a valid cumulative distribution
function whenever $\alpha \le 1$, $0 \le \min\{w_1, w_2\}$, $\min\{q_1, q_2\} > 0$, and
$\max\{q_1, q_2\} \le 1$. -/
theorem isCdf_twoPieceCdf {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1) (hw0 : 0 ≤ min w₁ w₂)
    (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1) :
    IsCdf (twoPieceCdf α w₁ q₁ w₂ q₂) :=
  isCdf_twoPieceTruncCdf hα1 hw0 le_rfl hq0 hq1

/-- Borel probability measure $G_{w_1, q_1, w_2, q_2}$ induced by `twoPieceCdf` on the admissible
parameter domain (defaulting to $\delta_1$ outside the domain). -/
def twoPieceMeasure (α w₁ q₁ w₂ q₂ : ℝ) : Measure ℝ :=
  twoPieceTruncMeasure α w₁ q₁ w₂ q₂ (max w₁ w₂)

theorem twoPieceMeasure_eq_measure {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1) (hw0 : 0 ≤ min w₁ w₂)
    (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1) :
    twoPieceMeasure α w₁ q₁ w₂ q₂ =
      (isCdf_twoPieceCdf hα1 hw0 hq0 hq1).toStieltjesFunction.measure :=
  twoPieceTruncMeasure_eq_measure hα1 hw0 le_rfl hw2 hq0 hq1

theorem twoPieceMeasure_symm (α w₁ q₁ w₂ q₂ : ℝ) :
    twoPieceMeasure α w₁ q₁ w₂ q₂ = twoPieceMeasure α w₂ q₂ w₁ q₁ := by
  simpa [twoPieceMeasure, max_comm w₁ w₂] using twoPieceTruncMeasure_symm α w₁ q₁ w₂ q₂ (max w₁ w₂)

theorem twoPieceMeasure_of_eq {α w₁ q₁ w₂ q₂ : ℝ} (hw : w₁ = w₂) (hq : q₁ = q₂)
    (hwpos : 0 < w₁) (hq1 : q₁ ≤ 1) :
    twoPieceMeasure α w₁ q₁ w₂ q₂ = twoPieceMeasure α 0 1 w₁ q₁ := by
  classical
  subst hw hq
  have hcdf_eq : twoPieceTruncCdf α w₁ q₁ w₁ q₁ (max w₁ w₁) =
      twoPieceTruncCdf α 0 1 w₁ q₁ (max 0 w₁) := by
    ext v; rw [twoPieceTruncCdf_def, twoPieceTruncCdf_def]
    simp only [min_self, max_self, min_eq_left hwpos.le, max_eq_right hwpos.le,
      max_eq_left hq1, min_eq_right hq1]
    split_ifs <;> rfl
  have hdom : (α ≤ 1 ∧ 0 ≤ min w₁ w₁ ∧ max w₁ w₁ ≤ max w₁ w₁ ∧ 0 < max w₁ w₁ ∧
      0 < min q₁ q₁ ∧ max q₁ q₁ ≤ 1) ↔
      (α ≤ 1 ∧ 0 ≤ min 0 w₁ ∧ max 0 w₁ ≤ max 0 w₁ ∧ 0 < max 0 w₁ ∧
      0 < min 1 q₁ ∧ max 1 q₁ ≤ 1) := by
    simp only [min_self, max_self, min_eq_left hwpos.le, max_eq_right hwpos.le,
      min_eq_right hq1, max_eq_left hq1]
    exact ⟨fun ⟨a, _, _, b, c, _⟩ ↦ ⟨a, le_rfl, le_rfl, b, c, le_rfl⟩,
      fun ⟨a, _, _, b, c, _⟩ ↦ ⟨a, hwpos.le, le_rfl, b, c, hq1⟩⟩
  by_cases h : α ≤ 1 ∧ 0 ≤ min w₁ w₁ ∧ max w₁ w₁ ≤ max w₁ w₁ ∧ 0 < max w₁ w₁ ∧
      0 < min q₁ q₁ ∧ max q₁ q₁ ≤ 1
  · exact twoPieceTruncMeasure_eq_of_cdf_eq h (hdom.1 h) hcdf_eq
  · rw [twoPieceMeasure, twoPieceTruncMeasure, dite_eq_right h,
      twoPieceMeasure, twoPieceTruncMeasure, dite_eq_right (mt hdom.2 h)]

theorem isProbabilityMeasure_twoPieceMeasure (α w₁ q₁ w₂ q₂ : ℝ) :
    IsProbabilityMeasure (twoPieceMeasure α w₁ q₁ w₂ q₂) :=
  isProbabilityMeasure_twoPieceTruncMeasure ..

theorem survival_twoPieceMeasure_of_le_zero {α w₁ q₁ w₂ q₂ v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (hv : v ≤ 0) : survival (twoPieceMeasure α w₁ q₁ w₂ q₂) v = 1 :=
  survival_twoPieceTruncMeasure_of_le_zero hα1 hw0 le_rfl hw2 hq0 hq1 hv

theorem survival_twoPieceMeasure_of_Ioc_left {α w₁ q₁ w₂ q₂ v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (hv0 : 0 < v) (hvu : v ≤ min w₁ w₂) :
    survival (twoPieceMeasure α w₁ q₁ w₂ q₂) v =
      condSurvivalH α v 0 1 (min w₁ w₂) (max q₁ q₂) :=
  survival_twoPieceTruncMeasure_of_Ioc_left hα1 hw0 le_rfl hw2 hq0 hq1 hv0 hvu

theorem survival_twoPieceMeasure_of_Ioc_mid {α w₁ q₁ w₂ q₂ v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (huv : min w₁ w₂ < v) (hvu : v ≤ max w₁ w₂) :
    survival (twoPieceMeasure α w₁ q₁ w₂ q₂) v =
      condSurvivalH α v (min w₁ w₂) (max q₁ q₂) (max w₁ w₂) (min q₁ q₂) :=
  survival_twoPieceTruncMeasure_of_Ioc_mid hα1 hw0 le_rfl hw2 hq0 hq1 huv hvu

theorem survival_twoPieceMeasure_of_gt_right {α w₁ q₁ w₂ q₂ v : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (hv : max w₁ w₂ < v) : survival (twoPieceMeasure α w₁ q₁ w₂ q₂) v = 0 :=
  survival_twoPieceTruncMeasure_of_gt_right hα1 hw0 le_rfl hw2 hq0 hq1 hv

theorem survival_twoPieceMeasure_left {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (hw0_eq : w₁ = 0 → q₁ = 1) (heq : w₁ = w₂ → q₁ = q₂)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    survival (twoPieceMeasure α w₁ q₁ w₂ q₂) w₁ = q₁ :=
  survival_twoPieceTruncMeasure_left hα1 hw0 le_rfl hw2 hq0 hq1 hw0_eq heq hord

theorem survival_twoPieceMeasure_right {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (hw0_eq : w₂ = 0 → q₂ = 1) (heq : w₁ = w₂ → q₁ = q₂)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    survival (twoPieceMeasure α w₁ q₁ w₂ q₂) w₂ = q₂ :=
  survival_twoPieceTruncMeasure_right hα1 hw0 le_rfl hw2 hq0 hq1 hw0_eq heq hord

/-- Extension of `isAlphaRegularDist_of_isCdf` allowing an evaluation price $w$ at the finite
upper support endpoint $B$ (where a point mass may occur), using `(1 - leftLim F w) ∈ I`. -/
theorem isAlphaRegularDist_of_isCdf_le {α w : ℝ} {I : Set ℝ} {F f : ℝ → ℝ} {a B : ℝ}
    (hF : IsCdf F) (ha0 : 0 ≤ a) (hab : a < B)
    (hFa : ∀ x ≤ a, F x = 0) (hFB : ∀ x ≥ B, F x = 1) (hFcont : ContinuousOn F (Set.Iio B))
    (hfm : Measurable f) (hfpos : ∀ v ∈ Set.Ioo a B, 0 < f v)
    (hfint : ∀ x y : ℝ, a ≤ x → x ≤ y → y < B → IntervalIntegrable f volume x y)
    (hFint : ∀ x y : ℝ, a ≤ x → x ≤ y → y < B → F y - F x = ∫ t in x..y, f t)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - (1 - F v) / f v) (Set.Ioo a B))
    (hI : (1 - leftLim F w) ∈ I) :
    hF.toStieltjesFunction.measure ∈ alphaRegularDistSet α w I := by
  have hbase := isAlphaRegularDist_of_isCdf (α := α) (w := a) (I := Set.univ) hF ha0 hab
    hFa hFB hFcont hfm hfpos hfint hFint hmono (Set.mem_univ _) hab
  refine ⟨⟨hbase.1.1, hbase.1.2.1, hbase.1.2.2.1, ?_⟩, hbase.2⟩
  rwa [survival_measure_of_isCdf hF w]

private lemma condSurvivalH_sub_integral_eq {α w qw w' qw' : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) {x y : ℝ} (hwx : w ≤ x) (hxy : x ≤ y) :
    let h := fun t ↦ qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
      (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) ^ (2 - α)
    IntervalIntegrable h volume x y ∧
      condSurvivalH α x w qw w' qw' - condSurvivalH α y w qw w' qw' = ∫ t in x..y, h t := by
  intro h
  have hderiv_cont : ContinuousOn h (Set.Icc x y) :=
    (continuousOn_condSurvivalH_deriv hα1 hww' hqw hqw' hqlt.le).mono
      fun _ (ht : _ ∈ Set.Icc x y) ↦ hwx.trans ht.1
  have hInt : IntervalIntegrable h volume x y := hderiv_cont.intervalIntegrable_of_Icc hxy
  have hcont := ((continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt.le).mono
    fun _ (ht : _ ∈ Set.Icc x y) ↦ hwx.trans ht.1).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hcont (fun t ht ↦ by
    have hd := (hasDerivAt_condSurvivalH hα1 hww' hqw hqw' hqlt.le (hwx.trans_lt ht.1)).neg
    simpa [h] using hd) hInt
  simp only [Pi.neg_apply] at hftc
  exact ⟨hInt, by linarith⟩

private lemma measurable_condSurvivalH_density (α w qw w' qw' : ℝ) :
    Measurable (fun t : ℝ ↦
      qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
        (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) ^ (2 - α)) := by
  have hm : Measurable (gammaAlpha α) := by
    by_cases h : α < 1
    · rw [show gammaAlpha α = fun t ↦ (1 + (1 - α) * t) ^ (-(1 / (1 - α))) by
        ext t; exact gammaAlpha_of_lt_one h t]
      exact (measurable_const.add (measurable_const.mul measurable_id)).pow_const _
    · rw [show gammaAlpha α = fun t ↦ Real.exp (-t) by ext t; simp [gammaAlpha_def, h]]
      exact Real.measurable_exp.comp measurable_neg
  exact (hm.comp (measurable_const.mul
    ((measurable_id.sub_const w).div_const (w' - w)))).pow_const _ |>.const_mul _

private lemma condSurvivalH_one_right {α v w w' : ℝ} (hwv : w ≤ v) :
    condSurvivalH α v w 1 w' 1 = 1 := by
  rcases eq_or_lt_of_le hwv with rfl | hlt
  · exact condSurvivalH_self ..
  · simp [condSurvivalH_of_gt hlt zero_lt_one]

private lemma one_sub_leftLim_trunc_mem_singleton {α w₁ q₁ w₂ q₂ t v q : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hwt : max w₁ w₂ ≤ t) (ht : 0 < t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (h : survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) v = q) :
    (1 - leftLim (twoPieceTruncCdf α w₁ q₁ w₂ q₂ t) v) ∈ ({q} : Set ℝ) := by
  change 1 - leftLim (twoPieceTruncCdf α w₁ q₁ w₂ q₂ t) v = q
  have hcdf := isCdf_twoPieceTruncCdf hα1 hw0 hwt hq0 hq1
  rwa [← survival_measure_of_isCdf hcdf v,
    ← twoPieceTruncMeasure_eq_measure hα1 hw0 hwt ht hq0 hq1]

theorem twoPieceTruncMeasure_dirac_of_one {α w₁ w₂ t : ℝ} (hα1 : α ≤ 1) (hw₁ : 0 ≤ w₁)
    (hw₁₂ : w₁ ≤ w₂) (hwt : w₂ ≤ t) (ht : 0 < t) :
    twoPieceTruncMeasure α w₁ 1 w₂ 1 t = Measure.dirac t := by
  have hw0 : 0 ≤ min w₁ w₂ := by rwa [min_eq_left hw₁₂]
  have hwt' : max w₁ w₂ ≤ t := by rwa [max_eq_right hw₁₂]
  have hq0 : (0 : ℝ) < min 1 1 := by simp
  have hq1 : max (1 : ℝ) 1 ≤ 1 := by simp
  have hcdf := isCdf_twoPieceTruncCdf hα1 hw0 hwt' hq0 hq1
  have := hcdf.isProbabilityMeasure_measure
  have hfun : twoPieceTruncCdf α w₁ 1 w₂ 1 t = fun v ↦ if t ≤ v then 1 else 0 := by
    ext v
    by_cases hv0 : v < 0
    · rw [twoPieceTruncCdf_of_lt_zero hv0]; simp [(hv0.trans ht).not_ge]
    · have hv0' : 0 ≤ v := not_lt.1 hv0
      by_cases hvw1 : v < w₁
      · rw [twoPieceTruncCdf_of_mem_Ico_left hv0' (by rwa [min_eq_left hw₁₂]), min_eq_left hw₁₂,
          max_self, condSurvivalH_one_right hv0', sub_self]
        simp [(hvw1.trans_le (hw₁₂.trans hwt)).not_ge]
      · have hw1v : w₁ ≤ v := not_lt.1 hvw1
        by_cases hvt : v < t
        · rw [twoPieceTruncCdf_of_mem_Ico_mid hw0 (by rwa [min_eq_left hw₁₂]) hvt,
            min_eq_left hw₁₂, max_eq_right hw₁₂, min_self, max_self,
            condSurvivalH_one_right hw1v, sub_self]
          simp [hvt.not_ge]
        · have htv : t ≤ v := not_lt.1 hvt
          rw [twoPieceTruncCdf_of_le_right hw0 hwt' htv]
          simp [htv]
  rw [twoPieceTruncMeasure_eq_measure hα1 hw0 hwt' ht hq0 hq1]
  refine (Measure.cdf_eq_iff _ _).1 ?_; ext v
  rw [hcdf.cdf_measure, hfun, cdf_eq_real, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : t ≤ v <;> simp [h]

theorem twoPieceMeasure_dirac_of_one {α w₁ w₂ : ℝ} (hα1 : α ≤ 1) (hw₁ : 0 ≤ w₁)
    (hw₁₂ : w₁ ≤ w₂) (hw₂ : 0 < w₂) :
    twoPieceMeasure α w₁ 1 w₂ 1 = Measure.dirac w₂ := by
  simpa [twoPieceMeasure, max_eq_right hw₁₂] using
    twoPieceTruncMeasure_dirac_of_one hα1 hw₁ hw₁₂ le_rfl hw₂

/-- Regularity of single-piece generalized Pareto distributions with interpolation node `b` and
arbitrary upper truncation `B ≥ b`. -/
theorem singlePieceTrunc_mem_alphaRegularDistSet {α a b B q₁ q₂ : ℝ} (hα1 : α ≤ 1)
    (ha0 : 0 ≤ a) (hab : a < b) (hbB : b ≤ B) (hq₂ : 0 < q₂) (hq₂_lt : q₂ < 1)
    {F : ℝ → ℝ} (hF : IsCdf F) (hFa : ∀ x ≤ a, F x = 0) (hFB : ∀ x ≥ B, F x = 1)
    (hF_piece : ∀ v, a ≤ v → v < B → F v = 1 - condSurvivalH α v a 1 b q₂)
    (hw₁ : (1 - leftLim F a) ∈ ({q₁} : Set ℝ)) (hw₂ : (1 - leftLim F b) ∈ ({q₂} : Set ℝ)) :
    hF.toStieltjesFunction.measure ∈
      alphaRegularDistSet α a {q₁} ∩ alphaRegularDistSet α b {q₂} := by
  let h := fun v ↦ 1 * (gammaAlphaInv α (q₂ / 1) / (b - a)) *
    (gammaAlpha α (gammaAlphaInv α (q₂ / 1) * ((v - a) / (b - a)))) ^ (2 - α)
  have haB : a < B := hab.trans_le hbB
  have hFcont : ContinuousOn F (Set.Iio B) := fun v hv ↦ by
    rcases lt_or_ge v a with hva | hva
    · exact (continuousAt_const.congr (EventuallyEq.symm (Filter.eventually_of_mem
        (Iio_mem_nhds hva) fun x hx ↦ hFa x hx.le))).continuousWithinAt
    · rcases eq_or_lt_of_le hva with rfl | hav
      · have hleft : ContinuousWithinAt F (Set.Iic a) a :=
          continuousWithinAt_const.congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.2 (Eventually.of_forall hFa)) (hFa a le_rfl)
        have hright : ContinuousWithinAt F (Set.Ici a) a :=
          (continuousWithinAt_const.sub (continuousOn_condSurvivalH hα1 hab zero_lt_one hq₂
            hq₂_lt.le a le_rfl)).congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Iio_mem_nhds hv)
              fun x hx hxa ↦ hF_piece x hxa hx)) (hF_piece a le_rfl hv)
        exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt
      · exact ((continuousAt_const.sub ((continuousOn_condSurvivalH hα1 hab zero_lt_one hq₂
          hq₂_lt.le).continuousAt (Ici_mem_nhds hav))).congr (EventuallyEq.symm
          (Filter.eventually_of_mem (Ioo_mem_nhds hav hv)
            fun x hx ↦ hF_piece x hx.1.le hx.2))).continuousWithinAt
  have hmono : MonotoneOn (fun v ↦ (1 - α) * v - (1 - F v) / h v) (Set.Ioo a B) :=
    fun x hx y hy _ ↦ by
      dsimp only; rw [hF_piece x hx.1.le hx.2, hF_piece y hy.1.le hy.2, sub_sub_cancel,
        sub_sub_cancel]
      have hxv := condSurvivalH_alphaVirtualValue hα1 hab zero_lt_one hq₂ hq₂_lt hx.1
      have hyv := condSurvivalH_alphaVirtualValue hα1 hab zero_lt_one hq₂ hq₂_lt hy.1
      dsimp only at hxv hyv; rw [hxv, hyv]
  have hreg : ∀ w I, (1 - leftLim F w) ∈ I →
      hF.toStieltjesFunction.measure ∈ alphaRegularDistSet α w I := fun w I hI ↦
    isAlphaRegularDist_of_isCdf_le hF ha0 haB hFa hFB hFcont (f := h)
      (measurable_condSurvivalH_density α a 1 b q₂)
      (fun v hv ↦ condSurvivalH_density_pos hα1 hab zero_lt_one hq₂ hq₂_lt hv.1.le)
      (fun x y hax hxy _ ↦ (condSurvivalH_sub_integral_eq hα1 hab zero_lt_one hq₂ hq₂_lt hax hxy).1)
      (fun x y hax hxy hyB ↦ by
        have := (condSurvivalH_sub_integral_eq hα1 hab zero_lt_one hq₂ hq₂_lt hax hxy).2
        rw [hF_piece x hax (hxy.trans_lt hyB), hF_piece y (hax.trans hxy) hyB]; linarith) hmono hI
  exact ⟨hreg a {q₁} hw₁, hreg b {q₂} hw₂⟩

theorem singlePiece_mem_alphaRegularDistSet {α a B q₁ q₂ : ℝ} (hα1 : α ≤ 1)
    (ha0 : 0 ≤ a) (hab : a < B) (hq₂ : 0 < q₂) (hq₂_lt : q₂ < 1)
    {F : ℝ → ℝ} (hF : IsCdf F) (hFa : ∀ x ≤ a, F x = 0) (hFB : ∀ x ≥ B, F x = 1)
    (hF_piece : ∀ v, a ≤ v → v < B → F v = 1 - condSurvivalH α v a 1 B q₂)
    (hw₁ : (1 - leftLim F a) ∈ ({q₁} : Set ℝ)) (hw₂ : (1 - leftLim F B) ∈ ({q₂} : Set ℝ)) :
    hF.toStieltjesFunction.measure ∈
      alphaRegularDistSet α a {q₁} ∩ alphaRegularDistSet α B {q₂} :=
  singlePieceTrunc_mem_alphaRegularDistSet hα1 ha0 hab le_rfl hq₂ hq₂_lt hF hFa hFB hF_piece hw₁
    hw₂

private lemma twoPieceTruncCdf_left_eq {α w₁ q₁ w₂ q₂ t v : ℝ} (hw₁ : 0 < w₁) (hww : w₁ < w₂)
    (hwt : w₂ ≤ t) (hq1 : 0 < q₁) (hq21 : q₂ ≤ q₁) (hv0 : 0 ≤ v) (hv1 : v ≤ w₁) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = 1 - condSurvivalH α v 0 1 w₁ q₁ := by
  have hw0 : 0 ≤ min w₁ w₂ := by rw [min_eq_left hww.le]; exact hw₁.le
  rcases lt_or_eq_of_le hv1 with hlt | rfl
  · rw [twoPieceTruncCdf_of_mem_Ico_left hv0 (by rwa [min_eq_left hww.le]), min_eq_left hww.le,
      max_eq_left hq21]
  · rw [twoPieceTruncCdf_def, ite_eq_right (not_lt.2 hv0),
      ite_eq_right (by rw [min_eq_left hww.le]; exact lt_irrefl _)]
    split_ifs with hvt
    · rw [min_eq_left hww.le, max_eq_right hww.le, max_eq_left hq21, min_eq_right hq21,
        condSurvivalH_self, condSurvivalH_right hw₁ zero_lt_one hq1]
    · exact absurd (hww.trans_le hwt) hvt

private lemma twoPieceTruncCdf_mid_eq {α w₁ q₁ w₂ q₂ t v : ℝ} (hw₁ : 0 ≤ w₁) (hww : w₁ < w₂)
    (hq21 : q₂ ≤ q₁) (hv1 : w₁ ≤ v) (hvt : v < t) :
    twoPieceTruncCdf α w₁ q₁ w₂ q₂ t v = 1 - condSurvivalH α v w₁ q₁ w₂ q₂ := by
  rw [twoPieceTruncCdf_of_mem_Ico_mid (by rwa [min_eq_left hww.le]) (by rwa [min_eq_left hww.le])
    hvt, min_eq_left hww.le, max_eq_right hww.le, max_eq_left hq21, min_eq_right hq21]

private lemma continuousOn_twoPieceTruncCdf_Iio {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw₁ : 0 < w₁) (hww : w₁ < w₂) (hwt : w₂ ≤ t) (hq₂ : 0 < q₂) (hq₂₁ : q₂ < q₁)
    (hq₁ : q₁ < 1) :
    ContinuousOn (twoPieceTruncCdf α w₁ q₁ w₂ q₂ t) (Set.Iio t) := by
  let F := twoPieceTruncCdf α w₁ q₁ w₂ q₂ t; have hq1_pos : 0 < q₁ := hq₂.trans hq₂₁
  have hw1t : w₁ < t := hww.trans_le hwt
  have hL : ∀ v, 0 ≤ v → v ≤ w₁ → F v = 1 - condSurvivalH α v 0 1 w₁ q₁ :=
    fun v ↦ twoPieceTruncCdf_left_eq hw₁ hww hwt hq1_pos hq₂₁.le
  have hM : ∀ v, w₁ ≤ v → v < t → F v = 1 - condSurvivalH α v w₁ q₁ w₂ q₂ :=
    fun v ↦ twoPieceTruncCdf_mid_eq hw₁.le hww hq₂₁.le
  intro v hv
  rcases lt_or_ge v 0 with hv0 | hv0
  · exact (continuousAt_const.congr (EventuallyEq.symm (Filter.eventually_of_mem
      (Iio_mem_nhds hv0) fun x hx ↦ twoPieceTruncCdf_of_lt_zero hx))).continuousWithinAt
  · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · have hF0 : F 0 = 0 := by rw [hL 0 le_rfl hw₁.le, condSurvivalH_self, sub_self]
      have hleft : ContinuousWithinAt F (Set.Iic 0) 0 :=
        continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun x hx ↦ by
            rcases lt_or_eq_of_le hx with hx0 | rfl
            exacts [twoPieceTruncCdf_of_lt_zero hx0, hF0])) hF0
      have hright : ContinuousWithinAt F (Set.Ici 0) 0 :=
        (continuousWithinAt_const.sub (continuousOn_condSurvivalH hα1 hw₁ zero_lt_one hq1_pos
          hq₁.le 0 le_rfl)).congr_of_eventuallyEq (eventually_nhdsWithin_iff.2
            (Filter.eventually_of_mem (Iio_mem_nhds hw₁) fun x hx hx0 ↦ hL x hx0 hx.le))
          (hL 0 le_rfl hw₁.le)
      exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt
    · rcases lt_trichotomy v w₁ with hvw1 | rfl | hw1v
      · exact ((continuousAt_const.sub ((continuousOn_condSurvivalH hα1 hw₁ zero_lt_one hq1_pos
          hq₁.le).continuousAt (Ici_mem_nhds hv_pos))).congr (EventuallyEq.symm
          (Filter.eventually_of_mem (Ioo_mem_nhds hv_pos hvw1)
            fun x hx ↦ hL x hx.1.le hx.2.le))).continuousWithinAt
      · have hleft : ContinuousWithinAt F (Set.Iic v) v :=
          (continuousAt_const.sub ((continuousOn_condSurvivalH hα1 hw₁ zero_lt_one hq1_pos
            hq₁.le).continuousAt (Ici_mem_nhds hv_pos))).continuousWithinAt.congr_of_eventuallyEq
            (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Ioi_mem_nhds hv_pos)
              fun x hx hx1 ↦ hL x hx.le hx1)) (hL v hv_pos.le le_rfl)
        have hright : ContinuousWithinAt F (Set.Ici v) v :=
          (continuousWithinAt_const.sub (continuousOn_condSurvivalH hα1 hww hq1_pos hq₂ hq₂₁.le v
            le_rfl)).congr_of_eventuallyEq (eventually_nhdsWithin_iff.2
              (Filter.eventually_of_mem (Iio_mem_nhds hw1t) fun x hx hx1 ↦ hM x hx1 hx))
            (hM v le_rfl hw1t)
        exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt
      · exact ((continuousAt_const.sub ((continuousOn_condSurvivalH hα1 hww hq1_pos hq₂
          hq₂₁.le).continuousAt (Ici_mem_nhds hw1v))).congr (EventuallyEq.symm
          (Filter.eventually_of_mem (Ioo_mem_nhds hw1v hv)
            fun x hx ↦ hM x hx.1.le hx.2))).continuousWithinAt

private lemma piece_integral_congr_Ioc {f g : ℝ → ℝ} {x y F₁ F₂ : ℝ} (hxy : x ≤ y)
    (hg : IntervalIntegrable g volume x y) (hF : F₁ - F₂ = ∫ t in x..y, g t)
    (heq : ∀ t ∈ Set.Ioc x y, f t = g t) :
    IntervalIntegrable f volume x y ∧ (1 - F₂) - (1 - F₁) = ∫ t in x..y, f t := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).1 hg).congr_fun
      (fun t ht ↦ (heq t ht).symm) measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_of_le hxy,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le hxy]; linarith

/-- Characterization of when the truncated two-piece Pareto distribution
$G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ belongs to
$\mathcal{F}_\alpha(w_1, \{q_1\}) \cap \mathcal{F}_\alpha(w_2, \{q_2\})$ for ordered
$0 \le w_1 < w_2 \le t$ and $0 < q_2 \le q_1 \le 1$ (`lem:alpharegG`). -/
theorem twoPieceTruncMeasure_mem_alphaRegularDistSet_iff {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hww : w₁ < w₂) (hwt : w₂ ≤ t) (hq₂ : 0 < q₂) (hq₂₁ : q₂ ≤ q₁)
    (hq₁ : q₁ ≤ 1) :
    twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t ∈
        alphaRegularDistSet α w₁ {q₁} ∩ alphaRegularDistSet α w₂ {q₂} ↔
      condSurvivalH α w₁ 0 1 w₂ q₂ ≤ q₁ := by
  have hw0 : 0 ≤ min w₁ w₂ := by rwa [min_eq_left hww.le]
  have hwt' : max w₁ w₂ ≤ t := by rwa [max_eq_right hww.le]
  have hw2 : 0 < max w₁ w₂ := by rw [max_eq_right hww.le]; exact hw₁.trans_lt hww
  have ht : 0 < t := hw2.trans_le hwt'
  have hq0 : 0 < min q₁ q₂ := by rwa [min_eq_right hq₂₁]
  have hq1 : max q₁ q₂ ≤ 1 := by rwa [max_eq_left hq₂₁]
  constructor
  · rintro ⟨hmem1, hmem2⟩
    have h0 : survival (twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t) 0 = 1 :=
      survival_twoPieceTruncMeasure_of_le_zero hα1 hw0 hwt' ht hq0 hq1 le_rfl
    have hsc := singleCrossing_alphaRegular_le hα1 hmem1.2 (hw₁.trans_lt hww)
      (by rw [h0]; exact zero_lt_one) ⟨hw₁, hww.le⟩
    rwa [h0, hmem1.1.2.2.2, hmem2.1.2.2.2] at hsc
  · intro hcond
    rcases eq_or_lt_of_le hq₁ with rfl | hq1_lt
    · rcases eq_or_lt_of_le hq₂₁ with rfl | hq2_lt
      · rw [twoPieceTruncMeasure_dirac_of_one hα1 hw₁ hww.le hwt ht]
        exact ⟨dirac_mem_alphaRegularDistSet α w₁ (hw₁.trans_lt (hww.trans_le hwt))
            (by simp [hww.le.trans hwt]),
          dirac_mem_alphaRegularDistSet α w₂ (hw₁.trans_lt (hww.trans_le hwt)) (by simp [hwt])⟩
      · have hcdf := isCdf_twoPieceTruncCdf hα1 hw0 hwt' hq0 hq1
        rw [twoPieceTruncMeasure_eq_measure hα1 hw0 hwt' ht hq0 hq1]
        have hFa : ∀ x ≤ w₁, twoPieceTruncCdf α w₁ 1 w₂ q₂ t x = 0 := fun x hx ↦ by
          rcases lt_or_ge x 0 with hx0 | hx0; · exact twoPieceTruncCdf_of_lt_zero hx0
          rcases lt_or_ge x w₁ with hxw1 | hxw1
          · rw [twoPieceTruncCdf_of_mem_Ico_left hx0 (by rwa [min_eq_left hww.le]),
              min_eq_left hww.le, max_eq_left hq₂₁, condSurvivalH_one_right hx0, sub_self]
          · rw [le_antisymm hx hxw1,
              twoPieceTruncCdf_mid_eq hw₁ hww hq₂₁ le_rfl (hww.trans_le hwt),
              condSurvivalH_self, sub_self]
        exact singlePieceTrunc_mem_alphaRegularDistSet hα1 hw₁ hww hwt hq₂ hq2_lt hcdf hFa
          (fun _ hx ↦ twoPieceTruncCdf_of_le_right hw0 hwt' hx)
          (fun _ ↦ twoPieceTruncCdf_mid_eq hw₁ hww hq₂₁)
          (one_sub_leftLim_trunc_mem_singleton hα1 hw0 hwt' ht hq0 hq1
            (survival_twoPieceTruncMeasure_left hα1 hw0 hwt' ht hq0 hq1
              (fun _ ↦ rfl) (fun h ↦ absurd h hww.ne) (Or.inl ⟨hww.le, hq₂₁⟩)))
          (one_sub_leftLim_trunc_mem_singleton hα1 hw0 hwt' ht hq0 hq1
            (survival_twoPieceTruncMeasure_right hα1 hw0 hwt' ht hq0 hq1
              (fun h ↦ absurd h (hw₁.trans_lt hww).ne') (fun h ↦ absurd h hww.ne)
              (Or.inl ⟨hww.le, hq₂₁⟩)))
    · have hw1_pos : 0 < w₁ :=
        hw₁.lt_of_ne' fun h ↦ by subst h; rw [condSurvivalH_self] at hcond; linarith
      have hq2_lt : q₂ < q₁ := by
        rcases eq_or_lt_of_le hq₂₁ with rfl | hlt
        · rw [condSurvivalH_of_gt hw1_pos hq₂, one_mul, div_one, sub_zero, sub_zero] at hcond
          have hle_inv := (gammaAlpha_gammaAlphaInv_le_iff hα1 (mul_nonneg
            (gammaAlphaInv_nonneg hα1 hq₂ hq1_lt.le) (div_nonneg hw₁ (hw1_pos.trans hww).le))
            hq₂).1 hcond
          have hlt_mul := mul_lt_of_lt_one_right (gammaAlphaInv_pos (α := α) hq₂ hq1_lt)
            ((div_lt_one (hw1_pos.trans hww)).2 hww)
          linarith
        · exact hlt
      have hq1_pos : 0 < q₁ := hq₂.trans hq2_lt
      have hcdf := isCdf_twoPieceTruncCdf hα1 hw0 hwt' hq0 hq1
      rw [twoPieceTruncMeasure_eq_measure hα1 hw0 hwt' ht hq0 hq1]
      let F := twoPieceTruncCdf α w₁ q₁ w₂ q₂ t
      let h₁ : ℝ → ℝ := fun u ↦ 1 * (gammaAlphaInv α (q₁ / 1) / (w₁ - 0)) *
        (gammaAlpha α (gammaAlphaInv α (q₁ / 1) * ((u - 0) / (w₁ - 0)))) ^ (2 - α)
      let h₂ : ℝ → ℝ := fun u ↦ q₁ * (gammaAlphaInv α (q₂ / q₁) / (w₂ - w₁)) *
        (gammaAlpha α (gammaAlphaInv α (q₂ / q₁) * ((u - w₁) / (w₂ - w₁)))) ^ (2 - α)
      let f : ℝ → ℝ := fun u ↦ if u ≤ w₁ then h₁ u else h₂ u
      have hL : ∀ u, 0 ≤ u → u ≤ w₁ → F u = 1 - condSurvivalH α u 0 1 w₁ q₁ :=
        fun u ↦ twoPieceTruncCdf_left_eq hw1_pos hww hwt hq1_pos hq2_lt.le
      have hM : ∀ u, w₁ ≤ u → u < t → F u = 1 - condSurvivalH α u w₁ q₁ w₂ q₂ :=
        fun u ↦ twoPieceTruncCdf_mid_eq hw₁ hww hq2_lt.le
      have hFa : ∀ x ≤ 0, F x = 0 := fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hx0 | rfl; · exact twoPieceTruncCdf_of_lt_zero hx0
        rw [hL 0 le_rfl hw₁, condSurvivalH_self, sub_self]
      have hpiece : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < t →
          IntervalIntegrable f volume x y ∧ F y - F x = ∫ u in x..y, f u := by
        have hleft : ∀ x y, 0 ≤ x → x ≤ y → y ≤ w₁ →
            IntervalIntegrable f volume x y ∧ F y - F x = ∫ u in x..y, f u :=
          fun x y hx0 hxy hy1 ↦ by
            obtain ⟨hI1, hE1⟩ :=
              condSurvivalH_sub_integral_eq hα1 hw1_pos zero_lt_one hq1_pos hq1_lt hx0 hxy
            rw [hL x hx0 (hxy.trans hy1), hL y (hx0.trans hxy) hy1]
            exact piece_integral_congr_Ioc hxy hI1 hE1 fun u hu ↦
              ite_eq_left_iff.mpr fun h ↦ absurd (hu.2.trans hy1) h
        have hmid : ∀ x y, w₁ ≤ x → x ≤ y → y < t →
            IntervalIntegrable f volume x y ∧ F y - F x = ∫ u in x..y, f u :=
          fun x y hx1 hxy hyt ↦ by
            obtain ⟨hI2, hE2⟩ := condSurvivalH_sub_integral_eq hα1 hww hq1_pos hq₂ hq2_lt hx1 hxy
            rw [hM x hx1 (hxy.trans_lt hyt), hM y (hx1.trans hxy) hyt]
            exact piece_integral_congr_Ioc hxy hI2 hE2 fun u hu ↦
              ite_eq_right_iff.mpr fun h ↦ absurd (hx1.trans_lt hu.1) (not_lt.2 h)
        intro x y hx0 hxy hyt
        rcases le_or_gt y w₁ with hy1 | hw1y; · exact hleft x y hx0 hxy hy1
        rcases le_or_gt w₁ x with hx1 | hxw1; · exact hmid x y hx1 hxy hyt
        obtain ⟨hIL, hEL⟩ := hleft x w₁ hx0 hxw1.le le_rfl
        obtain ⟨hIR, hER⟩ := hmid w₁ y le_rfl hw1y.le hyt
        exact ⟨hIL.trans hIR, by
          rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR]; linarith⟩
      have hmono : MonotoneOn (fun v ↦ (1 - α) * v - (1 - F v) / f v) (Set.Ioo 0 t) := by
        let φ : ℝ → ℝ := fun v ↦ (1 - α) * v - (1 - F v) / f v
        let c₁ : ℝ := -w₁ / gammaAlphaInv α q₁
        let c₂ : ℝ := (1 - α) * w₁ - (w₂ - w₁) / gammaAlphaInv α (q₂ / q₁)
        have hφL : ∀ v, 0 < v → v ≤ w₁ → φ v = c₁ := fun v hv0 hvw1 ↦ by
          dsimp only [φ, f]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hvw1 h, hL v hv0.le hvw1, sub_sub_cancel]
          have hv := condSurvivalH_alphaVirtualValue hα1 hw1_pos zero_lt_one hq1_pos hq1_lt hv0
          dsimp only at hv; rw [hv]; dsimp only [c₁]
          rw [div_one, sub_zero, mul_zero, zero_sub]; ring
        have hφM : ∀ v, w₁ < v → v < t → φ v = c₂ := fun v hw1v hvt ↦ by
          dsimp only [φ, f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hw1v (not_lt.2 h),
            hM v hw1v.le hvt, sub_sub_cancel]
          exact condSurvivalH_alphaVirtualValue hα1 hww hq1_pos hq₂ hq2_lt hw1v
        have hc12 : c₁ ≤ c₂ := by
          have ha1 : 0 < gammaAlphaInv α q₁ := gammaAlphaInv_pos hq1_pos hq1_lt
          have ha2 : 0 < gammaAlphaInv α (q₂ / q₁) :=
            gammaAlphaInv_pos (div_pos hq₂ hq1_pos) ((div_lt_one hq1_pos).2 hq2_lt)
          rw [condSurvivalH_of_gt hw1_pos hq₂, one_mul, div_one, sub_zero, sub_zero] at hcond
          have hle_inv := (gammaAlpha_gammaAlphaInv_le_iff hα1 (mul_nonneg
            (gammaAlphaInv_nonneg hα1 hq₂ (hq2_lt.le.trans hq1_lt.le))
            (div_nonneg hw₁ (hw1_pos.trans hww).le)) hq1_pos).1 hcond
          rw [show q₂ = q₁ * (q₂ / q₁) by field_simp [hq1_pos.ne'],
            gammaAlphaInv_mul hα1 hq1_pos (div_pos hq₂ hq1_pos)] at hle_inv
          have hw2_pos : 0 < w₂ := hw1_pos.trans hww
          have hmul := mul_le_mul_of_nonneg_right hle_inv hw2_pos.le
          rw [mul_assoc, div_mul_cancel₀ _ hw2_pos.ne'] at hmul
          dsimp only [c₁, c₂]; rw [← sub_nonneg, show (1 - α) * w₁ - (w₂ - w₁) /
            gammaAlphaInv α (q₂ / q₁) - -w₁ / gammaAlphaInv α q₁ = ((gammaAlphaInv α q₁ +
              gammaAlphaInv α (q₂ / q₁) + (1 - α) * gammaAlphaInv α q₁ *
                gammaAlphaInv α (q₂ / q₁)) * w₁ - gammaAlphaInv α q₁ * w₂) /
              (gammaAlphaInv α q₁ * gammaAlphaInv α (q₂ / q₁)) by
            field_simp [ha1.ne', ha2.ne']; ring]
          exact div_nonneg (sub_nonneg.2 hmul) (mul_pos ha1 ha2).le
        intro x hx y hy hxy
        rcases le_or_gt y w₁ with hy1 | hw1y
        · change φ x ≤ φ y; rw [hφL x hx.1 (hxy.trans hy1), hφL y hy.1 hy1]
        · rcases le_or_gt x w₁ with hx1 | hw1x
          · change φ x ≤ φ y; rw [hφL x hx.1 hx1, hφM y hw1y hy.2]; exact hc12
          · change φ x ≤ φ y; rw [hφM x hw1x hx.2, hφM y hw1y hy.2]
      have hreg : ∀ w I, (1 - leftLim F w) ∈ I →
          hcdf.toStieltjesFunction.measure ∈ alphaRegularDistSet α w I := fun w I hI ↦
        isAlphaRegularDist_of_isCdf_le hcdf le_rfl ht hFa
          (fun _ hx ↦ twoPieceTruncCdf_of_le_right hw0 hwt' hx)
          (continuousOn_twoPieceTruncCdf_Iio hα1 hw1_pos hww hwt hq₂ hq2_lt hq1_lt) (f := f)
          (Measurable.ite measurableSet_Iic (measurable_condSurvivalH_density α 0 1 w₁ q₁)
            (measurable_condSurvivalH_density α w₁ q₁ w₂ q₂))
          (fun v hv ↦ by
            dsimp only [f]; split_ifs with hv1
            · exact condSurvivalH_density_pos hα1 hw1_pos zero_lt_one hq1_pos hq1_lt hv.1.le
            · exact condSurvivalH_density_pos hα1 hww hq1_pos hq₂ hq2_lt (lt_of_not_ge hv1).le)
          (fun x y hx0 hxy hyt ↦ (hpiece x y hx0 hxy hyt).1)
          (fun x y hx0 hxy hyt ↦ (hpiece x y hx0 hxy hyt).2) hmono hI
      exact ⟨hreg w₁ {q₁} (one_sub_leftLim_trunc_mem_singleton hα1 hw0 hwt' ht hq0 hq1
          (survival_twoPieceTruncMeasure_left hα1 hw0 hwt' ht hq0 hq1
            (fun h ↦ absurd h hw1_pos.ne') (fun h ↦ absurd h hww.ne) (Or.inl ⟨hww.le, hq₂₁⟩))),
        hreg w₂ {q₂} (one_sub_leftLim_trunc_mem_singleton hα1 hw0 hwt' ht hq0 hq1
          (survival_twoPieceTruncMeasure_right hα1 hw0 hwt' ht hq0 hq1
            (fun h ↦ absurd h (hw1_pos.trans hww).ne') (fun h ↦ absurd h hww.ne)
            (Or.inl ⟨hww.le, hq₂₁⟩)))⟩

/-- Symmetric characterization of when the truncated two-piece Pareto distribution
$G_{\alpha, t}(\cdot \mid (w_1, q_1), (w_2, q_2))$ belongs to
$\mathcal{F}_\alpha(w_1, \{q_1\}) \cap \mathcal{F}_\alpha(w_2, \{q_2\})$ (`lem:alpharegG`). -/
theorem twoPieceTruncMeasure_mem_alphaRegularDistSet_symm_iff {α w₁ q₁ w₂ q₂ t : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hwt : max w₁ w₂ ≤ t) (hq0 : 0 < min q₁ q₂)
    (hq1 : max q₁ q₂ ≤ 1) (heq : w₁ = w₂ → q₁ = q₂ ∧ t = w₁)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    twoPieceTruncMeasure α w₁ q₁ w₂ q₂ t ∈
        alphaRegularDistSet α w₁ {q₁} ∩ alphaRegularDistSet α w₂ {q₂} ↔
      condSurvivalH α (min w₁ w₂) 0 1 (max w₁ w₂) (min q₁ q₂) ≤ max q₁ q₂ := by
  rcases lt_trichotomy w₁ w₂ with hww | hweq | hww
  · have hq21 : q₂ ≤ q₁ := hord.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hww.not_ge)
    rw [min_eq_left hww.le, max_eq_right hww.le, min_eq_right hq21, max_eq_left hq21]
    rw [min_eq_left hww.le] at hw0; rw [max_eq_right hww.le] at hwt
    rw [min_eq_right hq21] at hq0; rw [max_eq_left hq21] at hq1
    exact twoPieceTruncMeasure_mem_alphaRegularDistSet_iff hα1 hw0 hww hwt hq0 hq21 hq1
  · obtain ⟨hqeq, hteq⟩ := heq hweq
    have hw0' : 0 ≤ min w₂ w₂ := by simpa [hweq] using hw0
    have hw2' : 0 < max w₂ w₂ := by simpa [hweq] using hw2
    have hq0' : 0 < min q₂ q₂ := by simpa [hqeq] using hq0
    have hq1' : max q₂ q₂ ≤ 1 := by simpa [hqeq] using hq1
    have hwt' : max w₂ w₂ ≤ w₂ := by rw [max_self]
    rw [hteq, hweq, hqeq]
    rw [hweq] at hw0 hw2
    rw [hqeq] at hq0 hq1
    simp only [min_self, max_self] at hw0 hw2 hq0 hq1 ⊢
    rw [condSurvivalH_right hw2 zero_lt_one hq0, inter_self]
    refine iff_of_true ?_ le_rfl
    rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
    · rw [twoPieceTruncMeasure_dirac_of_one hα1 hw0 le_rfl le_rfl hw2]
      exact dirac_mem_alphaRegularDistSet α w₂ hw2 (by simp)
    · have hcdf := isCdf_twoPieceTruncCdf hα1 hw0' hwt' hq0' hq1'
      rw [twoPieceTruncMeasure_eq_measure hα1 hw0' hwt' hw2 hq0' hq1']
      have hFa : ∀ x ≤ 0, twoPieceTruncCdf α w₂ q₂ w₂ q₂ w₂ x = 0 := fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hx0 | rfl; · exact twoPieceTruncCdf_of_lt_zero hx0
        rw [twoPieceTruncCdf_of_mem_Ico_left le_rfl (by rwa [min_self]), min_self, max_self,
          condSurvivalH_self, sub_self]
      have hs0 := survival_twoPieceTruncMeasure_of_le_zero hα1 hw0' hwt' hw2 hq0' hq1' le_rfl
      have hsw := survival_twoPieceTruncMeasure_left hα1 hw0' hwt' hw2 hq0' hq1'
        (fun h ↦ absurd h hw2.ne') (fun _ ↦ rfl) (Or.inl ⟨le_rfl, le_rfl⟩)
      exact (singlePiece_mem_alphaRegularDistSet hα1 le_rfl hw2 hq0 hq1_lt hcdf hFa
        (fun _ hx ↦ twoPieceTruncCdf_of_le_right hw0' hwt' hx)
        (fun v hv0 _ ↦ by
          rw [twoPieceTruncCdf_of_mem_Ico_left hv0 (by rwa [min_self]), min_self, max_self])
        (one_sub_leftLim_trunc_mem_singleton hα1 hw0' hwt' hw2 hq0' hq1' hs0)
        (one_sub_leftLim_trunc_mem_singleton hα1 hw0' hwt' hw2 hq0' hq1' hsw)).2
  · have hq12 : q₁ ≤ q₂ := hord.elim (fun h ↦ absurd h.1 hww.not_ge) (fun h ↦ h.2)
    rw [min_eq_right hww.le, max_eq_left hww.le, min_eq_left hq12, max_eq_right hq12]
    rw [min_eq_right hww.le] at hw0; rw [max_eq_left hww.le] at hwt
    rw [min_eq_left hq12] at hq0; rw [max_eq_right hq12] at hq1
    rw [twoPieceTruncMeasure_symm, inter_comm]
    exact twoPieceTruncMeasure_mem_alphaRegularDistSet_iff hα1 hw0 hww hwt hq0 hq12 hq1

/-- Characterization of when the two-piece Pareto distribution $G_{w_1, q_1, w_2, q_2}$ belongs
to $\mathcal{F}_\alpha(w_1, \{q_1\}) \cap \mathcal{F}_\alpha(w_2, \{q_2\})$ for ordered
$0 \le w_1 < w_2$ and $0 < q_2 \le q_1 \le 1$ (`lem:alpharegG`). -/
theorem twoPieceMeasure_mem_alphaRegularDistSet_iff {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1)
    (hw₁ : 0 ≤ w₁) (hww : w₁ < w₂) (hq₂ : 0 < q₂) (hq₂₁ : q₂ ≤ q₁) (hq₁ : q₁ ≤ 1) :
    twoPieceMeasure α w₁ q₁ w₂ q₂ ∈
        alphaRegularDistSet α w₁ {q₁} ∩ alphaRegularDistSet α w₂ {q₂} ↔
      condSurvivalH α w₁ 0 1 w₂ q₂ ≤ q₁ := by
  simpa [twoPieceMeasure, max_eq_right hww.le] using
    twoPieceTruncMeasure_mem_alphaRegularDistSet_iff hα1 hw₁ hww le_rfl hq₂ hq₂₁ hq₁

/-- Symmetric characterization of when the two-piece Pareto distribution $G_{w_1, q_1, w_2, q_2}$
belongs to $\mathcal{F}_\alpha(w_1, \{q_1\}) \cap \mathcal{F}_\alpha(w_2, \{q_2\})$
(`lem:alpharegG`). -/
theorem twoPieceMeasure_mem_alphaRegularDistSet_symm_iff {α w₁ q₁ w₂ q₂ : ℝ} (hα1 : α ≤ 1)
    (hw0 : 0 ≤ min w₁ w₂) (hw2 : 0 < max w₁ w₂) (hq0 : 0 < min q₁ q₂) (hq1 : max q₁ q₂ ≤ 1)
    (heq : w₁ = w₂ → q₁ = q₂)
    (hord : (w₁ ≤ w₂ ∧ q₂ ≤ q₁) ∨ (w₂ ≤ w₁ ∧ q₁ ≤ q₂)) :
    twoPieceMeasure α w₁ q₁ w₂ q₂ ∈
        alphaRegularDistSet α w₁ {q₁} ∩ alphaRegularDistSet α w₂ {q₂} ↔
      condSurvivalH α (min w₁ w₂) 0 1 (max w₁ w₂) (min q₁ q₂) ≤ max q₁ q₂ :=
  twoPieceTruncMeasure_mem_alphaRegularDistSet_symm_iff hα1 hw0 hw2 le_rfl hq0 hq1
    (fun h ↦ ⟨heq h, by rw [h, max_self]⟩) hord

end Papers.arxiv_2103_05611
