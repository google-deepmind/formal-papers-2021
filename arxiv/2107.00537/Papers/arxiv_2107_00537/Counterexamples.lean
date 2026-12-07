module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_00537.EmpiricalCurve
public import Papers.arxiv_2107_00537.Setting
public import Papers.arxiv_2107_00537.VarianceReduction

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Section 5.2 Counterexample: Non-RCT Observational Failure and IPS Repair

This module formalizes Section 5.2 of Christophe Renaudin and Matthieu Martin,
*About evaluation metrics for contextual uplift modeling* (`arXiv:2107.00537v3`), under standard
Lean axioms:

- **Four-group observational model (`ResponseCategory × Bool`)**: the probability measure
  `fourGroupObsMeasure`, exact `v1Step` conditional slopes (`fourGroupV1CondSlope_eq`) and
  pooled `{ST, LC}` slope (`fourGroupV1MergedSlope_eq`), and expected piecewise-linear uplift
  areas `fourGroupV1AUNUC`, `fourGroupV1DeltaAUNUC`, `fourGroupV1AUNUCDist`, and
  `fourGroupV1DeltaAUNUCDist`.
- **Toy Example 1 (Non-RCT observational failure)**: `toyExample1_nonRCT_inversion` shows that
  even with balanced marginal treatment probability `1 / 2`, non-uniform treatment propensities
  `(1/4, 5/6, 5/12, 1/2)` break concavity of `catITE` and cause both `AUNUC` and
  $\Delta\mathrm{AUNUC}$ to strictly prefer the imperfect non-distinguishing model `uHatN` over
  the true CATE; `exists_finite_dataset_toyExample1_inversion` realizes this on an explicit
  `N = 48` finite dataset.
- **IPS repair (Remark 8)**: `fourGroupIPS_slopes_and_global_optimality` proves that weighting
  `v1Step` by $1 / P(t \mid c)$ recovers exact true slopes `(1, 0, 0, -1)` and restores global
  optimality of `catITE` across all 4-group injective rankings.

## Main declarations

- `Papers.arxiv_2107_00537.fourGroupObsMeasure`,
  `Papers.arxiv_2107_00537.fourGroupV1CondSlope`,
  `Papers.arxiv_2107_00537.fourGroupV1MergedSlope`,
  `Papers.arxiv_2107_00537.fourGroupV1AUNUC`,
  `Papers.arxiv_2107_00537.fourGroupV1DeltaAUNUC`,
  `Papers.arxiv_2107_00537.fourGroupV1AUNUCDist`,
  `Papers.arxiv_2107_00537.fourGroupV1DeltaAUNUCDist`.
- `Papers.arxiv_2107_00537.toyExample1_nonRCT_inversion`,
  `Papers.arxiv_2107_00537.exists_finite_dataset_toyExample1_inversion`,
  `Papers.arxiv_2107_00537.fourGroupIPS_slopes_and_global_optimality`.

## Source correspondence

Source: `main.tex` (`arXiv:2107.00537v3`, lines 806–915, Tables 2–3, Remark 8).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_00537

noncomputable section

/-! ### Part 3: Section 5.2 — Four-Group Measure, Slopes, Toy Example 1, and IPS Repair -/

section FourGroupModel

/-- Atom probability for the 4-group observational model on `ResponseCategory × Bool`: equal
group marginal $1/4$ and conditional treatment probability $P(t = 1 \mid c) = q(c)$. -/
def fourGroupAtomProb (q : ResponseCategory → ℝ) (p : ResponseCategory × Bool) : ℝ :=
  (1 / 4 : ℝ) * (if p.2 then q p.1 else 1 - q p.1)

theorem fourGroupAtomProb_def (q : ResponseCategory → ℝ) (p : ResponseCategory × Bool) :
    fourGroupAtomProb q p = (1 / 4 : ℝ) * (if p.2 then q p.1 else 1 - q p.1) := rfl

theorem fourGroupAtomProb_nonneg {q : ResponseCategory → ℝ}
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (p : ResponseCategory × Bool) :
    0 ≤ fourGroupAtomProb q p := by
  rcases p with ⟨c, _ | _⟩ <;> simp only [fourGroupAtomProb]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hq c).2)
  · exact mul_nonneg (by norm_num) (hq c).1

theorem sum_fourGroupAtomProb_ennreal {q : ResponseCategory → ℝ}
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    ∑ p : ResponseCategory × Bool, ENNReal.ofReal (fourGroupAtomProb q p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ fourGroupAtomProb_nonneg hq p)]
  have hsum : ∑ p : ResponseCategory × Bool, fourGroupAtomProb q p = 1 := by
    rw [Fintype.sum_prod_type, sum_responseCategory]
    simp only [Fintype.sum_bool, fourGroupAtomProb]
    norm_num
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- PMF on `ResponseCategory × Bool` with equal group marginals $1/4$ and group-dependent
treatment probability $q(c) \in [0, 1]$. -/
def fourGroupObsPMF (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    PMF (ResponseCategory × Bool) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (fourGroupAtomProb q p))
    (sum_fourGroupAtomProb_ennreal hq)

/-- Genuine 4-group observational probability measure on `ResponseCategory × Bool` where each
category `c ∈ {CO, ST, LC, SD}` has probability $1/4$ and conditional treatment probability
$P(t = \mathrm{true} \mid c) = q(c)$. -/
def fourGroupObsMeasure (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    Measure (ResponseCategory × Bool) :=
  (fourGroupObsPMF q hq).toMeasure

theorem fourGroupObsMeasure_def (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    fourGroupObsMeasure q hq = (fourGroupObsPMF q hq).toMeasure := rfl

/-- `fourGroupObsMeasure` is a probability measure on `ResponseCategory × Bool`. -/
instance instIsProbabilityMeasureFourGroupObsMeasure (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (fourGroupObsMeasure q hq) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp] theorem fourGroupObsMeasure_real_singleton (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (p : ResponseCategory × Bool) :
    (fourGroupObsMeasure q hq).real {p} = fourGroupAtomProb q p := by
  rw [Measure.real, fourGroupObsMeasure_def,
    PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), fourGroupObsPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (fourGroupAtomProb_nonneg hq p)]

theorem integral_fourGroupObsMeasure (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (f : ResponseCategory × Bool → ℝ) :
    ∫ p, f p ∂(fourGroupObsMeasure q hq) =
      ∑ p : ResponseCategory × Bool, fourGroupAtomProb q p * f p := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, fourGroupObsMeasure_real_singleton]

theorem fourGroupObsMeasure_category_prob (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (c : ResponseCategory) :
    (fourGroupObsMeasure q hq).real {p | p.1 = c} = 1 / 4 := by
  rw [← integral_indicator_one .of_discrete, integral_fourGroupObsMeasure,
    Fintype.sum_prod_type, sum_responseCategory]
  cases c <;> simp [fourGroupAtomProb, Set.indicator] <;> ring

theorem fourGroupObsMeasure_cond_treat (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (c : ResponseCategory) :
    ((fourGroupObsMeasure q hq)[|{p | p.1 = c}]).real {p | p.2 = true} = q c := by
  have hm : MeasurableSet {p : ResponseCategory × Bool | p.1 = c} := .of_discrete
  rw [Measure.real, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, fourGroupObsMeasure_category_prob]
  have hinter : (fourGroupObsMeasure q hq).real
      ({p | p.1 = c} ∩ {p | p.2 = true}) = (1 / 4 : ℝ) * q c := by
    rw [← integral_indicator_one .of_discrete, integral_fourGroupObsMeasure,
      Fintype.sum_prod_type, sum_responseCategory]
    cases c <;> simp [fourGroupAtomProb, Set.indicator]
  rw [hinter]; ring

theorem fourGroupObsMeasure_marginal_treat (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    (fourGroupObsMeasure q hq).real {p | p.2 = true} =
      (q .CO + q .ST + q .LC + q .SD) / 4 := by
  rw [← integral_indicator_one .of_discrete, integral_fourGroupObsMeasure,
    Fintype.sum_prod_type, sum_responseCategory]
  simp only [Fintype.sum_bool, fourGroupAtomProb, Set.indicator, Set.mem_ofPred_eq,
    Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one, Pi.one_apply]
  ring

/-- Conditional expected `v1Step` increment $\mathbb{E}[v_1 \mid C = c]$ within response category
`c` under `fourGroupObsMeasure`. -/
def fourGroupV1CondSlope (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (c : ResponseCategory) : ℝ :=
  4 * ∫ p in {p | p.1 = c}, v1Step (catOutcome p.1 p.2) p.2 ∂(fourGroupObsMeasure q hq)

theorem fourGroupV1CondSlope_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (c : ResponseCategory) :
    fourGroupV1CondSlope q hq c =
      4 * ∫ p in {p | p.1 = c}, v1Step (catOutcome p.1 p.2) p.2 ∂(fourGroupObsMeasure q hq) :=
  rfl

/-- Conditional expected `v1Step` increment
$\mathbb{E}[v_1 \mid C \in \{\mathrm{ST}, \mathrm{LC}\}]$ on the pooled `{ST, LC}` block of mass
$1/2$. -/
def fourGroupV1MergedSlope (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  2 * ∫ p in {p | p.1 = .ST ∨ p.1 = .LC},
    v1Step (catOutcome p.1 p.2) p.2 ∂(fourGroupObsMeasure q hq)

theorem fourGroupV1MergedSlope_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    fourGroupV1MergedSlope q hq =
      2 * ∫ p in {p | p.1 = .ST ∨ p.1 = .LC},
        v1Step (catOutcome p.1 p.2) p.2 ∂(fourGroupObsMeasure q hq) := rfl

/-- Exact individual-category `v1Step` slopes under `fourGroupObsMeasure`: $q_{\mathrm{CO}}$ on
`CO`, $2 q_{\mathrm{ST}} - 1$ on `ST`, $0$ on `LC`, and $q_{\mathrm{SD}} - 1$ on `SD`. -/
theorem fourGroupV1CondSlope_eq (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    fourGroupV1CondSlope q hq .CO = q .CO ∧
      fourGroupV1CondSlope q hq .ST = 2 * q .ST - 1 ∧
      fourGroupV1CondSlope q hq .LC = 0 ∧
      fourGroupV1CondSlope q hq .SD = q .SD - 1 := by
  have hcomp (c : ResponseCategory) :
      fourGroupV1CondSlope q hq c =
        4 * ∑ p : ResponseCategory × Bool,
          fourGroupAtomProb q p *
            ({p' : ResponseCategory × Bool | p'.1 = c}.indicator
              (fun p' ↦ v1Step (catOutcome p'.1 p'.2) p'.2) p) := by
    rw [fourGroupV1CondSlope_def, ← integral_indicator .of_discrete, integral_fourGroupObsMeasure]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp, Fintype.sum_prod_type, sum_responseCategory]
    simp [fourGroupAtomProb, Set.indicator]
  · rw [hcomp, Fintype.sum_prod_type, sum_responseCategory]
    simp [fourGroupAtomProb, Set.indicator]; ring
  · rw [hcomp, Fintype.sum_prod_type, sum_responseCategory]
    simp [fourGroupAtomProb, Set.indicator]
  · rw [hcomp, Fintype.sum_prod_type, sum_responseCategory]
    simp [fourGroupAtomProb, Set.indicator]

/-- Exact pooled `{ST, LC}` block slope $q_{\mathrm{ST}} - 1/2$ shared by `catITE` and any
non-distinguishing model satisfying `uHat_n .ST = uHat_n .LC`. -/
theorem fourGroupV1MergedSlope_eq (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    fourGroupV1MergedSlope q hq = q .ST - 1 / 2 := by
  rw [fourGroupV1MergedSlope_def, ← integral_indicator .of_discrete, integral_fourGroupObsMeasure,
    Fintype.sum_prod_type, sum_responseCategory]
  simp [fourGroupAtomProb, Set.indicator]
  ring

/-- A block of constant slope `s` over width `w` starting at height `h0` contributes
`w * (h0 + w * s / 2)` to the integral (`AUNUC`) and advances the height to `h0 + w * s`. -/
def piecewiseLinearBlockAUNUC : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (w, s) :: rest, h0 =>
      w * (h0 + w * s / 2) + piecewiseLinearBlockAUNUC rest (h0 + w * s)

theorem piecewiseLinearBlockAUNUC_nil (h0 : ℝ) : piecewiseLinearBlockAUNUC [] h0 = 0 := rfl

theorem piecewiseLinearBlockAUNUC_cons (w s : ℝ) (rest : List (ℝ × ℝ)) (h0 : ℝ) :
    piecewiseLinearBlockAUNUC ((w, s) :: rest) h0 =
      w * (h0 + w * s / 2) + piecewiseLinearBlockAUNUC rest (h0 + w * s) := rfl

/-- Helper evaluating a 2-block piecewise-linear AUNUC explicitly. -/
theorem piecewiseLinearBlockAUNUC_two (w₁ s₁ w₂ s₂ : ℝ) :
    piecewiseLinearBlockAUNUC [(w₁, s₁), (w₂, s₂)] 0 =
      w₁ ^ 2 * s₁ / 2 + w₂ * (w₁ * s₁ + w₂ * s₂ / 2) := by
  rw [piecewiseLinearBlockAUNUC_cons, piecewiseLinearBlockAUNUC_cons,
    piecewiseLinearBlockAUNUC_nil]
  ring

/-- Terminal cumulative height after traversing a sequence of `(width, slope)` segments. -/
def piecewiseLinearEndHeight : List (ℝ × ℝ) → ℝ → ℝ
  | [], h0 => h0
  | (w, s) :: rest, h0 => piecewiseLinearEndHeight rest (h0 + w * s)

theorem piecewiseLinearEndHeight_nil (h0 : ℝ) : piecewiseLinearEndHeight [] h0 = h0 := rfl

theorem piecewiseLinearEndHeight_cons (w s : ℝ) (rest : List (ℝ × ℝ)) (h0 : ℝ) :
    piecewiseLinearEndHeight ((w, s) :: rest) h0 =
      piecewiseLinearEndHeight rest (h0 + w * s) := rfl

/-- 3-piece expected `V_1` uplift curve segments (`{CO}`, `{ST, LC}` merged, `{SD}`) ordered
by decreasing model score for any non-distinguishing model `uHat` (`uHat .ST = uHat .LC`), using
the canonical tie-breaking rule `CO, STLC, SD` when scores coincide. -/
def fourGroupThreeBlockSegments (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (uHat : ResponseCategory → ℝ) : List (ℝ × ℝ) :=
  let sCO : ℝ × ℝ := ((1 / 4 : ℝ), fourGroupV1CondSlope q hq .CO)
  let sMid : ℝ × ℝ := ((1 / 2 : ℝ), fourGroupV1MergedSlope q hq)
  let sSD : ℝ × ℝ := ((1 / 4 : ℝ), fourGroupV1CondSlope q hq .SD)
  let vCO := uHat .CO
  let vMid := uHat .ST
  let vSD := uHat .SD
  if vCO ≥ vMid ∧ vCO ≥ vSD then
    if vMid ≥ vSD then [sCO, sMid, sSD] else [sCO, sSD, sMid]
  else if vMid ≥ vCO ∧ vMid ≥ vSD then
    if vCO ≥ vSD then [sMid, sCO, sSD] else [sMid, sSD, sCO]
  else
    if vCO ≥ vMid then [sSD, sCO, sMid] else [sSD, sMid, sCO]

theorem fourGroupThreeBlockSegments_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (uHat : ResponseCategory → ℝ) :
    fourGroupThreeBlockSegments q hq uHat =
      let sCO : ℝ × ℝ := ((1 / 4 : ℝ), fourGroupV1CondSlope q hq .CO)
      let sMid : ℝ × ℝ := ((1 / 2 : ℝ), fourGroupV1MergedSlope q hq)
      let sSD : ℝ × ℝ := ((1 / 4 : ℝ), fourGroupV1CondSlope q hq .SD)
      let vCO := uHat .CO
      let vMid := uHat .ST
      let vSD := uHat .SD
      if vCO ≥ vMid ∧ vCO ≥ vSD then
        if vMid ≥ vSD then [sCO, sMid, sSD] else [sCO, sSD, sMid]
      else if vMid ≥ vCO ∧ vMid ≥ vSD then
        if vCO ≥ vSD then [sMid, sCO, sSD] else [sMid, sSD, sCO]
      else
        if vCO ≥ vMid then [sSD, sCO, sMid] else [sSD, sMid, sCO] := rfl

/-- 4-piece expected `V_1` uplift curve segments (`CO`, `ST`, `LC`, `SD`) ordered by a
distinguishing ranking `ord : Fin 4 → ResponseCategory`. -/
def fourGroupFourBlockSegments (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) : List (ℝ × ℝ) :=
  [ ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 0)),
    ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 1)),
    ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 2)),
    ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 3)) ]

theorem fourGroupFourBlockSegments_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) :
    fourGroupFourBlockSegments q hq ord =
      [ ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 0)),
        ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 1)),
        ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 2)),
        ((1 / 4 : ℝ), fourGroupV1CondSlope q hq (ord 3)) ] := rfl

/-- Expected `V_1` AUNUC for a 3-piece non-distinguishing model `uHat` (with `uHat .ST = uHat .LC`)
under the 4-group observational measure `fourGroupObsMeasure q hq`. -/
def fourGroupV1AUNUC (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1)
    (uHat : ResponseCategory → ℝ) : ℝ :=
  piecewiseLinearBlockAUNUC (fourGroupThreeBlockSegments q hq uHat) 0

theorem fourGroupV1AUNUC_def (q : ResponseCategory → ℝ) (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1)
    (uHat : ResponseCategory → ℝ) :
    fourGroupV1AUNUC q hq uHat =
      piecewiseLinearBlockAUNUC (fourGroupThreeBlockSegments q hq uHat) 0 := rfl

/-- Expected `V_1` $\Delta\mathrm{AUNUC}$ for a 3-piece non-distinguishing model `uHat`. -/
def fourGroupV1DeltaAUNUC (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (uHat : ResponseCategory → ℝ) : ℝ :=
  fourGroupV1AUNUC q hq uHat -
    piecewiseLinearEndHeight (fourGroupThreeBlockSegments q hq uHat) 0 / 2

theorem fourGroupV1DeltaAUNUC_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (uHat : ResponseCategory → ℝ) :
    fourGroupV1DeltaAUNUC q hq uHat =
      fourGroupV1AUNUC q hq uHat -
        piecewiseLinearEndHeight (fourGroupThreeBlockSegments q hq uHat) 0 / 2 := rfl

/-- Expected `V_1` AUNUC for a 4-piece distinguishing ranking `ord : Fin 4 → ResponseCategory`. -/
def fourGroupV1AUNUCDist (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) : ℝ :=
  piecewiseLinearBlockAUNUC (fourGroupFourBlockSegments q hq ord) 0

theorem fourGroupV1AUNUCDist_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) :
    fourGroupV1AUNUCDist q hq ord =
      piecewiseLinearBlockAUNUC (fourGroupFourBlockSegments q hq ord) 0 := rfl

/-- Expected `V_1` $\Delta\mathrm{AUNUC}$ for a 4-piece distinguishing ranking `ord`. -/
def fourGroupV1DeltaAUNUCDist (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) : ℝ :=
  fourGroupV1AUNUCDist q hq ord -
    piecewiseLinearEndHeight (fourGroupFourBlockSegments q hq ord) 0 / 2

theorem fourGroupV1DeltaAUNUCDist_def (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) (ord : Fin 4 → ResponseCategory) :
    fourGroupV1DeltaAUNUCDist q hq ord =
      fourGroupV1AUNUCDist q hq ord -
        piecewiseLinearEndHeight (fourGroupFourBlockSegments q hq ord) 0 / 2 := rfl

/-- Integer encoding of the $V_1$ step rule for decidable finite-dataset computations. -/
def v1IntB (b1 b2 : Bool) : ℤ := if b1 then (if b2 then 1 else -1) else 0

theorem v1IntB_def (b1 b2 : Bool) :
    v1IntB b1 b2 = if b1 then (if b2 then 1 else -1) else 0 := rfl

theorem v1Step_eq_v1IntB (b1 b2 : Bool) : v1Step b1 b2 = ((v1IntB b1 b2 : ℤ) : ℝ) := by
  cases b1 <;> cases b2 <;> simp [v1IntB]

private theorem integral_v1Step_fourGroupObsMeasure (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ p, v1Step (catOutcome p.1 p.2) p.2 ∂(fourGroupObsMeasure q hq) =
      (q .CO + 2 * q .ST + q .SD - 2) / 4 := by
  rw [integral_fourGroupObsMeasure, Fintype.sum_prod_type, sum_responseCategory]
  simp only [Fintype.sum_bool, fourGroupAtomProb, catOutcome_CO, catOutcome_ST,
    catOutcome_LC, catOutcome_SD, Bool.not_false, Bool.not_true,
    v1Step_false_false, v1Step_false_true, v1Step_true_false, v1Step_true_true,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- Helper evaluating a 3-block piecewise-linear AUNUC explicitly. -/
theorem piecewiseLinearBlockAUNUC_three (w₁ s₁ w₂ s₂ w₃ s₃ : ℝ) :
    piecewiseLinearBlockAUNUC [(w₁, s₁), (w₂, s₂), (w₃, s₃)] 0 =
      w₁ ^ 2 * s₁ / 2 + w₂ * (w₁ * s₁ + w₂ * s₂ / 2) +
        w₃ * (w₁ * s₁ + w₂ * s₂ + w₃ * s₃ / 2) := by
  simp [piecewiseLinearBlockAUNUC]; ring

/-- Helper evaluating a 4-block piecewise-linear AUNUC explicitly. -/
theorem piecewiseLinearBlockAUNUC_four (s₀ s₁ s₂ s₃ : ℝ) :
    piecewiseLinearBlockAUNUC
        [(1 / 4, s₀), (1 / 4, s₁), (1 / 4, s₂), (1 / 4, s₃)] 0 =
      (7 * s₀ + 5 * s₁ + 3 * s₂ + s₃) / 32 := by
  simp [piecewiseLinearBlockAUNUC]; ring

/-- Helper evaluating the terminal height of 3-block segments. -/
theorem piecewiseLinearEndHeight_three (w₁ s₁ w₂ s₂ w₃ s₃ : ℝ) :
    piecewiseLinearEndHeight [(w₁, s₁), (w₂, s₂), (w₃, s₃)] 0 =
      w₁ * s₁ + w₂ * s₂ + w₃ * s₃ := by
  simp [piecewiseLinearEndHeight]

/-- Helper evaluating the terminal height of 4-block segments. -/
theorem piecewiseLinearEndHeight_four (s₀ s₁ s₂ s₃ : ℝ) :
    piecewiseLinearEndHeight [(1 / 4, s₀), (1 / 4, s₁), (1 / 4, s₂), (1 / 4, s₃)] 0 =
      (s₀ + s₁ + s₂ + s₃) / 4 := by
  simp [piecewiseLinearEndHeight]
  ring

theorem fourGroupThreeBlockSegments_catITE (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1) :
    fourGroupThreeBlockSegments q hq catITE =
      [(1 / 4, fourGroupV1CondSlope q hq .CO), (1 / 2, fourGroupV1MergedSlope q hq),
        (1 / 4, fourGroupV1CondSlope q hq .SD)] := by
  rw [fourGroupThreeBlockSegments]
  have h1 : catITE .CO ≥ catITE .ST ∧ catITE .CO ≥ catITE .SD := by
    simp only [catITE_CO, catITE_ST, catITE_SD]; constructor <;> norm_num
  have h2 : catITE .ST ≥ catITE .SD := by
    simp only [catITE_ST, catITE_SD]; norm_num
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
    ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim)]

/-- Under observational treatment probabilities
$q_{\mathrm{CO}} = 1/4, q_{\mathrm{ST}} = 5/6, q_{\mathrm{LC}} = 5/12, q_{\mathrm{SD}} = 1/2$ and
the imperfect non-distinguishing model $\widehat{u}_n(\mathrm{CO}) = 0$,
$\widehat{u}_n(\mathrm{ST}) = \widehat{u}_n(\mathrm{LC}) = 1$, $\widehat{u}_n(\mathrm{SD}) = -1$:
1. The marginal treatment rate is balanced (`1 / 2`), yet `fourGroupObsMeasure` is non-RCT;
2. The true uplift curve (`catITE`) breaks concavity (`1/4 < 1/3` between `CO` and `ST+LC`);
3. Both `fourGroupV1AUNUC` (`17 / 128 > 47 / 384`) and `fourGroupV1DeltaAUNUC`
(`31 / 384 > 9 / 128`) strictly prefer $\widehat{u}_n$ over the true uplift `catITE`. -/
theorem toyExample1_nonRCT_inversion :
    let q : ResponseCategory → ℝ := fun
      | .CO => 1 / 4
      | .ST => 5 / 6
      | .LC => 5 / 12
      | .SD => 1 / 2
    have hq : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1 := fun c ↦ by cases c <;> constructor <;> norm_num
    let uHatN : ResponseCategory → ℝ := fun
      | .CO => 0
      | .ST => 1
      | .LC => 1
      | .SD => -1
    (fourGroupObsMeasure q hq).real {p | p.2 = true} = 1 / 2 ∧
      fourGroupV1CondSlope q hq .CO < fourGroupV1MergedSlope q hq ∧
      fourGroupV1AUNUC q hq catITE = 47 / 384 ∧
      fourGroupV1AUNUC q hq uHatN = 17 / 128 ∧
      fourGroupV1AUNUC q hq catITE < fourGroupV1AUNUC q hq uHatN ∧
      fourGroupV1DeltaAUNUC q hq catITE < fourGroupV1DeltaAUNUC q hq uHatN := by
  intro q hq uHatN
  have hslopes := fourGroupV1CondSlope_eq q hq
  have hmerged := fourGroupV1MergedSlope_eq q hq
  have hsCO : fourGroupV1CondSlope q hq .CO = 1 / 4 := by simpa [q] using hslopes.1
  have hsSD : fourGroupV1CondSlope q hq .SD = -1 / 2 := by
    have h := hslopes.2.2.2; simp [q] at h; linarith
  have hsMid : fourGroupV1MergedSlope q hq = 1 / 3 := by
    rw [hmerged]; simp [q]; norm_num
  have hm_bal : (fourGroupObsMeasure q hq).real {p | p.2 = true} = 1 / 2 := by
    rw [fourGroupObsMeasure_marginal_treat]; simp [q]; norm_num
  have hseg_true := fourGroupThreeBlockSegments_catITE q hq
  have hseg_hat : fourGroupThreeBlockSegments q hq uHatN =
      [(1 / 2, fourGroupV1MergedSlope q hq), (1 / 4, fourGroupV1CondSlope q hq .CO),
        (1 / 4, fourGroupV1CondSlope q hq .SD)] := by
    rw [fourGroupThreeBlockSegments]
    have h1 : ¬ (uHatN .CO ≥ uHatN .ST ∧ uHatN .CO ≥ uHatN .SD) := by
      dsimp only [uHatN]; norm_num
    have h2 : uHatN .ST ≥ uHatN .CO ∧ uHatN .ST ≥ uHatN .SD := by
      dsimp only [uHatN]; constructor <;> norm_num
    have h3 : uHatN .CO ≥ uHatN .SD := by
      dsimp only [uHatN]; norm_num
    rw [ite_eq_right h1, ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h3).elim)]
  have ha_true : fourGroupV1AUNUC q hq catITE = 47 / 384 := by
    rw [fourGroupV1AUNUC, hseg_true, piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    norm_num
  have ha_hat : fourGroupV1AUNUC q hq uHatN = 17 / 128 := by
    rw [fourGroupV1AUNUC, hseg_hat, piecewiseLinearBlockAUNUC_three, hsCO, hsMid, hsSD]
    norm_num
  have hd_true : fourGroupV1DeltaAUNUC q hq catITE = 9 / 128 := by
    rw [fourGroupV1DeltaAUNUC, ha_true, hseg_true, piecewiseLinearEndHeight_three, hsCO,
      hsMid, hsSD]
    norm_num
  have hd_hat : fourGroupV1DeltaAUNUC q hq uHatN = 31 / 384 := by
    rw [fourGroupV1DeltaAUNUC, ha_hat, hseg_hat, piecewiseLinearEndHeight_three, hsCO, hsMid, hsSD]
    norm_num
  refine ⟨hm_bal, ?_, ha_true, ha_hat, ?_, ?_⟩
  · rw [hsCO, hsMid]; norm_num
  · linarith
  · linarith

private def catOut48 (m : ℕ) : Bool :=
  if m < 12 then decide (m < 3)
  else if m < 24 then true
  else if m < 36 then false
  else decide (42 ≤ m)

private def t48 (m : ℕ) : Bool :=
  if m < 12 then decide (m < 3)
  else if m < 24 then decide (m < 22)
  else if m < 36 then decide (m < 29)
  else decide (m < 42)

private def σ48 (m : ℕ) : ℕ :=
  if m < 24 then m + 12 else if m < 36 then m - 24 else m

/-- Prefix-sum and trapezoidal-sum accumulator `(∑_{i<k} g i, ∑_{k<n} (p_k + p_{k+1}))`
used for fast kernel evaluation of finite empirical `AUNUC` comparisons. -/
def trapSumAux (g : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let (p, acc) := trapSumAux g k
    let p' := p + g k
    (p', acc + (p + p'))

theorem trapSumAux_fst (g : ℕ → ℤ) (k : ℕ) :
    (trapSumAux g k).1 = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trapSumAux, ih, Finset.sum_range_succ]

theorem trapSumAux_snd (g : ℕ → ℤ) (n : ℕ) :
    (trapSumAux g n).2 =
      ∑ k ∈ Finset.range n,
        ((∑ i ∈ Finset.range k, g i) + (∑ i ∈ Finset.range (k + 1), g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trapSumAux, ih, trapSumAux_fst, Finset.sum_range_succ]

theorem sum_filter_lt_eq_range {N : ℕ} (hN : 0 < N) (f : Fin N → ℤ) (g : ℕ → ℤ)
    (hfg : ∀ i : Fin N, f i = g i.1) {k : ℕ} (hk : k ≤ N) :
    (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k), f i) =
      ∑ m ∈ Finset.range k, g m := by
  have hmem : ∀ m ∈ Finset.range k, m < N := fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hk
  refine Finset.sum_nbij' (fun i ↦ i.1) (fun m ↦ if hm : m < N then ⟨m, hm⟩ else ⟨0, hN⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro m hm
    have hmN := hmem m hm
    simp only [hmN, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range.mp hm]
  · intro i hi
    have hiN : i.1 < N := i.2
    simp only [hiN, ↓reduceDIte, Fin.eta]
  · intro m hm
    have hmN := hmem m hm
    simp [hmN]
  · intro i _
    exact hfg i

/-- Explicit finite $N = 48$ observational dataset (`12` units per category, realized outcomes
`y i = catOutcome (x i) (t i)`, overall 50% treatment balance `24 / 48` with category treated
counts `3, 10, 5, 6`, and non-distinguishing model `uHatN .ST = uHatN .LC`) for which sorting by
`uHatN` achieves strictly higher `empiricalAUNUC` and `deltaAUNUC` than sorting by `catITE` under
`IsDecreasingScorePerm`. -/
theorem exists_finite_dataset_toyExample1_inversion :
    ∃ (x : Fin 48 → ResponseCategory) (t y : Fin 48 → Bool)
      (ϕTrue ϕHat : Equiv.Perm (Fin 48)) (uHatN : ResponseCategory → ℝ),
      (∀ i : Fin 48, y i = catOutcome (x i) (t i)) ∧
      uHatN .ST = uHatN .LC ∧
      (∀ c : ResponseCategory, (Finset.univ.filter fun i : Fin 48 ↦ x i = c).card = 12) ∧
      (Finset.univ.filter fun i : Fin 48 ↦ x i = .CO ∧ t i = true).card = 3 ∧
      (Finset.univ.filter fun i : Fin 48 ↦ x i = .ST ∧ t i = true).card = 10 ∧
      (Finset.univ.filter fun i : Fin 48 ↦ x i = .LC ∧ t i = true).card = 5 ∧
      (Finset.univ.filter fun i : Fin 48 ↦ x i = .SD ∧ t i = true).card = 6 ∧
      (Finset.univ.filter fun i : Fin 48 ↦ t i = true).card = 24 ∧
      IsDecreasingScorePerm catITE x ϕTrue ∧
      IsDecreasingScorePerm uHatN x ϕHat ∧
      empiricalAUNUC 48 ϕTrue y t < empiricalAUNUC 48 ϕHat y t ∧
      deltaAUNUC 48 ϕTrue y t < deltaAUNUC 48 ϕHat y t := by
  let x : Fin 48 → ResponseCategory := fun i ↦
    if i.1 < 12 then .CO else if i.1 < 24 then .ST else if i.1 < 36 then .LC else .SD
  let t : Fin 48 → Bool := fun i ↦
    if i.1 < 12 then decide (i.1 < 3)
    else if i.1 < 24 then decide (i.1 < 22)
    else if i.1 < 36 then decide (i.1 < 29)
    else decide (i.1 < 42)
  let y : Fin 48 → Bool := fun i ↦ catOutcome (x i) (t i)
  let uHatN : ResponseCategory → ℝ := fun
    | .CO => 0
    | .ST => 1
    | .LC => 1
    | .SD => -1
  let ϕTrue : Equiv.Perm (Fin 48) := Equiv.refl (Fin 48)
  let σ : Fin 48 → Fin 48 := fun i ↦
    if h1 : i.1 < 24 then ⟨i.1 + 12, by omega⟩
    else if h2 : i.1 < 36 then ⟨i.1 - 24, by omega⟩
    else i
  let σInv : Fin 48 → Fin 48 := fun i ↦
    if h1 : i.1 < 12 then ⟨i.1 + 24, by omega⟩
    else if h2 : i.1 < 36 then ⟨i.1 - 12, by omega⟩
    else i
  have hσL : Function.LeftInverse σInv σ := by
    intro i; ext
    dsimp only [σ, σInv]
    by_cases h24 : i.1 < 24
    · have h12 : ¬ i.1 + 12 < 12 := by omega
      have h36 : i.1 + 12 < 36 := by omega
      simp [h24, h12, h36]
    · by_cases h36 : i.1 < 36
      · have h12 : i.1 - 24 < 12 := by omega
        simp [h24, h36, h12]
        omega
      · have h12 : ¬ i.1 < 12 := by omega
        simp [h24, h36, h12]
  have hσR : Function.RightInverse σInv σ := by
    intro i; ext
    dsimp only [σ, σInv]
    by_cases h12 : i.1 < 12
    · have h24' : ¬ i.1 + 24 < 24 := by omega
      have h36' : i.1 + 24 < 36 := by omega
      simp [h12, h24', h36']
    · by_cases h36 : i.1 < 36
      · have h24 : i.1 - 12 < 24 := by omega
        simp [h12, h36, h24]
        omega
      · have h24 : ¬ i.1 < 24 := by omega
        simp [h12, h36, h24]
  let ϕHat : Equiv.Perm (Fin 48) := ⟨σ, σInv, hσL, hσR⟩
  have hdecTrue : IsDecreasingScorePerm catITE x ϕTrue := by
    intro i j hij
    change catITE (x j) ≤ catITE (x i)
    have hlt : i.1 < j.1 := hij
    have hc (k : Fin 48) :
        catITE (x k) = if k.1 < 12 then 1 else if k.1 < 36 then 0 else -1 := by
      dsimp only [x]
      by_cases h12 : k.1 < 12
      · simp [h12]
      · by_cases h24 : k.1 < 24
        · have hk36 : k.1 < 36 := by omega
          simp [h12, h24, hk36]
        · by_cases h36 : k.1 < 36
          · simp [h12, h24, h36]
          · simp [h12, h24, h36]
    rw [hc i, hc j]
    split_ifs <;> linarith
  have hdecHat : IsDecreasingScorePerm uHatN x ϕHat := by
    intro i j hij
    change uHatN (x (σ j)) ≤ uHatN (x (σ i))
    have hlt : i.1 < j.1 := hij
    have hu (k : Fin 48) :
        uHatN (x (σ k)) = if k.1 < 24 then 1 else if k.1 < 36 then 0 else -1 := by
      dsimp only [σ, x]
      by_cases h24 : k.1 < 24
      · by_cases h12 : k.1 < 12
        · have h12' : ¬ k.1 + 12 < 12 := by omega
          have h24' : k.1 + 12 < 24 := by omega
          simp [h24, h12', h24', uHatN]
        · have h12' : ¬ k.1 + 12 < 12 := by omega
          have h24' : ¬ k.1 + 12 < 24 := by omega
          have h36' : k.1 + 12 < 36 := by omega
          simp [h24, h12', h24', h36', uHatN]
      · by_cases h36 : k.1 < 36
        · have h12' : k.1 - 24 < 12 := by omega
          simp [h24, h36, h12', uHatN]
        · have h12' : ¬ k.1 < 12 := by omega
          simp [h24, h36, h12', uHatN]
    rw [hu i, hu j]
    split_ifs <;> linarith
  have hv1Int_cast (b1 b2 : Bool) : v1Step b1 b2 = ((v1IntB b1 b2 : ℤ) : ℝ) := by
    cases b1 <;> cases b2 <;> simp [v1IntB]
  have hwt (i : Fin 48) :
      v1IntB (y (ϕTrue i)) (t (ϕTrue i)) = v1IntB (catOut48 i.1) (t48 i.1) := by
    dsimp only [y, x, t, ϕTrue, Equiv.refl_apply, catOut48, t48]
    by_cases h12 : i.1 < 12
    · simp [h12]
    · by_cases h24 : i.1 < 24
      · simp [h12, h24]
      · by_cases h36 : i.1 < 36
        · simp [h12, h24, h36]
        · have hnot : (!decide (i.1 < 42)) = decide (42 ≤ i.1) := by
            cases hdec : decide (i.1 < 42) <;> simp_all
          simp [h12, h24, h36, hnot]
  have hwh (i : Fin 48) :
      v1IntB (y (ϕHat i)) (t (ϕHat i)) = v1IntB (catOut48 (σ48 i.1)) (t48 (σ48 i.1)) := by
    have hσ_val : (ϕHat i).1 = σ48 i.1 := by
      change (σ i).1 = σ48 i.1
      dsimp only [σ, σ48]
      split_ifs <;> rfl
    dsimp only [y, x, t, catOut48, t48]
    rw [hσ_val]
    by_cases h12 : σ48 i.1 < 12
    · simp [h12]
    · by_cases h24 : σ48 i.1 < 24
      · simp [h12, h24]
      · by_cases h36 : σ48 i.1 < 36
        · simp [h12, h24, h36]
        · have hnot : (!decide (σ48 i.1 < 42)) = decide (42 ≤ σ48 i.1) := by
            cases hdec : decide (σ48 i.1 < 42) <;> simp_all
          simp [h12, h24, h36, hnot]
  have haux_cmp :
      (trapSumAux (fun m ↦ v1IntB (catOut48 m) (t48 m)) 48).2 <
        (trapSumAux (fun m ↦ v1IntB (catOut48 (σ48 m)) (t48 (σ48 m))) 48).2 := by
    decide
  have haux_end :
      (trapSumAux (fun m ↦ v1IntB (catOut48 m) (t48 m)) 48).1 =
        (trapSumAux (fun m ↦ v1IntB (catOut48 (σ48 m)) (t48 (σ48 m))) 48).1 := by
    decide
  have hsum_cmp :
      (∑ k ∈ Finset.range 48,
          ((∑ i ∈ Finset.range k, v1IntB (catOut48 i) (t48 i)) +
           (∑ i ∈ Finset.range (k + 1), v1IntB (catOut48 i) (t48 i)))) <
        (∑ k ∈ Finset.range 48,
          ((∑ i ∈ Finset.range k, v1IntB (catOut48 (σ48 i)) (t48 (σ48 i))) +
           (∑ i ∈ Finset.range (k + 1), v1IntB (catOut48 (σ48 i)) (t48 (σ48 i))))) := by
    rw [← trapSumAux_snd, ← trapSumAux_snd]
    exact haux_cmp
  have hsum_end :
      (∑ i ∈ Finset.range 48, v1IntB (catOut48 i) (t48 i)) =
        (∑ i ∈ Finset.range 48, v1IntB (catOut48 (σ48 i)) (t48 (σ48 i))) := by
    rw [← trapSumAux_fst, ← trapSumAux_fst]
    exact haux_end
  have hsumV1_true {k : ℕ} (hk : k ≤ 48) :
      empiricalV1 48 ϕTrue y t k =
        (1 / (48 : ℝ)) * ((∑ i ∈ Finset.range k, v1IntB (catOut48 i) (t48 i) : ℤ) : ℝ) := by
    rw [empiricalV1_def]
    congr 1
    have hs : (∑ i ∈ (Finset.univ : Finset (Fin 48)).filter (fun i ↦ i.1 < k),
        v1Step (y (ϕTrue i)) (t (ϕTrue i))) =
        ((∑ i ∈ (Finset.univ : Finset (Fin 48)).filter (fun i ↦ i.1 < k),
          v1IntB (y (ϕTrue i)) (t (ϕTrue i)) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ hv1Int_cast _ _
    rw [hs, sum_filter_lt_eq_range (by omega) _ (fun m ↦ v1IntB (catOut48 m) (t48 m)) hwt hk]
  have hsumV1_hat {k : ℕ} (hk : k ≤ 48) :
      empiricalV1 48 ϕHat y t k =
        (1 / (48 : ℝ)) *
          ((∑ i ∈ Finset.range k, v1IntB (catOut48 (σ48 i)) (t48 (σ48 i)) : ℤ) : ℝ) := by
    rw [empiricalV1_def]
    congr 1
    have hs : (∑ i ∈ (Finset.univ : Finset (Fin 48)).filter (fun i ↦ i.1 < k),
        v1Step (y (ϕHat i)) (t (ϕHat i))) =
        ((∑ i ∈ (Finset.univ : Finset (Fin 48)).filter (fun i ↦ i.1 < k),
          v1IntB (y (ϕHat i)) (t (ϕHat i)) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ hv1Int_cast _ _
    rw [hs, sum_filter_lt_eq_range (by omega) _
      (fun m ↦ v1IntB (catOut48 (σ48 m)) (t48 (σ48 m))) hwh hk]
  have ha_lt : empiricalAUNUC 48 ϕTrue y t < empiricalAUNUC 48 ϕHat y t := by
    rw [empiricalAUNUC_eq_trapezoidal (by norm_num), empiricalAUNUC_eq_trapezoidal (by norm_num)]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    have hL : (∑ k ∈ Finset.range 48,
        (empiricalV1 48 ϕTrue y t k + empiricalV1 48 ϕTrue y t (k + 1))) =
        (1 / (48 : ℝ)) *
          ((∑ k ∈ Finset.range 48,
            ((∑ i ∈ Finset.range k, v1IntB (catOut48 i) (t48 i)) +
             (∑ i ∈ Finset.range (k + 1), v1IntB (catOut48 i) (t48 i))) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hsumV1_true hk.le, hsumV1_true hk, ← mul_add]
      push_cast; rfl
    have hR : (∑ k ∈ Finset.range 48,
        (empiricalV1 48 ϕHat y t k + empiricalV1 48 ϕHat y t (k + 1))) =
        (1 / (48 : ℝ)) *
          ((∑ k ∈ Finset.range 48,
            ((∑ i ∈ Finset.range k, v1IntB (catOut48 (σ48 i)) (t48 (σ48 i))) +
             (∑ i ∈ Finset.range (k + 1), v1IntB (catOut48 (σ48 i)) (t48 (σ48 i)))) : ℤ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hsumV1_hat hk.le, hsumV1_hat hk, ← mul_add]
      push_cast; rfl
    rw [hL, hR]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    exact_mod_cast hsum_cmp
  have hend : empiricalV1 48 ϕTrue y t 48 = empiricalV1 48 ϕHat y t 48 := by
    rw [hsumV1_true le_rfl, hsumV1_hat le_rfl, hsum_end]
  have hd_lt : deltaAUNUC 48 ϕTrue y t < deltaAUNUC 48 ϕHat y t := by
    rw [deltaAUNUC_eq_sub_half (by norm_num), deltaAUNUC_eq_sub_half (by norm_num), hend]
    linarith
  have hcat_card :
      ∀ c : ResponseCategory, (Finset.univ.filter fun i : Fin 48 ↦ x i = c).card = 12 := by
    intro c; cases c <;> decide
  exact ⟨x, t, y, ϕTrue, ϕHat, uHatN, fun _ ↦ rfl, rfl, hcat_card,
    by decide, by decide, by decide, by decide, by decide, hdecTrue, hdecHat, ha_lt, hd_lt⟩

/-- Inverse-propensity weighting under non-RCT confounding: when $q(c) \in (0, 1)$ for all $c$,
weighting the `v1Step` increment by $1 / P(t \mid c)$ (`if t then q c else 1 - q c`) recovers the
exact true CATE slopes `(1, 0, 0, -1)` across all four groups (with pooled `{ST, LC}` slope `0`)
and makes `(CO, ST, LC, SD)` globally optimal across all 4-block injective rankings
`ord : Fin 4 → ResponseCategory`. -/
theorem fourGroupIPS_slopes_and_global_optimality (q : ResponseCategory → ℝ)
    (hq : ∀ c, q c ∈ Set.Ioo (0 : ℝ) 1) :
    let hqIcc : ∀ c, q c ∈ Set.Icc (0 : ℝ) 1 := fun c ↦ Set.Ioo_subset_Icc_self (hq c)
    let μ := fourGroupObsMeasure q hqIcc
    let ipsSlope (c : ResponseCategory) : ℝ :=
      4 * ∫ p in {p | p.1 = c},
        v1Step (catOutcome p.1 p.2) p.2 / (if p.2 then q p.1 else 1 - q p.1) ∂μ
    let ipsMergedSlope : ℝ :=
      2 * ∫ p in {p | p.1 = .ST ∨ p.1 = .LC},
        v1Step (catOutcome p.1 p.2) p.2 / (if p.2 then q p.1 else 1 - q p.1) ∂μ
    (∀ c, ipsSlope c = catITE c) ∧ ipsMergedSlope = 0 ∧
      (∀ ord : Fin 4 → ResponseCategory, Function.Injective ord →
        piecewiseLinearBlockAUNUC
            [(1 / 4, ipsSlope (ord 0)), (1 / 4, ipsSlope (ord 1)),
              (1 / 4, ipsSlope (ord 2)), (1 / 4, ipsSlope (ord 3))] 0 ≤
          piecewiseLinearBlockAUNUC
            [(1 / 4, ipsSlope .CO), (1 / 4, ipsSlope .ST),
              (1 / 4, ipsSlope .LC), (1 / 4, ipsSlope .SD)] 0) := by
  intro hqIcc μ ipsSlope ipsMergedSlope
  have hcomp (c : ResponseCategory) :
      ipsSlope c =
        4 * ∑ p : ResponseCategory × Bool,
          fourGroupAtomProb q p *
            ({p' : ResponseCategory × Bool | p'.1 = c}.indicator
              (fun p' ↦ v1Step (catOutcome p'.1 p'.2) p'.2 /
                (if p'.2 then q p'.1 else 1 - q p'.1)) p) := by
    dsimp only [ipsSlope, μ]
    rw [← integral_indicator .of_discrete, integral_fourGroupObsMeasure]
  have hslopes : ∀ c, ipsSlope c = catITE c := fun c ↦ by
    have hq0 : q c ≠ 0 := (hq c).1.ne'
    have hq1 : 1 - q c ≠ 0 := sub_ne_zero.mpr (hq c).2.ne'
    rw [hcomp c, Fintype.sum_prod_type, sum_responseCategory]
    cases c <;> simp [fourGroupAtomProb, Set.indicator] <;>
      field_simp [hq0, hq1]; ring
  have hmerged : ipsMergedSlope = 0 := by
    dsimp only [ipsMergedSlope, μ]
    rw [← integral_indicator .of_discrete, integral_fourGroupObsMeasure,
      Fintype.sum_prod_type, sum_responseCategory]
    have hqST0 : q .ST ≠ 0 := (hq .ST).1.ne'
    have hqST1 : 1 - q .ST ≠ 0 := sub_ne_zero.mpr (hq .ST).2.ne'
    simp [fourGroupAtomProb, Set.indicator]
    field_simp [hqST0, hqST1]; ring
  refine ⟨hslopes, hmerged, fun ord hinj ↦ ?_⟩
  simp_rw [hslopes]
  rw [piecewiseLinearBlockAUNUC_four, piecewiseLinearBlockAUNUC_four]
  have hcard : Fintype.card ResponseCategory = 4 := by
    rw [Fintype.card_eq_sum_ones, sum_responseCategory]
  have hsum_eq : catITE (ord 0) + catITE (ord 1) + catITE (ord 2) + catITE (ord 3) = 0 := by
    have hbij : Function.Bijective ord := (Fintype.bijective_iff_injective_and_card ord).mpr
      ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
    let e : Fin 4 ≃ ResponseCategory := Equiv.ofBijective ord hbij
    have hs := Fintype.sum_equiv e (fun i ↦ catITE (ord i)) catITE fun _ ↦ rfl
    rw [Fin.sum_univ_four, sum_responseCategory] at hs
    simp only [catITE_CO, catITE_ST, catITE_LC, catITE_SD] at hs
    linarith
  have hbound : ∀ c : ResponseCategory, -1 ≤ catITE c ∧ catITE c ≤ 1 := fun c ↦ by
    cases c <;> norm_num
  have h0_le : catITE (ord 0) ≤ 1 := (hbound (ord 0)).2
  have h3_ge : -1 ≤ catITE (ord 3) := (hbound (ord 3)).1
  have h01_le : catITE (ord 0) + catITE (ord 1) ≤ 1 := by
    by_contra hlt; push Not at hlt
    have h0_eq : catITE (ord 0) = 1 := by
      rcases (show catITE (ord 0) = 1 ∨ catITE (ord 0) = 0 ∨ catITE (ord 0) = -1 by
        cases ord 0 <;> simp) with h | h | h <;> linarith [(hbound (ord 1)).2]
    have h1_eq : catITE (ord 1) = 1 := by
      rcases (show catITE (ord 1) = 1 ∨ catITE (ord 1) = 0 ∨ catITE (ord 1) = -1 by
        cases ord 1 <;> simp) with h | h | h <;> linarith
    have hord0 : ord 0 = .CO := by
      cases hc : ord 0 <;> simp only [hc, catITE_CO, catITE_ST, catITE_LC, catITE_SD] at h0_eq <;>
        first | rfl | norm_num at h0_eq
    have hord1 : ord 1 = .CO := by
      cases hc : ord 1 <;> simp only [hc, catITE_CO, catITE_ST, catITE_LC, catITE_SD] at h1_eq <;>
        first | rfl | norm_num at h1_eq
    have : (0 : Fin 4) = 1 := hinj (hord0.trans hord1.symm)
    exact Fin.zero_ne_one this
  have h_rhs : 7 * catITE .CO + 5 * catITE .ST + 3 * catITE .LC + catITE .SD = 6 := by
    simp; norm_num
  have h_lhs : 7 * catITE (ord 0) + 5 * catITE (ord 1) + 3 * catITE (ord 2) + catITE (ord 3) =
      2 * catITE (ord 0) + 2 * (catITE (ord 0) + catITE (ord 1)) - 2 * catITE (ord 3) +
        3 * (catITE (ord 0) + catITE (ord 1) + catITE (ord 2) + catITE (ord 3)) := by ring
  rw [h_rhs, h_lhs, hsum_eq]
  linarith

end FourGroupModel


end

end Papers.arxiv_2107_00537
