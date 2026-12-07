module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.CPELosses
public import Papers.arxiv_2106_09920.AlphaLoss
public import Papers.arxiv_2106_09920.PseudoInverseLink
public import Papers.arxiv_2106_09920.AlphaLinkApprox
public import Papers.arxiv_2106_09920.BoostingCore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Instantiations and Sharpness Counterexamples for `PilBoost` and `genBOOST`

Formalizes the concrete logistic instantiation of `genBOOST`, counterexamples refuting the
literal edge discrepancy display `(729)` and one-sided curvature assumption `(O2)`, unbounded
global second derivative of the `α`-loss surrogate for `α > 2`, and the band-local convergence
theorem `genBOOST_alphaLoss_band` for `α ≥ 2.7` with its concrete `α = 3` instantiation, from
Sypherd, Nock, and Sankar, *Being Properly Improper* (`arXiv:2106.09920v2`), under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2106_09920
open Filter Set
open scoped Topology

/-! ### Section 1: Two-class dataset helpers and logistic surrogate regularity -/

private def twoClassX (i : Fin 2) : Bool := i == 0
private def twoClassY (i : Fin 2) : Bool := i == 0
private def twoClassH (_ : ℕ) (z : Bool) : ℝ := if z then 1 else -1
private def twoClassWL (_ : Fin 2 → ℝ) : ℕ := 0

private lemma twoClass_mul (j : ℕ) (i : Fin 2) :
    labelSign (twoClassY i) * twoClassH j (twoClassX i) = 1 := by
  fin_cases i <;> simp [twoClassX, twoClassY, twoClassH]

private lemma twoClass_R : BoundedWeakClassifiers twoClassX twoClassH 1 := by
  rw [boundedWeakClassifiers_iff]; intro _ i; fin_cases i <;> simp [twoClassX, twoClassH]

private lemma twoClass_edge (w : Fin 2 → ℝ) (j : ℕ) :
    pilBoostUnnormEdge twoClassX w twoClassY twoClassH j = normalizedWeight w := by
  rw [pilBoostUnnormEdge_def, normalizedWeight_def]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, twoClass_mul, mul_one])

private lemma twoClass_wla {fInv : ℝ → ℝ} (hf : ∀ z, 0 < fInv z) (WL : (Fin 2 → ℝ) → ℕ)
    (a_f : ℝ) (T : ℕ) : WeakLearningAssumption twoClassX twoClassY twoClassH WL a_f fInv 1 1 T := by
  rw [weakLearningAssumption_iff]; intro t _; dsimp only
  set w := pilBoostWeights fInv twoClassX twoClassY
    (pilBoostRun twoClassX twoClassY twoClassH WL a_f fInv t).classifier
  have hp : 0 < normalizedWeight w := by
    rw [normalizedWeight_def]
    exact mul_pos (by norm_num) (Finset.sum_pos
      (fun i _ ↦ by dsimp only [w]; rw [pilBoostWeights_apply]; exact hf _) Finset.univ_nonempty)
  rw [normalizedEdge_def, twoClass_edge, div_self hp.ne', abs_one, mul_one]

private lemma twoClass_nw0 (fInv : ℝ → ℝ) (a_f : ℝ) :
    normalizedWeight (pilBoostWeights fInv twoClassX twoClassY
      (pilBoostRun twoClassX twoClassY twoClassH twoClassWL a_f fInv 0).classifier) = fInv 0 := by
  rw [normalizedWeight_def, Fin.sum_univ_two]; simp [pilBoostWeights_apply]; ring

private lemma twoClass_sum_sq_one (fInv : ℝ → ℝ) (a_f : ℝ) :
    ∑ t ∈ Finset.range 1, (normalizedWeight (pilBoostWeights fInv twoClassX twoClassY
      (pilBoostRun twoClassX twoClassY twoClassH twoClassWL a_f fInv t).classifier)) ^ 2 =
      fInv 0 ^ 2 := by
  rw [Finset.range_one, Finset.sum_singleton, twoClass_nw0]

private lemma twoClass_margin_one (fInv : ℝ → ℝ) (a_f : ℝ) (i : Fin 2) :
    labelSign (twoClassY i) *
      (pilBoostRun twoClassX twoClassY twoClassH twoClassWL a_f fInv 1).classifier (twoClassX i) =
      a_f * fInv 0 := by
  rw [pilBoostRun_succ, pilBoostStep_classifier_apply, pilBoostRun_zero, pilBoostInit_classifier]
  have hnw : pilBoostUnnormEdge twoClassX (pilBoostWeights fInv twoClassX twoClassY (fun _ ↦ 0))
      twoClassY twoClassH (twoClassWL (pilBoostWeights fInv twoClassX twoClassY (fun _ ↦ 0))) =
      fInv 0 := by
    rw [twoClass_edge, normalizedWeight_def, Fin.sum_univ_two]; simp [pilBoostWeights_apply]; ring
  rw [hnw]; dsimp only
  calc labelSign (twoClassY i) * (0 + a_f * fInv 0 * twoClassH _ (twoClassX i))
      = a_f * fInv 0 * (labelSign (twoClassY i) * twoClassH _ (twoClassX i)) := by ring
    _ = a_f * fInv 0 := by rw [twoClass_mul, mul_one]

private lemma twoClass_risk_one (F fInv : ℝ → ℝ) (a_f : ℝ) :
    empiricalSurrogateRisk F twoClassX twoClassY
      (pilBoostRun twoClassX twoClassY twoClassH twoClassWL a_f fInv 1).classifier =
      F (a_f * fInv 0) := by
  rw [empiricalSurrogateRisk_def, Fin.sum_univ_two, twoClass_margin_one, twoClass_margin_one]; ring

/-- Derivative of the log-loss surrogate `F(z) = log(1 + exp(-z))` equals `-Real.sigmoid (-z)`. -/
theorem hasDerivAt_surrogateLoss_alphaLoss_one (z : ℝ) :
    HasDerivAt (alphaLoss 1).surrogateLoss (-Real.sigmoid (-z)) z := by
  have hexp : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp (-w)) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_id z).neg.exp).const_add (1 : ℝ)
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have hlog := (hexp.log hpos.ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [← funext surrogateLoss_alphaLoss_one] at hlog; refine hlog.congr_deriv ?_
  rw [Real.sigmoid_def, neg_neg]; have h1 : 1 + Real.exp z ≠ 0 := by positivity
  field_simp [hpos.ne', h1]
  rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]

/-- The log-loss surrogate `(alphaLoss 1).surrogateLoss` is `C²` on `ℝ`. -/
theorem contDiff_surrogateLoss_alphaLoss_one : ContDiff ℝ 2 (alphaLoss 1).surrogateLoss := by
  rw [show (alphaLoss 1).surrogateLoss = fun z : ℝ ↦ Real.log (1 + Real.exp (-z)) from
    funext surrogateLoss_alphaLoss_one]
  exact (contDiff_const.add contDiff_id.neg.exp).log fun z ↦ by positivity

/-- The log-loss surrogate `(alphaLoss 1).surrogateLoss` is convex on `ℝ`. -/
theorem convexOn_surrogateLoss_alphaLoss_one : ConvexOn ℝ univ (alphaLoss 1).surrogateLoss :=
  CPELoss.convexOn_surrogateLoss (isWellBehaved_alphaLoss one_ne_zero)

/-- The log-loss surrogate `(alphaLoss 1).surrogateLoss` is non-increasing on `ℝ`. -/
theorem antitone_surrogateLoss_alphaLoss_one : Antitone (alphaLoss 1).surrogateLoss :=
  CPELoss.antitone_surrogateLoss (isWellBehaved_alphaLoss one_ne_zero)

/-- Exact second derivative of `(alphaLoss 1).surrogateLoss` at `z`. -/
theorem secondDeriv_surrogateLoss_alphaLoss_one_eq (z : ℝ) :
    deriv^[2] (alphaLoss 1).surrogateLoss z = Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) := by
  have hd : deriv (alphaLoss 1).surrogateLoss = fun w : ℝ ↦ -Real.sigmoid (-w) :=
    funext fun w ↦ (hasDerivAt_surrogateLoss_alphaLoss_one w).deriv
  change deriv (deriv (alphaLoss 1).surrogateLoss) z = _; rw [hd]
  exact (((Real.hasDerivAt_sigmoid (-z)).comp z (hasDerivAt_id z).neg).neg.congr_deriv
    (by ring)).deriv

/-- Global curvature bound `F''(z) ≤ 1 / 4` for the logistic surrogate loss. -/
theorem secondDeriv_surrogateLoss_alphaLoss_one_le (z : ℝ) :
    deriv^[2] (alphaLoss 1).surrogateLoss z ≤ 1 / 4 := by
  rw [secondDeriv_surrogateLoss_alphaLoss_one_eq]; nlinarith [sq_nonneg (Real.sigmoid (-z) - 1 / 2)]

/-- Logistic weights `fInv = Real.sigmoid` match `-F'` everywhere, giving `edgeDiscrepancy = 0`. -/
theorem satisfiesO1_surrogateLoss_alphaLoss_one {X : Type*} {m : ℕ} (x : Fin m → X)
    (y : Fin m → Bool) (h : ℕ → X → ℝ) (WL : (Fin m → ℝ) → ℕ) (a_f : ℝ) (T : ℕ) :
    SatisfiesO1 (alphaLoss 1).surrogateLoss Real.sigmoid x y h WL a_f 0 T := by
  rw [satisfiesO1_iff]; intro t _; dsimp only
  set cls := (pilBoostRun x y h WL a_f Real.sigmoid t).classifier
  set w := pilBoostWeights Real.sigmoid x y cls
  rw [edgeDiscrepancy_def, pilBoostUnnormEdge_def, zero_mul,
    show (∑ i : Fin m, labelSign (y i) * h (WL w) (x i) *
        (-deriv (alphaLoss 1).surrogateLoss (labelSign (y i) * cls (x i)))) =
      ∑ i : Fin m, w i * labelSign (y i) * h (WL w) (x i) from Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w]
        rw [(hasDerivAt_surrogateLoss_alphaLoss_one _).deriv, neg_neg, pilBoostWeights_apply]
        ring_nf,
    sub_self, abs_zero]

/-- Two-sided `(O2)` holds for `(alphaLoss 1).surrogateLoss` with `F''* = 1/4, a_f = 4, M = 1`. -/
theorem satisfiesO2_surrogateLoss_alphaLoss_one :
    SatisfiesO2 (alphaLoss 1).surrogateLoss (1 / 4) 4 1 0 0 :=
  (satisfiesO2_iff ..).mpr ⟨by norm_num, secondDeriv_surrogateLoss_alphaLoss_one_le,
    by norm_num, by norm_num⟩

private lemma monotone_sigmoid : Monotone Real.sigmoid :=
  monotone_of_deriv_nonneg (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) fun x ↦ by
    rw [(Real.hasDerivAt_sigmoid x).deriv]
    exact mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x))

private lemma surrogateLoss_one_nonneg (z : ℝ) : 0 ≤ (alphaLoss 1).surrogateLoss z := by
  rw [surrogateLoss_alphaLoss_one]; exact Real.log_nonneg (by linarith [Real.exp_pos (-z)])

/-- Joint non-vacuity of `genBOOST` on the concrete `m = 2` logistic witness (`F = log-loss`,
`fInv = sigmoid`, `M = 1`, `γ = 1`, `ζ = 0`, `π = 0`, `FppStar = 1 / 4`, `a_f = 4`, `T = 1`). -/
theorem nonvacuity_genBOOST_logistic :
    ∃ (X : Type) (m : ℕ) (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ)
      (WL : (Fin m → ℝ) → ℕ) (F fInv : ℝ → ℝ) (a_f M γ ζ π FppStar : ℝ) (T : ℕ),
      0 < m ∧ (∃ i₀ i₁ : Fin m, y i₀ = true ∧ y i₁ = false) ∧
      ContDiff ℝ 2 F ∧ ConvexOn ℝ univ F ∧ Antitone F ∧ (∀ z, 0 ≤ fInv z) ∧
      Monotone fInv ∧ BddBelow (Set.range F) ∧ 0 < M ∧ 0 < γ ∧ 0 < a_f ∧
      ζ ∈ Ico (0 : ℝ) 1 ∧ π ∈ Ico (0 : ℝ) 1 ∧ 0 < T ∧ BoundedWeakClassifiers x h M ∧
      WeakLearningAssumption x y h WL a_f fInv M γ T ∧ SatisfiesO1 F fInv x y h WL a_f ζ T ∧
      SatisfiesO2 F FppStar a_f M ζ π ∧
      empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier ≤ F (1 / 2) ∧
      (∀ θ ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < fInv (-θ) → iInf F < F θ →
        boostingRateConst FppStar γ ζ π * (F 0 - ((1 - ε) * iInf F + ε * F θ)) /
            (ε ^ 2 * (fInv (-θ)) ^ 2) ≤ (T : ℝ) →
          ∃ t ≤ T, empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv t).classifier θ ≤
            ε) ∧
      (∃ t ≤ T,
        empiricalMarginTailProb x y (pilBoostRun x y h WL a_f fInv t).classifier 0 ≤ 3 / 4) := by
  let F := (alphaLoss 1).surrogateLoss
  have hF_bdd : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact surrogateLoss_one_nonneg z⟩
  have hζ : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hWLA := twoClass_wla Real.sigmoid_pos twoClassWL 4 1
  have hO1 := satisfiesO1_surrogateLoss_alphaLoss_one twoClassX twoClassY twoClassH twoClassWL 4 1
  have hgb := genBOOST (by norm_num : (0 : ℕ) < 2) contDiff_surrogateLoss_alphaLoss_one
    convexOn_surrogateLoss_alphaLoss_one antitone_surrogateLoss_alphaLoss_one Real.sigmoid_nonneg
    (by norm_num) (by norm_num) (by norm_num) hζ hζ twoClass_R hWLA hO1
    satisfiesO2_surrogateLoss_alphaLoss_one (by norm_num : (0 : ℕ) < 1)
  have hQ : boostingRateConst (1 / 4) 1 0 0 = 1 / 2 := by rw [boostingRateConst_def]; norm_num
  have hsum : boostingRateConst (1 / 4) 1 0 0 * (F 0 - F (1 / 2)) ≤ ∑ t ∈ Finset.range 1,
      (normalizedWeight (pilBoostWeights Real.sigmoid twoClassX twoClassY (pilBoostRun
        twoClassX twoClassY twoClassH twoClassWL 4 Real.sigmoid t).classifier)) ^ 2 := by
    rw [hQ, twoClass_sum_sq_one, Real.sigmoid_zero]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (deriv F) (by norm_num : (0 : ℝ) < 1 / 2)
      contDiff_surrogateLoss_alphaLoss_one.continuous.continuousOn
      fun w _ ↦ (hasDerivAt_surrogateLoss_alphaLoss_one w).deriv ▸
        hasDerivAt_surrogateLoss_alphaLoss_one w
    rw [(hasDerivAt_surrogateLoss_alphaLoss_one c).deriv, sub_zero, eq_div_iff (by norm_num)] at hc
    nlinarith [Real.sigmoid_le_one (-c)]
  have hiInf_ge : 0 ≤ iInf F := le_ciInf surrogateLoss_one_nonneg
  have hiInf_lt : iInf F < F 0 := (ciInf_le hF_bdd 1).trans_lt <| by
    rw [show F 1 = Real.log (1 + Real.exp (-1)) from surrogateLoss_alphaLoss_one 1,
      show F 0 = Real.log (1 + Real.exp (-0)) from surrogateLoss_alphaLoss_one 0, neg_zero,
      Real.exp_zero]
    exact Real.log_lt_log (by positivity)
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
  have hiter0 : boostingRateConst (1 / 4) 1 0 0 * (F 0 - ((1 - (3 / 4 : ℝ)) * iInf F +
      (3 / 4 : ℝ) * F 0)) / ((3 / 4 : ℝ) ^ 2 * (Real.sigmoid (-0)) ^ 2) ≤ ((1 : ℕ) : ℝ) := by
    have hlog2 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    rw [hQ, neg_zero, Real.sigmoid_zero,
      show F 0 = Real.log (1 + Real.exp (-0)) from surrogateLoss_alphaLoss_one 0, neg_zero,
      Real.exp_zero, show (1 + 1 : ℝ) = 2 by norm_num, div_le_iff₀ (by norm_num)]
    nlinarith
  have hmargin := hgb.2 monotone_sigmoid hF_bdd
  exact ⟨Bool, 2, twoClassX, twoClassY, twoClassH, twoClassWL, F, Real.sigmoid, 4, 1, 1, 0, 0,
    1 / 4, 1, by norm_num, ⟨0, 1, rfl, rfl⟩, contDiff_surrogateLoss_alphaLoss_one,
    convexOn_surrogateLoss_alphaLoss_one, antitone_surrogateLoss_alphaLoss_one, Real.sigmoid_nonneg,
    monotone_sigmoid, hF_bdd, by norm_num, by norm_num, by norm_num, hζ, hζ, by norm_num,
    twoClass_R, hWLA, hO1, satisfiesO2_surrogateLoss_alphaLoss_one, hgb.1 (1 / 2) hsum, hmargin,
    hmargin 0 le_rfl (3 / 4) ⟨by norm_num, by norm_num⟩ (Real.sigmoid_pos _) hiInf_lt hiter0⟩

/-! ### Section 2: Counterexamples for literal `(729)` and one-sided `(O2)` (`main.tex:729, 739`) -/

/-- At initialization `H = 0`, if `deriv F 0 ≤ 0` and `0 ≤ fInv 0`, the literal `(729)`
expression exceeds `|pilBoostUnnormEdge|` whenever `0 < m`. -/
theorem literalEdgeDiscrepancy_ge_at_init {X : Type*} {m : ℕ} {F fInv : ℝ → ℝ}
    {x : Fin m → X} {y : Fin m → Bool} {h : ℕ → X → ℝ} (_hm : 0 < m)
    (hF0 : deriv F 0 ≤ 0) (hf0 : 0 ≤ fInv 0) (j : ℕ) :
    |pilBoostUnnormEdge x (pilBoostWeights fInv x y 0) y h j| ≤
      literalEdgeDiscrepancy F fInv x y 0 h j := by
  let S : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, labelSign (y i) * h j (x i)
  have h1 : pilBoostUnnormEdge x (pilBoostWeights fInv x y 0) y h j = fInv 0 * S := by
    rw [pilBoostUnnormEdge_def, show (∑ i : Fin m, pilBoostWeights fInv x y 0 i *
        labelSign (y i) * h j (x i)) = fInv 0 * ∑ i : Fin m, labelSign (y i) * h j (x i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [pilBoostWeights_apply, mul_assoc]]
    dsimp only [S]; ring
  have h2 : (1 / (m : ℝ)) * ∑ i : Fin m,
      labelSign (y i) * h j (x i) * deriv F (labelSign (y i) * (0 : X → ℝ) (x i)) =
      deriv F 0 * S := by
    rw [show (∑ i : Fin m, labelSign (y i) * h j (x i) *
        deriv F (labelSign (y i) * (0 : X → ℝ) (x i))) =
        deriv F 0 * ∑ i : Fin m, labelSign (y i) * h j (x i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]]
    dsimp only [S]; ring
  rw [literalEdgeDiscrepancy_def, h1, h2, ← sub_mul, abs_mul (fInv 0), abs_mul _ S,
    abs_of_nonneg hf0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF0.trans hf0))]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg S)

/-- Concrete `m = 2` logistic witness where `(R)`, `(WLA)`, and `(O1)` (`edgeDiscrepancy = 0`)
hold, `|pilBoostUnnormEdge| = 1 / 2`, and `literalEdgeDiscrepancy = 1`, refuting `(729)`. -/
theorem counterexample_literalEdgeDiscrepancy :
    ∃ (X : Type) (m : ℕ) (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ)
      (F fInv : ℝ → ℝ) (j : ℕ),
      0 < m ∧ (∃ i₀ i₁ : Fin m, y i₀ = true ∧ y i₁ = false) ∧ BoundedWeakClassifiers x h 1 ∧
      WeakLearningAssumption x y h (fun _ ↦ j) 1 fInv 1 1 1 ∧
      edgeDiscrepancy F fInv x y 0 h j = 0 ∧
      |pilBoostUnnormEdge x (pilBoostWeights fInv x y 0) y h j| = 1 / 2 ∧
      literalEdgeDiscrepancy F fInv x y 0 h j = 1 ∧
      ∀ ζ ∈ Ico (0 : ℝ) 1,
        ζ * |pilBoostUnnormEdge x (pilBoostWeights fInv x y 0) y h j| <
          literalEdgeDiscrepancy F fInv x y 0 h j := by
  have hO1 := (satisfiesO1_iff ..).mp (satisfiesO1_surrogateLoss_alphaLoss_one
    twoClassX twoClassY twoClassH (fun _ ↦ 0) 1 1) 0 (by norm_num)
  have hdisc0 : edgeDiscrepancy (alphaLoss 1).surrogateLoss Real.sigmoid twoClassX twoClassY 0
      twoClassH 0 = 0 := by
    simp only [pilBoostRun_zero, pilBoostInit_classifier, zero_mul] at hO1
    exact le_antisymm hO1 (by rw [edgeDiscrepancy_def]; exact abs_nonneg _)
  have heta : pilBoostUnnormEdge twoClassX (pilBoostWeights Real.sigmoid twoClassX twoClassY 0)
      twoClassY twoClassH 0 = 1 / 2 := by
    rw [twoClass_edge, normalizedWeight_def, Fin.sum_univ_two]; simp [pilBoostWeights_apply]
    norm_num
  have hlit : literalEdgeDiscrepancy (alphaLoss 1).surrogateLoss Real.sigmoid twoClassX twoClassY
      0 twoClassH 0 = 1 := by
    rw [literalEdgeDiscrepancy_def, heta, Fin.sum_univ_two]
    have hd0 : deriv (alphaLoss 1).surrogateLoss 0 = -(1 / 2 : ℝ) := by
      rw [(hasDerivAt_surrogateLoss_alphaLoss_one 0).deriv, neg_zero, Real.sigmoid_zero]; norm_num
    simp only [Pi.zero_apply, mul_zero, hd0, twoClass_mul]; norm_num
  refine ⟨Bool, 2, twoClassX, twoClassY, twoClassH, (alphaLoss 1).surrogateLoss, Real.sigmoid, 0,
    by norm_num, ⟨0, 1, rfl, rfl⟩, twoClass_R, twoClass_wla Real.sigmoid_pos (fun _ ↦ 0) 1 1,
    hdisc0, ?_, hlit, fun ζ hζ ↦ by rw [heta, hlit]; nlinarith [hζ.1, hζ.2]⟩
  rw [heta]; norm_num

/-- Concrete `m = 2` logistic witness with `a_f = 1 / 100`, `FppStar = 1 / 4`, `M = 1`, `γ = 1`,
`ζ = 0`, `π = 0`, `T = 1`, `zStar = 1` satisfying `0 < FppStar ∧ SatisfiesO2OneSided`, `(R)`,
`(WLA)`, `(O1)`, and the `genBOOST` weight-sum hypothesis, yet `F zStar < empiricalSurrogateRisk`.
-/
theorem counterexample_genBOOST_oneSided_O2 :
    ∃ (X : Type) (m : ℕ) (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ)
      (WL : (Fin m → ℝ) → ℕ) (F fInv : ℝ → ℝ) (a_f M γ ζ π FppStar zStar : ℝ) (T : ℕ),
      0 < m ∧ (∃ i₀ i₁ : Fin m, y i₀ = true ∧ y i₁ = false) ∧
      ContDiff ℝ 2 F ∧ ConvexOn ℝ univ F ∧ Antitone F ∧ (∀ z, 0 ≤ fInv z) ∧
      0 < M ∧ 0 < γ ∧ 0 < a_f ∧ ζ ∈ Ico (0 : ℝ) 1 ∧ π ∈ Ico (0 : ℝ) 1 ∧ 0 < T ∧
      0 < FppStar ∧ SatisfiesO2OneSided F FppStar a_f M ζ π ∧
      BoundedWeakClassifiers x h M ∧ WeakLearningAssumption x y h WL a_f fInv M γ T ∧
      SatisfiesO1 F fInv x y h WL a_f ζ T ∧
      boostingRateConst FppStar γ ζ π * (F 0 - F zStar) ≤
        ∑ t ∈ Finset.range T, (normalizedWeight (pilBoostWeights fInv x y
          (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 ∧
      F zStar < empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv T).classifier := by
  let F := (alphaLoss 1).surrogateLoss
  have hO2_one : SatisfiesO2OneSided F (1 / 4) (1 / 100) 1 0 0 :=
    (satisfiesO2OneSided_iff ..).mpr ⟨secondDeriv_surrogateLoss_alphaLoss_one_le, by norm_num⟩
  have hsum : boostingRateConst (1 / 4) 1 0 0 * (F 0 - F 1) ≤ ∑ t ∈ Finset.range 1,
      (normalizedWeight (pilBoostWeights Real.sigmoid twoClassX twoClassY
        (pilBoostRun twoClassX twoClassY twoClassH twoClassWL (1 / 100)
          Real.sigmoid t).classifier)) ^ 2 := by
    rw [twoClass_sum_sq_one, Real.sigmoid_zero, boostingRateConst_def]
    have hsq : 0 ≤ Real.exp (-1 / 2) * (Real.exp (1 / 2) - 1) ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have h1 : Real.exp (-1 / 2) * (Real.exp (1 / 2) * Real.exp (1 / 2)) = Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, show (-1 / 2 : ℝ) + (1 / 2 + 1 / 2) = 1 / 2 by norm_num]
    have hexp_amgm : (2 : ℝ) ≤ Real.exp (1 / 2) + Real.exp (-1 / 2) := by
      nlinarith [Real.exp_neg (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
    have hlog_le : F 0 - F 1 ≤ 1 / 2 := by
      rw [show F 0 = Real.log (1 + Real.exp (-0)) from surrogateLoss_alphaLoss_one 0, neg_zero,
        Real.exp_zero, show F 1 = Real.log (1 + Real.exp (-1)) from surrogateLoss_alphaLoss_one 1,
        show (1 + 1 : ℝ) = 2 by norm_num, ← Real.log_div (by norm_num) (by positivity),
        Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
      linarith [hexp_amgm, show Real.exp (1 / 2) * (1 + Real.exp (-1)) =
        Real.exp (1 / 2) + Real.exp (-1 / 2) by rw [mul_add, mul_one, ← Real.exp_add]; ring_nf]
    nlinarith [show 2 * (1 / 4 : ℝ) / (1 ^ 2 * (1 - 0) ^ 2 * (1 - 0 ^ 2)) = 1 / 2 by norm_num]
  have hlt : F 1 < empiricalSurrogateRisk F twoClassX twoClassY (pilBoostRun twoClassX twoClassY
      twoClassH twoClassWL (1 / 100) Real.sigmoid 1).classifier := by
    rw [twoClass_risk_one, Real.sigmoid_zero,
      show F 1 = Real.log (1 + Real.exp (-1)) from surrogateLoss_alphaLoss_one 1,
      show F (1 / 100 * 2⁻¹) =
        Real.log (1 + Real.exp (-(1 / 100 * 2⁻¹))) from surrogateLoss_alphaLoss_one _]
    exact Real.log_lt_log (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < -(1 / 100 * 2⁻¹))])
  exact ⟨Bool, 2, twoClassX, twoClassY, twoClassH, twoClassWL, F, Real.sigmoid, 1 / 100, 1, 1,
    0, 0, 1 / 4, 1, 1, by norm_num, ⟨0, 1, rfl, rfl⟩, contDiff_surrogateLoss_alphaLoss_one,
    convexOn_surrogateLoss_alphaLoss_one, antitone_surrogateLoss_alphaLoss_one, Real.sigmoid_nonneg,
    by norm_num, by norm_num, by norm_num, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩,
    by norm_num, by norm_num, hO2_one, twoClass_R,
    twoClass_wla Real.sigmoid_pos twoClassWL (1 / 100) 1,
    satisfiesO1_surrogateLoss_alphaLoss_one twoClassX twoClassY twoClassH twoClassWL (1 / 100) 1,
    hsum, hlt⟩

/-! ### Section 3: Unbounded global curvature for `α > 2` (`main.tex:739, 1763`) -/

private noncomputable def alphaSecondDerivFormula (α v : ℝ) : ℝ :=
  (α * (v * (1 - v)) ^ (α - 2) * (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2))⁻¹

private lemma surrogateLoss_alphaLoss_twiceDerivAt {α : ℝ} (hα : 1 < α) {z : ℝ}
    (hz : z ∈ Ioo (-holderConj α) (holderConj α)) :
    HasDerivAt (alphaLoss (α : EReal)).surrogateLoss
        (deriv (alphaLoss (α : EReal)).surrogateLoss z) z ∧
      HasDerivAt (deriv (alphaLoss (α : EReal)).surrogateLoss)
        (alphaSecondDerivFormula α (alphaInvNegBayesRiskDeriv α z)) z := by
  have hα0 : 0 < α := by linarith
  let g := alphaInvNegBayesRiskDeriv α; have hsm := strictMonoOn_alphaInvNegBayesRiskDeriv hα
  have hc : 0 < holderConj α := holderConj_def α ▸ div_pos hα0 (by linarith)
  have hg0 : g (-holderConj α) = 0 := alphaNegBayesRiskDeriv_zero α ▸
    alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα ⟨le_rfl, zero_le_one⟩
  have hg1 : g (holderConj α) = 1 := alphaNegBayesRiskDeriv_one α ▸
    alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα ⟨zero_le_one, le_rfl⟩
  have hgz_oo : g z ∈ Ioo (0 : ℝ) 1 :=
    ⟨hg0 ▸ hsm ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hz) hz.1,
     hg1 ▸ hsm (Ioo_subset_Icc_self hz) ⟨by linarith, le_rfl⟩ hz.2⟩
  have hd_ne : α * (g z * (1 - g z)) ^ (α - 2) * (g z ^ α + (1 - g z) ^ α) ^ (α⁻¹ - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα0.ne'
      (Real.rpow_pos_of_pos (mul_pos hgz_oo.1 (sub_pos.mpr hgz_oo.2)) _).ne')
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hgz_oo.1 α)
        (Real.rpow_pos_of_pos (sub_pos.mpr hgz_oo.2) α)) _).ne'
  have hinv : HasDerivAt g (alphaSecondDerivFormula α (g z)) z :=
    (hasDerivWithinAt_alphaNegBayesRiskDeriv_Ioo hα hgz_oo).of_local_left_inverse
      (continuous_alphaInvNegBayesRiskDeriv hα).continuousAt hd_ne <| by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
        exact alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα (Ioo_subset_Icc_self hy)
  have hderiv_eq : deriv (alphaLoss (α : EReal)).surrogateLoss = fun w ↦ g w - 1 := by
    ext w; rw [(hasDerivAt_surrogateLoss_alphaLoss hα w).deriv,
      alphaInvNegBayesRiskDeriv_neg hα]; ring
  exact ⟨(hasDerivAt_surrogateLoss_alphaLoss hα z).deriv ▸ hasDerivAt_surrogateLoss_alphaLoss hα z,
    by rw [hderiv_eq]; exact hinv.sub_const 1⟩

/-- For `α > 2`, the second derivative of `(alphaLoss (α : EReal)).surrogateLoss` is unbounded
above on `(-αᶜ, αᶜ)` (`main.tex:739, 1763`). -/
theorem unbounded_secondDeriv_surrogateLoss_alphaLoss_of_two_lt {α : ℝ} (hα : 2 < α) :
    ∀ C : ℝ, ∃ z ∈ Ioo (-holderConj α) (holderConj α),
      C < deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z := by
  intro C
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  let K : ℝ := (α * ((1 / 2 : ℝ) ^ α) ^ (α⁻¹ - 2))⁻¹
  have hK_pos : 0 < K :=
    inv_pos.mpr (mul_pos hα0 (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) α) _))
  have htend : Tendsto (fun ε : ℝ ↦ K * ε ^ (-(α - 2))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(α - 2) < 0)).const_mul_atTop hK_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) ∧ C < K * ε ^ (-(α - 2)) :=
    Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num)) (htend.eventually_gt_atTop C)
  obtain ⟨ε, ⟨hε0, hε_half⟩, hε_gt⟩ := hev.exists
  let v : ℝ := 1 - ε; have hv_mem : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let z : ℝ := alphaNegBayesRiskDeriv α v
  have hz_mem : z ∈ Ioo (-holderConj α) (holderConj α) := ⟨by
    simpa [alphaNegBayesRiskDeriv_zero] using (strictMonoOn_alphaNegBayesRiskDeriv hα1)
      ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hv_mem) hv_mem.1, by
    simpa [alphaNegBayesRiskDeriv_one] using (strictMonoOn_alphaNegBayesRiskDeriv hα1)
      (Ioo_subset_Icc_self hv_mem) ⟨zero_le_one, le_rfl⟩ hv_mem.2⟩
  have h2_eq : deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z = alphaSecondDerivFormula α v := by
    change deriv (deriv (alphaLoss (α : EReal)).surrogateLoss) z = _
    rw [(surrogateLoss_alphaLoss_twiceDerivAt hα1 hz_mem).2.deriv,
      alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα1 (Ioo_subset_Icc_self hv_mem)]
  have hden_pos : 0 < α * (v * (1 - v)) ^ (α - 2) * (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2) :=
    mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos (mul_pos hv_mem.1 (sub_pos.mpr hv_mem.2)) _))
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hv_mem.1 α)
        (Real.rpow_pos_of_pos (sub_pos.mpr hv_mem.2) α)) _)
  have hprod_le : (v * (1 - v)) ^ (α - 2) ≤ ε ^ (α - 2) := by
    rw [show 1 - v = ε by dsimp [v]; ring]
    exact Real.rpow_le_rpow (mul_nonneg hv_mem.1.le hε0.le) (by nlinarith [hv_mem.2]) (by linarith)
  have hrpow_le : (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2) ≤ ((1 / 2 : ℝ) ^ α) ^ (α⁻¹ - 2) := by
    have hpow := Real.rpow_le_rpow (by norm_num) (by dsimp [v]; linarith : (1 / 2 : ℝ) ≤ v) hα0.le
    have hsum_ge : (1 / 2 : ℝ) ^ α ≤ v ^ α + (1 - v) ^ α := by
      linarith [Real.rpow_nonneg (sub_nonneg.mpr hv_mem.2.le) α]
    have hinv : α⁻¹ < 1 / 2 :=
      inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num; linarith)
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) α) hsum_ge (by linarith)
  have hden_ub : α * (v * (1 - v)) ^ (α - 2) * (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2) ≤
      K⁻¹ * ε ^ (α - 2) := by
    rw [show K⁻¹ = α * ((1 / 2 : ℝ) ^ α) ^ (α⁻¹ - 2) by dsimp [K]; rw [inv_inv]]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hprod_le hrpow_le (Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg hv_mem.1.le α) (Real.rpow_nonneg (sub_nonneg.mpr hv_mem.2.le)
        α)) _) (Real.rpow_nonneg hε0.le _)) hα0.le]
  have hlb : K * ε ^ (-(α - 2)) ≤ deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z := by
    rw [h2_eq, alphaSecondDerivFormula, Real.rpow_neg hε0.le,
      show K * (ε ^ (α - 2))⁻¹ = (K⁻¹ * ε ^ (α - 2))⁻¹ by rw [mul_inv, inv_inv]]
    exact inv_anti₀ hden_pos hden_ub
  exact ⟨z, hz_mem, hε_gt.trans_le hlb⟩

/-- Global `(O2)` cannot hold on `ℝ` for `(alphaLoss (α : EReal)).surrogateLoss` when `α > 2`. -/
theorem not_satisfiesO2_alphaLoss_of_two_lt {α : ℝ} (hα : 2 < α) (FppStar a_f M ζ π : ℝ) :
    ¬ SatisfiesO2 (alphaLoss (α : EReal)).surrogateLoss FppStar a_f M ζ π := by
  intro hO2; rw [satisfiesO2_iff] at hO2
  obtain ⟨z, _, hz⟩ := unbounded_secondDeriv_surrogateLoss_alphaLoss_of_two_lt hα FppStar
  exact hz.not_ge (hO2.2.1 z)

/-! ### Section 4: Band-local `genBOOST_alphaLoss_band` for `α ≥ 2.7` and `α = 3` instantiation -/

private lemma secondOrder_taylor_upper_Ioo {F : ℝ → ℝ} {R M₂ a b : ℝ}
    (hF : ∀ z ∈ Ioo (-R) R, HasDerivAt F (deriv F z) z ∧
      HasDerivAt (deriv F) (deriv^[2] F z) z ∧ deriv^[2] F z ≤ M₂)
    (ha : a ∈ Ioo (-R) R) (hb : b ∈ Ioo (-R) R) :
    F b - F a ≤ (b - a) * deriv F a + (1 / 2) * (b - a) ^ 2 * M₂ := by
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Ioo (-R) R := fun s hs ↦ by
    simpa [smul_eq_mul, show (1 - s) * a + s * b = a + s * (b - a) by ring] using
      convex_Ioo (-R) R ha hb (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let g : ℝ → ℝ := fun s ↦
    F (a + s * (b - a)) - F a - s * (b - a) * deriv F a - (1 / 2) * s ^ 2 * (b - a) ^ 2 * M₂
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g
      ((b - a) * (deriv F (a + s * (b - a)) - deriv F a - s * (b - a) * M₂)) s := fun s hs ↦ by
    have hφ : HasDerivAt (fun t ↦ a + t * (b - a)) (b - a) s := by
      simpa using ((hasDerivAt_id s).mul_const (b - a)).const_add a
    have h2 : HasDerivAt (fun t ↦ t * (b - a) * deriv F a) ((b - a) * deriv F a) s := by
      simpa using ((hasDerivAt_id s).mul_const (b - a)).mul_const (deriv F a)
    have h3 : HasDerivAt (fun t ↦ (1 / 2) * t ^ 2 * (b - a) ^ 2 * M₂) (s * (b - a) ^ 2 * M₂) s :=
      ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const ((b - a) ^ 2 * M₂)
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
    exact ((((hF _ (hz s hs)).1.comp s hφ).sub_const (F a)).sub h2).sub h3
      |>.congr_deriv (by ring)
  have hg_np : ∀ s ∈ interior (Icc (0 : ℝ) 1), deriv g s ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs; rw [(hg s (Ioo_subset_Icc_self hs)).deriv]
    rcases eq_or_ne a b with rfl | hab; · simp
    have hsm := hz s (Ioo_subset_Icc_self hs)
    have hne : a ≠ a + s * (b - a) := fun h ↦ hab <| by
      have hsba : s * (b - a) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsba).resolve_left hs.1.ne']
    have hsub : Icc (min a (a + s * (b - a))) (max a (a + s * (b - a))) ⊆ Ioo (-R) R :=
      fun z h ↦ ⟨(lt_min ha.1 hsm.1).trans_le h.1, h.2.trans_lt (max_lt ha.2 hsm.2)⟩
    obtain ⟨c, hc_oo, hc⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F))
      (min_lt_max.mpr hne) (fun z h ↦ (hF z (hsub h)).2.1.continuousAt.continuousWithinAt)
      fun z h ↦ (hF z (hsub (Ioo_subset_Icc_self h))).2.1
    have hslope : deriv F (a + s * (b - a)) - deriv F a = s * (b - a) * deriv (deriv F) c := by
      rw [hc]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, add_sub_cancel_left]
        exact (mul_div_cancel₀ _ (mul_ne_zero hs.1.ne' (sub_ne_zero.mpr hab.symm))).symm
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]
        field_simp [hs.1.ne', sub_ne_zero.mpr hab.symm]; ring
    have hc_le : deriv (deriv F) c ≤ M₂ := (hF c (hsub (Ioo_subset_Icc_self hc_oo))).2.2
    rw [show (b - a) * (deriv F (a + s * (b - a)) - deriv F a - s * (b - a) * M₂) =
      s * (b - a) ^ 2 * (deriv (deriv F) c - M₂) by rw [hslope]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.1.le (sq_nonneg _)) (sub_nonpos.mpr hc_le)
  have h10 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    hg_np) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [g] at h10
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, one_mul, one_pow, add_sub_cancel, add_zero] at h10; linarith

private lemma delta_mem_Ioo {α : ℝ} (hα : 1 < α) :
    holderConj α / α ^ 4 ∈ Ioo (0 : ℝ) (holderConj α) := by
  have hc : 0 < holderConj α := holderConj_def α ▸ div_pos (by linarith) (by linarith)
  exact ⟨div_pos hc (by positivity), div_lt_self hc (one_lt_pow₀ hα (by decide))⟩

private lemma notMem_forbiddenInterval_of_mem_band {α z : ℝ} (hα : 1 < α)
    (hz : z ∈ Ioo (-(holderConj α - holderConj α / α ^ 4)) (holderConj α - holderConj α / α ^ 4)) :
    z ∉ forbiddenInterval α := by
  rw [mem_forbiddenInterval_iff]
  have hc : 0 < holderConj α := holderConj_def α ▸ div_pos (by linarith) (by linarith)
  have hb : holderConj α - holderConj α / α ^ 4 = holderConj α * (1 - 1 / α ^ 4) := by ring
  rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · have : -(holderConj α) * v ≤ -(holderConj α * (1 - 1 / α ^ 4)) := by nlinarith [hv.1, hc]
    linarith [hz.1, hb]
  · have : holderConj α * (1 - 1 / α ^ 4) ≤ holderConj α * v := by nlinarith [hv.1, hc]
    linarith [hz.2, hb]

private lemma step_surrogateRisk_sub_ge_Ioo {X : Type*} {m : ℕ} {F fInv : ℝ → ℝ}
    {x : Fin m → X} {y : Fin m → Bool} {h : ℕ → X → ℝ} {WL : (Fin m → ℝ) → ℕ}
    {a_f M γ ζ π FppStar R : ℝ} {t : ℕ} (hm : 0 < m)
    (hF_t : ∀ z ∈ Ioo (-R) R, HasDerivAt F (deriv F z) z ∧
      HasDerivAt (deriv F) (deriv^[2] F z) z ∧ deriv^[2] F z ≤ FppStar)
    (hM : 0 < M) (hγ : 0 < γ) (ha_f : 0 < a_f) (hπ : π ∈ Ico (0 : ℝ) 1) (hFpp : 0 < FppStar)
    (hO2_lo : (1 - ζ) * (1 - π) / (a_f * M ^ 2) ≤ FppStar)
    (hO2_hi : FppStar ≤ (1 - ζ) * (1 + π) / (a_f * M ^ 2)) (hR : BoundedWeakClassifiers x h M)
    (hWLA_t : let w := pilBoostWeights fInv x y (pilBoostRun x y h WL a_f fInv t).classifier
      γ * M ≤ |normalizedEdge x w y h (WL w)|)
    (hO1_t : let H := (pilBoostRun x y h WL a_f fInv t).classifier
      let w := pilBoostWeights fInv x y H
      edgeDiscrepancy F fInv x y H h (WL w) ≤ ζ * |pilBoostUnnormEdge x w y h (WL w)|)
    (hbt : ∀ i : Fin m, labelSign (y i) *
      (pilBoostRun x y h WL a_f fInv t).classifier (x i) ∈ Ioo (-R) R)
    (hbs : ∀ i : Fin m, labelSign (y i) *
      (pilBoostRun x y h WL a_f fInv (t + 1)).classifier (x i) ∈ Ioo (-R) R) :
    (1 / boostingRateConst FppStar γ ζ π) * (normalizedWeight (pilBoostWeights fInv x y
        (pilBoostRun x y h WL a_f fInv t).classifier)) ^ 2 ≤
      empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv t).classifier -
        empiricalSurrogateRisk F x y (pilBoostRun x y h WL a_f fInv (t + 1)).classifier := by
  let H := (pilBoostRun x y h WL a_f fInv t).classifier
  let H1 := (pilBoostRun x y h WL a_f fInv (t + 1)).classifier
  let w := pilBoostWeights fInv x y H; let j := WL w; let η := pilBoostUnnormEdge x w y h j
  let E_F := (1 / (m : ℝ)) * ∑ i : Fin m,
    labelSign (y i) * h j (x i) * (-deriv F (labelSign (y i) * H (x i)))
  have havg : a_f * (η * E_F) - (1 / 2) * (a_f ^ 2 * η ^ 2 * FppStar) *
        ((1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2) ≤
      empiricalSurrogateRisk F x y H - empiricalSurrogateRisk F x y H1 := by
    have hsum : a_f * η * ∑ i : Fin m, labelSign (y i) * h j (x i) *
          (-deriv F (labelSign (y i) * H (x i))) -
        (1 / 2) * (a_f ^ 2 * η ^ 2 * FppStar) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2 ≤
        ∑ i : Fin m, F (labelSign (y i) * H (x i)) -
          ∑ i : Fin m, F (labelSign (y i) * H1 (x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ht := secondOrder_taylor_upper_Ioo hF_t (hbt i) (hbs i)
      have hdiff : labelSign (y i) * H1 (x i) - labelSign (y i) * H (x i) =
          a_f * η * (labelSign (y i) * h j (x i)) := by
        dsimp [H1, H]; rw [pilBoostRun_succ, pilBoostStep_classifier_apply]
        change labelSign (y i) * (H (x i) + a_f * η * h j (x i)) - labelSign (y i) * H (x i) = _
        ring
      rw [hdiff] at ht
      linarith [show (a_f * η * (labelSign (y i) * h j (x i))) ^ 2 * FppStar =
        (a_f ^ 2 * η ^ 2 * FppStar) * (labelSign (y i) * h j (x i)) ^ 2 by ring]
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [mul_sub] at h1; rw [empiricalSurrogateRisk_def, empiricalSurrogateRisk_def]
    dsimp only [E_F]; linarith
  have hEF_lb : (1 - ζ) * η ^ 2 ≤ η * E_F := by
    dsimp only at hO1_t; rw [edgeDiscrepancy_def] at hO1_t
    have hneg : -(|η| * |E_F - η|) ≤ η * (E_F - η) := by rw [← abs_mul]; exact neg_abs_le _
    calc (1 - ζ) * η ^ 2 = η ^ 2 - ζ * |η| ^ 2 := by rw [sq_abs]; ring
      _ ≤ η ^ 2 - |η| * |E_F - η| := by nlinarith [hO1_t, abs_nonneg η]
      _ ≤ η * E_F := by linarith
  have hsq_ub : (1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2 ≤ M ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ show
      (labelSign (y i) * h j (x i)) ^ 2 ≤ M ^ 2 by
      rw [mul_pow, sq_labelSign, one_mul, ← sq_abs (h j (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) ((boundedWeakClassifiers_iff x h M).mp hR j i) 2
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have h2 : (1 / (m : ℝ)) * ∑ i : Fin m, (labelSign (y i) * h j (x i)) ^ 2 ≤
        (1 / (m : ℝ)) * ∑ _i : Fin m, M ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hm_ne, one_mul] at h2
    exact h2
  have hquad_coeff : (1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2) ≤
      a_f * (1 - ζ) - (1 / 2) * a_f ^ 2 * FppStar * M ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * FppStar * M ^ 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mp hO2_lo))
      (sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp hO2_hi))]
  have hnw_ne : normalizedWeight w ≠ 0 := fun h0 ↦ by
    dsimp only at hWLA_t; rw [normalizedEdge_def, h0, div_zero, abs_zero] at hWLA_t
    linarith [mul_pos hγ hM]
  have hη_sq : (γ * M) ^ 2 * (normalizedWeight w) ^ 2 ≤ η ^ 2 := by
    dsimp only at hWLA_t
    have hmul : η = normalizedWeight w * normalizedEdge x w y h j := by
      rw [normalizedEdge_def, mul_div_cancel₀ _ hnw_ne]
    have hsq_le : (γ * M) ^ 2 ≤ (normalizedEdge x w y h j) ^ 2 := by
      rw [← sq_abs (normalizedEdge x w y h j)]; exact pow_le_pow_left₀ (mul_pos hγ hM).le hWLA_t 2
    nlinarith [mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (normalizedWeight w)),
      show η ^ 2 = (normalizedEdge x w y h j) ^ 2 * (normalizedWeight w) ^ 2 by rw [hmul]; ring]
  have h1_pi : 0 ≤ 1 - π ^ 2 := by nlinarith [hπ.1, hπ.2]
  have h_a1 := mul_le_mul_of_nonneg_left hEF_lb ha_f.le
  have h_a2 := mul_le_mul_of_nonneg_left hsq_ub (by positivity : 0 ≤
    1 / 2 * (a_f ^ 2 * η ^ 2 * FppStar))
  have hrate : (1 / boostingRateConst FppStar γ ζ π) * (normalizedWeight w) ^ 2 =
      ((1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2)) *
        ((γ * M) ^ 2 * (normalizedWeight w) ^ 2) := by
    rw [boostingRateConst_def]; field_simp [hM.ne', hγ.ne', hFpp.ne']
  have hstep1 := mul_le_mul_of_nonneg_left hη_sq
    (by positivity : 0 ≤ (1 - ζ) ^ 2 * (1 - π ^ 2) / (2 * FppStar * M ^ 2))
  have hstep2 := mul_le_mul_of_nonneg_right hquad_coeff (sq_nonneg η)
  linarith

private lemma surrogateLoss_alphaLoss_nonneg {α : ℝ} (hα : 1 < α) (z : ℝ) :
    0 ≤ (alphaLoss (α : EReal)).surrogateLoss z := by
  have hwb := isWellBehaved_alphaLoss (by exact_mod_cast (by linarith : α ≠ 0) :
    ((α : ℝ) : EReal) ≠ 0)
  have h0 : (alphaLoss (α : EReal)).bayesRisk 0 = 0 := by
    rw [bayesRisk_alphaLoss_of_one_lt hα ⟨le_rfl, zero_le_one⟩, Real.zero_rpow (by linarith),
      sub_zero, Real.one_rpow, zero_add, Real.one_rpow, sub_self, mul_zero]
  have hbdd : BddAbove ((fun v : ℝ ↦ -z * v + (alphaLoss (α : EReal)).bayesRisk v) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.mul continuousOn_id).add (CPELoss.continuousOn_bayesRisk hwb))).bddAbove
  rw [CPELoss.surrogateLoss_def]
  exact le_trans (by dsimp only; rw [mul_zero, zero_add, h0])
    (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

private lemma lt_risk_of_lt_tail {X : Type*} {m : ℕ} {F : ℝ → ℝ} {x : Fin m → X}
    {y : Fin m → Bool} {H : X → ℝ} {θ ε : ℝ} (hm : 0 < m) (hF_anti : Antitone F)
    (hF_bdd : BddBelow (Set.range F)) (hF_lt : iInf F < F θ)
    (hprob : ε < empiricalMarginTailProb x y H θ) :
    (1 - ε) * iInf F + ε * F θ < empiricalSurrogateRisk F x y H := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ labelSign (y i) * H (x i) ≤ θ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_le : S.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum_S : (S.card : ℝ) * F θ ≤ ∑ i ∈ S, F (labelSign (y i) * H (x i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ hF_anti (Finset.mem_filter.mp hi).2
  have hsum_Sc : ((m : ℝ) - (S.card : ℝ)) * iInf F ≤
      ∑ i ∈ Finset.univ \ S, F (labelSign (y i) * H (x i)) := by
    rw [← show ((Finset.univ \ S).card : ℝ) = (m : ℝ) - (S.card : ℝ) by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hS_le], ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ ciInf_le hF_bdd _
  have hrisk_ge : (1 - empiricalMarginTailProb x y H θ) * iInf F +
      empiricalMarginTailProb x y H θ * F θ ≤ empiricalSurrogateRisk F x y H := by
    rw [empiricalSurrogateRisk_def, empiricalMarginTailProb_def]
    change (1 - (S.card : ℝ) / (m : ℝ)) * iInf F + ((S.card : ℝ) / (m : ℝ)) * F θ ≤ _
    rw [show (1 - (S.card : ℝ) / (m : ℝ)) * iInf F + ((S.card : ℝ) / (m : ℝ)) * F θ =
        (1 / (m : ℝ)) * ((S.card : ℝ) * F θ + ((m : ℝ) - (S.card : ℝ)) * iInf F) by
          field_simp [hm_pos.ne']; ring,
      show ∑ i : Fin m, F (labelSign (y i) * H (x i)) = (∑ i ∈ S, F (labelSign (y i) * H (x i))) +
        ∑ i ∈ Finset.univ \ S, F (labelSign (y i) * H (x i)) by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]]
    exact mul_le_mul_of_nonneg_left (add_le_add hsum_S hsum_Sc) (by positivity)
  nlinarith [sub_pos.mpr hF_lt, sub_pos.mpr hprob]

/-- Band-local `genBOOST` convergence theorem for `α`-loss (`α ≥ 2.7`) with `alphaCIL α`:
combining `(R)`, `(WLA)` (`γ ≥ 0.14`), weight lower bound `w̃_t ≥ 0.4`, band-local curvature
bound `deriv^[2] ≤ C` on `Ioo (-(αᶜ - δ)) (αᶜ - δ)` with `δ = αᶜ / α⁴`, step size `a_f` in the
`(O2)` interval for `C` (`ζ = 25 / 27`, `π ∈ [0, 1)`), and iterates remaining in the band yields
both the surrogate-risk and margin-tail bounds of `genBOOST`. -/
theorem genBOOST_alphaLoss_band {X : Type*} {m : ℕ} {x : Fin m → X} {y : Fin m → Bool}
    {h : ℕ → X → ℝ} {WL : (Fin m → ℝ) → ℕ} {α a_f M γ π C : ℝ} {T : ℕ}
    (hm : 0 < m) (hα : (27 / 10 : ℝ) ≤ α) (hM : 0 < M) (hγ : (7 / 50 : ℝ) ≤ γ)
    (hπ : π ∈ Ico (0 : ℝ) 1) (_hT : 0 < T) (hR : BoundedWeakClassifiers x h M)
    (hWLA : WeakLearningAssumption x y h WL a_f (alphaCIL α) M γ T)
    (hw_ge : ∀ t < T, (2 / 5 : ℝ) ≤ normalizedWeight (pilBoostWeights (alphaCIL α) x y
      (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier))
    (hC_pos : 0 < C)
    (hC_ub : ∀ z ∈ Ioo (-(holderConj α - holderConj α / α ^ 4))
        (holderConj α - holderConj α / α ^ 4),
      deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z ≤ C)
    (ha_f : a_f ∈ Icc ((1 - (25 / 27 : ℝ)) * (1 - π) / (C * M ^ 2))
      ((1 - (25 / 27 : ℝ)) * (1 + π) / (C * M ^ 2)))
    (hband : ∀ t ≤ T, ∀ i : Fin m, labelSign (y i) *
      (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier (x i) ∈
      Ioo (-(holderConj α - holderConj α / α ^ 4)) (holderConj α - holderConj α / α ^ 4)) :
    let F := (alphaLoss (α : EReal)).surrogateLoss
    (∀ zStar : ℝ, boostingRateConst C γ (25 / 27) π * (F 0 - F zStar) ≤
        ∑ t ∈ Finset.range T, (normalizedWeight (pilBoostWeights (alphaCIL α) x y
          (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier)) ^ 2 →
      empiricalSurrogateRisk F x y
        (pilBoostRun x y h WL a_f (alphaCIL α) T).classifier ≤ F zStar) ∧
    (∀ θ ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < alphaCIL α (-θ) → iInf F < F θ →
      boostingRateConst C γ (25 / 27) π * (F 0 - ((1 - ε) * iInf F + ε * F θ)) /
          (ε ^ 2 * (alphaCIL α (-θ)) ^ 2) ≤ (T : ℝ) →
        ∃ t ≤ T, empiricalMarginTailProb x y
          (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier θ ≤ ε) := by
  intro F
  let cls := fun t ↦ (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier
  let wt := fun t ↦ pilBoostWeights (alphaCIL α) x y (cls t)
  have hα1 : 1 < α := by linarith
  have hδ := delta_mem_Ioo hα1
  have ha_f_pos : 0 < a_f := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (sub_pos.mpr hπ.2))
    (mul_pos hC_pos (sq_pos_of_pos hM))) ha_f.1
  have hO2_lo : (1 - (25 / 27 : ℝ)) * (1 - π) / (a_f * M ^ 2) ≤ C := by
    rw [div_le_iff₀ (mul_pos ha_f_pos (sq_pos_of_pos hM))]
    linarith [(div_le_iff₀ (mul_pos hC_pos (sq_pos_of_pos hM))).mp ha_f.1]
  have hO2_hi : C ≤ (1 - (25 / 27 : ℝ)) * (1 + π) / (a_f * M ^ 2) := by
    rw [le_div_iff₀ (mul_pos ha_f_pos (sq_pos_of_pos hM))]
    linarith [(le_div_iff₀ (mul_pos hC_pos (sq_pos_of_pos hM))).mp ha_f.2]
  have hF_t : ∀ z ∈ Ioo (-(holderConj α - holderConj α / α ^ 4))
      (holderConj α - holderConj α / α ^ 4), HasDerivAt F (deriv F z) z ∧
        HasDerivAt (deriv F) (deriv^[2] F z) z ∧ deriv^[2] F z ≤ C := fun z hz ↦ by
    have hz_oo : z ∈ Ioo (-holderConj α) (holderConj α) :=
      ⟨by linarith [hz.1, hδ.1], by linarith [hz.2, hδ.1]⟩
    have h2 := surrogateLoss_alphaLoss_twiceDerivAt hα1 hz_oo
    have hd2 : HasDerivAt (deriv F) (deriv^[2] F z) z := by
      change HasDerivAt (deriv (alphaLoss (α : EReal)).surrogateLoss)
        (deriv (deriv (alphaLoss (α : EReal)).surrogateLoss) z) z
      rw [h2.2.deriv]; exact h2.2
    exact ⟨h2.1, hd2, hC_ub z hz⟩
  have hO1 : SatisfiesO1 F (alphaCIL α) x y h WL a_f (25 / 27) T := by
    rw [satisfiesO1_iff]; intro t ht
    have hnf : ∀ i, -labelSign (y i) * cls t (x i) ∉ forbiddenInterval α := fun i ↦ by
      have hi := hband t ht.le i
      exact notMem_forbiddenInterval_of_mem_band hα1 <| by
        rw [show -labelSign (y i) * cls t (x i) = -(labelSign (y i) * cls t (x i)) by ring]
        exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    have hw_pos : 0 < normalizedWeight (wt t) := by linarith [hw_ge t ht]
    have hwla_t := (weakLearningAssumption_iff ..).mp hWLA t ht; dsimp only at hwla_t
    rw [normalizedEdge_def, abs_div, abs_of_pos hw_pos] at hwla_t
    have hch := chainINEQ hm x y (cls t) (fun i ↦ h (WL (wt t)) (x i)) hM
      ((boundedWeakClassifiers_iff x h M).mp hR (WL (wt t))) hα hnf hγ
      (by simpa [wt, normalizedWeight_def, pilBoostWeights_apply] using hw_ge t ht)
      (by simpa [wt, normalizedWeight_def, pilBoostUnnormEdge_def, pilBoostWeights_apply] using
        hwla_t)
    simpa [F, edgeDiscrepancy_def, pilBoostUnnormEdge_def, pilBoostWeights_apply, wt, cls] using hch
  have hQ_pos : 0 < boostingRateConst C γ (25 / 27) π := by
    have h2 : 0 < 1 - π ^ 2 := by nlinarith [hπ.1, hπ.2]
    rw [boostingRateConst_def]; positivity
  have hrisk : ∀ zStar : ℝ, boostingRateConst C γ (25 / 27) π * (F 0 - F zStar) ≤
      ∑ t ∈ Finset.range T, (normalizedWeight (wt t)) ^ 2 →
      empiricalSurrogateRisk F x y (cls T) ≤ F zStar := fun zStar hsum ↦ by
    have htele : (1 / boostingRateConst C γ (25 / 27) π) *
        ∑ t ∈ Finset.range T, (normalizedWeight (wt t)) ^ 2 ≤
        F 0 - empiricalSurrogateRisk F x y (cls T) := by
      rw [Finset.mul_sum]
      calc ∑ t ∈ Finset.range T,
            (1 / boostingRateConst C γ (25 / 27) π) * (normalizedWeight (wt t)) ^ 2
          ≤ ∑ t ∈ Finset.range T,
            (empiricalSurrogateRisk F x y (cls t) - empiricalSurrogateRisk F x y (cls (t + 1))) :=
            Finset.sum_le_sum fun t ht ↦ step_surrogateRisk_sub_ge_Ioo hm hF_t hM (by linarith)
              ha_f_pos hπ hC_pos hO2_lo hO2_hi hR
              ((weakLearningAssumption_iff ..).mp hWLA t (Finset.mem_range.mp ht))
              ((satisfiesO1_iff ..).mp hO1 t (Finset.mem_range.mp ht))
              (hband t (Finset.mem_range.mp ht).le) (hband (t + 1) (Finset.mem_range.mp ht))
        _ = F 0 - empiricalSurrogateRisk F x y (cls T) := by
            rw [Finset.sum_range_sub' (fun t ↦ empiricalSurrogateRisk F x y (cls t)) T,
              empiricalSurrogateRisk_def]
            simp only [cls, pilBoostRun_zero, pilBoostInit_classifier, mul_zero, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
            field_simp [(Nat.cast_pos.mpr hm).ne']
    have hbd : F 0 - F zStar ≤ (1 / boostingRateConst C γ (25 / 27) π) *
        ∑ t ∈ Finset.range T, (normalizedWeight (wt t)) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hQ_pos]; linarith
    linarith
  refine ⟨hrisk, fun θ _ ε hε hf_pos hF_lt hiter ↦ ?_⟩
  have hwb := isWellBehaved_alphaLoss (by exact_mod_cast (by linarith : α ≠ 0) :
    ((α : ℝ) : EReal) ≠ 0)
  have hF_anti := CPELoss.antitone_surrogateLoss hwb
  have hF_bdd : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact surrogateLoss_alphaLoss_nonneg hα1 z⟩
  by_cases hdense : ∀ t < T, IsKappaDense (wt t) (ε * alphaCIL α (-θ))
  · obtain ⟨zStar, hzStar⟩ : ∃ zStar : ℝ, F zStar = (1 - ε) * iInf F + ε * F θ := by
      rcases eq_or_lt_of_le hε.2 with rfl | hε1; · exact ⟨θ, by ring_nf⟩
      let v := (1 - ε) * iInf F + ε * F θ
      obtain ⟨z₁, hz₁⟩ := exists_lt_of_ciInf_lt (by dsimp [v]; nlinarith [hε.1, sub_pos.mpr hF_lt] :
        iInf F < v)
      have hθz₁ : θ ≤ z₁ := by
        by_contra hnot; have hle : F θ ≤ F z₁ := hF_anti (le_of_not_ge hnot)
        dsimp only [v] at hz₁; nlinarith [hε1, hF_lt, hle]
      exact (intermediate_value_Icc' hθz₁ (CPELoss.continuous_surrogateLoss hwb).continuousOn
        ⟨hz₁.le, by dsimp [v]; nlinarith [sub_pos.mpr hε1, sub_pos.mpr hF_lt]⟩).imp fun _ h ↦ h.2
    have hsum_ge : boostingRateConst C γ (25 / 27) π * (F 0 - F zStar) ≤
        ∑ t ∈ Finset.range T, (normalizedWeight (wt t)) ^ 2 := by
      calc boostingRateConst C γ (25 / 27) π * (F 0 - F zStar)
          ≤ (T : ℝ) * (ε ^ 2 * (alphaCIL α (-θ)) ^ 2) := by
            rw [hzStar]
            exact (div_le_iff₀ (mul_pos (sq_pos_of_pos hε.1) (sq_pos_of_pos hf_pos))).mp hiter
        _ = ∑ _t ∈ Finset.range T, (ε * alphaCIL α (-θ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (mul_nonneg hε.1.le hf_pos.le)
              ((isKappaDense_iff ..).mp (hdense t (Finset.mem_range.mp ht))) 2
    have hrisk_le := hrisk zStar hsum_ge; rw [hzStar] at hrisk_le
    refine ⟨T, le_rfl, ?_⟩
    by_contra hnot_le; linarith [lt_risk_of_lt_tail hm hF_anti hF_bdd hF_lt (lt_of_not_ge hnot_le)]
  · push Not at hdense; obtain ⟨t, ht_lt, hnot⟩ := hdense
    have hkd := empiricalMarginTailProb_le_of_not_isKappaDense hm (monotone_alphaCIL hα1)
      (fun z ↦ (alphaCIL_mem_Icc hα1 z).1) hf_pos hnot
    rw [mul_div_cancel_right₀ _ hf_pos.ne'] at hkd; exact ⟨t, ht_lt.le, hkd⟩

/-- Joint non-vacuity of `genBOOST_alphaLoss_band` on `m = 2`, `α = 3`, `T = 1` using `alphaCIL 3`
and `C' := max C 1` (`a_f = 2 / (27 * C') ≤ 2 / 27`), verifying all hypotheses and deriving both
a `zStar > 0` surrogate-risk bound and an `ε < 1` margin-tail bound. -/
theorem nonvacuity_genBOOST_alphaLoss_band :
    ∃ (X : Type) (m : ℕ) (x : Fin m → X) (y : Fin m → Bool) (h : ℕ → X → ℝ)
      (WL : (Fin m → ℝ) → ℕ) (α a_f M γ π C : ℝ) (T : ℕ),
      0 < m ∧ (∃ i₀ i₁ : Fin m, y i₀ = true ∧ y i₁ = false) ∧
      (27 / 10 : ℝ) ≤ α ∧ 0 < M ∧ (7 / 50 : ℝ) ≤ γ ∧ π ∈ Ico (0 : ℝ) 1 ∧ 0 < T ∧
      BoundedWeakClassifiers x h M ∧ WeakLearningAssumption x y h WL a_f (alphaCIL α) M γ T ∧
      (∀ t < T, (2 / 5 : ℝ) ≤ normalizedWeight (pilBoostWeights (alphaCIL α) x y
        (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier)) ∧ 0 < C ∧
      (∀ z ∈ Ioo (-(holderConj α - holderConj α / α ^ 4))
          (holderConj α - holderConj α / α ^ 4),
        deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z ≤ C) ∧
      a_f ∈ Icc ((1 - (25 / 27 : ℝ)) * (1 - π) / (C * M ^ 2))
        ((1 - (25 / 27 : ℝ)) * (1 + π) / (C * M ^ 2)) ∧
      (∀ t ≤ T, ∀ i : Fin m, labelSign (y i) *
        (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier (x i) ∈
        Ioo (-(holderConj α - holderConj α / α ^ 4)) (holderConj α - holderConj α / α ^ 4)) ∧
      (∃ zStar > (0 : ℝ), empiricalSurrogateRisk (alphaLoss (α : EReal)).surrogateLoss x y
        (pilBoostRun x y h WL a_f (alphaCIL α) T).classifier ≤
        (alphaLoss (α : EReal)).surrogateLoss zStar) ∧
      (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ t ≤ T, empiricalMarginTailProb x y
        (pilBoostRun x y h WL a_f (alphaCIL α) t).classifier 0 ≤ ε) := by
  have hα1 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨C₀, _, hC₀⟩ := secondDeriv_surrogateLoss_alphaLoss_le hα1 (delta_mem_Ioo hα1)
  let C : ℝ := max C₀ 1; have hC_ge : 1 ≤ C := le_max_right C₀ 1; have hC_pos : 0 < C := by linarith
  have hC_ub : ∀ z ∈ Ioo (-(holderConj 3 - holderConj 3 / (3 : ℝ) ^ 4))
      (holderConj 3 - holderConj 3 / (3 : ℝ) ^ 4),
      deriv^[2] (alphaLoss (3 : EReal)).surrogateLoss z ≤ C :=
    fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 1)
  let a_f : ℝ := 2 / (27 * C)
  let cls := fun t ↦
    (pilBoostRun twoClassX twoClassY twoClassH twoClassWL a_f (alphaCIL 3) t).classifier
  have ha_f_mem : a_f ∈ Icc ((1 - (25 / 27 : ℝ)) * (1 - 0) / (C * (1 : ℝ) ^ 2))
      ((1 - (25 / 27 : ℝ)) * (1 + 0) / (C * (1 : ℝ) ^ 2)) := by
    rw [show (1 - (25 / 27 : ℝ)) * (1 - 0) / (C * (1 : ℝ) ^ 2) = a_f by dsimp [a_f]; ring,
      show (1 - (25 / 27 : ℝ)) * (1 + 0) / (C * (1 : ℝ) ^ 2) = a_f by dsimp [a_f]; ring]
    exact ⟨le_rfl, le_rfl⟩
  have hWLA : WeakLearningAssumption twoClassX twoClassY twoClassH twoClassWL a_f
      (alphaCIL 3) 1 1 1 := by
    rw [weakLearningAssumption_iff]; intro t ht; dsimp only
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [normalizedEdge_def, twoClass_edge, twoClass_nw0, alphaCIL_zero hα1]; norm_num
  have hw_ge : ∀ t < 1, (2 / 5 : ℝ) ≤ normalizedWeight (pilBoostWeights (alphaCIL 3) twoClassX
      twoClassY (cls t)) := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; rw [twoClass_nw0, alphaCIL_zero hα1]; norm_num
  have hband : ∀ t ≤ 1, ∀ i : Fin 2, labelSign (twoClassY i) * cls t (twoClassX i) ∈
      Ioo (-(holderConj 3 - holderConj 3 / (3 : ℝ) ^ 4))
        (holderConj 3 - holderConj 3 / (3 : ℝ) ^ 4) := fun t ht i ↦ by
    rw [show holderConj 3 - holderConj 3 / (3 : ℝ) ^ 4 = 40 / 27 by rw [holderConj_def]; norm_num]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simp only [cls, pilBoostRun_zero, pilBoostInit_classifier, mul_zero]; exact ⟨by norm_num,
      by norm_num⟩
    · rw [twoClass_margin_one, alphaCIL_zero hα1]
      have hpos : 0 < a_f * (1 / 2) := by dsimp [a_f]; positivity
      have hle : a_f * (1 / 2) ≤ 1 / 27 := by
        rw [show a_f * (1 / 2) = 1 / (27 * C) by dsimp [a_f]; ring]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hgb := genBOOST_alphaLoss_band (by norm_num : (0 : ℕ) < 2) (by norm_num : (27 / 10 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (7 / 50 : ℝ) ≤ 1)
    (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1) (by norm_num : (0 : ℕ) < 1)
    twoClass_R hWLA hw_ge hC_pos hC_ub ha_f_mem hband
  let F3 := (alphaLoss ((3 : ℝ) : EReal)).surrogateLoss
  let Q : ℝ := boostingRateConst C 1 (25 / 27) 0
  have hQ_pos : 0 < Q := by dsimp [Q]; rw [boostingRateConst_def]; positivity
  have hQ_ge : 729 / 2 ≤ Q := by
    dsimp [Q]; rw [boostingRateConst_def, show 2 * C / (1 ^ 2 * (1 - (25 / 27 : ℝ)) ^ 2 *
      (1 - 0 ^ 2)) = (729 / 2) * C by norm_num; ring]; linarith
  have hwb3 := isWellBehaved_alphaLoss (by norm_num : ((3 : ℝ) : EReal) ≠ 0)
  let zStar : ℝ := (4 * Q)⁻¹
  have hzStar_pos : 0 < zStar := inv_pos.mpr (by positivity)
  have hsum : Q * (F3 0 - F3 zStar) ≤
      ∑ t ∈ Finset.range 1, (normalizedWeight (pilBoostWeights (alphaCIL 3) twoClassX twoClassY
        (cls t))) ^ 2 := by
    rw [twoClass_sum_sq_one, alphaCIL_zero hα1]
    have hlip := CPELoss.abs_surrogateLoss_sub_le hwb3 0 zStar
    rw [zero_sub, abs_neg, abs_of_pos hzStar_pos] at hlip
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) hQ_pos.le
    have hqz : Q * zStar = 1 / 4 := by dsimp [zStar]; field_simp [hQ_pos.ne']
    linarith [hmul, hqz]
  have hF3_bdd : BddBelow (Set.range F3) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact surrogateLoss_alphaLoss_nonneg hα1 z⟩
  have hiInf_ge : 0 ≤ iInf F3 := le_ciInf fun z ↦ surrogateLoss_alphaLoss_nonneg hα1 z
  have hiInf_lt : iInf F3 < F3 0 := by
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F3 (deriv F3) zero_lt_one
      (CPELoss.continuous_surrogateLoss hwb3).continuousOn
      fun w _ ↦ (hasDerivAt_surrogateLoss_alphaLoss hα1 w).deriv ▸
        hasDerivAt_surrogateLoss_alphaLoss hα1 w
    rw [(hasDerivAt_surrogateLoss_alphaLoss hα1 c).deriv, sub_zero, div_one] at hmc
    have hg0 : alphaInvNegBayesRiskDeriv 3 (-holderConj 3) = 0 := by
      rw [← alphaNegBayesRiskDeriv_zero 3]
      exact alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα1 ⟨le_rfl, zero_le_one⟩
    have hc_pos : 0 < alphaInvNegBayesRiskDeriv 3 (-c) := by
      have hhc : holderConj 3 = 3 / 2 := by rw [holderConj_def]; norm_num
      rw [← hg0]; exact strictMonoOn_alphaInvNegBayesRiskDeriv hα1 ⟨le_rfl, by linarith⟩
        ⟨by linarith [hc.2], by linarith [hc.1]⟩ (by linarith [hc.2])
    exact (ciInf_le hF3_bdd 1).trans_lt (by linarith)
  have hF30_le : F3 0 ≤ 3 / 2 := by
    dsimp [F3]; rw [CPELoss.surrogateLoss_def]
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨v, hv, rfl⟩; dsimp only
    rw [neg_zero, zero_mul, zero_add, bayesRisk_alphaLoss_of_one_lt hα1 hv, holderConj_def]
    have hnn : 0 ≤ (v ^ (3 : ℝ) + (1 - v) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ :=
      Real.rpow_nonneg
        (add_nonneg (Real.rpow_nonneg hv.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2) _)) _
    nlinarith
  let ε : ℝ := 1 - (24 * Q)⁻¹
  have hε_half : 1 / 2 < ε := by
    dsimp [ε]
    linarith [inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (show (1 / 2 : ℝ)⁻¹ < 24 * Q by norm_num; linarith)]
  have hε_lt : ε < 1 := by dsimp [ε]; linarith [inv_pos.mpr (by linarith : 0 < 24 * Q)]
  have hiter : Q * (F3 0 - ((1 - ε) * iInf F3 + ε * F3 0)) /
      (ε ^ 2 * (alphaCIL 3 (-0)) ^ 2) ≤ ((1 : ℕ) : ℝ) := by
    rw [neg_zero, alphaCIL_zero hα1, show F3 0 - ((1 - ε) * iInf F3 + ε * F3 0) =
      (1 - ε) * (F3 0 - iInf F3) by ring, div_le_iff₀ (by positivity)]
    have h1 : Q * ((1 - ε) * (F3 0 - iInf F3)) ≤ 1 / 16 := by
      have h2 : Q * ((24 * Q)⁻¹ * (3 / 2)) = 1 / 16 := by field_simp [hQ_pos.ne']; norm_num
      have h3 : (1 - ε) * (F3 0 - iInf F3) ≤ (24 * Q)⁻¹ * (3 / 2) := by
        rw [show 1 - ε = (24 * Q)⁻¹ by dsimp [ε]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [hQ_pos]
    nlinarith
  exact ⟨Bool, 2, twoClassX, twoClassY, twoClassH, twoClassWL, 3, a_f, 1, 1, 0, C, 1,
    by norm_num, ⟨0, 1, rfl, rfl⟩, by norm_num, by norm_num, by norm_num, ⟨le_rfl, zero_lt_one⟩,
    by norm_num, twoClass_R, hWLA, hw_ge, hC_pos, hC_ub, ha_f_mem, hband,
    ⟨zStar, hzStar_pos, hgb.1 zStar hsum⟩, ⟨ε, ⟨by linarith, hε_lt⟩,
    hgb.2 0 le_rfl ε ⟨by linarith, hε_lt.le⟩ (by rw [neg_zero, alphaCIL_zero hα1]; norm_num)
      hiInf_lt hiter⟩⟩

end Papers.arxiv_2106_09920
