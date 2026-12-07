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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Variance Reduction for Empirical Uplift Curve Estimators

This file formalizes the empirical uplift curve construction rules $V_1$, $V_2$, and their convex
linear combination $V_\nu = (1 - \nu) V_1 + \nu V_2$, together with their pointwise unbiasedness,
second moments, covariance, exact derivative with respect to $\nu$, and unique variance-minimizing
weight $\nu^*$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_00537.v1Step`, `Papers.arxiv_2107_00537.v2Step`: unweighted $+1 / -1 / 0$
  increment rules for the traditional ($V_1$) and inverted-label ($V_2$) uplift curves, along with
  their balanced algebraic representations (`v1Step_eq_balanced`, `v2Step_eq_balanced`).
* `Papers.arxiv_2107_00537.empiricalV1`, `Papers.arxiv_2107_00537.empiricalV2`,
  `Papers.arxiv_2107_00537.empiricalVNu`: empirical uplift curve prefix estimators on a dataset
  sorted by a permutation $\phi \in \mathfrak{S}_N$.
* `Papers.arxiv_2107_00537.ResponseCategory`, `Papers.arxiv_2107_00537.catOutcome`,
  `Papers.arxiv_2107_00537.rctCategoryMeasure`: the four noiseless potential-outcome user groups
  (`CO`, `ST`, `LC`, `SD`) and the associated 8-atom randomized controlled trial probability
  measure with conditional outcome identities (`rctCategoryMeasure_cond_true`,
  `rctCategoryMeasure_cond_false`, `rctCategoryMeasure_uplift`).
* `Papers.arxiv_2107_00537.rescaledQ1`, `Papers.arxiv_2107_00537.rescaledQ2`,
  `Papers.arxiv_2107_00537.rescaledQNu`: propensity-rescaled single-unit uplift increments
  $Q_1(\alpha)$, $Q_2(\alpha)$, and $Q_\nu(\alpha)$ on an arbitrary probability space, together
  with `prefixV1`, `prefixV2`, and `prefixVNu` for $m$-element i.i.d. prefixes.
* `Papers.arxiv_2107_00537.integral_rescaledQ1`, `Papers.arxiv_2107_00537.integral_rescaledQ2`,
  `Papers.arxiv_2107_00537.integral_rescaledQNu`, `Papers.arxiv_2107_00537.integral_prefixVNu`:
  pointwise unbiasedness on general probability spaces and for $m$-sample i.i.d. sums.
* `Papers.arxiv_2107_00537.integral_sq_rescaledQ1`,
  `Papers.arxiv_2107_00537.integral_sq_rescaledQ2`,
  `Papers.arxiv_2107_00537.covariance_rescaledQ1_rescaledQ2`,
  `Papers.arxiv_2107_00537.variance_rescaledQNu`,
  `Papers.arxiv_2107_00537.variance_prefixVNu`: exact second moments, covariance, and variance
  decompositions.
* `Papers.arxiv_2107_00537.deriv_variance_rescaledQNu`,
  `Papers.arxiv_2107_00537.optimalNu`,
  `Papers.arxiv_2107_00537.variance_rescaledQNu_strict_min`,
  `Papers.arxiv_2107_00537.optimalNu_add_prob_outcome_true`,
  `Papers.arxiv_2107_00537.optimalNu_balanced_eq_prob_outcome_true`: exact derivative of
  $\nu \mapsto \mathrm{Var}(Q_\nu(\alpha))$, unique global variance minimizer
  $\nu^* = p_1 (1 - \alpha) + p_0 \alpha \in [0, 1]$, marginal-outcome identity, balanced RCT
  specialization ($\alpha = 1/2$), and concrete strict variance reduction over $V_1$ and $V_2$.

## Source correspondence

* Section 4.5 (`main.tex`, line 763): empirical $V_1$ prefix estimator $\widehat{V}(k)$.
* Section 7.1–7.3 (`main.tex`, lines 1040–1152): $V_1$ and $V_2$ increment tables, $V_\nu$
  definition, and optimal variance-reducing weight $\nu^*$.
* Appendix C (`appendix_v1_v2.tex`, lines 1–255): 4-category RCT distribution, rescaled increments
  $Q_1(\alpha)$, $Q_2(\alpha)$, $Q_\nu(\alpha)$, pointwise unbiasedness, second moments,
  covariance, derivative of $\mathrm{Var}(Q_\nu(\alpha))$, and closed-form minimizer $\nu^*$.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_00537

/-! ### Section 1: Empirical $V_1$, $V_2$, and $V_\nu$ Step Rules and Estimators -/

/-- Convert a Boolean indicator in $\{0, 1\}$ to its real value in $\{0, 1\} \subset \mathbb{R}$. -/
def boolToReal01 (b : Bool) : ℝ :=
  if b then 1 else 0

theorem boolToReal01_def (b : Bool) : boolToReal01 b = if b then 1 else 0 := by rfl

@[simp, grind =] theorem boolToReal01_true : boolToReal01 true = 1 := by rfl
@[simp, grind =] theorem boolToReal01_false : boolToReal01 false = 0 := by rfl

/-- Unweighted single-unit step rule for the traditional uplift curve $V_1$:
$+1$ if treated with positive outcome ($t = 1 \wedge y = 1$), $-1$ if control with positive outcome
($t = 0 \wedge y = 1$), and $0$ when $y = 0$. -/
def v1Step (y t : Bool) : ℝ :=
  if y then (if t then 1 else -1) else 0

theorem v1Step_def (y t : Bool) : v1Step y t = if y then (if t then 1 else -1) else 0 := by rfl

@[simp, grind =] theorem v1Step_false_false : v1Step false false = 0 := by rfl
@[simp, grind =] theorem v1Step_false_true : v1Step false true = 0 := by rfl
@[simp, grind =] theorem v1Step_true_false : v1Step true false = -1 := by rfl
@[simp, grind =] theorem v1Step_true_true : v1Step true true = 1 := by rfl

/-- Unweighted single-unit step rule for the inverted-label uplift curve $V_2$:
$+1$ if control with null outcome ($t = 0 \wedge y = 0$), $-1$ if treated with null outcome
($t = 1 \wedge y = 0$), and $0$ when $y = 1$. -/
def v2Step (y t : Bool) : ℝ :=
  if y then 0 else (if t then -1 else 1)

theorem v2Step_def (y t : Bool) : v2Step y t = if y then 0 else (if t then -1 else 1) := by rfl

@[simp, grind =] theorem v2Step_false_false : v2Step false false = 1 := by rfl
@[simp, grind =] theorem v2Step_false_true : v2Step false true = -1 := by rfl
@[simp, grind =] theorem v2Step_true_false : v2Step true false = 0 := by rfl
@[simp, grind =] theorem v2Step_true_true : v2Step true true = 0 := by rfl

/-- Balanced algebraic representation $Q_1 = Y (2T - 1)$ for the $V_1$ step rule. -/
theorem v1Step_eq_balanced (y t : Bool) :
    v1Step y t = boolToReal01 y * (2 * boolToReal01 t - 1) := by
  cases y <;> cases t <;> norm_num

/-- Balanced algebraic representation $Q_2 = (Y - 1)(2T - 1)$ for the $V_2$ step rule. -/
theorem v2Step_eq_balanced (y t : Bool) :
    v2Step y t = (boolToReal01 y - 1) * (2 * boolToReal01 t - 1) := by
  cases y <;> cases t <;> norm_num

/-- Pointwise orthogonality of the unweighted $V_1$ and $V_2$ step rules: because $V_1$ is
supported on $y = 1$ and $V_2$ is supported on $y = 0$, their product vanishes identically. -/
@[simp, grind =]
theorem v1Step_mul_v2Step (y t : Bool) : v1Step y t * v2Step y t = 0 := by
  cases y <;> cases t <;> norm_num

/-- Indicator-difference form of `v1Step` matching
$\mathbb{1}(t = 1 \wedge y = 1) - \mathbb{1}(t = 0 \wedge y = 1)$. -/
theorem v1Step_eq_indicator_sub (y t : Bool) :
    v1Step y t =
      (if t = true ∧ y = true then (1 : ℝ) else 0) -
        (if t = false ∧ y = true then (1 : ℝ) else 0) := by
  cases y <;> cases t <;> norm_num

/-- Indicator-difference form of `v2Step` matching
$\mathbb{1}(t = 0 \wedge y = 0) - \mathbb{1}(t = 1 \wedge y = 0)$. -/
theorem v2Step_eq_indicator_sub (y t : Bool) :
    v2Step y t =
      (if t = false ∧ y = false then (1 : ℝ) else 0) -
        (if t = true ∧ y = false then (1 : ℝ) else 0) := by
  cases y <;> cases t <;> norm_num

/-- Empirical traditional uplift curve value $\widehat{V}_1(k)$ at prefix length $k$ on an
$N$-sample dataset sorted by permutation $\phi \in \mathfrak{S}_N$. -/
def empiricalV1 (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k), v1Step (y (ϕ i)) (t (ϕ i))

theorem empiricalV1_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) :
    empiricalV1 N ϕ y t k =
      (1 / (N : ℝ)) *
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k),
          v1Step (y (ϕ i)) (t (ϕ i)) := by rfl

@[simp, grind =]
theorem empiricalV1_zero (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    empiricalV1 N ϕ y t 0 = 0 := by simp [empiricalV1]

/-- Empirical inverted-label uplift curve value $\widehat{V}_2(k)$ at prefix length $k$ on an
$N$-sample dataset sorted by permutation $\phi \in \mathfrak{S}_N$. -/
def empiricalV2 (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k), v2Step (y (ϕ i)) (t (ϕ i))

theorem empiricalV2_def (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) :
    empiricalV2 N ϕ y t k =
      (1 / (N : ℝ)) *
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k),
          v2Step (y (ϕ i)) (t (ϕ i)) := by rfl

@[simp, grind =]
theorem empiricalV2_zero (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    empiricalV2 N ϕ y t 0 = 0 := by simp [empiricalV2]

/-- Empirical linear-combination uplift curve estimator
$\widehat{V}_\nu(k) = (1 - \nu) \widehat{V}_1(k) + \nu \widehat{V}_2(k)$. -/
def empiricalVNu (ν : ℝ) (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) : ℝ :=
  (1 - ν) * empiricalV1 N ϕ y t k + ν * empiricalV2 N ϕ y t k

theorem empiricalVNu_def (ν : ℝ) (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) :
    empiricalVNu ν N ϕ y t k = (1 - ν) * empiricalV1 N ϕ y t k + ν * empiricalV2 N ϕ y t k := by
  rfl

@[simp, grind =]
theorem empiricalVNu_zero_weight (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) :
    empiricalVNu 0 N ϕ y t k = empiricalV1 N ϕ y t k := by simp [empiricalVNu]

@[simp, grind =]
theorem empiricalVNu_one_weight (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) (k : ℕ) :
    empiricalVNu 1 N ϕ y t k = empiricalV2 N ϕ y t k := by simp [empiricalVNu]

@[simp, grind =]
theorem empiricalVNu_zero_prefix (ν : ℝ) (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool) :
    empiricalVNu ν N ϕ y t 0 = 0 := by simp [empiricalVNu]

theorem empiricalVNu_eq_sum (ν : ℝ) (N : ℕ) (ϕ : Equiv.Perm (Fin N)) (y t : Fin N → Bool)
    (k : ℕ) :
    empiricalVNu ν N ϕ y t k =
      (1 / (N : ℝ)) *
        ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i ↦ i.1 < k),
          ((1 - ν) * v1Step (y (ϕ i)) (t (ϕ i)) + ν * v2Step (y (ϕ i)) (t (ϕ i))) := by
  simp only [empiricalVNu, empiricalV1, empiricalV2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-! ### Section 2: 4-Category RCT Probability Law (`ResponseCategory` & `rctCategoryMeasure`) -/

/-- The four principal noiseless potential-outcome response categories:
Convincible (`CO`), Sure Thing (`ST`), Lost Cause (`LC`), and Sleeping Dog (`SD`). -/
inductive ResponseCategory : Type
  | CO : ResponseCategory
  | ST : ResponseCategory
  | LC : ResponseCategory
  | SD : ResponseCategory
  deriving DecidableEq, Repr

/-- Finite enumeration of the four deterministic potential-outcome categories. -/
instance instFintypeResponseCategory : Fintype ResponseCategory where
  elems := {.CO, .ST, .LC, .SD}
  complete c := by cases c <;> simp

/-- Discrete measurable space on `ResponseCategory`. -/
instance instMeasurableSpaceResponseCategory : MeasurableSpace ResponseCategory := ⊤

/-- Every subset of `ResponseCategory` is measurable. -/
instance instDiscreteMeasurableSpaceResponseCategory : DiscreteMeasurableSpace ResponseCategory :=
  ⟨fun _ ↦ trivial⟩

theorem sum_responseCategory {M : Type*} [AddCommMonoid M] (f : ResponseCategory → M) :
    ∑ c : ResponseCategory, f c = f .CO + f .ST + f .LC + f .SD := by
  change ∑ c ∈ ({.CO, .ST, .LC, .SD} : Finset ResponseCategory), f c = _
  simp [add_assoc]

/-- Deterministic potential outcome $y^{(t)}$ of a user in `ResponseCategory` `c` under binary
treatment $t \in \{0, 1\}$. -/
def catOutcome (c : ResponseCategory) (t : Bool) : Bool :=
  match c with
  | .CO => t
  | .ST => true
  | .LC => false
  | .SD => !t

theorem catOutcome_def (c : ResponseCategory) (t : Bool) :
    catOutcome c t =
      match c with
      | .CO => t
      | .ST => true
      | .LC => false
      | .SD => !t := by rfl

@[simp, grind =] theorem catOutcome_CO (t : Bool) : catOutcome .CO t = t := by rfl
@[simp, grind =] theorem catOutcome_ST (t : Bool) : catOutcome .ST t = true := by rfl
@[simp, grind =] theorem catOutcome_LC (t : Bool) : catOutcome .LC t = false := by rfl
@[simp, grind =] theorem catOutcome_SD (t : Bool) : catOutcome .SD t = !t := by rfl

/-- Individual treatment effect $\tau(c) = y^{(1)}(c) - y^{(0)}(c) \in \{-1, 0, 1\}$ for each
response category. -/
def catITE (c : ResponseCategory) : ℝ :=
  boolToReal01 (catOutcome c true) - boolToReal01 (catOutcome c false)

@[simp, grind =] theorem catITE_CO : catITE .CO = 1 := by simp [catITE]
@[simp, grind =] theorem catITE_ST : catITE .ST = 0 := by simp [catITE]
@[simp, grind =] theorem catITE_LC : catITE .LC = 0 := by simp [catITE]
@[simp, grind =] theorem catITE_SD : catITE .SD = -1 := by simp [catITE]

/-- Real probability mass assigned to an atom `(c, t)` in the 8-outcome RCT distribution with
category weights `β` and constant treatment propensity `α`. -/
def rctAtomProb (β : ResponseCategory → ℝ) (α : ℝ) (p : ResponseCategory × Bool) : ℝ :=
  β p.1 * (if p.2 then α else 1 - α)

theorem rctAtomProb_def (β : ResponseCategory → ℝ) (α : ℝ) (p : ResponseCategory × Bool) :
    rctAtomProb β α p = β p.1 * (if p.2 then α else 1 - α) := by rfl

private theorem rctAtomProb_nonneg {β : ResponseCategory → ℝ} (hβ_nonneg : ∀ c, 0 ≤ β c)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (p : ResponseCategory × Bool) :
    0 ≤ rctAtomProb β α p := by
  rcases p with ⟨c, _ | _⟩ <;> simp only [rctAtomProb]
  · exact mul_nonneg (hβ_nonneg c) (sub_nonneg.mpr hα.2)
  · exact mul_nonneg (hβ_nonneg c) hα.1

private theorem sum_rctAtomProb_ennreal {β : ResponseCategory → ℝ} (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∑ p : ResponseCategory × Bool, ENNReal.ofReal (rctAtomProb β α p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ rctAtomProb_nonneg hβ_nonneg hα p)]
  have hsum : ∑ p : ResponseCategory × Bool, rctAtomProb β α p = 1 := by
    rw [Fintype.sum_prod_type]
    have hc : ∀ c : ResponseCategory, ∑ b : Bool, rctAtomProb β α (c, b) = β c := fun c ↦ by
      rw [Fintype.sum_bool]; dsimp [rctAtomProb]; ring
    simp_rw [hc, hβ_sum]
  rw [hsum, ENNReal.ofReal_one]

/-- Probability mass function on `ResponseCategory × Bool` for an RCT with category weights `β`
and independent treatment propensity `α ∈ [0, 1]`. -/
def rctCategoryPMF (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) : PMF (ResponseCategory × Bool) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (rctAtomProb β α p))
    (sum_rctAtomProb_ennreal hβ_nonneg hβ_sum hα)

/-- Genuine 8-atom probability measure on `ResponseCategory × Bool` representing an RCT where user
category $C \sim \beta$ and binary treatment $T \sim \mathrm{Ber}(\alpha)$ are independent. -/
def rctCategoryMeasure (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    Measure (ResponseCategory × Bool) :=
  (rctCategoryPMF β hβ_nonneg hβ_sum α hα).toMeasure

theorem rctCategoryMeasure_def (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    rctCategoryMeasure β hβ_nonneg hβ_sum α hα =
      (rctCategoryPMF β hβ_nonneg hβ_sum α hα).toMeasure := by rfl

/-- `rctCategoryMeasure` is a probability measure on `ResponseCategory × Bool`. -/
instance instIsProbabilityMeasureRctCategoryMeasure (β : ResponseCategory → ℝ)
    (hβ_nonneg : ∀ c, 0 ≤ β c) (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rctCategoryMeasure β hβ_nonneg hβ_sum α hα) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp]
theorem rctCategoryMeasure_real_singleton (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) (p : ResponseCategory × Bool) :
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real {p} = rctAtomProb β α p := by
  rw [Measure.real, rctCategoryMeasure,
    PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), rctCategoryPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (rctAtomProb_nonneg hβ_nonneg hα p)]

theorem rctCategoryMeasure_real_apply (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1)
    (s : Set (ResponseCategory × Bool)) :
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real s =
      ∑ p : ResponseCategory × Bool, s.indicator (rctAtomProb β α) p := by
  classical
  have hs : s = (s.toFinite.toFinset : Set (ResponseCategory × Bool)) :=
    (Set.Finite.coe_toFinset _).symm
  conv_lhs =>
    rw [hs,
      ← sum_measureReal_singleton
        (μ := rctCategoryMeasure β hβ_nonneg hβ_sum α hα) s.toFinite.toFinset]
  have hsing : ∀ p ∈ s.toFinite.toFinset,
      (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real {p} = rctAtomProb β α p :=
    fun p _ ↦ rctCategoryMeasure_real_singleton β hβ_nonneg hβ_sum α hα p
  rw [Finset.sum_congr rfl hsing, ← Finset.sum_indicator_subset _ s.toFinite.toFinset.subset_univ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ s <;> simp [Set.indicator, hp]

@[simp]
theorem rctCategoryMeasure_treat_true (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real {p | p.2 = true} = α := by
  rw [rctCategoryMeasure_real_apply, Fintype.sum_prod_type]
  have hc : ∀ c : ResponseCategory,
      ∑ b : Bool, {p : ResponseCategory × Bool | p.2 = true}.indicator (rctAtomProb β α) (c, b) =
        β c * α := fun c ↦ by
    rw [Fintype.sum_bool]; simp [Set.indicator, rctAtomProb]
  simp_rw [hc, ← Finset.sum_mul, hβ_sum, one_mul]

@[simp]
theorem rctCategoryMeasure_treat_false (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real {p | p.2 = false} = 1 - α := by
  rw [rctCategoryMeasure_real_apply, Fintype.sum_prod_type]
  have hc : ∀ c : ResponseCategory,
      ∑ b : Bool, {p : ResponseCategory × Bool | p.2 = false}.indicator (rctAtomProb β α) (c, b) =
        β c * (1 - α) := fun c ↦ by
    rw [Fintype.sum_bool]; simp [Set.indicator, rctAtomProb]
  simp_rw [hc, ← Finset.sum_mul, hβ_sum, one_mul]

/-- Under `rctCategoryMeasure`, the category projection `Prod.fst` and treatment assignment
`Prod.snd` are stochastically independent. -/
theorem rctCategoryMeasure_indepFun (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    IndepFun Prod.fst Prod.snd (rctCategoryMeasure β hβ_nonneg hβ_sum α hα) := by
  classical
  let μ := rctCategoryMeasure β hβ_nonneg hβ_sum α hα
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)), ENNReal.toReal_mul]
  change (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) =
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real (Prod.fst ⁻¹' s) *
      (rctCategoryMeasure β hβ_nonneg hβ_sum α hα).real (Prod.snd ⁻¹' t)
  simp_rw [rctCategoryMeasure_real_apply, Fintype.sum_prod_type]
  have h1 : ∀ c b,
      (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t).indicator (rctAtomProb β α) (c, b) =
        (if c ∈ s then β c else 0) * (if b ∈ t then (if b then α else 1 - α) else 0) := by
    intro c b
    by_cases hc : c ∈ s <;> by_cases hb : b ∈ t <;> simp [Set.indicator, hc, hb, rctAtomProb]
  have h2 : ∀ c b,
      (Prod.fst ⁻¹' s).indicator (rctAtomProb β α) (c, b) =
        (if c ∈ s then β c else 0) * (if b then α else 1 - α) := by
    intro c b; by_cases hc : c ∈ s <;> simp [Set.indicator, hc, rctAtomProb]
  have h3 : ∀ c b,
      (Prod.snd ⁻¹' t).indicator (rctAtomProb β α) (c, b) =
        β c * (if b ∈ t then (if b then α else 1 - α) else 0) := by
    intro c b; by_cases hb : b ∈ t <;> simp [Set.indicator, hb, rctAtomProb]
  simp_rw [h1, h2, h3, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_b : ∑ x : Bool, (if x = true then α else 1 - α) = 1 := by
    rw [Fintype.sum_bool]; norm_num
  rw [hsum_b, mul_one, hβ_sum, one_mul]

/-- Conditional probability $p_1 = \mathbb{P}(Y = 1 \mid T = 1) = \beta_{\mathrm{CO}} +
\beta_{\mathrm{ST}}$ under the 4-category RCT distribution when $\alpha \in (0, 1)$. -/
theorem rctCategoryMeasure_cond_true (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ((rctCategoryMeasure β hβ_nonneg hβ_sum α ⟨hα.1.le, hα.2.le⟩)[|{p | p.2 = true}]).real
      {p | catOutcome p.1 p.2 = true} = β .CO + β .ST := by
  let hα' : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2.le⟩
  have hm : MeasurableSet {p : ResponseCategory × Bool | p.2 = true} := .of_discrete
  rw [Measure.real, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((rctCategoryMeasure β hβ_nonneg hβ_sum α hα').real {p | p.2 = true})⁻¹ *
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα').real
      ({p | p.2 = true} ∩ {p | catOutcome p.1 p.2 = true}) = β .CO + β .ST
  rw [rctCategoryMeasure_treat_true, rctCategoryMeasure_real_apply, Fintype.sum_prod_type,
    sum_responseCategory]
  simp only [Fintype.sum_bool, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, rctAtomProb,
    catOutcome_CO, catOutcome_ST, catOutcome_LC, catOutcome_SD]
  norm_num
  have hα_ne : α ≠ 0 := hα.1.ne'
  field_simp [hα_ne]

/-- Conditional probability $p_0 = \mathbb{P}(Y = 1 \mid T = 0) = \beta_{\mathrm{ST}} +
\beta_{\mathrm{SD}}$ under the 4-category RCT distribution when $\alpha \in (0, 1)$. -/
theorem rctCategoryMeasure_cond_false (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ((rctCategoryMeasure β hβ_nonneg hβ_sum α ⟨hα.1.le, hα.2.le⟩)[|{p | p.2 = false}]).real
      {p | catOutcome p.1 p.2 = true} = β .ST + β .SD := by
  let hα' : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2.le⟩
  have hm : MeasurableSet {p : ResponseCategory × Bool | p.2 = false} := .of_discrete
  rw [Measure.real, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((rctCategoryMeasure β hβ_nonneg hβ_sum α hα').real {p | p.2 = false})⁻¹ *
    (rctCategoryMeasure β hβ_nonneg hβ_sum α hα').real
      ({p | p.2 = false} ∩ {p | catOutcome p.1 p.2 = true}) = β .ST + β .SD
  rw [rctCategoryMeasure_treat_false, rctCategoryMeasure_real_apply, Fintype.sum_prod_type,
    sum_responseCategory]
  simp only [Fintype.sum_bool, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, rctAtomProb,
    catOutcome_CO, catOutcome_ST, catOutcome_LC, catOutcome_SD]
  norm_num
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [h1α_ne]

/-- Uplift identity $p_1 - p_0 = \beta_{\mathrm{CO}} - \beta_{\mathrm{SD}}$ under the 4-category
RCT distribution, showing that Sure Thing (`ST`) and Lost Cause (`LC`) contributions cancel. -/
theorem rctCategoryMeasure_uplift (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ((rctCategoryMeasure β hβ_nonneg hβ_sum α ⟨hα.1.le, hα.2.le⟩)[|{p | p.2 = true}]).real
        {p | catOutcome p.1 p.2 = true} -
      ((rctCategoryMeasure β hβ_nonneg hβ_sum α ⟨hα.1.le, hα.2.le⟩)[|{p | p.2 = false}]).real
        {p | catOutcome p.1 p.2 = true} =
      β .CO - β .SD := by
  rw [rctCategoryMeasure_cond_true β hβ_nonneg hβ_sum hα,
    rctCategoryMeasure_cond_false β hβ_nonneg hβ_sum hα]
  ring

/-! ### Section 3: Rescaled Increments $Q_1(\alpha)$, $Q_2(\alpha)$, and $Q_\nu(\alpha)$ -/

/-- Propensity-rescaled single-unit uplift increment $Q_1(\alpha)$ for the $V_1$ rule on an
arbitrary sample space $\Omega$. -/
def rescaledQ1 {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) : ℝ :=
  v1Step (Y ω) (T ω) / (if T ω then α else 1 - α)

theorem rescaledQ1_def {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQ1 α Y T ω = v1Step (Y ω) (T ω) / (if T ω then α else 1 - α) := by rfl

/-- Propensity-rescaled single-unit uplift increment $Q_2(\alpha)$ for the $V_2$ rule on an
arbitrary sample space $\Omega$. -/
def rescaledQ2 {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) : ℝ :=
  v2Step (Y ω) (T ω) / (if T ω then α else 1 - α)

theorem rescaledQ2_def {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQ2 α Y T ω = v2Step (Y ω) (T ω) / (if T ω then α else 1 - α) := by rfl

/-- Convex-combination propensity-rescaled uplift increment
$Q_\nu(\alpha) = (1 - \nu) Q_1(\alpha) + \nu Q_2(\alpha)$. -/
def rescaledQNu {Ω : Type*} (α ν : ℝ) (Y T : Ω → Bool) (ω : Ω) : ℝ :=
  (1 - ν) * rescaledQ1 α Y T ω + ν * rescaledQ2 α Y T ω

theorem rescaledQNu_def {Ω : Type*} (α ν : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQNu α ν Y T ω = (1 - ν) * rescaledQ1 α Y T ω + ν * rescaledQ2 α Y T ω := by rfl

@[simp, grind =]
theorem rescaledQNu_zero {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQNu α 0 Y T ω = rescaledQ1 α Y T ω := by simp [rescaledQNu]

@[simp, grind =]
theorem rescaledQNu_one {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQNu α 1 Y T ω = rescaledQ2 α Y T ω := by simp [rescaledQNu]

/-! #### Complete 4-row evaluation table for $Q_1(\alpha)$ and $Q_2(\alpha)$ -/

@[simp, grind =]
theorem rescaledQ1_false_false {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = false) (hT : T ω = false) :
    rescaledQ1 α Y T ω = 0 := by simp [rescaledQ1, hY, hT]

@[simp, grind =]
theorem rescaledQ1_false_true {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = false) (hT : T ω = true) :
    rescaledQ1 α Y T ω = 0 := by simp [rescaledQ1, hY, hT]

@[simp, grind =]
theorem rescaledQ1_true_false {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = true) (hT : T ω = false) :
    rescaledQ1 α Y T ω = -1 / (1 - α) := by simp [rescaledQ1, hY, hT]

@[simp, grind =]
theorem rescaledQ1_true_true {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = true) (hT : T ω = true) :
    rescaledQ1 α Y T ω = 1 / α := by simp [rescaledQ1, hY, hT]

@[simp, grind =]
theorem rescaledQ2_false_false {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = false) (hT : T ω = false) :
    rescaledQ2 α Y T ω = 1 / (1 - α) := by simp [rescaledQ2, hY, hT]

@[simp, grind =]
theorem rescaledQ2_false_true {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = false) (hT : T ω = true) :
    rescaledQ2 α Y T ω = -1 / α := by simp [rescaledQ2, hY, hT]

@[simp, grind =]
theorem rescaledQ2_true_false {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = true) (hT : T ω = false) :
    rescaledQ2 α Y T ω = 0 := by simp [rescaledQ2, hY, hT]

@[simp, grind =]
theorem rescaledQ2_true_true {Ω : Type*} (α : ℝ) {Y T : Ω → Bool} {ω : Ω}
    (hY : Y ω = true) (hT : T ω = true) :
    rescaledQ2 α Y T ω = 0 := by simp [rescaledQ2, hY, hT]

/-- At balanced propensity $\alpha = 1/2$, the rescaled increment $Q_1(1/2)$ equals twice the
unweighted $+1 / -1$ step rule `v1Step`. -/
theorem rescaledQ1_half {Ω : Type*} (Y T : Ω → Bool) (ω : Ω) :
    rescaledQ1 (1 / 2) Y T ω = 2 * v1Step (Y ω) (T ω) := by
  unfold rescaledQ1; cases Y ω <;> cases T ω <;> norm_num

/-- At balanced propensity $\alpha = 1/2$, the rescaled increment $Q_2(1/2)$ equals twice the
unweighted $+1 / -1$ step rule `v2Step`. -/
theorem rescaledQ2_half {Ω : Type*} (Y T : Ω → Bool) (ω : Ω) :
    rescaledQ2 (1 / 2) Y T ω = 2 * v2Step (Y ω) (T ω) := by
  unfold rescaledQ2; cases Y ω <;> cases T ω <;> norm_num

/-- Pointwise orthogonality $Q_1(\alpha)(\omega) \cdot Q_2(\alpha)(\omega) = 0$ for all $\omega$:
$Q_1(\alpha)$ vanishes when $Y(\omega) = 0$ while $Q_2(\alpha)$ vanishes when $Y(\omega) = 1$. -/
@[simp, grind =]
theorem rescaledQ1_mul_rescaledQ2 {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) (ω : Ω) :
    rescaledQ1 α Y T ω * rescaledQ2 α Y T ω = 0 := by
  unfold rescaledQ1 rescaledQ2; cases Y ω <;> cases T ω <;> simp

theorem rescaledQ1_mul_rescaledQ2_fun {Ω : Type*} (α : ℝ) (Y T : Ω → Bool) :
    rescaledQ1 α Y T * rescaledQ2 α Y T = 0 := by
  ext ω; exact rescaledQ1_mul_rescaledQ2 α Y T ω

/-! ### Section 4: Measurability, $L^2$ Integrability, and Pointwise Unbiasedness -/

section GeneralProbabilitySpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private theorem rescaledQ1_eq_indicator {α : ℝ} (Y T : Ω → Bool) :
    rescaledQ1 α Y T =
      {ω | Y ω = true ∧ T ω = true}.indicator (fun _ ↦ 1 / α) +
        {ω | Y ω = true ∧ T ω = false}.indicator (fun _ ↦ -(1 / (1 - α))) := by
  ext ω
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, rescaledQ1]
  cases Y ω <;> cases T ω <;> simp [neg_div]

private theorem rescaledQ2_eq_indicator {α : ℝ} (Y T : Ω → Bool) :
    rescaledQ2 α Y T =
      {ω | Y ω = false ∧ T ω = false}.indicator (fun _ ↦ 1 / (1 - α)) +
        {ω | Y ω = false ∧ T ω = true}.indicator (fun _ ↦ -(1 / α)) := by
  ext ω
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, rescaledQ2]
  cases Y ω <;> cases T ω <;> simp [neg_div]

private theorem rescaledQ1_sq_eq_indicator {α : ℝ} (Y T : Ω → Bool) :
    (fun ω ↦ (rescaledQ1 α Y T ω) ^ 2) =
      {ω | Y ω = true ∧ T ω = true}.indicator (fun _ ↦ 1 / α ^ 2) +
        {ω | Y ω = true ∧ T ω = false}.indicator (fun _ ↦ 1 / (1 - α) ^ 2) := by
  ext ω
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, rescaledQ1]
  cases Y ω <;> cases T ω <;> simp [div_pow]

private theorem rescaledQ2_sq_eq_indicator {α : ℝ} (Y T : Ω → Bool) :
    (fun ω ↦ (rescaledQ2 α Y T ω) ^ 2) =
      {ω | Y ω = false ∧ T ω = false}.indicator (fun _ ↦ 1 / (1 - α) ^ 2) +
        {ω | Y ω = false ∧ T ω = true}.indicator (fun _ ↦ 1 / α ^ 2) := by
  ext ω
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, rescaledQ2]
  cases Y ω <;> cases T ω <;> simp [div_pow]

private theorem measurableSet_outcome_treat {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) (y t : Bool) :
    MeasurableSet {ω | Y ω = y ∧ T ω = t} :=
  (hY (measurableSet_singleton y)).inter (hT (measurableSet_singleton t))

theorem measurable_rescaledQ1 (α : ℝ) {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T) :
    Measurable (rescaledQ1 α Y T) := by
  rw [rescaledQ1_eq_indicator]
  exact (measurable_const.indicator (measurableSet_outcome_treat hY hT true true)).add
    (measurable_const.indicator (measurableSet_outcome_treat hY hT true false))

theorem measurable_rescaledQ2 (α : ℝ) {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T) :
    Measurable (rescaledQ2 α Y T) := by
  rw [rescaledQ2_eq_indicator]
  exact (measurable_const.indicator (measurableSet_outcome_treat hY hT false false)).add
    (measurable_const.indicator (measurableSet_outcome_treat hY hT false true))

theorem measurable_rescaledQNu (α ν : ℝ) {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) :
    Measurable (rescaledQNu α ν Y T) :=
  ((measurable_rescaledQ1 α hY hT).const_mul (1 - ν)).add
    ((measurable_rescaledQ2 α hY hT).const_mul ν)

/-- On any finite measure space, `rescaledQ1` belongs to $L^2(\mu)$ because it takes at most three
finite values. -/
theorem memLp_rescaledQ1 [IsFiniteMeasure μ] (α : ℝ) {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) :
    MemLp (rescaledQ1 α Y T) 2 μ := by
  refine MemLp.of_bound (measurable_rescaledQ1 α hY hT).aestronglyMeasurable
    (max |1 / α| |1 / (1 - α)|) (Filter.Eventually.of_forall fun ω ↦ ?_)
  unfold rescaledQ1; cases Y ω <;> cases T ω <;> simp [Real.norm_eq_abs, neg_div]

/-- On any finite measure space, `rescaledQ2` belongs to $L^2(\mu)$ because it takes at most three
finite values. -/
theorem memLp_rescaledQ2 [IsFiniteMeasure μ] (α : ℝ) {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) :
    MemLp (rescaledQ2 α Y T) 2 μ := by
  refine MemLp.of_bound (measurable_rescaledQ2 α hY hT).aestronglyMeasurable
    (max |1 / α| |1 / (1 - α)|) (Filter.Eventually.of_forall fun ω ↦ ?_)
  unfold rescaledQ2; cases Y ω <;> cases T ω <;> simp [Real.norm_eq_abs, neg_div]

/-- On any finite measure space, `rescaledQNu` belongs to $L^2(\mu)$. -/
theorem memLp_rescaledQNu [IsFiniteMeasure μ] (α ν : ℝ) {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) :
    MemLp (rescaledQNu α ν Y T) 2 μ :=
  ((memLp_rescaledQ1 α hY hT).const_mul (1 - ν)).add ((memLp_rescaledQ2 α hY hT).const_mul ν)

private theorem prob_treat_false_eq_one_sub [IsProbabilityMeasure μ] {T : Ω → Bool}
    (hT : Measurable T) :
    μ.real {ω | T ω = false} = 1 - μ.real {ω | T ω = true} := by
  have hm : MeasurableSet {ω | T ω = true} := hT (measurableSet_singleton true)
  have hcompl : {ω | T ω = false} = {ω | T ω = true}ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hm]

private theorem joint_outcome_true_treat [IsFiniteMeasure μ] {Y T : Ω → Bool}
    (hT : Measurable T) (b : Bool) :
    μ.real {ω | Y ω = true ∧ T ω = b} =
      (μ[|{ω | T ω = b}]).real {ω | Y ω = true} * μ.real {ω | T ω = b} := by
  have hmT : MeasurableSet {ω | T ω = b} := hT (measurableSet_singleton b)
  have hset : {ω | Y ω = true ∧ T ω = b} = {ω | T ω = b} ∩ {ω | Y ω = true} := by
    ext ω; simp [and_comm]
  rw [hset]
  simp only [Measure.real, ← ENNReal.toReal_mul, cond_mul_eq_inter hmT]

private theorem joint_outcome_false_treat [IsProbabilityMeasure μ] {Y T : Ω → Bool}
    (hY : Measurable Y) (hT : Measurable T) (b : Bool)
    (hb_pos : 0 < μ.real {ω | T ω = b}) :
    μ.real {ω | Y ω = false ∧ T ω = b} =
      (1 - (μ[|{ω | T ω = b}]).real {ω | Y ω = true}) * μ.real {ω | T ω = b} := by
  have hmT : MeasurableSet {ω | T ω = b} := hT (measurableSet_singleton b)
  have hmY : MeasurableSet {ω | Y ω = true} := hY (measurableSet_singleton true)
  have hb_ne : μ {ω | T ω = b} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ _)).mp hb_pos.ne'
  have hprob : IsProbabilityMeasure (μ[|{ω | T ω = b}]) := cond_isProbabilityMeasure hb_ne
  have hcompl : {ω | Y ω = false} = {ω | Y ω = true}ᶜ := by ext ω; simp
  have hset : {ω | Y ω = false ∧ T ω = b} = {ω | T ω = b} ∩ {ω | Y ω = false} := by
    ext ω; simp [and_comm]
  rw [hset]
  have hmul :
      μ.real ({ω | T ω = b} ∩ {ω | Y ω = false}) =
        (μ[|{ω | T ω = b}]).real {ω | Y ω = false} * μ.real {ω | T ω = b} := by
    simp only [Measure.real, ← ENNReal.toReal_mul, cond_mul_eq_inter hmT]
  rw [hmul, hcompl, probReal_compl_eq_one_sub hmY]

/-- Pointwise unbiasedness of $Q_1(\alpha)$: on any probability space $(\Omega, \mu)$ with
treatment propensity $\alpha = \mu(T = 1) \in (0, 1)$,
$\mathbb{E}[Q_1(\alpha)] = \mathbb{P}(Y = 1 \mid T = 1) - \mathbb{P}(Y = 1 \mid T = 0)$. -/
theorem integral_rescaledQ1 [IsProbabilityMeasure μ] {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, rescaledQ1 α Y T ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := by
  have hm11 := measurableSet_outcome_treat hY hT true true
  have hm10 := measurableSet_outcome_treat hY hT true false
  have hcongr : ∫ ω, rescaledQ1 α Y T ω ∂μ =
      ∫ ω, {ω' | Y ω' = true ∧ T ω' = true}.indicator (fun _ ↦ 1 / α) ω +
        {ω' | Y ω' = true ∧ T ω' = false}.indicator (fun _ ↦ -(1 / (1 - α))) ω ∂μ := by
    congr 1 with ω
    exact congr_fun (rescaledQ1_eq_indicator Y T) ω
  rw [hcongr,
    integral_add ((integrable_const _).indicator hm11) ((integrable_const _).indicator hm10),
    integral_indicator_const _ hm11, integral_indicator_const _ hm10]
  simp only [smul_eq_mul]
  rw [joint_outcome_true_treat hT true, joint_outcome_true_treat hT false,
    prob_treat_false_eq_one_sub hT, ← hα_eq]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]; ring

/-- Pointwise unbiasedness of $Q_2(\alpha)$: on any probability space $(\Omega, \mu)$ with
treatment propensity $\alpha = \mu(T = 1) \in (0, 1)$,
$\mathbb{E}[Q_2(\alpha)] = \mathbb{P}(Y = 1 \mid T = 1) - \mathbb{P}(Y = 1 \mid T = 0)$. -/
theorem integral_rescaledQ2 [IsProbabilityMeasure μ] {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, rescaledQ2 α Y T ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := by
  have hm00 := measurableSet_outcome_treat hY hT false false
  have hm01 := measurableSet_outcome_treat hY hT false true
  have hT_true_pos : 0 < μ.real {ω | T ω = true} := hα_eq ▸ hα.1
  have hT_false_pos : 0 < μ.real {ω | T ω = false} := by
    rw [prob_treat_false_eq_one_sub hT, ← hα_eq]; exact sub_pos.mpr hα.2
  have hcongr : ∫ ω, rescaledQ2 α Y T ω ∂μ =
      ∫ ω, {ω' | Y ω' = false ∧ T ω' = false}.indicator (fun _ ↦ 1 / (1 - α)) ω +
        {ω' | Y ω' = false ∧ T ω' = true}.indicator (fun _ ↦ -(1 / α)) ω ∂μ := by
    congr 1 with ω
    exact congr_fun (rescaledQ2_eq_indicator Y T) ω
  rw [hcongr,
    integral_add ((integrable_const _).indicator hm00) ((integrable_const _).indicator hm01),
    integral_indicator_const _ hm00, integral_indicator_const _ hm01]
  simp only [smul_eq_mul]
  rw [joint_outcome_false_treat hY hT false hT_false_pos,
    joint_outcome_false_treat hY hT true hT_true_pos,
    prob_treat_false_eq_one_sub hT, ← hα_eq]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]
  ring

/-- Pointwise unbiasedness of $Q_\nu(\alpha) = (1 - \nu) Q_1(\alpha) + \nu Q_2(\alpha)$ for every
real weight $\nu \in \mathbb{R}$. -/
theorem integral_rescaledQNu [IsProbabilityMeasure μ] {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1)
    (ν : ℝ) :
    ∫ ω, rescaledQNu α ν Y T ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := by
  have h1 : Integrable (rescaledQ1 α Y T) μ := (memLp_rescaledQ1 α hY hT).integrable one_le_two
  have h2 : Integrable (rescaledQ2 α Y T) μ := (memLp_rescaledQ2 α hY hT).integrable one_le_two
  simp only [rescaledQNu]
  rw [integral_add (h1.const_mul (1 - ν)) (h2.const_mul ν), integral_const_mul, integral_const_mul,
    integral_rescaledQ1 hY hT hα_eq hα, integral_rescaledQ2 hY hT hα_eq hα]
  ring

end GeneralProbabilitySpace

/-! ### Section 5: Prefix Sum Estimators on $m$ i.i.d. Samples -/

/-- Prefix uplift curve estimator $\widehat{V}_1(r) = \sum_{i=1}^m Q_{1,i}(\alpha)$ over an
$m$-element prefix ($m$ modeling $rN$). -/
def prefixV1 {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ i : Fin m, rescaledQ1 α (Y i) (T i) ω

theorem prefixV1_def {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixV1 m α Y T ω = ∑ i : Fin m, rescaledQ1 α (Y i) (T i) ω := by rfl

/-- Prefix uplift curve estimator $\widehat{V}_2(r) = \sum_{i=1}^m Q_{2,i}(\alpha)$ over an
$m$-element prefix ($m$ modeling $rN$). -/
def prefixV2 {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ i : Fin m, rescaledQ2 α (Y i) (T i) ω

theorem prefixV2_def {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixV2 m α Y T ω = ∑ i : Fin m, rescaledQ2 α (Y i) (T i) ω := by rfl

/-- Prefix linear-combination uplift curve estimator
$\widehat{V}_\nu(r) = \sum_{i=1}^m Q_{\nu,i}(\alpha) =
(1 - \nu) \widehat{V}_1(r) + \nu \widehat{V}_2(r)$. -/
def prefixVNu {Ω : Type*} (m : ℕ) (α ν : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) : ℝ :=
  ∑ i : Fin m, rescaledQNu α ν (Y i) (T i) ω

theorem prefixVNu_def {Ω : Type*} (m : ℕ) (α ν : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixVNu m α ν Y T ω = ∑ i : Fin m, rescaledQNu α ν (Y i) (T i) ω := by rfl

theorem prefixVNu_eq_comb {Ω : Type*} (m : ℕ) (α ν : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixVNu m α ν Y T ω = (1 - ν) * prefixV1 m α Y T ω + ν * prefixV2 m α Y T ω := by
  simp only [prefixVNu, prefixV1, prefixV2, rescaledQNu, Finset.sum_add_distrib, ← Finset.mul_sum]

@[simp, grind =]
theorem prefixVNu_zero_weight {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixVNu m α 0 Y T ω = prefixV1 m α Y T ω := by simp [prefixVNu_eq_comb]

@[simp, grind =]
theorem prefixVNu_one_weight {Ω : Type*} (m : ℕ) (α : ℝ) (Y T : Fin m → Ω → Bool) (ω : Ω) :
    prefixVNu m α 1 Y T ω = prefixV2 m α Y T ω := by simp [prefixVNu_eq_comb]

section PrefixExpectation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private theorem identDistrib_rescaledQ1 {α : ℝ} {Yi Ti Y T : Ω → Bool}
    (hident : IdentDistrib (fun ω ↦ (Yi ω, Ti ω)) (fun ω ↦ (Y ω, T ω)) μ μ) :
    IdentDistrib (rescaledQ1 α Yi Ti) (rescaledQ1 α Y T) μ μ :=
  hident.comp <|
    measurable_of_finite fun p : Bool × Bool ↦ v1Step p.1 p.2 / (if p.2 then α else 1 - α)

private theorem identDistrib_rescaledQ2 {α : ℝ} {Yi Ti Y T : Ω → Bool}
    (hident : IdentDistrib (fun ω ↦ (Yi ω, Ti ω)) (fun ω ↦ (Y ω, T ω)) μ μ) :
    IdentDistrib (rescaledQ2 α Yi Ti) (rescaledQ2 α Y T) μ μ :=
  hident.comp <|
    measurable_of_finite fun p : Bool × Bool ↦ v2Step p.1 p.2 / (if p.2 then α else 1 - α)

private theorem identDistrib_rescaledQNu {α ν : ℝ} {Yi Ti Y T : Ω → Bool}
    (hident : IdentDistrib (fun ω ↦ (Yi ω, Ti ω)) (fun ω ↦ (Y ω, T ω)) μ μ) :
    IdentDistrib (rescaledQNu α ν Yi Ti) (rescaledQNu α ν Y T) μ μ := by
  let g : Bool × Bool → ℝ := fun p ↦
    (1 - ν) * (v1Step p.1 p.2 / (if p.2 then α else 1 - α)) +
      ν * (v2Step p.1 p.2 / (if p.2 then α else 1 - α))
  exact hident.comp (measurable_of_finite g)

/-- Expected value of the $m$-sample prefix estimator $\widehat{V}_1(r)$:
$\mathbb{E}[\widehat{V}_1(r)] = m (p_1 - p_0)$. -/
theorem integral_prefixV1 [IsProbabilityMeasure μ] (m : ℕ) {Y T : Ω → Bool}
    (hY : Measurable Y) (hT : Measurable T) {Ys Ts : Fin m → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Ys i ω, Ts i ω)) (fun ω ↦ (Y ω, T ω)) μ μ)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, prefixV1 m α Ys Ts ω ∂μ =
      (m : ℝ) *
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) := by
  have hint_ref : Integrable (rescaledQ1 α Y T) μ :=
    (memLp_rescaledQ1 α hY hT).integrable one_le_two
  have hint : ∀ i : Fin m, Integrable (rescaledQ1 α (Ys i) (Ts i)) μ := fun i ↦
    (identDistrib_rescaledQ1 (hident i)).symm.integrable_snd hint_ref
  simp only [prefixV1]
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin m, ∫ ω, rescaledQ1 α (Ys i) (Ts i) ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := fun i ↦
    (identDistrib_rescaledQ1 (hident i)).integral_eq.trans (integral_rescaledQ1 hY hT hα_eq hα)
  simp_rw [hterm]
  simp; ring

/-- Expected value of the $m$-sample prefix estimator $\widehat{V}_2(r)$:
$\mathbb{E}[\widehat{V}_2(r)] = m (p_1 - p_0)$. -/
theorem integral_prefixV2 [IsProbabilityMeasure μ] (m : ℕ) {Y T : Ω → Bool}
    (hY : Measurable Y) (hT : Measurable T) {Ys Ts : Fin m → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Ys i ω, Ts i ω)) (fun ω ↦ (Y ω, T ω)) μ μ)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, prefixV2 m α Ys Ts ω ∂μ =
      (m : ℝ) *
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) := by
  have hint_ref : Integrable (rescaledQ2 α Y T) μ :=
    (memLp_rescaledQ2 α hY hT).integrable one_le_two
  have hint : ∀ i : Fin m, Integrable (rescaledQ2 α (Ys i) (Ts i)) μ := fun i ↦
    (identDistrib_rescaledQ2 (hident i)).symm.integrable_snd hint_ref
  simp only [prefixV2]
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin m, ∫ ω, rescaledQ2 α (Ys i) (Ts i) ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := fun i ↦
    (identDistrib_rescaledQ2 (hident i)).integral_eq.trans (integral_rescaledQ2 hY hT hα_eq hα)
  simp_rw [hterm]
  simp; ring

/-- Expected value of the $m$-sample prefix estimator $\widehat{V}_\nu(r)$:
$\mathbb{E}[\widehat{V}_\nu(r)] = m (p_1 - p_0)$ for every weight $\nu \in \mathbb{R}$. -/
theorem integral_prefixVNu [IsProbabilityMeasure μ] (m : ℕ) {Y T : Ω → Bool}
    (hY : Measurable Y) (hT : Measurable T) {Ys Ts : Fin m → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Ys i ω, Ts i ω)) (fun ω ↦ (Y ω, T ω)) μ μ)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) (ν : ℝ) :
    ∫ ω, prefixVNu m α ν Ys Ts ω ∂μ =
      (m : ℝ) *
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) := by
  have hint_ref : Integrable (rescaledQNu α ν Y T) μ :=
    (memLp_rescaledQNu α ν hY hT).integrable one_le_two
  have hint : ∀ i : Fin m, Integrable (rescaledQNu α ν (Ys i) (Ts i)) μ := fun i ↦
    (identDistrib_rescaledQNu (hident i)).symm.integrable_snd hint_ref
  simp only [prefixVNu]
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : Fin m, ∫ ω, rescaledQNu α ν (Ys i) (Ts i) ω ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} := fun i ↦
    (identDistrib_rescaledQNu (hident i)).integral_eq.trans
      (integral_rescaledQNu hY hT hα_eq hα ν)
  simp_rw [hterm]
  simp; ring

end PrefixExpectation

/-- Canonical product probability space of $m$ i.i.d. draws from the 4-category RCT law
`rctCategoryMeasure`. -/
def rctSampleMeasure (m : ℕ) (β : ResponseCategory → ℝ) (hβ_nonneg : ∀ c, 0 ≤ β c)
    (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    Measure (Fin m → ResponseCategory × Bool) :=
  Measure.pi fun _ : Fin m ↦ rctCategoryMeasure β hβ_nonneg hβ_sum α hα

/-- `rctSampleMeasure` is a probability measure on $m$-tuples of RCT category-treatment draws. -/
instance instIsProbabilityMeasureRctSampleMeasure (m : ℕ) (β : ResponseCategory → ℝ)
    (hβ_nonneg : ∀ c, 0 ≤ β c) (hβ_sum : ∑ c, β c = 1) (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rctSampleMeasure m β hβ_nonneg hβ_sum α hα) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Under `rctSampleMeasure`, the $m$-sample prefix estimator $\widehat{V}_\nu(r)$ has exact
expectation $m (\beta_{\mathrm{CO}} - \beta_{\mathrm{SD}})$ for every $\nu \in \mathbb{R}$. -/
theorem integral_prefixVNu_rctSample (m : ℕ) (β : ResponseCategory → ℝ)
    (hβ_nonneg : ∀ c, 0 ≤ β c) (hβ_sum : ∑ c, β c = 1) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (ν : ℝ) :
    let hα' : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2.le⟩
    let μ := rctSampleMeasure m β hβ_nonneg hβ_sum α hα'
    ∫ ω, prefixVNu m α ν (fun i s ↦ catOutcome (s i).1 (s i).2) (fun i s ↦ (s i).2) ω ∂μ =
      (m : ℝ) * (β .CO - β .SD) := by
  intro hα' μ
  let μ₀ := rctCategoryMeasure β hβ_nonneg hβ_sum α hα'
  let Y₀ : ResponseCategory × Bool → Bool := fun p ↦ catOutcome p.1 p.2
  let T₀ : ResponseCategory × Bool → Bool := Prod.snd
  have hY₀ : Measurable Y₀ := measurable_of_finite Y₀
  have hT₀ : Measurable T₀ := measurable_snd
  have hα_eq : α = μ₀.real {p | T₀ p = true} :=
    (rctCategoryMeasure_treat_true β hβ_nonneg hβ_sum α hα').symm
  have hQident : ∀ i : Fin m,
      IdentDistrib
        (rescaledQNu α ν (fun s : Fin m → ResponseCategory × Bool ↦ catOutcome (s i).1 (s i).2)
          (fun s ↦ (s i).2))
        (rescaledQNu α ν Y₀ T₀) μ μ₀ := fun i ↦ by
    have hmp : MeasurePreserving (fun s : Fin m → ResponseCategory × Bool ↦ s i) μ μ₀ :=
      measurePreserving_eval _ i
    exact
      { aemeasurable_fst :=
          (measurable_rescaledQNu α ν hY₀ hT₀).comp (measurable_pi_apply i) |>.aemeasurable
        aemeasurable_snd := (measurable_rescaledQNu α ν hY₀ hT₀).aemeasurable
        map_eq := by
          change Measure.map (rescaledQNu α ν Y₀ T₀ ∘ fun s ↦ s i) μ = _
          rw [← Measure.map_map (measurable_rescaledQNu α ν hY₀ hT₀) (measurable_pi_apply i),
            hmp.map_eq] }
  have hint_ref : Integrable (rescaledQNu α ν Y₀ T₀) μ₀ :=
    (memLp_rescaledQNu α ν hY₀ hT₀).integrable one_le_two
  simp only [prefixVNu]
  rw [integral_finsetSum _ (fun i _ ↦ (hQident i).symm.integrable_snd hint_ref)]
  have hterm : ∀ i : Fin m,
      ∫ s, rescaledQNu α ν (fun s' : Fin m → ResponseCategory × Bool ↦
          catOutcome (s' i).1 (s' i).2) (fun s' ↦ (s' i).2) s ∂μ = β .CO - β .SD := fun i ↦ by
    rw [(hQident i).integral_eq, integral_rescaledQNu hY₀ hT₀ hα_eq hα ν,
      rctCategoryMeasure_uplift β hβ_nonneg hβ_sum hα]
  simp_rw [hterm]; simp; ring

/-! ### Section 6: Second Moments, Covariance, Variance, Derivative, and Optimal $\nu^*$ -/

section VarianceReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact second moment of $Q_1(\alpha)$:
$\mathbb{E}[Q_1(\alpha)^2] = \frac{p_1}{\alpha} + \frac{p_0}{1 - \alpha}$. -/
theorem integral_sq_rescaledQ1 {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, (rescaledQ1 α Y T ω) ^ 2 ∂μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α) := by
  have hm11 := measurableSet_outcome_treat hY hT true true
  have hm10 := measurableSet_outcome_treat hY hT true false
  have hcongr : ∫ ω, (rescaledQ1 α Y T ω) ^ 2 ∂μ =
      ∫ ω, {ω' | Y ω' = true ∧ T ω' = true}.indicator (fun _ ↦ 1 / α ^ 2) ω +
        {ω' | Y ω' = true ∧ T ω' = false}.indicator (fun _ ↦ 1 / (1 - α) ^ 2) ω ∂μ := by
    congr 1 with ω
    exact congr_fun (rescaledQ1_sq_eq_indicator Y T) ω
  rw [hcongr,
    integral_add ((integrable_const _).indicator hm11) ((integrable_const _).indicator hm10),
    integral_indicator_const _ hm11, integral_indicator_const _ hm10]
  simp only [smul_eq_mul]
  rw [joint_outcome_true_treat hT true, joint_outcome_true_treat hT false,
    prob_treat_false_eq_one_sub hT, ← hα_eq]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]

/-- Exact second moment of $Q_2(\alpha)$:
$\mathbb{E}[Q_2(\alpha)^2] = \frac{1 - p_0}{1 - \alpha} + \frac{1 - p_1}{\alpha}$. -/
theorem integral_sq_rescaledQ2 {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ∫ ω, (rescaledQ2 α Y T ω) ^ 2 ∂μ =
      (1 - (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) / (1 - α) +
        (1 - (μ[|{ω | T ω = true}]).real {ω | Y ω = true}) / α := by
  have hm00 := measurableSet_outcome_treat hY hT false false
  have hm01 := measurableSet_outcome_treat hY hT false true
  have hT_true_pos : 0 < μ.real {ω | T ω = true} := hα_eq ▸ hα.1
  have hT_false_pos : 0 < μ.real {ω | T ω = false} := by
    rw [prob_treat_false_eq_one_sub hT, ← hα_eq]; exact sub_pos.mpr hα.2
  have hcongr : ∫ ω, (rescaledQ2 α Y T ω) ^ 2 ∂μ =
      ∫ ω, {ω' | Y ω' = false ∧ T ω' = false}.indicator (fun _ ↦ 1 / (1 - α) ^ 2) ω +
        {ω' | Y ω' = false ∧ T ω' = true}.indicator (fun _ ↦ 1 / α ^ 2) ω ∂μ := by
    congr 1 with ω
    exact congr_fun (rescaledQ2_sq_eq_indicator Y T) ω
  rw [hcongr,
    integral_add ((integrable_const _).indicator hm00) ((integrable_const _).indicator hm01),
    integral_indicator_const _ hm00, integral_indicator_const _ hm01]
  simp only [smul_eq_mul]
  rw [joint_outcome_false_treat hY hT false hT_false_pos,
    joint_outcome_false_treat hY hT true hT_true_pos,
    prob_treat_false_eq_one_sub hT, ← hα_eq]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]

/-- Outcome-free sum of second moments:
$\mathbb{E}[Q_1(\alpha)^2] + \mathbb{E}[Q_2(\alpha)^2] = \frac{1}{\alpha (1 - \alpha)}$. -/
theorem integral_sq_rescaledQ1_add_rescaledQ2 {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    (∫ ω, (rescaledQ1 α Y T ω) ^ 2 ∂μ) + (∫ ω, (rescaledQ2 α Y T ω) ^ 2 ∂μ) =
      1 / (α * (1 - α)) := by
  rw [integral_sq_rescaledQ1 hY hT hα_eq hα, integral_sq_rescaledQ2 hY hT hα_eq hα]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]; ring

/-- Exact covariance $\mathrm{Cov}(Q_1(\alpha), Q_2(\alpha)) = -(p_1 - p_0)^2$, arising because
$\mathbb{E}[Q_1(\alpha) Q_2(\alpha)] = 0$ by pointwise orthogonality while both increments have
expectation $p_1 - p_0$. -/
theorem covariance_rescaledQ1_rescaledQ2 {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.covariance (rescaledQ1 α Y T) (rescaledQ2 α Y T) μ =
      -((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) ^ 2 := by
  rw [covariance_eq_sub (memLp_rescaledQ1 α hY hT) (memLp_rescaledQ2 α hY hT),
    rescaledQ1_mul_rescaledQ2_fun, Pi.zero_def, integral_zero,
    integral_rescaledQ1 hY hT hα_eq hα, integral_rescaledQ2 hY hT hα_eq hα]
  ring

/-- Exact variance of $Q_1(\alpha)$:
$\mathrm{Var}(Q_1(\alpha)) = \frac{p_1}{\alpha} + \frac{p_0}{1 - \alpha} - (p_1 - p_0)^2$. -/
theorem variance_rescaledQ1 {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.variance (rescaledQ1 α Y T) μ =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α) -
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) ^ 2 := by
  rw [variance_eq_sub (memLp_rescaledQ1 α hY hT), Pi.pow_def,
    integral_sq_rescaledQ1 hY hT hα_eq hα, integral_rescaledQ1 hY hT hα_eq hα]

/-- Exact variance of $Q_2(\alpha)$:
$\mathrm{Var}(Q_2(\alpha)) = \frac{1 - p_0}{1 - \alpha} + \frac{1 - p_1}{\alpha} -
(p_1 - p_0)^2$. -/
theorem variance_rescaledQ2 {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.variance (rescaledQ2 α Y T) μ =
      (1 - (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) / (1 - α) +
        (1 - (μ[|{ω | T ω = true}]).real {ω | Y ω = true}) / α -
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} -
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true}) ^ 2 := by
  rw [variance_eq_sub (memLp_rescaledQ2 α hY hT), Pi.pow_def,
    integral_sq_rescaledQ2 hY hT hα_eq hα, integral_rescaledQ2 hY hT hα_eq hα]

/-- Bilinear variance expansion of $Q_\nu(\alpha) = (1 - \nu) Q_1(\alpha) + \nu Q_2(\alpha)$:
$\mathrm{Var}(Q_\nu(\alpha)) = (1 - \nu)^2 \mathrm{Var}(Q_1(\alpha)) +
\nu^2 \mathrm{Var}(Q_2(\alpha)) + 2 (1 - \nu) \nu \mathrm{Cov}(Q_1(\alpha), Q_2(\alpha))$. -/
theorem variance_rescaledQNu (α ν : ℝ) {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T) :
    ProbabilityTheory.variance (rescaledQNu α ν Y T) μ =
      (1 - ν) ^ 2 * ProbabilityTheory.variance (rescaledQ1 α Y T) μ +
        ν ^ 2 * ProbabilityTheory.variance (rescaledQ2 α Y T) μ +
        2 * (1 - ν) * ν *
          ProbabilityTheory.covariance (rescaledQ1 α Y T) (rescaledQ2 α Y T) μ := by
  have h1 := memLp_rescaledQ1 (μ := μ) α hY hT
  have h2 := memLp_rescaledQ2 (μ := μ) α hY hT
  have hfun : rescaledQNu α ν Y T =
      (fun ω ↦ (1 - ν) * rescaledQ1 α Y T ω) + (fun ω ↦ ν * rescaledQ2 α Y T ω) := rfl
  rw [hfun, variance_add (h1.const_mul (1 - ν)) (h2.const_mul ν),
    variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Closed-form quadratic expression for $\mathrm{Var}(Q_\nu(\alpha))$ in terms of $\nu$, $\alpha$,
$p_0$, and $p_1$. -/
theorem variance_rescaledQNu_closed_form {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) (ν : ℝ) :
    let p₁ := (μ[|{ω | T ω = true}]).real {ω | Y ω = true}
    let p₀ := (μ[|{ω | T ω = false}]).real {ω | Y ω = true}
    ProbabilityTheory.variance (rescaledQNu α ν Y T) μ =
      ν ^ 2 / (α * (1 - α)) - 2 * ν * (p₁ / α + p₀ / (1 - α)) +
        (p₁ / α + p₀ / (1 - α)) - (p₁ - p₀) ^ 2 := by
  intro p₁ p₀
  rw [variance_rescaledQNu α ν hY hT, variance_rescaledQ1 hY hT hα_eq hα,
    variance_rescaledQ2 hY hT hα_eq hα, covariance_rescaledQ1_rescaledQ2 hY hT hα_eq hα]
  change (1 - ν) ^ 2 * (p₁ / α + p₀ / (1 - α) - (p₁ - p₀) ^ 2) +
      ν ^ 2 * ((1 - p₀) / (1 - α) + (1 - p₁) / α - (p₁ - p₀) ^ 2) +
      2 * (1 - ν) * ν * -(p₁ - p₀) ^ 2 =
    ν ^ 2 / (α * (1 - α)) - 2 * ν * (p₁ / α + p₀ / (1 - α)) +
      (p₁ / α + p₀ / (1 - α)) - (p₁ - p₀) ^ 2
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]; ring

/-- Variance of the $m$-sample i.i.d. prefix sum estimator:
$\mathrm{Var}(\widehat{V}_\nu(r)) = m \, \mathrm{Var}(Q_\nu(\alpha))$. -/
theorem variance_prefixVNu (m : ℕ) {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {Ys Ts : Fin m → Ω → Bool}
    (hindep : iIndepFun (fun i ω ↦ (Ys i ω, Ts i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Ys i ω, Ts i ω)) (fun ω ↦ (Y ω, T ω)) μ μ)
    (α ν : ℝ) :
    ProbabilityTheory.variance (prefixVNu m α ν Ys Ts) μ =
      (m : ℝ) * ProbabilityTheory.variance (rescaledQNu α ν Y T) μ := by
  let g : Bool × Bool → ℝ := fun p ↦
    (1 - ν) * (v1Step p.1 p.2 / (if p.2 then α else 1 - α)) +
      ν * (v2Step p.1 p.2 / (if p.2 then α else 1 - α))
  have hg : Measurable g := measurable_of_finite g
  have hmem_ref : MemLp (rescaledQNu α ν Y T) 2 μ := memLp_rescaledQNu α ν hY hT
  have hQident : ∀ i : Fin m,
      IdentDistrib (rescaledQNu α ν (Ys i) (Ts i)) (rescaledQNu α ν Y T) μ μ :=
    fun i ↦ (hident i).comp hg
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      MemLp (rescaledQNu α ν (Ys i) (Ts i)) 2 μ :=
    fun i _ ↦ (hQident i).symm.memLp_snd hmem_ref
  have hpair :
      Set.Pairwise (↑(Finset.univ : Finset (Fin m))) fun i j ↦
        rescaledQNu α ν (Ys i) (Ts i) ⟂ᵢ[μ] rescaledQNu α ν (Ys j) (Ts j) :=
    fun _ _ _ _ hij ↦ (hindep.indepFun hij).comp hg hg
  have hfun : prefixVNu m α ν Ys Ts = ∑ i ∈ (Finset.univ : Finset (Fin m)),
      rescaledQNu α ν (Ys i) (Ts i) := by ext ω; simp [prefixVNu]
  rw [hfun, IndepFun.variance_sum hmem hpair]
  have hvar : ∀ i : Fin m,
      ProbabilityTheory.variance (rescaledQNu α ν (Ys i) (Ts i)) μ =
        ProbabilityTheory.variance (rescaledQNu α ν Y T) μ :=
    fun i ↦ (hQident i).variance_eq
  simp_rw [hvar]
  simp

/-- Exact `HasDerivAt` for $\nu \mapsto \mathrm{Var}(Q_\nu(\alpha))$: the derivative is the affine
function $\nu \mapsto \frac{2 \nu}{\alpha (1 - \alpha)} - 2 \left(\frac{p_1}{\alpha} +
\frac{p_0}{1 - \alpha}\right)$. -/
theorem hasDerivAt_variance_rescaledQNu {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) (ν : ℝ) :
    HasDerivAt (fun x ↦ ProbabilityTheory.variance (rescaledQNu α x Y T) μ)
      (2 * ν / (α * (1 - α)) -
        2 * ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α))) ν := by
  let p₁ := (μ[|{ω | T ω = true}]).real {ω | Y ω = true}
  let p₀ := (μ[|{ω | T ω = false}]).real {ω | Y ω = true}
  let A := 1 / (α * (1 - α))
  let B := p₁ / α + p₀ / (1 - α)
  let C := B - (p₁ - p₀) ^ 2
  have hfun : (fun x ↦ ProbabilityTheory.variance (rescaledQNu α x Y T) μ) =
      fun x ↦ x ^ 2 * A - 2 * B * x + C := by
    ext x
    rw [variance_rescaledQNu_closed_form hY hT hα_eq hα x]
    dsimp only [A, B, C, p₁, p₀]; ring
  rw [hfun]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * A) (2 * ν * A) ν := by
    simpa [Nat.cast_ofNat, pow_one] using ((hasDerivAt_pow 2 ν).mul_const A)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * B * x) (2 * B) ν := by
    simpa using (hasDerivAt_id ν).const_mul (2 * B)
  convert (hd1.sub hd2).add_const C using 1
  dsimp only [A, B, p₁, p₀]; ring

/-- Exact `deriv` formula for $\nu \mapsto \mathrm{Var}(Q_\nu(\alpha))$:
$\frac{\mathrm{d}}{\mathrm{d}\nu} \mathrm{Var}(Q_\nu(\alpha)) =
\frac{2 \nu}{\alpha (1 - \alpha)} - 2 \left(\frac{p_1}{\alpha} + \frac{p_0}{1 - \alpha}\right)$. -/
theorem deriv_variance_rescaledQNu {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) (ν : ℝ) :
    deriv (fun x ↦ ProbabilityTheory.variance (rescaledQNu α x Y T) μ) ν =
      2 * ν / (α * (1 - α)) -
        2 * ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α)) :=
  (hasDerivAt_variance_rescaledQNu hY hT hα_eq hα ν).deriv

/-- Strict positivity of the linear derivative slope $\frac{2}{\alpha (1 - \alpha)} > 0$ for all
$\alpha \in (0, 1)$. -/
theorem variance_deriv_slope_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    0 < 2 / (α * (1 - α)) :=
  div_pos zero_lt_two (mul_pos hα.1 (sub_pos.mpr hα.2))

end VarianceReduction

/-! ### Section 7: Optimal Weight $\nu^*$, Global Optimality, and Specializations -/

/-- Optimal variance-minimizing weight $\nu^*(\alpha, p_0, p_1) = p_1 (1 - \alpha) + p_0 \alpha$. -/
def optimalNu (α p₀ p₁ : ℝ) : ℝ :=
  p₁ * (1 - α) + p₀ * α

theorem optimalNu_def (α p₀ p₁ : ℝ) : optimalNu α p₀ p₁ = p₁ * (1 - α) + p₀ * α := by rfl

/-- Whenever $\alpha, p_0, p_1 \in [0, 1]$, the optimal weight $\nu^* = p_1 (1 - \alpha) +
p_0 \alpha$ lies in the unit interval $[0, 1]$. -/
theorem optimalNu_mem_Icc {α p₀ p₁ : ℝ} (hα : α ∈ Set.Icc 0 1) (hp₀ : p₀ ∈ Set.Icc 0 1)
    (hp₁ : p₁ ∈ Set.Icc 0 1) :
    optimalNu α p₀ p₁ ∈ Set.Icc 0 1 := by
  constructor
  · exact add_nonneg (mul_nonneg hp₁.1 (sub_nonneg.mpr hα.2)) (mul_nonneg hp₀.1 hα.1)
  · have hle1 : p₁ * (1 - α) ≤ 1 * (1 - α) :=
      mul_le_mul_of_nonneg_right hp₁.2 (sub_nonneg.mpr hα.2)
    have hle2 : p₀ * α ≤ 1 * α := mul_le_mul_of_nonneg_right hp₀.2 hα.1
    linarith [optimalNu_def α p₀ p₁]

/-- Ratio-of-second-moments identity for $\nu^*$:
$\nu^* =
\frac{\mathbb{E}[Q_1(\alpha)^2]}{\mathbb{E}[Q_1(\alpha)^2] + \mathbb{E}[Q_2(\alpha)^2]}$. -/
theorem optimalNu_eq_second_moment_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true}) =
      (∫ ω, (rescaledQ1 α Y T ω) ^ 2 ∂μ) /
        ((∫ ω, (rescaledQ1 α Y T ω) ^ 2 ∂μ) + (∫ ω, (rescaledQ2 α Y T ω) ^ 2 ∂μ)) := by
  rw [integral_sq_rescaledQ1_add_rescaledQ2 hY hT hα_eq hα, integral_sq_rescaledQ1 hY hT hα_eq hα,
    optimalNu]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]

/-- Under any measure $\mu$ and $\alpha \in (0, 1)$, `optimalNu` formed from conditional real
probabilities lies in $[0, 1]$ because `μ[|s]` is a zero-or-probability measure. -/
theorem optimalNu_mem_Icc_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y T : Ω → Bool) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
      ((μ[|{ω | T ω = true}]).real {ω | Y ω = true}) ∈ Set.Icc 0 1 :=
  optimalNu_mem_Icc ⟨hα.1.le, hα.2.le⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
    ⟨measureReal_nonneg, measureReal_le_one⟩

section OptimalVarianceProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact stationary-point characterization:
$\frac{\mathrm{d}}{\mathrm{d}\nu} \mathrm{Var}(Q_\nu(\alpha)) = 0 \iff
\nu = p_1 (1 - \alpha) + p_0 \alpha$. -/
theorem deriv_variance_rescaledQNu_eq_zero_iff {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1)
    (ν : ℝ) :
    deriv (fun x ↦ ProbabilityTheory.variance (rescaledQNu α x Y T) μ) ν = 0 ↔
      ν = optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
            ((μ[|{ω | T ω = true}]).real {ω | Y ω = true}) := by
  rw [deriv_variance_rescaledQNu hY hT hα_eq hα ν, optimalNu]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  constructor
  · intro h
    have hmul : (2 * ν / (α * (1 - α)) -
        2 * ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α))) * (α * (1 - α)) = 0 := by
      rw [h, zero_mul]
    have hexpand :
        (2 * ν / (α * (1 - α)) -
          2 * ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} / α +
            (μ[|{ω | T ω = false}]).real {ω | Y ω = true} / (1 - α))) * (α * (1 - α)) =
          2 * (ν - ((μ[|{ω | T ω = true}]).real {ω | Y ω = true} * (1 - α) +
            (μ[|{ω | T ω = false}]).real {ω | Y ω = true} * α)) := by
      field_simp [hα0, hα1]
    rw [hexpand] at hmul
    linarith
  · intro h
    rw [h]; field_simp [hα0, hα1]; ring

/-- Exact quadratic-completion identity around $\nu^*$:
$\mathrm{Var}(Q_\nu(\alpha)) = \mathrm{Var}(Q_{\nu^*}(\alpha)) +
\frac{(\nu - \nu^*)^2}{\alpha (1 - \alpha)}$. -/
theorem variance_rescaledQNu_sub_optimal {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1)
    (ν : ℝ) :
    let p₁ := (μ[|{ω | T ω = true}]).real {ω | Y ω = true}
    let p₀ := (μ[|{ω | T ω = false}]).real {ω | Y ω = true}
    ProbabilityTheory.variance (rescaledQNu α ν Y T) μ -
        ProbabilityTheory.variance (rescaledQNu α (optimalNu α p₀ p₁) Y T) μ =
      (ν - optimalNu α p₀ p₁) ^ 2 / (α * (1 - α)) := by
  intro p₁ p₀
  rw [variance_rescaledQNu_closed_form hY hT hα_eq hα ν,
    variance_rescaledQNu_closed_form hY hT hα_eq hα (optimalNu α p₀ p₁)]
  dsimp only [p₁, p₀]; rw [optimalNu]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]; ring

/-- Closed-form minimum variance achieved at $\nu^*$:
$\mathrm{Var}(Q_{\nu^*}(\alpha)) = \frac{p_1 (1 - p_1)}{\alpha} +
\frac{p_0 (1 - p_0)}{1 - \alpha}$. -/
theorem variance_rescaledQNu_optimal_eq {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    let p₁ := (μ[|{ω | T ω = true}]).real {ω | Y ω = true}
    let p₀ := (μ[|{ω | T ω = false}]).real {ω | Y ω = true}
    ProbabilityTheory.variance (rescaledQNu α (optimalNu α p₀ p₁) Y T) μ =
      p₁ * (1 - p₁) / α + p₀ * (1 - p₀) / (1 - α) := by
  intro p₁ p₀
  rw [variance_rescaledQNu_closed_form hY hT hα_eq hα (optimalNu α p₀ p₁)]
  dsimp only [p₁, p₀]; rw [optimalNu]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hα1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [hα0, hα1]; ring

/-- Strict global variance optimality of $\nu^*$: for every $\nu \neq \nu^*$,
$\mathrm{Var}(Q_{\nu^*}(\alpha)) < \mathrm{Var}(Q_\nu(\alpha))$. -/
theorem variance_rescaledQNu_strict_min {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1)
    {ν : ℝ}
    (hν : ν ≠ optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
      ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) :
    ProbabilityTheory.variance
        (rescaledQNu α
          (optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
            ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) Y T) μ <
      ProbabilityTheory.variance (rescaledQNu α ν Y T) μ := by
  have hdiff := variance_rescaledQNu_sub_optimal hY hT hα_eq hα ν
  dsimp only at hdiff
  have hpos :
      0 < (ν - optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
            ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) ^ 2 / (α * (1 - α)) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hν)) (mul_pos hα.1 (sub_pos.mpr hα.2))
  linarith

/-- Global non-strict variance optimality (`IsMinOn` on `Set.univ`) of $\nu^*$. -/
theorem isMinOn_univ_variance_rescaledQNu {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    IsMinOn (fun ν ↦ ProbabilityTheory.variance (rescaledQNu α ν Y T) μ) Set.univ
      (optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) := by
  rw [isMinOn_univ_iff]
  intro ν
  by_cases hν :
      ν = optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
            ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})
  · rw [hν]
  · exact (variance_rescaledQNu_strict_min hY hT hα_eq hα hν).le

/-- Interval variance optimality (`IsMinOn` on `Set.Icc 0 1`) of $\nu^*$. -/
theorem isMinOn_Icc_variance_rescaledQNu {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1) :
    IsMinOn (fun ν ↦ ProbabilityTheory.variance (rescaledQNu α ν Y T) μ) (Set.Icc 0 1)
      (optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) :=
  (isMinOn_univ_variance_rescaledQNu hY hT hα_eq hα).of_subset (Set.subset_univ _)

/-- Strict variance optimality of $\nu^*$ for the $m$-sample i.i.d. prefix estimator
$\widehat{V}_\nu(r)$ whenever $0 < m$ and $\nu \neq \nu^*$. -/
theorem variance_prefixVNu_strict_min {m : ℕ} (hm : 0 < m) {Y T : Ω → Bool}
    (hY : Measurable Y) (hT : Measurable T) {Ys Ts : Fin m → Ω → Bool}
    (hindep : iIndepFun (fun i ω ↦ (Ys i ω, Ts i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Ys i ω, Ts i ω)) (fun ω ↦ (Y ω, T ω)) μ μ)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) (hα : α ∈ Set.Ioo 0 1)
    {ν : ℝ}
    (hν : ν ≠ optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
      ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) :
    ProbabilityTheory.variance
        (prefixVNu m α
          (optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
            ((μ[|{ω | T ω = true}]).real {ω | Y ω = true})) Ys Ts) μ <
      ProbabilityTheory.variance (prefixVNu m α ν Ys Ts) μ := by
  rw [variance_prefixVNu m hY hT hindep hident α _, variance_prefixVNu m hY hT hindep hident α ν]
  exact mul_lt_mul_of_pos_left (variance_rescaledQNu_strict_min hY hT hα_eq hα hν)
    (Nat.cast_pos.mpr hm)

/-- Law of total probability for the marginal positive-outcome rate:
$\mathbb{P}(Y = 1) = p_1 \alpha + p_0 (1 - \alpha)$. -/
theorem prob_outcome_true_eq_total_prob {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) :
    μ.real {ω | Y ω = true} =
      (μ[|{ω | T ω = true}]).real {ω | Y ω = true} * α +
        (μ[|{ω | T ω = false}]).real {ω | Y ω = true} * (1 - α) := by
  have hm10 := measurableSet_outcome_treat hY hT true false
  have hunion : {ω | Y ω = true} =
      {ω | Y ω = true ∧ T ω = true} ∪ {ω | Y ω = true ∧ T ω = false} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    cases T ω <;> simp
  have hdisj : Disjoint {ω | Y ω = true ∧ T ω = true} {ω | Y ω = true ∧ T ω = false} := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    rw [h1] at h2
    exact Bool.noConfusion h2
  calc
    μ.real {ω | Y ω = true}
      = μ.real ({ω | Y ω = true ∧ T ω = true} ∪ {ω | Y ω = true ∧ T ω = false}) := by
          rw [← hunion]
    _ = μ.real {ω | Y ω = true ∧ T ω = true} + μ.real {ω | Y ω = true ∧ T ω = false} :=
          measureReal_union hdisj hm10
    _ = (μ[|{ω | T ω = true}]).real {ω | Y ω = true} * α +
          (μ[|{ω | T ω = false}]).real {ω | Y ω = true} * (1 - α) := by
          rw [joint_outcome_true_treat hT true, joint_outcome_true_treat hT false,
            prob_treat_false_eq_one_sub hT, ← hα_eq]

/-- Equivalent marginal-outcome characterization of $\nu^*$:
$\nu^* + \mathbb{P}(Y = 1) = p_0 + p_1$. -/
theorem optimalNu_add_prob_outcome_true {Y T : Ω → Bool} (hY : Measurable Y) (hT : Measurable T)
    {α : ℝ} (hα_eq : α = μ.real {ω | T ω = true}) :
    optimalNu α ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true}) +
      μ.real {ω | Y ω = true} =
      (μ[|{ω | T ω = false}]).real {ω | Y ω = true} +
        (μ[|{ω | T ω = true}]).real {ω | Y ω = true} := by
  rw [prob_outcome_true_eq_total_prob hY hT hα_eq, optimalNu]; ring

/-- Balanced RCT specialization ($\alpha = 1/2$): $\nu^*(1/2, p_0, p_1) = \frac{p_0 + p_1}{2}$. -/
theorem optimalNu_balanced (p₀ p₁ : ℝ) : optimalNu (1 / 2) p₀ p₁ = (p₀ + p₁) / 2 := by
  rw [optimalNu]; ring

/-- In a balanced RCT ($\mu(T = 1) = 1/2$), the optimal weight $\nu^*$ equals both
$\frac{p_0 + p_1}{2}$ and the marginal positive-outcome probability $\mathbb{P}(Y = 1)$. -/
theorem optimalNu_balanced_eq_prob_outcome_true {Y T : Ω → Bool} (hY : Measurable Y)
    (hT : Measurable T) (hα_eq : (1 / 2 : ℝ) = μ.real {ω | T ω = true}) :
    optimalNu (1 / 2) ((μ[|{ω | T ω = false}]).real {ω | Y ω = true})
        ((μ[|{ω | T ω = true}]).real {ω | Y ω = true}) =
      μ.real {ω | Y ω = true} := by
  rw [prob_outcome_true_eq_total_prob hY hT hα_eq, optimalNu]; ring

end OptimalVarianceProperties

/-! ### Section 8: Concrete Non-Vacuity Benchmark on `rctSampleMeasure` -/

/-- Concrete benchmark category distribution with $\beta = (1/4, 1/4, 1/4, 1/4)$ across
`CO`, `ST`, `LC`, `SD`. -/
def uniformCategoryWeights : ResponseCategory → ℝ :=
  fun _ ↦ 1 / 4

theorem uniformCategoryWeights_nonneg (c : ResponseCategory) : 0 ≤ uniformCategoryWeights c := by
  norm_num [uniformCategoryWeights]

theorem uniformCategoryWeights_sum : ∑ c : ResponseCategory, uniformCategoryWeights c = 1 := by
  rw [sum_responseCategory]; norm_num [uniformCategoryWeights]

/-- Concrete intended-domain non-vacuity theorem on `rctSampleMeasure`: for any sample size
$m > 0$ under uniform category weights $\beta = (1/4, 1/4, 1/4, 1/4)$ and unbalanced propensity
$\alpha = 1/3 \in (0, 1)$, the optimal weight is $\nu^* = 1/2 \in (0, 1)$, and the prefix
estimator $\widehat{V}_{\nu^*}$ achieves strictly smaller variance than both the traditional $V_1$
estimator ($\nu = 0$) and the inverted-label $V_2$ estimator ($\nu = 1$). -/
theorem rctSampleMeasure_strict_variance_reduction_over_V1_and_V2 {m : ℕ} (hm : 0 < m) :
    let hα : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    let hα' : (1 / 3 : ℝ) ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2.le⟩
    let μ := rctSampleMeasure m uniformCategoryWeights uniformCategoryWeights_nonneg
      uniformCategoryWeights_sum (1 / 3) hα'
    let Ys : Fin m → (Fin m → ResponseCategory × Bool) → Bool :=
      fun i s ↦ catOutcome (s i).1 (s i).2
    let Ts : Fin m → (Fin m → ResponseCategory × Bool) → Bool := fun i s ↦ (s i).2
    ProbabilityTheory.variance (prefixVNu m (1 / 3) (1 / 2) Ys Ts) μ <
        ProbabilityTheory.variance (prefixV1 m (1 / 3) Ys Ts) μ ∧
      ProbabilityTheory.variance (prefixVNu m (1 / 3) (1 / 2) Ys Ts) μ <
        ProbabilityTheory.variance (prefixV2 m (1 / 3) Ys Ts) μ := by
  intro hα hα' μ Ys Ts
  let μ₀ := rctCategoryMeasure uniformCategoryWeights uniformCategoryWeights_nonneg
    uniformCategoryWeights_sum (1 / 3) hα'
  let Y₀ : ResponseCategory × Bool → Bool := fun p ↦ catOutcome p.1 p.2
  let T₀ : ResponseCategory × Bool → Bool := Prod.snd
  have hY₀ : Measurable Y₀ := measurable_of_finite Y₀
  have hT₀ : Measurable T₀ := measurable_snd
  have hα_eq : (1 / 3 : ℝ) = μ₀.real {p | T₀ p = true} :=
    (rctCategoryMeasure_treat_true uniformCategoryWeights uniformCategoryWeights_nonneg
      uniformCategoryWeights_sum (1 / 3) hα').symm
  have hp₁ : (μ₀[|{p | T₀ p = true}]).real {p | Y₀ p = true} = 1 / 2 := by
    rw [rctCategoryMeasure_cond_true uniformCategoryWeights uniformCategoryWeights_nonneg
      uniformCategoryWeights_sum hα]
    norm_num [uniformCategoryWeights]
  have hp₀ : (μ₀[|{p | T₀ p = false}]).real {p | Y₀ p = true} = 1 / 2 := by
    rw [rctCategoryMeasure_cond_false uniformCategoryWeights uniformCategoryWeights_nonneg
      uniformCategoryWeights_sum hα]
    norm_num [uniformCategoryWeights]
  have hnu_opt :
      optimalNu (1 / 3) ((μ₀[|{p | T₀ p = false}]).real {p | Y₀ p = true})
        ((μ₀[|{p | T₀ p = true}]).real {p | Y₀ p = true}) = 1 / 2 := by
    rw [hp₀, hp₁, optimalNu]; norm_num
  have hvar_prefix : ∀ ν : ℝ,
      ProbabilityTheory.variance (prefixVNu m (1 / 3) ν Ys Ts) μ =
        (m : ℝ) * ProbabilityTheory.variance (rescaledQNu (1 / 3) ν Y₀ T₀) μ₀ := by
    intro ν
    have hmem₀ : MemLp (rescaledQNu (1 / 3) ν Y₀ T₀) 2 μ₀ :=
      memLp_rescaledQNu (1 / 3) ν hY₀ hT₀
    have hfun : prefixVNu m (1 / 3) ν Ys Ts =
        ∑ i : Fin m, fun s : Fin m → ResponseCategory × Bool ↦ rescaledQNu (1 / 3) ν Y₀ T₀ (s i) :=
      by ext s; simp [prefixVNu, rescaledQNu, rescaledQ1, rescaledQ2, Ys, Ts, Y₀, T₀]
    dsimp only [μ, rctSampleMeasure]
    rw [hfun, variance_sum_pi (μ := fun _ : Fin m ↦ μ₀)
      (X := fun _ : Fin m ↦ rescaledQNu (1 / 3) ν Y₀ T₀) (fun _ ↦ hmem₀)]
    simp
  have hv1_eq : prefixV1 m (1 / 3) Ys Ts = prefixVNu m (1 / 3) 0 Ys Ts := by ext s; simp
  have hv2_eq : prefixV2 m (1 / 3) Ys Ts = prefixVNu m (1 / 3) 1 Ys Ts := by ext s; simp
  rw [hv1_eq, hv2_eq, hvar_prefix (1 / 2), hvar_prefix 0, hvar_prefix 1, ← hnu_opt]
  exact ⟨mul_lt_mul_of_pos_left
      (variance_rescaledQNu_strict_min hY₀ hT₀ hα_eq hα (by rw [hnu_opt]; norm_num))
      (Nat.cast_pos.mpr hm),
    mul_lt_mul_of_pos_left
      (variance_rescaledQNu_strict_min hY₀ hT₀ hα_eq hα (by rw [hnu_opt]; norm_num))
      (Nat.cast_pos.mpr hm)⟩

end Papers.arxiv_2107_00537
