module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Product Personalized Pricing: Single-Factor Bounds and Tightness

Formalization of Section 2 (lines 75–155) of Guillermo Gallego and Gerardo Berbeglia,
"Bounds and Heuristics for Multi-Product Personalized Pricing" (`arXiv:2102.03038v2`):

1. **Profit functionals and pricing hierarchy**: customer-type profit `segmentProfit`, aggregate
   profit `aggregateProfit`, optimal personalized profit `optPersonalizedProfit`, optimal
   non-personalized profit `optNonPersonalizedProfit`, single-factor profit `singleFactorProfit`,
   and the ordering `singleFactorProfit ≤ optNonPersonalizedProfit ≤ optPersonalizedProfit`.
2. **Filtered demand, spread, and the single-factor upper bound**: step indicator
   `filterIndicator`, filtered demand `filteredDemand`, factor demand `factorDemand`, minimum and
   maximum normalized price ratios `minPriceRatio` and `maxPriceRatio`, spread
   `priceRatioSpread`, bound factor `singleFactorBoundFactor`, integral representation
   `optPersonalizedProfit_eq_qmin_mul_add_integral`, the main performance guarantee
   `optPersonalizedProfit_le_singleFactorBoundFactor_mul`, the `1 + k` exponential-box bound,
   and the `3`-approximation guarantee for uniform pricing (`k = 2`).
3. **Continuum and discrete-grid tightness and box-constrained corollary**: continuum
   willingness-to-pay demand `continuumTailDemand` attaining exact ratio `1 + Real.log ρ` for any
   `ρ > 1`, box-constrained single-factor bound `constrainedPersonalizedProfit_le_one_add_mul`,
   and the finite decreasing price-grid bound `discreteGridBoundFactor ≤ K` with an explicit
   `K`-type tightness construction attaining equality.

## Main declarations

- `Papers.arxiv_2102_03038.segmentProfit`,
  `Papers.arxiv_2102_03038.aggregateProfit`,
  `Papers.arxiv_2102_03038.optPersonalizedSegmentProfit`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit`,
  `Papers.arxiv_2102_03038.optNonPersonalizedProfit`,
  `Papers.arxiv_2102_03038.singleFactorProfit`,
  `Papers.arxiv_2102_03038.singleFactorProfit_le_optNonPersonalizedProfit`,
  `Papers.arxiv_2102_03038.optNonPersonalizedProfit_le_optPersonalizedProfit`,
  `Papers.arxiv_2102_03038.singleFactorProfit_smul_pos`.
- `Papers.arxiv_2102_03038.filteredSegmentDemand`,
  `Papers.arxiv_2102_03038.filteredDemand`,
  `Papers.arxiv_2102_03038.factorDemand`,
  `Papers.arxiv_2102_03038.minPriceRatio`,
  `Papers.arxiv_2102_03038.maxPriceRatio`,
  `Papers.arxiv_2102_03038.priceRatioSpread`,
  `Papers.arxiv_2102_03038.singleFactorBoundFactor`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_singleFactorBoundFactor_mul`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_one_add_log_mul_of_bounds`,
  `Papers.arxiv_2102_03038.uniformPricing_three_approx`,
  `Papers.arxiv_2102_03038.uniformPricing_three_approx_of_le_738`.
- `Papers.arxiv_2102_03038.continuumTailDemand`,
  `Papers.arxiv_2102_03038.integral_continuumTailDemand_eq_one`,
  `Papers.arxiv_2102_03038.mul_continuumTailDemand_le`,
  `Papers.arxiv_2102_03038.continuumTailDemand_ratio_eq`,
  `Papers.arxiv_2102_03038.constrainedPersonalizedProfit_le_one_add_mul`,
  `Papers.arxiv_2102_03038.discreteGridBoundFactor`,
  `Papers.arxiv_2102_03038.discreteGridBoundFactor_le`,
  `Papers.arxiv_2102_03038.optPersonalizedProfit_le_discreteGridBoundFactor_mul`,
  `Papers.arxiv_2102_03038.discreteGridTightness_eq`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Section 2 (lines 75–155):
  - Profit functionals and hierarchy (lines 77–80): `segmentProfit`, `aggregateProfit`,
    `optPersonalizedProfit`, `optNonPersonalizedProfit`, `singleFactorProfit`.
  - Preview bounds (line 82): `optPersonalizedProfit_le_one_add_log_mul_of_bounds`,
    `uniformPricing_three_approx`, `uniformPricing_three_approx_of_le_738`.
  - Theorem 1 (``, lines 114–118) and tightness (line 139):
    `optPersonalizedProfit_le_singleFactorBoundFactor_mul`,
    `integral_continuumTailDemand_eq_one`, `mul_continuumTailDemand_le`,
    `continuumTailDemand_ratio_eq`.
  - Corollary 1 (lines 143–149): `constrainedPersonalizedProfit_le_one_add_mul`.
  - Finite-grid refinement and tightness (line 153): `discreteGridBoundFactor`,
    `discreteGridBoundFactor_le`, `optPersonalizedProfit_le_discreteGridBoundFactor_mul`,
    `discreteGridTightness_eq`.

## Formalization Notes

None for Section 2 (lines 75–155).
-/

@[expose] public section

namespace Papers.arxiv_2102_03038

open Finset MeasureTheory Set

private lemma csSup_image_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x : α}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) :
    sSup (f '' s) = f x := by
  refine le_antisymm (csSup_le ⟨f x, ⟨x, hx, rfl⟩⟩ ?_)
    (le_csSup ⟨f x, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmax hy⟩ ⟨x, hx, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

private lemma integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, x⁻¹ = Real.log (b / a) := by
  have hpos_of_mem : ∀ x ∈ uIcc a b, 0 < x := fun x hx ↦ by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hx
      exact ha.trans_le hx.1
    · rw [uIcc_of_ge hba] at hx
      exact hb.trans_le hx.1
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt Real.log x⁻¹ x :=
    fun x hx ↦ Real.hasDerivAt_log (hpos_of_mem x hx).ne'
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume a b :=
    (continuousOn_inv₀.mono fun x hx h0 ↦ by
      rw [Set.mem_singleton_iff] at h0
      exact (hpos_of_mem x hx).ne' h0).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div hb.ne' ha.ne']

/-! ### 1. Profit Functionals and Single-Factor Hierarchy -/

section PriceDomains

variable {N : Type*}

/-- Nonnegative price orthant `{p : N → ℝ | ∀ i, 0 ≤ p i}`. -/
def nonnegPriceSet (N : Type*) : Set (N → ℝ) :=
  { p | ∀ i, 0 ≤ p i }

/-- Definitional characterization of `nonnegPriceSet`. -/
@[simp, grind =]
theorem mem_nonnegPriceSet_iff {p : N → ℝ} : p ∈ nonnegPriceSet N ↔ ∀ i, 0 ≤ p i :=
  Iff.rfl

/-- Box-constrained price domain `{p : N → ℝ | ∀ i, qmin * f i ≤ p i ∧ p i ≤ qmax * f i}` along
factor `f : N → ℝ`. -/
def boxPriceSet (f : N → ℝ) (qmin qmax : ℝ) : Set (N → ℝ) :=
  { p | ∀ i, qmin * f i ≤ p i ∧ p i ≤ qmax * f i }

/-- Definitional characterization of `boxPriceSet`. -/
@[simp, grind =]
theorem mem_boxPriceSet_iff {f : N → ℝ} {qmin qmax : ℝ} {p : N → ℝ} :
    p ∈ boxPriceSet f qmin qmax ↔ ∀ i, qmin * f i ≤ p i ∧ p i ≤ qmax * f i :=
  Iff.rfl

end PriceDomains

section SegmentProfit

variable {N M : Type*} [Fintype N]

/-- Profit `R_j(p) = ∑ i, p i * d j i p` earned from customer type `j` at price vector `p`. -/
def segmentProfit (d : M → N → (N → ℝ) → ℝ) (j : M) (p : N → ℝ) : ℝ :=
  ∑ i : N, p i * d j i p

/-- Definitional formula for `segmentProfit`. -/
theorem segmentProfit_def (d : M → N → (N → ℝ) → ℝ) (j : M) (p : N → ℝ) :
    segmentProfit d j p = ∑ i : N, p i * d j i p :=
  rfl

/-- Optimal personalized profit `R^*_j = sup_{p ≥ 0} R_j(p)` for customer type `j`. -/
noncomputable def optPersonalizedSegmentProfit (d : M → N → (N → ℝ) → ℝ) (j : M) : ℝ :=
  sSup (segmentProfit d j '' nonnegPriceSet N)

/-- Definitional formula for `optPersonalizedSegmentProfit`. -/
theorem optPersonalizedSegmentProfit_def (d : M → N → (N → ℝ) → ℝ) (j : M) :
    optPersonalizedSegmentProfit d j = sSup (segmentProfit d j '' nonnegPriceSet N) :=
  rfl

/-- Evaluation of `optPersonalizedSegmentProfit` at an optimal nonnegative price vector `pBar j`. -/
theorem optPersonalizedSegmentProfit_eq_of_isMaxOn {d : M → N → (N → ℝ) → ℝ} {j : M}
    {pBar : N → ℝ} (hpBar_nonneg : pBar ∈ nonnegPriceSet N)
    (hmax : IsMaxOn (segmentProfit d j) (nonnegPriceSet N) pBar) :
    optPersonalizedSegmentProfit d j = segmentProfit d j pBar :=
  csSup_image_eq_of_isMaxOn hpBar_nonneg hmax

end SegmentProfit

section ProfitHierarchy

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Expected aggregate profit `R(p) = ∑ j, θ j * R_j(p)` over customer types with weights `θ`. -/
def aggregateProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (p : N → ℝ) : ℝ :=
  ∑ j : M, θ j * segmentProfit d j p

/-- Definitional formula for `aggregateProfit`. -/
theorem aggregateProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (p : N → ℝ) :
    aggregateProfit d θ p = ∑ j : M, θ j * segmentProfit d j p :=
  rfl

/-- Optimal expected personalized profit `R̄ = ∑ j, θ j * R^*_j`. -/
noncomputable def optPersonalizedProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) : ℝ :=
  ∑ j : M, θ j * optPersonalizedSegmentProfit d j

/-- Definitional formula for `optPersonalizedProfit`. -/
theorem optPersonalizedProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) :
    optPersonalizedProfit d θ = ∑ j : M, θ j * optPersonalizedSegmentProfit d j :=
  rfl

/-- Evaluation of `optPersonalizedProfit` when each segment `j` attains its maximum at `pBar j`. -/
theorem optPersonalizedProfit_eq_of_isMaxOn {d : M → N → (N → ℝ) → ℝ} (θ : M → ℝ)
    {pBar : M → N → ℝ} (hpBar_nonneg : ∀ j, pBar j ∈ nonnegPriceSet N)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j)) :
    optPersonalizedProfit d θ = ∑ j : M, θ j * segmentProfit d j (pBar j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [optPersonalizedSegmentProfit_eq_of_isMaxOn (hpBar_nonneg j) (hmax j)]

/-- Optimal non-personalized profit `R^* = sup_{p ≥ 0} R(p)`. -/
noncomputable def optNonPersonalizedProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) : ℝ :=
  sSup (aggregateProfit d θ '' nonnegPriceSet N)

/-- Definitional formula for `optNonPersonalizedProfit`. -/
theorem optNonPersonalizedProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) :
    optNonPersonalizedProfit d θ = sSup (aggregateProfit d θ '' nonnegPriceSet N) :=
  rfl

/-- Single-factor profit `R^f = sup_{q > 0} R(q • f)` along a factor vector `f : N → ℝ`. -/
noncomputable def singleFactorProfit (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ) : ℝ :=
  sSup ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Set.Ioi 0)

/-- Definitional formula for `singleFactorProfit`. -/
theorem singleFactorProfit_def (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ) :
    singleFactorProfit d θ f =
      sSup ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Set.Ioi 0) :=
  rfl

/-- For any `q > 0`, `aggregateProfit d θ (fun i ↦ q * f i) ≤ singleFactorProfit d θ f` when the
single-factor profit set is bounded above. -/
theorem aggregateProfit_smul_le_singleFactorProfit {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {f : N → ℝ} (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Ioi 0))
    {q : ℝ} (hq : 0 < q) :
    aggregateProfit d θ (fun i ↦ q * f i) ≤ singleFactorProfit d θ f :=
  le_csSup hbdd ⟨q, hq, rfl⟩

/-- Single-factor profit is bounded above by optimal non-personalized profit whenever `f ≥ 0`. -/
theorem singleFactorProfit_le_optNonPersonalizedProfit {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {f : N → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hbdd : BddAbove (aggregateProfit d θ '' nonnegPriceSet N)) :
    singleFactorProfit d θ f ≤ optNonPersonalizedProfit d θ := by
  refine csSup_le ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact le_csSup hbdd ⟨fun i ↦ q * f i, fun i ↦ mul_nonneg (le_of_lt hq) (hf i), rfl⟩

/-- Optimal non-personalized profit is bounded above by optimal personalized profit when `θ ≥ 0`. -/
theorem optNonPersonalizedProfit_le_optPersonalizedProfit {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hbdd : ∀ j, BddAbove (segmentProfit d j '' nonnegPriceSet N)) :
    optNonPersonalizedProfit d θ ≤ optPersonalizedProfit d θ := by
  have hne : (aggregateProfit d θ '' nonnegPriceSet N).Nonempty :=
    ⟨aggregateProfit d θ (fun _ ↦ 0), ⟨fun _ ↦ 0, fun _ ↦ le_rfl, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨p, hp, rfl⟩
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_csSup (hbdd j) ⟨p, hp, rfl⟩) (hθ j)

/-- Equality `singleFactorProfit d θ f = optNonPersonalizedProfit d θ` holds when a positive
scalar multiple `qStar * f` maximizes `aggregateProfit d θ` on `nonnegPriceSet N`. -/
theorem singleFactorProfit_eq_optNonPersonalizedProfit_of_isMaxOn {d : M → N → (N → ℝ) → ℝ}
    {θ : M → ℝ} {f : N → ℝ} (hf : ∀ i, 0 ≤ f i) {qStar : ℝ} (hqStar : 0 < qStar)
    (hmax : IsMaxOn (aggregateProfit d θ) (nonnegPriceSet N) (fun i ↦ qStar * f i)) :
    singleFactorProfit d θ f = optNonPersonalizedProfit d θ := by
  have hp_mem : (fun i ↦ qStar * f i) ∈ nonnegPriceSet N :=
    fun i ↦ mul_nonneg hqStar.le (hf i)
  have hopt_eq : optNonPersonalizedProfit d θ = aggregateProfit d θ (fun i ↦ qStar * f i) :=
    csSup_image_eq_of_isMaxOn hp_mem hmax
  have hmax_q : IsMaxOn (fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) (Ioi 0) qStar :=
    fun q hq ↦ hmax (fun i ↦ mul_nonneg (le_of_lt hq) (hf i))
  exact (csSup_image_eq_of_isMaxOn hqStar hmax_q).trans hopt_eq.symm

/-- Positive scalar invariance of `singleFactorProfit`: scaling `f` by `c > 0` leaves
`singleFactorProfit d θ f` unchanged. -/
theorem singleFactorProfit_smul_pos {d : M → N → (N → ℝ) → ℝ} (θ : M → ℝ) (f : N → ℝ)
    {c : ℝ} (hc : 0 < c) :
    singleFactorProfit d θ (fun i ↦ c * f i) = singleFactorProfit d θ f := by
  simp only [singleFactorProfit_def]
  congr 1
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q * c, mul_pos hq hc, ?_⟩
    dsimp only
    congr 1
    funext i
    ring
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q / c, div_pos hq hc, ?_⟩
    dsimp only
    congr 1
    funext i
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hc_ne]

end ProfitHierarchy

/-! ### 2. Filtered Demand, Ratio Spread, and Theorem 1 -/

section FilteredDefs

variable {N M : Type*}

/-- Step indicator `δ_{ij}(q) = 1` if `q ≤ pBar j i / f i`, and `0` otherwise. -/
noncomputable def filterIndicator (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (i : N) (q : ℝ) : ℝ :=
  if q ≤ pBar j i / f i then 1 else 0

/-- Definitional formula for `filterIndicator`. -/
theorem filterIndicator_def (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (i : N) (q : ℝ) :
    filterIndicator pBar f j i q = if q ≤ pBar j i / f i then 1 else 0 :=
  rfl

/-- Customer-type `j` filtered `f`-weighted demand
`G_j(q) = ∑ i, f i * d j i (pBar j) * δ_{ij}(q)`. -/
noncomputable def filteredSegmentDemand [Fintype N] (d : M → N → (N → ℝ) → ℝ)
    (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (q : ℝ) : ℝ :=
  ∑ i : N, f i * d j i (pBar j) * filterIndicator pBar f j i q

/-- Definitional formula for `filteredSegmentDemand`. -/
theorem filteredSegmentDemand_def [Fintype N] (d : M → N → (N → ℝ) → ℝ)
    (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (q : ℝ) :
    filteredSegmentDemand d pBar f j q =
      ∑ i : N, f i * d j i (pBar j) * filterIndicator pBar f j i q :=
  rfl

/-- Aggregate filtered `f`-weighted demand `G(q) = ∑ j, θ j * G_j(q)`. -/
noncomputable def filteredDemand [Fintype N] [Fintype M] (d : M → N → (N → ℝ) → ℝ)
    (pBar : M → N → ℝ) (θ : M → ℝ) (f : N → ℝ) (q : ℝ) : ℝ :=
  ∑ j : M, θ j * filteredSegmentDemand d pBar f j q

/-- Definitional formula for `filteredDemand`. -/
theorem filteredDemand_def [Fintype N] [Fintype M] (d : M → N → (N → ℝ) → ℝ)
    (pBar : M → N → ℝ) (θ : M → ℝ) (f : N → ℝ) (q : ℝ) :
    filteredDemand d pBar θ f q = ∑ j : M, θ j * filteredSegmentDemand d pBar f j q :=
  rfl

/-- Aggregate `f`-weighted demand `H(q) = ∑ j, θ j * ∑ i, f i * d j i (q • f)` at multiplier `q`. -/
def factorDemand [Fintype N] [Fintype M] (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (f : N → ℝ) (q : ℝ) : ℝ :=
  ∑ j : M, θ j * ∑ i : N, f i * d j i (fun k ↦ q * f k)

/-- Definitional formula for `factorDemand`. -/
theorem factorDemand_def [Fintype N] [Fintype M] (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ)
    (f : N → ℝ) (q : ℝ) :
    factorDemand d θ f q = ∑ j : M, θ j * ∑ i : N, f i * d j i (fun k ↦ q * f k) :=
  rfl

/-- Identity `R(q • f) = q * H(q)`. -/
theorem aggregateProfit_smul_eq_mul_factorDemand [Fintype N] [Fintype M]
    (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ) (q : ℝ) :
    aggregateProfit d θ (fun k ↦ q * f k) = q * factorDemand d θ f q := by
  simp only [aggregateProfit_def, segmentProfit_def, factorDemand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FilteredDefs

section SingleFactorTheorem

variable {N M : Type*} [Fintype N] [Nonempty N] [Fintype M] [Nonempty M]

/-- Minimum normalized price ratio `q_{min} = min_{j, i} pBar j i / f i`. -/
noncomputable def minPriceRatio (pBar : M → N → ℝ) (f : N → ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf'
    (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2

/-- Maximum normalized price ratio `q_{max} = max_{j, i} pBar j i / f i`. -/
noncomputable def maxPriceRatio (pBar : M → N → ℝ) (f : N → ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2

/-- Coordinatewise lower bound `minPriceRatio pBar f ≤ pBar j i / f i`. -/
theorem minPriceRatio_le (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (i : N) :
    minPriceRatio pBar f ≤ pBar j i / f i := by
  have hmem : (j, i) ∈ (Finset.univ ×ˢ Finset.univ : Finset (M × N)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩
  exact Finset.inf'_le (fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2) hmem

/-- Coordinatewise upper bound `pBar j i / f i ≤ maxPriceRatio pBar f`. -/
theorem le_maxPriceRatio (pBar : M → N → ℝ) (f : N → ℝ) (j : M) (i : N) :
    pBar j i / f i ≤ maxPriceRatio pBar f := by
  have hmem : (j, i) ∈ (Finset.univ ×ˢ Finset.univ : Finset (M × N)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩
  exact Finset.le_sup' (fun ji : M × N ↦ pBar ji.1 ji.2 / f ji.2) hmem

/-- Positivity of `minPriceRatio pBar f` when `pBar > 0` and `f > 0`. -/
theorem minPriceRatio_pos {pBar : M → N → ℝ} {f : N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    0 < minPriceRatio pBar f :=
  (Finset.lt_inf'_iff (s := (Finset.univ ×ˢ Finset.univ : Finset (M × N)))
    (Finset.univ_nonempty.product Finset.univ_nonempty)).mpr
      fun ji _ ↦ div_pos (hpBar ji.1 ji.2) (hf ji.2)

/-- Ordering `minPriceRatio pBar f ≤ maxPriceRatio pBar f`. -/
theorem minPriceRatio_le_maxPriceRatio (pBar : M → N → ℝ) (f : N → ℝ) :
    minPriceRatio pBar f ≤ maxPriceRatio pBar f := by
  obtain ⟨j₀⟩ := ‹Nonempty M›
  obtain ⟨i₀⟩ := ‹Nonempty N›
  exact (minPriceRatio_le pBar f j₀ i₀).trans (le_maxPriceRatio pBar f j₀ i₀)

/-- Price-ratio spread `ρ = q_{max} / q_{min}`. -/
noncomputable def priceRatioSpread (pBar : M → N → ℝ) (f : N → ℝ) : ℝ :=
  maxPriceRatio pBar f / minPriceRatio pBar f

/-- Definitional formula for `priceRatioSpread`. -/
theorem priceRatioSpread_def (pBar : M → N → ℝ) (f : N → ℝ) :
    priceRatioSpread pBar f = maxPriceRatio pBar f / minPriceRatio pBar f :=
  rfl

/-- `1 ≤ priceRatioSpread pBar f` when `pBar > 0` and `f > 0`. -/
theorem one_le_priceRatioSpread {pBar : M → N → ℝ} {f : N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    1 ≤ priceRatioSpread pBar f :=
  (one_le_div (minPriceRatio_pos hpBar hf)).mpr (minPriceRatio_le_maxPriceRatio pBar f)

/-- Single-factor performance guarantee factor `β = 1 + Real.log (q_{max} / q_{min})`. -/
noncomputable def singleFactorBoundFactor (pBar : M → N → ℝ) (f : N → ℝ) : ℝ :=
  1 + Real.log (priceRatioSpread pBar f)

/-- Definitional formula for `singleFactorBoundFactor`. -/
theorem singleFactorBoundFactor_def (pBar : M → N → ℝ) (f : N → ℝ) :
    singleFactorBoundFactor pBar f = 1 + Real.log (priceRatioSpread pBar f) :=
  rfl

/-- `1 ≤ singleFactorBoundFactor pBar f` when `pBar > 0` and `f > 0`. -/
theorem one_le_singleFactorBoundFactor {pBar : M → N → ℝ} {f : N → ℝ}
    (hpBar : ∀ j i, 0 < pBar j i) (hf : ∀ i, 0 < f i) :
    1 ≤ singleFactorBoundFactor pBar f :=
  le_add_of_nonneg_right (Real.log_nonneg (one_le_priceRatioSpread hpBar hf))

private lemma intervalIntegrable_stepIic_of_le {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    IntervalIntegrable (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) volume a b := by
  rcases le_total b c with hbc | hcb
  · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
    rw [uIoc_of_le hab] at hq
    split_ifs with hqc
    · rfl
    · exact absurd (hq.2.trans hbc) hqc
  · rcases le_total c a with hca | hac
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
      rw [uIoc_of_le hab] at hq
      split_ifs with hqc
      · exact absurd (hqc.trans hca) (not_le.mpr hq.1)
      · rfl
    · have h1 : IntervalIntegrable (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) volume a c := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
        rw [uIoc_of_le hac] at hq
        split_ifs with hqc
        · rfl
        · exact absurd hq.2 hqc
      have h2 : IntervalIntegrable (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) volume c b := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
        rw [uIoc_of_le hcb] at hq
        split_ifs with hqc
        · exact absurd hqc (not_le.mpr hq.1)
        · rfl
      exact h1.trans h2

private lemma integral_stepIic_eq {a b c : ℝ} (hab : a ≤ b) :
    ∫ q in a..b, (if q ≤ c then (1 : ℝ) else 0) = min b c - min a c := by
  rcases le_total b c with hbc | hcb
  · rw [intervalIntegral.integral_of_le hab]
    have hcongr : EqOn (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) (fun _ ↦ (1 : ℝ)) (Ioc a b) :=
      fun q hq ↦ by
        dsimp only
        split_ifs with hqc
        · rfl
        · exact absurd (hq.2.trans hbc) hqc
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, min_eq_left hbc, min_eq_left (hab.trans hbc)]
  · rcases le_total c a with hca | hac
    · rw [intervalIntegral.integral_of_le hab]
      have hcongr :
          EqOn (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) (fun _ ↦ (0 : ℝ)) (Ioc a b) :=
        fun q hq ↦ by
          dsimp only
          split_ifs with hqc
          · exact absurd (hqc.trans hca) (not_le.mpr hq.1)
          · rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_zero,
        min_eq_right hcb, min_eq_right hca, sub_self]
    · have h1 : ∫ q in a..c, (if q ≤ c then (1 : ℝ) else 0) = c - a := by
        rw [intervalIntegral.integral_of_le hac]
        have hcongr :
            EqOn (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) (fun _ ↦ (1 : ℝ)) (Ioc a c) :=
          fun q hq ↦ by
            dsimp only
            split_ifs with hqc
            · rfl
            · exact absurd hq.2 hqc
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le hac, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
      have h2 : ∫ q in c..b, (if q ≤ c then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hcb]
        have hcongr :
            EqOn (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) (fun _ ↦ (0 : ℝ)) (Ioc c b) :=
          fun q hq ↦ by
            dsimp only
            split_ifs with hqc
            · exact absurd hqc (not_le.mpr hq.1)
            · rfl
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le hcb, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stepIic_of_le hac c) (intervalIntegrable_stepIic_of_le hcb c),
        h1, h2, add_zero, min_eq_right hcb, min_eq_left hac]

omit [Nonempty N] [Fintype M] [Nonempty M] in
private lemma intervalIntegrable_filteredSegmentDemand_of_le
    (d : M → N → (N → ℝ) → ℝ) (pBar : M → N → ℝ) (f : N → ℝ) (j : M) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (filteredSegmentDemand d pBar f j) volume a b := by
  convert IntervalIntegrable.sum (Finset.univ : Finset N) fun i _ ↦
    (intervalIntegrable_stepIic_of_le hab (pBar j i / f i)).const_mul (f i * d j i (pBar j))
  ext q
  simp [filteredSegmentDemand_def, filterIndicator_def]

omit [Nonempty N] [Nonempty M] in
private lemma intervalIntegrable_filteredDemand_of_le (d : M → N → (N → ℝ) → ℝ)
    (pBar : M → N → ℝ) (θ : M → ℝ) (f : N → ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (filteredDemand d pBar θ f) volume a b := by
  convert IntervalIntegrable.sum (Finset.univ : Finset M) fun j _ ↦
    (intervalIntegrable_filteredSegmentDemand_of_le d pBar f j hab).const_mul (θ j)
  ext q
  simp [filteredDemand_def]

/-- Integral identity `R_j(pBar j) = q_{min} * G_j(q_{min}) + ∫_{q_{min}}^{q_{max}} G_j(q) dq`. -/
theorem segmentProfit_eq_qmin_mul_add_integral (d : M → N → (N → ℝ) → ℝ) (pBar : M → N → ℝ)
    {f : N → ℝ} (hf : ∀ i, 0 < f i) (j : M) :
    segmentProfit d j (pBar j) =
      minPriceRatio pBar f * filteredSegmentDemand d pBar f j (minPriceRatio pBar f) +
        ∫ q in minPriceRatio pBar f..maxPriceRatio pBar f, filteredSegmentDemand d pBar f j q := by
  set qmin := minPriceRatio pBar f
  set qmax := maxPriceRatio pBar f
  have hqminmax : qmin ≤ qmax := minPriceRatio_le_maxPriceRatio pBar f
  have hint_eq : (∫ q in qmin..qmax, filteredSegmentDemand d pBar f j q) =
      ∑ i : N, f i * d j i (pBar j) * (pBar j i / f i - qmin) := by
    simp only [filteredSegmentDemand_def, filterIndicator_def]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (intervalIntegrable_stepIic_of_le hqminmax (pBar j i / f i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_stepIic_eq hqminmax]
    have hmin_i : qmin ≤ pBar j i / f i := minPriceRatio_le pBar f j i
    have hmax_i : pBar j i / f i ≤ qmax := le_maxPriceRatio pBar f j i
    rw [min_eq_right hmax_i, min_eq_left hmin_i]
  rw [hint_eq]
  simp only [filteredSegmentDemand_def, filterIndicator_def, segmentProfit_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmin_i : qmin ≤ pBar j i / f i := minPriceRatio_le pBar f j i
  have hne : f i ≠ 0 := (hf i).ne'
  split_ifs
  field_simp [hne]
  ring

/-- Integral representation `R̄ = q_{min} * G(q_{min}) + ∫_{q_{min}}^{q_{max}} G(q) dq`. -/
theorem optPersonalizedProfit_eq_qmin_mul_add_integral {d : M → N → (N → ℝ) → ℝ} (θ : M → ℝ)
    {pBar : M → N → ℝ} {f : N → ℝ} (hf : ∀ i, 0 < f i)
    (hpBar_nonneg : ∀ j, pBar j ∈ nonnegPriceSet N)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j)) :
    optPersonalizedProfit d θ =
      minPriceRatio pBar f * filteredDemand d pBar θ f (minPriceRatio pBar f) +
        ∫ q in minPriceRatio pBar f..maxPriceRatio pBar f, filteredDemand d pBar θ f q := by
  set qmin := minPriceRatio pBar f
  set qmax := maxPriceRatio pBar f
  have hqminmax : qmin ≤ qmax := minPriceRatio_le_maxPriceRatio pBar f
  rw [optPersonalizedProfit_eq_of_isMaxOn θ hpBar_nonneg hmax]
  have hint_G : (∫ q in qmin..qmax, filteredDemand d pBar θ f q) =
      ∑ j : M, θ j * ∫ q in qmin..qmax, filteredSegmentDemand d pBar f j q := by
    simp only [filteredDemand_def]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_filteredSegmentDemand_of_le d pBar f j hqminmax).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hint_G]
  simp only [filteredDemand_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [segmentProfit_eq_qmin_mul_add_integral d pBar hf j]
  ring

/-- **Theorem 1 (``)**: Under Assumptions A0 (positive finite personalized optimal
prices `pBar`) and A1 (`filteredDemand ≤ factorDemand` on `[0, ∞)`), the expected personalized
profit satisfies `R̄ ≤ (1 + Real.log (q_{max} / q_{min})) * R^f`. -/
theorem optPersonalizedProfit_le_singleFactorBoundFactor_mul {d : M → N → (N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q → filteredDemand d pBar θ f q ≤ factorDemand d θ f q)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤ singleFactorBoundFactor pBar f * singleFactorProfit d θ f := by
  set qmin := minPriceRatio pBar f
  set qmax := maxPriceRatio pBar f
  set Rf := singleFactorProfit d θ f
  have hqmin_pos : 0 < qmin := minPriceRatio_pos hpBar_pos hf
  have hqminmax : qmin ≤ qmax := minPriceRatio_le_maxPriceRatio pBar f
  have hqmax_pos : 0 < qmax := hqmin_pos.trans_le hqminmax
  have hpBar_nonneg : ∀ j, pBar j ∈ nonnegPriceSet N := fun j i ↦ (hpBar_pos j i).le
  rw [optPersonalizedProfit_eq_qmin_mul_add_integral θ hf hpBar_nonneg hmax]
  have hterm₁ : qmin * filteredDemand d pBar θ f qmin ≤ Rf := by
    calc qmin * filteredDemand d pBar θ f qmin
        ≤ qmin * factorDemand d θ f qmin :=
          mul_le_mul_of_nonneg_left (hA1 qmin hqmin_pos.le) hqmin_pos.le
      _ = aggregateProfit d θ (fun i ↦ qmin * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f qmin).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hqmin_pos
  have hint_G : IntervalIntegrable (filteredDemand d pBar θ f) volume qmin qmax :=
    intervalIntegrable_filteredDemand_of_le d pBar θ f hqminmax
  have hzero_notMem : (0 : ℝ) ∉ uIcc qmin qmax := by
    rw [uIcc_of_le hqminmax]
    exact fun h ↦ not_lt.mpr h.1 hqmin_pos
  have hint_inv : IntervalIntegrable (fun q : ℝ ↦ Rf / q) volume qmin qmax := by
    have hcont : ContinuousOn (fun q : ℝ ↦ Rf / q) (uIcc qmin qmax) :=
      continuousOn_const.div continuousOn_id fun q hq hq0 ↦ hzero_notMem (hq0 ▸ hq)
    exact hcont.intervalIntegrable
  have hmono : ∀ q ∈ Icc qmin qmax, filteredDemand d pBar θ f q ≤ Rf / q := by
    intro q hq
    have hq_pos : 0 < q := hqmin_pos.trans_le hq.1
    rw [le_div_iff₀ hq_pos, mul_comm]
    calc q * filteredDemand d pBar θ f q
        ≤ q * factorDemand d θ f q := mul_le_mul_of_nonneg_left (hA1 q hq_pos.le) hq_pos.le
      _ = aggregateProfit d θ (fun i ↦ q * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f q).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hq_pos
  have hterm₂ : (∫ q in qmin..qmax, filteredDemand d pBar θ f q) ≤
      Rf * Real.log (qmax / qmin) := by
    calc (∫ q in qmin..qmax, filteredDemand d pBar θ f q)
        ≤ ∫ q in qmin..qmax, Rf / q :=
          intervalIntegral.integral_mono_on hqminmax hint_G hint_inv hmono
      _ = Rf * ∫ q in qmin..qmax, q⁻¹ := by
          simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      _ = Rf * Real.log (qmax / qmin) := by
          rw [integral_inv_eq_log_div hqmin_pos hqmax_pos]
  rw [singleFactorBoundFactor_def, priceRatioSpread_def]
  nlinarith

/-- Preview bound (Section 2): if `h * f i ≤ pBar j i ≤ h * Real.exp k * f i` for all `j, i`
with `0 < h`, then `singleFactorBoundFactor pBar f ≤ 1 + k` and
`optPersonalizedProfit d θ ≤ (1 + k) * singleFactorProfit d θ f`. -/
theorem optPersonalizedProfit_le_one_add_log_mul_of_bounds {d : M → N → (N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ} {h k : ℝ}
    (hf : ∀ i, 0 < f i) (hh : 0 < h)
    (hbounds : ∀ j i, h * f i ≤ pBar j i ∧ pBar j i ≤ h * Real.exp k * f i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q → filteredDemand d pBar θ f q ≤ factorDemand d θ f q)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Ioi 0))
    (hRf_nonneg : 0 ≤ singleFactorProfit d θ f) :
    optPersonalizedProfit d θ ≤ (1 + k) * singleFactorProfit d θ f := by
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦
    (mul_pos hh (hf i)).trans_le (hbounds j i).1
  have hqmin_ge : h ≤ minPriceRatio pBar f :=
    (Finset.le_inf'_iff _ _).mpr fun ji _ ↦ (le_div_iff₀ (hf ji.2)).mpr (hbounds ji.1 ji.2).1
  have hqmax_le : maxPriceRatio pBar f ≤ h * Real.exp k :=
    Finset.sup'_le _ _ fun ji _ ↦ (div_le_iff₀ (hf ji.2)).mpr (hbounds ji.1 ji.2).2
  have hspread_le : priceRatioSpread pBar f ≤ Real.exp k := by
    rw [priceRatioSpread_def, div_le_iff₀ (minPriceRatio_pos hpBar_pos hf)]
    calc maxPriceRatio pBar f
        ≤ h * Real.exp k := hqmax_le
      _ = Real.exp k * h := mul_comm _ _
      _ ≤ Real.exp k * minPriceRatio pBar f :=
          mul_le_mul_of_nonneg_left hqmin_ge (Real.exp_pos k).le
  have hspread_pos : 0 < priceRatioSpread pBar f :=
    lt_of_lt_of_le zero_lt_one (one_le_priceRatioSpread hpBar_pos hf)
  have hbeta_le : singleFactorBoundFactor pBar f ≤ 1 + k := by
    rw [singleFactorBoundFactor_def]
    linarith [(Real.log_le_iff_le_exp hspread_pos).mpr hspread_le]
  exact (optPersonalizedProfit_le_singleFactorBoundFactor_mul hf hpBar_pos hmax hA1 hbdd).trans
    (mul_le_mul_of_nonneg_right hbeta_le hRf_nonneg)

/-- Uniform-pricing `3`-approximation corollary (Section 2): when `f = fun _ ↦ 1` and
`h ≤ pBar j i ≤ h * Real.exp 2` for some `h > 0`, `optPersonalizedProfit d θ ≤ 3 * R^e`. -/
theorem uniformPricing_three_approx {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {pBar : M → N → ℝ} {h : ℝ} (hh : 0 < h)
    (hbounds : ∀ j i, h ≤ pBar j i ∧ pBar j i ≤ h * Real.exp 2)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q →
      filteredDemand d pBar θ (fun _ ↦ 1) q ≤ factorDemand d θ (fun _ ↦ 1) q)
    (hbdd : BddAbove
      ((fun q : ℝ ↦ aggregateProfit d θ (fun _ : N ↦ q * 1)) '' Ioi 0))
    (hRe_nonneg : 0 ≤ singleFactorProfit d θ (fun _ ↦ 1)) :
    optPersonalizedProfit d θ ≤ 3 * singleFactorProfit d θ (fun _ ↦ 1) := by
  have hbounds' : ∀ j i, h * (1 : ℝ) ≤ pBar j i ∧ pBar j i ≤ h * Real.exp 2 * 1 := by
    simpa only [mul_one] using hbounds
  have h12 := optPersonalizedProfit_le_one_add_log_mul_of_bounds (f := fun _ : N ↦ 1)
    (fun _ ↦ zero_lt_one) hh hbounds' hmax hA1 hbdd hRe_nonneg
  norm_num at h12
  exact h12

/-- Numerical `7.38h` uniform-pricing `3`-approximation corollary (Section 2, line 82): since
`7.38 < Real.exp 2`, `pBar j i ∈ [h, 7.38 * h]` with `0 < h` implies `R̄ ≤ 3 * R^e`. -/
theorem uniformPricing_three_approx_of_le_738 {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {pBar : M → N → ℝ} {h : ℝ} (hh : 0 < h)
    (hbounds : ∀ j i, h ≤ pBar j i ∧ pBar j i ≤ 7.38 * h)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ q, 0 ≤ q →
      filteredDemand d pBar θ (fun _ ↦ 1) q ≤ factorDemand d θ (fun _ ↦ 1) q)
    (hbdd : BddAbove
      ((fun q : ℝ ↦ aggregateProfit d θ (fun _ : N ↦ q * 1)) '' Ioi 0))
    (hRe_nonneg : 0 ≤ singleFactorProfit d θ (fun _ ↦ 1)) :
    optPersonalizedProfit d θ ≤ 3 * singleFactorProfit d θ (fun _ ↦ 1) := by
  have hexp2 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  refine uniformPricing_three_approx hh (fun j i ↦ ?_) hmax hA1 hbdd hRe_nonneg
  refine ⟨(hbounds j i).1, (hbounds j i).2.trans ?_⟩
  nlinarith

end SingleFactorTheorem

/-! ### 3. Continuum Tightness, Box-Constrained Corollary 1, and Discrete Price Grids -/

section TightnessAndExtensions

/-- Continuum willingness-to-pay demand curve `d(p) = (1 / (1 + ln ρ)) * min(1, 1 / p)` on
`[0, ρ]` for `ρ > 1` achieving exact tightness `R̄ / R^e = 1 + ln ρ` in Theorem 1. -/
noncomputable def continuumTailDemand (ρ p : ℝ) : ℝ :=
  (1 / (1 + Real.log ρ)) * min 1 (1 / p)

/-- Definitional formula for `continuumTailDemand`. -/
theorem continuumTailDemand_def (ρ p : ℝ) :
    continuumTailDemand ρ p = (1 / (1 + Real.log ρ)) * min 1 (1 / p) :=
  rfl

/-- Nonnegativity of `continuumTailDemand ρ p` for `1 ≤ ρ` and `0 ≤ p`. -/
theorem continuumTailDemand_nonneg {ρ p : ℝ} (hρ : 1 ≤ ρ) (hp : 0 ≤ p) :
    0 ≤ continuumTailDemand ρ p := by
  have hk_pos : 0 < 1 / (1 + Real.log ρ) :=
    div_pos zero_lt_one (by linarith [Real.log_nonneg hρ])
  exact mul_nonneg hk_pos.le (le_min zero_le_one (div_nonneg zero_le_one hp))

/-- Expected personalized profit `∫_0^ρ d(p) dp = 1` for the continuum tightness distribution. -/
theorem integral_continuumTailDemand_eq_one {ρ : ℝ} (hρ : 1 < ρ) :
    ∫ p in (0 : ℝ)..ρ, continuumTailDemand ρ p = 1 := by
  have hk_ne : (1 + Real.log ρ) ≠ 0 := by linarith [Real.log_pos hρ]
  have h1ρ : (1 : ℝ) ≤ ρ := le_of_lt hρ
  have hcongr₁ : EqOn (fun p : ℝ ↦ min (1 : ℝ) (1 / p)) (fun _ ↦ (1 : ℝ)) (Ioc 0 1) := by
    intro p hp
    exact min_eq_left ((one_le_div hp.1).mpr hp.2)
  have hint₁ : IntervalIntegrable (fun p : ℝ ↦ min (1 : ℝ) (1 / p)) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun p hp ↦ ?_
    rw [uIoc_of_le zero_le_one] at hp
    exact (hcongr₁ hp).symm
  have hi₁ : (∫ p in (0 : ℝ)..1, min (1 : ℝ) (1 / p)) = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcongr₁,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hcongr₂ : EqOn (fun p : ℝ ↦ min (1 : ℝ) (1 / p)) (fun p : ℝ ↦ p⁻¹) (uIcc 1 ρ) := by
    intro p hp
    rw [uIcc_of_le h1ρ] at hp
    simp only [one_div, min_eq_right (inv_le_one_of_one_le₀ hp.1)]
  have hzero_notMem : (0 : ℝ) ∉ uIcc 1 ρ := by
    rw [uIcc_of_le h1ρ]
    exact fun h ↦ not_lt.mpr h.1 zero_lt_one
  have hint₂ : IntervalIntegrable (fun p : ℝ ↦ min (1 : ℝ) (1 / p)) volume 1 ρ := by
    have hcont : ContinuousOn (fun p : ℝ ↦ p⁻¹) (uIcc 1 ρ) :=
      continuousOn_inv₀.mono fun p hp h0 ↦ hzero_notMem (h0 ▸ hp)
    exact hcont.intervalIntegrable.congr fun p hp ↦ (hcongr₂ (Ioc_subset_Icc_self hp)).symm
  have hi₂ : (∫ p in (1 : ℝ)..ρ, min (1 : ℝ) (1 / p)) = Real.log ρ := by
    rw [intervalIntegral.integral_congr hcongr₂,
      integral_inv_eq_log_div zero_lt_one (zero_lt_one.trans hρ), div_one]
  simp only [continuumTailDemand_def, intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, hi₁, hi₂]
  field_simp [hk_ne]

/-- Uniform-pricing expected profit `q * d(q) ≤ 1 / (1 + ln ρ)` for all `q ∈ (0, ρ]`, with exact
equality `q * d(q) = 1 / (1 + ln ρ)` on the entire interval `[1, ρ]`. -/
theorem mul_continuumTailDemand_le {ρ q : ℝ} (hρ : 1 < ρ) (hq : q ∈ Ioc 0 ρ) :
    q * continuumTailDemand ρ q ≤ 1 / (1 + Real.log ρ) := by
  have hk_pos : 0 < 1 / (1 + Real.log ρ) := by
    refine div_pos zero_lt_one ?_
    linarith [Real.log_pos hρ]
  rw [continuumTailDemand_def, ← mul_assoc, mul_comm q (1 / (1 + Real.log ρ)), mul_assoc]
  refine mul_le_of_le_one_right hk_pos.le ?_
  rw [mul_min_of_nonneg _ _ hq.1.le, mul_one, mul_one_div_cancel hq.1.ne']
  exact min_le_right q 1

/-- Exact attainment `q * d(q) = 1 / (1 + ln ρ)` on `[1, ρ]` for `continuumTailDemand`. -/
theorem mul_continuumTailDemand_eq_of_mem_Icc {ρ q : ℝ} (hq : q ∈ Icc 1 ρ) :
    q * continuumTailDemand ρ q = 1 / (1 + Real.log ρ) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq.1
  have hmin : min (1 : ℝ) (1 / q) = 1 / q :=
    min_eq_right ((div_le_one hq_pos).mpr hq.1)
  rw [continuumTailDemand_def, hmin]
  field_simp [hq_pos.ne']

/-- Exact continuum tightness ratio `R̄ / R^e = 1 + Real.log ρ` for `continuumTailDemand ρ`
(`1 < ρ`). -/
theorem continuumTailDemand_ratio_eq {ρ : ℝ} (hρ : 1 < ρ) :
    (∫ p in (0 : ℝ)..ρ, continuumTailDemand ρ p) / (1 / (1 + Real.log ρ)) =
      1 + Real.log ρ := by
  have hk_ne : 1 + Real.log ρ ≠ 0 := by linarith [Real.log_pos hρ]
  rw [integral_continuumTailDemand_eq_one hρ]
  field_simp [hk_ne]

/-- Box-constrained optimal personalized profit along factor `f` on `[qmin, qmax]`. -/
noncomputable def constrainedPersonalizedProfit {N M : Type*} [Fintype N] [Fintype M]
    (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ) (qmin qmax : ℝ) : ℝ :=
  ∑ j : M, θ j * sSup (segmentProfit d j '' boxPriceSet f qmin qmax)

/-- Box-constrained single-factor profit along factor `f` with multiplier `q ∈ [qmin, qmax]`. -/
noncomputable def constrainedSingleFactorProfit {N M : Type*} [Fintype N] [Fintype M]
    (d : M → N → (N → ℝ) → ℝ) (θ : M → ℝ) (f : N → ℝ) (qmin qmax : ℝ) : ℝ :=
  sSup ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Icc qmin qmax)

/-- **Corollary 1**: If prices are constrained to `[qmin * f i, qmax * f i]` with `0 < qmin` and
`qmax = Real.exp k * qmin` (`0 < k`), and A1 holds on the constrained personalized optimal prices
`pBar`, then `constrainedPersonalizedProfit ≤ (1 + k) * constrainedSingleFactorProfit`. -/
theorem constrainedPersonalizedProfit_le_one_add_mul {N M : Type*} [Fintype N] [Nonempty N]
    [Fintype M] [Nonempty M] {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ}
    {pBar : M → N → ℝ} {f : N → ℝ} {qmin k : ℝ}
    (hf : ∀ i, 0 < f i) (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, 0 ≤ d j i p) (hqmin : 0 < qmin) (hk : 0 < k)
    (hpBar_mem : ∀ j, pBar j ∈ boxPriceSet f qmin (Real.exp k * qmin))
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (boxPriceSet f qmin (Real.exp k * qmin)) (pBar j))
    (hA1 : ∀ q, 0 ≤ q → filteredDemand d pBar θ f q ≤ factorDemand d θ f q)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) ''
      Icc qmin (Real.exp k * qmin))) :
    constrainedPersonalizedProfit d θ f qmin (Real.exp k * qmin) ≤
      (1 + k) * constrainedSingleFactorProfit d θ f qmin (Real.exp k * qmin) := by
  set qmax := Real.exp k * qmin
  set RfC := constrainedSingleFactorProfit d θ f qmin qmax
  have hqminmax : qmin ≤ qmax := le_mul_of_one_le_left hqmin.le (Real.one_le_exp hk.le)
  have hqmax_pos : 0 < qmax := mul_pos (Real.exp_pos k) hqmin
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦
    (mul_pos hqmin (hf i)).trans_le (hpBar_mem j i).1
  have hmin_ge : qmin ≤ minPriceRatio pBar f :=
    (Finset.le_inf'_iff _ _).mpr fun ji _ ↦ (le_div_iff₀ (hf ji.2)).mpr (hpBar_mem ji.1 ji.2).1
  have hmax_le : maxPriceRatio pBar f ≤ qmax :=
    Finset.sup'_le _ _ fun ji _ ↦ (div_le_iff₀ (hf ji.2)).mpr (hpBar_mem ji.1 ji.2).2
  have hqmin_Icc : qmin ∈ Icc qmin qmax := ⟨le_rfl, hqminmax⟩
  have hRfC_ge : ∀ q ∈ Icc qmin qmax, aggregateProfit d θ (fun i ↦ q * f i) ≤ RfC :=
    fun q hq ↦ le_csSup hbdd ⟨q, hq, rfl⟩
  have hRfC_nonneg : 0 ≤ RfC := by
    refine le_trans ?_ (hRfC_ge qmin hqmin_Icc)
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg hqmin.le (hf i).le) (hd j i _))
  have hG_nonneg : ∀ q, 0 ≤ filteredDemand d pBar θ f q := by
    intro q
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ j) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hind : 0 ≤ filterIndicator pBar f j i q := by
      rw [filterIndicator_def]
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (hf i).le (hd j i (pBar j))) hind
  have hconstr_eq : constrainedPersonalizedProfit d θ f qmin qmax =
      ∑ j : M, θ j * segmentProfit d j (pBar j) := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (θ j * ·) ?_
    exact csSup_image_eq_of_isMaxOn (hpBar_mem j) (hmax j)
  set pmin := minPriceRatio pBar f
  set pmax := maxPriceRatio pBar f
  have hpmin_pos : 0 < pmin := minPriceRatio_pos hpBar_pos hf
  have hpminmax : pmin ≤ pmax := minPriceRatio_le_maxPriceRatio pBar f
  have hRbar_box_eq : ∑ j : M, θ j * segmentProfit d j (pBar j) =
      pmin * filteredDemand d pBar θ f pmin +
        ∫ q in pmin..pmax, filteredDemand d pBar θ f q := by
    have hint_G : (∫ q in pmin..pmax, filteredDemand d pBar θ f q) =
        ∑ j : M, θ j * ∫ q in pmin..pmax, filteredSegmentDemand d pBar f j q := by
      simp only [filteredDemand_def]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        (intervalIntegrable_filteredSegmentDemand_of_le d pBar f j hpminmax).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hint_G]
    simp only [filteredDemand_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [segmentProfit_eq_qmin_mul_add_integral d pBar hf j]
    ring
  have hterm₁ : pmin * filteredDemand d pBar θ f pmin ≤ RfC := by
    calc pmin * filteredDemand d pBar θ f pmin
        ≤ pmin * factorDemand d θ f pmin :=
          mul_le_mul_of_nonneg_left (hA1 pmin hpmin_pos.le) hpmin_pos.le
      _ = aggregateProfit d θ (fun i ↦ pmin * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f pmin).symm
      _ ≤ RfC := hRfC_ge pmin ⟨hmin_ge, hpminmax.trans hmax_le⟩
  have hint_sub : (∫ q in pmin..pmax, filteredDemand d pBar θ f q) ≤
      ∫ q in qmin..qmax, filteredDemand d pBar θ f q := by
    have h1 : (∫ q in qmin..pmax, filteredDemand d pBar θ f q) =
        (∫ q in qmin..pmin, filteredDemand d pBar θ f q) +
          ∫ q in pmin..pmax, filteredDemand d pBar θ f q :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_filteredDemand_of_le d pBar θ f hmin_ge)
        (intervalIntegrable_filteredDemand_of_le d pBar θ f hpminmax)).symm
    have h2 : (∫ q in qmin..qmax, filteredDemand d pBar θ f q) =
        (∫ q in qmin..pmax, filteredDemand d pBar θ f q) +
          ∫ q in pmax..qmax, filteredDemand d pBar θ f q :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_filteredDemand_of_le d pBar θ f (hmin_ge.trans hpminmax))
        (intervalIntegrable_filteredDemand_of_le d pBar θ f hmax_le)).symm
    have ha : 0 ≤ ∫ q in qmin..pmin, filteredDemand d pBar θ f q :=
      intervalIntegral.integral_nonneg hmin_ge fun q _ ↦ hG_nonneg q
    have hb : 0 ≤ ∫ q in pmax..qmax, filteredDemand d pBar θ f q :=
      intervalIntegral.integral_nonneg hmax_le fun q _ ↦ hG_nonneg q
    linarith
  have hzero_notMem : (0 : ℝ) ∉ uIcc qmin qmax := by
    rw [uIcc_of_le hqminmax]
    exact fun h ↦ not_lt.mpr h.1 hqmin
  have hint_inv : IntervalIntegrable (fun q : ℝ ↦ RfC / q) volume qmin qmax :=
    (continuousOn_const.div continuousOn_id fun q hq h0 ↦ hzero_notMem (h0 ▸ hq)).intervalIntegrable
  have hmono : ∀ q ∈ Icc qmin qmax, filteredDemand d pBar θ f q ≤ RfC / q := by
    intro q hq
    have hq_pos : 0 < q := hqmin.trans_le hq.1
    rw [le_div_iff₀ hq_pos, mul_comm]
    calc q * filteredDemand d pBar θ f q
        ≤ q * factorDemand d θ f q := mul_le_mul_of_nonneg_left (hA1 q hq_pos.le) hq_pos.le
      _ = aggregateProfit d θ (fun i ↦ q * f i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d θ f q).symm
      _ ≤ RfC := hRfC_ge q hq
  have hterm₂ : (∫ q in qmin..qmax, filteredDemand d pBar θ f q) ≤ RfC * k := by
    calc (∫ q in qmin..qmax, filteredDemand d pBar θ f q)
        ≤ ∫ q in qmin..qmax, RfC / q :=
          intervalIntegral.integral_mono_on hqminmax
            (intervalIntegrable_filteredDemand_of_le d pBar θ f hqminmax) hint_inv hmono
      _ = RfC * ∫ q in qmin..qmax, q⁻¹ := by
          simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      _ = RfC * Real.log (qmax / qmin) := by rw [integral_inv_eq_log_div hqmin hqmax_pos]
      _ = RfC * k := by
          have hdiv : qmax / qmin = Real.exp k := by
            dsimp [qmax]
            rw [mul_div_cancel_right₀ _ hqmin.ne']
          rw [hdiv, Real.log_exp]
  rw [hconstr_eq, hRbar_box_eq]
  nlinarith

/-- Next grid point `q_{k+1}` in a finite decreasing grid `q : Fin K → ℝ`, with `q_K := 0`. -/
noncomputable def discreteGridNext {K : ℕ} (q : Fin K → ℝ) (k : Fin K) : ℝ :=
  if h : k.1 + 1 < K then q ⟨k.1 + 1, h⟩ else 0

/-- Finite-grid single-factor bound `β_Q = ∑ k : Fin K, (q k - q_{k+1}) / q k`. -/
noncomputable def discreteGridBoundFactor {K : ℕ} (q : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (q k - discreteGridNext q k) / q k

/-- Definitional formula for `discreteGridBoundFactor`. -/
theorem discreteGridBoundFactor_def {K : ℕ} (q : Fin K → ℝ) :
    discreteGridBoundFactor q = ∑ k : Fin K, (q k - discreteGridNext q k) / q k :=
  rfl

/-- Elementary cardinality bound `discreteGridBoundFactor q ≤ K` for positive grids. -/
theorem discreteGridBoundFactor_le {K : ℕ} {q : Fin K → ℝ} (hq_pos : ∀ k, 0 < q k) :
    discreteGridBoundFactor q ≤ K := by
  rw [discreteGridBoundFactor_def]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      (q k - discreteGridNext q k) / q k ≤ 1 := by
    intro k _
    have hnext_nonneg : 0 ≤ discreteGridNext q k := by
      rw [discreteGridNext]
      split_ifs
      · exact (hq_pos _).le
      · exact le_rfl
    rw [div_le_one (hq_pos k)]
    linarith
  exact (Finset.sum_le_sum hle).trans (by simp)

private lemma discreteGrid_reconstruct {K : ℕ} {q : Fin K → ℝ} (hq_anti : StrictAnti q)
    (r : Fin K) :
    ∑ k : Fin K, (q k - discreteGridNext q k) * (if q k ≤ q r then (1 : ℝ) else 0) = q r := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < K then q ⟨m, hm⟩ else 0
  have hg_lt : ∀ {m : ℕ} (hm : m < K), g m = q ⟨m, hm⟩ := fun hm ↦ by
    dsimp [g]
    split_ifs
    rfl
  have hg_ge : ∀ {m : ℕ} (hm : ¬(m < K)), g m = 0 := fun hm ↦ by
    dsimp [g]
    split_ifs
    rfl
  have hterm : ∀ k : Fin K,
      (q k - discreteGridNext q k) * (if q k ≤ q r then (1 : ℝ) else 0) =
        if r.1 ≤ k.1 then g k.1 - g (k.1 + 1) else 0 := by
    intro k
    have hle_iff : q k ≤ q r ↔ r.1 ≤ k.1 := hq_anti.le_iff_ge
    split_ifs with hqk hrk hrk
    · rw [mul_one, hg_lt k.isLt]
      dsimp [discreteGridNext]
    · exact absurd (hle_iff.mp hqk) hrk
    · exact absurd (hle_iff.mpr hrk) hqk
    · rw [mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  have hsum_nat :
      (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ r.1 ≤ k.1), (g k.1 - g (k.1 + 1))) =
        ∑ m ∈ (Finset.range K).filter (fun m ↦ r.1 ≤ m), (g m - g (m + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_range.mpr k.isLt, hk.2⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, rfl⟩
    · intro k _
      rfl
  rw [hsum_nat]
  have hIco : (Finset.range K).filter (fun m ↦ r.1 ≤ m) = Finset.Ico r.1 K := by
    ext m
    simp [Finset.mem_Ico, and_comm]
  rw [hIco, Finset.sum_Ico_eq_sub _ r.isLt.le, Finset.sum_range_sub' g K,
    Finset.sum_range_sub' g r.1, hg_lt r.isLt, hg_ge (lt_irrefl K)]
  ring

/-- Refined single-factor bound `R̄ ≤ β_Q * R^f` when all normalized optimal prices `pBar j i / f i`
lie on a finite strictly decreasing positive grid `q : Fin K → ℝ`. -/
theorem optPersonalizedProfit_le_discreteGridBoundFactor_mul {N M : Type*} [Fintype N]
    [Fintype M] {K : ℕ} {q : Fin K → ℝ}
    (hq_anti : StrictAnti q) (hq_pos : ∀ k, 0 < q k)
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → N → ℝ} {f : N → ℝ}
    (hf : ∀ i, 0 < f i)
    (hpBar_grid : ∀ j i, ∃ r : Fin K, pBar j i / f i = q r)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet N) (pBar j))
    (hA1 : ∀ t, 0 ≤ t → filteredDemand d pBar θ f t ≤ factorDemand d θ f t)
    (hbdd : BddAbove ((fun t : ℝ ↦ aggregateProfit d θ (fun i ↦ t * f i)) '' Ioi 0)) :
    optPersonalizedProfit d θ ≤ discreteGridBoundFactor q * singleFactorProfit d θ f := by
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun j i ↦ by
    obtain ⟨r, hr⟩ := hpBar_grid j i
    have hdiv : 0 < pBar j i / f i := hr ▸ hq_pos r
    exact (div_pos_iff_of_pos_right (hf i)).mp hdiv
  have hRbar_eq : optPersonalizedProfit d θ =
      ∑ k : Fin K, (q k - discreteGridNext q k) * filteredDemand d pBar θ f (q k) := by
    rw [optPersonalizedProfit_eq_of_isMaxOn θ (fun j i ↦ (hpBar_pos j i).le) hmax]
    have hswap : (∑ k : Fin K, (q k - discreteGridNext q k) * filteredDemand d pBar θ f (q k)) =
        ∑ j : M, θ j * ∑ i : N, f i * d j i (pBar j) *
          ∑ k : Fin K, (q k - discreteGridNext q k) * filterIndicator pBar f j i (q k) := by
      simp only [filteredDemand_def, filteredSegmentDemand_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (θ j * ·) ?_
    rw [segmentProfit_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨r, hr⟩ := hpBar_grid j i
    simp_rw [filterIndicator_def, hr]
    rw [discreteGrid_reconstruct hq_anti r, ← hr]
    field_simp [(hf i).ne']
  rw [hRbar_eq, discreteGridBoundFactor_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnext_le : discreteGridNext q k ≤ q k := by
    rw [discreteGridNext]
    split_ifs with hk
    · exact (hq_anti (Nat.lt_succ_self k.1)).le
    · exact (hq_pos k).le
  have hdiff_nonneg : 0 ≤ q k - discreteGridNext q k := sub_nonneg.mpr hnext_le
  have hk_pos : 0 < q k := hq_pos k
  calc (q k - discreteGridNext q k) * filteredDemand d pBar θ f (q k)
      = ((q k - discreteGridNext q k) / q k) * (q k * filteredDemand d pBar θ f (q k)) := by
          field_simp [hk_pos.ne']
    _ ≤ ((q k - discreteGridNext q k) / q k) * (q k * factorDemand d θ f (q k)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hA1 (q k) hk_pos.le) hk_pos.le)
            (div_nonneg hdiff_nonneg hk_pos.le)
    _ = ((q k - discreteGridNext q k) / q k) * aggregateProfit d θ (fun i ↦ q k * f i) := by
          rw [aggregateProfit_smul_eq_mul_factorDemand]
    _ ≤ ((q k - discreteGridNext q k) / q k) * singleFactorProfit d θ f := by
          refine mul_le_mul_of_nonneg_left
            (aggregateProfit_smul_le_singleFactorProfit hbdd hk_pos)
            (div_nonneg hdiff_nonneg hk_pos.le)

/-- Explicit `K`-segment tightness construction achieving exact equality
`optPersonalizedProfit d θ = discreteGridBoundFactor q * singleFactorProfit d θ (fun _ ↦ 1)`
for any finite strictly decreasing positive grid `q : Fin K → ℝ` (`0 < K`). -/
theorem discreteGridTightness_eq {K : ℕ} (hK : 0 < K) {q : Fin K → ℝ}
    (hq_anti : StrictAnti q) (hq_pos : ∀ k, 0 < q k) :
    let qLast : ℝ := q ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    let θ : Fin K → ℝ := fun k ↦
      qLast * (1 / q k - if hk : 0 < k.1 then 1 / q ⟨k.1 - 1, by omega⟩ else 0)
    let d : Fin K → Fin 1 → (Fin 1 → ℝ) → ℝ := fun k _ p ↦ if p 0 ≤ q k then 1 else 0
    (∀ k, 0 < θ k) ∧ (∑ k : Fin K, θ k = 1) ∧
      optPersonalizedProfit d θ =
        discreteGridBoundFactor q * singleFactorProfit d θ (fun _ ↦ 1) := by
  intro qLast θ d
  have hqLast_pos : 0 < qLast := hq_pos _
  have hθ_pos : ∀ k : Fin K, 0 < θ k := by
    intro k
    dsimp [θ]
    refine mul_pos hqLast_pos ?_
    split_ifs with hk
    · have hlt : q k < q ⟨k.1 - 1, by omega⟩ := hq_anti (Nat.sub_lt hk zero_lt_one)
      exact sub_pos.mpr (one_div_lt_one_div_of_lt (hq_pos k) hlt)
    · simpa using one_div_pos.mpr (hq_pos k)
  let hinv : ℕ → ℝ := fun m ↦ if hm : 0 < m ∧ m ≤ K then 1 / q ⟨m - 1, by omega⟩ else 0
  have hinv_succ : ∀ k : Fin K, hinv (k.1 + 1) = 1 / q k := fun k ↦ by
    dsimp [hinv]
    split_ifs with h
    · congr 2
    · exact absurd ⟨Nat.succ_pos _, k.isLt⟩ h
  have hinv_zero : hinv 0 = 0 := by
    dsimp [hinv]
  have hinv_self : ∀ k : Fin K,
      hinv k.1 = if hk : 0 < k.1 then 1 / q ⟨k.1 - 1, by omega⟩ else 0 := fun k ↦ by
    dsimp [hinv]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, k.isLt.le⟩ h1
    · rfl
  have hθ_eq : ∀ k : Fin K, θ k = qLast * (hinv (k.1 + 1) - hinv k.1) := fun k ↦ by
    dsimp [θ]
    rw [hinv_succ k, hinv_self k]
  have hprefix_sum : ∀ r : Fin K,
      (∑ k : Fin K, if k.1 ≤ r.1 then θ k else 0) = qLast / q r := by
    intro r
    have hsum_nat : (∑ k : Fin K, if k.1 ≤ r.1 then θ k else 0) =
        ∑ m ∈ Finset.range (r.1 + 1), qLast * (hinv (m + 1) - hinv m) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro m hm
        have hm_le : m ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ⟨⟨m, hm_le.trans_lt r.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le⟩, rfl⟩
      · intro k _
        exact hθ_eq k
    rw [hsum_nat, ← Finset.mul_sum, Finset.sum_range_sub hinv (r.1 + 1),
      hinv_succ r, hinv_zero, sub_zero, mul_one_div]
  have hsum_one : ∑ k : Fin K, θ k = 1 := by
    let rLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    have hle : ∀ k : Fin K, θ k = if k.1 ≤ rLast.1 then θ k else 0 := fun k ↦ by
      split_ifs with hk
      · rfl
      · exact absurd (Nat.le_pred_of_lt k.isLt) hk
    calc ∑ k : Fin K, θ k
        = ∑ k : Fin K, if k.1 ≤ rLast.1 then θ k else 0 := Finset.sum_congr rfl fun k _ ↦ hle k
      _ = qLast / q rLast := hprefix_sum rLast
      _ = 1 := div_self hqLast_pos.ne'
  have hseg_max : ∀ k : Fin K,
      IsMaxOn (segmentProfit d k) (nonnegPriceSet (Fin 1)) (fun _ ↦ q k) := by
    intro k p _
    simp only [segmentProfit_def, Fintype.sum_unique, Fin.default_eq_zero, d, le_refl, ↓reduceIte,
      mul_one]
    change (p 0 * if p 0 ≤ q k then (1 : ℝ) else 0) ≤ q k
    split_ifs with hp
    · rw [mul_one]
      exact hp
    · rw [mul_zero]
      exact (hq_pos k).le
  have hRbar_eq : optPersonalizedProfit d θ = qLast * discreteGridBoundFactor q := by
    rw [optPersonalizedProfit_eq_of_isMaxOn θ (fun k _ ↦ (hq_pos k).le) hseg_max]
    have hterm_eq : ∀ k : Fin K, θ k * segmentProfit d k (fun _ ↦ q k) =
        qLast * (if hk0 : 0 < k.1 then
          (q ⟨k.1 - 1, by omega⟩ - q k) / q ⟨k.1 - 1, by omega⟩
        else 1) := by
      intro k
      have hseg : segmentProfit d k (fun _ ↦ q k) = q k := by
        simp [segmentProfit_def, d]
      rw [hseg]
      dsimp [θ]
      split_ifs with hk0
      · have hne1 : q ⟨k.1 - 1, by omega⟩ ≠ 0 := (hq_pos _).ne'
        have hne2 : q k ≠ 0 := (hq_pos k).ne'
        field_simp [hne1, hne2]
      · have hne2 : q k ≠ 0 := (hq_pos k).ne'
        field_simp [hne2]
        ring
    simp_rw [hterm_eq]
    have hsplit : (∑ k : Fin K, qLast * (if hk0 : 0 < k.1 then
        (q ⟨k.1 - 1, by omega⟩ - q k) / q ⟨k.1 - 1, by omega⟩ else 1)) =
        qLast * (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ 0 < k.1),
          (q ⟨k.1 - 1, by omega⟩ - q k) / q ⟨k.1 - 1, by omega⟩) := by
      rw [← Finset.mul_sum]
      congr 1
      have hk0_mem : (⟨0, hK⟩ : Fin K) ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hk0_mem]
      have h0_val : (if hk0 : 0 < (⟨0, hK⟩ : Fin K).1 then
          (q ⟨0 - 1, by omega⟩ - q ⟨0, hK⟩) / q ⟨0 - 1, by omega⟩ else 1) = 1 := by simp
      rw [h0_val]
      congr 1
      have herase : Finset.univ.erase (⟨0, hK⟩ : Fin K) =
          Finset.univ.filter (fun k : Fin K ↦ 0 < k.1) := by
        ext k
        simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
      rw [herase]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      simp [hkpos]
    rw [hsplit, discreteGridBoundFactor_def]
    congr 1
    let rLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rLast)]
    have hrLast_val : (q rLast - discreteGridNext q rLast) / q rLast = 1 := by
      have hnot : ¬(rLast.1 + 1 < K) := by dsimp [rLast]; omega
      have hne_rLast : q rLast ≠ 0 := hqLast_pos.ne'
      simp [discreteGridNext, hnot, div_self hne_rLast]
    rw [hrLast_val]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      have hkpos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 : k.1 - 1 = K - 1 := congrArg Fin.val heq
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : 0 < k₁.1 := (Finset.mem_filter.mp hk₁).2
      have h2 : 0 < k₂.1 := (Finset.mem_filter.mp hk₂).2
      have hsub : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro m hm
      have hm_ne : m ≠ rLast := (Finset.mem_erase.mp hm).1
      have hm_lt : m.1 + 1 < K := by
        have hne_val : m.1 ≠ K - 1 := fun h ↦ hm_ne (Fin.ext h)
        omega
      refine ⟨⟨m.1 + 1, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, ?_⟩
      exact Fin.ext (Nat.succ_sub_one m.1)
    · intro k hk
      have hkpos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      have hk_lt : k.1 - 1 + 1 < K := by omega
      have hfin : (⟨k.1 - 1 + 1, hk_lt⟩ : Fin K) = k := Fin.ext (Nat.sub_add_cancel hkpos)
      dsimp [discreteGridNext]
      split_ifs
      rw [hfin]
  have hagg_le : ∀ p : ℝ, 0 < p → aggregateProfit d θ (fun _ ↦ p * 1) ≤ qLast := by
    intro p _
    simp only [aggregateProfit_def, segmentProfit_def, Fintype.sum_unique, mul_one, d]
    by_cases hS : (Finset.univ.filter (fun k : Fin K ↦ p ≤ q k)).Nonempty
    · set S := Finset.univ.filter (fun k : Fin K ↦ p ≤ q k)
      set r := S.max' hS
      have hr_mem : p ≤ q r := (Finset.mem_filter.mp (S.max'_mem hS)).2
      have hiff : ∀ k : Fin K, p ≤ q k ↔ k.1 ≤ r.1 := fun k ↦
        ⟨fun hk ↦ S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
         fun hk ↦ hr_mem.trans (hq_anti.le_iff_ge.mpr hk)⟩
      have hsum_eq : (∑ k : Fin K, θ k * (p * if p ≤ q k then 1 else 0)) =
          p * ∑ k : Fin K, if k.1 ≤ r.1 then θ k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h1 h2 h2
        · ring
        · exact absurd ((hiff k).mp h1) h2
        · exact absurd ((hiff k).mpr h2) h1
        · ring
      rw [hsum_eq, hprefix_sum r]
      calc p * (qLast / q r)
          ≤ q r * (qLast / q r) :=
            mul_le_mul_of_nonneg_right hr_mem (div_nonneg hqLast_pos.le (hq_pos r).le)
        _ = qLast := mul_div_cancel₀ _ (hq_pos r).ne'
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hzero : ∀ k : Fin K, ¬(p ≤ q k) := fun k hk ↦ by
        have hmem : k ∈ Finset.univ.filter (fun k : Fin K ↦ p ≤ q k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        rw [hS] at hmem
        exact Finset.notMem_empty k hmem
      have hsum0 : (∑ k : Fin K, θ k * (p * if p ≤ q k then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hzero k]
      rw [hsum0]
      exact hqLast_pos.le
  have hagg_at : aggregateProfit d θ (fun _ ↦ q ⟨0, hK⟩ * 1) = qLast := by
    simp only [aggregateProfit_def, segmentProfit_def, Fintype.sum_unique, mul_one, d]
    have hiff : ∀ k : Fin K, q ⟨0, hK⟩ ≤ q k ↔ k.1 ≤ (⟨0, hK⟩ : Fin K).1 := fun k ↦
      hq_anti.le_iff_ge
    have hsum_eq : (∑ k : Fin K, θ k * (q ⟨0, hK⟩ * if q ⟨0, hK⟩ ≤ q k then 1 else 0)) =
        q ⟨0, hK⟩ * ∑ k : Fin K, if k.1 ≤ (⟨0, hK⟩ : Fin K).1 then θ k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h1 h2 h2
      · ring
      · exact absurd ((hiff k).mp h1) h2
      · exact absurd ((hiff k).mpr h2) h1
      · ring
    rw [hsum_eq, hprefix_sum ⟨0, hK⟩]
    exact mul_div_cancel₀ _ (hq_pos ⟨0, hK⟩).ne'
  have hRf_eq : singleFactorProfit d θ (fun _ ↦ 1) = qLast := by
    rw [singleFactorProfit_def]
    refine le_antisymm (csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hagg_le p hp
    · exact le_csSup ⟨qLast, by rintro _ ⟨p, hp, rfl⟩; exact hagg_le p hp⟩
        ⟨q ⟨0, hK⟩, hq_pos ⟨0, hK⟩, hagg_at⟩
  exact ⟨hθ_pos, hsum_one, by rw [hRbar_eq, hRf_eq, mul_comm]⟩

end TightnessAndExtensions

end Papers.arxiv_2102_03038

