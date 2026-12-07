module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product Personalized
Pricing", arXiv:2102.03038 (v2), https://arxiv.org/abs/2102.03038. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2102_03038.Factors

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Product Personalized Pricing: Non-Linear Pricing and Mixed Bundling

Formalization of Sections 4.3 ("Linear Pricing Versus Non-Linear Personalized Pricing",
lines 331–344) and 4.4 ("Bundle-size pricing as an approximation to mixed bundling",
lines 357–361) of Guillermo Gallego and Gerardo Berbeglia, "Bounds and Heuristics for Multi-Product
Personalized Pricing" (`arXiv:2102.03038v2`):

1. **Linear versus non-linear pricing (Section 4.3, lines 331–333, 336–344)**:
   bundle-size linear factor `bundleSizeFactor n i = i.1 + 1` (for bundle sizes `1, …, n`),
   linear price schedule `linearPriceSchedule n q i = (i.1 + 1) * q`, total units demanded
   `totalUnitsDemanded d p = ∑ i, (i.1 + 1) * d i p`, single-segment guarantee
   `nonlinearSingleSegment_le_linearBound`, multi-segment Corollary 4
   `corollary4_nonlinearPricing_vs_linearPricing` (`R̄ ≤ β * R^f ≤ β * R^*`), and an explicit
   `n = 2` counterexample `exists_corollary4_decreasing_typo_violates_A1` showing that the source
   typo `"decreasing in p_k, k ≠ i"` on line 339 violates `A1`.
2. **M-matrix linear demand valuation spread (Section 4.3, line 334)**:
   discrete-concavity ratio monotonicity `antitone_div_succ_of_discreteConcave`, exact spread
   formulas `linearDemand_mMatrix_bundleSize_spread` (`q_min = v_{n-1} / (2n)`,
   `q_max = v_0 / 2`, `ρ = n * v_0 / v_{n-1}`, `β = 1 + Real.log (n * v_0 / v_{n-1})`) for
   `d(p) = a - B *ᵥ p` with `B.PosDef`, `B.IsZMatrix`, `0 ≤ B *ᵥ bundleSizeFactor n`, and
   `v = B⁻¹ *ᵥ a > 0`, plus a concrete `n = 2` counterexample
   `exists_increasing_concave_without_zero_anchor_spread_counterexample` (`v = ![1, 3]`) showing
   increasing concave `v` on `{1, 2}` without `v(0) ≥ 0` does not yield `v(2)/2 ≤ v(1)/1`.
3. **Bundle-size pricing as an approximation to mixed bundling (Section 4.4, lines 357–361)**:
   non-trivial bundle carrier `NonemptyBundle N` (cardinality `2 ^ |N| - 1`), uniform bundle
   factor `uniformBundleFactor`, component pricing factor `componentBundleFactor`, bundle-size
   pricing factor `bundleSizePricingFactor`, single-segment (`R^* ≤ β * R^f`) and multi-segment
   (`R̄ ≤ β * R^f`) performance guarantees under `A0 + A1` and under `A0 + P1 + P2`, and the exact
   `n = 2` worked example `mixedBundling_twoProduct_worked_example` (`q_min = 1`, `q_max = 2`,
   `ρ = 2`, `β = 1 + Real.log 2`).

## Main declarations

- `Papers.arxiv_2102_03038.bundleSizeFactor`,
  `Papers.arxiv_2102_03038.linearPriceSchedule`,
  `Papers.arxiv_2102_03038.singleFactorProfit_bundleSizeFactor_eq`,
  `Papers.arxiv_2102_03038.totalUnitsDemanded`,
  `Papers.arxiv_2102_03038.bundleSizeFactor_dotProduct_eq_totalUnitsDemanded`,
  `Papers.arxiv_2102_03038.isAggregateMonotoneAlongOn_bundleSizeFactor_iff`,
  `Papers.arxiv_2102_03038.nonlinearSingleSegment_le_linearBound`,
  `Papers.arxiv_2102_03038.corollary4_nonlinearPricing_vs_linearPricing`,
  `Papers.arxiv_2102_03038.exists_corollary4_decreasing_typo_violates_A1`.
- `Papers.arxiv_2102_03038.antitone_div_succ_of_discreteConcave`,
  `Papers.arxiv_2102_03038.linearDemand_mMatrix_bundleSize_spread`,
  `Papers.arxiv_2102_03038.exists_increasing_concave_without_zero_anchor_spread_counterexample`.
- `Papers.arxiv_2102_03038.NonemptyBundle`,
  `Papers.arxiv_2102_03038.card_nonemptyBundle`,
  `Papers.arxiv_2102_03038.uniformBundleFactor`,
  `Papers.arxiv_2102_03038.componentBundleFactor`,
  `Papers.arxiv_2102_03038.bundleSizePricingFactor`,
  `Papers.arxiv_2102_03038.bundleSizePricingFactor_natCast_eq_uniformBundleFactor`,
  `Papers.arxiv_2102_03038.mixedBundleProfit`,
  `Papers.arxiv_2102_03038.optMixedBundleProfit`,
  `Papers.arxiv_2102_03038.mixedBundling_singleSegment_bound_of_A1`,
  `Papers.arxiv_2102_03038.mixedBundling_singleSegment_bound_of_substitutes`,
  `Papers.arxiv_2102_03038.mixedBundling_multiSegment_bound_of_A1`,
  `Papers.arxiv_2102_03038.mixedBundling_multiSegment_bound_of_substitutes`,
  `Papers.arxiv_2102_03038.mixedBundling_twoProduct_worked_example`.

## Source correspondence

- `PPV9.tex` (`arXiv:2102.03038v2`), Sections 4.3–4.4:
  - Linear vs. non-linear pricing and Corollary 4 (lines 331–333, 336–344):
    `bundleSizeFactor`, `linearPriceSchedule`, `totalUnitsDemanded`,
    `nonlinearSingleSegment_le_linearBound`, `corollary4_nonlinearPricing_vs_linearPricing`,
    `exists_corollary4_decreasing_typo_violates_A1`.
  - M-matrix linear demand valuation spread (line 334):
    `antitone_div_succ_of_discreteConcave`, `linearDemand_mMatrix_bundleSize_spread`,
    `exists_increasing_concave_without_zero_anchor_spread_counterexample`.
  - Bundle-size pricing approximation to mixed bundling (lines 357–361):
    `NonemptyBundle`, `uniformBundleFactor`, `componentBundleFactor`, `bundleSizePricingFactor`,
    `mixedBundling_singleSegment_bound_of_A1`, `mixedBundling_singleSegment_bound_of_substitutes`,
    `mixedBundling_multiSegment_bound_of_A1`, `mixedBundling_multiSegment_bound_of_substitutes`,
    `mixedBundling_twoProduct_worked_example`.

## Formalization Notes

- Section 4.3, Corollary 4 (line 339): states `"d_{ij}(p) is decreasing in p_k, k ≠ i"` instead of
  `"increasing in p_k, k ≠ i"` (as written in Proposition 1, line 163, and Section 4.3 prose,
  lines 332 and 336). With decreasing cross-price responses, `A1` fails
  (`exists_corollary4_decreasing_typo_violates_A1`).
- Section 4.3, line 334: for `p^* = (1 / 2) • v`, the normalized ratios are `q_min = v_n / (2n)`
  and `q_max = v_1 / 2` (the factor `1 / 2` cancels in `ρ = q_max / q_min = n v_1 / v_n`), and
  decreasing average valuation `v_i / i` requires concavity anchored at `v(0) ≥ 0` rather than
  concavity on `{1, …, n}` alone (`v = ![1, 3]` gives `v(1)/1 = 1 < 3/2 = v(2)/2`,
  `exists_increasing_concave_without_zero_anchor_spread_counterexample`).
- Section 4.4, line 360: writes `2^{n-1}` for the number of non-trivial bundles of `n` products;
  there are `2^n - 1` non-trivial bundles (`card_nonemptyBundle`).
-/

public section

namespace Papers.arxiv_2102_03038

open Finset Matrix Set

private lemma bddAbove_singleFactor_of_bddAbove_nonneg {N M : Type*} [Fintype N] [Fintype M]
    {d : M → N → (N → ℝ) → ℝ} {θ : M → ℝ} {f : N → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hbdd : BddAbove (aggregateProfit d θ '' nonnegPriceSet N)) :
    BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun i ↦ q * f i)) '' Set.Ioi 0) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hB ⟨fun i ↦ q * f i, fun i ↦ mul_nonneg hq.le (hf i), rfl⟩

/-! ### 1. Linear Pricing Versus Non-Linear Personalized Pricing (Section 4.3) -/

section NonlinearPricing

/-- Bundle-size linear factor `f_i = i + 1` for `i : Fin n` (indexing bundle sizes `1, …, n`). -/
@[expose] def bundleSizeFactor (n : ℕ) (i : Fin n) : ℝ :=
  (i.1 + 1 : ℝ)

/-- Definitional formula for `bundleSizeFactor`. -/
theorem bundleSizeFactor_def (n : ℕ) (i : Fin n) :
    bundleSizeFactor n i = (i.1 + 1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `bundleSizeFactor`. -/
@[simp, grind =]
theorem bundleSizeFactor_apply (n : ℕ) (i : Fin n) :
    bundleSizeFactor n i = (i.1 + 1 : ℝ) :=
  rfl

/-- Positivity of `bundleSizeFactor n i` for every bundle size `i : Fin n`. -/
theorem bundleSizeFactor_pos (n : ℕ) (i : Fin n) :
    0 < bundleSizeFactor n i := by
  rw [bundleSizeFactor_def]
  positivity

/-- Linear price schedule `p_i = (i + 1) * q` with constant per-unit price `q`. -/
@[expose] def linearPriceSchedule (n : ℕ) (q : ℝ) (i : Fin n) : ℝ :=
  (i.1 + 1 : ℝ) * q

/-- Definitional formula for `linearPriceSchedule`. -/
theorem linearPriceSchedule_def (n : ℕ) (q : ℝ) (i : Fin n) :
    linearPriceSchedule n q i = (i.1 + 1 : ℝ) * q :=
  rfl

/-- Coordinate evaluation of `linearPriceSchedule`. -/
@[simp, grind =]
theorem linearPriceSchedule_apply (n : ℕ) (q : ℝ) (i : Fin n) :
    linearPriceSchedule n q i = (i.1 + 1 : ℝ) * q :=
  rfl

/-- Nonnegativity of `linearPriceSchedule n q` when `0 ≤ q`. -/
theorem linearPriceSchedule_nonneg (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    linearPriceSchedule n q ∈ nonnegPriceSet (Fin n) := by
  intro i
  rw [linearPriceSchedule_def]
  exact mul_nonneg (bundleSizeFactor_pos n i).le hq

/-- Single-factor profit along `bundleSizeFactor n` is the supremum of aggregate profit over all
strictly positive linear price schedules `p_i = (i + 1) * q` (`q > 0`). -/
theorem singleFactorProfit_bundleSizeFactor_eq {M : Type*} [Fintype M] (n : ℕ)
    (d : M → Fin n → (Fin n → ℝ) → ℝ) (θ : M → ℝ) :
    singleFactorProfit d θ (bundleSizeFactor n) =
      sSup ((fun q : ℝ ↦ aggregateProfit d θ (linearPriceSchedule n q)) '' Set.Ioi 0) := by
  rw [singleFactorProfit_def]
  congr 1
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, hq, ?_⟩
    dsimp only
    congr 1
    funext i
    rw [bundleSizeFactor_def, linearPriceSchedule_def, mul_comm]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, hq, ?_⟩
    dsimp only
    congr 1
    funext i
    rw [bundleSizeFactor_def, linearPriceSchedule_def, mul_comm]

/-- Total number of product units `∑ i, (i + 1) * d_i(p)` demanded at bundle price vector `p`. -/
@[expose] def totalUnitsDemanded {n : ℕ} (d : Fin n → (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (i.1 + 1 : ℝ) * d i p

/-- Definitional formula for `totalUnitsDemanded`. -/
theorem totalUnitsDemanded_def {n : ℕ} (d : Fin n → (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    totalUnitsDemanded d p = ∑ i : Fin n, (i.1 + 1 : ℝ) * d i p :=
  rfl

/-- The `bundleSizeFactor`-weighted demand dot product equals `totalUnitsDemanded`. -/
theorem bundleSizeFactor_dotProduct_eq_totalUnitsDemanded {n : ℕ}
    (d : Fin n → (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    bundleSizeFactor n ⬝ᵥ (fun i ↦ d i p) = totalUnitsDemanded d p := by
  rw [dotProduct, totalUnitsDemanded_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bundleSizeFactor_def]

/-- `IsAggregateMonotoneAlongOn` along `bundleSizeFactor n` is equivalent to weak antitonicity of
`totalUnitsDemanded d` in each bundle price `p_k`. -/
theorem isAggregateMonotoneAlongOn_bundleSizeFactor_iff {n : ℕ}
    (S : Set (Fin n → ℝ)) (d : Fin n → (Fin n → ℝ) → ℝ) :
    IsAggregateMonotoneAlongOn S d (bundleSizeFactor n) ↔
      ∀ (k : Fin n) (p : Fin n → ℝ) (_ : p ∈ S) (t : ℝ) (_ : p k ≤ t)
        (_ : Function.update p k t ∈ S),
        totalUnitsDemanded d (Function.update p k t) ≤ totalUnitsDemanded d p :=
  Iff.rfl

/-- Global `IsAggregateMonotoneAlong` along `bundleSizeFactor n` is equivalent to weak antitonicity
of `totalUnitsDemanded d` in each bundle price `p_k`. -/
theorem isAggregateMonotoneAlong_bundleSizeFactor_iff {n : ℕ}
    (d : Fin n → (Fin n → ℝ) → ℝ) :
    IsAggregateMonotoneAlong d (bundleSizeFactor n) ↔
      ∀ (k : Fin n) (p : Fin n → ℝ) (t : ℝ), p k ≤ t →
        totalUnitsDemanded d (Function.update p k t) ≤ totalUnitsDemanded d p := by
  simp only [isAggregateMonotoneAlong_iff, bundleSizeFactor_def, totalUnitsDemanded_def]

/-- Single-segment linear versus non-linear pricing bound (`PPV9.tex`, line 332): when `d_i(p)`
satisfies weak substitutes `P1` and `totalUnitsDemanded d p` is weakly decreasing in each `p_k`
(`P2`), optimal non-linear pricing profit is bounded by `β` times optimal linear pricing profit. -/
theorem nonlinearSingleSegment_le_linearBound {n : ℕ} [NeZero n]
    {d : Fin n → (Fin n → ℝ) → ℝ} {pBar : Fin n → ℝ}
    (hd : ∀ i p, p ∈ nonnegPriceSet (Fin n) → 0 ≤ d i p)
    (hpBar_pos : ∀ i, 0 < pBar i)
    (hmax : IsMaxOn (segmentProfit (fun _ : Unit ↦ d) ()) (nonnegPriceSet (Fin n)) pBar)
    (hP1 : IsWeakSubstitutesOn (nonnegPriceSet (Fin n)) d)
    (hP2 : ∀ (k : Fin n) (p : Fin n → ℝ) (_ : p ∈ nonnegPriceSet (Fin n)) (t : ℝ) (_ : p k ≤ t)
      (_ : Function.update p k t ∈ nonnegPriceSet (Fin n)),
      totalUnitsDemanded d (Function.update p k t) ≤ totalUnitsDemanded d p)
    (hbdd : BddAbove (aggregateProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ 1) ''
      nonnegPriceSet (Fin n))) :
    optNonPersonalizedProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ 1) ≤
      singleFactorBoundFactor (fun _ : Unit ↦ pBar) (bundleSizeFactor n) *
        singleFactorProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ 1) (bundleSizeFactor n) := by
  have hP2' : IsAggregateMonotoneAlongOn (nonnegPriceSet (Fin n)) d (bundleSizeFactor n) :=
    (isAggregateMonotoneAlongOn_bundleSizeFactor_iff (nonnegPriceSet (Fin n)) d).mpr hP2
  have hbdd_sf := bddAbove_singleFactor_of_bddAbove_nonneg
    (fun i ↦ (bundleSizeFactor_pos n i).le) hbdd
  have h1 := optNonPersonalizedProfit_le_optPersonalizedProfit
    (d := fun _ : Unit ↦ d) (θ := fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (fun _ ↦ ⟨segmentProfit (fun _ : Unit ↦ d) () pBar,
      fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hmax hp⟩)
  have h2 := optPersonalizedProfit_le_singleFactorBound_of_substitutes
    (d := fun _ : Unit ↦ d) (θ := fun _ : Unit ↦ (1 : ℝ)) (pBar := fun _ : Unit ↦ pBar)
    (bundleSizeFactor_pos n) (fun _ ↦ zero_le_one) (fun _ i p hp ↦ hd i p hp)
    (fun _ i ↦ hpBar_pos i) (fun _ ↦ hmax) (fun _ ↦ hP1) (fun _ ↦ hP2') hbdd_sf
  exact h1.trans h2

/-- **Corollary 4 (`PPV9.tex`, lines 338–342)**: for multi-segment bundle-size demand `d j i p`
(`j : M`, `i : Fin n`) with segment weights `θ j ≥ 0` and optimal personalized prices
`pBar j i > 0`, if `d j` satisfies weak substitutes `P1` (`d j i p` weakly increasing in `p k` for
`k ≠ i`) and total-units monotonicity `P2` (`totalUnitsDemanded (d j)` weakly decreasing in each
`p k`), then `R̄ ≤ β * R^f ≤ β * R^*`. -/
theorem corollary4_nonlinearPricing_vs_linearPricing {n : ℕ} [NeZero n] {M : Type*}
    [Fintype M] [Nonempty M]
    {d : M → Fin n → (Fin n → ℝ) → ℝ} {θ : M → ℝ} {pBar : M → Fin n → ℝ}
    (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j i p, p ∈ nonnegPriceSet (Fin n) → 0 ≤ d j i p)
    (hpBar_pos : ∀ j i, 0 < pBar j i)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet (Fin n)) (pBar j))
    (hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet (Fin n)) (d j))
    (hP2 : ∀ j (k : Fin n) (p : Fin n → ℝ) (_ : p ∈ nonnegPriceSet (Fin n)) (t : ℝ) (_ : p k ≤ t)
      (_ : Function.update p k t ∈ nonnegPriceSet (Fin n)),
      totalUnitsDemanded (d j) (Function.update p k t) ≤ totalUnitsDemanded (d j) p)
    (hbdd : BddAbove (aggregateProfit d θ '' nonnegPriceSet (Fin n))) :
    optPersonalizedProfit d θ ≤
      singleFactorBoundFactor pBar (bundleSizeFactor n) *
        singleFactorProfit d θ (bundleSizeFactor n) ∧
    singleFactorBoundFactor pBar (bundleSizeFactor n) *
      singleFactorProfit d θ (bundleSizeFactor n) ≤
      singleFactorBoundFactor pBar (bundleSizeFactor n) *
        optNonPersonalizedProfit d θ := by
  have hP2' : ∀ j, IsAggregateMonotoneAlongOn (nonnegPriceSet (Fin n)) (d j) (bundleSizeFactor n) :=
    fun j ↦ (isAggregateMonotoneAlongOn_bundleSizeFactor_iff (nonnegPriceSet (Fin n)) (d j)).mpr
      (hP2 j)
  have hbdd_sf := bddAbove_singleFactor_of_bddAbove_nonneg
    (fun i ↦ (bundleSizeFactor_pos n i).le) hbdd
  have hfirst := optPersonalizedProfit_le_singleFactorBound_of_substitutes
    (bundleSizeFactor_pos n) hθ hd hpBar_pos hmax hP1 hP2' hbdd_sf
  have hβ_nonneg : 0 ≤ singleFactorBoundFactor pBar (bundleSizeFactor n) :=
    zero_le_one.trans (one_le_singleFactorBoundFactor hpBar_pos (bundleSizeFactor_pos n))
  have hsecond : singleFactorProfit d θ (bundleSizeFactor n) ≤ optNonPersonalizedProfit d θ :=
    singleFactorProfit_le_optNonPersonalizedProfit (fun i ↦ (bundleSizeFactor_pos n i).le) hbdd
  exact ⟨hfirst, mul_le_mul_of_nonneg_left hsecond hβ_nonneg⟩

/-- Counterexample to the literal cross-price sign in Corollary 4 (`PPV9.tex`, line 339): for
`n = 2` and `d 0 p = max (9 - 2 p_0 - p_1) 0`, `d 1 p = max (6 - p_0 - 2 p_1) 0`, `d_i(p)` is
nonnegative and weakly *decreasing* in `p_k` (`k ≠ i`), total units `d_0(p) + 2 d_1(p)` are weakly
decreasing in both prices, and `pBar = (2, 1/2) > 0` maximizes segment profit on `[0, ∞)²`, yet
`A1` fails at `q = 2` (`G(2) = 9/2 > 1 = H(2)`). -/
theorem exists_corollary4_decreasing_typo_violates_A1 :
    let d : Unit → Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ i p ↦
      if i = 0 then max (9 - 2 * p 0 - p 1) 0 else max (6 - p 0 - 2 * p 1) 0
    let θ : Unit → ℝ := fun _ ↦ 1
    let pBar : Unit → Fin 2 → ℝ := fun _ ↦ ![2, 1 / 2]
    (∀ j i p, 0 ≤ d j i p) ∧
    (∀ j (i k : Fin 2), k ≠ i → ∀ (p : Fin 2 → ℝ) (t : ℝ), p k ≤ t →
      d j i (Function.update p k t) ≤ d j i p) ∧
    (∀ j (k : Fin 2) (p : Fin 2 → ℝ) (t : ℝ), p k ≤ t →
      totalUnitsDemanded (d j) (Function.update p k t) ≤ totalUnitsDemanded (d j) p) ∧
    (∀ j i, 0 < pBar j i) ∧
    (∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet (Fin 2)) (pBar j)) ∧
    factorDemand d θ (bundleSizeFactor 2) 2 <
      filteredDemand d pBar θ (bundleSizeFactor 2) 2 := by
  intro d θ pBar
  have hnonneg : ∀ j i p, 0 ≤ d j i p := by
    intro _ i p
    fin_cases i <;> dsimp [d] <;> exact le_max_right _ _
  have hdec_other : ∀ j (i k : Fin 2), k ≠ i → ∀ (p : Fin 2 → ℝ) (t : ℝ), p k ≤ t →
      d j i (Function.update p k t) ≤ d j i p := by
    intro _ i k hki p t hpt
    fin_cases i <;> fin_cases k
    · exact absurd rfl hki
    · dsimp [d] at hpt ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact max_le_max_right 0 (by linarith)
    · dsimp [d] at hpt ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact max_le_max_right 0 (by linarith)
    · exact absurd rfl hki
  have hP2 : ∀ j (k : Fin 2) (p : Fin 2 → ℝ) (t : ℝ), p k ≤ t →
      totalUnitsDemanded (d j) (Function.update p k t) ≤ totalUnitsDemanded (d j) p := by
    intro _ k p t hpt
    rw [totalUnitsDemanded_def, totalUnitsDemanded_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases k
    · dsimp [d] at hpt ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Fin.isValue, CharP.cast_eq_zero, zero_add, one_mul, Nat.cast_one]
      have h0 : max (9 - 2 * t - p 1) 0 ≤ max (9 - 2 * p 0 - p 1) 0 :=
        max_le_max_right 0 (by linarith)
      have h1 : max (6 - t - 2 * p 1) 0 ≤ max (6 - p 0 - 2 * p 1) 0 :=
        max_le_max_right 0 (by linarith)
      linarith
    · dsimp [d] at hpt ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Fin.isValue, CharP.cast_eq_zero, zero_add, one_mul, Nat.cast_one]
      have h0 : max (9 - 2 * p 0 - t) 0 ≤ max (9 - 2 * p 0 - p 1) 0 :=
        max_le_max_right 0 (by linarith)
      have h1 : max (6 - p 0 - 2 * t) 0 ≤ max (6 - p 0 - 2 * p 1) 0 :=
        max_le_max_right 0 (by linarith)
      linarith
  have hpBar_pos : ∀ j i, 0 < pBar j i := by
    intro _ i
    fin_cases i <;> simp [pBar]
  have hopt_val : segmentProfit d () (pBar ()) = 21 / 2 := by
    rw [segmentProfit_def, Fin.sum_univ_two]
    dsimp [d, pBar]
    norm_num
  have hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet (Fin 2)) (pBar j) := by
    intro _ p hp
    rw [Set.mem_ofPred_eq, hopt_val, segmentProfit_def, Fin.sum_univ_two]
    have hp0 : 0 ≤ p 0 := hp 0
    have hp1 : 0 ≤ p 1 := hp 1
    dsimp [d]
    rcases le_total (9 - 2 * p 0 - p 1) 0 with h0 | h0 <;>
      rcases le_total (6 - p 0 - 2 * p 1) 0 with h1 | h1
    · rw [max_eq_right h0, max_eq_right h1]
      linarith
    · rw [max_eq_right h0, max_eq_left h1]
      nlinarith [sq_nonneg (p 1 - 3 / 2), mul_nonneg hp0 hp1]
    · rw [max_eq_left h0, max_eq_right h1]
      nlinarith [sq_nonneg (p 0 - 9 / 4), mul_nonneg hp0 hp1]
    · rw [max_eq_left h0, max_eq_left h1]
      nlinarith [sq_nonneg (p 0 - 2), sq_nonneg (p 1 - 1 / 2),
        sq_nonneg ((p 0 - 2) + (p 1 - 1 / 2))]
  have hG : filteredDemand d pBar θ (bundleSizeFactor 2) 2 = 9 / 2 := by
    rw [filteredDemand_def, Fintype.sum_unique, filteredSegmentDemand_def, Fin.sum_univ_two,
      filterIndicator_def, filterIndicator_def]
    dsimp [d, pBar, θ]
    norm_num
  have hH : factorDemand d θ (bundleSizeFactor 2) 2 = 1 := by
    rw [factorDemand_def, Fintype.sum_unique, Fin.sum_univ_two]
    dsimp [d, θ]
    norm_num
  refine ⟨hnonneg, hdec_other, hP2, hpBar_pos, hmax, ?_⟩
  linarith

/-! ### 2. M-Matrix Linear Demand Valuation Spread (Section 4.3, Line 334) -/

/-- If `w : ℕ → ℝ` satisfies `0 ≤ w 0` and discrete concavity
`w (m + 2) - w (m + 1) ≤ w (m + 1) - w m` for all `m : ℕ`, then the average slope
`w (m + 1) / (m + 1 : ℝ)` is weakly decreasing in `m`. -/
theorem antitone_div_succ_of_discreteConcave {w : ℕ → ℝ} (hw0 : 0 ≤ w 0)
    (hconc : ∀ m : ℕ, w (m + 2) - w (m + 1) ≤ w (m + 1) - w m) :
    Antitone (fun m : ℕ ↦ w (m + 1) / (m + 1 : ℝ)) := by
  have hinc_le : ∀ k m : ℕ, k ≤ m → w (m + 1) - w m ≤ w (k + 1) - w k := by
    intro k m hkm
    induction hkm with
    | refl => exact le_rfl
    | step hkm ih => exact (hconc _).trans ih
  have hstep : ∀ m : ℕ, w (m + 2) / (m + 2 : ℝ) ≤ w (m + 1) / (m + 1 : ℝ) := by
    intro m
    have hsum_le : (m : ℝ) * (w (m + 1) - w m) ≤ w m - w 0 := by
      have hsum :
          ∑ k ∈ Finset.range m, (w (m + 1) - w m) ≤
            ∑ k ∈ Finset.range m, (w (k + 1) - w k) :=
        Finset.sum_le_sum fun k hk ↦ hinc_le k m (Nat.le_of_lt (Finset.mem_range.mp hk))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun k ↦ w k) m] at hsum
      exact hsum
    have h1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have h2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    rw [div_le_div_iff₀ h2 h1]
    have hconc_m := hconc m
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    nlinarith
  exact antitone_nat_of_succ_le fun m ↦ by
    have h := hstep m
    rw [Nat.add_assoc]
    push_cast
    rw [add_assoc, one_add_one_eq_two]
    exact h

/-- **M-matrix linear demand valuation spread (`PPV9.tex`, line 334)**: for `d(p) = a - B *ᵥ p`
with `B.PosDef`, `B.IsZMatrix`, `0 ≤ B *ᵥ bundleSizeFactor n`, `v = B⁻¹ *ᵥ a > 0`, and
`pStar = (1 / 2 : ℝ) • v`, if the average per-unit valuation `v i / (i.1 + 1 : ℝ)` is weakly
decreasing in `i : Fin n`, then `q_min = v_{n-1} / (2n)`, `q_max = v_0 / 2`,
`ρ = n * v_0 / v_{n-1}`, and `β = 1 + Real.log (n * v_0 / v_{n-1})`. -/
theorem linearDemand_mMatrix_bundleSize_spread {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hZ : B.IsZMatrix) (hfB : ∀ i, 0 ≤ (B *ᵥ bundleSizeFactor n) i)
    (hv : ∀ i, 0 < (B⁻¹ *ᵥ a) i)
    (hanti : Antitone (fun i : Fin n ↦ (B⁻¹ *ᵥ a) i / (i.1 + 1 : ℝ))) :
    let d : Unit → Fin n → (Fin n → ℝ) → ℝ := fun _ i p ↦ a i - (B *ᵥ p) i
    let v : Fin n → ℝ := B⁻¹ *ᵥ a
    let pStar : Fin n → ℝ := (1 / 2 : ℝ) • v
    let pBar : Unit → Fin n → ℝ := fun _ ↦ pStar
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
    a = B *ᵥ v ∧
    IsMaxOn (segmentProfit d ()) (nonnegPriceSet (Fin n)) pStar ∧
    minPriceRatio pBar (bundleSizeFactor n) = v iLast / (2 * (n : ℝ)) ∧
    maxPriceRatio pBar (bundleSizeFactor n) = v i₀ / 2 ∧
    priceRatioSpread pBar (bundleSizeFactor n) = (n : ℝ) * v i₀ / v iLast ∧
    singleFactorBoundFactor pBar (bundleSizeFactor n) =
      1 + Real.log ((n : ℝ) * v i₀ / v iLast) ∧
    ((∀ i, 0 ≤ d () i (fun k ↦ maxPriceRatio pBar (bundleSizeFactor n) * bundleSizeFactor n k)) →
      optPersonalizedProfit d (fun _ : Unit ↦ 1) ≤
        (1 + Real.log ((n : ℝ) * v i₀ / v iLast)) *
          singleFactorProfit d (fun _ : Unit ↦ 1) (bundleSizeFactor n)) := by
  intro d v pStar pBar i₀ iLast
  have ha_eq : a = B *ᵥ v := by
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
  have hSymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hsymm_dot : ∀ x y : Fin n → ℝ, x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hquad : ∀ p : Fin n → ℝ,
      segmentProfit d () p =
        (1 / 4) * (v ⬝ᵥ (B *ᵥ v)) - (p - pStar) ⬝ᵥ (B *ᵥ (p - pStar)) := by
    intro p
    rw [segmentProfit_def]
    change p ⬝ᵥ (a - B *ᵥ p) = _
    dsimp [pStar]
    rw [ha_eq, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_sub]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hsymm_dot v p]
    ring
  have hmax : IsMaxOn (segmentProfit d ()) (nonnegPriceSet (Fin n)) pStar := by
    intro p _
    rw [Set.mem_ofPred_eq, hquad p, hquad pStar]
    have hnn : 0 ≤ (p - pStar) ⬝ᵥ (B *ᵥ (p - pStar)) :=
      hB.posSemidef.dotProduct_mulVec_nonneg (p - pStar)
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, sub_zero]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hlast_cast : (iLast.1 + 1 : ℝ) = (n : ℝ) := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    exact_mod_cast hsub
  have hzero_cast : (i₀.1 + 1 : ℝ) = 1 := by
    simp [i₀]
  have hratio_eq : ∀ i : Fin n,
      pBar () i / bundleSizeFactor n i = (1 / 2) * (v i / (i.1 + 1 : ℝ)) := by
    intro i
    dsimp [pBar, pStar, v]
    ring
  have hmin : minPriceRatio pBar (bundleSizeFactor n) = v iLast / (2 * (n : ℝ)) := by
    refine le_antisymm ?_ ?_
    · calc minPriceRatio pBar (bundleSizeFactor n)
          ≤ pBar () iLast / bundleSizeFactor n iLast := minPriceRatio_le _ _ () iLast
        _ = (1 / 2) * (v iLast / (iLast.1 + 1 : ℝ)) := hratio_eq iLast
        _ = v iLast / (2 * (n : ℝ)) := by rw [hlast_cast]; ring
    · refine (Finset.le_inf'_iff
        (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
      have hi_le : ji.2 ≤ iLast := Fin.le_def.mpr (Nat.le_sub_one_of_lt ji.2.isLt)
      have hanti_i := hanti hi_le
      rw [hratio_eq ji.2]
      have hlast_eq : (1 / 2 : ℝ) * (v iLast / (iLast.1 + 1 : ℝ)) = v iLast / (2 * (n : ℝ)) := by
        rw [hlast_cast]; ring
      linarith
  have hmax_ratio : maxPriceRatio pBar (bundleSizeFactor n) = v i₀ / 2 := by
    refine le_antisymm ?_ ?_
    · refine (Finset.sup'_le_iff
        (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
      have h0_le : i₀ ≤ ji.2 := Fin.le_def.mpr (Nat.zero_le _)
      have hanti_i := hanti h0_le
      rw [hratio_eq ji.2]
      have hzero_eq : (1 / 2 : ℝ) * (v i₀ / (i₀.1 + 1 : ℝ)) = v i₀ / 2 := by
        rw [hzero_cast]; ring
      linarith
    · calc v i₀ / 2
          = (1 / 2) * (v i₀ / (i₀.1 + 1 : ℝ)) := by rw [hzero_cast]; ring
        _ = pBar () i₀ / bundleSizeFactor n i₀ := (hratio_eq i₀).symm
        _ ≤ maxPriceRatio pBar (bundleSizeFactor n) := le_maxPriceRatio _ _ () i₀
  have hspread : priceRatioSpread pBar (bundleSizeFactor n) = (n : ℝ) * v i₀ / v iLast := by
    rw [priceRatioSpread_def, hmax_ratio, hmin]
    have hvLast_ne : v iLast ≠ 0 := (hv iLast).ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hvLast_ne, hn_ne]
  have hbeta : singleFactorBoundFactor pBar (bundleSizeFactor n) =
      1 + Real.log ((n : ℝ) * v i₀ / v iLast) := by
    rw [singleFactorBoundFactor_def, hspread]
  refine ⟨ha_eq, hmax, hmin, hmax_ratio, hspread, hbeta, fun hqmax_nn ↦ ?_⟩
  set qmin := minPriceRatio pBar (bundleSizeFactor n)
  set qmax := maxPriceRatio pBar (bundleSizeFactor n)
  set Rf := singleFactorProfit d (fun _ : Unit ↦ 1) (bundleSizeFactor n)
  have hpBar_pos : ∀ j i, 0 < pBar j i := fun _ i ↦ mul_pos (by norm_num) (hv i)
  have hpBar_nn : ∀ j, pBar j ∈ nonnegPriceSet (Fin n) := fun j i ↦ (hpBar_pos j i).le
  have hP1_mono : ∀ {u v : Fin n → ℝ} (huv : ∀ r, u r ≤ v r) {i : Fin n} (hi : u i = v i),
      d () i u ≤ d () i v := by
    intro u v huv i hi
    dsimp [d]
    have hsub : (B *ᵥ v) i - (B *ᵥ u) i ≤ 0 := by
      have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
      rw [hv_eq, Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonpos fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (Matrix.isZMatrix_iff.mp hZ (Ne.symm hri))
          (sub_nonneg.mpr (huv r))
    linarith
  have hP2_anti : ∀ {u v : Fin n → ℝ} (huv : ∀ r, u r ≤ v r),
      ∑ i : Fin n, bundleSizeFactor n i * d () i v ≤
        ∑ i : Fin n, bundleSizeFactor n i * d () i u := by
    intro u v huv
    have hv_eq : v = u + (v - u) := (add_sub_cancel u v).symm
    have hdiff :
        (∑ i : Fin n, bundleSizeFactor n i * d () i v) -
          (∑ i : Fin n, bundleSizeFactor n i * d () i u) =
          -(bundleSizeFactor n ⬝ᵥ (B *ᵥ (v - u))) := by
      rw [← Finset.sum_sub_distrib]
      simp only [dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d]
      conv_lhs => rw [hv_eq]
      rw [Matrix.mulVec_add, Pi.add_apply]
      ring
    have hsym : bundleSizeFactor n ⬝ᵥ (B *ᵥ (v - u)) = (B *ᵥ bundleSizeFactor n) ⬝ᵥ (v - u) := by
      rw [hsymm_dot, dotProduct_comm]
    have hnn : 0 ≤ (B *ᵥ bundleSizeFactor n) ⬝ᵥ (v - u) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hfB r) (sub_nonneg.mpr (huv r))
    linarith
  have hA1_on : ∀ {q : ℝ}, 0 ≤ q → q ≤ qmax →
      filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q ≤
        factorDemand d (fun _ : Unit ↦ 1) (bundleSizeFactor n) q := by
    intro q hq0 hqle
    rw [filteredDemand_def, factorDemand_def, Fintype.sum_unique, Fintype.sum_unique,
      one_mul, one_mul, filteredSegmentDemand_def]
    let qf : Fin n → ℝ := fun i ↦ q * bundleSizeFactor n i
    let w : Fin n → ℝ := fun i ↦ max (pBar () i) (qf i)
    have hqf_nn : ∀ i, 0 ≤ d () i qf := by
      intro i
      dsimp only [d, qf]
      have hscale : ∀ c : ℝ, (B *ᵥ fun k ↦ c * bundleSizeFactor n k) i =
          c * (B *ᵥ bundleSizeFactor n) i := fun c ↦ by
        change (B *ᵥ (c • bundleSizeFactor n)) i = _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hqmax_i := hqmax_nn i
      dsimp only [d] at hqmax_i
      rw [hscale q]
      rw [hscale qmax] at hqmax_i
      have hmul : q * (B *ᵥ bundleSizeFactor n) i ≤ qmax * (B *ᵥ bundleSizeFactor n) i :=
        mul_le_mul_of_nonneg_right hqle (hfB i)
      linarith
    have hP2_w := hP2_anti (fun r ↦ le_max_right (pBar () r) (qf r))
    have hcomp :
        ∑ i : Fin n, bundleSizeFactor n i * d () i qf *
          (1 - filterIndicator pBar (bundleSizeFactor n) () i q) ≤
        ∑ i : Fin n, bundleSizeFactor n i * d () i w *
          (1 - filterIndicator pBar (bundleSizeFactor n) () i q) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [filterIndicator_def]
      split_ifs with hqi
      · simp
      · rw [sub_zero, mul_one, mul_one]
        have hlt : pBar () i < qf i :=
          (div_lt_iff₀ (bundleSizeFactor_pos n i)).mp (not_le.mp hqi)
        exact mul_le_mul_of_nonneg_left
          (hP1_mono (fun r ↦ le_max_right _ _) (max_eq_right hlt.le).symm)
          (bundleSizeFactor_pos n i).le
    have hmid :
        ∑ i : Fin n, bundleSizeFactor n i * d () i w *
          filterIndicator pBar (bundleSizeFactor n) () i q ≤
        ∑ i : Fin n, bundleSizeFactor n i * d () i qf *
          filterIndicator pBar (bundleSizeFactor n) () i q := by
      have h1 :
          (∑ i : Fin n, bundleSizeFactor n i * d () i w *
            filterIndicator pBar (bundleSizeFactor n) () i q) +
          (∑ i : Fin n, bundleSizeFactor n i * d () i w *
            (1 - filterIndicator pBar (bundleSizeFactor n) () i q)) =
          ∑ i : Fin n, bundleSizeFactor n i * d () i w := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          (∑ i : Fin n, bundleSizeFactor n i * d () i qf *
            filterIndicator pBar (bundleSizeFactor n) () i q) +
          (∑ i : Fin n, bundleSizeFactor n i * d () i qf *
            (1 - filterIndicator pBar (bundleSizeFactor n) () i q)) =
          ∑ i : Fin n, bundleSizeFactor n i * d () i qf := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hpBar_to_w :
        ∑ i : Fin n, bundleSizeFactor n i * d () i (pBar ()) *
          filterIndicator pBar (bundleSizeFactor n) () i q ≤
        ∑ i : Fin n, bundleSizeFactor n i * d () i w *
          filterIndicator pBar (bundleSizeFactor n) () i q := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [filterIndicator_def]
      split_ifs with hqi
      · rw [mul_one, mul_one]
        have hle : qf i ≤ pBar () i := (le_div_iff₀ (bundleSizeFactor_pos n i)).mp hqi
        exact mul_le_mul_of_nonneg_left
          (hP1_mono (fun r ↦ le_max_left _ _) (max_eq_left hle).symm)
          (bundleSizeFactor_pos n i).le
      · simp
    refine (hpBar_to_w.trans hmid).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hd_nn : 0 ≤ bundleSizeFactor n i * d () i qf :=
      mul_nonneg (bundleSizeFactor_pos n i).le (hqf_nn i)
    rw [filterIndicator_def]
    split_ifs
    · rw [mul_one]
    · simpa only [mul_zero] using hd_nn
  have hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d (fun _ : Unit ↦ 1)
      (fun i ↦ q * bundleSizeFactor n i)) '' Set.Ioi 0) := by
    refine ⟨(1 / 4) * (v ⬝ᵥ (B *ᵥ v)), ?_⟩
    rintro _ ⟨q, _, rfl⟩
    dsimp only
    rw [aggregateProfit_def, Fintype.sum_unique, one_mul, hquad]
    have hnn : 0 ≤ ((fun i ↦ q * bundleSizeFactor n i) - pStar) ⬝ᵥ
        (B *ᵥ ((fun i ↦ q * bundleSizeFactor n i) - pStar)) :=
      hB.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  have hqmin_pos : 0 < qmin := minPriceRatio_pos hpBar_pos (bundleSizeFactor_pos n)
  have hqminmax : qmin ≤ qmax := minPriceRatio_le_maxPriceRatio pBar (bundleSizeFactor n)
  have hqmax_pos : 0 < qmax := hqmin_pos.trans_le hqminmax
  rw [← hbeta, singleFactorBoundFactor_def, priceRatioSpread_def]
  rw [optPersonalizedProfit_eq_qmin_mul_add_integral (fun _ : Unit ↦ 1)
    (bundleSizeFactor_pos n) hpBar_nn (fun _ ↦ hmax)]
  have hterm1 : qmin * filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) qmin ≤ Rf := by
    calc qmin * filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) qmin
        ≤ qmin * factorDemand d (fun _ : Unit ↦ 1) (bundleSizeFactor n) qmin :=
          mul_le_mul_of_nonneg_left (hA1_on hqmin_pos.le hqminmax) hqmin_pos.le
      _ = aggregateProfit d (fun _ : Unit ↦ 1) (fun i ↦ qmin * bundleSizeFactor n i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d _ _ qmin).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hqmin_pos
  have hint_G : IntervalIntegrable
      (filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n))
      MeasureTheory.volume qmin qmax := by
    have hstep_int : ∀ c : ℝ, IntervalIntegrable
        (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume qmin qmax := by
      intro c
      rcases le_total qmax c with hbc | hcb
      · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
        rw [Set.uIoc_of_le hqminmax] at hq
        split_ifs with hqc
        · rfl
        · exact absurd (hq.2.trans hbc) hqc
      · rcases le_total c qmin with hca | hac
        · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
          rw [Set.uIoc_of_le hqminmax] at hq
          split_ifs with hqc
          · exact absurd (hqc.trans hca) (not_le.mpr hq.1)
          · rfl
        · have h1 : IntervalIntegrable
              (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume qmin c := by
            refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
            rw [Set.uIoc_of_le hac] at hq
            split_ifs with hqc
            · rfl
            · exact absurd hq.2 hqc
          have h2 : IntervalIntegrable
              (fun q : ℝ ↦ if q ≤ c then (1 : ℝ) else 0) MeasureTheory.volume c qmax := by
            refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun q hq ↦ ?_
            rw [Set.uIoc_of_le hcb] at hq
            split_ifs with hqc
            · exact absurd hqc (not_le.mpr hq.1)
            · rfl
          exact h1.trans h2
    convert IntervalIntegrable.sum (Finset.univ : Finset Unit) fun j _ ↦
      (IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (hstep_int (pBar j i / bundleSizeFactor n i)).const_mul
          (bundleSizeFactor n i * d j i (pBar j))).const_mul (1 : ℝ)
    ext q
    simp [filteredDemand_def, filteredSegmentDemand_def, filterIndicator_def]
  have hzero_notMem : (0 : ℝ) ∉ Set.uIcc qmin qmax := by
    rw [Set.uIcc_of_le hqminmax]
    exact fun h ↦ not_lt.mpr h.1 hqmin_pos
  have hint_inv : IntervalIntegrable (fun q : ℝ ↦ Rf / q)
      MeasureTheory.volume qmin qmax :=
    (continuousOn_const.div continuousOn_id
      fun q hq hq0 ↦ hzero_notMem (hq0 ▸ hq)).intervalIntegrable
  have hmono : ∀ q ∈ Set.Icc qmin qmax,
      filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q ≤ Rf / q := by
    intro q hq
    have hq_pos : 0 < q := hqmin_pos.trans_le hq.1
    rw [le_div_iff₀ hq_pos]
    calc filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q * q
        = q * filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q := mul_comm _ _
      _ ≤ q * factorDemand d (fun _ : Unit ↦ 1) (bundleSizeFactor n) q :=
          mul_le_mul_of_nonneg_left (hA1_on hq_pos.le hq.2) hq_pos.le
      _ = aggregateProfit d (fun _ : Unit ↦ 1) (fun i ↦ q * bundleSizeFactor n i) :=
          (aggregateProfit_smul_eq_mul_factorDemand d _ _ q).symm
      _ ≤ Rf := aggregateProfit_smul_le_singleFactorProfit hbdd hq_pos
  have hint_le :
      (∫ q in qmin..qmax, filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q) ≤
        Rf * Real.log (qmax / qmin) := by
    have hpos_uIcc : ∀ x ∈ Set.uIcc qmin qmax, 0 < x := fun x hx ↦ by
      rw [Set.uIcc_of_le hqminmax] at hx
      exact hqmin_pos.trans_le hx.1
    have hlog_int : (∫ x in qmin..qmax, x⁻¹) = Real.log (qmax / qmin) := by
      have hderiv : ∀ x ∈ Set.uIcc qmin qmax, HasDerivAt Real.log x⁻¹ x :=
        fun x hx ↦ Real.hasDerivAt_log (hpos_uIcc x hx).ne'
      have hint_x : IntervalIntegrable (fun x : ℝ ↦ x⁻¹)
          MeasureTheory.volume qmin qmax :=
        (continuousOn_inv₀.mono fun x hx h0 ↦
          (hpos_uIcc x hx).ne' (Set.mem_singleton_iff.mp h0)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_x,
        Real.log_div hqmax_pos.ne' hqmin_pos.ne']
    calc (∫ q in qmin..qmax, filteredDemand d pBar (fun _ : Unit ↦ 1) (bundleSizeFactor n) q)
        ≤ ∫ q in qmin..qmax, Rf / q :=
          intervalIntegral.integral_mono_on hqminmax hint_G hint_inv hmono
      _ = Rf * ∫ q in qmin..qmax, q⁻¹ := by
          simp_rw [div_eq_mul_inv]
          exact intervalIntegral.integral_const_mul Rf _
      _ = Rf * Real.log (qmax / qmin) := by rw [hlog_int]
  linarith

/-- Concrete `n = 2` counterexample showing that if `v` is increasing and concave on `{1, 2}`
without `v(0) ≥ 0` (here `v(1) = 1, v(2) = 3`, e.g. `v(x) = 2x - 1` with `v(0) = -1 < 0`), then
`v(1)/1 = 1 < 3/2 = v(2)/2`, so `q_min = v(1)/2 = 1/2` rather than `v(2)/4 = 3/4`. -/
theorem exists_increasing_concave_without_zero_anchor_spread_counterexample :
    let v : Fin 2 → ℝ := ![1, 3]
    let pBar : Unit → Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ) • v
    v 0 < v 1 ∧
    v 0 / 1 < v 1 / 2 ∧
    minPriceRatio pBar (bundleSizeFactor 2) = 1 / 2 ∧
    maxPriceRatio pBar (bundleSizeFactor 2) = 3 / 4 ∧
    priceRatioSpread pBar (bundleSizeFactor 2) = 3 / 2 := by
  intro v pBar
  have hv01 : v 0 < v 1 := by simp [v]
  have hdiv : v 0 / 1 < v 1 / 2 := by norm_num [v]
  have hr0 : pBar () 0 / bundleSizeFactor 2 0 = 1 / 2 := by
    rw [bundleSizeFactor_def]
    norm_num [pBar, v]
  have hr1 : pBar () 1 / bundleSizeFactor 2 1 = 3 / 4 := by
    rw [bundleSizeFactor_def]
    norm_num [pBar, v]
  have hmin : minPriceRatio pBar (bundleSizeFactor 2) = 1 / 2 := by
    refine le_antisymm (hr0 ▸ minPriceRatio_le pBar (bundleSizeFactor 2) () 0) ?_
    refine (Finset.le_inf'_iff
      (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
    rcases ji with ⟨⟨⟩, i⟩
    fin_cases i <;> norm_num [pBar, v]
  have hmax : maxPriceRatio pBar (bundleSizeFactor 2) = 3 / 4 := by
    refine le_antisymm ?_ (hr1 ▸ le_maxPriceRatio pBar (bundleSizeFactor 2) () 1)
    refine (Finset.sup'_le_iff
      (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
    rcases ji with ⟨⟨⟩, i⟩
    fin_cases i <;> norm_num [pBar, v]
  have hspread : priceRatioSpread pBar (bundleSizeFactor 2) = 3 / 2 := by
    rw [priceRatioSpread_def, hmax, hmin]
    norm_num
  exact ⟨hv01, hdiv, hmin, hmax, hspread⟩

/-! ### 3. Bundle-Size Pricing as an Approximation to Mixed Bundling (Section 4.4) -/

/-- The `2 ^ |N| - 1` non-trivial (nonempty) subsets of a product set `N`. -/
abbrev NonemptyBundle (N : Type*) :=
  { S : Finset N // S.Nonempty }

/-- Nonemptiness of `NonemptyBundle N` whenever `N` is nonempty. -/
instance instNonemptyNonemptyBundle {N : Type*} [Nonempty N] : Nonempty (NonemptyBundle N) := by
  obtain ⟨x₀⟩ := ‹Nonempty N›
  exact ⟨⟨{x₀}, Finset.singleton_nonempty x₀⟩⟩

/-- Cardinality of `NonemptyBundle N` is `2 ^ Fintype.card N - 1`. -/
theorem card_nonemptyBundle (N : Type*) [Fintype N] :
    Fintype.card (NonemptyBundle N) = 2 ^ Fintype.card N - 1 := by
  have hcompl := Fintype.card_subtype_compl (fun S : Finset N ↦ S.Nonempty)
  have hle : Fintype.card { S : Finset N // S.Nonempty } ≤ Fintype.card (Finset N) :=
    Fintype.card_subtype_le _
  have hempty : Fintype.card { S : Finset N // ¬ S.Nonempty } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨∅, Finset.not_nonempty_empty⟩, fun ⟨S, hS⟩ ↦ ?_⟩
    exact Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hS)
  rw [hempty] at hcompl
  rw [Fintype.card_finset] at hcompl hle
  change Fintype.card { S : Finset N // S.Nonempty } = 2 ^ Fintype.card N - 1
  omega

/-- Uniform pricing factor `f(S) = |S|` (`eᵀ x`) on non-trivial bundles `S`. -/
@[expose] def uniformBundleFactor {N : Type*} (S : NonemptyBundle N) : ℝ :=
  (S.1.card : ℝ)

/-- Definitional formula for `uniformBundleFactor`. -/
theorem uniformBundleFactor_def {N : Type*} (S : NonemptyBundle N) :
    uniformBundleFactor S = (S.1.card : ℝ) :=
  rfl

/-- Evaluation of `uniformBundleFactor`. -/
@[simp, grind =]
theorem uniformBundleFactor_apply {N : Type*} (S : NonemptyBundle N) :
    uniformBundleFactor S = (S.1.card : ℝ) :=
  rfl

/-- Positivity of `uniformBundleFactor S` on every non-trivial bundle `S`. -/
theorem uniformBundleFactor_pos {N : Type*} (S : NonemptyBundle N) :
    0 < uniformBundleFactor S := by
  rw [uniformBundleFactor_def]
  exact Nat.cast_pos.mpr S.2.card_pos

/-- Component pricing factor `f(S) = ∑ i ∈ S, c i` (`cᵀ x`) for component prices `c : N → ℝ`. -/
@[expose] def componentBundleFactor {N : Type*} (c : N → ℝ) (S : NonemptyBundle N) : ℝ :=
  ∑ i ∈ S.1, c i

/-- Definitional formula for `componentBundleFactor`. -/
theorem componentBundleFactor_def {N : Type*} (c : N → ℝ) (S : NonemptyBundle N) :
    componentBundleFactor c S = ∑ i ∈ S.1, c i :=
  rfl

/-- Evaluation of `componentBundleFactor`. -/
@[simp, grind =]
theorem componentBundleFactor_apply {N : Type*} (c : N → ℝ) (S : NonemptyBundle N) :
    componentBundleFactor c S = ∑ i ∈ S.1, c i :=
  rfl

/-- Positivity of `componentBundleFactor c S` when `c > 0`. -/
theorem componentBundleFactor_pos {N : Type*} {c : N → ℝ} (hc : ∀ i, 0 < c i)
    (S : NonemptyBundle N) :
    0 < componentBundleFactor c S := by
  rw [componentBundleFactor_def]
  exact Finset.sum_pos (fun i _ ↦ hc i) S.2

/-- Bundle-size pricing factor `f(S) = g(|S|)` (`g(eᵀ x)`) on non-trivial bundles `S`. -/
@[expose] def bundleSizePricingFactor {N : Type*} (g : ℕ → ℝ) (S : NonemptyBundle N) : ℝ :=
  g S.1.card

/-- Definitional formula for `bundleSizePricingFactor`. -/
theorem bundleSizePricingFactor_def {N : Type*} (g : ℕ → ℝ) (S : NonemptyBundle N) :
    bundleSizePricingFactor g S = g S.1.card :=
  rfl

/-- Evaluation of `bundleSizePricingFactor`. -/
@[simp, grind =]
theorem bundleSizePricingFactor_apply {N : Type*} (g : ℕ → ℝ) (S : NonemptyBundle N) :
    bundleSizePricingFactor g S = g S.1.card :=
  rfl

/-- Positivity of `bundleSizePricingFactor g S` when `g k > 0` for all `k > 0`. -/
theorem bundleSizePricingFactor_pos {N : Type*} {g : ℕ → ℝ} (hg : ∀ k : ℕ, 0 < k → 0 < g k)
    (S : NonemptyBundle N) :
    0 < bundleSizePricingFactor g S := by
  rw [bundleSizePricingFactor_def]
  exact hg S.1.card S.2.card_pos

/-- Uniform bundle pricing `f(S) = |S|` is the special case `g(k) = k` of bundle-size pricing. -/
theorem bundleSizePricingFactor_natCast_eq_uniformBundleFactor (N : Type*) :
    bundleSizePricingFactor (N := N) (fun k : ℕ ↦ (k : ℝ)) = uniformBundleFactor :=
  rfl

/-- Single-segment mixed-bundling profit `∑ S : NonemptyBundle N, p S * d S p`. -/
@[expose] def mixedBundleProfit {N : Type*} [Fintype N]
    (d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ) (p : NonemptyBundle N → ℝ) : ℝ :=
  ∑ S : NonemptyBundle N, p S * d S p

/-- Definitional formula for `mixedBundleProfit`. -/
theorem mixedBundleProfit_def {N : Type*} [Fintype N]
    (d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ) (p : NonemptyBundle N → ℝ) :
    mixedBundleProfit d p = ∑ S : NonemptyBundle N, p S * d S p :=
  rfl

/-- Optimal single-segment mixed-bundling profit `R^* = sup_{p ≥ 0} ∑ S, p(S) d_S(p)`. -/
@[expose] noncomputable def optMixedBundleProfit {N : Type*} [Fintype N]
    (d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ) : ℝ :=
  sSup (mixedBundleProfit d '' nonnegPriceSet (NonemptyBundle N))

/-- Definitional formula for `optMixedBundleProfit`. -/
theorem optMixedBundleProfit_def {N : Type*} [Fintype N]
    (d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ) :
    optMixedBundleProfit d = sSup (mixedBundleProfit d '' nonnegPriceSet (NonemptyBundle N)) :=
  rfl

/-- Identification of `optMixedBundleProfit d` with single-segment `optPersonalizedProfit`. -/
theorem optMixedBundleProfit_eq_optPersonalizedProfit_unit {N : Type*} [Fintype N]
    (d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ) :
    optMixedBundleProfit d =
      optPersonalizedProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) := by
  rw [optMixedBundleProfit_def, optPersonalizedProfit_def, Fintype.sum_unique, one_mul,
    optPersonalizedSegmentProfit_def]
  congr 1

/-- **Single-segment mixed-bundling performance guarantee under `A0` and `A1` (`PPV9.tex`,
line 360)**: if `pStar > 0` maximizes `mixedBundleProfit d` on `nonnegPriceSet (NonemptyBundle N)`
and `A1` holds along positive factor `f`, then `R^* ≤ β * R^f`. -/
theorem mixedBundling_singleSegment_bound_of_A1 {N : Type*} [Fintype N]
    [Nonempty N]
    {d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ}
    {pStar f : NonemptyBundle N → ℝ}
    (hf : ∀ S, 0 < f S)
    (hpStar_pos : ∀ S, 0 < pStar S)
    (hmax : IsMaxOn (mixedBundleProfit d) (nonnegPriceSet (NonemptyBundle N)) pStar)
    (hA1 : ∀ q : ℝ, 0 ≤ q →
      filteredDemand (fun _ : Unit ↦ d) (fun _ : Unit ↦ pStar) (fun _ : Unit ↦ (1 : ℝ)) f q ≤
        factorDemand (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) f q)
    (hbdd : BddAbove ((fun q : ℝ ↦
      aggregateProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) (fun S ↦ q * f S)) ''
        Set.Ioi 0)) :
    optMixedBundleProfit d ≤
      singleFactorBoundFactor (fun _ : Unit ↦ pStar) f *
        singleFactorProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) f := by
  rw [optMixedBundleProfit_eq_optPersonalizedProfit_unit]
  exact optPersonalizedProfit_le_singleFactorBoundFactor_mul hf
    (fun _ S ↦ hpStar_pos S) (fun _ ↦ hmax) hA1 hbdd

/-- **Single-segment mixed-bundling performance guarantee under `A0`, `P1`, and `P2` (`PPV9.tex`,
line 360)**: if `pStar > 0` maximizes `mixedBundleProfit d` and `d` satisfies weak substitutes `P1`
and `f`-weighted demand antitonicity `P2` on `nonnegPriceSet (NonemptyBundle N)`, then
`R^* ≤ β * R^f`. -/
theorem mixedBundling_singleSegment_bound_of_substitutes {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N]
    {d : NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ}
    {pStar f : NonemptyBundle N → ℝ}
    (hf : ∀ S, 0 < f S)
    (hd : ∀ S p, p ∈ nonnegPriceSet (NonemptyBundle N) → 0 ≤ d S p)
    (hpStar_pos : ∀ S, 0 < pStar S)
    (hmax : IsMaxOn (mixedBundleProfit d) (nonnegPriceSet (NonemptyBundle N)) pStar)
    (hP1 : IsWeakSubstitutesOn (nonnegPriceSet (NonemptyBundle N)) d)
    (hP2 : IsAggregateMonotoneAlongOn (nonnegPriceSet (NonemptyBundle N)) d f)
    (hbdd : BddAbove ((fun q : ℝ ↦
      aggregateProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) (fun S ↦ q * f S)) ''
        Set.Ioi 0)) :
    optMixedBundleProfit d ≤
      singleFactorBoundFactor (fun _ : Unit ↦ pStar) f *
        singleFactorProfit (fun _ : Unit ↦ d) (fun _ : Unit ↦ (1 : ℝ)) f := by
  rw [optMixedBundleProfit_eq_optPersonalizedProfit_unit]
  exact optPersonalizedProfit_le_singleFactorBound_of_substitutes hf
    (fun _ ↦ zero_le_one) (fun _ S p hp ↦ hd S p hp) (fun _ S ↦ hpStar_pos S)
    (fun _ ↦ hmax) (fun _ ↦ hP1) (fun _ ↦ hP2) hbdd

/-- **Multi-segment personalized mixed-bundling performance guarantee under `A0` and `A1`
(`PPV9.tex`, line 361)**: when multiple customer types `j : M` face personalized mixed-bundling
prices `pBar j S > 0` (`q_min` and `q_max` taken over all bundles `S` and types `j`),
`R̄ ≤ β * R^f`. -/
theorem mixedBundling_multiSegment_bound_of_A1 {N M : Type*} [Fintype N]
    [Nonempty N] [Fintype M] [Nonempty M]
    {d : M → NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → NonemptyBundle N → ℝ} {f : NonemptyBundle N → ℝ}
    (hf : ∀ S, 0 < f S)
    (hpBar_pos : ∀ j S, 0 < pBar j S)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet (NonemptyBundle N)) (pBar j))
    (hA1 : ∀ q : ℝ, 0 ≤ q → filteredDemand d pBar θ f q ≤ factorDemand d θ f q)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun S ↦ q * f S)) '' Set.Ioi 0)) :
    optPersonalizedProfit d θ ≤ singleFactorBoundFactor pBar f * singleFactorProfit d θ f :=
  optPersonalizedProfit_le_singleFactorBoundFactor_mul hf hpBar_pos hmax hA1 hbdd

/-- **Multi-segment personalized mixed-bundling performance guarantee under `A0`, `P1`, and `P2`
(`PPV9.tex`, line 361)**: `R̄ ≤ β * R^f`. -/
theorem mixedBundling_multiSegment_bound_of_substitutes {N M : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [Nonempty M]
    {d : M → NonemptyBundle N → (NonemptyBundle N → ℝ) → ℝ}
    {θ : M → ℝ} {pBar : M → NonemptyBundle N → ℝ} {f : NonemptyBundle N → ℝ}
    (hf : ∀ S, 0 < f S)
    (hθ : ∀ j, 0 ≤ θ j)
    (hd : ∀ j S p, p ∈ nonnegPriceSet (NonemptyBundle N) → 0 ≤ d j S p)
    (hpBar_pos : ∀ j S, 0 < pBar j S)
    (hmax : ∀ j, IsMaxOn (segmentProfit d j) (nonnegPriceSet (NonemptyBundle N)) (pBar j))
    (hP1 : ∀ j, IsWeakSubstitutesOn (nonnegPriceSet (NonemptyBundle N)) (d j))
    (hP2 : ∀ j, IsAggregateMonotoneAlongOn (nonnegPriceSet (NonemptyBundle N)) (d j) f)
    (hbdd : BddAbove ((fun q : ℝ ↦ aggregateProfit d θ (fun S ↦ q * f S)) '' Set.Ioi 0)) :
    optPersonalizedProfit d θ ≤ singleFactorBoundFactor pBar f * singleFactorProfit d θ f :=
  optPersonalizedProfit_le_singleFactorBound_of_substitutes hf hθ hd hpBar_pos hmax hP1 hP2 hbdd

private lemma nonemptyBundle_fin2_cases (S : NonemptyBundle (Fin 2)) :
    S = ⟨{0}, Finset.singleton_nonempty 0⟩ ∨
    S = ⟨{1}, Finset.singleton_nonempty 1⟩ ∨
    S = ⟨Finset.univ, Finset.univ_nonempty⟩ := by
  obtain ⟨T, hT⟩ := S
  have hmem : T ∈ (Finset.univ : Finset (Fin 2)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ T)
  fin_cases hmem
  · simp at hT
  · left; exact Subtype.ext rfl
  · right; left; exact Subtype.ext rfl
  · right; right; exact Subtype.ext rfl

/-- **Two-product mixed-bundling worked example (`PPV9.tex`, line 360)**: for `N = Fin 2` with
optimal mixed-bundling prices `p({0}) = 1`, `p({1}) = 2`, `p({0, 1}) = 2.5` and bundle-size factor
`f(S) = |S|` (`f({0}) = 1`, `f({1}) = 1`, `f({0, 1}) = 2`), we have `q_min = 1`, `q_max = 2`,
`ρ = 2`, and `β = 1 + Real.log 2`. -/
theorem mixedBundling_twoProduct_worked_example :
    let pEx : Unit → NonemptyBundle (Fin 2) → ℝ := fun _ S ↦
      if S.1 = {0} then 1 else if S.1 = {1} then 2 else 5 / 2
    pEx () ⟨{0}, Finset.singleton_nonempty 0⟩ = 1 ∧
    pEx () ⟨{1}, Finset.singleton_nonempty 1⟩ = 2 ∧
    pEx () ⟨Finset.univ, Finset.univ_nonempty⟩ = 5 / 2 ∧
    minPriceRatio pEx uniformBundleFactor = 1 ∧
    maxPriceRatio pEx uniformBundleFactor = 2 ∧
    priceRatioSpread pEx uniformBundleFactor = 2 ∧
    singleFactorBoundFactor pEx uniformBundleFactor = 1 + Real.log 2 := by
  intro pEx
  let b0 : NonemptyBundle (Fin 2) := ⟨{0}, Finset.singleton_nonempty 0⟩
  let b1 : NonemptyBundle (Fin 2) := ⟨{1}, Finset.singleton_nonempty 1⟩
  let b01 : NonemptyBundle (Fin 2) := ⟨Finset.univ, Finset.univ_nonempty⟩
  have hp0 : pEx () b0 = 1 := by simp [pEx, b0]
  have hp1 : pEx () b1 = 2 := by
    have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [pEx, b1, hne]
  have hp01 : pEx () b01 = 5 / 2 := by
    have hne0 : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
    have hne1 : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
    simp [pEx, b01, hne0, hne1]
  have hf0 : uniformBundleFactor b0 = 1 := by simp [b0]
  have hf1 : uniformBundleFactor b1 = 1 := by simp [b1]
  have hf01 : uniformBundleFactor b01 = 2 := by simp [b01]
  have hr0 : pEx () b0 / uniformBundleFactor b0 = 1 := by rw [hp0, hf0]; norm_num
  have hr1 : pEx () b1 / uniformBundleFactor b1 = 2 := by rw [hp1, hf1]; norm_num
  have hr01 : pEx () b01 / uniformBundleFactor b01 = 5 / 4 := by rw [hp01, hf01]; norm_num
  have hmin : minPriceRatio pEx uniformBundleFactor = 1 := by
    refine le_antisymm (hr0 ▸ minPriceRatio_le pEx uniformBundleFactor () b0) ?_
    refine (Finset.le_inf'_iff
      (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
    rcases ji with ⟨⟨⟩, S⟩
    rcases nonemptyBundle_fin2_cases S with rfl | rfl | rfl
    · linarith [hr0]
    · linarith [hr1]
    · linarith [hr01]
  have hmax : maxPriceRatio pEx uniformBundleFactor = 2 := by
    refine le_antisymm ?_ (hr1 ▸ le_maxPriceRatio pEx uniformBundleFactor () b1)
    refine (Finset.sup'_le_iff
      (Finset.univ_nonempty.product Finset.univ_nonempty) _).mpr fun ji _ ↦ ?_
    rcases ji with ⟨⟨⟩, S⟩
    rcases nonemptyBundle_fin2_cases S with rfl | rfl | rfl
    · linarith [hr0]
    · linarith [hr1]
    · linarith [hr01]
  have hspread : priceRatioSpread pEx uniformBundleFactor = 2 := by
    rw [priceRatioSpread_def, hmax, hmin]
    norm_num
  have hbeta : singleFactorBoundFactor pEx uniformBundleFactor = 1 + Real.log 2 := by
    rw [singleFactorBoundFactor_def, hspread]
  exact ⟨hp0, hp1, hp01, hmin, hmax, hspread, hbeta⟩

end NonlinearPricing

end Papers.arxiv_2102_03038

end
