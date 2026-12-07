module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Functions on Finite Sample and Product Spaces

Formalization of the foundational information-theoretic definitions and inequalities of Section 2
of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

We use the canonical finite probability distribution predicate `ProbabilityTheory.IsProbDist`
(together with its simplex characterization `Convexity.StdSimplex` and `PMF` bridge), and formalize
general random-variable pushforward marginals `rvMarginalProb`, coordinate-subset marginals
`marginalProb` on finite product spaces `∀ i : ι, X i`, joint/random-variable/subset Shannon
entropies in bits (`entropyBits`, `rvEntropyBits`, `subsetEntropyBits` with scaling constant
$c = -1 / \ln 2$), and Kullback–Leibler divergence in bits (`klDivBits`, `rvKLDivBits`), bridged
to `InformationTheory.shannonEntropyReal`, `InformationTheory.pmfShannonEntropyReal`,
`InformationTheory.subsetEntropyReal`, and `InformationTheory.discreteKLDiv`.

## Main declarations

- `Papers.«arxiv-2103.02002».infoConst`: logarithmic base-2 constant $c = -1 / \ln 2 < 0$.
- `Papers.«arxiv-2103.02002».isProbDist_measureReal`, `Papers.«arxiv-2103.02002».isProbDist_pmf`,
  `Papers.«arxiv-2103.02002».isProbDist_iff_mem_stdSimplex_range`: bridges between
  `ProbabilityTheory.IsProbDist`, finite probability measures, `PMF`, and `Convexity.StdSimplex`.
- `Papers.«arxiv-2103.02002».rvMarginalProb`, `Papers.«arxiv-2103.02002».marginalProb`:
  general random-variable pushforward marginals, coordinate-subset marginals on `∀ i : ι, X i`,
  and the coordinate-subset pushforward marginal bridge (`marginalProb_rvMarginalProb_pi`).
- `Papers.«arxiv-2103.02002».entropyBits`, `Papers.«arxiv-2103.02002».rvEntropyBits`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits`: Shannon entropy in bits, full-space sum
  representations, partition-coarsening bounds (`rvEntropyBits_id`,
  `rvEntropyBits_le_entropyBits`, `rvEntropyBits_comp_le`, `rvEntropyBits_fst_le`,
  `rvEntropyBits_snd_le`), coordinate-subset pushforward entropy
  (`subsetEntropyBits_rvMarginalProb_pi`), and polymatroid rank properties
  (`isPolymatroidRank_subsetEntropyBits`).
- `Papers.«arxiv-2103.02002».klDivBits`, `Papers.«arxiv-2103.02002».rvKLDivBits`:
  Kullback–Leibler divergence in bits, Gibbs' inequality, and equality characterizations
  (`klDivBits_eq_zero_iff`, `rvKLDivBits_eq_zero_iff`).

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 2, `\label{jointentropy multiple}` (lines 57–61): `infoConst`, `rvMarginalProb`,
  `marginalProb`, `marginalProb_rvMarginalProb_pi`, `entropyBits`, `rvEntropyBits`,
  `rvEntropyBits_eq_infoConst_sum_full`, `rvEntropyBits_id`, `rvEntropyBits_le_entropyBits`,
  `rvEntropyBits_comp_le`, `rvEntropyBits_fst_le`, `rvEntropyBits_snd_le`, `subsetEntropyBits`,
  `subsetEntropyBits_eq_infoConst_sum_full`, `rvEntropyBits_pi_eq_subsetEntropyBits`,
  `subsetEntropyBits_rvMarginalProb_pi`.
- Section 2, `\label{relative entropy}` (lines 62–65): `klDivBits`, `klDivBits_eq_sum`,
  `klDivBits_eq_discreteKLDiv_div_log_two`, `klDivBits_nonneg`, `klDivBits_eq_zero_iff`,
  `rvKLDivBits`, `rvKLDivBits_nonneg`, `rvKLDivBits_eq_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Base-2 Constant, Probability Distributions, and Marginals -/

section BaseConstantAndProbDist

variable {α : Type*}

/-- The base-2 logarithmic scaling constant $c = -1 / \ln 2 < 0$. -/
@[expose] def infoConst : ℝ := -1 / Real.log 2

/-- Definitional unfolding of `infoConst`. -/
lemma infoConst_def : infoConst = -1 / Real.log 2 := rfl

/-- The constant `infoConst` is strictly negative. -/
theorem infoConst_lt_zero : infoConst < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))

/-- The constant `infoConst` is nonzero. -/
theorem infoConst_ne_zero : infoConst ≠ 0 := infoConst_lt_zero.ne

/-- Negating `infoConst` yields `(Real.log 2)⁻¹`. -/
@[simp, grind =]
theorem neg_infoConst_eq_inv_log_two : -infoConst = (Real.log 2)⁻¹ := by
  rw [infoConst_def, neg_div, neg_neg, one_div]

/-- Singleton masses `fun x ↦ μ.real {x}` of a probability measure on a finite measurable singleton
space form a probability distribution. -/
theorem isProbDist_measureReal [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] : IsProbDist (fun x ↦ μ.real {x}) :=
  isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg,
    by rw [MeasureTheory.sum_measureReal_singleton (Finset.univ : Finset α), Finset.coe_univ,
      Measure.real, measure_univ, ENNReal.toReal_one]⟩

/-- Pointwise real values `fun x ↦ (P x).toReal` of a `PMF α` on a finite type form a probability
distribution. -/
theorem isProbDist_pmf [Fintype α] (P : PMF α) : IsProbDist (fun x ↦ (P x).toReal) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, P.sum_toReal_eq_one⟩

/-- A real-valued function `p : α → ℝ` on a finite type `α` satisfies `ProbabilityTheory.IsProbDist`
if and only if it belongs to the range of weight vectors of `Convexity.StdSimplex ℝ α`. -/
theorem isProbDist_iff_mem_stdSimplex_range [Fintype α] {p : α → ℝ} :
    IsProbDist p ↔ p ∈ Set.range (fun t : Convexity.StdSimplex ℝ α ↦ (t.weights : α → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex

end BaseConstantAndProbDist

section RandomVariableMarginals

variable {Ω α : Type*}

/-- Pushforward marginal distribution
$X_*(p)(a) = \sum_{\omega \in \Omega : X(\omega) = a} p(\omega)$ of a weight function
`p : Ω → ℝ` along a finite random variable `X : Ω → α`. -/
@[expose] def rvMarginalProb [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω : Ω with X ω = a, p ω

/-- Definitional unfolding of `rvMarginalProb`. -/
lemma rvMarginalProb_def [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) (a : α) :
    rvMarginalProb p X a = ∑ ω : Ω with X ω = a, p ω := rfl

/-- If `p` is pointwise nonnegative, then its pushforward marginal `rvMarginalProb p X` is
nonnegative. -/
theorem rvMarginalProb_nonneg [Fintype Ω] [DecidableEq α] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → α) (a : α) : 0 ≤ rvMarginalProb p X a :=
  Finset.sum_nonneg fun ω _ ↦ hp ω

/-- Summing `rvMarginalProb p X` over all values `a : α` recovers the full sum of `p`. -/
@[simp, grind =]
theorem sum_rvMarginalProb_eq_sum [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) :
    ∑ a : α, rvMarginalProb p X a = ∑ ω : Ω, p ω := by
  simp only [rvMarginalProb_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) p

/-- If `p` is a probability distribution on `Ω`, then `rvMarginalProb p X` is a probability
distribution on `α`. -/
theorem isProbDist_rvMarginalProb [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) :
    IsProbDist (rvMarginalProb p X) :=
  isProbDist_iff.mpr
    ⟨rvMarginalProb_nonneg hp.nonneg X, (sum_rvMarginalProb_eq_sum p X).trans hp.sum_eq_one⟩

end RandomVariableMarginals

section SubsetMarginals

variable {ι : Type*} {X : ι → Type*}

/-- The *marginal probability* $p_S(x_S) = \sum_{x : x|_S = x_S} p(x)$ of a real weight function
`p : (∀ i : ι, X i) → ℝ` on a coordinate subset `S : Finset ι`. -/
@[expose] def marginalProb [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) (xS : ∀ i : S, X i) : ℝ :=
  ∑ x : (∀ i : ι, X i) with S.restrict x = xS, p x

/-- Definitional unfolding of `marginalProb`. -/
lemma marginalProb_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) (xS : ∀ i : S, X i) :
    marginalProb p S xS = ∑ x : (∀ i : ι, X i) with S.restrict x = xS, p x := rfl

/-- Coordinate-subset marginalization `marginalProb p S` coincides with the pushforward marginal
`rvMarginalProb p S.restrict`. -/
theorem marginalProb_eq_rvMarginalProb [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    marginalProb p S = rvMarginalProb p S.restrict := rfl

/-- If `p` is pointwise nonnegative, then its subset marginal `marginalProb p S` is nonnegative. -/
theorem marginalProb_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Finset ι)
    (xS : ∀ i : S, X i) : 0 ≤ marginalProb p S xS :=
  Finset.sum_nonneg fun x _ ↦ hp x

/-- Summing `marginalProb p S` over all sub-tuples `xS` recovers the full sum of `p`. -/
@[simp, grind =]
theorem sum_marginalProb_eq_sum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    ∑ xS : (∀ i : S, X i), marginalProb p S xS = ∑ x : (∀ i : ι, X i), p x :=
  sum_rvMarginalProb_eq_sum p S.restrict

/-- If `p` is a probability distribution on `∀ i : ι, X i`, then `marginalProb p S` is a
probability distribution on `∀ i : S, X i`. -/
theorem isProbDist_marginalProb [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (S : Finset ι) :
    IsProbDist (marginalProb p S) :=
  isProbDist_rvMarginalProb hp S.restrict

/-- Under a nonnegative weight function `p`, every atomic weight `p x` is bounded above by any of
its coordinate marginals `marginalProb p S (S.restrict x)`. -/
theorem le_marginalProb_of_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Finset ι)
    (x : ∀ i : ι, X i) : p x ≤ marginalProb p S (S.restrict x) := by
  rw [marginalProb_def]
  exact Finset.single_le_sum (fun y _ ↦ hp y) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

/-- If `p` is nonnegative and `0 < p x`, then `marginalProb p S (S.restrict x)` is strictly
positive and at least `p x`. -/
theorem marginalProb_pos_of_pos [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : ∀ y, 0 ≤ p y) {x : ∀ i : ι, X i}
    (hpx : 0 < p x) (S : Finset ι) :
    0 < marginalProb p S (S.restrict x) ∧ p x ≤ marginalProb p S (S.restrict x) :=
  ⟨hpx.trans_le (le_marginalProb_of_nonneg hp S x), le_marginalProb_of_nonneg hp S x⟩

/-- Marginalization to the empty coordinate subset sums all weights over the full product space. -/
@[simp, grind =]
theorem marginalProb_empty [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (x₀ : ∀ i : (∅ : Finset ι), X i) :
    marginalProb p ∅ x₀ = ∑ x : (∀ i : ι, X i), p x := by
  rw [marginalProb_def, Finset.filter_true_of_mem fun x _ ↦ Subsingleton.elim _ _]

/-- Marginalization to `Finset.univ` evaluated at `Finset.univ.restrict x` equals `p x`. -/
@[simp, grind =]
theorem marginalProb_univ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) :
    marginalProb p Finset.univ (Finset.univ.restrict x) = p x := by
  rw [marginalProb_def]
  refine Finset.sum_eq_single x (fun y hy hne ↦ False.elim (hne ?_)) (fun hx ↦ ?_)
  · ext i; exact congrFun (Finset.mem_filter.mp hy).2 ⟨i, Finset.mem_univ i⟩
  · exact False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))

/-- **Transitivity of marginalization**: for any inclusion `hST : S ⊆ T`, marginalizing
`marginalProb p T` along `Finset.restrict₂ hST` yields `marginalProb p S`. -/
theorem sum_marginalProb_restrict₂ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) {S T : Finset ι} (hST : S ⊆ T)
    (xS : ∀ i : S, X i) :
    (∑ xT : (∀ i : T, X i) with Finset.restrict₂ hST xT = xS, marginalProb p T xT) =
      marginalProb p S xS := by
  simp only [marginalProb_def]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ∀ i : ι, X i ↦ S.restrict x = xS),
      T.restrict x ∈ Finset.univ.filter (fun xT : ∀ i : T, X i ↦ Finset.restrict₂ hST xT = xS) :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
  refine Finset.sum_congr rfl fun xT hxT ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hxT_eq : Finset.restrict₂ hST xT = xS := (Finset.mem_filter.mp hxT).2
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hTx ↦ ⟨by rw [← hxT_eq, ← hTx]; rfl, hTx⟩, fun h ↦ h.2⟩

/-- For any probability distribution `hp : IsProbDist p`, pushing `hp.toPMF` forward along
`S.restrict` represents `marginalProb p S`. -/
theorem toReal_map_restrict_toPMF [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (S : Finset ι)
    (xS : ∀ i : S, X i) :
    ((hp.toPMF.map S.restrict) xS).toReal = marginalProb p S xS := by
  have h1 : (hp.toPMF.map S.restrict) xS =
      ∑ x : (∀ i : ι, X i), if S.restrict x = xS then hp.toPMF x else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : S.restrict x = xS <;> [simp [h]; simp [h, Ne.symm h]]
  rw [h1, ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact hp.toPMF.apply_ne_top x; simp],
    marginalProb_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [hp.nonneg x]

/-- For a finite measure `μ` on `∀ i : ι, X i`, the subset marginal of `fun x ↦ μ.real {x}`
coincides with the singleton real measure of the pushforward `μ.map S.restrict`. -/
theorem marginalProb_measureReal [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : ι, X i)) [IsFiniteMeasure μ] (S : Finset ι) (xS : ∀ i : S, X i) :
    marginalProb (fun x ↦ μ.real {x}) S xS = (μ.map S.restrict).real {xS} := by
  have hmeas : Measurable (S.restrict : (∀ i : ι, X i) → (∀ i : S, X i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [marginalProb_def, Measure.real, Measure.map_apply hmeas (measurableSet_singleton xS)]
  have hpre : S.restrict ⁻¹' ({xS} : Set (∀ i : S, X i)) =
      ((Finset.univ.filter fun x : (∀ i : ι, X i) ↦ S.restrict x = xS :
        Finset (∀ i : ι, X i)) : Set (∀ i : ι, X i)) := by ext x; simp
  rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]; rfl

end SubsetMarginals

/-! ### Part 2: Joint, Random-Variable, and Subset Shannon Entropy in Bits -/

section JointAndRVEntropy

variable {Ω α : Type*}

/-- Discrete Shannon entropy in bits $H(p) = c \sum_{x \in \alpha} p(x) \ln p(x)$ of a weight
function `p : α → ℝ` on a finite type `α`, where $c = -1 / \ln 2$. -/
@[expose] def entropyBits [Fintype α] (p : α → ℝ) : ℝ :=
  infoConst * ∑ x : α, p x * Real.log (p x)

/-- Definitional unfolding of `entropyBits`. -/
lemma entropyBits_def [Fintype α] (p : α → ℝ) :
    entropyBits p = infoConst * ∑ x : α, p x * Real.log (p x) := rfl

/-- Expressing `entropyBits p` as `(∑ x, Real.negMulLog (p x)) / Real.log 2`. -/
theorem entropyBits_eq_div_log_two [Fintype α] (p : α → ℝ) :
    entropyBits p = (∑ x : α, Real.negMulLog (p x)) / Real.log 2 := by
  rw [entropyBits_def, infoConst_def, div_mul_eq_mul_div, neg_one_mul, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring

/-- Bridge between `entropyBits` of singleton masses and `InformationTheory.shannonEntropyReal`. -/
theorem entropyBits_measureReal [Fintype α] [MeasurableSpace α] (μ : Measure α) :
    entropyBits (fun x ↦ μ.real {x}) = InformationTheory.shannonEntropyReal μ / Real.log 2 := by
  rw [entropyBits_eq_div_log_two, InformationTheory.shannonEntropyReal_def]

/-- Bridge between `entropyBits` of `P : PMF α` and `InformationTheory.pmfShannonEntropyReal P`. -/
theorem entropyBits_pmf [Fintype α] (P : PMF α) :
    entropyBits (fun x ↦ (P x).toReal) =
      InformationTheory.pmfShannonEntropyReal P / Real.log 2 := by
  rw [entropyBits_eq_div_log_two, InformationTheory.pmfShannonEntropyReal_def]

/-- For `hp : IsProbDist p`, `entropyBits p = pmfShannonEntropyReal hp.toPMF / Real.log 2`. -/
theorem entropyBits_eq_pmfShannonEntropyReal_div_log_two [Fintype α] {p : α → ℝ}
    (hp : IsProbDist p) :
    entropyBits p = InformationTheory.pmfShannonEntropyReal hp.toPMF / Real.log 2 := by
  rw [← entropyBits_pmf hp.toPMF]; congr 1; ext x; exact (hp.toReal_toPMF_apply x).symm

/-- Shannon entropy in bits of a probability distribution on a finite type is nonnegative. -/
theorem entropyBits_nonneg [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ entropyBits p := by
  rw [entropyBits_eq_pmfShannonEntropyReal_div_log_two hp]
  exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg hp.toPMF)
    (Real.log_nonneg (by norm_num))

/-- Shannon entropy in bits of a probability distribution on a finite type `α` is at most
`Real.log (Fintype.card α) / Real.log 2`. -/
theorem entropyBits_le_log_card [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    entropyBits p ≤ Real.log (Fintype.card α) / Real.log 2 := by
  rw [entropyBits_eq_pmfShannonEntropyReal_div_log_two hp]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_le_log_card hp.toPMF)
    (Real.log_nonneg (by norm_num))

/-- Equality in the maximum-entropy bound: `entropyBits q = Real.log (Fintype.card α) / Real.log 2`
if and only if `q` is the uniform distribution on `α`. -/
theorem entropyBits_eq_log_card_iff [Fintype α] {q : α → ℝ} (hq : IsProbDist q) :
    entropyBits q = Real.log (Fintype.card α) / Real.log 2 ↔
      ∀ x : α, q x = 1 / (Fintype.card α : ℝ) := by
  have _ := hq.nonempty
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [entropyBits_eq_pmfShannonEntropyReal_div_log_two hq, div_left_inj₀ hlog2,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff hq.toPMF]
  constructor
  · intro h x
    rw [← hq.toReal_toPMF_apply x, h, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
  · intro h
    ext x
    rw [PMF.uniformFintype_apply, ← ENNReal.ofReal_toReal (hq.toPMF.apply_ne_top x),
      hq.toReal_toPMF_apply, h x, one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- Shannon entropy in bits $H_\Omega(X; p) = H(X_*(p))$ of a random variable `X : Ω → α` under
weight function `p : Ω → ℝ`. -/
@[expose] def rvEntropyBits [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  entropyBits (rvMarginalProb p X)

/-- Definitional unfolding of `rvEntropyBits`. -/
lemma rvEntropyBits_def [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) :
    rvEntropyBits p X = entropyBits (rvMarginalProb p X) := rfl

/-- **Full-space sum representation of random-variable entropy**:
`rvEntropyBits p X = infoConst * ∑ ω : Ω, p ω * Real.log (rvMarginalProb p X (X ω))`. -/
theorem rvEntropyBits_eq_infoConst_sum_full [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) :
    rvEntropyBits p X =
      infoConst * ∑ ω : Ω, p ω * Real.log (rvMarginalProb p X (X ω)) := by
  rw [rvEntropyBits_def, entropyBits_def]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [rvMarginalProb_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2, ← rvMarginalProb_def]

/-- Random-variable Shannon entropy in bits is nonnegative for any probability distribution. -/
theorem rvEntropyBits_nonneg [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) :
    0 ≤ rvEntropyBits p X :=
  entropyBits_nonneg (isProbDist_rvMarginalProb hp X)

/-- Random-variable Shannon entropy in bits is bounded above by
`Real.log (Fintype.card α) / Real.log 2`. -/
theorem rvEntropyBits_le_log_card [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) :
    rvEntropyBits p X ≤ Real.log (Fintype.card α) / Real.log 2 :=
  entropyBits_le_log_card (isProbDist_rvMarginalProb hp X)

private lemma toReal_map_toPMF [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) (a : α) :
    ((hp.toPMF.map X) a).toReal = rvMarginalProb p X a := by
  have h1 : (hp.toPMF.map X) a = ∑ ω : Ω, if X ω = a then hp.toPMF ω else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      by_cases h : X ω = a <;> [simp [h]; simp [h, Ne.symm h]]
  rw [h1, ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> [exact hp.toPMF.apply_ne_top ω; simp],
    rvMarginalProb_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp [hp.nonneg ω]

private lemma rvEntropyBits_eq_pmfShannonEntropyReal_map [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) :
    rvEntropyBits p X =
      InformationTheory.pmfShannonEntropyReal (hp.toPMF.map X) / Real.log 2 := by
  rw [rvEntropyBits_def, ← entropyBits_pmf (hp.toPMF.map X)]
  congr 1; ext a; exact (toReal_map_toPMF hp X a).symm

/-- **Partition coarsening (data processing inequality for deterministic maps)**: post-composing a
random variable `Z : Ω → β` with `g : β → α` cannot increase Shannon entropy in bits. -/
theorem rvEntropyBits_comp_le {β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {p : Ω → ℝ} (hp : IsProbDist p) (Z : Ω → β) (g : β → α) :
    rvEntropyBits p (g ∘ Z) ≤ rvEntropyBits p Z := by
  rw [rvEntropyBits_eq_pmfShannonEntropyReal_map hp (g ∘ Z),
    rvEntropyBits_eq_pmfShannonEntropyReal_map hp Z, ← PMF.map_comp]
  exact div_le_div_of_nonneg_right
    (InformationTheory.pmfShannonEntropyReal_map_le (hp.toPMF.map Z) g)
    (Real.log_nonneg (by norm_num))

/-- The random-variable entropy of the identity variable on `Ω` equals the joint entropy
`entropyBits p`. -/
@[simp, grind =]
theorem rvEntropyBits_id [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) :
    rvEntropyBits p (id : Ω → Ω) = entropyBits p := by
  rw [rvEntropyBits_def]
  congr 1; ext ω
  rw [rvMarginalProb_def]
  exact Finset.sum_eq_single ω (fun _ h hne ↦ False.elim (hne (Finset.mem_filter.mp h).2))
    (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)))

/-- **Partition coarsening relative to the full sample space**: any random variable `X : Ω → α`
has entropy at most the sample-space entropy `entropyBits p`. -/
theorem rvEntropyBits_le_entropyBits [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) :
    rvEntropyBits p X ≤ entropyBits p := by
  classical
  exact (rvEntropyBits_comp_le hp (id : Ω → Ω) X).trans_eq (rvEntropyBits_id p)

/-- **Joint-variable fineness (first projection)**: the entropy of `X` is at most the joint
entropy of `(X, Y)`. -/
theorem rvEntropyBits_fst_le {β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) (Y : Ω → β) :
    rvEntropyBits p X ≤ rvEntropyBits p (fun ω ↦ (X ω, Y ω)) :=
  rvEntropyBits_comp_le hp (fun ω ↦ (X ω, Y ω)) Prod.fst

/-- **Joint-variable fineness (second projection)**: the entropy of `Y` is at most the joint
entropy of `(X, Y)`. -/
theorem rvEntropyBits_snd_le {β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {p : Ω → ℝ} (hp : IsProbDist p) (X : Ω → α) (Y : Ω → β) :
    rvEntropyBits p Y ≤ rvEntropyBits p (fun ω ↦ (X ω, Y ω)) :=
  rvEntropyBits_comp_le hp (fun ω ↦ (X ω, Y ω)) Prod.snd

end JointAndRVEntropy

section SubsetEntropy

variable {ι : Type*} {X : ι → Type*}

/-- Coordinate-subset Shannon entropy in bits $H(X_S; p) = H(p_S)$ on `∀ i : ι, X i`. -/
@[expose] def subsetEntropyBits [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) : ℝ :=
  entropyBits (marginalProb p S)

/-- Definitional unfolding of `subsetEntropyBits`. -/
lemma subsetEntropyBits_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    subsetEntropyBits p S = entropyBits (marginalProb p S) := rfl

/-- Coordinate-subset entropy `subsetEntropyBits p S` coincides with the random-variable
pushforward entropy `rvEntropyBits p S.restrict`. -/
theorem subsetEntropyBits_eq_rvEntropyBits [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    subsetEntropyBits p S = rvEntropyBits p S.restrict := rfl

/-- Bridge between `subsetEntropyBits` of a finite measure `μ` on `∀ i : ι, X i` and
`InformationTheory.subsetEntropyReal μ S`. -/
theorem subsetEntropyBits_measureReal [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : ι, X i)) [IsFiniteMeasure μ] (S : Finset ι) :
    subsetEntropyBits (fun x ↦ μ.real {x}) S =
      InformationTheory.subsetEntropyReal μ S / Real.log 2 := by
  rw [subsetEntropyBits_def, InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    ← entropyBits_measureReal]
  congr 1; ext xS; exact marginalProb_measureReal μ S xS

/-- **Full-space sum representation of subset entropy**: for any coordinate subset `S : Finset ι`,
`subsetEntropyBits p S = infoConst * ∑ x, p x * Real.log (marginalProb p S (S.restrict x))`. -/
theorem subsetEntropyBits_eq_infoConst_sum_full [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    subsetEntropyBits p S =
      infoConst * ∑ x : (∀ i : ι, X i), p x * Real.log (marginalProb p S (S.restrict x)) :=
  rvEntropyBits_eq_infoConst_sum_full p S.restrict

/-- Subset entropy of the empty coordinate set under a probability distribution vanishes. -/
theorem subsetEntropyBits_empty [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    subsetEntropyBits p ∅ = 0 := by
  rw [subsetEntropyBits_eq_infoConst_sum_full]; simp [marginalProb_empty, hp.sum_eq_one]

/-- Subset entropy on `Finset.univ` equals the joint entropy `entropyBits p`. -/
@[simp, grind =]
theorem subsetEntropyBits_univ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : (∀ i : ι, X i) → ℝ) :
    subsetEntropyBits p Finset.univ = entropyBits p := by
  rw [subsetEntropyBits_eq_infoConst_sum_full, entropyBits_def]; simp [marginalProb_univ]

/-- For `hp : IsProbDist p`, `subsetEntropyBits p S` is nonnegative. -/
theorem subsetEntropyBits_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (S : Finset ι) :
    0 ≤ subsetEntropyBits p S :=
  entropyBits_nonneg (isProbDist_marginalProb hp S)

private lemma isProbDist_subsetEntropyBits_eq_subsetEntropyReal [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p)
    (S : Finset ι) :
    subsetEntropyBits p S =
      @InformationTheory.subsetEntropyReal ι X _ (fun _ ↦ ⊤)
        (@PMF.toMeasure (∀ i : ι, X i) (@MeasurableSpace.pi ι X (fun _ ↦ ⊤)) hp.toPMF) S /
        Real.log 2 := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let μ : Measure (∀ i : ι, X i) := hp.toPMF.toMeasure
  rw [← subsetEntropyBits_measureReal μ S]; congr 1; ext x
  rw [Measure.real, hp.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x),
    hp.toReal_toPMF_apply]

/-- **Monotonicity of subset entropy**: `S ⊆ T → subsetEntropyBits p S ≤ subsetEntropyBits p T`. -/
theorem subsetEntropyBits_mono [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) {S T : Finset ι}
    (hST : S ⊆ T) : subsetEntropyBits p S ≤ subsetEntropyBits p T := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp S,
    isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp T]
  exact div_le_div_of_nonneg_right (InformationTheory.subsetEntropyReal_mono hp.toPMF.toMeasure hST)
    (Real.log_nonneg (by norm_num))

/-- **Submodularity of subset entropy in bits**:
`subsetEntropyBits p (S ∪ T) + subsetEntropyBits p (S ∩ T) ≤
  subsetEntropyBits p S + subsetEntropyBits p T`. -/
theorem subsetEntropyBits_submodular [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (S T : Finset ι) :
    subsetEntropyBits p (S ∪ T) + subsetEntropyBits p (S ∩ T) ≤
      subsetEntropyBits p S + subsetEntropyBits p T := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp (S ∪ T),
    isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp (S ∩ T),
    isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp S,
    isProbDist_subsetEntropyBits_eq_subsetEntropyReal hp T, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right
    (InformationTheory.subsetEntropyReal_submodular hp.toPMF.toMeasure S T)
    (Real.log_nonneg (by norm_num))

/-- For any probability distribution `p`, `subsetEntropyBits p` is a polymatroid rank function. -/
theorem isPolymatroidRank_subsetEntropyBits [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    InformationTheory.IsPolymatroidRank (subsetEntropyBits p) :=
  ⟨subsetEntropyBits_empty hp, fun _ _ hST ↦ subsetEntropyBits_mono hp hST,
    subsetEntropyBits_submodular hp⟩

/-- The joint Shannon entropy in bits of a family of finite random variables `Y : ∀ i : ι, Ω → X i`
coincides with the `Finset.univ` subset entropy of its joint pushforward marginal. -/
theorem rvEntropyBits_pi_eq_subsetEntropyBits {Ω : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (p : Ω → ℝ) (Y : ∀ i : ι, Ω → X i) :
    rvEntropyBits p (fun ω i ↦ Y i ω) =
      subsetEntropyBits (rvMarginalProb p (fun ω i ↦ Y i ω)) Finset.univ := by
  rw [rvEntropyBits_def, subsetEntropyBits_univ]

/-- Marginalizing the joint pushforward distribution `rvMarginalProb p (fun ω i ↦ Y i ω)` onto a
coordinate subset `S` coincides with the pushforward marginal along the restricted tuple
`fun ω (i : S) ↦ Y i.1 ω`. -/
theorem marginalProb_rvMarginalProb_pi {Ω : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (p : Ω → ℝ) (Y : ∀ i : ι, Ω → X i)
    (S : Finset ι) (xS : ∀ i : S, X i) :
    marginalProb (rvMarginalProb p (fun ω i ↦ Y i ω)) S xS =
      rvMarginalProb p (fun ω (i : S) ↦ Y i.1 ω) xS := by
  simp only [marginalProb_def, rvMarginalProb_def]
  have hmaps : ∀ ω ∈ Finset.univ.filter (fun ω : Ω ↦ (fun (i : S) ↦ Y i.1 ω) = xS),
      (fun i ↦ Y i ω) ∈ Finset.univ.filter (fun x : ∀ i : ι, X i ↦ S.restrict x = xS) :=
    fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hx_eq : S.restrict x = xS := (Finset.mem_filter.mp hx).2
  ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hωx ↦ ⟨by rw [← hx_eq, ← hωx]; rfl, hωx⟩, fun h ↦ h.2⟩

/-- The `S`-subset entropy of the joint pushforward distribution
`rvMarginalProb p (fun ω i ↦ Y i ω)` equals the random-variable entropy of the restricted tuple
`fun ω (i : S) ↦ Y i.1 ω`. -/
theorem subsetEntropyBits_rvMarginalProb_pi {Ω : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (p : Ω → ℝ) (Y : ∀ i : ι, Ω → X i)
    (S : Finset ι) :
    subsetEntropyBits (rvMarginalProb p (fun ω i ↦ Y i ω)) S =
      rvEntropyBits p (fun ω (i : S) ↦ Y i.1 ω) := by
  rw [subsetEntropyBits_def, rvEntropyBits_def]
  congr 1; ext xS
  exact marginalProb_rvMarginalProb_pi p Y S xS

end SubsetEntropy

/-! ### Part 3: Kullback–Leibler Divergence in Bits -/

section KLDivBits

variable {Ω α : Type*}

/-- Discrete Kullback–Leibler divergence in bits
$D(p \Vert q) = c \sum_{x \in \alpha} p(x) \ln(q(x) / p(x))$ with $c = -1 / \ln 2$. -/
@[expose] def klDivBits [Fintype α] (p q : α → ℝ) : ℝ :=
  infoConst * ∑ x : α, if p x = 0 then 0 else p x * Real.log (q x / p x)

/-- Definitional unfolding of `klDivBits`. -/
lemma klDivBits_def [Fintype α] (p q : α → ℝ) :
    klDivBits p q = infoConst * ∑ x : α, if p x = 0 then 0 else p x * Real.log (q x / p x) := rfl

/-- Unfiltered sum representation `klDivBits p q = infoConst * ∑ x, p x * Real.log (q x / p x)`. -/
theorem klDivBits_eq_sum [Fintype α] (p q : α → ℝ) :
    klDivBits p q = infoConst * ∑ x : α, p x * Real.log (q x / p x) := by
  rw [klDivBits_def]; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]

/-- The Kullback–Leibler divergence in bits of any weight function against itself vanishes. -/
@[simp, grind =]
theorem klDivBits_self [Fintype α] (p : α → ℝ) : klDivBits p p = 0 := by
  rw [klDivBits_def, mul_eq_zero]; right
  exact Finset.sum_eq_zero fun x _ ↦ by split_ifs with hx <;> [rfl; simp [div_self hx]]

/-- Expressing `klDivBits p q` as `InformationTheory.discreteKLDiv p q / Real.log 2`. -/
theorem klDivBits_eq_discreteKLDiv_div_log_two [Fintype α] (p q : α → ℝ) :
    klDivBits p q = InformationTheory.discreteKLDiv p q / Real.log 2 := by
  rw [klDivBits_def, InformationTheory.discreteKLDiv_def, infoConst_def, div_mul_eq_mul_div,
    neg_one_mul, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hpx <;> [simp; (rw [← inv_div, Real.log_inv]; ring)]

/-- **Gibbs' inequality in bits**: for probability distributions `p, q` with `supp(p) ⊆ supp(q)`,
`0 ≤ klDivBits p q`. -/
theorem klDivBits_nonneg [Fintype α] {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) : 0 ≤ klDivBits p q := by
  rw [klDivBits_eq_discreteKLDiv_div_log_two]
  exact div_nonneg (InformationTheory.discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one
    hq.sum_eq_one fun x hqx ↦ by_contra fun hpx ↦ hsupp x hpx hqx)
    (Real.log_nonneg (by norm_num))

/-- **Equality in Gibbs' inequality in bits**: for probability distributions `p, q` with
`supp(p) ⊆ supp(q)`, `klDivBits p q = 0` if and only if `p = q`. -/
theorem klDivBits_eq_zero_iff [Fintype α] {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) : klDivBits p q = 0 ↔ p = q := by
  constructor
  · intro hkl
    rw [klDivBits_def, mul_eq_zero] at hkl
    rcases hkl with hc | hsum
    · exact False.elim (infoConst_ne_zero hc)
    · have hle : ∀ x : α,
          (if p x = 0 then 0 else p x * Real.log (q x / p x)) ≤ q x - p x := by
        intro x
        by_cases hpx : p x = 0
        · simp [hpx, hq.nonneg x]
        · rw [ite_eq_right hpx]
          have hpx_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
          have hqx_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm (hsupp x hpx))
          have hlog : Real.log (q x / p x) ≤ q x / p x - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hqx_pos hpx_pos)
          calc p x * Real.log (q x / p x)
              ≤ p x * (q x / p x - 1) := mul_le_mul_of_nonneg_left hlog hpx_pos.le
            _ = q x - p x := by field_simp [hpx]
      have hdiff_nonneg : ∀ x ∈ (Finset.univ : Finset α),
          0 ≤ (q x - p x) - (if p x = 0 then 0 else p x * Real.log (q x / p x)) :=
        fun x _ ↦ sub_nonneg.mpr (hle x)
      have hdiff_sum : (∑ x : α,
          ((q x - p x) - (if p x = 0 then 0 else p x * Real.log (q x / p x)))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one, hsum]
        norm_num
      have heq := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum
      ext x
      have hx := sub_eq_zero.mp (heq x (Finset.mem_univ x))
      by_cases hpx : p x = 0
      · simp only [hpx, ↓reduceIte, sub_zero] at hx
        exact hpx.trans hx.symm
      · simp only [ite_eq_right hpx] at hx
        have hpx_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
        have hqx_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm (hsupp x hpx))
        have hlog_eq : Real.log (q x / p x) = q x / p x - 1 := by
          apply mul_left_cancel₀ hpx
          calc p x * Real.log (q x / p x)
              = q x - p x := hx.symm
            _ = p x * (q x / p x - 1) := by field_simp [hpx]
        have hdiv_eq : q x / p x = 1 := by
          by_contra hne
          have hsub_ne : q x / p x - 1 ≠ 0 := sub_ne_zero.mpr hne
          have hexp := Real.add_one_lt_exp hsub_ne
          rw [← hlog_eq, Real.exp_log (div_pos hqx_pos hpx_pos)] at hexp
          linarith
        exact ((div_eq_one_iff_eq hpx).mp hdiv_eq).symm
  · rintro rfl
    exact klDivBits_self p

/-- Random-variable pushforward Kullback–Leibler divergence in bits
$D_\Omega(X; p, q) = D(X_*(p) \Vert X_*(q))$ along `X : Ω → α`. -/
@[expose] def rvKLDivBits [Fintype Ω] [Fintype α] [DecidableEq α]
    (p q : Ω → ℝ) (X : Ω → α) : ℝ :=
  klDivBits (rvMarginalProb p X) (rvMarginalProb q X)

/-- Definitional unfolding of `rvKLDivBits`. -/
lemma rvKLDivBits_def [Fintype Ω] [Fintype α] [DecidableEq α]
    (p q : Ω → ℝ) (X : Ω → α) :
    rvKLDivBits p q X = klDivBits (rvMarginalProb p X) (rvMarginalProb q X) := rfl

/-- **Gibbs' inequality for random-variable pushforward KL divergence**: for probability
distributions `p, q` on `Ω` with `supp(p) ⊆ supp(q)`, `0 ≤ rvKLDivBits p q X`. -/
theorem rvKLDivBits_nonneg [Fintype Ω] [Fintype α] [DecidableEq α]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ ω, p ω ≠ 0 → q ω ≠ 0) (X : Ω → α) :
    0 ≤ rvKLDivBits p q X := by
  rw [rvKLDivBits_def]
  refine klDivBits_nonneg (isProbDist_rvMarginalProb hp X) (isProbDist_rvMarginalProb hq X)
    fun a ha ↦ ?_
  by_contra hqa
  have hpa : rvMarginalProb p X a = 0 := by
    rw [rvMarginalProb_def]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    by_contra hpω
    have hqω_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm (hsupp ω hpω))
    have hle : q ω ≤ rvMarginalProb q X a := by
      rw [rvMarginalProb_def]
      exact Finset.single_le_sum (fun ω' _ ↦ hq.nonneg ω') hω
    linarith
  exact ha hpa

/-- **Equality in Gibbs' inequality for random-variable pushforward KL divergence**: for
probability distributions `p, q` on `Ω` with `supp(p) ⊆ supp(q)`, `rvKLDivBits p q X = 0` if and
only if the pushforward marginals `rvMarginalProb p X` and `rvMarginalProb q X` coincide. -/
theorem rvKLDivBits_eq_zero_iff [Fintype Ω] [Fintype α] [DecidableEq α]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsupp : ∀ ω, p ω ≠ 0 → q ω ≠ 0) (X : Ω → α) :
    rvKLDivBits p q X = 0 ↔ rvMarginalProb p X = rvMarginalProb q X := by
  rw [rvKLDivBits_def]
  refine klDivBits_eq_zero_iff (isProbDist_rvMarginalProb hp X) (isProbDist_rvMarginalProb hq X)
    fun a ha ↦ ?_
  by_contra hqa
  have hpa : rvMarginalProb p X a = 0 := by
    rw [rvMarginalProb_def]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    by_contra hpω
    have hqω_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm (hsupp ω hpω))
    have hle : q ω ≤ rvMarginalProb q X a := by
      rw [rvMarginalProb_def]
      exact Finset.single_le_sum (fun ω' _ ↦ hq.nonneg ω') hω
    linarith
  exact ha hpa

end KLDivBits

end Papers.arxiv_2103_02002
