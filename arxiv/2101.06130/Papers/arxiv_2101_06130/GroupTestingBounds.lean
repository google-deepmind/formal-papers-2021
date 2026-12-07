module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Binomial
public import «Papers».arxiv_2101_06130.BalancedDesigns
public import «Papers».arxiv_2101_06130.DiscreteSearch

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Group Testing Failure Probability Bounds

This module formalizes exchangeable subset distributions on `Finset (Fin n)` (including uniform
constant-weight and Bernoulli subset designs), the min-capped union-bound functional
$\gamma^*(\mathbb{Q}, \mathbb{R}, N)$, closed-form non-asymptotic failure probability bounds for
the $\bar{h}$-truncated group testing model under constant-weight designs, and their extensions to
mixed-weight exchangeable test designs under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».IsExchangeableSubsetLaw`,
  `Papers.«arxiv-2101.06130».exchangeableSubsetMeasure`,
  `Papers.«arxiv-2101.06130».finsetBernoulli`:
  exchangeable probability laws on `Finset (Fin n)` parameterized by a size law `B : Measure ℕ`,
  canonical mixture construction, and Bernoulli subset specialization via
  `ProbabilityTheory.setBernoulli` and `ProbabilityTheory.binomial`.
- `Papers.«arxiv-2101.06130».gammaStarMin`,
  `Papers.«arxiv-2101.06130».qNormTrunc`,
  `Papers.«arxiv-2101.06130».gammaStarMin_truncTestFun_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».gammaProb_truncTestFun_subsetsLeCard_le`,
  `Papers.«arxiv-2101.06130».gammaStarMin_truncTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaProb_truncTestFun_subsetsOfCard_le`:
  normalized truncated Rényi collision ratios and non-asymptotic bounds for $\mathcal{P}_n^{\le d}$
  and $\mathcal{P}_n^d$.
- `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_truncTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_truncTestFun_subsetsLeCard`:
  exact unordered `Sym2` target-pair collision sums for exact-recovery thresholds.
- `Papers.«arxiv-2101.06130».collisionProb_eq_sum_renyiCount`,
  `Papers.«arxiv-2101.06130».qNormTruncMixed`,
  `Papers.«arxiv-2101.06130».gammaStarMin_truncTestFun_subsetsLeCard_mixed`,
  `Papers.«arxiv-2101.06130».gammaStarMin_truncTestFun_subsetsOfCard_mixed`:
  mixed-weight design extensions replacing constant-weight collision ratios with `V`-averaged
  collision ratios.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.4 (`\label{sec:typ_ass}`), `\eqref{Q_restrictions}` and lines 808–815 —
  `IsExchangeableSubsetLaw`, `exchangeableSubsetMeasure`, `finsetBernoulli`,
  `collisionProb_uniformOfFinset_subsetsOfCard`.
- Section 3.1 (`\label{sec:3.1}`), `\eqref{eq:qq}`, Theorem 4 (`\label{th:sec6.2}`,
  `\eqref{eq:binomial_sample1}`), Corollary 1 (`\label{cor:2}`, `\eqref{main_cor1}`), and
  Appendix A (`S₁ + S₂ + S₃`, lines 2845–2982) — `gammaStarMin`, `qNormTrunc`,
  `sum_erase_subsetsLeCard_collisionProb_truncTestFun_pow`,
  `gammaStarMin_truncTestFun_subsetsLeCard`, `gammaStarMin_truncTestFun_subsetsOfCard`.
- Section 3.4 (`\label{general_x}`), `\eqref{R_restrictions}` and lines 1379–1386 —
  `collisionProb_eq_sum_renyiCount`, `qNormTruncMixed`,
  `gammaStarMin_truncTestFun_subsetsLeCard_mixed`, `gammaStarMin_truncTestFun_subsetsOfCard_mixed`.

## Formalization notes

- In `arXiv:2101.06130v2`, Section 3.1 (lines 1092–1093), following `\eqref{eq:qq}`, the prose
  notes that $q_{\mathcal{X}, n, d, d, d} = 0$ via $K(\mathcal{X}, n, d, d, d) = 0$. While the
  3-sum formula `\eqref{eq:k_ij-2}` evaluates at $l = m = p = d$ to $\binom{n}{s}$
  (`renyiCoeffTrunc_diag`), the off-diagonal summation in Appendix A (`S₂` over $T' \ne T$ with
  $|T'| = d$, i.e. $p \le d - 1$) excludes the $l = m = p = d$ diagonal term, which `qNormTrunc`
  implements directly via the explicit diagonal zero convention.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory
open scoped ENNReal

/-! ### Exchangeable subset distributions and constant-weight collision bridge -/

/-- A measure `Q` on `Finset (Fin n)` is an exchangeable subset distribution with cardinality law
`B` on `ℕ` if every subset `T` of size `b ≤ n` has real singleton mass `B.real {b} / n.choose b`. -/
def IsExchangeableSubsetLaw (n : ℕ) (B : Measure ℕ) (Q : Measure (Finset (Fin n))) : Prop :=
  ∀ b ≤ n, ∀ T ∈ subsetsOfCard n b, Q.real {T} = B.real {b} / (n.choose b : ℝ)

lemma isExchangeableSubsetLaw_def (n : ℕ) (B : Measure ℕ) (Q : Measure (Finset (Fin n))) :
    IsExchangeableSubsetLaw n B Q =
      (∀ b ≤ n, ∀ T ∈ subsetsOfCard n b, Q.real {T} = B.real {b} / (n.choose b : ℝ)) := by rfl

@[simp, grind =]
lemma isExchangeableSubsetLaw_iff {n : ℕ} {B : Measure ℕ} {Q : Measure (Finset (Fin n))} :
    IsExchangeableSubsetLaw n B Q ↔
      ∀ b ≤ n, ∀ T ∈ subsetsOfCard n b, Q.real {T} = B.real {b} / (n.choose b : ℝ) := by rfl

/-- Under an exchangeable subset law `Q` with size law `B`, the total `Q`-probability of
`subsetsOfCard n b` equals `B.real {b}` for every `b ≤ n`. -/
lemma IsExchangeableSubsetLaw.measureReal_subsetsOfCard {n b : ℕ} {B : Measure ℕ}
    {Q : Measure (Finset (Fin n))} [IsFiniteMeasure Q]
    (hQ : IsExchangeableSubsetLaw n B Q) (hb : b ≤ n) :
    Q.real (subsetsOfCard n b : Set (Finset (Fin n))) = B.real {b} := by
  rw [← sum_measureReal_singleton]
  have hterm : ∀ T ∈ subsetsOfCard n b, Q.real {T} = B.real {b} / (n.choose b : ℝ) :=
    hQ b hb
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul]
  have hpos : (n.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
  field_simp [hpos]

/-- Under an exchangeable subset law `Q` with size law `B` supported on `{0, ..., d}` (`d ≤ n`),
`Q` is supported on `subsetsLeCard n d` almost everywhere. -/
theorem IsExchangeableSubsetLaw.ae_mem_subsetsLeCard {n d : ℕ} (hd : d ≤ n)
    {B : Measure ℕ} [IsProbabilityMeasure B] {Q : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] (hB : ∀ᵐ b ∂B, b ≤ d) (hQ : IsExchangeableSubsetLaw n B Q) :
    ∀ᵐ T ∂Q, T ∈ subsetsLeCard n d := by
  have hB_range : ∀ᵐ b ∂B, b ∈ Finset.range (d + 1) := by
    filter_upwards [hB] with b hb
    exact Finset.mem_range_succ_iff.mpr hb
  have hB_sum : ∑ b ∈ Finset.range (d + 1), B.real {b} = 1 := by
    rw [sum_measureReal_singleton]
    exact measureReal_eq_one_of_ae_mem hB_range
  have hQ_sum : Q.real (subsetsLeCard n d : Set (Finset (Fin n))) = 1 := by
    rw [← sum_measureReal_singleton, subsetsLeCard_eq_biUnion,
      Finset.sum_biUnion (pairwiseDisjoint_subsetsOfCard n _)]
    have hinner : ∀ b ∈ Finset.range (d + 1),
        (∑ T ∈ subsetsOfCard n b, Q.real {T}) = B.real {b} := fun b hb ↦ by
      rw [sum_measureReal_singleton]
      exact hQ.measureReal_subsetsOfCard (le_trans (Finset.mem_range_succ_iff.mp hb) hd)
    rw [Finset.sum_congr rfl hinner, hB_sum]
  have hcompl_real : Q.real (subsetsLeCard n d : Set (Finset (Fin n)))ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, hQ_sum, sub_self]
  rw [ae_iff]
  change Q (subsetsLeCard n d : Set (Finset (Fin n)))ᶜ = 0
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hcompl_real
  exact hcompl_real.resolve_right (measure_ne_top Q _)

/-- Complement-null form of `IsExchangeableSubsetLaw.ae_mem_subsetsLeCard`. -/
lemma IsExchangeableSubsetLaw.measure_compl_subsetsLeCard {n d : ℕ} (hd : d ≤ n)
    {B : Measure ℕ} [IsProbabilityMeasure B] {Q : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] (hB : ∀ᵐ b ∂B, b ≤ d) (hQ : IsExchangeableSubsetLaw n B Q) :
    Q (subsetsLeCard n d : Set (Finset (Fin n)))ᶜ = 0 :=
  ae_iff.mp (hQ.ae_mem_subsetsLeCard hd hB)

/-- Canonical exchangeable subset measure on `Finset (Fin n)` with cardinality law `B`, constructed
as the mixture of uniform laws on `subsetsOfCard n b` weighted by `B {b}` for `0 ≤ b ≤ n`. -/
noncomputable def exchangeableSubsetMeasure (n : ℕ) (B : Measure ℕ) :
    Measure (Finset (Fin n)) :=
  ∑ b ∈ Finset.range (n + 1), B {b} • Measure.uniformOfFinset (subsetsOfCard n b)

lemma exchangeableSubsetMeasure_def (n : ℕ) (B : Measure ℕ) :
    exchangeableSubsetMeasure n B =
      ∑ b ∈ Finset.range (n + 1), B {b} • Measure.uniformOfFinset (subsetsOfCard n b) := by rfl

@[simp, grind =]
lemma exchangeableSubsetMeasure_apply (n : ℕ) (B : Measure ℕ) (S : Set (Finset (Fin n))) :
    exchangeableSubsetMeasure n B S =
      ∑ b ∈ Finset.range (n + 1), B {b} * Measure.uniformOfFinset (subsetsOfCard n b) S := by
  simp [exchangeableSubsetMeasure]

@[grind =]
lemma exchangeableSubsetMeasure_apply_singleton (n : ℕ) (B : Measure ℕ) (T : Finset (Fin n)) :
    exchangeableSubsetMeasure n B {T} = B {T.card} * ((n.choose T.card : ℝ≥0∞)⁻¹) := by
  rw [exchangeableSubsetMeasure_apply, Finset.sum_eq_single T.card]
  · have hmem : T ∈ subsetsOfCard n T.card := mem_subsetsOfCard.mpr rfl
    rw [Measure.uniformOfFinset_apply_singleton_of_mem hmem, card_subsetsOfCard]
  · intro b _ hne
    have hnot : T ∉ subsetsOfCard n b := by simp [hne.symm]
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem hnot, mul_zero]
  · intro hnot
    have hle : T.card ≤ n := by simpa using T.card_le_univ
    exact False.elim (hnot (Finset.mem_range_succ_iff.mpr hle))

/-- When `B` is a probability measure supported on `{0, ..., n}`, `exchangeableSubsetMeasure n B`
is a probability measure on `Finset (Fin n)`. -/
theorem isProbabilityMeasure_exchangeableSubsetMeasure {n : ℕ} {B : Measure ℕ}
    [IsProbabilityMeasure B] (hB : ∀ᵐ b ∂B, b ≤ n) :
    IsProbabilityMeasure (exchangeableSubsetMeasure n B) := by
  constructor
  rw [exchangeableSubsetMeasure_apply]
  have huniv : ∀ b ∈ Finset.range (n + 1),
      Measure.uniformOfFinset (subsetsOfCard n b) Set.univ = 1 := fun b hb ↦ by
    have hprob := isProbabilityMeasure_uniformOfFinset
      (subsetsOfCard_nonempty (Finset.mem_range_succ_iff.mp hb))
    exact measure_univ
  have hsum : (∑ b ∈ Finset.range (n + 1),
      B {b} * Measure.uniformOfFinset (subsetsOfCard n b) Set.univ) =
      ∑ b ∈ Finset.range (n + 1), B {b} :=
    Finset.sum_congr rfl fun b hb ↦ by rw [huniv b hb, mul_one]
  rw [hsum]
  have hB_range : ∀ᵐ b ∂B, b ∈ Finset.range (n + 1) := by
    filter_upwards [hB] with b hb
    exact Finset.mem_range_succ_iff.mpr hb
  have hrest : B.restrict (Finset.range (n + 1) : Set ℕ) = B :=
    Measure.restrict_eq_self_of_ae_mem hB_range
  have htot : B (Finset.range (n + 1) : Set ℕ) = 1 := by
    rw [measure_of_measure_compl_eq_zero (ae_iff.mp hB_range), measure_univ]
  have hbiU : ((Finset.range (n + 1) : Set ℕ)) =
      ⋃ b ∈ Finset.range (n + 1), ({b} : Set ℕ) := by ext x; simp
  rw [← htot, hbiU, measure_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  · intro b _
    exact MeasurableSet.singleton b

/-- For any measure `B` on `ℕ`, `exchangeableSubsetMeasure n B` satisfies
`IsExchangeableSubsetLaw n B`. -/
theorem isExchangeableSubsetLaw_exchangeableSubsetMeasure (n : ℕ) (B : Measure ℕ) :
    IsExchangeableSubsetLaw n B (exchangeableSubsetMeasure n B) := by
  intro b _ T hT
  obtain rfl : T.card = b := mem_subsetsOfCard.mp hT
  rw [measureReal_def, exchangeableSubsetMeasure_apply_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← measureReal_def, div_eq_mul_inv]

/-- Any finite measure `Q` satisfying `IsExchangeableSubsetLaw n B Q` for a finite measure `B`
coincides with `exchangeableSubsetMeasure n B`. -/
theorem IsExchangeableSubsetLaw.eq_exchangeableSubsetMeasure {n : ℕ} {B : Measure ℕ}
    [IsFiniteMeasure B] {Q : Measure (Finset (Fin n))} [IsFiniteMeasure Q]
    (hQ : IsExchangeableSubsetLaw n B Q) :
    Q = exchangeableSubsetMeasure n B := by
  have hfin_ex : IsFiniteMeasure (exchangeableSubsetMeasure n B) := by
    constructor
    rw [exchangeableSubsetMeasure_apply]
    refine ENNReal.sum_lt_top.mpr fun b hb ↦ ENNReal.mul_lt_top (measure_lt_top B _) ?_
    rw [Measure.uniformOfFinset_apply, card_subsetsOfCard]
    have hpos : (n.choose b : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_range_succ_iff.mp hb)).ne'
    exact (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hpos).lt_top
  refine Measure.ext_of_singleton fun T ↦ ?_
  have hle : T.card ≤ n := by simpa using T.card_le_univ
  have h1 := hQ T.card hle T (mem_subsetsOfCard.mpr rfl)
  have h2 := isExchangeableSubsetLaw_exchangeableSubsetMeasure n B T.card hle T
    (mem_subsetsOfCard.mpr rfl)
  have hreal : Q.real {T} = (exchangeableSubsetMeasure n B).real {T} := h1.trans h2.symm
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _)
    (measure_ne_top (exchangeableSubsetMeasure n B) _)).mp hreal

/-- When `B = Measure.dirac d` with `d ≤ n`, `exchangeableSubsetMeasure n B` is the uniform
distribution on `subsetsOfCard n d`. -/
@[simp, grind =]
theorem exchangeableSubsetMeasure_dirac {n d : ℕ} (hd : d ≤ n) :
    exchangeableSubsetMeasure n (Measure.dirac d) =
      Measure.uniformOfFinset (subsetsOfCard n d) := by
  rw [exchangeableSubsetMeasure_def, Finset.sum_eq_single d]
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  · intro b _ hne
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range_succ_iff.mpr hd))

/-- The uniform distribution on `subsetsOfCard n d` (`d ≤ n`) satisfies
`IsExchangeableSubsetLaw n (Measure.dirac d)`. -/
theorem isExchangeableSubsetLaw_uniformOfFinset_subsetsOfCard {n d : ℕ} (hd : d ≤ n) :
    IsExchangeableSubsetLaw n (Measure.dirac d) (Measure.uniformOfFinset (subsetsOfCard n d)) := by
  rw [← exchangeableSubsetMeasure_dirac hd]
  exact isExchangeableSubsetLaw_exchangeableSubsetMeasure n (Measure.dirac d)

/-- A `ProbabilityTheory.binomial n p` random variable takes values in `{0, ..., n}` a.e. -/
lemma ae_le_binomial (n : ℕ) (p : unitInterval) :
    ∀ᵐ b ∂(ProbabilityTheory.binomial n p), b ≤ n := by
  have hlaw : ProbabilityTheory.HasLaw id (ProbabilityTheory.binomial n p)
      (ProbabilityTheory.binomial n p) :=
    { aemeasurable := measurable_id.aemeasurable, map_eq := Measure.map_id }
  exact ProbabilityTheory.ae_le_of_hasLaw_binomial hlaw

private lemma measurable_toFinset_fin (n : ℕ) :
    Measurable (fun S : Set (Fin n) ↦ S.toFinite.toFinset) := by
  refine measurable_to_countable' fun T ↦ ?_
  have hpre : (fun S : Set (Fin n) ↦ S.toFinite.toFinset) ⁻¹' {T} =
      ⋂ i : Fin n, if i ∈ T then {S : Set (Fin n) | i ∈ S} else {S : Set (Fin n) | i ∉ S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Set.Finite.mem_toFinset,
      Set.mem_iInter]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · split_ifs with hi <;> simp [h i, hi]
    · specialize h i
      by_cases hi : i ∈ T <;> simpa [hi] using h
  rw [hpre]
  exact MeasurableSet.iInter fun i ↦ by
    split_ifs
    · exact measurableSet_mem i
    · exact (measurableSet_mem i).compl

/-- Pushforward of `ProbabilityTheory.setBernoulli Set.univ p` from `Set (Fin n)` to
`Finset (Fin n)`, representing the Bernoulli subset design where each item is included
independently with probability `p`. -/
noncomputable def finsetBernoulli (n : ℕ) (p : unitInterval) : Measure (Finset (Fin n)) :=
  (ProbabilityTheory.setBernoulli (Set.univ : Set (Fin n)) p).map
    fun S : Set (Fin n) ↦ S.toFinite.toFinset

lemma finsetBernoulli_def (n : ℕ) (p : unitInterval) :
    finsetBernoulli n p =
      (ProbabilityTheory.setBernoulli (Set.univ : Set (Fin n)) p).map
        fun S : Set (Fin n) ↦ S.toFinite.toFinset := by rfl

instance isProbabilityMeasure_finsetBernoulli (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (finsetBernoulli n p) := by
  constructor
  rw [finsetBernoulli_def, Measure.map_apply (measurable_toFinset_fin n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

@[simp, grind =]
lemma finsetBernoulli_real_singleton (n : ℕ) (p : unitInterval) (T : Finset (Fin n)) :
    (finsetBernoulli n p).real {T} = (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (n - T.card) := by
  rw [finsetBernoulli_def,
    map_measureReal_apply (measurable_toFinset_fin n) (MeasurableSet.singleton T)]
  have hpre : (fun S : Set (Fin n) ↦ S.toFinite.toFinset) ⁻¹' {T} = {(T : Set (Fin n))} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Set.Finite.mem_toFinset,
      Set.ext_iff, Finset.mem_coe]
  have hcard1 : (T : Set (Fin n)).ncard = T.card := Set.ncard_coe_finset T
  have hcard2 : ((Set.univ : Set (Fin n)) \ (T : Set (Fin n))).ncard = n - T.card := by
    rw [Set.ncard_sdiff (Set.subset_univ (T : Set (Fin n))), Set.ncard_univ,
      Nat.card_fin, hcard1]
  rw [hpre, ProbabilityTheory.setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ,
    hcard1, hcard2]

/-- The Bernoulli subset measure `finsetBernoulli n p` satisfies `IsExchangeableSubsetLaw` with
cardinality law `ProbabilityTheory.binomial n p`. -/
theorem isExchangeableSubsetLaw_finsetBernoulli (n : ℕ) (p : unitInterval) :
    IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n p) (finsetBernoulli n p) := by
  intro b hb T hT
  have hcard : T.card = b := mem_subsetsOfCard.mp hT
  rw [finsetBernoulli_real_singleton, hcard, ProbabilityTheory.binomial_real_singleton]
  have hpos : (n.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
  field_simp [hpos]

/-- The Bernoulli subset measure `finsetBernoulli n p` coincides with
`exchangeableSubsetMeasure n (ProbabilityTheory.binomial n p)`. -/
theorem finsetBernoulli_eq_exchangeableSubsetMeasure (n : ℕ) (p : unitInterval) :
    finsetBernoulli n p = exchangeableSubsetMeasure n (ProbabilityTheory.binomial n p) :=
  (isExchangeableSubsetLaw_finsetBernoulli n p).eq_exchangeableSubsetMeasure

/-- Under the uniform distribution on `subsetsOfCard n s`, the pairwise collision probability
equals the Rényi collision count divided by `n.choose s`. -/
theorem collisionProb_uniformOfFinset_subsetsOfCard {n : ℕ} {τ υ : Type*} [DecidableEq υ]
    (f : Finset (Fin n) → τ → υ) (s : ℕ) (T₁ T₂ : τ) :
    collisionProb f (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂ =
      (renyiCount f (subsetsOfCard n s) T₁ T₂ : ℝ) / (n.choose s : ℝ) := by
  rw [collisionProb_def, measureReal_def, Measure.uniformOfFinset_apply, card_subsetsOfCard,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, renyiCount_def]
  congr 3
  ext X
  simp

/-! ### Min-capped union-bound functional and truncated Rényi non-asymptotic bounds -/

/-- Min-capped union-bound upper estimate
$\sum_{T_1 \in \mathcal{T}} \mathbb{Q}(\{T_1\}) \min\bigl(1, \sum_{T_2 \ne T_1} p(T_1, T_2)^N\bigr)$
on the random-design failure probability. -/
noncomputable def gammaStarMin {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (N : ℕ) : ℝ :=
  ∑ T₁ ∈ Tset, Q.real {T₁} * min 1 (∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N)

lemma gammaStarMin_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    gammaStarMin f Tset Q R N =
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        min 1 (∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N) := by rfl

@[simp, grind =]
lemma gammaStarMin_empty {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    gammaStarMin f ∅ Q R N = 0 := by
  simp [gammaStarMin]

/-- Failure probability `gammaProb` is bounded above by `gammaStarMin`. -/
theorem gammaProb_le_gammaStarMin {χ τ υ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    gammaProb f Tset Q R N ≤ gammaStarMin f Tset Q R N :=
  gammaProb_le_gammaStar_min f Tset Q hQ R N

/-- `gammaStarMin` never exceeds the uncapped union-bound functional `gammaStar`. -/
theorem gammaStarMin_le_gammaStar {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    gammaStarMin f Tset Q R N ≤ gammaStar f Tset Q R N := by
  rw [gammaStarMin_def, gammaStar_def]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (min_le_right 1 _) measureReal_nonneg

/-- Normalized off-diagonal truncated Rényi collision ratio $q_{\mathcal{P}_n^s, n, l, m, p}$,
equal to `0` on the diagonal `l = m ∧ p = l` and to
`renyiCoeffTrunc h n s (max l m) (min l m) p / n.choose s` otherwise. -/
noncomputable def qNormTrunc (h n s l m p : ℕ) : ℝ :=
  if l = m ∧ p = l then 0
  else (renyiCoeffTrunc h n s (max l m) (min l m) p : ℝ) / (n.choose s : ℝ)

lemma qNormTrunc_def (h n s l m p : ℕ) :
    qNormTrunc h n s l m p =
      if l = m ∧ p = l then 0
      else (renyiCoeffTrunc h n s (max l m) (min l m) p : ℝ) / (n.choose s : ℝ) := by rfl

@[simp, grind =]
lemma qNormTrunc_diag (h n s d : ℕ) : qNormTrunc h n s d d d = 0 := by
  simp [qNormTrunc]

lemma qNormTrunc_of_ne {h n s l m p : ℕ} (hne : ¬ (l = m ∧ p = l)) :
    qNormTrunc h n s l m p =
      (renyiCoeffTrunc h n s (max l m) (min l m) p : ℝ) / (n.choose s : ℝ) := by
  rw [qNormTrunc_def, ite_eq_right hne]

lemma qNormTrunc_comm (h n s l m p : ℕ) :
    qNormTrunc h n s l m p = qNormTrunc h n s m l p := by
  by_cases hdiag : l = m ∧ p = l
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp
  · have hdiag' : ¬ (m = l ∧ p = m) := by omega
    rw [qNormTrunc_of_ne hdiag, qNormTrunc_of_ne hdiag', max_comm, min_comm]

/-- For any two distinct subsets `T₁` of size `b` and `T₂` of size `m` meeting in `p` elements,
their collision probability under `truncTestFun h` and uniform constant-weight tests equals
`qNormTrunc h n s b m p`. -/
lemma collisionProb_truncTestFun_eq_qNormTrunc (h n s : ℕ) {b m p : ℕ}
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n b) (hT₂ : T₂ ∈ subsetsOfCard n m)
    (hinter : (T₁ ∩ T₂).card = p) (hne : T₁ ≠ T₂) :
    collisionProb (truncTestFun h) (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂ =
      qNormTrunc h n s b m p := by
  have hnot_diag : ¬ (b = m ∧ p = b) := by
    rintro ⟨rfl, rfl⟩
    have hcard1 : T₁.card = p := mem_subsetsOfCard.mp hT₁
    have hcard2 : T₂.card = p := mem_subsetsOfCard.mp hT₂
    have heq : T₁ ∩ T₂ = T₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub : T₁ ⊆ T₂ := heq ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  rw [collisionProb_uniformOfFinset_subsetsOfCard, qNormTrunc_of_ne hnot_diag]
  congr 2
  rcases le_total m b with hmb | hbm
  · have hpair : (T₁, T₂) ∈ targetPairs n b m p :=
      mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
    rw [max_eq_left hmb, min_eq_right hmb, renyiCount_truncTestFun_subsetsOfCard hmb hpair]
  · have hpair : (T₂, T₁) ∈ targetPairs n m b p :=
      mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₂, mem_subsetsOfCard.mp hT₁,
        by rw [Finset.inter_comm, hinter]⟩
    rw [max_eq_right hbm, min_eq_left hbm, renyiCount_comm,
      renyiCount_truncTestFun_subsetsOfCard hbm hpair]

/-- General fiberwise summation over `(subsetsLeCard n d).erase T₁` for any profile-dependent
kernel `g m p` vanishing at `(b, b)`. -/
private lemma sum_erase_subsetsLeCard_of_profile {n d b : ℕ} (hbd : b ≤ d) (hdn : d ≤ n)
    {T₁ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n b)
    (F : Finset (Fin n) → ℝ) (g : ℕ → ℕ → ℝ) (hg_diag : g b b = 0)
    (hF : ∀ m ≤ d, ∀ p ≤ min b m, ∀ T₂ ∈ subsetsOfCard n m,
      T₂ ≠ T₁ → (T₁ ∩ T₂).card = p → F T₂ = g m p) :
    ∑ T₂ ∈ (subsetsLeCard n d).erase T₁, F T₂ =
      (1 / (n.choose b : ℝ)) *
        ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
          (fourMultinomial n p (m - p) (b - p) : ℝ) * g m p := by
  have hbn : b ≤ n := le_trans hbd hdn
  have hpos_b : (n.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  have herase_biU : (subsetsLeCard n d).erase T₁ =
      (Finset.range (d + 1)).biUnion fun m ↦ (subsetsOfCard n m).erase T₁ := by
    ext T₂
    simp [subsetsLeCard_eq_biUnion, and_left_comm]
  have hdisj_m : ((Finset.range (d + 1) : Set ℕ)).PairwiseDisjoint
      (fun m ↦ (subsetsOfCard n m).erase T₁) := by
    intro i hi j hj hij
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (pairwiseDisjoint_subsetsOfCard n _ hi hj hij)
  rw [herase_biU, Finset.sum_biUnion hdisj_m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Finset.mem_range_succ_iff.mp hm
  have hpart_p : (subsetsOfCard n m).erase T₁ =
      (Finset.range (min b m + 1)).biUnion fun p ↦
        ((subsetsOfCard n m).erase T₁).filter fun T₂ ↦ (T₁ ∩ T₂).card = p := by
    ext T₂
    simp only [Finset.mem_erase, mem_subsetsOfCard, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter]
    refine ⟨fun ⟨hne, hcard⟩ ↦ ⟨(T₁ ∩ T₂).card, ?_, ⟨hne, hcard⟩, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
    have hle1 : (T₁ ∩ T₂).card ≤ b :=
      (mem_subsetsOfCard.mp hT₁) ▸ Finset.card_le_card Finset.inter_subset_left
    have hle2 : (T₁ ∩ T₂).card ≤ m := hcard ▸ Finset.card_le_card Finset.inter_subset_right
    omega
  have hdisj_p : ((Finset.range (min b m + 1) : Set ℕ)).PairwiseDisjoint
      (fun p ↦ ((subsetsOfCard n m).erase T₁).filter fun T₂ ↦ (T₁ ∩ T₂).card = p) := by
    intro p₁ _ p₂ _ hp
    rw [Function.onFun, Finset.disjoint_left]
    intro T₂ h₁ h₂
    exact hp ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart_p, Finset.sum_biUnion hdisj_p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_min : p ≤ min b m := Finset.mem_range_succ_iff.mp hp
  have hpb : p ≤ b := le_trans hp_min (min_le_left b m)
  have hpm : p ≤ m := le_trans hp_min (min_le_right b m)
  let fib := ((subsetsOfCard n m).erase T₁).filter fun T₂ ↦ (T₁ ∩ T₂).card = p
  have hconst : ∀ T₂ ∈ fib, F T₂ = g m p := fun T₂ hT₂ ↦ by
    obtain ⟨hmem_er, hinter⟩ := Finset.mem_filter.mp hT₂
    obtain ⟨hne, hmem_m⟩ := Finset.mem_erase.mp hmem_er
    exact hF m hmd p hp_min T₂ hmem_m hne hinter
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  by_cases hdiag : m = b ∧ p = b
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp [hg_diag]
  · have hfib_eq : fib = (subsetsOfCard n m).filter fun T₂ ↦ (T₁ ∩ T₂).card = p := by
      ext T₂
      simp only [fib, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hm'⟩, hp'⟩ ↦ ⟨hm', hp'⟩, fun ⟨hm', hp'⟩ ↦ ⟨⟨?_, hm'⟩, hp'⟩⟩
      rintro rfl
      rw [mem_subsetsOfCard] at hm' hT₁
      rw [Finset.inter_self] at hp'
      omega
    have hcard_fib : fib.card = b.choose p * (n - b).choose (m - p) := by
      rw [hfib_eq, card_filter_subsetsOfCard_inter_eq hT₁ hpm, ite_eq_left hpb]
    have hfour : (fourMultinomial n p (m - p) (b - p) : ℝ) =
        (n.choose b : ℝ) * (fib.card : ℝ) := by
      rw [hcard_fib]
      exact_mod_cast fourMultinomial_eq_choose_mul m hpb hbn
    rw [hfour, one_div, mul_assoc ((n.choose b : ℝ)) ((fib.card : ℝ)),
      inv_mul_cancel_left₀ hpos_b]

/-- General fiberwise summation over `(subsetsOfCard n d).erase T₁` for any intersection-size
kernel `g p`. -/
lemma sum_erase_subsetsOfCard_of_profile {n d : ℕ} (hdn : d ≤ n)
    {T₁ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n d)
    (F : Finset (Fin n) → ℝ) (g : ℕ → ℝ)
    (hF : ∀ p < d, ∀ T₂ ∈ subsetsOfCard n d,
      T₂ ≠ T₁ → (T₁ ∩ T₂).card = p → F T₂ = g p) :
    ∑ T₂ ∈ (subsetsOfCard n d).erase T₁, F T₂ =
      (1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d, (fourMultinomial n p (d - p) (d - p) : ℝ) * g p := by
  have hpos_d : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  have hpart : (subsetsOfCard n d).erase T₁ =
      (Finset.range d).biUnion fun p ↦
        (subsetsOfCard n d).filter fun T₂ ↦ (T₁ ∩ T₂).card = p := by
    ext T₂
    simp only [Finset.mem_erase, mem_subsetsOfCard, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter]
    have hT₁_card : T₁.card = d := mem_subsetsOfCard.mp hT₁
    refine ⟨fun ⟨hne, hcard⟩ ↦ ⟨(T₁ ∩ T₂).card, ?_, hcard, rfl⟩, fun ⟨p, hpd, hcard, hp⟩ ↦ ?_⟩
    · have hle : (T₁ ∩ T₂).card ≤ d := hT₁_card ▸ Finset.card_le_card Finset.inter_subset_left
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      have h1 : T₁ ∩ T₂ = T₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub : T₁ ⊆ T₂ := h1 ▸ Finset.inter_subset_right
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · refine ⟨?_, hcard⟩
      rintro rfl
      rw [Finset.inter_self, hT₁_card] at hp
      omega
  have hdisj : ((Finset.range d : Set ℕ)).PairwiseDisjoint
      (fun p ↦ (subsetsOfCard n d).filter fun T₂ ↦ (T₁ ∩ T₂).card = p) := by
    intro p₁ _ p₂ _ hp
    rw [Function.onFun, Finset.disjoint_left]
    intro T₂ h₁ h₂
    exact hp ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p < d := Finset.mem_range.mp hp
  let fib := (subsetsOfCard n d).filter fun T₂ ↦ (T₁ ∩ T₂).card = p
  have hconst : ∀ T₂ ∈ fib, F T₂ = g p := fun T₂ hT₂ ↦ by
    obtain ⟨hmem, hinter⟩ := Finset.mem_filter.mp hT₂
    have hne : T₂ ≠ T₁ := by
      rintro rfl
      rw [Finset.inter_self, mem_subsetsOfCard.mp hT₁] at hinter
      omega
    exact hF p hpd T₂ hmem hne hinter
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_fib : fib.card = d.choose p * (n - d).choose (d - p) := by
    dsimp only [fib]
    rw [card_filter_subsetsOfCard_inter_eq hT₁ hpd.le, ite_eq_left hpd.le]
  have hfour : (fourMultinomial n p (d - p) (d - p) : ℝ) =
      (n.choose d : ℝ) * (fib.card : ℝ) := by
    rw [hcard_fib]
    exact_mod_cast fourMultinomial_eq_choose_mul d hpd.le hdn
  rw [hfour, one_div, mul_assoc ((n.choose d : ℝ)) ((fib.card : ℝ)),
    inv_mul_cancel_left₀ hpos_d]

/-- Outer summation over `subsetsLeCard n d` weighted by an exchangeable subset law `Q` for any
cardinality-invariant integrand `F`. -/
private lemma sum_subsetsLeCard_mul_of_exchangeable {n d : ℕ} (hd : d ≤ n)
    {B : Measure ℕ} {Q : Measure (Finset (Fin n))} (hQ : IsExchangeableSubsetLaw n B Q)
    (F : Finset (Fin n) → ℝ) (G : ℕ → ℝ)
    (hFG : ∀ b ≤ d, ∀ T₁ ∈ subsetsOfCard n b, F T₁ = G b) :
    ∑ T₁ ∈ subsetsLeCard n d, Q.real {T₁} * F T₁ =
      ∑ b ∈ Finset.range (d + 1), B.real {b} * G b := by
  rw [subsetsLeCard_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_subsetsOfCard n _)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbd : b ≤ d := Finset.mem_range_succ_iff.mp hb
  have hbn : b ≤ n := le_trans hbd hd
  have hpos_b : (n.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  have hconst : ∀ T₁ ∈ subsetsOfCard n b,
      Q.real {T₁} * F T₁ = (B.real {b} / (n.choose b : ℝ)) * G b := fun T₁ hT₁ ↦ by
    rw [hQ b hbn T₁ hT₁, hFG b hbd T₁ hT₁]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ hpos_b]

/-- Outer summation over `subsetsOfCard n d` weighted by its uniform measure for any constant
integrand `F`. -/
lemma sum_subsetsOfCard_uniform_mul_of_const {n d : ℕ} (hd : d ≤ n)
    (F : Finset (Fin n) → ℝ) (c : ℝ) (hFc : ∀ T₁ ∈ subsetsOfCard n d, F T₁ = c) :
    ∑ T₁ ∈ subsetsOfCard n d,
        (Measure.uniformOfFinset (subsetsOfCard n d)).real {T₁} * F T₁ = c := by
  have hpos_d : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hconst : ∀ T₁ ∈ subsetsOfCard n d,
      (Measure.uniformOfFinset (subsetsOfCard n d)).real {T₁} * F T₁ =
        (n.choose d : ℝ)⁻¹ * c := fun T₁ hT₁ ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
      card_subsetsOfCard, ENNReal.toReal_inv, ENNReal.toReal_natCast, hFc T₁ hT₁]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul,
    mul_inv_cancel_left₀ hpos_d]

/-- Fiberwise target-sum identity for `truncTestFun h` on `(subsetsLeCard n d).erase T₁`: for any
`T₁ ∈ subsetsOfCard n b` with `b ≤ d ≤ n` and `1 ≤ N`, the sum of `N`-th collision-probability
powers over all distinct `T₂ ∈ subsetsLeCard n d` reduces to the 4-part multinomial sum over
`(m, p)`. -/
theorem sum_erase_subsetsLeCard_collisionProb_truncTestFun_pow (h : ℕ) {n d b : ℕ}
    (hbd : b ≤ d) (hdn : d ≤ n) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) {T₁ : Finset (Fin n)}
    (hT₁ : T₁ ∈ subsetsOfCard n b) :
    ∑ T₂ ∈ (subsetsLeCard n d).erase T₁,
        (collisionProb (truncTestFun h) (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N =
      (1 / (n.choose b : ℝ)) *
        ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
          (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N := by
  refine sum_erase_subsetsLeCard_of_profile hbd hdn hT₁ _
    (fun m p ↦ (qNormTrunc h n s b m p) ^ N)
    (by rw [qNormTrunc_diag, zero_pow (by omega)]) ?_
  intro m _ p _ T₂ hT₂ hne hinter
  rw [collisionProb_truncTestFun_eq_qNormTrunc h n s hT₁ hT₂ hinter hne.symm]

/-- Closed-form expression for `gammaStarMin` under `truncTestFun h` on `subsetsLeCard n d` for any
exchangeable target distribution `Q` with size law `B` and uniform constant-weight tests on
`subsetsOfCard n s`. -/
theorem gammaStarMin_truncTestFun_subsetsLeCard (h : ℕ) {n d : ℕ} (hd : d ≤ n) (s : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStarMin (truncTestFun h) (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N) := by
  rw [gammaStarMin_def]
  refine sum_subsetsLeCard_mul_of_exchangeable hd hQ _ _ fun b hbd T₁ hT₁ ↦ ?_
  rw [sum_erase_subsetsLeCard_collisionProb_truncTestFun_pow h hbd hd s hN hT₁]

/-- Uncapped `gammaStar` identity under `truncTestFun h` on `subsetsLeCard n d` for any
exchangeable target distribution `Q` with size law `B` and uniform constant-weight tests on
`subsetsOfCard n s`. -/
theorem gammaStar_truncTestFun_subsetsLeCard (h : ℕ) {n d : ℕ} (hd : d ≤ n) (s : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStar (truncTestFun h) (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N) := by
  rw [gammaStar_def]
  refine sum_subsetsLeCard_mul_of_exchangeable hd hQ _ _ fun b hbd T₁ hT₁ ↦ ?_
  exact sum_erase_subsetsLeCard_collisionProb_truncTestFun_pow h hbd hd s hN hT₁

/-- Non-asymptotic failure probability upper bound for `truncTestFun h` on `subsetsLeCard n d`
under an exchangeable target law `Q` with size law `B` supported on `{0, ..., d}` and uniform
constant-weight tests on `subsetsOfCard n s`. -/
theorem gammaProb_truncTestFun_subsetsLeCard_le (h : ℕ) {n d s N : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (hN : 1 ≤ N) {B : Measure ℕ} [IsProbabilityMeasure B] {Q : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] (hB : ∀ᵐ b ∂B, b ≤ d) (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaProb (truncTestFun h) (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N) := by
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  rw [← gammaStarMin_truncTestFun_subsetsLeCard h hd s hN hQ]
  exact gammaProb_le_gammaStarMin (truncTestFun h) (subsetsLeCard n d) Q
    (hQ.ae_mem_subsetsLeCard hd hB) (Measure.uniformOfFinset (subsetsOfCard n s)) N

/-- Closed-form uncapped `gammaStar` identity for `truncTestFun h` on `subsetsOfCard n d` under
uniform target and constant-weight test distributions. -/
theorem gammaStar_truncTestFun_subsetsOfCard (h : ℕ) {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStar (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      (1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
  rw [gammaStar_def]
  refine sum_subsetsOfCard_uniform_mul_of_const hd _ _ fun T₁ hT₁ ↦ ?_
  refine sum_erase_subsetsOfCard_of_profile hd hT₁ _ _ fun p _ T₂ hT₂ _ hinter ↦ ?_
  have hpair : (T₁, T₂) ∈ targetPairs n d d p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  rw [collisionProb_uniformOfFinset_subsetsOfCard,
    renyiCount_truncTestFun_subsetsOfCard le_rfl hpair]

/-- Closed-form expression for `gammaStarMin` under `truncTestFun h` on `subsetsOfCard n d` for
uniform target and constant-weight test distributions, matching `min 1 (gammaStar ...)`. -/
theorem gammaStarMin_truncTestFun_subsetsOfCard (h : ℕ) {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStarMin (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N) := by
  rw [gammaStarMin_def]
  refine sum_subsetsOfCard_uniform_mul_of_const hd _ _ fun T₁ hT₁ ↦ ?_
  congr 1
  refine sum_erase_subsetsOfCard_of_profile hd hT₁ _ _ fun p _ T₂ hT₂ _ hinter ↦ ?_
  have hpair : (T₁, T₂) ∈ targetPairs n d d p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  rw [collisionProb_uniformOfFinset_subsetsOfCard,
    renyiCount_truncTestFun_subsetsOfCard le_rfl hpair]

lemma gammaStarMin_truncTestFun_subsetsOfCard_eq_min_gammaStar (h : ℕ) {n d : ℕ} (hd : d ≤ n)
    (s N : ℕ) :
    gammaStarMin (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      min 1 (gammaStar (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N) := by
  rw [gammaStarMin_truncTestFun_subsetsOfCard h hd s N,
    gammaStar_truncTestFun_subsetsOfCard h hd s N]

/-- Non-asymptotic failure probability upper bound for `truncTestFun h` on `subsetsOfCard n d`
under uniform target and constant-weight test distributions. -/
theorem gammaProb_truncTestFun_subsetsOfCard_le (h : ℕ) {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (N : ℕ) :
    gammaProb (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N) := by
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  rw [← gammaStarMin_truncTestFun_subsetsOfCard h hd s N]
  exact gammaProb_le_gammaStarMin (truncTestFun h) (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d)
    (Measure.uniformOfFinset (subsetsOfCard n s)) N

/-! ### Unordered target-pair `Sym2` sum evaluations for exact-recovery thresholds -/

/-- Double ordered off-diagonal summation of a symmetric kernel equals twice its sum over unordered
non-diagonal `Sym2` pairs, requiring only `[DecidableEq τ]`. -/
lemma sum_erase_symm_eq_two_mul_sym2_of_decidableEq {τ : Type*} [DecidableEq τ]
    (Tset : Finset τ) (g : τ → τ → ℝ) (hg : ∀ a b, g a b = g b a) :
    (∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, g T₁ T₂) =
      2 * ∑ z ∈ Tset.sym2 with ¬ z.IsDiag, Sym2.lift ⟨g, hg⟩ z := by
  have hoff : (∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, g T₁ T₂) =
      ∑ P ∈ Tset.offDiag, g P.1 P.2 := by
    have hdiag : ∑ P ∈ Tset ×ˢ Tset with P.1 ≠ P.2, g P.1 P.2 =
        ∑ P ∈ Tset.offDiag, g P.1 P.2 := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext P; simp [Finset.mem_offDiag, and_assoc]
    rw [← hdiag, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    have her : Tset.erase T₁ = Tset.filter (T₁ ≠ ·) := by
      ext T₂; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [her, Finset.sum_filter]
  rw [hoff, ← Finset.sum_fiberwise_of_maps_to (t := Tset.sym2.filter (¬ ·.IsDiag))
    (g := fun P : τ × τ ↦ s(P.1, P.2)) ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_filter, Finset.mem_sym2_iff] at hz
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hz.2
      have ha : a ∈ Tset := hz.1 a (Sym2.mem_mk_left a b)
      have hb : b ∈ Tset := hz.1 b (Sym2.mem_mk_right a b)
      have hfib : (Tset.offDiag.filter fun P : τ × τ ↦ s(P.1, P.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq, Sym2.rel_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      have hpne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
      rw [hfib, Finset.sum_pair hpne, hg b a, Sym2.lift_mk]
      ring
  · intro P hP
    rw [Finset.mem_offDiag] at hP
    rw [Finset.mem_filter, Finset.mem_sym2_iff]
    refine ⟨fun x hx ↦ ?_, by simpa [Sym2.mk_isDiag_iff] using hP.2.2⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hP.1
    · exact hP.2.1

/-- Uniform specialization of `gammaStar` requiring only `[DecidableEq τ]` rather than a linear
order on targets. -/
theorem gammaStar_uniform_eq_of_decidableEq {χ τ υ : Type*} [MeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (hne : Tset.Nonempty) (R : Measure χ) (N : ℕ) :
    gammaStar f Tset (Measure.uniformOfFinset Tset) R N =
      (2 / (Tset.card : ℝ)) *
        ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
          Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
            fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z := by
  have hunif : ∀ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} = (Tset.card : ℝ)⁻¹ := by
    intro T₁ hT₁
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [gammaStar_def]
  have hsym := sum_erase_symm_eq_two_mul_sym2_of_decidableEq Tset
    (fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N) (fun T₁ T₂ ↦ by rw [collisionProb_comm])
  have hconst : (∑ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} *
        ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N) =
      (Tset.card : ℝ)⁻¹ * ∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T₁ hT₁ ↦ by rw [hunif T₁ hT₁]
  have hpos : (Tset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [hconst, hsym]
  field_simp [hpos]

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers on `subsetsOfCard n d` in terms of `pairProfileCount`. -/
theorem sym2_sum_collisionProb_truncTestFun_subsetsOfCard (h : ℕ) {n d : ℕ} (hd : d ≤ n)
    (s N : ℕ) :
    (∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb (truncTestFun h)
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
  have hne : (subsetsOfCard n d).Nonempty := subsetsOfCard_nonempty hd
  have hpos_d : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hunif := gammaStar_uniform_eq_of_decidableEq (truncTestFun h) (subsetsOfCard n d) hne
    (Measure.uniformOfFinset (subsetsOfCard n s)) N
  rw [card_subsetsOfCard, gammaStar_truncTestFun_subsetsOfCard h hd s N] at hunif
  have hpair : ∀ p ∈ Finset.range d,
      (fourMultinomial n p (d - p) (d - p) : ℝ) = 2 * (pairProfileCount n d d p : ℝ) := by
    intro p hp
    have hcast := pairProfileCount_cast_real (n := n) le_rfl (Finset.mem_range.mp hp)
    rw [ite_eq_right (lt_irrefl d)] at hcast
    linarith
  have hrew : (∑ p ∈ Finset.range d,
        (fourMultinomial n p (d - p) (d - p) : ℝ) *
          ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N) =
      2 * ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          ((renyiCoeffTrunc h n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hpair p hp]
    ring
  rw [hrew] at hunif
  have h2ne : (2 / (n.choose d : ℝ)) ≠ 0 := div_ne_zero two_ne_zero hpos_d
  apply mul_left_cancel₀ h2ne
  rw [← hunif]
  ring

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers on `subsetsLeCard n d` in terms of `pairProfileCount` and `qNormTrunc`. -/
theorem sym2_sum_collisionProb_truncTestFun_subsetsLeCard (h : ℕ) {n d : ℕ} (hd : d ≤ n) (s : ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ z ∈ (subsetsLeCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb (truncTestFun h)
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        (pairProfileCount n l m p : ℝ) * (qNormTrunc h n s l m p) ^ N := by
  have hsym := sum_erase_symm_eq_two_mul_sym2_of_decidableEq (subsetsLeCard n d)
    (fun T₁ T₂ ↦ (collisionProb (truncTestFun h)
      (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N)
    (fun T₁ T₂ ↦ by rw [collisionProb_comm])
  have hord : (∑ T₁ ∈ subsetsLeCard n d, ∑ T₂ ∈ (subsetsLeCard n d).erase T₁,
      (collisionProb (truncTestFun h)
        (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N) =
      ∑ b ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
        (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N := by
    rw [subsetsLeCard_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_subsetsOfCard n _)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbd : b ≤ d := Finset.mem_range_succ_iff.mp hb
    have hbn : b ≤ n := le_trans hbd hd
    have hpos_b : (n.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
    have hconst : ∀ T₁ ∈ subsetsOfCard n b,
        (∑ T₂ ∈ ((Finset.range (d + 1)).biUnion (subsetsOfCard n)).erase T₁,
          (collisionProb (truncTestFun h)
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N) =
        (1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N :=
      fun T₁ hT₁ ↦ by
        rw [← subsetsLeCard_eq_biUnion]
        exact sum_erase_subsetsLeCard_collisionProb_truncTestFun_pow h hbd hd s hN hT₁
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul, one_div,
      mul_inv_cancel_left₀ hpos_b]
  let F : ℕ → ℕ → ℝ := fun b m ↦ ∑ p ∈ Finset.range (min b m + 1),
    (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormTrunc h n s b m p) ^ N
  have hF_symm : ∀ b m, F b m = F m b := fun b m ↦ by
    dsimp only [F]
    rw [min_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fourMultinomial_comm, qNormTrunc_comm]
  have htri : (∑ b ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F b m) =
      2 * ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1),
        ∑ p ∈ Finset.range (m + 1),
          (pairProfileCount n l m p : ℝ) * (qNormTrunc h n s l m p) ^ N := by
    have hbm_split : ∀ b ∈ Finset.range (d + 1),
        (∑ m ∈ Finset.range (d + 1), F b m) =
          (∑ m ∈ (Finset.range (d + 1)).filter (· < b), F b m) +
            (∑ m ∈ (Finset.range (d + 1)).filter (¬ · < b), F b m) := fun b _ ↦
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_congr rfl hbm_split, Finset.sum_add_distrib]
    have hupper : (∑ b ∈ Finset.range (d + 1),
          ∑ m ∈ (Finset.range (d + 1)).filter (¬ · < b), F b m) =
        (∑ b ∈ Finset.range (d + 1), F b b) +
          ∑ l ∈ Finset.range (d + 1), ∑ m ∈ (Finset.range (d + 1)).filter (· < l), F l m := by
      have hge_split : ∀ b ∈ Finset.range (d + 1),
          (∑ m ∈ (Finset.range (d + 1)).filter (¬ · < b), F b m) =
            F b b + ∑ m ∈ (Finset.range (d + 1)).filter (b < ·), F b m := fun b hb ↦ by
        have hb_mem : b ∈ (Finset.range (d + 1)).filter (¬ · < b) := by simp [hb]
        rw [← Finset.add_sum_erase _ _ hb_mem]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp; omega
      rw [Finset.sum_congr rfl hge_split, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hml <;> simp [hF_symm m l]
    rw [hupper]
    have hlow : ∀ l ∈ Finset.range (d + 1),
        (Finset.range (d + 1)).filter (· < l) = Finset.range l := fun l hl ↦ by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]
      have hld := Finset.mem_range_succ_iff.mp hl
      omega
    have hsum_low : (∑ l ∈ Finset.range (d + 1),
          ∑ m ∈ (Finset.range (d + 1)).filter (· < l), F l m) =
        ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range l, F l m :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hlow l hl]
    rw [hsum_low]
    have hcomb : (∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range l, F l m) +
        ((∑ l ∈ Finset.range (d + 1), F l l) +
          ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range l, F l m) =
        ∑ l ∈ Finset.range (d + 1),
          (2 * (∑ m ∈ Finset.range l, F l m) + F l l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_range_succ, mul_add]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun m hml ↦ ?_
      have hlt : m < l := Finset.mem_range.mp hml
      dsimp only [F]
      rw [min_eq_right hlt.le]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pairProfileCount_of_lt hlt]
    · dsimp only [F]
      rw [min_self, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hp) with hpl | rfl
      · have hcast := pairProfileCount_cast_real (n := n) le_rfl hpl
        rw [ite_eq_right (lt_irrefl l)] at hcast
        rw [hcast]
        ring
      · rw [qNormTrunc_diag, zero_pow (by omega)]
        ring
  linarith

/-! ### Mixed-weight exchangeable test designs -/

/-- Under any exchangeable test law `R` on `Finset (Fin n)` with size law `V`, the pairwise
collision probability decomposes as a `V`-weighted sum of normalized constant-weight Rényi counts
over `0 ≤ s ≤ n`. -/
theorem collisionProb_eq_sum_renyiCount {n : ℕ} {τ υ : Type*} [DecidableEq υ]
    (f : Finset (Fin n) → τ → υ) {V : Measure ℕ} {R : Measure (Finset (Fin n))}
    [IsFiniteMeasure R] (hR : IsExchangeableSubsetLaw n V R) (T₁ T₂ : τ) :
    collisionProb f R T₁ T₂ =
      ∑ s ∈ Finset.range (n + 1),
        (renyiCount f (subsetsOfCard n s) T₁ T₂ : ℝ) * V.real {s} / (n.choose s : ℝ) := by
  let S : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter fun X ↦ f X T₁ = f X T₂
  have hS_coe : (S : Set (Finset (Fin n))) = {X : Finset (Fin n) | f X T₁ = f X T₂} := by
    ext X; simp [S]
  have hS_biU : S = (Finset.range (n + 1)).biUnion
      fun s ↦ (subsetsOfCard n s).filter fun X ↦ f X T₁ = f X T₂ := by
    ext X
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, mem_subsetsOfCard]
    refine ⟨fun hEq ↦ ⟨X.card, ?_, rfl, hEq⟩, fun ⟨_, _, _, hEq⟩ ↦ hEq⟩
    have hle : X.card ≤ n := by simpa using X.card_le_univ
    omega
  have hdisj : ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
      (fun s ↦ (subsetsOfCard n s).filter fun X ↦ f X T₁ = f X T₂) := by
    intro i hi j hj hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_subsetsOfCard n _ hi hj hij)
  rw [collisionProb_def, ← hS_coe, ← sum_measureReal_singleton, hS_biU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : s ≤ n := Finset.mem_range_succ_iff.mp hs
  have hconst : ∀ X ∈ (subsetsOfCard n s).filter (fun X ↦ f X T₁ = f X T₂),
      R.real {X} = V.real {s} / (n.choose s : ℝ) := fun X hX ↦
    hR s hsn X (Finset.mem_filter.mp hX).1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← renyiCount_def, nsmul_eq_mul, mul_div_assoc]

/-- Mixed-weight normalized truncated Rényi collision ratio
$q_{\mathcal{X}, n, l, m, p; \mathbb{V}}$, averaging `qNormTrunc h n s l m p` against
`V.real {s}` over `0 ≤ s ≤ n`. -/
noncomputable def qNormTruncMixed (h n : ℕ) (V : Measure ℕ) (l m p : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), qNormTrunc h n s l m p * V.real {s}

lemma qNormTruncMixed_def (h n : ℕ) (V : Measure ℕ) (l m p : ℕ) :
    qNormTruncMixed h n V l m p =
      ∑ s ∈ Finset.range (n + 1), qNormTrunc h n s l m p * V.real {s} := by rfl

@[simp, grind =]
lemma qNormTruncMixed_diag (h n : ℕ) (V : Measure ℕ) (d : ℕ) :
    qNormTruncMixed h n V d d d = 0 := by
  simp [qNormTruncMixed]

@[simp, grind =]
lemma qNormTruncMixed_dirac {h n s : ℕ} (hs : s ≤ n) (l m p : ℕ) :
    qNormTruncMixed h n (Measure.dirac s) l m p = qNormTrunc h n s l m p := by
  rw [qNormTruncMixed_def, Finset.sum_eq_single s]
  · simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  · intro b _ hbs
    simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete, Ne.symm hbs]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range_succ_iff.mpr hs))

/-- Under an exchangeable test law `R` with size law `V`, the collision probability of two distinct
subsets `T₁` of size `b` and `T₂` of size `m` meeting in `p` elements equals
`qNormTruncMixed h n V b m p`. -/
lemma collisionProb_truncTestFun_eq_qNormTruncMixed (h n : ℕ) {V : Measure ℕ}
    {R : Measure (Finset (Fin n))} [IsFiniteMeasure R] (hR : IsExchangeableSubsetLaw n V R)
    {b m p : ℕ} {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n b)
    (hT₂ : T₂ ∈ subsetsOfCard n m) (hinter : (T₁ ∩ T₂).card = p) (hne : T₁ ≠ T₂) :
    collisionProb (truncTestFun h) R T₁ T₂ = qNormTruncMixed h n V b m p := by
  rw [collisionProb_eq_sum_renyiCount (truncTestFun h) hR, qNormTruncMixed_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcol := collisionProb_truncTestFun_eq_qNormTrunc h n s hT₁ hT₂ hinter hne
  rw [collisionProb_uniformOfFinset_subsetsOfCard] at hcol
  rw [← hcol]
  ring

/-- Mixed-weight extension of the closed-form `gammaStarMin` identity on `subsetsLeCard n d` when
both `Q` and `R` are exchangeable subset distributions. -/
theorem gammaStarMin_truncTestFun_subsetsLeCard_mixed (h : ℕ) {n d : ℕ} (hd : d ≤ n) {N : ℕ}
    (hN : 1 ≤ N) {B V : Measure ℕ} {Q R : Measure (Finset (Fin n))} [IsFiniteMeasure R]
    (hQ : IsExchangeableSubsetLaw n B Q) (hR : IsExchangeableSubsetLaw n V R) :
    gammaStarMin (truncTestFun h) (subsetsLeCard n d) Q R N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) *
              (qNormTruncMixed h n V b m p) ^ N) := by
  rw [gammaStarMin_def]
  refine sum_subsetsLeCard_mul_of_exchangeable hd hQ _ _ fun b hbd T₁ hT₁ ↦ ?_
  congr 1
  refine sum_erase_subsetsLeCard_of_profile hbd hd hT₁ _
    (fun m p ↦ (qNormTruncMixed h n V b m p) ^ N)
    (by rw [qNormTruncMixed_diag, zero_pow (by omega)]) ?_
  intro m _ p _ T₂ hT₂ hne hinter
  rw [collisionProb_truncTestFun_eq_qNormTruncMixed h n hR hT₁ hT₂ hinter hne.symm]

/-- Mixed-weight non-asymptotic failure probability bound on `subsetsLeCard n d` when `Q` and `R`
are exchangeable probability distributions. -/
theorem gammaProb_truncTestFun_subsetsLeCard_mixed_le (h : ℕ) {n d N : ℕ} (hd : d ≤ n)
    (hN : 1 ≤ N) {B V : Measure ℕ} [IsProbabilityMeasure B] {Q R : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (hB : ∀ᵐ b ∂B, b ≤ d)
    (hQ : IsExchangeableSubsetLaw n B Q) (hR : IsExchangeableSubsetLaw n V R) :
    gammaProb (truncTestFun h) (subsetsLeCard n d) Q R N ≤
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) *
              (qNormTruncMixed h n V b m p) ^ N) := by
  rw [← gammaStarMin_truncTestFun_subsetsLeCard_mixed h hd hN hQ hR]
  exact gammaProb_le_gammaStarMin (truncTestFun h) (subsetsLeCard n d) Q
    (hQ.ae_mem_subsetsLeCard hd hB) R N

/-- Mixed-weight extension of the closed-form `gammaStarMin` identity on `subsetsOfCard n d` under
uniform target distribution and an exchangeable test law `R` with size law `V`. -/
theorem gammaStarMin_truncTestFun_subsetsOfCard_mixed (h : ℕ) {n d : ℕ} (hd : d ≤ n)
    {V : Measure ℕ} {R : Measure (Finset (Fin n))} [IsFiniteMeasure R]
    (hR : IsExchangeableSubsetLaw n V R) (N : ℕ) :
    gammaStarMin (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) R N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (qNormTruncMixed h n V d d p) ^ N) := by
  rw [gammaStarMin_def]
  refine sum_subsetsOfCard_uniform_mul_of_const hd _ _ fun T₁ hT₁ ↦ ?_
  congr 1
  refine sum_erase_subsetsOfCard_of_profile hd hT₁ _ _ fun p _ T₂ hT₂ hne hinter ↦ ?_
  rw [collisionProb_truncTestFun_eq_qNormTruncMixed h n hR hT₁ hT₂ hinter hne.symm]

/-- Mixed-weight non-asymptotic failure probability bound on `subsetsOfCard n d` under uniform
target distribution and an exchangeable probability test law `R` with size law `V`. -/
theorem gammaProb_truncTestFun_subsetsOfCard_mixed_le (h : ℕ) {n d : ℕ} (hd : d ≤ n)
    {V : Measure ℕ} {R : Measure (Finset (Fin n))} [IsProbabilityMeasure R]
    (hR : IsExchangeableSubsetLaw n V R) (N : ℕ) :
    gammaProb (truncTestFun h) (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) R N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (qNormTruncMixed h n V d d p) ^ N) := by
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  rw [← gammaStarMin_truncTestFun_subsetsOfCard_mixed h hd hR N]
  exact gammaProb_le_gammaStarMin (truncTestFun h) (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d) R N

end Papers.arxiv_2101_06130
