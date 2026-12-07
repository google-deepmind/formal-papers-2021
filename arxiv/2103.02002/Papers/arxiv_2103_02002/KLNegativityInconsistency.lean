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

public import Papers.arxiv_2103_02002.InformationFunctions

/-!
# Kullback–Leibler Divergence Negativity and Measure Inconsistency

Formalization of Definition 4.1 and Theorem 4.2 of Section 4 (*Negativity and Kirkwood
decomposition inconsistency*) of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`),
under standard Lean axioms.

We formalize consistent and inconsistent finite weight functions (`IsConsistentDist`,
`IsInconsistentDist`) and measures (`IsConsistentMeasure`, `IsInconsistentMeasure`), prove the
marginal invariance of finite-distribution consistency and inconsistency, establish the bridge
between measure consistency and finite singleton-mass consistency, and prove the exact Gibbs lower
bound
$$c \left(\sum_{x \in \alpha} q(x) - 1\right) \le D(p \Vert q), \qquad c = -\frac{1}{\ln 2},$$
showing that negativity of Kullback–Leibler divergence in bits ($D(p \Vert q) < 0$ or
$D_\Omega(X_j; P, Q) < 0$) forces total mass strictly exceeding $1$ and hence inconsistency,
together with an explicit non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2103.02002».IsConsistentDist`, `Papers.«arxiv-2103.02002».IsInconsistentDist`:
  consistency ($\sum_x q(x) = 1$) and inconsistency ($\sum_x q(x) \ne 1$) predicates for real
  weight functions on finite types, together with probability-distribution and marginal invariance
  properties (`isConsistentDist_of_isProbDist`, `isProbDist_of_isConsistentDist`,
  `isConsistentDist_marginalProb_iff`, `isInconsistentDist_marginalProb_iff`).
- `Papers.«arxiv-2103.02002».IsConsistentMeasure`,
  `Papers.«arxiv-2103.02002».IsInconsistentMeasure`: measure-theoretic consistency ($Q(\Omega) = 1$)
  and inconsistency ($Q(\Omega) \ne 1$) predicates, their equivalence with
  `MeasureTheory.IsProbabilityMeasure`, and their equivalence with finite-distribution consistency
  of singleton masses `fun ω ↦ Q.real {ω}`.
- `Papers.«arxiv-2103.02002».infoConst_mul_sum_sub_one_le_klDivBits`,
  `Papers.«arxiv-2103.02002».one_sub_sum_div_log_two_le_klDivBits`: the Gibbs total-mass lower
  bound for discrete Kullback–Leibler divergence in bits.
- `Papers.«arxiv-2103.02002».one_lt_sum_of_klDivBits_lt_zero`,
  `Papers.«arxiv-2103.02002».isInconsistentDist_of_klDivBits_lt_zero`,
  `Papers.«arxiv-2103.02002».not_isProbDist_of_klDivBits_lt_zero`: finite-distribution total-mass
  excess and inconsistency from $D(p \Vert q) < 0$.
- `Papers.«arxiv-2103.02002».one_lt_sum_of_rvKLDivBits_lt_zero`,
  `Papers.«arxiv-2103.02002».isInconsistentDist_of_rvKLDivBits_lt_zero`,
  `Papers.«arxiv-2103.02002».not_isProbDist_of_rvKLDivBits_lt_zero`: discrete random-variable
  pushforward total-mass excess and inconsistency from $D_\Omega(X; p, q) < 0$ on finite `Ω`.
- `Papers.«arxiv-2103.02002».one_lt_measureReal_univ_of_klDivBits_map_lt_zero`,
  `Papers.«arxiv-2103.02002».one_lt_measure_univ_of_klDivBits_map_lt_zero`,
  `Papers.«arxiv-2103.02002».isInconsistentMeasure_of_klDivBits_map_lt_zero`,
  `Papers.«arxiv-2103.02002».exists_inconsistentMeasure_of_klDivBits_map_lt_zero_witness`:
  measure-theoretic total-mass excess ($Q(\Omega) > 1$), inconsistency ($Q(\Omega) \ne 1$), and
  non-vacuity witness from $D_\Omega(X_j; P, Q) < 0$.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 4, Definition 4.1: `IsConsistentDist`, `IsInconsistentDist`, `IsConsistentMeasure`,
  `IsInconsistentMeasure`, `isConsistentMeasure_iff_isConsistentDist_measureReal`,
  `isInconsistentMeasure_iff_isInconsistentDist_measureReal`.
- Section 4, Theorem 4.2 and its proof: `infoConst_mul_sum_sub_one_le_klDivBits`,
  `one_sub_sum_div_log_two_le_klDivBits`, `one_lt_sum_of_klDivBits_lt_zero`,
  `isInconsistentDist_of_klDivBits_lt_zero`, `not_isProbDist_of_klDivBits_lt_zero`,
  `one_lt_sum_of_rvKLDivBits_lt_zero`, `isInconsistentDist_of_rvKLDivBits_lt_zero`,
  `not_isProbDist_of_rvKLDivBits_lt_zero`,
  `one_lt_measureReal_univ_of_klDivBits_map_lt_zero`,
  `one_lt_measure_univ_of_klDivBits_map_lt_zero`,
  `isInconsistentMeasure_of_klDivBits_map_lt_zero`,
  `exists_inconsistentMeasure_of_klDivBits_map_lt_zero_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Consistent and Inconsistent Distributions and Measures -/

section ConsistentAndInconsistent

variable {α Ω ι : Type*} {X : ι → Type*}

/-- A real weight function `q : α → ℝ` on a finite type `α` is *consistent* if its total mass over
`α` equals `1`: $\sum_{x \in \alpha} q(x) = 1$. -/
@[expose] def IsConsistentDist [Fintype α] (q : α → ℝ) : Prop := ∑ x : α, q x = 1

/-- Definitional unfolding of `IsConsistentDist`. -/
lemma isConsistentDist_def [Fintype α] (q : α → ℝ) :
    IsConsistentDist q = (∑ x : α, q x = 1) := rfl

/-- Equivalence characterization of `IsConsistentDist`. -/
@[simp, grind =]
lemma isConsistentDist_iff [Fintype α] {q : α → ℝ} :
    IsConsistentDist q ↔ ∑ x : α, q x = 1 := Iff.rfl

/-- A real weight function `q : α → ℝ` on a finite type `α` is *inconsistent* if its total mass
over `α` does not equal `1`: $\sum_{x \in \alpha} q(x) \ne 1$. -/
@[expose] def IsInconsistentDist [Fintype α] (q : α → ℝ) : Prop := ∑ x : α, q x ≠ 1

/-- Definitional unfolding of `IsInconsistentDist`. -/
lemma isInconsistentDist_def [Fintype α] (q : α → ℝ) :
    IsInconsistentDist q = (∑ x : α, q x ≠ 1) := rfl

/-- Equivalence characterization of `IsInconsistentDist`. -/
@[simp, grind =]
lemma isInconsistentDist_iff [Fintype α] {q : α → ℝ} :
    IsInconsistentDist q ↔ ∑ x : α, q x ≠ 1 := Iff.rfl

/-- A finite weight function is inconsistent if and only if it is not consistent. -/
theorem isInconsistentDist_iff_not_isConsistentDist [Fintype α] {q : α → ℝ} :
    IsInconsistentDist q ↔ ¬ IsConsistentDist q := Iff.rfl

/-- A consistent finite weight function is not inconsistent. -/
theorem not_isInconsistentDist_of_isConsistentDist [Fintype α] {q : α → ℝ}
    (hq : IsConsistentDist q) : ¬ IsInconsistentDist q := not_not.mpr hq

/-- An inconsistent finite weight function is not consistent. -/
theorem not_isConsistentDist_of_isInconsistentDist [Fintype α] {q : α → ℝ}
    (hq : IsInconsistentDist q) : ¬ IsConsistentDist q := hq

/-- Every probability distribution on a finite type is consistent. -/
theorem isConsistentDist_of_isProbDist [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    IsConsistentDist p := hp.sum_eq_one

/-- An inconsistent finite weight function cannot be a probability distribution. -/
theorem not_isProbDist_of_isInconsistentDist [Fintype α] {q : α → ℝ}
    (hq : IsInconsistentDist q) : ¬ IsProbDist q := fun hp ↦ hq hp.sum_eq_one

/-- A non-negative consistent finite weight function is a probability distribution. -/
theorem isProbDist_of_isConsistentDist [Fintype α] {q : α → ℝ}
    (hq_consistent : IsConsistentDist q) (hq_nonneg : ∀ x, 0 ≤ q x) :
    IsProbDist q :=
  isProbDist_iff.mpr ⟨hq_nonneg, hq_consistent⟩

/-- If the total mass of `q` strictly exceeds `1`, then `q` is inconsistent. -/
theorem isInconsistentDist_of_one_lt_sum [Fintype α] {q : α → ℝ}
    (h : 1 < ∑ x : α, q x) : IsInconsistentDist q := h.ne'

/-- If the total mass of `q` is strictly less than `1`, then `q` is inconsistent. -/
theorem isInconsistentDist_of_sum_lt_one [Fintype α] {q : α → ℝ}
    (h : ∑ x : α, q x < 1) : IsInconsistentDist q := h.ne

/-- Marginalizing a weight function `q : (∀ i : ι, X i) → ℝ` onto any coordinate subset `S`
preserves consistency. -/
@[grind =]
theorem isConsistentDist_marginalProb_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (q : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    IsConsistentDist (marginalProb q S) ↔ IsConsistentDist q := by
  simp [IsConsistentDist, sum_marginalProb_eq_sum]

/-- Marginalizing a weight function `q : (∀ i : ι, X i) → ℝ` onto any coordinate subset `S`
preserves inconsistency. -/
@[grind =]
theorem isInconsistentDist_marginalProb_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (q : (∀ i : ι, X i) → ℝ) (S : Finset ι) :
    IsInconsistentDist (marginalProb q S) ↔ IsInconsistentDist q := by
  simp [IsInconsistentDist, sum_marginalProb_eq_sum]

/-- A measure `Q` on a measurable space `Ω` is *consistent* if `Q Set.univ = 1`. -/
@[expose] def IsConsistentMeasure [MeasurableSpace Ω] (Q : Measure Ω) : Prop := Q Set.univ = 1

/-- Definitional unfolding of `IsConsistentMeasure`. -/
lemma isConsistentMeasure_def [MeasurableSpace Ω] (Q : Measure Ω) :
    IsConsistentMeasure Q = (Q Set.univ = 1) := rfl

/-- Equivalence characterization of `IsConsistentMeasure`. -/
@[simp, grind =]
lemma isConsistentMeasure_iff [MeasurableSpace Ω] {Q : Measure Ω} :
    IsConsistentMeasure Q ↔ Q Set.univ = 1 := Iff.rfl

/-- A measure `Q` on a measurable space `Ω` is *inconsistent* if `Q Set.univ ≠ 1`. -/
@[expose] def IsInconsistentMeasure [MeasurableSpace Ω] (Q : Measure Ω) : Prop := Q Set.univ ≠ 1

/-- Definitional unfolding of `IsInconsistentMeasure`. -/
lemma isInconsistentMeasure_def [MeasurableSpace Ω] (Q : Measure Ω) :
    IsInconsistentMeasure Q = (Q Set.univ ≠ 1) := rfl

/-- Equivalence characterization of `IsInconsistentMeasure`. -/
@[simp, grind =]
lemma isInconsistentMeasure_iff [MeasurableSpace Ω] {Q : Measure Ω} :
    IsInconsistentMeasure Q ↔ Q Set.univ ≠ 1 := Iff.rfl

/-- A measure is inconsistent if and only if it is not consistent. -/
theorem isInconsistentMeasure_iff_not_isConsistentMeasure [MeasurableSpace Ω] {Q : Measure Ω} :
    IsInconsistentMeasure Q ↔ ¬ IsConsistentMeasure Q := Iff.rfl

/-- A measure `Q` is consistent if and only if it is a probability measure. -/
theorem isConsistentMeasure_iff_isProbabilityMeasure [MeasurableSpace Ω] (Q : Measure Ω) :
    IsConsistentMeasure Q ↔ IsProbabilityMeasure Q := isProbabilityMeasure_iff.symm

/-- A measure `Q` is inconsistent if and only if it is not a probability measure. -/
theorem isInconsistentMeasure_iff_not_isProbabilityMeasure [MeasurableSpace Ω] (Q : Measure Ω) :
    IsInconsistentMeasure Q ↔ ¬ IsProbabilityMeasure Q := by
  rw [isInconsistentMeasure_iff_not_isConsistentMeasure,
    isConsistentMeasure_iff_isProbabilityMeasure]

/-- On a finite measurable singleton space `Ω`, the sum of singleton real masses `Q.real {ω}`
of a finite measure `Q` equals `Q.real Set.univ`. -/
theorem sum_measureReal_singleton_eq_measureReal_univ [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsFiniteMeasure Q] :
    (∑ ω : Ω, Q.real {ω}) = Q.real Set.univ := by
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top Q _, sum_measure_singleton, Finset.coe_univ]

/-- A finite measure `Q` is consistent if and only if `Q.real Set.univ = 1`. -/
theorem isConsistentMeasure_iff_measureReal_univ_eq_one [MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] :
    IsConsistentMeasure Q ↔ Q.real Set.univ = 1 := by
  rw [isConsistentMeasure_iff, Measure.real]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q Set.univ), h, ENNReal.ofReal_one]

/-- On a finite measurable singleton space `Ω`, a finite measure `Q` is consistent if and only if
its singleton mass function `fun ω ↦ Q.real {ω}` is a consistent distribution. -/
theorem isConsistentMeasure_iff_isConsistentDist_measureReal [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsFiniteMeasure Q] :
    IsConsistentMeasure Q ↔ IsConsistentDist (fun ω ↦ Q.real {ω}) := by
  rw [isConsistentDist_iff, sum_measureReal_singleton_eq_measureReal_univ,
    isConsistentMeasure_iff_measureReal_univ_eq_one]

/-- On a finite measurable singleton space `Ω`, a finite measure `Q` is inconsistent if and only if
its singleton mass function `fun ω ↦ Q.real {ω}` is an inconsistent distribution. -/
theorem isInconsistentMeasure_iff_isInconsistentDist_measureReal [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsFiniteMeasure Q] :
    IsInconsistentMeasure Q ↔ IsInconsistentDist (fun ω ↦ Q.real {ω}) := by
  rw [isInconsistentMeasure_iff_not_isConsistentMeasure,
    isInconsistentDist_iff_not_isConsistentDist,
    isConsistentMeasure_iff_isConsistentDist_measureReal]

end ConsistentAndInconsistent

/-! ### Part 2: Kullback–Leibler Divergence Negativity and Inconsistency -/

section KLDivNegativityAndInconsistency

variable {α Ω : Type*} [Fintype α]

omit [Fintype α] in
/-- Pointwise Gibbs inequality for the logarithmic term in Kullback–Leibler divergence: for any
nonnegative weight functions `p, q : α → ℝ` with `p x ≠ 0 → q x ≠ 0`,
`(if p x = 0 then 0 else p x * Real.log (q x / p x)) ≤ q x - p x`. -/
private lemma ite_mul_log_div_le_sub {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) (x : α) :
    (if p x = 0 then 0 else p x * Real.log (q x / p x)) ≤ q x - p x := by
  split_ifs with hpx
  · simp [hpx, hq x]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hq_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm (hsupp x hpx))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hsimp : p x * (q x / p x - 1) = q x - p x := by
      rw [mul_sub, mul_div_cancel₀ _ hpx, mul_one]
    linarith

/-- **Gibbs total-mass lower bound for Kullback–Leibler divergence in bits**: for any probability
distribution `p : α → ℝ` and any pointwise nonnegative weight function `q : α → ℝ` whose support
contains the support of `p`,
$$c \left(\sum_{x \in \alpha} q(x) - 1\right) \le D(p \Vert q),$$
where $c = -1 / \ln 2$. -/
theorem infoConst_mul_sum_sub_one_le_klDivBits {p q : α → ℝ} (hp : IsProbDist p)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) :
    infoConst * ((∑ x : α, q x) - 1) ≤ klDivBits p q := by
  rw [klDivBits_def]
  have hsum : (∑ x : α, if p x = 0 then 0 else p x * Real.log (q x / p x)) ≤
      (∑ x : α, q x) - 1 := by
    calc (∑ x : α, if p x = 0 then 0 else p x * Real.log (q x / p x))
        ≤ ∑ x : α, (q x - p x) :=
          Finset.sum_le_sum fun x _ ↦ ite_mul_log_div_le_sub hp.nonneg hq hsupp x
      _ = (∑ x : α, q x) - (∑ x : α, p x) := Finset.sum_sub_distrib _ _
      _ = (∑ x : α, q x) - 1 := by rw [hp.sum_eq_one]
  exact mul_le_mul_of_nonpos_left hsum infoConst_lt_zero.le

/-- Equivalent division form of the Gibbs total-mass lower bound:
$$\frac{1 - \sum_{x \in \alpha} q(x)}{\ln 2} \le D(p \Vert q).$$ -/
theorem one_sub_sum_div_log_two_le_klDivBits {p q : α → ℝ} (hp : IsProbDist p)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) :
    (1 - ∑ x : α, q x) / Real.log 2 ≤ klDivBits p q := by
  have h := infoConst_mul_sum_sub_one_le_klDivBits hp hq hsupp
  have heq : infoConst * ((∑ x : α, q x) - 1) = (1 - ∑ x : α, q x) / Real.log 2 := by
    rw [infoConst_def, div_mul_eq_mul_div]; ring
  rwa [← heq]

/-- **Quantitative total-mass excess under negative Kullback–Leibler divergence**: if `p` is a
probability distribution, `q` is pointwise nonnegative with $\mathrm{supp}(p) \subseteq
\mathrm{supp}(q)$, and $D(p \Vert q) < 0$, then $\sum_{x \in \alpha} q(x) > 1$. -/
theorem one_lt_sum_of_klDivBits_lt_zero {p q : α → ℝ} (hp : IsProbDist p)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) (hkl : klDivBits p q < 0) :
    1 < ∑ x : α, q x := by
  have h1 : (1 - ∑ x : α, q x) / Real.log 2 < 0 :=
    (one_sub_sum_div_log_two_le_klDivBits hp hq hsupp).trans_lt hkl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 1 - ∑ x : α, q x < 0 := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (div_nonneg hge hlog2.le) h1
  linarith

/-- **Kullback–Leibler divergence negativity and distribution inconsistency**: if `p` is a
probability distribution, `q` is a pointwise nonnegative weight function with
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, and $D(p \Vert q) < 0$, then `q` is inconsistent
($\sum_{x \in \alpha} q(x) \ne 1$). -/
theorem isInconsistentDist_of_klDivBits_lt_zero {p q : α → ℝ} (hp : IsProbDist p)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) (hkl : klDivBits p q < 0) :
    IsInconsistentDist q :=
  isInconsistentDist_of_one_lt_sum (one_lt_sum_of_klDivBits_lt_zero hp hq hsupp hkl)

/-- Under the hypotheses of `isInconsistentDist_of_klDivBits_lt_zero`, `q` cannot be a probability
distribution. -/
theorem not_isProbDist_of_klDivBits_lt_zero {p q : α → ℝ} (hp : IsProbDist p)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, p x ≠ 0 → q x ≠ 0) (hkl : klDivBits p q < 0) :
    ¬ IsProbDist q :=
  not_isProbDist_of_isInconsistentDist (isInconsistentDist_of_klDivBits_lt_zero hp hq hsupp hkl)

/-- **Random-variable total-mass excess under negative pushforward Kullback–Leibler divergence**:
if `p` is a probability distribution on a finite sample space `Ω`, `q` is pointwise nonnegative
with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, and $D_\Omega(X; p, q) < 0$ for a finite
random variable `X : Ω → α`, then $\sum_{\omega \in \Omega} q(\omega) > 1$. -/
theorem one_lt_sum_of_rvKLDivBits_lt_zero [Fintype Ω] [DecidableEq α] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : ∀ ω, 0 ≤ q ω) (hsupp : ∀ ω, p ω ≠ 0 → q ω ≠ 0) (X : Ω → α)
    (hkl : rvKLDivBits p q X < 0) : 1 < ∑ ω : Ω, q ω := by
  have hsupp_marg : ∀ a : α, rvMarginalProb p X a ≠ 0 → rvMarginalProb q X a ≠ 0 := by
    intro a ha hqa
    apply ha
    rw [rvMarginalProb_def]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    by_contra hpω
    have hqω_pos : 0 < q ω := lt_of_le_of_ne (hq ω) (Ne.symm (hsupp ω hpω))
    have hle : q ω ≤ rvMarginalProb q X a := by
      rw [rvMarginalProb_def]
      exact Finset.single_le_sum (fun ω' _ ↦ hq ω') hω
    linarith
  rw [rvKLDivBits_def] at hkl
  have hlt := one_lt_sum_of_klDivBits_lt_zero (isProbDist_rvMarginalProb hp X)
    (rvMarginalProb_nonneg hq X) hsupp_marg hkl
  rwa [sum_rvMarginalProb_eq_sum] at hlt

/-- **Random-variable Kullback–Leibler divergence negativity and distribution inconsistency**:
if `p` is a probability distribution on a finite sample space `Ω`, `q` is pointwise nonnegative
with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, and $D_\Omega(X; p, q) < 0$ for
`X : Ω → α`, then `q` is inconsistent ($\sum_{\omega \in \Omega} q(\omega) \ne 1$). -/
theorem isInconsistentDist_of_rvKLDivBits_lt_zero [Fintype Ω] [DecidableEq α] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : ∀ ω, 0 ≤ q ω) (hsupp : ∀ ω, p ω ≠ 0 → q ω ≠ 0) (X : Ω → α)
    (hkl : rvKLDivBits p q X < 0) : IsInconsistentDist q :=
  isInconsistentDist_of_one_lt_sum (one_lt_sum_of_rvKLDivBits_lt_zero hp hq hsupp X hkl)

/-- Under the hypotheses of `isInconsistentDist_of_rvKLDivBits_lt_zero`, `q` cannot be a
probability distribution. -/
theorem not_isProbDist_of_rvKLDivBits_lt_zero [Fintype Ω] [DecidableEq α] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : ∀ ω, 0 ≤ q ω) (hsupp : ∀ ω, p ω ≠ 0 → q ω ≠ 0) (X : Ω → α)
    (hkl : rvKLDivBits p q X < 0) : ¬ IsProbDist q :=
  not_isProbDist_of_isInconsistentDist
    (isInconsistentDist_of_rvKLDivBits_lt_zero hp hq hsupp X hkl)

/-- **Measure-theoretic quantitative total-mass excess under negative Kullback–Leibler divergence**:
given a probability space $(\Omega, P)$, a finite measure $Q$ on $\Omega$, and a measurable random
variable $X_j : \Omega \to \alpha$ taking values in a finite measurable singleton space $\alpha$
with $\mathrm{supp}(P_{X_j}) \subseteq \mathrm{supp}(Q_{X_j})$, if
$D_\Omega(X_j; P, Q) < 0$ then $Q(\Omega) > 1$. -/
theorem one_lt_measureReal_univ_of_klDivBits_map_lt_zero [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X_j : Ω → α} (hX : Measurable X_j)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hsupp : ∀ a : α, (P.map X_j).real {a} ≠ 0 → (Q.map X_j).real {a} ≠ 0)
    (hkl : klDivBits (fun a ↦ (P.map X_j).real {a}) (fun a ↦ (Q.map X_j).real {a}) < 0) :
    1 < Q.real Set.univ := by
  have _ : IsProbabilityMeasure (P.map X_j) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsFiniteMeasure (Q.map X_j) := Measure.isFiniteMeasure_map Q X_j
  have hlt := one_lt_sum_of_klDivBits_lt_zero (isProbDist_measureReal (P.map X_j))
    (fun _ ↦ measureReal_nonneg) hsupp hkl
  rw [sum_measureReal_singleton_eq_measureReal_univ (Q.map X_j),
    Measure.real, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ] at hlt
  exact hlt

/-- **Measure-theoretic quantitative total-mass excess in `ℝ≥0∞` under negative Kullback–Leibler
divergence**: for any probability measure `P` and arbitrary measure `Q` on `Ω` (finite or
infinite), if `D_Ω(X_j; P, Q) < 0` on a finite-valued measurable random variable `X_j` with
$\mathrm{supp}(P_{X_j}) \subseteq \mathrm{supp}(Q_{X_j})$, then $1 < Q(\Omega)$. -/
theorem one_lt_measure_univ_of_klDivBits_map_lt_zero [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X_j : Ω → α} (hX : Measurable X_j)
    (P Q : Measure Ω) [IsProbabilityMeasure P]
    (hsupp : ∀ a : α, (P.map X_j).real {a} ≠ 0 → (Q.map X_j).real {a} ≠ 0)
    (hkl : klDivBits (fun a ↦ (P.map X_j).real {a}) (fun a ↦ (Q.map X_j).real {a}) < 0) :
    1 < Q Set.univ := by
  by_cases hfin : Q Set.univ = ⊤
  · rw [hfin]; exact ENNReal.one_lt_top
  · have _ : IsFiniteMeasure Q := ⟨lt_top_iff_ne_top.mpr hfin⟩
    have hlt := one_lt_measureReal_univ_of_klDivBits_map_lt_zero hX P Q hsupp hkl
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr hlt

/-- **Measure-theoretic Kullback–Leibler divergence negativity and inconsistency**: given a
probability space $(\Omega, P)$, an arbitrary measure $Q$ on $\Omega$, and a measurable random
variable $X_j : \Omega \to \alpha$ taking values in a finite measurable singleton space $\alpha$
with $\mathrm{supp}(P_{X_j}) \subseteq \mathrm{supp}(Q_{X_j})$, negativity of the
Kullback–Leibler divergence $D_\Omega(X_j; P, Q) < 0$ implies that $Q$ is inconsistent
($Q(\Omega) \ne 1$). -/
theorem isInconsistentMeasure_of_klDivBits_map_lt_zero [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X_j : Ω → α} (hX : Measurable X_j)
    (P Q : Measure Ω) [IsProbabilityMeasure P]
    (hsupp : ∀ a : α, (P.map X_j).real {a} ≠ 0 → (Q.map X_j).real {a} ≠ 0)
    (hkl : klDivBits (fun a ↦ (P.map X_j).real {a}) (fun a ↦ (Q.map X_j).real {a}) < 0) :
    IsInconsistentMeasure Q :=
  (one_lt_measure_univ_of_klDivBits_map_lt_zero hX P Q hsupp hkl).ne'

/-- Non-vacuity witness for Theorem 4.2 (`one_lt_measure_univ_of_klDivBits_map_lt_zero` and
`isInconsistentMeasure_of_klDivBits_map_lt_zero`): on `Ω = Bool` and `α = Bool` with `X_j = id`,
the uniform probability measure `P` and scaled measure `Q = 2 • P` satisfy all hypotheses and
conclusions (`1 < Q Set.univ` and `IsInconsistentMeasure Q`). -/
theorem exists_inconsistentMeasure_of_klDivBits_map_lt_zero_witness :
    ∃ (P Q : Measure Bool) (X_j : Bool → Bool),
      IsProbabilityMeasure P ∧
      Measurable X_j ∧
      (∀ a : Bool, (P.map X_j).real {a} ≠ 0 → (Q.map X_j).real {a} ≠ 0) ∧
      klDivBits (fun a ↦ (P.map X_j).real {a}) (fun a ↦ (Q.map X_j).real {a}) < 0 ∧
      1 < Q Set.univ ∧
      IsInconsistentMeasure Q := by
  let p : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  let P : Measure Bool := hp.toPMF.toMeasure
  let Q : Measure Bool := (2 : ℝ≥0∞) • P
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  have hX : Measurable (id : Bool → Bool) := measurable_id
  have hP_real : ∀ a : Bool, (P.map id).real {a} = 1 / 2 := fun a ↦ by
    rw [Measure.map_id, Measure.real,
      hp.toPMF.toMeasure_apply_singleton a (measurableSet_singleton a),
      hp.toReal_toPMF_apply]
  have hQ_real : ∀ a : Bool, (Q.map id).real {a} = 1 := fun a ↦ by
    rw [Measure.map_id, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      hp.toPMF.toMeasure_apply_singleton a (measurableSet_singleton a),
      hp.toReal_toPMF_apply]
    simp [p]
  have hsupp : ∀ a : Bool, (P.map id).real {a} ≠ 0 → (Q.map id).real {a} ≠ 0 := fun a _ ↦ by
    rw [hQ_real a]; exact one_ne_zero
  have hkl : klDivBits (fun a ↦ (P.map id).real {a}) (fun a ↦ (Q.map id).real {a}) < 0 := by
    simp_rw [hP_real, hQ_real]
    rw [klDivBits_def, Fintype.sum_bool]
    have hsum : (if (1 / 2 : ℝ) = 0 then 0 else (1 / 2 : ℝ) * Real.log (1 / (1 / 2))) +
        (if (1 / 2 : ℝ) = 0 then 0 else (1 / 2 : ℝ) * Real.log (1 / (1 / 2))) =
        Real.log 2 := by norm_num; ring
    rw [hsum]
    exact mul_neg_of_neg_of_pos infoConst_lt_zero (Real.log_pos (by norm_num))
  exact ⟨P, Q, id, hP, hX, hsupp, hkl,
    one_lt_measure_univ_of_klDivBits_map_lt_zero hX P Q hsupp hkl,
    isInconsistentMeasure_of_klDivBits_map_lt_zero hX P Q hsupp hkl⟩

end KLDivNegativityAndInconsistency

end Papers.arxiv_2103_02002
