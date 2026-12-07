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

public import Papers.arxiv_2103_02002.KirkwoodCounterexamples

/-!
# Kirkwood Superposition Decomposition and Inconsistency

Formalization of the Kirkwood decomposition analysis of Section 4 (Theorem 4.3) and the sign
analysis of Section 2 of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), under
standard Lean axioms.

Building on `KLNegativityInconsistency` (Definition 4.1 and Theorem 4.2),
`KirkwoodSuperposition` (the exact identities $J_n = -D(p \Vert \hat{p})$ and
$I_n = (-1)^n D(p \Vert \hat{p})$), and `KirkwoodCounterexamples` (`borromeanEvenThreeProb` and
`kirkwoodExcessThreeProb`), we establish:
- **Refutation of the literal negative-interaction inconsistency implication**:
  `not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  derived from `borromeanEvenThreeProb` where $J_3(p) = I_3(p) = -1 < 0$,
  $D(p \Vert \hat{p}) = +1$, and $\hat{p}(x) = 1/8$ ($\sum_x \hat{p}(x) = 1$).
- **Total-mass excess under $J_n > 0$**: whenever $J_n(p) > 0$ (equivalently
  $D(p \Vert \hat{p}) < 0$), the Gibbs lower bound forces $\sum_x \hat{p}(x) > 1$, so $\hat{p}$
  and every marginal $\hat{p}_K$ are inconsistent, and there exists $x$ with $p(x) > 0$ and
  $\hat{p}(x) > p(x)$; witnessed by `kirkwoodExcessThreeProb` with $\sum_x \hat{p}(x) = 35/27$.
- **Kirkwood factorization obstruction under $J_n < 0$**: whenever $J_n(p) < 0$, $p$ cannot
  satisfy $p = \hat{p}$, no Kirkwood-factorized distribution sharing all proper marginals can
  equal $p$, and there exists $x$ with $p(x) > 0$ and $\hat{p}(x) < p(x)$.
- **Support-restricted Kirkwood inconsistency**: whenever $J_n(p) < 0$ and $\hat{p} \le p$ on
  $\mathrm{supp}(p)$, the support-restricted Kirkwood measure has total mass strictly less than $1$
  ($1/2$ for `borromeanEvenThreeProb`), while whenever $J_n(p) > 0$, it has total mass strictly
  greater than $1$, and is therefore inconsistent in both regimes.

## Main declarations

- `not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  `not_forall_gt_two_isProbDist_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`:
  refutations of the universal claim that $J_3(p) < 0$ (and $J_n(p) < 0$ for all $n > 2$)
  implies inconsistency of $\hat{p}$.
- `Papers.«arxiv-2103.02002».infoConst_mul_sum_kirkwoodApprox_sub_one_le_neg_interactionInfoBits`,
  `Papers.«arxiv-2103.02002».one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos`,
  `Papers.«arxiv-2103.02002».isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos`,
  `Papers.«arxiv-2103.02002».not_isProbDist_kirkwoodApprox_of_interactionInfoBits_pos`,
  `isInconsistentDist_marginalProb_kirkwoodApprox_of_interactionInfoBits_pos`,
  `Papers.«arxiv-2103.02002».exists_gt_kirkwoodApprox_of_interactionInfoBits_pos`,
  `exists_inconsistent_kirkwoodApprox_of_interactionInfoBits_pos_witness`:
  first sharp repaired Kirkwood inconsistency theorem under $J_n > 0$.
- `Papers.«arxiv-2103.02002».IsKirkwoodFactorized`,
  `Papers.«arxiv-2103.02002».HasSameProperMarginals`,
  `Papers.«arxiv-2103.02002».kirkwoodApprox_congr_of_hasSameProperMarginals`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_eq_zero_of_isKirkwoodFactorized`,
  `Papers.«arxiv-2103.02002».ne_kirkwoodApprox_of_interactionInfoBits_ne_zero`,
  `Papers.«arxiv-2103.02002».ne_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
  `Papers.«arxiv-2103.02002».not_isKirkwoodFactorized_of_interactionInfoBits_lt_zero`,
  `eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals`,
  `not_exists_kirkwoodFactorized_with_same_proper_marginals_eq_of_interactionInfoBits_lt_zero`,
  `Papers.«arxiv-2103.02002».exists_lt_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
  `Papers.«arxiv-2103.02002».exists_isKirkwoodFactorized_witness`,
  `Papers.«arxiv-2103.02002».exists_kirkwoodFactorized_with_same_proper_marginals_witness`:
  second sharp repaired theorem on Kirkwood factorization obstruction under $J_n < 0$.
- `Papers.«arxiv-2103.02002».supportRestrictedKirkwood`,
  `Papers.«arxiv-2103.02002».klDivBits_supportRestrictedKirkwood`,
  `Papers.«arxiv-2103.02002».one_lt_sum_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `Papers.«arxiv-2103.02002».sum_supportRestrictedKirkwood_lt_one_of_interactionInfoBits_lt_zero`,
  `isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
  `isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
  `Papers.«arxiv-2103.02002».sum_supportRestrictedKirkwood_borromeanEvenThreeProb`,
  `Papers.«arxiv-2103.02002».isInconsistentDist_supportRestrictedKirkwood_borromeanEvenThreeProb`,
  `Papers.«arxiv-2103.02002».exists_inconsistent_supportRestrictedKirkwood_lt_zero_witness`:
  third sharp repaired theorem on support-restricted Kirkwood inconsistency under $J_n > 0$ and
  $J_n < 0$.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 2, lines 89 and 93 (sign identities for $J_n$ and $I_n$ vs. $D(p \Vert \hat{p})$ and
  vanishing condition $J_n = 0 \implies p = \hat{p}$):
  `exists_probDist_fin_three_interactionInfoBits_ne_klDivBits_kirkwoodApprox`,
  `exists_probDist_fin_three_interactionInfoBits_eq_zero_and_ne_kirkwoodApprox`.
- Section 4, Theorem 4.3 and its proof (lines 223–237):
  `not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  `not_forall_gt_two_isProbDist_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox`,
  `infoConst_mul_sum_kirkwoodApprox_sub_one_le_neg_interactionInfoBits`,
  `one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos`,
  `isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos`,
  `not_isProbDist_kirkwoodApprox_of_interactionInfoBits_pos`,
  `isInconsistentDist_marginalProb_kirkwoodApprox_of_interactionInfoBits_pos`,
  `exists_gt_kirkwoodApprox_of_interactionInfoBits_pos`,
  `exists_inconsistent_kirkwoodApprox_of_interactionInfoBits_pos_witness`,
  `IsKirkwoodFactorized`, `HasSameProperMarginals`,
  `ne_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
  `eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals`,
  `not_exists_kirkwoodFactorized_with_same_proper_marginals_eq_of_interactionInfoBits_lt_zero`,
  `exists_lt_kirkwoodApprox_of_interactionInfoBits_lt_zero`,
  `exists_isKirkwoodFactorized_witness`,
  `exists_kirkwoodFactorized_with_same_proper_marginals_witness`, `supportRestrictedKirkwood`,
  `one_lt_sum_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `sum_supportRestrictedKirkwood_lt_one_of_interactionInfoBits_lt_zero`,
  `isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
  `isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_pos`,
  `isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero`,
  `exists_inconsistent_supportRestrictedKirkwood_lt_zero_witness`.

## Formalization Notes

In Section 2 (lines 89 and 93) and Section 4, Theorem 4.3 (lines 223–237) of
`arXiv:2103.02002v3`, two sign-and-expectation discrepancies occur under the paper's standing
definitions $J_n = (-1)^{n-1} I_n$ and $D(p \Vert q) = c \sum_x p(x) \ln(q(x)/p(x))$ with
$c = -1/\ln 2 < 0$ (see `Papers/arxiv-2103.02002/README.md`, `## Formalization Notes`):
1. The exact identities are $J_n = -D(p \Vert \hat{p})$ and $I_n = (-1)^n D(p \Vert \hat{p})$
   rather than $J_n = D(p \Vert \hat{p})$ or $I_n = D(p \Vert \hat{p})$, as witnessed on
   `borromeanEvenThreeProb` (in `KirkwoodCounterexamples.lean`) where $J_3 = I_3 = -1$ while
   $D(p \Vert \hat{p}) = +1$ and $\hat{p}(x) = 1/8$ has total mass $\sum_x \hat{p}(x) = 1$,
   and moreover $J_3 = 0$ does not force $p = \hat{p}$ when $\hat{p}$ is not normalized.
2. Deducing pointwise $\hat{p}(x)/p(x) > 1$ from the expectation $J_n$ holds at least at one state
   in the support of $p$, while total-mass excess $\sum_x \hat{p}(x) > 1$ follows from the Gibbs
   lower bound whenever $J_n > 0$ (i.e., $D(p \Vert \hat{p}) < 0$). When $J_n < 0$, $p$ instead
   cannot be Kirkwood-factorized ($p \ne \hat{p}$), and whenever $\hat{p} \le p$ on
   $\mathrm{supp}(p)$, its support-restricted Kirkwood measure has total mass strictly less than
   $1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Refutation of Literal Kirkwood Inconsistency under $J_n < 0$ -/

/-- **Refutation of literal Kirkwood total-mass inconsistency under $J_n < 0$**: it is false that
every probability distribution `p` on `Fin 3 → Bool` with $J_3(p) < 0$ has an inconsistent Kirkwood
superposition approximation $\hat{p}$. -/
theorem not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox :
    ¬ (∀ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p → interactionInfoBits p < 0 → IsInconsistentDist (kirkwoodApprox p)) := by
  intro hall
  rcases exists_probDist_fin_three_interactionInfoBits_neg_and_isConsistentDist_kirkwoodApprox with
    ⟨_, p, hp, hJ, hcons, _⟩
  exact not_isInconsistentDist_of_isConsistentDist hcons (hall p hp hJ)

/-- **Universal-dimension refutation of literal Theorem 4.3 under $J_n < 0$**: it is false that
for every $n > 2$, every probability distribution `p` on `Fin n → Bool` with $J_n(p) < 0$ has an
inconsistent Kirkwood superposition approximation $\hat{p}$. -/
theorem not_forall_gt_two_isProbDist_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox :
    ¬ (∀ (n : ℕ), 2 < n → ∀ p : (Fin n → Bool) → ℝ,
      IsProbDist p → interactionInfoBits p < 0 → IsInconsistentDist (kirkwoodApprox p)) := by
  intro hall
  exact not_forall_isProbDist_fin_three_interactionInfoBits_neg_imp_inconsistent_kirkwoodApprox
    (hall 3 (by decide))

/-! ### Part 2: First Sharp Repaired Theorem (Kirkwood Inconsistency under $J_n > 0$) -/

section RepairedKirkwoodInconsistencyPos

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- For any pointwise nonnegative weight function `p`, the support of `p` is contained in the
support of `kirkwoodApprox p`. -/
theorem kirkwoodApprox_ne_zero_of_ne_zero {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {x : ∀ i : ι, X i} (hpx : p x ≠ 0) : kirkwoodApprox p x ≠ 0 :=
  (kirkwoodApprox_pos_of_pos hp (lt_of_le_of_ne (hp x) (Ne.symm hpx))).ne'

/-- **Gibbs lower bound for the Kirkwood superposition approximation**: on a nonempty coordinate
index set `ι` and for any probability distribution `p : (∀ i : ι, X i) → ℝ`,
$$c \left(\sum_x \hat{p}(x) - 1\right) \le -J_n(p) = D(p \Vert \hat{p}).$$ -/
theorem infoConst_mul_sum_kirkwoodApprox_sub_one_le_neg_interactionInfoBits [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) :
    infoConst * ((∑ x : (∀ i : ι, X i), kirkwoodApprox p x) - 1) ≤ -interactionInfoBits p := by
  rw [← klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits hp.nonneg]
  exact infoConst_mul_sum_sub_one_le_klDivBits hp (kirkwoodApprox_nonneg hp.nonneg)
    (fun _ ↦ kirkwoodApprox_ne_zero_of_ne_zero hp.nonneg)

/-- **First sharp repaired Kirkwood total-mass excess theorem**: on a nonempty coordinate index set
`ι`, if `p` is a probability distribution with $J_n(p) > 0$ (equivalently
$D(p \Vert \hat{p}) < 0$, or negative interaction information under the Jakulin–Bratko sign
convention), then $\sum_x \hat{p}(x) > 1$. -/
theorem one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    1 < ∑ x : (∀ i : ι, X i), kirkwoodApprox p x := by
  apply one_lt_sum_of_klDivBits_lt_zero hp (kirkwoodApprox_nonneg hp.nonneg)
    (fun _ ↦ kirkwoodApprox_ne_zero_of_ne_zero hp.nonneg)
  rw [klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits hp.nonneg]
  linarith

/-- **First sharp repaired Kirkwood decomposition inconsistency theorem**: on a nonempty coordinate
index set `ι`, if `p` is a probability distribution with $J_n(p) > 0$ (equivalently
$D(p \Vert \hat{p}) < 0$), then the Kirkwood superposition approximation $\hat{p}$ is inconsistent
($\sum_x \hat{p}(x) \ne 1$). -/
theorem isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    IsInconsistentDist (kirkwoodApprox p) :=
  isInconsistentDist_of_one_lt_sum (one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos hp hJ)

/-- Under $J_n(p) > 0$, the Kirkwood superposition approximation $\hat{p}$ cannot be a probability
distribution. -/
theorem not_isProbDist_kirkwoodApprox_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    ¬ IsProbDist (kirkwoodApprox p) :=
  not_isProbDist_of_isInconsistentDist
    (isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos hp hJ)

/-- **Marginal subspace inconsistency of the Kirkwood decomposition under $J_n(p) > 0$**: for every
coordinate subset $K \subseteq \iota$, the marginalized Kirkwood distribution $\hat{p}_K$ has total
mass strictly greater than $1$ and is therefore inconsistent. -/
theorem isInconsistentDist_marginalProb_kirkwoodApprox_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p)
    (K : Finset ι) :
    IsInconsistentDist (marginalProb (kirkwoodApprox p) K) := by
  rw [isInconsistentDist_marginalProb_iff]
  exact isInconsistentDist_kirkwoodApprox_of_interactionInfoBits_pos hp hJ

/-- **Pointwise Kirkwood ratio excess witness under $J_n(p) > 0$**: if `p` is a probability
distribution with $J_n(p) > 0$, then there exists at least one configuration $x$ in the support of
$p$ ($p(x) > 0$) where $\hat{p}(x) > p(x)$ and $\hat{p}(x) / p(x) > 1$. -/
theorem exists_gt_kirkwoodApprox_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    ∃ x : (∀ i : ι, X i), 0 < p x ∧ p x < kirkwoodApprox p x ∧ 1 < kirkwoodApprox p x / p x := by
  have hkl : klDivBits p (kirkwoodApprox p) < 0 := by
    rw [klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits hp.nonneg]; linarith
  by_contra hnot
  have hall : ∀ x : (∀ i : ι, X i),
      (if p x = 0 then 0 else p x * Real.log (kirkwoodApprox p x / p x)) ≤ 0 := fun x ↦ by
    split_ifs with hpx
    · rfl
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hk_pos : 0 < kirkwoodApprox p x := kirkwoodApprox_pos_of_pos hp.nonneg hp_pos
      have hle : kirkwoodApprox p x ≤ p x := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨x, hp_pos, hlt, (one_lt_div hp_pos).mpr hlt⟩
      have hdiv_le : kirkwoodApprox p x / p x ≤ 1 := (div_le_one hp_pos).mpr hle
      exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le
        (Real.log_nonpos (div_pos hk_pos hp_pos).le hdiv_le)
  have hsum_nonpos : (∑ x : (∀ i : ι, X i),
      if p x = 0 then 0 else p x * Real.log (kirkwoodApprox p x / p x)) ≤ 0 :=
    Finset.sum_nonpos fun x _ ↦ hall x
  have hkl_nonneg : 0 ≤ klDivBits p (kirkwoodApprox p) := by
    rw [klDivBits_def]
    exact mul_nonneg_of_nonpos_of_nonpos infoConst_lt_zero.le hsum_nonpos
  linarith

/-- Non-vacuity witness for the first sharp repaired Kirkwood inconsistency theorem under
$J_n > 0$: `kirkwoodExcessThreeProb` is a valid probability distribution on `Fin 3 → Bool`
satisfying `0 < interactionInfoBits p`, total Kirkwood mass strictly greater than $1$,
inconsistency of $\hat{p}$, and inconsistency of every marginal $\hat{p}_K$. -/
theorem exists_inconsistent_kirkwoodApprox_of_interactionInfoBits_pos_witness :
    ∃ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧
      0 < interactionInfoBits p ∧
      1 < (∑ x : Fin 3 → Bool, kirkwoodApprox p x) ∧
      IsInconsistentDist (kirkwoodApprox p) ∧
      (∀ K : Finset (Fin 3), IsInconsistentDist (marginalProb (kirkwoodApprox p) K)) :=
  ⟨kirkwoodExcessThreeProb,
    isProbDist_kirkwoodExcessThreeProb,
    interactionInfoBits_kirkwoodExcessThreeProb_pos,
    one_lt_sum_kirkwoodApprox_of_interactionInfoBits_pos
      isProbDist_kirkwoodExcessThreeProb interactionInfoBits_kirkwoodExcessThreeProb_pos,
    isInconsistentDist_kirkwoodApprox_kirkwoodExcessThreeProb,
    isInconsistentDist_marginalProb_kirkwoodApprox_of_interactionInfoBits_pos
      isProbDist_kirkwoodExcessThreeProb interactionInfoBits_kirkwoodExcessThreeProb_pos⟩

end RepairedKirkwoodInconsistencyPos

/-! ### Part 3: Second Sharp Repaired Theorem (Kirkwood Factorization Obstruction) -/

section RepairedKirkwoodFactorizationObstruction

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A distribution `q : (∀ i : ι, X i) → ℝ` *follows the Kirkwood superposition factorization* if
it coincides pointwise with its Kirkwood superposition approximation: $q = \hat{q}$. -/
@[expose] def IsKirkwoodFactorized (q : (∀ i : ι, X i) → ℝ) : Prop := q = kirkwoodApprox q

/-- Definitional unfolding of `IsKirkwoodFactorized`. -/
lemma isKirkwoodFactorized_def (q : (∀ i : ι, X i) → ℝ) :
    IsKirkwoodFactorized q = (q = kirkwoodApprox q) := rfl

/-- Equivalence characterization of `IsKirkwoodFactorized`. -/
@[simp, grind =]
lemma isKirkwoodFactorized_iff {q : (∀ i : ι, X i) → ℝ} :
    IsKirkwoodFactorized q ↔ q = kirkwoodApprox q := Iff.rfl

/-- Two distributions `p, q : (∀ i : ι, X i) → ℝ` *share all proper lower-order marginals* if
$q_K = p_K$ for every proper coordinate subset $K \subsetneq \iota$. -/
@[expose] def HasSameProperMarginals (p q : (∀ i : ι, X i) → ℝ) : Prop :=
  ∀ K : Finset ι, K ≠ Finset.univ → marginalProb q K = marginalProb p K

/-- Definitional unfolding of `HasSameProperMarginals`. -/
lemma hasSameProperMarginals_def (p q : (∀ i : ι, X i) → ℝ) :
    HasSameProperMarginals p q =
      (∀ K : Finset ι, K ≠ Finset.univ → marginalProb q K = marginalProb p K) := rfl

/-- Equivalence characterization of `HasSameProperMarginals`. -/
@[simp, grind =]
lemma hasSameProperMarginals_iff {p q : (∀ i : ι, X i) → ℝ} :
    HasSameProperMarginals p q ↔
      ∀ K : Finset ι, K ≠ Finset.univ → marginalProb q K = marginalProb p K := Iff.rfl

/-- The Kirkwood superposition approximation depends only on proper coordinate marginals
($K \subsetneq \iota$): if `p` and `q` share all proper lower-order marginals, then
$\hat{q} = \hat{p}$. -/
theorem kirkwoodApprox_congr_of_hasSameProperMarginals {p q : (∀ i : ι, X i) → ℝ}
    (h : HasSameProperMarginals p q) :
    kirkwoodApprox q = kirkwoodApprox p := by
  ext x; rw [kirkwoodApprox_def, kirkwoodApprox_def]; congr 1
  · refine Finset.prod_congr rfl fun S hS ↦ ?_; rw [h S (Finset.mem_filter.mp hS).2.1]
  · refine Finset.prod_congr rfl fun S hS ↦ ?_; rw [h S (Finset.mem_filter.mp hS).2.1]

/-- Any pointwise nonnegative distribution `p` that satisfies the Kirkwood superposition
factorization $p = \hat{p}$ has vanishing interaction information $J_n(p) = 0$. -/
theorem interactionInfoBits_eq_zero_of_isKirkwoodFactorized [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (hK : IsKirkwoodFactorized p) :
    interactionInfoBits p = 0 := by
  rw [interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox hp, ← hK, klDivBits_self, neg_zero]

/-- If $J_n(p) \ne 0$ for a pointwise nonnegative distribution `p`, then `p` cannot follow the
Kirkwood superposition factorization ($p \ne \hat{p}$). -/
theorem ne_kirkwoodApprox_of_interactionInfoBits_ne_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (hJ : interactionInfoBits p ≠ 0) :
    p ≠ kirkwoodApprox p :=
  fun hK ↦ hJ (interactionInfoBits_eq_zero_of_isKirkwoodFactorized hp hK)

/-- **Second sharp repaired theorem (Kirkwood factorization obstruction under $J_n(p) < 0$)**: if
`p` is a pointwise nonnegative distribution with $J_n(p) < 0$, then `p` cannot follow the Kirkwood
superposition factorization ($p \ne \hat{p}$). -/
theorem ne_kirkwoodApprox_of_interactionInfoBits_lt_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (hJ : interactionInfoBits p < 0) :
    p ≠ kirkwoodApprox p :=
  ne_kirkwoodApprox_of_interactionInfoBits_ne_zero hp hJ.ne

/-- Equivalent form of `ne_kirkwoodApprox_of_interactionInfoBits_lt_zero` in terms of
`IsKirkwoodFactorized`. -/
theorem not_isKirkwoodFactorized_of_interactionInfoBits_lt_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (hJ : interactionInfoBits p < 0) :
    ¬ IsKirkwoodFactorized p :=
  ne_kirkwoodApprox_of_interactionInfoBits_lt_zero hp hJ

/-- **Kirkwood-factorized distributions sharing proper marginals cannot match `p` when
$J_n(p) < 0$**: if `p` is pointwise nonnegative with $J_n(p) < 0$, and `q` is Kirkwood-factorized
with `HasSameProperMarginals p q`, then `q = kirkwoodApprox p` and `q ≠ p`. -/
theorem eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals [Nonempty ι]
    {p q : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x) (hJ : interactionInfoBits p < 0)
    (hK : IsKirkwoodFactorized q) (hmarg : HasSameProperMarginals p q) :
    q = kirkwoodApprox p ∧ q ≠ p := by
  have hq : q = kirkwoodApprox p := by
    rw [isKirkwoodFactorized_iff.mp hK, kirkwoodApprox_congr_of_hasSameProperMarginals hmarg]
  exact ⟨hq, hq ▸ (ne_kirkwoodApprox_of_interactionInfoBits_lt_zero hp hJ).symm⟩

/-- **No Kirkwood-factorized distribution with the same proper marginals can reproduce a
distribution with $J_n(p) < 0$**: if $J_n(p) < 0$, then any distribution `q` satisfying
`IsKirkwoodFactorized q` and `HasSameProperMarginals p q` satisfies $q = \hat{p} \ne p$. -/
theorem not_exists_kirkwoodFactorized_with_same_proper_marginals_eq_of_interactionInfoBits_lt_zero
    [Nonempty ι] {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hJ : interactionInfoBits p < 0) :
    ¬ ∃ q : (∀ i : ι, X i) → ℝ,
        IsKirkwoodFactorized q ∧ HasSameProperMarginals p q ∧ q = p := by
  rintro ⟨q, hK, _, rfl⟩
  exact not_isKirkwoodFactorized_of_interactionInfoBits_lt_zero hp hJ hK

/-- **Pointwise Kirkwood deficiency witness under $J_n(p) < 0$**: if `p` is a probability
distribution with $J_n(p) < 0$, then $D(p \Vert \hat{p}) > 0$ and there exists at least one
configuration $x$ in the support of $p$ ($p(x) > 0$) where $\hat{p}(x) < p(x)$ and
$\hat{p}(x) / p(x) < 1$. -/
theorem exists_lt_kirkwoodApprox_of_interactionInfoBits_lt_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : interactionInfoBits p < 0) :
    0 < klDivBits p (kirkwoodApprox p) ∧
      ∃ x : (∀ i : ι, X i),
        0 < p x ∧ kirkwoodApprox p x < p x ∧ kirkwoodApprox p x / p x < 1 := by
  have hkl : 0 < klDivBits p (kirkwoodApprox p) := by
    rw [klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits hp.nonneg]; linarith
  refine ⟨hkl, ?_⟩
  by_contra hnot
  have hall : ∀ x : (∀ i : ι, X i),
      0 ≤ (if p x = 0 then 0 else p x * Real.log (kirkwoodApprox p x / p x)) := fun x ↦ by
    split_ifs with hpx
    · rfl
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hle : p x ≤ kirkwoodApprox p x := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨x, hp_pos, hlt, (div_lt_one hp_pos).mpr hlt⟩
      have hdiv_ge : 1 ≤ kirkwoodApprox p x / p x := (one_le_div hp_pos).mpr hle
      exact mul_nonneg hp_pos.le (Real.log_nonneg hdiv_ge)
  have hsum_nonneg : 0 ≤ (∑ x : (∀ i : ι, X i),
      if p x = 0 then 0 else p x * Real.log (kirkwoodApprox p x / p x)) :=
    Finset.sum_nonneg fun x _ ↦ hall x
  have hkl_nonpos : klDivBits p (kirkwoodApprox p) ≤ 0 := by
    rw [klDivBits_def]
    exact mul_nonpos_of_nonpos_of_nonneg infoConst_lt_zero.le hsum_nonneg
  linarith

private lemma isProbDist_uniformThreeBool :
    IsProbDist (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  rw [sum_fin_three_bool]; norm_num

private lemma marginalProb_singleton_uniformThreeBool (i : Fin 3) (x : Fin 3 → Bool) :
    marginalProb (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) {i} (Finset.restrict {i} x) = 1 / 2 := by
  fin_cases i <;>
  · revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
    cases b0 <;> cases b1 <;> cases b2 <;>
    · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
      norm_num [Finset.restrict, funext_iff]

private lemma marginalProb_pair_uniformThreeBool {i j : Fin 3} (hij : i ≠ j)
    (x : Fin 3 → Bool) :
    marginalProb (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) {i, j} (Finset.restrict {i, j} x) =
      1 / 4 := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
  · revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
    cases b0 <;> cases b1 <;> cases b2 <;>
    · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
      norm_num [Finset.restrict, funext_iff]

private lemma isKirkwoodFactorized_uniformThreeBool :
    IsKirkwoodFactorized (fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8) := by
  rw [isKirkwoodFactorized_iff]; ext x
  rw [kirkwoodApprox_fin_three,
    marginalProb_pair_uniformThreeBool (by decide : (0 : Fin 3) ≠ 1),
    marginalProb_pair_uniformThreeBool (by decide : (0 : Fin 3) ≠ 2),
    marginalProb_pair_uniformThreeBool (by decide : (1 : Fin 3) ≠ 2),
    marginalProb_singleton_uniformThreeBool 0,
    marginalProb_singleton_uniformThreeBool 1,
    marginalProb_singleton_uniformThreeBool 2]
  norm_num

/-- Non-vacuity witness for `IsKirkwoodFactorized` and
`interactionInfoBits_eq_zero_of_isKirkwoodFactorized`: the uniform distribution
`fun _ : Fin 3 → Bool ↦ (1 : ℝ) / 8` is a probability distribution satisfying `IsKirkwoodFactorized`
and `interactionInfoBits p = 0`. -/
theorem exists_isKirkwoodFactorized_witness :
    ∃ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧
      IsKirkwoodFactorized p ∧
      interactionInfoBits p = 0 :=
  ⟨fun _ ↦ 1 / 8, isProbDist_uniformThreeBool, isKirkwoodFactorized_uniformThreeBool,
    interactionInfoBits_eq_zero_of_isKirkwoodFactorized
      isProbDist_uniformThreeBool.nonneg isKirkwoodFactorized_uniformThreeBool⟩

/-- Non-vacuity witness for
`eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals`:
`borromeanEvenThreeProb` ($J_3 = -1 < 0$) and the uniform distribution
`q := fun _ : Fin 3 → Bool ↦ 1 / 8` satisfy `IsProbDist p`, `interactionInfoBits p < 0`,
`IsProbDist q`, `IsKirkwoodFactorized q`, `HasSameProperMarginals p q`, `q = kirkwoodApprox p`,
and `q ≠ p`. -/
theorem exists_kirkwoodFactorized_with_same_proper_marginals_witness :
    ∃ p q : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧
      interactionInfoBits p < 0 ∧
      IsProbDist q ∧
      IsKirkwoodFactorized q ∧
      HasSameProperMarginals p q ∧
      q = kirkwoodApprox p ∧
      q ≠ p := by
  let q : (Fin 3 → Bool) → ℝ := fun _ ↦ (1 : ℝ) / 8
  have hmarg : HasSameProperMarginals borromeanEvenThreeProb q := by
    intro K hKuniv
    have hKlt : K.card < 3 := by
      have hle : K.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ K
      rw [Fintype.card_fin] at hle
      exact lt_of_le_of_ne hle fun hEq ↦ hKuniv (Finset.eq_univ_of_card K (by simpa using hEq))
    interval_cases hcard : K.card
    · obtain rfl := Finset.card_eq_zero.mp hcard
      ext x₀
      rw [marginalProb_empty, marginalProb_empty, isProbDist_borromeanEvenThreeProb.sum_eq_one,
        isProbDist_uniformThreeBool.sum_eq_one]
    · rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
      ext xS
      let x : Fin 3 → Bool := fun _ ↦ xS ⟨i, Finset.mem_singleton_self i⟩
      have hx : Finset.restrict {i} x = xS := by
        ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
      rw [← hx, marginalProb_singleton_uniformThreeBool,
        marginalProb_singleton_borromeanEvenThreeProb]
    · have hK_cases : K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} := by
        rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
          | exact Or.inl (Finset.pair_comm _ _)
          | exact Or.inr (Or.inl (Finset.pair_comm _ _))
          | exact Or.inr (Or.inr (Finset.pair_comm _ _))
      rcases hK_cases with rfl | rfl | rfl
      · ext xS
        let x : Fin 3 → Bool := ![xS ⟨0, by decide⟩, xS ⟨1, by decide⟩, false]
        have hx : Finset.restrict {0, 1} x = xS := by
          ext ⟨l, hl⟩
          rcases Finset.mem_insert.mp hl with rfl | hlj
          · rfl
          · obtain rfl := Finset.mem_singleton.mp hlj; rfl
        rw [← hx, marginalProb_pair_uniformThreeBool (by decide : (0 : Fin 3) ≠ 1),
          marginalProb_zero_one_borromeanEvenThreeProb]
      · ext xS
        let x : Fin 3 → Bool := ![xS ⟨0, by decide⟩, false, xS ⟨2, by decide⟩]
        have hx : Finset.restrict {0, 2} x = xS := by
          ext ⟨l, hl⟩
          rcases Finset.mem_insert.mp hl with rfl | hlj
          · rfl
          · obtain rfl := Finset.mem_singleton.mp hlj; rfl
        rw [← hx, marginalProb_pair_uniformThreeBool (by decide : (0 : Fin 3) ≠ 2),
          marginalProb_zero_two_borromeanEvenThreeProb]
      · ext xS
        let x : Fin 3 → Bool := ![false, xS ⟨1, by decide⟩, xS ⟨2, by decide⟩]
        have hx : Finset.restrict {1, 2} x = xS := by
          ext ⟨l, hl⟩
          rcases Finset.mem_insert.mp hl with rfl | hlj
          · rfl
          · obtain rfl := Finset.mem_singleton.mp hlj; rfl
        rw [← hx, marginalProb_pair_uniformThreeBool (by decide : (1 : Fin 3) ≠ 2),
          marginalProb_one_two_borromeanEvenThreeProb]
  have hres := eq_kirkwoodApprox_and_ne_of_isKirkwoodFactorized_of_hasSameProperMarginals
    isProbDist_borromeanEvenThreeProb.nonneg interactionInfoBits_borromeanEvenThreeProb_lt_zero
    isKirkwoodFactorized_uniformThreeBool hmarg
  exact ⟨borromeanEvenThreeProb, q, isProbDist_borromeanEvenThreeProb,
    interactionInfoBits_borromeanEvenThreeProb_lt_zero, isProbDist_uniformThreeBool,
    isKirkwoodFactorized_uniformThreeBool, hmarg, hres.1, hres.2⟩

end RepairedKirkwoodFactorizationObstruction

/-! ### Part 4: Third Sharp Repaired Theorem (Support-Restricted Kirkwood Inconsistency) -/

section RepairedSupportRestrictedKirkwood

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The **support-restricted Kirkwood approximation** of `p : (∀ i : ι, X i) → ℝ`, equal to
`kirkwoodApprox p x` on the support $\{x \mid p(x) \ne 0\}$ of `p` and `0` outside the support of
`p`. -/
@[expose] def supportRestrictedKirkwood (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) : ℝ :=
  if p x = 0 then 0 else kirkwoodApprox p x

/-- Definitional unfolding of `supportRestrictedKirkwood`. -/
lemma supportRestrictedKirkwood_def (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) :
    supportRestrictedKirkwood p x = if p x = 0 then 0 else kirkwoodApprox p x := rfl

/-- Pointwise evaluation of `supportRestrictedKirkwood`. -/
@[simp, grind =]
theorem supportRestrictedKirkwood_apply (p : (∀ i : ι, X i) → ℝ) (x : ∀ i : ι, X i) :
    supportRestrictedKirkwood p x = if p x = 0 then 0 else kirkwoodApprox p x := rfl

/-- If `p` is pointwise nonnegative, then `supportRestrictedKirkwood p` is pointwise nonnegative. -/
theorem supportRestrictedKirkwood_nonneg {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : ∀ i : ι, X i) : 0 ≤ supportRestrictedKirkwood p x := by
  rw [supportRestrictedKirkwood_def]
  split_ifs
  · exact le_rfl
  · exact kirkwoodApprox_nonneg hp x

/-- The support-restricted Kirkwood approximation is bounded above pointwise by
`kirkwoodApprox p`. -/
theorem supportRestrictedKirkwood_le_kirkwoodApprox {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : ∀ i : ι, X i) : supportRestrictedKirkwood p x ≤ kirkwoodApprox p x := by
  rw [supportRestrictedKirkwood_def]
  split_ifs
  · exact kirkwoodApprox_nonneg hp x
  · exact le_rfl

/-- Restricting `kirkwoodApprox p` to the support of `p` leaves the Kullback–Leibler divergence
$D(p \Vert \hat{p})$ unchanged. -/
@[simp, grind =]
theorem klDivBits_supportRestrictedKirkwood (p : (∀ i : ι, X i) → ℝ) :
    klDivBits p (supportRestrictedKirkwood p) = klDivBits p (kirkwoodApprox p) := by
  rw [klDivBits_def, klDivBits_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hpx <;> simp [hpx]

/-- **Support-restricted Kirkwood total-mass excess under $J_n(p) > 0$**: on a nonempty coordinate
index set `ι`, if `p` is a probability distribution with $J_n(p) > 0$, then the support-restricted
Kirkwood approximation has total mass strictly greater than $1$:
$$\sum_{x : p(x) > 0} \hat{p}(x) > 1.$$ -/
theorem one_lt_sum_supportRestrictedKirkwood_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    1 < ∑ x : (∀ i : ι, X i), supportRestrictedKirkwood p x := by
  refine one_lt_sum_of_klDivBits_lt_zero hp (supportRestrictedKirkwood_nonneg hp.nonneg)
    (fun x hpx ↦ ?_) ?_
  · rw [supportRestrictedKirkwood_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hpx h)]
    exact kirkwoodApprox_ne_zero_of_ne_zero hp.nonneg hpx
  · rw [klDivBits_supportRestrictedKirkwood,
      klDivBits_kirkwoodApprox_eq_neg_interactionInfoBits hp.nonneg]
    linarith

/-- **Support-restricted Kirkwood inconsistency under $J_n(p) > 0$**: if `p` is a probability
distribution on a nonempty coordinate index set `ι` with $J_n(p) > 0$, then
`supportRestrictedKirkwood p` is inconsistent. -/
theorem isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_pos [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p) :
    IsInconsistentDist (supportRestrictedKirkwood p) :=
  isInconsistentDist_of_one_lt_sum
    (one_lt_sum_supportRestrictedKirkwood_of_interactionInfoBits_pos hp hJ)

/-- **Third sharp repaired theorem (support-restricted Kirkwood total-mass deficiency under
$J_n(p) < 0$)**: if `p` is a probability distribution with $J_n(p) < 0$ such that
$\hat{p}(x) \le p(x)$ for all $x \in \mathrm{supp}(p)$, then the support-restricted Kirkwood
approximation has total mass strictly less than $1$:
$$\sum_{x : p(x) > 0} \hat{p}(x) < 1.$$ -/
theorem sum_supportRestrictedKirkwood_lt_one_of_interactionInfoBits_lt_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : interactionInfoBits p < 0)
    (hle : ∀ x, 0 < p x → kirkwoodApprox p x ≤ p x) :
    (∑ x : (∀ i : ι, X i), supportRestrictedKirkwood p x) < 1 := by
  rcases (exists_lt_kirkwoodApprox_of_interactionInfoBits_lt_zero hp hJ).2 with
    ⟨x₀, hx₀_pos, hx₀_lt, _⟩
  have hpoint_le : ∀ x ∈ (Finset.univ : Finset (∀ i : ι, X i)),
      supportRestrictedKirkwood p x ≤ p x := fun x _ ↦ by
    rw [supportRestrictedKirkwood_def]
    split_ifs with hpx
    · simp [hpx]
    · exact hle x (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx))
  have hpoint_lt : supportRestrictedKirkwood p x₀ < p x₀ := by
    simp [hx₀_pos.ne', hx₀_lt]
  have hsum_lt := Finset.sum_lt_sum hpoint_le ⟨x₀, Finset.mem_univ x₀, hpoint_lt⟩
  rwa [hp.sum_eq_one] at hsum_lt

/-- **Support-restricted Kirkwood inconsistency under $J_n(p) < 0$**: if `p` is a probability
distribution with $J_n(p) < 0$ and $\hat{p}(x) \le p(x)$ on $\mathrm{supp}(p)$, then
`supportRestrictedKirkwood p` is inconsistent. -/
theorem isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero [Nonempty ι]
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : interactionInfoBits p < 0)
    (hle : ∀ x, 0 < p x → kirkwoodApprox p x ≤ p x) :
    IsInconsistentDist (supportRestrictedKirkwood p) :=
  isInconsistentDist_of_sum_lt_one
    (sum_supportRestrictedKirkwood_lt_one_of_interactionInfoBits_lt_zero hp hJ hle)

/-- **Marginal subspace inconsistency of the support-restricted Kirkwood decomposition under
$J_n(p) > 0$**: for every coordinate subset $K \subseteq \iota$, the marginalized support-restricted
Kirkwood distribution has total mass strictly exceeding $1$ and is inconsistent. -/
theorem isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_pos
    [Nonempty ι] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : 0 < interactionInfoBits p)
    (K : Finset ι) :
    IsInconsistentDist (marginalProb (supportRestrictedKirkwood p) K) := by
  rw [isInconsistentDist_marginalProb_iff]
  exact isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_pos hp hJ

/-- **Marginal subspace inconsistency of the support-restricted Kirkwood decomposition under
$J_n(p) < 0$**: whenever $\hat{p} \le p$ on $\mathrm{supp}(p)$, for every coordinate subset
$K \subseteq \iota$, the marginalized support-restricted Kirkwood distribution has total mass
strictly less than $1$ and is inconsistent. -/
theorem isInconsistentDist_marginalProb_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero
    [Nonempty ι] {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (hJ : interactionInfoBits p < 0)
    (hle : ∀ x, 0 < p x → kirkwoodApprox p x ≤ p x) (K : Finset ι) :
    IsInconsistentDist (marginalProb (supportRestrictedKirkwood p) K) := by
  rw [isInconsistentDist_marginalProb_iff]
  exact isInconsistentDist_supportRestrictedKirkwood_of_interactionInfoBits_lt_zero hp hJ hle

/-- On the support of `borromeanEvenThreeProb`, the Kirkwood superposition approximation
$\hat{p}(x) = 1/8$ is strictly smaller than $p(x) = 1/4$. -/
theorem kirkwoodApprox_lt_borromeanEvenThreeProb_of_pos {x : Fin 3 → Bool}
    (hx : 0 < borromeanEvenThreeProb x) :
    kirkwoodApprox borromeanEvenThreeProb x < borromeanEvenThreeProb x := by
  rw [kirkwoodApprox_borromeanEvenThreeProb]
  rw [borromeanEvenThreeProb_def] at hx ⊢
  split_ifs at hx ⊢
  · norm_num
  · linarith

/-- The support-restricted Kirkwood approximation of `borromeanEvenThreeProb` has total mass
$\sum_{x : p(x) > 0} \hat{p}(x) = 4 \times (1/8) = 1/2$. -/
theorem sum_supportRestrictedKirkwood_borromeanEvenThreeProb :
    (∑ x : Fin 3 → Bool, supportRestrictedKirkwood borromeanEvenThreeProb x) = 1 / 2 := by
  rw [sum_fin_three_bool]
  simp only [supportRestrictedKirkwood_def, kirkwoodApprox_borromeanEvenThreeProb,
    borromeanEvenThreeProb_def]
  norm_num

/-- The support-restricted Kirkwood approximation of `borromeanEvenThreeProb` is inconsistent
(total mass $1/2 \ne 1$). -/
theorem isInconsistentDist_supportRestrictedKirkwood_borromeanEvenThreeProb :
    IsInconsistentDist (supportRestrictedKirkwood borromeanEvenThreeProb) := by
  rw [isInconsistentDist_iff, sum_supportRestrictedKirkwood_borromeanEvenThreeProb]; norm_num

/-- Non-vacuity witness for the third sharp repaired theorem (support-restricted Kirkwood
inconsistency under $J_n < 0$): `borromeanEvenThreeProb` is a valid probability distribution on
`Fin 3 → Bool` with $J_3(p) < 0$, $\hat{p}(x) \le p(x)$ on $\mathrm{supp}(p)$,
support-restricted total mass strictly less than $1$, and inconsistent
`supportRestrictedKirkwood p`. -/
theorem exists_inconsistent_supportRestrictedKirkwood_lt_zero_witness :
    ∃ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧
      interactionInfoBits p < 0 ∧
      (∀ x : Fin 3 → Bool, 0 < p x → kirkwoodApprox p x ≤ p x) ∧
      (∑ x : Fin 3 → Bool, supportRestrictedKirkwood p x) < 1 ∧
      IsInconsistentDist (supportRestrictedKirkwood p) :=
  ⟨borromeanEvenThreeProb,
    isProbDist_borromeanEvenThreeProb,
    interactionInfoBits_borromeanEvenThreeProb_lt_zero,
    fun _ hx ↦ (kirkwoodApprox_lt_borromeanEvenThreeProb_of_pos hx).le,
    by rw [sum_supportRestrictedKirkwood_borromeanEvenThreeProb]; norm_num,
    isInconsistentDist_supportRestrictedKirkwood_borromeanEvenThreeProb⟩

end RepairedSupportRestrictedKirkwood

end Papers.arxiv_2103_02002
