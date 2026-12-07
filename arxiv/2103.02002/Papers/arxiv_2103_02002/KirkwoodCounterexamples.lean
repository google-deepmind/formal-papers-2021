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

public import Papers.arxiv_2103_02002.KLNegativityInconsistency
public import Papers.arxiv_2103_02002.KirkwoodSuperposition

/-!
# Explicit 3-Variable Kirkwood Superposition Counterexamples

Explicit 3-variable distributions on `Fin 3 → Bool` refuting the literal Section 2 sign and
factorization claims and the literal Section 4 total-mass inconsistency claim of Pierre Baudot,
*On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».forall_fin_three_bool`,
  `Papers.«arxiv-2103.02002».sum_fin_three_bool`: case-analysis and 8-term sum expansion lemmas on
  `Fin 3 → Bool`.
- `Papers.«arxiv-2103.02002».borromeanEvenThreeProb`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_borromeanEvenThreeProb`,
  `Papers.«arxiv-2103.02002».kirkwoodApprox_borromeanEvenThreeProb`,
  `Papers.«arxiv-2103.02002».isConsistentDist_kirkwoodApprox_borromeanEvenThreeProb`,
  `exists_probDist_fin_three_interactionInfoBits_neg_and_isConsistentDist_kirkwoodApprox`,
  `exists_probDist_fin_three_interactionInfoBits_ne_klDivBits_kirkwoodApprox`:
  the 3-variable even-parity Borromean distribution witnessing $J_3 = I_3 = -1$,
  $D(p \Vert \hat{p}) = +1$, and $\sum_x \hat{p}(x) = 1$.
- `Papers.«arxiv-2103.02002».kirkwoodExcessThreeProb`,
  `Papers.«arxiv-2103.02002».sum_kirkwoodApprox_kirkwoodExcessThreeProb`,
  `Papers.«arxiv-2103.02002».isInconsistentDist_kirkwoodApprox_kirkwoodExcessThreeProb`,
  `Papers.«arxiv-2103.02002».klDivBits_kirkwoodApprox_kirkwoodExcessThreeProb_lt_zero`,
  `Papers.«arxiv-2103.02002».interactionInfoBits_kirkwoodExcessThreeProb_pos`:
  strictly positive 3-variable distribution witnessing $J_3 > 0$, $D(p \Vert \hat{p}) < 0$, and
  $\sum_x \hat{p}(x) = 35/27 > 1$.
- `exists_probDist_fin_three_interactionInfoBits_eq_zero_and_ne_kirkwoodApprox`:
  counterexample to the literal Section 2 implication $J_n(p) = 0 \implies p = \hat{p}$ obtained
  by intermediate-value interpolation between `borromeanEvenThreeProb` and
  `kirkwoodExcessThreeProb`.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 2, lines 89 and 93 (sign identities for $J_n$ and $I_n$ vs. $D(p \Vert \hat{p})$, and the
  vanishing condition $J_n = 0 \implies p = \hat{p}$):
  `exists_probDist_fin_three_interactionInfoBits_ne_klDivBits_kirkwoodApprox`,
  `exists_probDist_fin_three_interactionInfoBits_eq_zero_and_ne_kirkwoodApprox`.
- Section 4, Theorem 4.3 and its proof (lines 223–237):
  `borromeanEvenThreeProb`,
  `exists_probDist_fin_three_interactionInfoBits_neg_and_isConsistentDist_kirkwoodApprox`,
  `kirkwoodExcessThreeProb`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Compiled-Source Counterexample on the 3-Variable Borromean Parity Link -/

section BorromeanCounterexample

/-- Equivalence between `Fin 3 → Bool` and `Bool × Bool × Bool` mapping `x` to
`(x 0, x 1, x 2)` and `(b₀, b₁, b₂)` to `![b₀, b₁, b₂]`. -/
private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨b0, b1, b2⟩; rfl

/-- Case analysis principle for `x : Fin 3 → Bool` by enumerating all 8 Boolean triples
`![b₀, b₁, b₂]`. -/
lemma forall_fin_three_bool {P : (Fin 3 → Bool) → Prop}
    (h : ∀ b0 b1 b2 : Bool, P ![b0, b1, b2]) (x : Fin 3 → Bool) : P x := by
  rw [← finThreeBoolEquiv.left_inv x]; exact h (x 0) (x 1) (x 2)

/-- Explicit 8-term expansion of a sum over `Fin 3 → Bool`. -/
lemma sum_fin_three_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ x : Fin 3 → Bool, f x) =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  rw [← Equiv.sum_comp finThreeBoolEquiv.symm f]
  change (∑ p : Bool × Bool × Bool, f ![p.1, p.2.1, p.2.2]) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

/-- The even-parity 3-variable Borromean link probability distribution on `Fin 3 → Bool`, assigning
mass $1/4$ to each of the four even-weight configurations `(false, false, false)`,
`(false, true, true)`, `(true, false, true)`, `(true, true, false)` and $0$ to the four odd-weight
configurations. -/
@[expose] def borromeanEvenThreeProb (x : Fin 3 → Bool) : ℝ :=
  if (x 0 = x 1) = (x 2 = false) then (1 : ℝ) / 4 else 0

/-- Definitional unfolding of `borromeanEvenThreeProb`. -/
lemma borromeanEvenThreeProb_def (x : Fin 3 → Bool) :
    borromeanEvenThreeProb x = if (x 0 = x 1) = (x 2 = false) then (1 : ℝ) / 4 else 0 := rfl

/-- The even-parity Borromean distribution `borromeanEvenThreeProb` is a valid probability
distribution on `Fin 3 → Bool`. -/
theorem isProbDist_borromeanEvenThreeProb : IsProbDist borromeanEvenThreeProb := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [borromeanEvenThreeProb_def]; split_ifs <;> norm_num
  · rw [sum_fin_three_bool]; simp only [borromeanEvenThreeProb_def]; norm_num

/-- Every 1-variable marginal of `borromeanEvenThreeProb` on `Fin 3` is uniformly equal to $1/2$. -/
theorem marginalProb_singleton_borromeanEvenThreeProb (i : Fin 3) (x : Fin 3 → Bool) :
    marginalProb borromeanEvenThreeProb {i} (Finset.restrict {i} x) = 1 / 2 := by
  fin_cases i <;>
  · revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
    cases b0 <;> cases b1 <;> cases b2 <;>
    · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
      norm_num [borromeanEvenThreeProb, Finset.restrict, funext_iff]

/-- The `{0, 1}` pairwise marginal of `borromeanEvenThreeProb` is uniformly equal to $1/4$. -/
theorem marginalProb_zero_one_borromeanEvenThreeProb (x : Fin 3 → Bool) :
    marginalProb borromeanEvenThreeProb {0, 1} (Finset.restrict {0, 1} x) = 1 / 4 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [borromeanEvenThreeProb, Finset.restrict, funext_iff]

/-- The `{0, 2}` pairwise marginal of `borromeanEvenThreeProb` is uniformly equal to $1/4$. -/
theorem marginalProb_zero_two_borromeanEvenThreeProb (x : Fin 3 → Bool) :
    marginalProb borromeanEvenThreeProb {0, 2} (Finset.restrict {0, 2} x) = 1 / 4 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [borromeanEvenThreeProb, Finset.restrict, funext_iff]

/-- The `{1, 2}` pairwise marginal of `borromeanEvenThreeProb` is uniformly equal to $1/4$. -/
theorem marginalProb_one_two_borromeanEvenThreeProb (x : Fin 3 → Bool) :
    marginalProb borromeanEvenThreeProb {1, 2} (Finset.restrict {1, 2} x) = 1 / 4 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [borromeanEvenThreeProb, Finset.restrict, funext_iff]

/-- The Kirkwood superposition approximation of `borromeanEvenThreeProb` is the uniform
distribution $\hat{p}(x) = (1/4)^3 / (1/2)^3 = 1/8$ on all 8 states of `Fin 3 → Bool`. -/
@[simp, grind =]
theorem kirkwoodApprox_borromeanEvenThreeProb (x : Fin 3 → Bool) :
    kirkwoodApprox borromeanEvenThreeProb x = 1 / 8 := by
  rw [kirkwoodApprox_fin_three, marginalProb_zero_one_borromeanEvenThreeProb,
    marginalProb_zero_two_borromeanEvenThreeProb, marginalProb_one_two_borromeanEvenThreeProb,
    marginalProb_singleton_borromeanEvenThreeProb 0,
    marginalProb_singleton_borromeanEvenThreeProb 1,
    marginalProb_singleton_borromeanEvenThreeProb 2]; norm_num

/-- The total mass of the Kirkwood superposition approximation of `borromeanEvenThreeProb` equals
$1$. -/
theorem sum_kirkwoodApprox_borromeanEvenThreeProb :
    (∑ x : Fin 3 → Bool, kirkwoodApprox borromeanEvenThreeProb x) = 1 := by simp

/-- The Kirkwood superposition approximation of `borromeanEvenThreeProb` is a consistent
distribution ($\sum_x \hat{p}(x) = 1$). -/
theorem isConsistentDist_kirkwoodApprox_borromeanEvenThreeProb :
    IsConsistentDist (kirkwoodApprox borromeanEvenThreeProb) :=
  sum_kirkwoodApprox_borromeanEvenThreeProb

/-- The Kirkwood superposition approximation of `borromeanEvenThreeProb` is a valid probability
distribution on `Fin 3 → Bool`. -/
theorem isProbDist_kirkwoodApprox_borromeanEvenThreeProb :
    IsProbDist (kirkwoodApprox borromeanEvenThreeProb) :=
  isProbDist_iff.mpr
    ⟨fun x ↦ by rw [kirkwoodApprox_borromeanEvenThreeProb]; norm_num,
      sum_kirkwoodApprox_borromeanEvenThreeProb⟩

/-- The Kullback–Leibler divergence in bits from `borromeanEvenThreeProb` to its Kirkwood
superposition approximation equals $+1$. -/
@[simp, grind =]
theorem klDivBits_kirkwoodApprox_borromeanEvenThreeProb :
    klDivBits borromeanEvenThreeProb (kirkwoodApprox borromeanEvenThreeProb) = 1 := by
  rw [klDivBits_def, sum_fin_three_bool]
  simp only [kirkwoodApprox_borromeanEvenThreeProb, borromeanEvenThreeProb_def]
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [infoConst_def]; rw [one_div (2 : ℝ), Real.log_inv]; field_simp [hlog2]; ring

/-- The 3-variable interaction information in bits of `borromeanEvenThreeProb` equals $-1$. -/
@[simp, grind =]
theorem interactionInfoBits_borromeanEvenThreeProb :
    interactionInfoBits borromeanEvenThreeProb = -1 := by
  rw [interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox isProbDist_borromeanEvenThreeProb.nonneg,
    klDivBits_kirkwoodApprox_borromeanEvenThreeProb]

/-- The 3-variable interaction information of `borromeanEvenThreeProb` is strictly negative. -/
theorem interactionInfoBits_borromeanEvenThreeProb_lt_zero :
    interactionInfoBits borromeanEvenThreeProb < 0 := by
  rw [interactionInfoBits_borromeanEvenThreeProb]; norm_num

/-- **Counterexample to literal Kirkwood total-mass inconsistency under $J_n < 0$**: for
$n = 3 > 2$, there exists a probability distribution `p` on `Fin 3 → Bool` with $J_3(p) < 0$ whose
Kirkwood superposition approximation $\hat{p}$ is a consistent probability distribution
($\sum_x \hat{p}(x) = 1$) and whose proper marginals $\hat{p}_K$ are consistent for every
$K \subset \{0, 1, 2\}$. -/
theorem exists_probDist_fin_three_interactionInfoBits_neg_and_isConsistentDist_kirkwoodApprox :
    Fintype.card (Fin 3) > 2 ∧
      ∃ p : (Fin 3 → Bool) → ℝ,
        IsProbDist p ∧
        interactionInfoBits p < 0 ∧
        IsConsistentDist (kirkwoodApprox p) ∧
        (∀ K : Finset (Fin 3), IsConsistentDist (marginalProb (kirkwoodApprox p) K)) := by
  refine ⟨by decide, borromeanEvenThreeProb, isProbDist_borromeanEvenThreeProb,
    interactionInfoBits_borromeanEvenThreeProb_lt_zero,
    isConsistentDist_kirkwoodApprox_borromeanEvenThreeProb, fun K ↦ ?_⟩
  rw [isConsistentDist_marginalProb_iff]
  exact isConsistentDist_kirkwoodApprox_borromeanEvenThreeProb

/-- **Counterexample to the literal positive-sign Kullback–Leibler identities**: on `Fin 3 → Bool`,
`borromeanEvenThreeProb` satisfies $J_3(p) = I_3(p) = -1$ while $D(p \Vert \hat{p}) = +1$, so
neither $J_3(p) = D(p \Vert \hat{p})$ nor $I_3(p) = D(p \Vert \hat{p})$ holds. -/
theorem exists_probDist_fin_three_interactionInfoBits_ne_klDivBits_kirkwoodApprox :
    ∃ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧
      interactionInfoBits p ≠ klDivBits p (kirkwoodApprox p) ∧
      mutualInfoBits p ≠ klDivBits p (kirkwoodApprox p) := by
  refine ⟨borromeanEvenThreeProb, isProbDist_borromeanEvenThreeProb, ?_, ?_⟩
  · simp; norm_num
  · rw [mutualInfoBits_eq_neg_one_pow_mul_klDivBits_kirkwoodApprox
      isProbDist_borromeanEvenThreeProb.nonneg]
    simp; norm_num

end BorromeanCounterexample

/-! ### Part 2: Excess-Mass Distribution under $J_3 > 0$ -/

section KirkwoodExcessThreeProb

/-- Strictly positive 3-variable probability distribution on `Fin 3 → Bool` witnessing
$J_3 > 0$, $D(p \Vert \hat{p}) < 0$, and $\sum_x \hat{p}(x) = 35/27 > 1$: assigns mass $3/8$ to the
two synchronized configurations `(false, false, false)` and `(true, true, true)` and mass $1/24$ to
each of the six remaining configurations. -/
@[expose] def kirkwoodExcessThreeProb (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 1 ∧ x 1 = x 2 then (3 : ℝ) / 8 else (1 : ℝ) / 24

/-- Definitional unfolding of `kirkwoodExcessThreeProb`. -/
lemma kirkwoodExcessThreeProb_def (x : Fin 3 → Bool) :
    kirkwoodExcessThreeProb x =
      if x 0 = x 1 ∧ x 1 = x 2 then (3 : ℝ) / 8 else (1 : ℝ) / 24 := rfl

/-- Every state of `Fin 3 → Bool` has strictly positive probability under
`kirkwoodExcessThreeProb`. -/
theorem kirkwoodExcessThreeProb_pos (x : Fin 3 → Bool) :
    0 < kirkwoodExcessThreeProb x := by
  rw [kirkwoodExcessThreeProb_def]; split_ifs <;> norm_num

/-- `kirkwoodExcessThreeProb` is a valid probability distribution on `Fin 3 → Bool`. -/
theorem isProbDist_kirkwoodExcessThreeProb : IsProbDist kirkwoodExcessThreeProb := by
  refine isProbDist_iff.mpr ⟨fun x ↦ (kirkwoodExcessThreeProb_pos x).le, ?_⟩
  rw [sum_fin_three_bool]; simp only [kirkwoodExcessThreeProb_def]; norm_num

/-- Every 1-variable marginal of `kirkwoodExcessThreeProb` on `Fin 3` equals $1/2$. -/
theorem marginalProb_singleton_kirkwoodExcessThreeProb (i : Fin 3) (x : Fin 3 → Bool) :
    marginalProb kirkwoodExcessThreeProb {i} (Finset.restrict {i} x) = 1 / 2 := by
  fin_cases i <;>
  · revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
    cases b0 <;> cases b1 <;> cases b2 <;>
    · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
      norm_num [kirkwoodExcessThreeProb, Finset.restrict, funext_iff]

/-- The `{0, 1}` pairwise marginal of `kirkwoodExcessThreeProb` is $5/12$ when $x_0 = x_1$ and
$1/12$ when $x_0 \ne x_1$. -/
theorem marginalProb_zero_one_kirkwoodExcessThreeProb (x : Fin 3 → Bool) :
    marginalProb kirkwoodExcessThreeProb {0, 1} (Finset.restrict {0, 1} x) =
      if x 0 = x 1 then (5 : ℝ) / 12 else (1 : ℝ) / 12 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [kirkwoodExcessThreeProb, Finset.restrict, funext_iff]

/-- The `{0, 2}` pairwise marginal of `kirkwoodExcessThreeProb` is $5/12$ when $x_0 = x_2$ and
$1/12$ when $x_0 \ne x_2$. -/
theorem marginalProb_zero_two_kirkwoodExcessThreeProb (x : Fin 3 → Bool) :
    marginalProb kirkwoodExcessThreeProb {0, 2} (Finset.restrict {0, 2} x) =
      if x 0 = x 2 then (5 : ℝ) / 12 else (1 : ℝ) / 12 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [kirkwoodExcessThreeProb, Finset.restrict, funext_iff]

/-- The `{1, 2}` pairwise marginal of `kirkwoodExcessThreeProb` is $5/12$ when $x_1 = x_2$ and
$1/12$ when $x_1 \ne x_2$. -/
theorem marginalProb_one_two_kirkwoodExcessThreeProb (x : Fin 3 → Bool) :
    marginalProb kirkwoodExcessThreeProb {1, 2} (Finset.restrict {1, 2} x) =
      if x 1 = x 2 then (5 : ℝ) / 12 else (1 : ℝ) / 12 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
  · rw [marginalProb_def, Finset.sum_filter, sum_fin_three_bool]
    norm_num [kirkwoodExcessThreeProb, Finset.restrict, funext_iff]

/-- Explicit values of the Kirkwood superposition approximation of `kirkwoodExcessThreeProb`:
$125/216$ on the two synchronized states and $5/216$ on the six unsynchronized states. -/
theorem kirkwoodApprox_kirkwoodExcessThreeProb (x : Fin 3 → Bool) :
    kirkwoodApprox kirkwoodExcessThreeProb x =
      if x 0 = x 1 ∧ x 1 = x 2 then (125 : ℝ) / 216 else (5 : ℝ) / 216 := by
  revert x; refine forall_fin_three_bool fun b0 b1 b2 ↦ ?_
  rw [kirkwoodApprox_fin_three, marginalProb_zero_one_kirkwoodExcessThreeProb,
    marginalProb_zero_two_kirkwoodExcessThreeProb, marginalProb_one_two_kirkwoodExcessThreeProb,
    marginalProb_singleton_kirkwoodExcessThreeProb 0,
    marginalProb_singleton_kirkwoodExcessThreeProb 1,
    marginalProb_singleton_kirkwoodExcessThreeProb 2]
  cases b0 <;> cases b1 <;> cases b2 <;> norm_num

/-- The total mass of the Kirkwood superposition approximation of `kirkwoodExcessThreeProb` is
$35/27 > 1$. -/
@[simp, grind =]
theorem sum_kirkwoodApprox_kirkwoodExcessThreeProb :
    (∑ x : Fin 3 → Bool, kirkwoodApprox kirkwoodExcessThreeProb x) = 35 / 27 := by
  simp only [kirkwoodApprox_kirkwoodExcessThreeProb, sum_fin_three_bool]; norm_num

/-- The Kirkwood superposition approximation of `kirkwoodExcessThreeProb` is inconsistent. -/
theorem isInconsistentDist_kirkwoodApprox_kirkwoodExcessThreeProb :
    IsInconsistentDist (kirkwoodApprox kirkwoodExcessThreeProb) := by
  rw [isInconsistentDist_iff, sum_kirkwoodApprox_kirkwoodExcessThreeProb]; norm_num

/-- The Kullback–Leibler divergence in bits from `kirkwoodExcessThreeProb` to its Kirkwood
superposition approximation is strictly negative. -/
theorem klDivBits_kirkwoodApprox_kirkwoodExcessThreeProb_lt_zero :
    klDivBits kirkwoodExcessThreeProb (kirkwoodApprox kirkwoodExcessThreeProb) < 0 := by
  have h1 : (125 : ℝ) / 216 / (3 / 8) = 125 / 81 := by norm_num
  have h2 : (5 : ℝ) / 216 / (1 / 24) = 5 / 9 := by norm_num
  have hsum_eq :
      (∑ x : Fin 3 → Bool,
        if kirkwoodExcessThreeProb x = 0 then 0
        else kirkwoodExcessThreeProb x *
          Real.log (kirkwoodApprox kirkwoodExcessThreeProb x / kirkwoodExcessThreeProb x)) =
      (1 / 4 : ℝ) * (3 * Real.log (125 / 81) + Real.log (5 / 9)) := by
    rw [sum_fin_three_bool]
    simp only [kirkwoodApprox_kirkwoodExcessThreeProb, kirkwoodExcessThreeProb_def]
    norm_num [h1, h2]; ring
  have hlog_combine :
      3 * Real.log ((125 : ℝ) / 81) + Real.log ((5 : ℝ) / 9) =
        Real.log (9765625 / 4782969) := by
    have hpow : (3 : ℝ) * Real.log ((125 : ℝ) / 81) =
        Real.log (((125 : ℝ) / 81) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hpow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_pos : 0 < Real.log ((9765625 : ℝ) / 4782969) := Real.log_pos (by norm_num)
  have hsum_pos : 0 < (1 / 4 : ℝ) * (3 * Real.log (125 / 81) + Real.log (5 / 9)) := by
    rw [hlog_combine]; positivity
  rw [klDivBits_def, hsum_eq]
  exact mul_neg_of_neg_of_pos infoConst_lt_zero hsum_pos

/-- The 3-variable interaction information of `kirkwoodExcessThreeProb` is strictly positive,
confirming non-vacuity of the positive-interaction-information inconsistency hypotheses. -/
theorem interactionInfoBits_kirkwoodExcessThreeProb_pos :
    0 < interactionInfoBits kirkwoodExcessThreeProb := by
  rw [interactionInfoBits_eq_neg_klDivBits_kirkwoodApprox isProbDist_kirkwoodExcessThreeProb.nonneg,
    neg_pos]
  exact klDivBits_kirkwoodApprox_kirkwoodExcessThreeProb_lt_zero

end KirkwoodExcessThreeProb

/-! ### Part 3: Counterexample to $J_n(p) = 0 \implies p = \hat{p}$ -/

section ZeroInteractionInfoCounterexample

private def pMix (t : ℝ) (x : Fin 3 → Bool) : ℝ :=
  (1 - t) * borromeanEvenThreeProb x + t * kirkwoodExcessThreeProb x

private lemma isProbDist_pMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (pMix t) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (isProbDist_borromeanEvenThreeProb.nonneg x))
      (mul_nonneg ht.1 (isProbDist_kirkwoodExcessThreeProb.nonneg x))
  · simp only [pMix, Finset.sum_add_distrib, ← Finset.mul_sum,
      isProbDist_borromeanEvenThreeProb.sum_eq_one, isProbDist_kirkwoodExcessThreeProb.sum_eq_one]
    ring

private lemma continuous_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_interactionInfoBits_pMix :
    Continuous (fun t : ℝ ↦ interactionInfoBits (pMix t)) := by
  have hmarg : ∀ (S : Finset (Fin 3)) (xS : ∀ i : S, Bool),
      Continuous (fun t : ℝ ↦ marginalProb (pMix t) S xS) := fun S xS ↦ by
    simp only [marginalProb_def]
    refine continuous_sum_finset _ _ fun x _ ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hent : ∀ S : Finset (Fin 3),
      Continuous (fun t : ℝ ↦ subsetEntropyBits (pMix t) S) := fun S ↦ by
    simp only [subsetEntropyBits_def, entropyBits_def]
    refine continuous_const.mul (continuous_sum_finset _ _ fun xS _ ↦ ?_)
    exact Real.continuous_mul_log.comp (hmarg S xS)
  simp only [interactionInfoBits_def, subsetInteractionInfoBits_eq_sum]
  exact continuous_sum_finset _ _ fun S _ ↦ continuous_const.mul (hent S)

private lemma marginalProb_pMix (t : ℝ) (S : Finset (Fin 3)) (x : Fin 3 → Bool) :
    marginalProb (pMix t) S (Finset.restrict S x) =
      (1 - t) * marginalProb borromeanEvenThreeProb S (Finset.restrict S x) +
        t * marginalProb kirkwoodExcessThreeProb S (Finset.restrict S x) := by
  simp only [marginalProb_def, pMix, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Counterexample to the literal Section 2 condition
$J_n(p) = 0 \implies p = \hat{p}$**: there exists a 3-variable probability distribution `p` on
`Fin 3 → Bool` with `interactionInfoBits p = 0` and `p ≠ kirkwoodApprox p`. -/
theorem exists_probDist_fin_three_interactionInfoBits_eq_zero_and_ne_kirkwoodApprox :
    ∃ p : (Fin 3 → Bool) → ℝ,
      IsProbDist p ∧ interactionInfoBits p = 0 ∧ p ≠ kirkwoodApprox p := by
  have hp0 : pMix 0 = borromeanEvenThreeProb := by ext x; simp [pMix]
  have hp1 : pMix 1 = kirkwoodExcessThreeProb := by ext x; simp [pMix]
  have h0_le : interactionInfoBits (pMix 0) ≤ 0 := by
    rw [hp0, interactionInfoBits_borromeanEvenThreeProb]; norm_num
  have h1_pos : 0 < interactionInfoBits (pMix 1) := by
    rw [hp1]; exact interactionInfoBits_kirkwoodExcessThreeProb_pos
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    continuous_interactionInfoBits_pMix.continuousOn ⟨h0_le, h1_pos.le⟩
  refine ⟨pMix t, isProbDist_pMix ht_mem, ht_zero, fun hEq ↦ ?_⟩
  have ht_ne_one : t ≠ 1 := by
    rintro rfl
    linarith
  let x0 : Fin 3 → Bool := ![false, false, false]
  let x1 : Fin 3 → Bool := ![true, true, true]
  have hkirk_eq : kirkwoodApprox (pMix t) x0 = kirkwoodApprox (pMix t) x1 := by
    rw [kirkwoodApprox_fin_three, kirkwoodApprox_fin_three]
    simp only [marginalProb_pMix,
      marginalProb_zero_one_borromeanEvenThreeProb,
      marginalProb_zero_two_borromeanEvenThreeProb,
      marginalProb_one_two_borromeanEvenThreeProb,
      marginalProb_singleton_borromeanEvenThreeProb,
      marginalProb_zero_one_kirkwoodExcessThreeProb,
      marginalProb_zero_two_kirkwoodExcessThreeProb,
      marginalProb_one_two_kirkwoodExcessThreeProb,
      marginalProb_singleton_kirkwoodExcessThreeProb]
    norm_num [x0, x1]
  have hp_eq : pMix t x0 = pMix t x1 := by
    calc pMix t x0 = kirkwoodApprox (pMix t) x0 := congrFun hEq x0
      _ = kirkwoodApprox (pMix t) x1 := hkirk_eq
      _ = pMix t x1 := (congrFun hEq x1).symm
  have hval : (1 - t) * (1 / 4 : ℝ) + t * (3 / 8) = t * (3 / 8) := by
    simpa [pMix, borromeanEvenThreeProb_def, kirkwoodExcessThreeProb_def, x0, x1] using hp_eq
  apply ht_ne_one
  linarith

end ZeroInteractionInfoCounterexample

end Papers.arxiv_2103_02002
