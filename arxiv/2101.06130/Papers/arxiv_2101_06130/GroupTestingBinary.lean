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

public import «Papers».arxiv_2101_06130.DiscreteSearchLies
public import «Papers».arxiv_2101_06130.GroupTestingAdditive

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Binary Group Testing Bounds, Bernoulli Designs, Lies, and Solvability Bridges

This module formalizes non-asymptotic failure probability bounds and unordered `Sym2`
exact-recovery collision sums for binary (disjunctive) group testing under constant-weight and
Bernoulli random designs (Section 4.1, Corollaries 3 and 4), the $L$-lie extension for binary
group testing (Section 4.7, Corollary 5), and solvability-to-threshold nonemptiness bridges
guaranteeing asymptotic vanishing of $\gamma^*$ and automatic applicability of $N_\gamma$, $N_0$,
and $N_{0,L}$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».qNormBinary`,
  `Papers.«arxiv-2101.06130».qNormTrunc_one_eq_qNormBinary`,
  `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_binaryTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_binaryTestFun_subsetsLeCard`:
  normalized binary collision ratio $q_{\mathcal{P}_n^s, n, b, m, p}$ (`\eqref{q_n2}`) and
  unordered `Sym2` exact-recovery sums on $\mathcal{P}_n^d$ and $\mathcal{P}_n^{\le d}$.
- `Papers.«arxiv-2101.06130».gammaStar_binaryTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaStarMin_binaryTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaStarMin_binaryTestFun_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».gammaStarMin_binaryTestFun_binomial`:
  Corollary 3 parts 1–3 for uniform, bounded-weight exchangeable, and binomial target priors.
- `Papers.«arxiv-2101.06130».qNormBinaryBernoulli`,
  `Papers.«arxiv-2101.06130».qNormTruncMixed_one_binomial_eq_qNormBinaryBernoulli`,
  `Papers.«arxiv-2101.06130».qNormBinaryBernoulli_eq_pow`,
  `Papers.«arxiv-2101.06130».gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli`,
  `Papers.«arxiv-2101.06130».gammaStarMin_binaryTestFun_binomial_bernoulli`:
  Corollary 4 parts 1–2 for Bernoulli designs and closed-form $(1 - \kappa)$-power evaluation.
- `Papers.«arxiv-2101.06130».gammaLieStarMin`,
  `Papers.«arxiv-2101.06130».gammaLieStar_binaryTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaLieStarMin_binaryTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».sym2_sum_lies_binaryTestFun_subsetsOfCard`:
  Corollary 5 (`L` lies) and exact-recovery `Sym2` sum for $N_{0,L}$ on $\mathcal{P}_n^d$.
- `Papers.«arxiv-2101.06130».collisionProb_lt_one_of_isSolvableSearch`,
  `Papers.«arxiv-2101.06130».tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch`,
  `Papers.«arxiv-2101.06130».exists_gammaStar_lt_of_isSolvableSearch`,
  `Papers.«arxiv-2101.06130».exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch`,
  `Papers.«arxiv-2101.06130».exists_sym2_lies_lt_one_of_isSolvableSearch`:
  solvability and automatic threshold-nonemptiness bridges, specialized to `additiveTestFun`
  ($1 \le s < n$) and `binaryTestFun` ($1 \le s \le n - d$).

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 4.1 (`\label{sec:4.1}`), Corollary 3 (`\label{simple_corollary}` parts 1–3,
  `\eqref{q_n2}`) — `qNormBinary`, `qNormTrunc_one_eq_qNormBinary`,
  `gammaStarMin_binaryTestFun_subsetsOfCard`, `gammaStarMin_binaryTestFun_subsetsLeCard`,
  `gammaStarMin_binaryTestFun_binomial`.
- Section 4.1 (`\label{sec:4.1}`), Corollary 4 (`\label{cor:N*1}` parts 1–2,
  `\eqref{eq:binomial_sample}`) — `qNormBinaryBernoulli`,
  `qNormTruncMixed_one_binomial_eq_qNormBinaryBernoulli`, `qNormBinaryBernoulli_eq_pow`,
  `gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli`,
  `gammaStarMin_binaryTestFun_binomial_bernoulli`.
- Section 4.7 (`\label{sec:4.6}`), Corollary 5 (`\label{simple_corollary_lies}`) —
  `gammaLieStarMin`, `gammaLieStar_binaryTestFun_subsetsOfCard`,
  `gammaLieStarMin_binaryTestFun_subsetsOfCard`, `sym2_sum_lies_binaryTestFun_subsetsOfCard`.
- Sections 2.1–2.4 (`\label{eq:N_gamma}`, `\label{eq:N_0}`, `\label{eq:N_0L}`) —
  `collisionProb_lt_one_of_isSolvableSearch`,
  `tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch`,
  `exists_weak_recovery_of_ge_thresholdN_of_isSolvableSearch`,
  `exists_exact_design_of_ge_exactThresholdN_of_isSolvableSearch`,
  `exists_exact_lies_design_of_ge_exactLiesThresholdN_of_isSolvableSearch`.

## Formalization notes

- Consistent with `qNormTrunc` and `qNormAdditive`, `qNormBinary` and `qNormBinaryBernoulli` set
  the $b = m = p$ diagonal entry to `0` so that the bounded-weight summation over $(m, p)$
  excludes the $T' = T$ term, whereas evaluating `\eqref{q_n2}` and `\eqref{eq:binomial_sample}`
  at $b = m = p \le n$ yields `1`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Normalized binary collision ratio (`\eqref{q_n2}`) and `Sym2` exact-recovery sums -/

/-- Closed-form normalized binary collision ratio $q_{\mathcal{P}_n^s, n, b, m, p}$
(`\eqref{q_n2}`), equal to `0` on the diagonal `b = m ∧ p = b` and to
$1 - \bigl(\binom{n-b}{s} + \binom{n-m}{s} - 2\binom{n-b-m+p}{s}\bigr) / \binom{n}{s}$
otherwise. -/
noncomputable def qNormBinary (n s b m p : ℕ) : ℝ :=
  if b = m ∧ p = b then 0
  else 1 -
    ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
      2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) / (n.choose s : ℝ)

lemma qNormBinary_def (n s b m p : ℕ) :
    qNormBinary n s b m p =
      if b = m ∧ p = b then 0
      else 1 -
        ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
          2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) / (n.choose s : ℝ) := by rfl

@[simp, grind =]
lemma qNormBinary_diag (n s d : ℕ) : qNormBinary n s d d d = 0 := by
  simp [qNormBinary]

lemma qNormBinary_of_ne {n s b m p : ℕ} (hne : ¬ (b = m ∧ p = b)) :
    qNormBinary n s b m p =
      1 -
        ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
          2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) / (n.choose s : ℝ) := by
  rw [qNormBinary_def, ite_eq_right hne]

lemma qNormBinary_comm (n s b m p : ℕ) :
    qNormBinary n s b m p = qNormBinary n s m b p := by
  by_cases hdiag : b = m ∧ p = b
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp
  · have hdiag' : ¬ (m = b ∧ p = m) := by omega
    rw [qNormBinary_of_ne hdiag, qNormBinary_of_ne hdiag']
    have harg : (n : ℤ) - m - b + p = (n : ℤ) - b - m + p := by ring
    rw [harg]
    ring

/-- Whenever `s ≤ n`, `p ≤ min b m`, and `b + m ≤ n + p`, the $\bar{h} = 1$ truncated collision
ratio `qNormTrunc 1 n s b m p` coincides with `qNormBinary n s b m p`. -/
theorem qNormTrunc_one_eq_qNormBinary {n s : ℕ} (hs : s ≤ n) {b m p : ℕ}
    (hp : p ≤ min b m) (hbmp : b + m ≤ n + p) :
    qNormTrunc 1 n s b m p = qNormBinary n s b m p := by
  have hpb : p ≤ b := le_trans hp (min_le_left b m)
  have hpm : p ≤ m := le_trans hp (min_le_right b m)
  by_cases hdiag : b = m ∧ p = b
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp
  · rw [qNormTrunc_of_ne hdiag, qNormBinary_of_ne hdiag]
    have hmax_le : max b m ≤ n := max_le (by omega) (by omega)
    have hsum_le : max b m + min b m ≤ n + p := by rw [max_add_min]; exact hbmp
    have hpos : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
    rw [renyiCoeffTrunc_one_eq_renyiCoeffBinary hp min_le_max hmax_le hsum_le,
      renyiCoeffBinary_cast_real hp min_le_max hmax_le hsum_le]
    have hsum_bm : (intChoose ((n : ℤ) - max b m) s : ℝ) +
        (intChoose ((n : ℤ) - min b m) s : ℝ) =
        (intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) := by
      rcases le_total m b with hmb | hbm
      · rw [max_eq_left hmb, min_eq_right hmb]
      · rw [max_eq_right hbm, min_eq_left hbm, add_comm]
    have harg : (n : ℤ) - max b m - min b m + p = (n : ℤ) - b - m + p := by
      rcases le_total m b with hmb | hbm
      · rw [max_eq_left hmb, min_eq_right hmb]
      · rw [max_eq_right hbm, min_eq_left hbm]; ring
    rw [harg]
    field_simp [hpos]
    linarith [hsum_bm]

/-- Diagonal target-size formula for `renyiCoeffBinary` when $p \le d \le n$ and
$2d \le n + p$. -/
lemma renyiCoeffBinary_diag_sizes_cast_real {n d : ℕ} (hd : d ≤ n) (s : ℕ) {p : ℕ}
    (hp : p ≤ d) (h2d : 2 * d ≤ n + p) :
    (renyiCoeffBinary n s d d p : ℝ) =
      (n.choose s : ℝ) - 2 * (intChoose ((n : ℤ) - d) s : ℝ) +
        2 * (intChoose ((n : ℤ) - 2 * d + p) s : ℝ) := by
  rw [renyiCoeffBinary_cast_real hp le_rfl hd (by omega)]
  have harg : (n : ℤ) - d - d + p = (n : ℤ) - 2 * d + p := by ring
  rw [harg]
  ring

/-- Normalized diagonal target-size formula for `renyiCoeffBinary n s d d p / n.choose s` when
$s \le n$, $p \le d \le n$, and $2d \le n + p$. -/
lemma renyiCoeffBinary_diag_div_choose {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) {p : ℕ}
    (hp : p ≤ d) (h2d : 2 * d ≤ n + p) :
    (renyiCoeffBinary n s d d p : ℝ) / (n.choose s : ℝ) =
      1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ) := by
  have hpos : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  rw [renyiCoeffBinary_diag_sizes_cast_real hd s hp h2d]
  field_simp [hpos]
  ring

private lemma binaryTestFun_eq_truncTestFun_one (n : ℕ) :
    (binaryTestFun : Finset (Fin n) → Finset (Fin n) → ℕ) = truncTestFun 1 := by
  ext X T
  exact (truncTestFun_one_eq_binaryTestFun X T).symm

/-- For any two distinct subsets `T₁` of size `b` and `T₂` of size `m` meeting in `p` elements,
their collision probability under `binaryTestFun` and uniform constant-weight tests (`s ≤ n`)
equals `qNormBinary n s b m p`. -/
theorem collisionProb_binaryTestFun_eq_qNormBinary {n s : ℕ} (hs : s ≤ n) {b m p : ℕ}
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n b) (hT₂ : T₂ ∈ subsetsOfCard n m)
    (hinter : (T₁ ∩ T₂).card = p) (hne : T₁ ≠ T₂) :
    collisionProb binaryTestFun (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂ =
      qNormBinary n s b m p := by
  have hpair : (T₁, T₂) ∈ targetPairs n b m p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  have hp_min : p ≤ min b m :=
    le_min (le_left_of_mem_targetPairs hpair) (le_right_of_mem_targetPairs hpair)
  have hbmp : b + m ≤ n + p := le_of_mem_targetPairs hpair
  rw [binaryTestFun_eq_truncTestFun_one n,
    collisionProb_truncTestFun_eq_qNormTrunc 1 n s hT₁ hT₂ hinter hne,
    qNormTrunc_one_eq_qNormBinary hs hp_min hbmp]

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers for `binaryTestFun` on `subsetsOfCard n d` in terms of `pairProfileCount` and
`renyiCoeffBinary`. -/
theorem sym2_sum_collisionProb_binaryTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    (∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb binaryTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          ((renyiCoeffBinary n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
  simp_rw [binaryTestFun_eq_truncTestFun_one n]
  rw [sym2_sum_collisionProb_truncTestFun_subsetsOfCard 1 hd s N]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p ≤ d := (Finset.mem_range.mp hp).le
  by_cases h2d : d + d ≤ n + p
  · rw [renyiCoeffTrunc_one_eq_renyiCoeffBinary hpd le_rfl hd h2d]
  · rw [pairProfileCount_diag, fourMultinomial_of_gt (by omega), Nat.zero_div, Nat.cast_zero,
      zero_mul, zero_mul]

/-- Explicit binomial-ratio form of `sym2_sum_collisionProb_binaryTestFun_subsetsOfCard` when
`s ≤ n`. -/
theorem sym2_sum_collisionProb_binaryTestFun_subsetsOfCard_explicit {n d s : ℕ} (hd : d ≤ n)
    (hs : s ≤ n) (N : ℕ) :
    (∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb binaryTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          (1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
            (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ N := by
  rw [sym2_sum_collisionProb_binaryTestFun_subsetsOfCard hd s N]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p ≤ d := (Finset.mem_range.mp hp).le
  by_cases h2d : 2 * d ≤ n + p
  · rw [renyiCoeffBinary_diag_div_choose hd hs hpd h2d]
  · rw [pairProfileCount_diag, fourMultinomial_of_gt (by omega), Nat.zero_div, Nat.cast_zero,
      zero_mul, zero_mul]

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers for `binaryTestFun` on `subsetsLeCard n d` in terms of `pairProfileCount` and
`qNormBinary`. -/
theorem sym2_sum_collisionProb_binaryTestFun_subsetsLeCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ z ∈ (subsetsLeCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb binaryTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        (pairProfileCount n l m p : ℝ) * (qNormBinary n s l m p) ^ N := by
  simp_rw [binaryTestFun_eq_truncTestFun_one n]
  rw [sym2_sum_collisionProb_truncTestFun_subsetsLeCard 1 hd s hN]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m hm ↦
    Finset.sum_congr rfl fun p hp ↦ ?_
  have hml : m ≤ l := Finset.mem_range_succ_iff.mp hm
  have hpm : p ≤ m := Finset.mem_range_succ_iff.mp hp
  have hp_min : p ≤ min l m := le_min (le_trans hpm hml) hpm
  by_cases hlmp : l + m ≤ n + p
  · rw [qNormTrunc_one_eq_qNormBinary hs hp_min hlmp]
  · rcases lt_or_eq_of_le hml with hlt | rfl
    · rw [pairProfileCount_of_lt hlt, fourMultinomial_of_gt (by omega), Nat.cast_zero,
        zero_mul, zero_mul]
    · rw [pairProfileCount_diag, fourMultinomial_of_gt (by omega), Nat.zero_div, Nat.cast_zero,
        zero_mul, zero_mul]

/-! ### Corollary 3 (`\label{simple_corollary}`): Constant-weight binary bounds -/

/-- Closed-form uncapped `gammaStar` identity for `binaryTestFun` on `subsetsOfCard n d` under
uniform target and constant-weight test distributions. -/
theorem gammaStar_binaryTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStar binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      (1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (((n.choose s : ℝ) - 2 * (intChoose ((n : ℤ) - d) s : ℝ) +
              2 * (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ N := by
  rw [binaryTestFun_eq_truncTestFun_one n, gammaStar_truncTestFun_subsetsOfCard 1 hd s N]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p ≤ d := (Finset.mem_range.mp hp).le
  by_cases h2d : 2 * d ≤ n + p
  · rw [renyiCoeffTrunc_one_eq_renyiCoeffBinary hpd le_rfl hd (by omega),
      renyiCoeffBinary_diag_sizes_cast_real hd s hpd h2d]
  · rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Corollary 3 part 1 (`\label{simple_corollary}`): closed-form `gammaStarMin` identity for
`binaryTestFun` on `subsetsOfCard n d` under uniform target and constant-weight test distributions,
matching `\eqref{main_cor1}` with
$K(\mathcal{P}_n^s, n, d, d, p) = \binom{n}{s} - 2\binom{n-d}{s} + 2\binom{n-2d+p}{s}$. -/
theorem gammaStarMin_binaryTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (((n.choose s : ℝ) - 2 * (intChoose ((n : ℤ) - d) s : ℝ) +
              2 * (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ N) := by
  rw [binaryTestFun_eq_truncTestFun_one n,
    gammaStarMin_truncTestFun_subsetsOfCard_eq_min_gammaStar 1 hd s N,
    ← binaryTestFun_eq_truncTestFun_one n, gammaStar_binaryTestFun_subsetsOfCard hd s N]

/-- Non-asymptotic failure probability bound for `binaryTestFun` on `subsetsOfCard n d` under
uniform target and constant-weight test distributions (Corollary 3 part 1). -/
theorem gammaProb_binaryTestFun_subsetsOfCard_le {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) (N : ℕ) :
    gammaProb binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (((n.choose s : ℝ) - 2 * (intChoose ((n : ℤ) - d) s : ℝ) +
              2 * (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_subsetsOfCard hd s N, binaryTestFun_eq_truncTestFun_one n]
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  exact gammaProb_le_gammaStarMin (truncTestFun 1) (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d)
    (Measure.uniformOfFinset (subsetsOfCard n s)) N

private lemma sum_fourMultinomial_mul_congr (n d b : ℕ) (f g : ℕ → ℕ → ℝ)
    (hfg : ∀ m p, p ≤ min b m → b + m ≤ n + p → f m p = g m p) :
    (∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
      (fourMultinomial n p (m - p) (b - p) : ℝ) * f m p) =
    ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
      (fourMultinomial n p (m - p) (b - p) : ℝ) * g m p := by
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_min : p ≤ min b m := Finset.mem_range_succ_iff.mp hp
  by_cases hbmp : b + m ≤ n + p
  · rw [hfg m p hp_min hbmp]
  · have hpb : p ≤ b := le_trans hp_min (min_le_left b m)
    have hpm : p ≤ m := le_trans hp_min (min_le_right b m)
    rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Uncapped `gammaStar` identity for `binaryTestFun` on `subsetsLeCard n d` under an exchangeable
target law `Q` with size law `B` and uniform constant-weight tests (`s ≤ n`). -/
theorem gammaStar_binaryTestFun_subsetsLeCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStar binaryTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) := by
  rw [binaryTestFun_eq_truncTestFun_one n, gammaStar_truncTestFun_subsetsLeCard 1 hd s hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 2
  exact sum_fourMultinomial_mul_congr n d b _ _ fun m p hp_min hbmp ↦ by
    rw [qNormTrunc_one_eq_qNormBinary hs hp_min hbmp]

/-- Corollary 3 part 2 (`\label{simple_corollary}`, `\eqref{q_n2}`): closed-form `gammaStarMin`
identity for `binaryTestFun` on `subsetsLeCard n d` under an exchangeable target law `Q` with size
law `B` and uniform constant-weight tests (`s ≤ n`). -/
theorem gammaStarMin_binaryTestFun_subsetsLeCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStarMin binaryTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) := by
  rw [binaryTestFun_eq_truncTestFun_one n, gammaStarMin_truncTestFun_subsetsLeCard 1 hd s hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 3
  exact sum_fourMultinomial_mul_congr n d b _ _ fun m p hp_min hbmp ↦ by
    rw [qNormTrunc_one_eq_qNormBinary hs hp_min hbmp]

/-- Non-asymptotic failure probability bound for `binaryTestFun` on `subsetsLeCard n d` under an
exchangeable target law `Q` with size law `B` supported on `{0, ..., d}` and uniform
constant-weight tests (Corollary 3 part 2). -/
theorem gammaProb_binaryTestFun_subsetsLeCard_le {n d s N : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (hN : 1 ≤ N) {B : Measure ℕ} [IsProbabilityMeasure B] {Q : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] (hB : ∀ᵐ b ∂B, b ≤ d) (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaProb binaryTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_subsetsLeCard hd hs hN hQ, binaryTestFun_eq_truncTestFun_one n]
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  exact gammaProb_le_gammaStarMin (truncTestFun 1) (subsetsLeCard n d) Q
    (hQ.ae_mem_subsetsLeCard hd hB) (Measure.uniformOfFinset (subsetsOfCard n s)) N

/-- Corollary 3 part 3 (`\label{simple_corollary}`): binomial-prior specialization for
`binaryTestFun` on `subsetsLeCard n n` when the target size law is
`ProbabilityTheory.binomial n q` (`q : unitInterval`). -/
theorem gammaStarMin_binaryTestFun_binomial {n s : ℕ} (hs : s ≤ n) {N : ℕ} (hN : 1 ≤ N)
    (q : unitInterval) {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q) :
    gammaStarMin binaryTestFun (subsetsLeCard n n) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) := by
  rw [gammaStarMin_binaryTestFun_subsetsLeCard le_rfl hs hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]

/-- Non-asymptotic failure probability bound for `binaryTestFun` on `subsetsLeCard n n` when the
target size law is `ProbabilityTheory.binomial n q` (Corollary 3 part 3). -/
theorem gammaProb_binaryTestFun_binomial_le {n s N : ℕ} (hs : s ≤ n) (hN : 1 ≤ N)
    (q : unitInterval) {Q : Measure (Finset (Fin n))} [IsProbabilityMeasure Q]
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q) :
    gammaProb binaryTestFun (subsetsLeCard n n) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_binomial hs hN q hQ]
  exact (gammaStarMin_binaryTestFun_subsetsLeCard le_rfl hs hN hQ).symm ▸
    gammaProb_binaryTestFun_subsetsLeCard_le le_rfl hs hN (ae_le_binomial n q) hQ

/-- Direct instantiation of Corollary 3 part 3 on `finsetBernoulli n q`. -/
theorem gammaStarMin_binaryTestFun_finsetBernoulli {n s : ℕ} (hs : s ≤ n) {N : ℕ} (hN : 1 ≤ N)
    (q : unitInterval) :
    gammaStarMin binaryTestFun (subsetsLeCard n n) (finsetBernoulli n q)
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) :=
  gammaStarMin_binaryTestFun_binomial hs hN q (isExchangeableSubsetLaw_finsetBernoulli n q)

/-- Non-asymptotic failure probability bound for `binaryTestFun` under `finsetBernoulli n q` and
uniform constant-weight tests on `subsetsOfCard n s`. -/
theorem gammaProb_binaryTestFun_finsetBernoulli_le {n s N : ℕ} (hs : s ≤ n) (hN : 1 ≤ N)
    (q : unitInterval) :
    gammaProb binaryTestFun (subsetsLeCard n n) (finsetBernoulli n q)
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormBinary n s b m p) ^ N) :=
  gammaProb_binaryTestFun_binomial_le hs hN q (isExchangeableSubsetLaw_finsetBernoulli n q)

/-! ### Corollary 4 (`\label{cor:N*1}`): Bernoulli test designs -/

/-- Bernoulli-design normalized binary collision ratio $q_{\mathcal{P}_n^{\le n}, n, b, m, p,
\kappa}$ (`\eqref{eq:binomial_sample}`), equal to `0` on the diagonal `b = m ∧ p = b` and to
$1 - \sum_{s=0}^n \bigl(\binom{n-b}{s} + \binom{n-m}{s} - 2\binom{n-b-m+p}{s}\bigr)
\kappa^s (1-\kappa)^{n-s}$ otherwise. -/
noncomputable def qNormBinaryBernoulli (n b m p : ℕ) (κ : unitInterval) : ℝ :=
  if b = m ∧ p = b then 0
  else 1 - ∑ s ∈ Finset.range (n + 1),
    ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
      2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) *
      (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)

lemma qNormBinaryBernoulli_def (n b m p : ℕ) (κ : unitInterval) :
    qNormBinaryBernoulli n b m p κ =
      if b = m ∧ p = b then 0
      else 1 - ∑ s ∈ Finset.range (n + 1),
        ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
          2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) *
          (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s) := by rfl

@[simp, grind =]
lemma qNormBinaryBernoulli_diag (n d : ℕ) (κ : unitInterval) :
    qNormBinaryBernoulli n d d d κ = 0 := by
  simp [qNormBinaryBernoulli]

lemma qNormBinaryBernoulli_of_ne {n b m p : ℕ} (hne : ¬ (b = m ∧ p = b)) (κ : unitInterval) :
    qNormBinaryBernoulli n b m p κ =
      1 - ∑ s ∈ Finset.range (n + 1),
        ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
          2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) *
          (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s) := by
  rw [qNormBinaryBernoulli_def, ite_eq_right hne]

private lemma sum_intChoose_sub_mul_bernoulli_pow {n w : ℕ} (hw : w ≤ n) (x : ℝ) :
    ∑ s ∈ Finset.range (n + 1),
        (intChoose ((n : ℤ) - w) s : ℝ) * x ^ s * (1 - x) ^ (n - s) =
      (1 - x) ^ w := by
  have hcast : (n : ℤ) - (w : ℤ) = ((n - w : ℕ) : ℤ) := by omega
  simp_rw [hcast, intChoose_natCast]
  have hsub : Finset.range (n - w + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hterm : ∀ s ∈ Finset.range (n - w + 1),
        ((n - w).choose s : ℝ) * x ^ s * (1 - x) ^ (n - s) =
          (x ^ s * (1 - x) ^ (n - w - s) * ((n - w).choose s : ℝ)) * (1 - x) ^ w :=
      fun s hs ↦ by
        have hle : s ≤ n - w := Finset.mem_range_succ_iff.mp hs
        have hexp : n - s = (n - w - s) + w := by omega
        rw [hexp, pow_add]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← add_pow x (1 - x) (n - w)]
    have h1 : x + (1 - x) = 1 := by ring
    rw [h1, one_pow, one_mul]
  · intro s _ hnot
    rw [Finset.mem_range_succ_iff, not_le] at hnot
    rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero, zero_mul, zero_mul]

/-- Mixed-weight binary collision ratio under `ProbabilityTheory.binomial n κ` equals
`qNormBinaryBernoulli n b m p κ` for all admissible profiles (`p ≤ min b m`,
`b + m ≤ n + p`). -/
theorem qNormTruncMixed_one_binomial_eq_qNormBinaryBernoulli {n b m p : ℕ} (hp : p ≤ min b m)
    (hbmp : b + m ≤ n + p) (κ : unitInterval) :
    qNormTruncMixed 1 n (ProbabilityTheory.binomial n κ) b m p =
      qNormBinaryBernoulli n b m p κ := by
  by_cases hdiag : b = m ∧ p = b
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp
  · rw [qNormTruncMixed_def, qNormBinaryBernoulli_of_ne hdiag]
    have hterm : ∀ s ∈ Finset.range (n + 1),
        qNormTrunc 1 n s b m p * (ProbabilityTheory.binomial n κ).real {s} =
          ((n.choose s : ℝ) * (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) -
            (((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
              2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) *
              (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) := fun s hs ↦ by
      have hsn : s ≤ n := Finset.mem_range_succ_iff.mp hs
      have hpos : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
      rw [qNormTrunc_one_eq_qNormBinary hsn hp hbmp, qNormBinary_of_ne hdiag,
        ProbabilityTheory.binomial_real_singleton]
      field_simp [hpos]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have htot : ∑ s ∈ Finset.range (n + 1),
        (n.choose s : ℝ) * (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s) = 1 := by
      simpa using sum_intChoose_sub_mul_bernoulli_pow (Nat.zero_le n) (κ : ℝ)
    rw [htot]

/-- Closed-form binomial-theorem evaluation of `qNormBinaryBernoulli` (`p ≤ min b m`,
`b + m ≤ n + p`, off-diagonal): the sum over `s` collapses to
$1 - \bigl((1-\kappa)^b + (1-\kappa)^m - 2(1-\kappa)^{b+m-p}\bigr)$. -/
theorem qNormBinaryBernoulli_eq_pow {n b m p : ℕ} (hp : p ≤ min b m) (hbmp : b + m ≤ n + p)
    (hne : ¬ (b = m ∧ p = b)) (κ : unitInterval) :
    qNormBinaryBernoulli n b m p κ =
      1 - ((1 - (κ : ℝ)) ^ b + (1 - (κ : ℝ)) ^ m - 2 * (1 - (κ : ℝ)) ^ (b + m - p)) := by
  have hpb : p ≤ b := le_trans hp (min_le_left b m)
  have hpm : p ≤ m := le_trans hp (min_le_right b m)
  have hbn : b ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hbmp_le : b + m - p ≤ n := by omega
  have harg : (n : ℤ) - b - m + p = (n : ℤ) - ((b + m - p : ℕ) : ℤ) := by omega
  rw [qNormBinaryBernoulli_of_ne hne]
  have hsplit : (∑ s ∈ Finset.range (n + 1),
      ((intChoose ((n : ℤ) - b) s : ℝ) + (intChoose ((n : ℤ) - m) s : ℝ) -
        2 * (intChoose ((n : ℤ) - b - m + p) s : ℝ)) *
        (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) =
      (∑ s ∈ Finset.range (n + 1),
        (intChoose ((n : ℤ) - b) s : ℝ) * (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) +
      (∑ s ∈ Finset.range (n + 1),
        (intChoose ((n : ℤ) - m) s : ℝ) * (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) -
      2 * (∑ s ∈ Finset.range (n + 1),
        (intChoose ((n : ℤ) - ((b + m - p : ℕ) : ℤ)) s : ℝ) *
          (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) := by
    rw [harg, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_intChoose_sub_mul_bernoulli_pow hbn (κ : ℝ),
    sum_intChoose_sub_mul_bernoulli_pow hmn (κ : ℝ),
    sum_intChoose_sub_mul_bernoulli_pow hbmp_le (κ : ℝ)]

/-- Diagonal target-size simplification of `qNormBinaryBernoulli` for `p < d`. -/
lemma qNormBinaryBernoulli_diag_sizes {n d p : ℕ} (hpd : p < d) (κ : unitInterval) :
    qNormBinaryBernoulli n d d p κ =
      1 - 2 * ∑ s ∈ Finset.range (n + 1),
        ((intChoose ((n : ℤ) - d) s : ℝ) - (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) *
          (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s) := by
  have hne : ¬ (d = d ∧ p = d) := by omega
  rw [qNormBinaryBernoulli_of_ne hne, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have harg : (n : ℤ) - d - d + p = (n : ℤ) - 2 * d + p := by ring
  rw [harg]
  ring

/-- Corollary 4 part 1 (`\label{cor:N*1}`): closed-form `gammaStarMin` identity for
`binaryTestFun` on `subsetsOfCard n d` under uniform target law and any exchangeable test design
`R` with `ProbabilityTheory.binomial n κ` cardinality law. -/
theorem gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli {n d : ℕ} (hd : d ≤ n)
    (κ : unitInterval) {R : Measure (Finset (Fin n))} [IsFiniteMeasure R]
    (hR : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n κ) R) (N : ℕ) :
    gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) R N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (1 - 2 * ∑ s ∈ Finset.range (n + 1),
              ((intChoose ((n : ℤ) - d) s : ℝ) - (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) *
                (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) ^ N) := by
  rw [binaryTestFun_eq_truncTestFun_one n,
    gammaStarMin_truncTestFun_subsetsOfCard_mixed 1 hd hR N]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p < d := Finset.mem_range.mp hp
  by_cases h2d : d + d ≤ n + p
  · rw [qNormTruncMixed_one_binomial_eq_qNormBinaryBernoulli (by simp [hpd.le]) h2d κ,
      qNormBinaryBernoulli_diag_sizes hpd κ]
  · rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Non-asymptotic failure probability bound for `binaryTestFun` on `subsetsOfCard n d` under
uniform target law and an exchangeable probability test law `R` with `binomial n κ` size law
(Corollary 4 part 1). -/
theorem gammaProb_binaryTestFun_subsetsOfCard_bernoulli_le {n d : ℕ} (hd : d ≤ n)
    (κ : unitInterval) {R : Measure (Finset (Fin n))} [IsProbabilityMeasure R]
    (hR : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n κ) R) (N : ℕ) :
    gammaProb binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) R N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (1 - 2 * ∑ s ∈ Finset.range (n + 1),
              ((intChoose ((n : ℤ) - d) s : ℝ) - (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) *
                (κ : ℝ) ^ s * (1 - (κ : ℝ)) ^ (n - s)) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli hd κ hR N,
    binaryTestFun_eq_truncTestFun_one n]
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  exact gammaProb_le_gammaStarMin (truncTestFun 1) (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d) R N

/-- Instantiation of Corollary 4 part 1 on the canonical Bernoulli test design
`finsetBernoulli n κ`, together with its closed-form $(1 - \kappa)$ power evaluation. -/
theorem gammaStarMin_binaryTestFun_subsetsOfCard_finsetBernoulli {n d : ℕ} (hd : d ≤ n)
    (κ : unitInterval) (N : ℕ) :
    gammaStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) (finsetBernoulli n κ) N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (1 - 2 * ((1 - (κ : ℝ)) ^ d - (1 - (κ : ℝ)) ^ (2 * d - p))) ^ N) := by
  rw [gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli hd κ
    (isExchangeableSubsetLaw_finsetBernoulli n κ) N]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p < d := Finset.mem_range.mp hp
  by_cases h2d : d + d ≤ n + p
  · rw [← qNormBinaryBernoulli_diag_sizes hpd κ,
      qNormBinaryBernoulli_eq_pow (by simp [hpd.le]) h2d (by omega) κ]
    have h2 : d + d - p = 2 * d - p := by omega
    rw [h2]
    ring
  · rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Non-asymptotic failure probability bound for `binaryTestFun` on `subsetsOfCard n d` under
`finsetBernoulli n κ` tests in closed $(1 - \kappa)$ power form. -/
theorem gammaProb_binaryTestFun_subsetsOfCard_finsetBernoulli_le {n d : ℕ} (hd : d ≤ n)
    (κ : unitInterval) (N : ℕ) :
    gammaProb binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d)) (finsetBernoulli n κ) N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (1 - 2 * ((1 - (κ : ℝ)) ^ d - (1 - (κ : ℝ)) ^ (2 * d - p))) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_subsetsOfCard_finsetBernoulli hd κ N,
    gammaStarMin_binaryTestFun_subsetsOfCard_bernoulli hd κ
      (isExchangeableSubsetLaw_finsetBernoulli n κ) N]
  exact gammaProb_binaryTestFun_subsetsOfCard_bernoulli_le hd κ
    (isExchangeableSubsetLaw_finsetBernoulli n κ) N

/-- Corollary 4 part 2 (`\label{cor:N*1}`, `\eqref{eq:binomial_sample}`): closed-form
`gammaStarMin` identity for `binaryTestFun` on `subsetsLeCard n n` when `Q` has target-size law
`binomial n q` and `R` has test-size law `binomial n κ`. -/
theorem gammaStarMin_binaryTestFun_binomial_bernoulli (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (q κ : unitInterval) {Q R : Measure (Finset (Fin n))} [IsFiniteMeasure R]
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q)
    (hR : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n κ) R) :
    gammaStarMin binaryTestFun (subsetsLeCard n n) Q R N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) *
                (qNormBinaryBernoulli n b m p κ) ^ N) := by
  rw [binaryTestFun_eq_truncTestFun_one n,
    gammaStarMin_truncTestFun_subsetsLeCard_mixed 1 le_rfl hN hQ hR]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]
  congr 3
  exact sum_fourMultinomial_mul_congr n n b _ _ fun m p hp_min hbmp ↦ by
    rw [qNormTruncMixed_one_binomial_eq_qNormBinaryBernoulli hp_min hbmp κ]

/-- Non-asymptotic failure probability bound for `binaryTestFun` under binomial target-size and
test-size laws (Corollary 4 part 2, `\eqref{eq:binomial_sample}`). -/
theorem gammaProb_binaryTestFun_binomial_bernoulli_le {n N : ℕ} (hN : 1 ≤ N)
    (q κ : unitInterval) {Q R : Measure (Finset (Fin n))} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R]
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q)
    (hR : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n κ) R) :
    gammaProb binaryTestFun (subsetsLeCard n n) Q R N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) *
                (qNormBinaryBernoulli n b m p κ) ^ N) := by
  rw [← gammaStarMin_binaryTestFun_binomial_bernoulli n hN q κ hQ hR,
    binaryTestFun_eq_truncTestFun_one n]
  exact gammaProb_le_gammaStarMin (truncTestFun 1) (subsetsLeCard n n) Q
    (hQ.ae_mem_subsetsLeCard le_rfl (ae_le_binomial n q)) R N

/-- Direct instantiation of Corollary 4 part 2 (`gammaStarMin` identity) on `finsetBernoulli n q`
and `finsetBernoulli n κ`. -/
theorem gammaStarMin_binaryTestFun_finsetBernoulli_bernoulli {n N : ℕ} (hN : 1 ≤ N)
    (q κ : unitInterval) :
    gammaStarMin binaryTestFun (subsetsLeCard n n) (finsetBernoulli n q) (finsetBernoulli n κ) N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) *
                (qNormBinaryBernoulli n b m p κ) ^ N) :=
  gammaStarMin_binaryTestFun_binomial_bernoulli n hN q κ
    (isExchangeableSubsetLaw_finsetBernoulli n q)
    (isExchangeableSubsetLaw_finsetBernoulli n κ)

/-- Direct instantiation of Corollary 4 part 2 on `finsetBernoulli n q` and
`finsetBernoulli n κ`. -/
theorem gammaProb_binaryTestFun_finsetBernoulli_bernoulli_le {n N : ℕ} (hN : 1 ≤ N)
    (q κ : unitInterval) :
    gammaProb binaryTestFun (subsetsLeCard n n) (finsetBernoulli n q) (finsetBernoulli n κ) N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) *
                (qNormBinaryBernoulli n b m p κ) ^ N) :=
  gammaProb_binaryTestFun_binomial_bernoulli_le hN q κ
    (isExchangeableSubsetLaw_finsetBernoulli n q)
    (isExchangeableSubsetLaw_finsetBernoulli n κ)

/-! ### Section 4.7 (`\label{sec:4.6}`), Corollary 5 (`\label{simple_corollary_lies}`): Lies -/

/-- Min-capped $L$-lie union-bound functional refining `gammaLieStar`. -/
noncomputable def gammaLieStarMin {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) : ℝ :=
  ∑ T₁ ∈ Tset, Q.real {T₁} *
    min 1 (∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l)

lemma gammaLieStarMin_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) :
    gammaLieStarMin f Tset Q R L N =
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        min 1 (∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l) := by rfl

/-- `gammaLieStarMin` never exceeds `gammaLieStar`. -/
theorem gammaLieStarMin_le_gammaLieStar {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) :
    gammaLieStarMin f Tset Q R L N ≤ gammaLieStar f Tset Q R L N := by
  rw [gammaLieStarMin_def, gammaLieStar_def]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (min_le_right 1 _) measureReal_nonneg

private lemma measurableSet_not_isUniquelyIdentifiedLLies {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq υ]
    (f : χ → τ → υ) (Tset : Finset τ) (L N : ℕ) (T₁ : τ) :
    MeasurableSet {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} := by
  classical
  have hevent : {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} =
      ⋃ T₂ ∈ Tset.erase T₁,
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ 2 * L} := by
    ext D
    simp only [Set.mem_ofPred_eq, isUniquelyIdentifiedLLies_iff_minHammingDist,
      not_forall, not_le, Set.mem_iUnion, Finset.mem_erase, Nat.lt_succ_iff]
    exact ⟨fun ⟨T₂, hT₂, hne, hle⟩ ↦ ⟨T₂, ⟨hne, hT₂⟩, hle⟩,
      fun ⟨T₂, ⟨hne, hT₂⟩, hle⟩ ↦ ⟨T₂, hT₂, hne, hle⟩⟩
  rw [hevent]
  refine Finset.measurableSet_biUnion (Tset.erase T₁) fun T₂ _ ↦ ?_
  let hdFun : (Fin N → χ) → ℕ :=
    fun D ↦ ∑ i : Fin N, if f (D i) T₁ ≠ f (D i) T₂ then 1 else 0
  have hmeas_hd : Measurable hdFun :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (show Measurable fun X : χ ↦ if f X T₁ ≠ f X T₂ then (1 : ℕ) else 0 from
        fun _ _ ↦ MeasurableSet.of_discrete).comp (measurable_pi_apply i)
  have hpre : {D : Fin N → χ |
      hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ 2 * L} =
      hdFun ⁻¹' Set.Iic (2 * L) := by
    ext D
    simp [hdFun, hammingDist, Finset.card_filter]
  rw [hpre]
  exact MeasurableSet.preimage MeasurableSet.of_discrete hmeas_hd

/-- Min-capped $L$-lie failure probability upper bound: `gammaLieProb` is bounded above by
`gammaLieStarMin`. -/
theorem gammaLieProb_le_gammaLieStarMin {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (L N : ℕ) :
    gammaLieProb f Tset Q R L N ≤ gammaLieStarMin f Tset Q R L N := by
  rw [gammaLieProb_def,
    prod_real_eq_sum_finset Tset Q hQ (Measure.pi (fun _ : Fin N ↦ R))
      {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedLLies f Tset P.2 L P.1}
      (fun T₁ _ ↦ measurableSet_not_isUniquelyIdentifiedLLies f Tset L N T₁),
    gammaLieStarMin_def]
  refine Finset.sum_le_sum fun T₁ _ ↦ mul_le_mul_of_nonneg_left (le_min measureReal_le_one ?_)
    measureReal_nonneg
  change (Measure.pi fun _ : Fin N ↦ R).real
    {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} ≤ _
  have heq : {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} =
      ⋃ T₂ ∈ Tset.erase T₁, ⋃ l ∈ Finset.range (2 * L + 1),
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} := by
    ext D
    simp only [Set.mem_ofPred_eq, isUniquelyIdentifiedLLies_iff_minHammingDist,
      not_forall, not_le, Nat.lt_succ_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_range]
    exact ⟨fun ⟨T₂, hT₂, hne, hle⟩ ↦ ⟨T₂, ⟨hne, hT₂⟩, _, hle, rfl⟩,
      fun ⟨T₂, ⟨hne, hT₂⟩, _, hl, hEq⟩ ↦ ⟨T₂, hT₂, hne, hEq ▸ hl⟩⟩
  rw [heq]
  refine le_trans (measureReal_biUnion_finset_le (Tset.erase T₁) _)
    (Finset.sum_le_sum fun T₂ _ ↦ ?_)
  refine le_trans (measureReal_biUnion_finset_le (Finset.range (2 * L + 1)) _)
    (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [prob_hammingDist_eq]

/-- Corollary 5 (`\label{simple_corollary_lies}`) uncapped form: exact evaluation of `gammaLieStar`
for `binaryTestFun` on `subsetsOfCard n d` under uniform target and constant-weight test
distributions (`d ≤ n`, `s ≤ n`). -/
theorem gammaLieStar_binaryTestFun_subsetsOfCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (L N : ℕ) :
    gammaLieStar binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) L N =
      (1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ∑ l ∈ Finset.range (2 * L + 1),
              (N.choose l : ℝ) *
                (1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ (N - l) *
                (2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ l := by
  rw [gammaLieStar_def]
  refine sum_subsetsOfCard_uniform_mul_of_const hd _ _ fun T₁ hT₁ ↦ ?_
  refine sum_erase_subsetsOfCard_of_profile hd hT₁ _ _ fun p hpd T₂ hT₂ hne hinter ↦ ?_
  have hpair : (T₁, T₂) ∈ targetPairs n d d p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  have h2d : 2 * d ≤ n + p := by have := le_of_mem_targetPairs hpair; omega
  have hcol : collisionProb binaryTestFun (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂ =
      1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
        (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ) := by
    rw [collisionProb_uniformOfFinset_subsetsOfCard,
      renyiCount_binaryTestFun_subsetsOfCard le_rfl hpair,
      renyiCoeffBinary_diag_div_choose hd hs hpd.le h2d]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hcol]
  ring

/-- Corollary 5 (`\label{simple_corollary_lies}`) min-capped form matching `\eqref{main_cor1}`:
exact evaluation of `gammaLieStarMin` for `binaryTestFun` on `subsetsOfCard n d` (`d ≤ n`,
`s ≤ n`). -/
theorem gammaLieStarMin_binaryTestFun_subsetsOfCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (L N : ℕ) :
    gammaLieStarMin binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) L N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ∑ l ∈ Finset.range (2 * L + 1),
              (N.choose l : ℝ) *
                (1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ (N - l) *
                (2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ l) := by
  rw [gammaLieStarMin_def]
  refine sum_subsetsOfCard_uniform_mul_of_const hd _ _ fun T₁ hT₁ ↦ ?_
  congr 1
  refine sum_erase_subsetsOfCard_of_profile hd hT₁ _ _ fun p hpd T₂ hT₂ _ hinter ↦ ?_
  have hpair : (T₁, T₂) ∈ targetPairs n d d p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  have h2d : 2 * d ≤ n + p := by have := le_of_mem_targetPairs hpair; omega
  rw [collisionProb_uniformOfFinset_subsetsOfCard,
    renyiCount_binaryTestFun_subsetsOfCard le_rfl hpair,
    renyiCoeffBinary_diag_div_choose hd hs hpd.le h2d]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Non-asymptotic $L$-lie failure probability bound for `binaryTestFun` on `subsetsOfCard n d`
(Corollary 5, `\label{simple_corollary_lies}`). -/
theorem gammaLieProb_binaryTestFun_subsetsOfCard_le {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (L N : ℕ) :
    gammaLieProb binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) L N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ∑ l ∈ Finset.range (2 * L + 1),
              (N.choose l : ℝ) *
                (1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ (N - l) *
                (2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                  (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ l) := by
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  rw [← gammaLieStarMin_binaryTestFun_subsetsOfCard hd hs L N]
  exact gammaLieProb_le_gammaLieStarMin binaryTestFun (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d)
    (Measure.uniformOfFinset (subsetsOfCard n s)) L N

/-- Exact evaluation of the unordered `Sym2` sum inside `exactLiesThresholdN` (`\eqref{eq:N_0L}`)
for `binaryTestFun` on `subsetsOfCard n d` (`d ≤ n`, `s ≤ n`). -/
theorem sym2_sum_lies_binaryTestFun_subsetsOfCard {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (L N : ℕ) :
    (∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) *
            (collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ (N - l) *
            (1 - collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          ∑ l ∈ Finset.range (2 * L + 1),
            (N.choose l : ℝ) *
              (1 - 2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ (N - l) *
              (2 * ((intChoose ((n : ℤ) - d) s : ℝ) -
                (intChoose ((n : ℤ) - 2 * d + p) s : ℝ)) / (n.choose s : ℝ)) ^ l := by
  have hpos_d : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hsym := sum_erase_symm_eq_two_mul_sym2_of_decidableEq (subsetsOfCard n d)
    (fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
      (N.choose l : ℝ) *
        (collisionProb binaryTestFun
          (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ (N - l) *
        (1 - collisionProb binaryTestFun
          (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ l)
    (fun T₁ T₂ ↦ by simp only [collisionProb_comm])
  have hunif : ∀ T₁ ∈ subsetsOfCard n d,
      (Measure.uniformOfFinset (subsetsOfCard n d)).real {T₁} = (n.choose d : ℝ)⁻¹ :=
      fun T₁ hT₁ ↦ by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
      card_subsetsOfCard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hlhs : gammaLieStar binaryTestFun (subsetsOfCard n d)
      (Measure.uniformOfFinset (subsetsOfCard n d))
      (Measure.uniformOfFinset (subsetsOfCard n s)) L N =
      (n.choose d : ℝ)⁻¹ * (2 * ∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) *
            (collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ (N - l) *
            (1 - collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z) := by
    rw [gammaLieStar_def, ← hsym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
    rw [hunif T₁ hT₁]
  apply mul_left_cancel₀ two_ne_zero
  apply mul_left_cancel₀ (inv_ne_zero hpos_d)
  rw [← hlhs, gammaLieStar_binaryTestFun_subsetsOfCard hd hs L N, one_div]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hcast := pairProfileCount_cast_real (n := n) le_rfl (Finset.mem_range.mp hp)
  rw [ite_eq_right (lt_irrefl d)] at hcast
  have h2 : (fourMultinomial n p (d - p) (d - p) : ℝ) =
      2 * (pairProfileCount n d d p : ℝ) := by linarith
  rw [h2, mul_assoc]

/-! ### Solvability and automatic threshold-nonemptiness bridges -/

/-- Under a solvable search problem where every test in `Dset` has strictly positive `R`-mass,
every pair of distinct targets in `Tset` has collision probability strictly below `1`. -/
theorem collisionProb_lt_one_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ}
    {R : Measure χ} [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) {T₁ T₂ : τ} (hT₁ : T₁ ∈ Tset) (hT₂ : T₂ ∈ Tset)
    (hne : T₁ ≠ T₂) :
    collisionProb f R T₁ T₂ < 1 := by
  rw [isSolvableSearch_iff] at hsolv
  obtain ⟨X₀, hX₀_mem, hX₀_sep⟩ := hsolv T₁ hT₁ T₂ hT₂ hne
  have hdisj : Disjoint {X : χ | f X T₁ = f X T₂} ({X₀} : Set χ) :=
    Set.disjoint_singleton_right.mpr hX₀_sep
  have hunion : R.real ({X : χ | f X T₁ = f X T₂} ∪ {X₀}) =
      collisionProb f R T₁ T₂ + R.real {X₀} := by
    rw [collisionProb_def]
    exact measureReal_union hdisj MeasurableSet.of_discrete
  have hle : R.real ({X : χ | f X T₁ = f X T₂} ∪ {X₀}) ≤ 1 := measureReal_le_one
  have hX₀_pos : 0 < R.real {X₀} := hpos X₀ hX₀_mem
  linarith

private lemma tendsto_choose_mul_pow_sub_atTop {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (l : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.choose l : ℝ) * p ^ (N - l) * (1 - p) ^ l) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat (l + 1)]
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · refine tendsto_const_nhds.congr fun M ↦ ?_
    have hsub : M + (l + 1) - l = M + 1 := by omega
    rw [hsub, zero_pow (by omega), mul_zero, zero_mul]
  · have hr : 1 < p⁻¹ := (one_lt_inv₀ hp_pos).mpr hp₁
    have hpow0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ l * p ^ N) atTop (nhds 0) := by
      refine (tendsto_pow_const_div_const_pow_of_one_lt l hr).congr fun N ↦ ?_
      rw [inv_pow, div_inv_eq_mul]
    have hshift : Tendsto
        (fun M : ℕ ↦ (((M + (l + 1) : ℕ) : ℝ) ^ l * p ^ (M + (l + 1))) *
          ((p ^ l)⁻¹ * (1 - p) ^ l))
        atTop (nhds 0) := by
      simpa using (hpow0.comp (tendsto_add_atTop_nat (l + 1))).mul_const ((p ^ l)⁻¹ * (1 - p) ^ l)
    refine squeeze_zero (fun M ↦ ?_) (fun M ↦ ?_) hshift
    · have h1m : 0 ≤ 1 - p := by linarith
      positivity
    · have hsub : M + (l + 1) - l = M + 1 := by omega
      have hchoose : ((M + (l + 1)).choose l : ℝ) ≤ ((M + (l + 1) : ℕ) : ℝ) ^ l := by
        exact_mod_cast Nat.choose_le_pow (M + (l + 1)) l
      have h1m : 0 ≤ 1 - p := by linarith
      have hp_ne : p ^ l ≠ 0 := pow_ne_zero l hp_pos.ne'
      rw [hsub]
      calc
        ((M + (l + 1)).choose l : ℝ) * p ^ (M + 1) * (1 - p) ^ l
            ≤ ((M + (l + 1) : ℕ) : ℝ) ^ l * p ^ (M + 1) * (1 - p) ^ l := by
              gcongr
        _ = (((M + (l + 1) : ℕ) : ℝ) ^ l * p ^ (M + (l + 1))) *
              ((p ^ l)⁻¹ * (1 - p) ^ l) := by
              have hexp : M + (l + 1) = (M + 1) + l := by omega
              rw [hexp, pow_add]
              field_simp [hp_ne]
              ring

private lemma tendsto_finset_sum_nhds_zero {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, g i N) atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Under a solvable search problem with positive `R`-weights on `Dset`, `gammaStar` converges to
`0` as `N → ∞`. -/
theorem tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) :
    Tendsto (gammaStar f Tset Q R) atTop (nhds 0) := by
  rw [funext (gammaStar_def f Tset Q R)]
  refine tendsto_finset_sum_nhds_zero Tset fun T₁ hT₁ ↦ ?_
  suffices hsum : Tendsto (fun N : ℕ ↦ ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N)
      atTop (nhds 0) by
    simpa using hsum.const_mul (Q.real {T₁})
  refine tendsto_finset_sum_nhds_zero (Tset.erase T₁) fun T₂ hT₂ ↦ ?_
  obtain ⟨hne, hT₂_mem⟩ := Finset.mem_erase.mp hT₂
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (collisionProb_nonneg f R T₁ T₂)
    (collisionProb_lt_one_of_isSolvableSearch hsolv hpos hT₁ hT₂_mem hne.symm)

/-- Under a solvable search problem with positive `R`-weights on `Dset`, `gammaStarMin` converges
to `0` as `N → ∞`. -/
theorem tendsto_gammaStarMin_atTop_nhds_zero_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) :
    Tendsto (gammaStarMin f Tset Q R) atTop (nhds 0) := by
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ gammaStarMin_le_gammaStar f Tset Q R N)
    (tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch Q hsolv hpos)
  rw [gammaStarMin_def]
  refine Finset.sum_nonneg fun T₁ _ ↦ mul_nonneg measureReal_nonneg (le_min zero_le_one ?_)
  exact Finset.sum_nonneg fun T₂ _ ↦ pow_nonneg (collisionProb_nonneg f R T₁ T₂) N

/-- Automatic threshold-nonemptiness for `gammaStar`: for every `0 < γ`, there exists `N ≥ 1` with
`gammaStar f Tset Q R N < γ`. -/
theorem exists_gammaStar_lt_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1, gammaStar f Tset Q R N < γ := by
  have hev := (tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch Q hsolv hpos).eventually
    (gt_mem_nhds hγ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max 1 N₀, le_max_left 1 N₀, hN₀ (max 1 N₀) (le_max_right 1 N₀)⟩

/-- Automatic threshold-nonemptiness for `gammaStarMin`: for every `0 < γ`, there exists `N ≥ 1`
with `gammaStarMin f Tset Q R N < γ`. -/
theorem exists_gammaStarMin_lt_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1, gammaStarMin f Tset Q R N < γ := by
  obtain ⟨N, hN, hlt⟩ := exists_gammaStar_lt_of_isSolvableSearch Q hsolv hpos hγ
  exact ⟨N, hN, lt_of_le_of_lt (gammaStarMin_le_gammaStar f Tset Q R N) hlt⟩

/-- Under a solvable search problem with positive `R`-weights on `Dset`, `gammaLieStar` converges
to `0` as `N → ∞` for every fixed lie budget `L`. -/
theorem tendsto_gammaLieStar_atTop_nhds_zero_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) (L : ℕ) :
    Tendsto (gammaLieStar f Tset Q R L) atTop (nhds 0) := by
  rw [funext (gammaLieStar_def f Tset Q R L)]
  refine tendsto_finset_sum_nhds_zero Tset fun T₁ hT₁ ↦ ?_
  suffices hsum : Tendsto (fun N : ℕ ↦ ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l) atTop (nhds 0) by
    simpa using hsum.const_mul (Q.real {T₁})
  refine tendsto_finset_sum_nhds_zero (Tset.erase T₁) fun T₂ hT₂ ↦ ?_
  obtain ⟨hne, hT₂_mem⟩ := Finset.mem_erase.mp hT₂
  refine tendsto_finset_sum_nhds_zero (Finset.range (2 * L + 1)) fun l _ ↦ ?_
  exact tendsto_choose_mul_pow_sub_atTop (collisionProb_nonneg f R T₁ T₂)
    (collisionProb_lt_one_of_isSolvableSearch hsolv hpos hT₁ hT₂_mem hne.symm) l

/-- Automatic threshold-nonemptiness for `gammaLieStar`: for every `L` and `0 < γ`, there exists
`N ≥ 1` with `gammaLieStar f Tset Q R L N < γ`. -/
theorem exists_gammaLieStar_lt_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} (Q : Measure τ) {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) (L : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1, gammaLieStar f Tset Q R L N < γ := by
  have hev := (tendsto_gammaLieStar_atTop_nhds_zero_of_isSolvableSearch Q hsolv hpos L).eventually
    (gt_mem_nhds hγ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max 1 N₀, le_max_left 1 N₀, hN₀ (max 1 N₀) (le_max_right 1 N₀)⟩

/-- Asymptotic vanishing of the unordered `Sym2` exact-recovery collision sum as `N → ∞` under a
solvable search problem with positive `R`-weights on `Dset`. -/
theorem tendsto_sym2_collisionProb_pow_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) :
    Tendsto (fun N : ℕ ↦ ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
        fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) atTop (nhds 0) := by
  refine tendsto_finset_sum_nhds_zero _ fun z hz ↦ ?_
  rw [Finset.mem_filter, Finset.mem_sym2_iff] at hz
  induction z using Sym2.ind with
  | _ T₁ T₂ =>
    have hne : T₁ ≠ T₂ := by simpa [Sym2.mk_isDiag_iff] using hz.2
    have hT₁ : T₁ ∈ Tset := hz.1 T₁ (Sym2.mem_mk_left T₁ T₂)
    have hT₂ : T₂ ∈ Tset := hz.1 T₂ (Sym2.mem_mk_right T₁ T₂)
    simp only [Sym2.lift_mk]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (collisionProb_nonneg f R T₁ T₂)
      (collisionProb_lt_one_of_isSolvableSearch hsolv hpos hT₁ hT₂ hne)

/-- Automatic threshold-nonemptiness for the exact-recovery `Sym2` collision sum (`\eqref{eq:N_0}`).
-/
theorem exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1 := by
  have hev := (tendsto_sym2_collisionProb_pow_of_isSolvableSearch hsolv hpos).eventually
    (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max 1 N₀, le_max_left 1 N₀, hN₀ (max 1 N₀) (le_max_right 1 N₀)⟩

/-- Asymptotic vanishing of the unordered `Sym2` $L$-lie exact-recovery sum (`\eqref{eq:N_0L}`) as
`N → ∞` under a solvable search problem with positive `R`-weights on `Dset`. -/
theorem tendsto_sym2_lies_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) (L : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
        (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
          (1 - collisionProb f R T₁ T₂) ^ l,
        fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z) atTop (nhds 0) := by
  refine tendsto_finset_sum_nhds_zero _ fun z hz ↦ ?_
  rw [Finset.mem_filter, Finset.mem_sym2_iff] at hz
  induction z using Sym2.ind with
  | _ T₁ T₂ =>
    have hne : T₁ ≠ T₂ := by simpa [Sym2.mk_isDiag_iff] using hz.2
    have hT₁ : T₁ ∈ Tset := hz.1 T₁ (Sym2.mem_mk_left T₁ T₂)
    have hT₂ : T₂ ∈ Tset := hz.1 T₂ (Sym2.mem_mk_right T₁ T₂)
    simp only [Sym2.lift_mk]
    refine tendsto_finset_sum_nhds_zero (Finset.range (2 * L + 1)) fun l _ ↦ ?_
    exact tendsto_choose_mul_pow_sub_atTop (collisionProb_nonneg f R T₁ T₂)
      (collisionProb_lt_one_of_isSolvableSearch hsolv hpos hT₁ hT₂ hne) l

/-- Automatic threshold-nonemptiness for `exactLiesThresholdN` (`\eqref{eq:N_0L}`). -/
theorem exists_sym2_lies_lt_one_of_isSolvableSearch {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq τ]
    {f : χ → τ → υ} {Dset : Finset χ} {Tset : Finset τ} {R : Measure χ}
    [IsProbabilityMeasure R] (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) (L : ℕ) :
    ∃ N : ℕ, 2 * L ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1 := by
  have hev := (tendsto_sym2_lies_of_isSolvableSearch hsolv hpos L).eventually
    (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max (2 * L) N₀, le_max_left (2 * L) N₀, hN₀ (max (2 * L) N₀) (le_max_right (2 * L) N₀)⟩

/-- Weak-recovery deterministic design existence for all
`N ≥ thresholdN (gammaStarMin f Tset Q R) γ` without manual threshold-nonemptiness hypotheses. -/
theorem exists_weak_recovery_of_ge_thresholdN_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] [Countable τ] [DecidableEq τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {Q : Measure τ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) {R : Measure χ} [IsProbabilityMeasure R]
    (hR : R (Dset : Set χ)ᶜ = 0) (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) {γ : ℝ} (hγ : 0 < γ) :
    ∀ N ≥ thresholdN (gammaStarMin f Tset Q R) γ,
      ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
        1 - γ ≤ Q.real {T : τ | T ∈ Tset ∧ DesignSeparates f Tset D T} :=
  exists_weak_recovery_of_ge_thresholdN hQ hR (gammaStarMin f Tset Q R)
    (fun N _ ↦ gammaProb_le_gammaStarMin f Tset Q hQ R N)
    (exists_gammaStarMin_lt_of_isSolvableSearch Q hsolv hpos hγ)

/-- Exact-recovery deterministic design existence for all `N ≥ exactThresholdN f Tset R` without
manual threshold-nonemptiness hypotheses. -/
theorem exists_exact_design_of_ge_exactThresholdN_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0) (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) :
    ∀ N ≥ exactThresholdN f Tset R,
      ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧ DesignSeparatesAll f Tset D :=
  exists_exact_design_of_ge_exactThresholdN hR
    (exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch hsolv hpos)

/-- $L$-lie exact-recovery deterministic design existence for all
`N ≥ exactLiesThresholdN f Tset R L` without manual threshold-nonemptiness hypotheses. -/
theorem exists_exact_lies_design_of_ge_exactLiesThresholdN_of_isSolvableSearch {χ τ υ : Type*}
    [MeasurableSpace χ] [DiscreteMeasurableSpace χ] [DecidableEq υ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0) (hsolv : IsSolvableSearch f Dset Tset)
    (hpos : ∀ X ∈ Dset, 0 < R.real {X}) (L : ℕ) :
    ∀ N ≥ exactLiesThresholdN f Tset R L,
      ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
        ∀ T ∈ Tset, IsUniquelyIdentifiedLLies f Tset D L T :=
  exists_exact_lies_design_of_ge_exactLiesThresholdN hR
    (exists_sym2_lies_lt_one_of_isSolvableSearch hsolv hpos L)

/-! ### Specializations to `additiveTestFun` (`1 ≤ s < n`) and `binaryTestFun` (`1 ≤ s ≤ n - d`) -/

/-- Under `additiveTestFun` with $1 \le s < n$, every target family `Tset` on `Fin n` is solvable
by constant-weight tests `subsetsOfCard n s`. -/
theorem isSolvableSearch_additiveTestFun_subsetsOfCard {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n)
    (Tset : Finset (Finset (Fin n))) :
    IsSolvableSearch additiveTestFun (subsetsOfCard n s) Tset := by
  rw [isSolvableSearch_iff]
  intro T₁ _ T₂ _ hne
  exact exists_mem_subsetsOfCard_additiveTestFun_ne hs₁ hs₂ hne

/-- Under `binaryTestFun` with $1 \le s \le n - d$, the bounded-weight target family
`subsetsLeCard n d` is solvable by constant-weight tests `subsetsOfCard n s`. -/
theorem isSolvableSearch_binaryTestFun_subsetsLeCard {n d s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ n - d) :
    IsSolvableSearch binaryTestFun (subsetsOfCard n s) (subsetsLeCard n d) := by
  rw [isSolvableSearch_iff]
  intro T₁ hT₁ T₂ hT₂ hne
  exact exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsLeCard hs₁ hs₂ hT₁ hT₂ hne

/-- Under `binaryTestFun` with $1 \le s \le n - d$, the constant-weight target family
`subsetsOfCard n d` is solvable by constant-weight tests `subsetsOfCard n s`. -/
theorem isSolvableSearch_binaryTestFun_subsetsOfCard {n d s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ n - d) :
    IsSolvableSearch binaryTestFun (subsetsOfCard n s) (subsetsOfCard n d) := by
  rw [isSolvableSearch_iff]
  intro T₁ hT₁ T₂ hT₂ hne
  exact exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsOfCard hs₁ hs₂ hT₁ hT₂ hne

/-- Every test `X ∈ subsetsOfCard n s` (`s ≤ n`) has strictly positive singleton probability under
`Measure.uniformOfFinset (subsetsOfCard n s)`. -/
lemma uniformOfFinset_subsetsOfCard_singleton_pos {n s : ℕ} (hs : s ≤ n) :
    ∀ X ∈ subsetsOfCard n s,
      0 < (Measure.uniformOfFinset (subsetsOfCard n s)).real {X} := by
  intro X hX
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hX, card_subsetsOfCard,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hchoose : 0 < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  positivity

/-- For `additiveTestFun` with $1 \le s < n$, every pair of distinct target sets on `Fin n` has
collision probability strictly below `1` under `Measure.uniformOfFinset (subsetsOfCard n s)`,
`gammaStar` tends to `0`, and both the weak-recovery and exact-recovery threshold sets are
nonempty. -/
theorem tendsto_gammaStar_additiveTestFun_subsetsOfCard_atTop {n s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s < n) (Tset : Finset (Finset (Fin n))) (Q : Measure (Finset (Fin n))) :
    Tendsto
      (gammaStar additiveTestFun Tset Q (Measure.uniformOfFinset (subsetsOfCard n s)))
      atTop (nhds 0) := by
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs₂.le)
  exact tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch Q
    (isSolvableSearch_additiveTestFun_subsetsOfCard hs₁ hs₂ Tset)
    (uniformOfFinset_subsetsOfCard_singleton_pos hs₂.le)

/-- Nonemptiness of the weak-recovery threshold set for `additiveTestFun` under constant-weight
random designs ($1 \le s < n$). -/
theorem exists_gammaStar_additiveTestFun_lt {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n)
    (Tset : Finset (Finset (Fin n))) (Q : Measure (Finset (Fin n))) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1,
      gammaStar additiveTestFun Tset Q (Measure.uniformOfFinset (subsetsOfCard n s)) N < γ := by
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs₂.le)
  exact exists_gammaStar_lt_of_isSolvableSearch Q
    (isSolvableSearch_additiveTestFun_subsetsOfCard hs₁ hs₂ Tset)
    (uniformOfFinset_subsetsOfCard_singleton_pos hs₂.le) hγ

/-- Nonemptiness of the exact-recovery `Sym2` threshold set (`\eqref{eq:N_0}`) for
`additiveTestFun` under constant-weight random designs ($1 \le s < n$). -/
theorem exists_sym2_additiveTestFun_lt_one {n s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n)
    (Tset : Finset (Finset (Fin n))) :
    ∃ N ≥ 1,
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb additiveTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1 := by
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs₂.le)
  exact exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch
    (isSolvableSearch_additiveTestFun_subsetsOfCard hs₁ hs₂ Tset)
    (uniformOfFinset_subsetsOfCard_singleton_pos hs₂.le)

/-- For `binaryTestFun` with $1 \le s \le n - d$, `gammaStar` on `subsetsLeCard n d` converges to
`0` as `N → ∞`. -/
theorem tendsto_gammaStar_binaryTestFun_subsetsLeCard_atTop {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) (Q : Measure (Finset (Fin n))) :
    Tendsto
      (gammaStar binaryTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)))
      atTop (nhds 0) := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact tendsto_gammaStar_atTop_nhds_zero_of_isSolvableSearch Q
    (isSolvableSearch_binaryTestFun_subsetsLeCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn)

/-- Nonemptiness of the weak-recovery threshold set for `binaryTestFun` on `subsetsLeCard n d`
under constant-weight random designs ($1 \le s \le n - d$). -/
theorem exists_gammaStar_binaryTestFun_subsetsLeCard_lt {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) (Q : Measure (Finset (Fin n))) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1,
      gammaStar binaryTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N < γ := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact exists_gammaStar_lt_of_isSolvableSearch Q
    (isSolvableSearch_binaryTestFun_subsetsLeCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn) hγ

/-- Nonemptiness of the weak-recovery threshold set for `binaryTestFun` on `subsetsOfCard n d`
under constant-weight random designs ($1 \le s \le n - d$). -/
theorem exists_gammaStar_binaryTestFun_subsetsOfCard_lt {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) (Q : Measure (Finset (Fin n))) {γ : ℝ} (hγ : 0 < γ) :
    ∃ N ≥ 1,
      gammaStar binaryTestFun (subsetsOfCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N < γ := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact exists_gammaStar_lt_of_isSolvableSearch Q
    (isSolvableSearch_binaryTestFun_subsetsOfCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn) hγ

/-- Nonemptiness of the exact-recovery `Sym2` threshold set (`\eqref{eq:N_0}`) for `binaryTestFun`
on `subsetsLeCard n d` ($1 \le s \le n - d$). -/
theorem exists_sym2_binaryTestFun_subsetsLeCard_lt_one {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) :
    ∃ N ≥ 1,
      ∑ z ∈ (subsetsLeCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb binaryTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1 := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch
    (isSolvableSearch_binaryTestFun_subsetsLeCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn)

/-- Nonemptiness of the exact-recovery `Sym2` threshold set (`\eqref{eq:N_0}`) for `binaryTestFun`
on `subsetsOfCard n d` ($1 \le s \le n - d$). -/
theorem exists_sym2_binaryTestFun_subsetsOfCard_lt_one {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) :
    ∃ N ≥ 1,
      ∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb binaryTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1 := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact exists_sym2_collisionProb_pow_lt_one_of_isSolvableSearch
    (isSolvableSearch_binaryTestFun_subsetsOfCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn)

/-- Nonemptiness of the $L$-lie exact-recovery `Sym2` threshold set (`\eqref{eq:N_0L}`) for
`binaryTestFun` on `subsetsOfCard n d` ($1 \le s \le n - d$). -/
theorem exists_sym2_lies_binaryTestFun_subsetsOfCard_lt_one {n d s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ n - d) (L : ℕ) :
    ∃ N ≥ 2 * L,
      ∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) *
            (collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ (N - l) *
            (1 - collisionProb binaryTestFun
              (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1 := by
  have hsn : s ≤ n := le_trans hs₂ (Nat.sub_le n d)
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hsn)
  exact exists_sym2_lies_lt_one_of_isSolvableSearch
    (isSolvableSearch_binaryTestFun_subsetsOfCard hs₁ hs₂)
    (uniformOfFinset_subsetsOfCard_singleton_pos hsn) L

end Papers.arxiv_2101_06130
