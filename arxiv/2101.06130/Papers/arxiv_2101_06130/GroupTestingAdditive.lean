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

public import «Papers».arxiv_2101_06130.GroupTestingBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Asymptotic Additive Group Testing Bounds

This module specializes the non-asymptotic failure probability bounds and unordered `Sym2`
exact-recovery collision sums of `GroupTestingBounds` to the additive group testing model
$f_\infty(X, T) = |X \cap T|$ (Section 3.2, Corollary 2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».qNormAdditive`,
  `Papers.«arxiv-2101.06130».qNormTrunc_eq_qNormAdditive`,
  `Papers.«arxiv-2101.06130».collisionProb_additiveTestFun_eq_qNormAdditive`:
  Vandermonde-reduced off-diagonal additive collision ratio $q_{\mathcal{P}_n^s, n, b, m, p}$ and
  its agreement with `qNormTrunc` for $n \le \bar{h}$.
- `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_additiveTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».sym2_sum_collisionProb_additiveTestFun_subsetsLeCard`:
  unordered `Sym2` exact-recovery sums for `additiveTestFun` on $\mathcal{P}_n^d$ and
  $\mathcal{P}_n^{\le d}$.
- `Papers.«arxiv-2101.06130».gammaStar_additiveTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaStarMin_additiveTestFun_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».gammaProb_additiveTestFun_subsetsOfCard_le`:
  Corollary 2 part 1 for uniform target laws on $\mathcal{P}_n^d$.
- `Papers.«arxiv-2101.06130».gammaStar_additiveTestFun_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».gammaStarMin_additiveTestFun_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».gammaProb_additiveTestFun_subsetsLeCard_le`:
  Corollary 2 part 2 for exchangeable target laws on $\mathcal{P}_n^{\le d}$.
- `Papers.«arxiv-2101.06130».gammaStarMin_additiveTestFun_binomial`,
  `Papers.«arxiv-2101.06130».gammaProb_additiveTestFun_binomial_le`,
  `Papers.«arxiv-2101.06130».gammaStarMin_additiveTestFun_finsetBernoulli`,
  `Papers.«arxiv-2101.06130».gammaProb_additiveTestFun_finsetBernoulli_le`:
  Corollary 2 part 3 for binomial target-cardinality laws and Bernoulli target priors.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 3.2 (`\label{sec:3.2}`), Corollary 2 (`\label{Main_binary_corollaries}` parts 1–3,
  `\eqref{q_n}`) — `qNormAdditive`, `qNormTrunc_eq_qNormAdditive`,
  `gammaStarMin_additiveTestFun_subsetsOfCard`, `gammaStarMin_additiveTestFun_subsetsLeCard`,
  `gammaStarMin_additiveTestFun_binomial`,
  `sym2_sum_collisionProb_additiveTestFun_subsetsOfCard`.

## Formalization notes

- Consistent with `qNormTrunc` in `GroupTestingBounds`, `qNormAdditive` sets the $b = m = p$
  diagonal entry to `0` so that the bounded-weight summation over all $(m, p)$ excludes the
  $T' = T$ term, whereas evaluating the single-sum formula `\eqref{q_n}` at $b = m = p \le n$
  yields `1`.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory

/-! ### Normalized additive collision ratio and truncated-model bridge -/

/-- Closed-form normalized additive Rényi collision ratio $q_{\mathcal{P}_n^s, n, b, m, p}$
(`\eqref{q_n}`), equal to `0` on the diagonal `b = m ∧ p = b` and to the Vandermonde-reduced
single sum otherwise. -/
noncomputable def qNormAdditive (n s b m p : ℕ) : ℝ :=
  if b = m ∧ p = b then 0
  else (1 / (n.choose s : ℝ)) *
    ∑ u ∈ Finset.range (m - p + 1),
      ((b - p).choose u : ℝ) * ((m - p).choose u : ℝ) *
        (intChoose ((n : ℤ) - b - m + 2 * p) ((s : ℤ) - 2 * u) : ℝ)

lemma qNormAdditive_def (n s b m p : ℕ) :
    qNormAdditive n s b m p =
      if b = m ∧ p = b then 0
      else (1 / (n.choose s : ℝ)) *
        ∑ u ∈ Finset.range (m - p + 1),
          ((b - p).choose u : ℝ) * ((m - p).choose u : ℝ) *
            (intChoose ((n : ℤ) - b - m + 2 * p) ((s : ℤ) - 2 * u) : ℝ) := by rfl

@[simp, grind =]
lemma qNormAdditive_diag (n s d : ℕ) : qNormAdditive n s d d d = 0 := by
  simp [qNormAdditive]

lemma qNormAdditive_of_ne {n s b m p : ℕ} (hne : ¬ (b = m ∧ p = b)) :
    qNormAdditive n s b m p =
      (1 / (n.choose s : ℝ)) *
        ∑ u ∈ Finset.range (m - p + 1),
          ((b - p).choose u : ℝ) * ((m - p).choose u : ℝ) *
            (intChoose ((n : ℤ) - b - m + 2 * p) ((s : ℤ) - 2 * u) : ℝ) := by
  rw [qNormAdditive_def, ite_eq_right hne]

/-- Whenever `n ≤ h`, `p ≤ min b m`, and `b + m ≤ n + p`, the truncated ratio
`qNormTrunc h n s b m p` simplifies to `qNormAdditive n s b m p`. -/
theorem qNormTrunc_eq_qNormAdditive {h n : ℕ} (hh : n ≤ h) (s : ℕ) {b m p : ℕ}
    (hp : p ≤ min b m) (hbmp : b + m ≤ n + p) :
    qNormTrunc h n s b m p = qNormAdditive n s b m p := by
  have hpb : p ≤ b := le_trans hp (min_le_left b m)
  have hpm : p ≤ m := le_trans hp (min_le_right b m)
  by_cases hdiag : b = m ∧ p = b
  · obtain ⟨rfl, rfl⟩ := hdiag
    simp
  · rw [qNormTrunc_of_ne hdiag, qNormAdditive_of_ne hdiag]
    have hmax_le : max b m ≤ n := max_le (by omega) (by omega)
    have hsum_le : max b m + min b m ≤ n + p := by rw [max_add_min]; exact hbmp
    rw [renyiCoeffTrunc_eq_renyiCoeffAdditive hh hp min_le_max hmax_le hsum_le, div_eq_inv_mul,
      one_div]
    congr 1
    rcases le_total m b with hmb | hbm
    · rw [max_eq_left hmb, min_eq_right hmb, renyiCoeffAdditive_def]
      push_cast
      rfl
    · rw [max_eq_right hbm, min_eq_left hbm, renyiCoeffAdditive_def]
      push_cast
      have hsub : Finset.range (b - p + 1) ⊆ Finset.range (m - p + 1) :=
        Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        have harg : (n : ℤ) - m - b + 2 * p = (n : ℤ) - b - m + 2 * p := by ring
        rw [harg]
        ring
      · intro u _ hnot
        rw [Finset.mem_range_succ_iff, not_le] at hnot
        rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero, mul_zero, zero_mul]

/-- Symmetry of `qNormAdditive` in `(b, m)` for admissible profile parameters. -/
lemma qNormAdditive_comm_of_le (n s : ℕ) {b m p : ℕ} (hp : p ≤ min b m)
    (hbmp : b + m ≤ n + p) :
    qNormAdditive n s b m p = qNormAdditive n s m b p := by
  have hp' : p ≤ min m b := by rwa [min_comm]
  have hbmp' : m + b ≤ n + p := by omega
  rw [← qNormTrunc_eq_qNormAdditive (h := n) le_rfl s hp hbmp,
    ← qNormTrunc_eq_qNormAdditive (h := n) le_rfl s hp' hbmp', qNormTrunc_comm]

/-- Diagonal target-size simplification of `renyiCoeffAdditive` at `l = m = d`. -/
lemma renyiCoeffAdditive_diag_sizes (n s d p : ℕ) :
    renyiCoeffAdditive n s d d p =
      ∑ u ∈ Finset.range (d - p + 1),
        (d - p).choose u ^ 2 * intChoose ((n : ℤ) - 2 * d + 2 * p) ((s : ℤ) - 2 * u) := by
  rw [renyiCoeffAdditive_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have harg : (n : ℤ) - d - d + 2 * p = (n : ℤ) - 2 * d + 2 * p := by ring
  rw [harg, sq]

private lemma additiveTestFun_eq_truncTestFun (n : ℕ) :
    (additiveTestFun : Finset (Fin n) → Finset (Fin n) → ℕ) = truncTestFun n := by
  ext X T
  exact (truncTestFun_eq_additiveTestFun_of_ge le_rfl X T).symm

/-- For any two distinct subsets `T₁` of size `b` and `T₂` of size `m` meeting in `p` elements,
their collision probability under `additiveTestFun` and uniform constant-weight tests equals
`qNormAdditive n s b m p`. -/
theorem collisionProb_additiveTestFun_eq_qNormAdditive (n s : ℕ) {b m p : ℕ}
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ∈ subsetsOfCard n b) (hT₂ : T₂ ∈ subsetsOfCard n m)
    (hinter : (T₁ ∩ T₂).card = p) (hne : T₁ ≠ T₂) :
    collisionProb additiveTestFun (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂ =
      qNormAdditive n s b m p := by
  have hpair : (T₁, T₂) ∈ targetPairs n b m p :=
    mem_targetPairs_iff.mpr ⟨mem_subsetsOfCard.mp hT₁, mem_subsetsOfCard.mp hT₂, hinter⟩
  have hp_min : p ≤ min b m :=
    le_min (le_left_of_mem_targetPairs hpair) (le_right_of_mem_targetPairs hpair)
  have hbmp : b + m ≤ n + p := le_of_mem_targetPairs hpair
  rw [additiveTestFun_eq_truncTestFun n,
    collisionProb_truncTestFun_eq_qNormTrunc n n s hT₁ hT₂ hinter hne,
    qNormTrunc_eq_qNormAdditive le_rfl s hp_min hbmp]

/-! ### Unordered `Sym2` collision sums for exact recovery -/

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers for `additiveTestFun` on `subsetsOfCard n d` in terms of `pairProfileCount` and
`renyiCoeffAdditive`. -/
theorem sym2_sum_collisionProb_additiveTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    (∑ z ∈ (subsetsOfCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb additiveTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          ((renyiCoeffAdditive n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
  simp_rw [additiveTestFun_eq_truncTestFun n]
  rw [sym2_sum_collisionProb_truncTestFun_subsetsOfCard n hd s N]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p ≤ d := (Finset.mem_range.mp hp).le
  by_cases h2d : d + d ≤ n + p
  · rw [renyiCoeffTrunc_eq_renyiCoeffAdditive le_rfl hpd le_rfl hd h2d]
  · rw [pairProfileCount_diag, fourMultinomial_of_gt (by omega), Nat.zero_div, Nat.cast_zero,
      zero_mul, zero_mul]

/-- Exact evaluation of the unordered off-diagonal `Sym2` sum of `N`-th collision-probability
powers for `additiveTestFun` on `subsetsLeCard n d` in terms of `pairProfileCount` and
`qNormAdditive`. -/
theorem sym2_sum_collisionProb_additiveTestFun_subsetsLeCard {n d : ℕ} (hd : d ≤ n) (s : ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ z ∈ (subsetsLeCard n d).sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦
          (collisionProb additiveTestFun
            (Measure.uniformOfFinset (subsetsOfCard n s)) T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) =
      ∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        (pairProfileCount n l m p : ℝ) * (qNormAdditive n s l m p) ^ N := by
  simp_rw [additiveTestFun_eq_truncTestFun n]
  rw [sym2_sum_collisionProb_truncTestFun_subsetsLeCard n hd s hN]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m hm ↦
    Finset.sum_congr rfl fun p hp ↦ ?_
  have hml : m ≤ l := Finset.mem_range_succ_iff.mp hm
  have hpm : p ≤ m := Finset.mem_range_succ_iff.mp hp
  have hp_min : p ≤ min l m := le_min (le_trans hpm hml) hpm
  by_cases hlmp : l + m ≤ n + p
  · rw [qNormTrunc_eq_qNormAdditive le_rfl s hp_min hlmp]
  · rcases lt_or_eq_of_le hml with hlt | rfl
    · rw [pairProfileCount_of_lt hlt, fourMultinomial_of_gt (by omega), Nat.cast_zero,
        zero_mul, zero_mul]
    · rw [pairProfileCount_diag, fourMultinomial_of_gt (by omega), Nat.zero_div, Nat.cast_zero,
        zero_mul, zero_mul]

/-! ### Corollary 2 (`\label{Main_binary_corollaries}`): Non-asymptotic additive bounds -/

/-- Closed-form uncapped `gammaStar` identity for `additiveTestFun` on `subsetsOfCard n d` under
uniform target and constant-weight test distributions. -/
theorem gammaStar_additiveTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStar additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      (1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            ((renyiCoeffAdditive n s d d p : ℝ) / (n.choose s : ℝ)) ^ N := by
  rw [additiveTestFun_eq_truncTestFun n, gammaStar_truncTestFun_subsetsOfCard n hd s N]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p ≤ d := (Finset.mem_range.mp hp).le
  by_cases h2d : d + d ≤ n + p
  · rw [renyiCoeffTrunc_eq_renyiCoeffAdditive le_rfl hpd le_rfl hd h2d]
  · rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Corollary 2 part 1 (`\label{Main_binary_corollaries}`): closed-form `gammaStarMin` identity for
`additiveTestFun` on `subsetsOfCard n d` under uniform target and constant-weight test
distributions (with explicit squared binomial coefficients). -/
theorem gammaStarMin_additiveTestFun_subsetsOfCard {n d : ℕ} (hd : d ≤ n) (s N : ℕ) :
    gammaStarMin additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (((∑ u ∈ Finset.range (d - p + 1),
                ((d - p).choose u : ℝ) ^ 2 *
                  (intChoose ((n : ℤ) - 2 * d + 2 * p) ((s : ℤ) - 2 * u) : ℝ)) /
              (n.choose s : ℝ)) ^ N)) := by
  rw [additiveTestFun_eq_truncTestFun n,
    gammaStarMin_truncTestFun_subsetsOfCard_eq_min_gammaStar n hd s N,
    ← additiveTestFun_eq_truncTestFun n, gammaStar_additiveTestFun_subsetsOfCard hd s N]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [renyiCoeffAdditive_diag_sizes]
  push_cast
  rfl

/-- Non-asymptotic failure probability bound for `additiveTestFun` on `subsetsOfCard n d` under
uniform target and constant-weight test distributions. -/
theorem gammaProb_additiveTestFun_subsetsOfCard_le {n d s : ℕ} (hd : d ≤ n) (hs : s ≤ n) (N : ℕ) :
    gammaProb additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      min 1 ((1 / (n.choose d : ℝ)) *
        ∑ p ∈ Finset.range d,
          (fourMultinomial n p (d - p) (d - p) : ℝ) *
            (((∑ u ∈ Finset.range (d - p + 1),
                ((d - p).choose u : ℝ) ^ 2 *
                  (intChoose ((n : ℤ) - 2 * d + 2 * p) ((s : ℤ) - 2 * u) : ℝ)) /
              (n.choose s : ℝ)) ^ N)) := by
  rw [← gammaStarMin_additiveTestFun_subsetsOfCard hd s N, additiveTestFun_eq_truncTestFun n]
  have hne_d := subsetsOfCard_nonempty hd
  have hprobQ : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n d)) :=
    isProbabilityMeasure_uniformOfFinset hne_d
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  exact gammaProb_le_gammaStarMin (truncTestFun n) (subsetsOfCard n d)
    (Measure.uniformOfFinset (subsetsOfCard n d)) (ae_mem_uniformOfFinset hne_d)
    (Measure.uniformOfFinset (subsetsOfCard n s)) N

/-- Uncapped `gammaStar` identity for `additiveTestFun` on `subsetsLeCard n d` under an
exchangeable target law `Q` with size law `B` and uniform constant-weight tests. -/
theorem gammaStar_additiveTestFun_subsetsLeCard {n d : ℕ} (hd : d ≤ n) (s : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStar additiveTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) := by
  rw [additiveTestFun_eq_truncTestFun n, gammaStar_truncTestFun_subsetsLeCard n hd s hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_min : p ≤ min b m := Finset.mem_range_succ_iff.mp hp
  by_cases hbmp : b + m ≤ n + p
  · rw [qNormTrunc_eq_qNormAdditive le_rfl s hp_min hbmp]
  · have hpb : p ≤ b := le_trans hp_min (min_le_left b m)
    have hpm : p ≤ m := le_trans hp_min (min_le_right b m)
    rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Corollary 2 part 2 (`\label{Main_binary_corollaries}`, `\eqref{q_n}`): closed-form
`gammaStarMin` identity for `additiveTestFun` on `subsetsLeCard n d` under an exchangeable target
law `Q` with size law `B` and uniform constant-weight tests. -/
theorem gammaStarMin_additiveTestFun_subsetsLeCard {n d : ℕ} (hd : d ≤ n) (s : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {B : Measure ℕ} {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaStarMin additiveTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) := by
  rw [additiveTestFun_eq_truncTestFun n, gammaStarMin_truncTestFun_subsetsLeCard n hd s hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 3
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_min : p ≤ min b m := Finset.mem_range_succ_iff.mp hp
  by_cases hbmp : b + m ≤ n + p
  · rw [qNormTrunc_eq_qNormAdditive le_rfl s hp_min hbmp]
  · have hpb : p ≤ b := le_trans hp_min (min_le_left b m)
    have hpm : p ≤ m := le_trans hp_min (min_le_right b m)
    rw [fourMultinomial_of_gt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- Non-asymptotic failure probability bound for `additiveTestFun` on `subsetsLeCard n d` under an
exchangeable target law `Q` with size law `B` supported on `{0, ..., d}` and uniform
constant-weight tests. -/
theorem gammaProb_additiveTestFun_subsetsLeCard_le {n d s N : ℕ} (hd : d ≤ n) (hs : s ≤ n)
    (hN : 1 ≤ N) {B : Measure ℕ} [IsProbabilityMeasure B] {Q : Measure (Finset (Fin n))}
    [IsProbabilityMeasure Q] (hB : ∀ᵐ b ∂B, b ≤ d) (hQ : IsExchangeableSubsetLaw n B Q) :
    gammaProb additiveTestFun (subsetsLeCard n d) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (d + 1), B.real {b} *
        min 1 ((1 / (n.choose b : ℝ)) *
          ∑ m ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (min b m + 1),
            (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) := by
  rw [← gammaStarMin_additiveTestFun_subsetsLeCard hd s hN hQ, additiveTestFun_eq_truncTestFun n]
  have hprobR : IsProbabilityMeasure (Measure.uniformOfFinset (subsetsOfCard n s)) :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty hs)
  exact gammaProb_le_gammaStarMin (truncTestFun n) (subsetsLeCard n d) Q
    (hQ.ae_mem_subsetsLeCard hd hB) (Measure.uniformOfFinset (subsetsOfCard n s)) N

/-- Corollary 2 part 3 (`\label{Main_binary_corollaries}`): binomial-prior specialization for
`additiveTestFun` on `subsetsLeCard n n` when the target size law is
`ProbabilityTheory.binomial n q` (`q : unitInterval`). -/
theorem gammaStarMin_additiveTestFun_binomial (n s : ℕ) {N : ℕ} (hN : 1 ≤ N) (q : unitInterval)
    {Q : Measure (Finset (Fin n))}
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q) :
    gammaStarMin additiveTestFun (subsetsLeCard n n) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) := by
  rw [gammaStarMin_additiveTestFun_subsetsLeCard le_rfl s hN hQ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]

/-- Non-asymptotic failure probability bound for `additiveTestFun` on `subsetsLeCard n n` when the
target size law is `ProbabilityTheory.binomial n q`. -/
theorem gammaProb_additiveTestFun_binomial_le {n s N : ℕ} (hs : s ≤ n) (hN : 1 ≤ N)
    (q : unitInterval) {Q : Measure (Finset (Fin n))} [IsProbabilityMeasure Q]
    (hQ : IsExchangeableSubsetLaw n (ProbabilityTheory.binomial n q) Q) :
    gammaProb additiveTestFun (subsetsLeCard n n) Q
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) := by
  rw [← gammaStarMin_additiveTestFun_binomial n s hN q hQ]
  exact (gammaStarMin_additiveTestFun_subsetsLeCard le_rfl s hN hQ).symm ▸
    gammaProb_additiveTestFun_subsetsLeCard_le le_rfl hs hN (ae_le_binomial n q) hQ

/-- Direct instantiation of Corollary 2 part 3 on the canonical Bernoulli target prior
`finsetBernoulli n q`. -/
theorem gammaStarMin_additiveTestFun_finsetBernoulli (n s : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (q : unitInterval) :
    gammaStarMin additiveTestFun (subsetsLeCard n n) (finsetBernoulli n q)
        (Measure.uniformOfFinset (subsetsOfCard n s)) N =
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) :=
  gammaStarMin_additiveTestFun_binomial n s hN q (isExchangeableSubsetLaw_finsetBernoulli n q)

/-- Non-asymptotic failure probability bound for `additiveTestFun` under the Bernoulli target prior
`finsetBernoulli n q` and uniform constant-weight tests on `subsetsOfCard n s`. -/
theorem gammaProb_additiveTestFun_finsetBernoulli_le {n s N : ℕ} (hs : s ≤ n) (hN : 1 ≤ N)
    (q : unitInterval) :
    gammaProb additiveTestFun (subsetsLeCard n n) (finsetBernoulli n q)
        (Measure.uniformOfFinset (subsetsOfCard n s)) N ≤
      ∑ b ∈ Finset.range (n + 1),
        (n.choose b : ℝ) * (q : ℝ) ^ b * (1 - (q : ℝ)) ^ (n - b) *
          min 1 ((1 / (n.choose b : ℝ)) *
            ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (min b m + 1),
              (fourMultinomial n p (m - p) (b - p) : ℝ) * (qNormAdditive n s b m p) ^ N) :=
  gammaProb_additiveTestFun_binomial_le hs hN q (isExchangeableSubsetLaw_finsetBernoulli n q)

end Papers.arxiv_2101_06130
