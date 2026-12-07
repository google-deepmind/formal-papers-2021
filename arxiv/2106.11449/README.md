# On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

- **Authors**: Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat
- **Title**: *On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction Approach*
- **arXiv**: [arXiv:2106.11449](https://arxiv.org/abs/2106.11449) (`arXiv:2106.11449v1`, submitted 21 June 2021)

## Formalization Notes

This document records statement discrepancies and typographical notes encountered while formalizing
Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat, *On the Solutions of Three Variable Frobenius
Related Problems Using Order Reduction Approach* (`arXiv:2106.11449v1`,
`main.tex`). Each item cites the exact compiled source location in
`arXiv:2106.11449v1`, explains the mathematical discrepancy, and references both the compiling Lean
counterexample (satisfying the standing assumptions of the paper) and the repaired Lean theorem.

---

### 1. Distinctness of Parts in Restricted Partition Identifications

- **Source location (`arXiv:2106.11449v1`)**: Section 1, line 161; Section 2, Theorem 2.1
  (lines 180–187) and Theorem 2.2 (lines 211–217).
- **Description**: Equation (1) (line 152) permits weak inequality `0 < p ≤ q ≤ ℓ` with
  `gcd(p, q, ℓ) = 1`. When `p = q`, setting `u = gcd(p, q) = p` yields `p / u = q / u = 1`, so the
  set `A = {p / u, q / u} = {1}` has cardinality `1` rather than `2`. Consequently, the restricted
  integer partition count `p_A(m)` (counting multisets of parts from the set `A` summing to `m`)
  differs from the ordered two-variable Diophantine solution count `p_{p/u, q/u}(m)` (used on lines
  240 and 727 and computed by `1 + M(z)` in Theorem 2.2). Similarly, `N(a, b, c, n) = p_{{a,b,c}}(n)`
  on line 161 requires `a, b, c` to be pairwise distinct positive integers.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_11449.threeVarSolCount_two_two_three_four_ne_sum_restrictedPartitionCount`
    (`Papers/arxiv_2106_11449/ModularCounting.lean`): for `(p, q, ℓ, n) = (2, 2, 3, 4)` (satisfying
    `0 < p ≤ q ≤ ℓ` and `gcd(2, 2, 3) = 1`), `N(2, 2, 3, 4) = 3`, whereas the restricted
    partition sum over `A = {2 / 2, 2 / 2} = {1}` evaluates to `1`.
  - `Papers.arxiv_2106_11449.threeVarSolCount_two_two_three_four_ne_restrictedPartitionCount` and
    `Papers.arxiv_2106_11449.twoVarSolCount_one_one_two_ne_restrictedPartitionCount`
    (`Papers/arxiv_2106_11449/Preliminaries.lean`).
- **Amended statements**:
  - Unconditional two-variable Diophantine count forms for all `0 < p, q, ℓ`:
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_sum_twoVarSolCount_div_gcd` (Theorem 2.1, under
    `Coprime (gcd p q) ℓ`) and
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_sum_filter_twoVarSolCount` /
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_sum_filter_sliceMaxIndex` (Theorem 2.2).
  - Restricted set-partition forms under `p ≠ q` (resp. pairwise distinct `a, b, c`):
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd`,
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_sum_filter_restrictedPartitionCount`,
    `Papers.arxiv_2106_11449.twoVarSolCount_eq_restrictedPartitionCount`, and
    `Papers.arxiv_2106_11449.threeVarSolCount_eq_restrictedPartitionCount`.

---

### 2. Omission of Greatest-Common-Divisor Scaling in Proposition 2.3

- **Source location (`arXiv:2106.11449v1`)**: Section 2, Proposition 2.3 (lines 448–450).
- **Description**: Proposition 2.3 states that if `(x₀, y₀)` is a solution of `px + qy = m`, then
  all integer solutions are given by `(x₀ + q t, y₀ - p t)` for `t ∈ ℤ`, omitting either the
  coprimality hypothesis `gcd(p, q) = 1` or division of the step sizes by `d = gcd(p, q)` (compare
  Lemma 3.1, lines 560–566). When `gcd(p, q) > 1`, `(x₀ + q t, y₀ - p t)` visits
  only one residue sub-coset of the full solution lattice.
- **Lean counterexample**:
  `Papers.arxiv_2106_11449.not_forall_linear_diophantine_eq_exists_mul_six_nine_84`
  (`Papers/arxiv_2106_11449/Preliminaries.lean`): on the paper's motivating `(6, 9, 20)` system at
  `n = 84, z = 0` (`6x + 9y = 84`), both `(x₀, y₀) = (2, 8)` and `(x, y) = (5, 6)` are nonnegative
  integer solutions, yet no `t ∈ ℤ` satisfies `(5, 6) = (2 + 9t, 8 - 6t)`.
- **Amended statements**: `Papers.arxiv_2106_11449.linear_diophantine_add_sub_mul` (forward
  inclusion for all `p, q`),
  `Papers.arxiv_2106_11449.linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one` (exact
  biconditional when `Int.gcd p q = 1`), and
  `Papers.arxiv_2106_11449.linear_diophantine_eq_iff_exists_mul_div_gcd` (exact biconditional
  with step sizes `q / d` and `p / d` whenever `p ≠ 0 ∨ q ≠ 0`).

---

### 3. Worked `(6, 9, 20)` Typographical Discrepancies in Section 2

- **Source location (`arXiv:2106.11449v1`)**: Section 2, Equations (18)–(20)
  (lines 348–362), Equation (25) (line 391), and Example 2.4 (lines 487–488).
- **Description**:
  1. In (18)–(20), the congruence moduli `(9, 6)` from (7) were
     divided by `u = 3` to `(3, 2)` without dividing the left-hand coefficients `(6, 9)` and
     right-hand sides by `3` (making `6 a₁(z) ≡ 0 (mod 3)` hold trivially at `a₁ = 0`); in the
     subsequent numerical evaluations on lines 398, 415, and 432, the authors use the intended
     reduced congruences `2 a₁(z) ≡ (n - 20z)/3 (mod 3)` and `3 b₁(z) ≡ (n - 20z)/3 (mod 2)`.
  2. In Equation (25) (line 391, for `n = 3r + 2` and `z = 3k + 1`),
     `(3r + 2) - 20(3k + 1)` equals `3r - 60k - 18`, whereas `-39` was carried over from line 386
     (and `-18` is used in the `n = 50` evaluation on line 437).
  3. In Example 2.4 (lines 487–488), the solutions `(1, 2)` and `(4, 0)` of `2x + 3y = 8` correspond
     to `k = 1` and hence `z = 3k = 3` rather than `z = 1` (as given in Example 3.3, line 696).
- **Lean counterexamples**:
  - `Papers.arxiv_2106_11449.six_nine_twenty_unreduced_modulus_counterexample` (`n = 39`),
  - `Papers.arxiv_2106_11449.six_nine_twenty_minus_39_typo_counterexample` (`n = 50`),
  - `Papers.arxiv_2106_11449.six_nine_twenty_84_z_one_typo_counterexample` (`n = 84`), all in
    `Papers/arxiv_2106_11449/ModularCounting.lean`.
- **Amended statements**: `Papers.arxiv_2106_11449.sliceMaxIndex_six_nine_twenty_mod_zero`,
  `Papers.arxiv_2106_11449.sliceMaxIndex_six_nine_twenty_mod_one`,
  `Papers.arxiv_2106_11449.sliceMaxIndex_six_nine_twenty_mod_two`, and
  `Papers.arxiv_2106_11449.threeVarSolFinset_six_nine_twenty_84`
  (`Papers/arxiv_2106_11449/AlternatingConjecture.lean`).

---

### 4. Integrality Condition in Proposition 3.2

- **Source location (`arXiv:2106.11449v1`)**: Section 3, Proposition 3.2 (lines 609–630).
- **Description**: In Proposition 3.2 (noting also the typographical slip `"non integers"` for
  `"integers"` on line 610, cf. lines 602 and 777), for integer weights `a, b, c` with
  `a + b + c ≠ 0` and boundary solutions `sᵢ`, the affine combination
  `(a s₁ + b s₂ + c s₃) / (a + b + c)` always satisfies the rational linear equation
  `px + qy + ℓz = n`, but nonnegativity of its coordinates in `ℚ` does not by itself imply that its
  coordinates are integers unless `a + b + c` divides `a s₁ + b s₂ + c s₃` coordinatewise (for
  example when `a + b + c = 1`, as specialized on lines 779–785). In addition, when one of
  `\widehat S₁, \widehat S₂, \widehat S₃` is empty (as in Example 3.3 where `\widehat S₁ = ∅`),
  the vectors `s₁, s₂, s₃` are drawn from the union `\widehat S = \bigcup_{i=1}^3 \widehat Sᵢ`
  (line 687).
- **Lean counterexample**: `Papers.arxiv_2106_11449.not_mem_nat_rat_comb_one_two_three_14`
  (`Papers/arxiv_2106_11449/OrderReduction.lean`): for `(p, q, ℓ, n) = (1, 2, 3, 14)` with
  `s₁ = (0, 7, 0) ∈ \widehat S₁`, `s₂ = (11, 0, 1) ∈ \widehat S₂`, `s₃ = (0, 7, 0) ∈ \widehat S₃`,
  and `(a, b, c) = (1, 1, 0)` (`a + b + c = 2`), the combination equals `(11/2, 7/2, 1/2)`, which is
  componentwise nonnegative and satisfies `1(11/2) + 2(7/2) + 3(1/2) = 14` in `ℚ`, but does not lie
  in `ℕ³`.
- **Amended statements**: `Papers.arxiv_2106_11449.threeVarSolSet_rat_comb_eq` /
  `Papers.arxiv_2106_11449.boundarySol_rat_comb_eq` (rational hyperplane preservation) and
  `Papers.arxiv_2106_11449.threeVarSolSet_int_comb_mem` /
  `Papers.arxiv_2106_11449.boundarySol_int_comb_mem` /
  `Papers.arxiv_2106_11449.threeVarSolSet_comb_mem_of_sum_eq_one` /
  `Papers.arxiv_2106_11449.threeVarSolSet_alternating_mem` (divisibility-guarded nonnegative
  integer closure).

---

### 5. Evaluation at `t = 0` in the Remark 3.4 Derivative Identity

- **Source location (`arXiv:2106.11449v1`)**: Section 3, Remark 3.4 (lines 745–748).
- **Description**: The displayed derivative identity in Remark 3.4 omits the evaluation bar
  `|_{t=0}` on both sides (present in the Taylor formulas (27) and (41) from
  which it is derived). As an identity of functions of `t`, the display does not hold away from
  `t = 0`.
- **Lean counterexample**: `Papers.arxiv_2106_11449.iteratedDeriv_inv_one_sub_pow_three_half_ne_sum`
  (`Papers/arxiv_2106_11449/GeneratingFunctions.lean`): at `p = q = ℓ = 1`, `n = 0`, and
  `t = 1 / 2`, the left-hand side equals `8` while the right-hand side equals `4`.
- **Formalized statement**: `Papers.arxiv_2106_11449.iteratedDeriv_inv_one_sub_pow_three_zero`
  proves the exact identity evaluated at `t = 0` for all `0 < p, q, ℓ` and `n : ℕ`.

---

### 6. Global Alternating-Sum Conjecture and Repeated-Element Terms in its Consequence

- **Source location (`arXiv:2106.11449v1`)**: Section 3, Conjecture (Equation (43),
  lines 799–805) and Consequence of the Conjecture (lines 900–905).
- **Description**:
  1. In the open Conjecture (`(\hat x, \hat y, \hat z) = s₁ - s₂ + s₃` for boundary solutions in
     `\widehat S = \widehat S₁ ∪ \widehat S₂ ∪ \widehat S₃`), while the statement holds on all three
     worked examples `(6, 9, 20, 84)`, `(1, 2, 3, 14)`, and `(5, 7, 11, 71)`, the unrestricted
     global statement over all `0 < p ≤ q ≤ ℓ` with `gcd(p, q, ℓ) = 1` admits small counterexamples
     even when `p < q < ℓ` are pairwise coprime primes and all three sets `\widehat S₁, \widehat S₂,
     \widehat S₃` are nonempty (for instance `(3, 5, 7, 15)` missing `(1, 1, 1)` and `(5, 7, 11, 33)`
     missing `(3, 1, 1)`). We therefore formalize the conjecture as an instance-level `Prop`
     predicate `Papers.arxiv_2106_11449.HeShiueVenkatConjectureAt` alongside the global `Prop`
     `Papers.arxiv_2106_11449.HeShiueVenkatConjecture`.
  2. In the "Consequence of the conjecture" (lines 900–905), the upper bound
     `N(p, q, ℓ, n) ≤ 3 \binom{\hat N}{3}` (`\hat N = |\widehat S₁| + |\widehat S₂| + |\widehat S₃|`)
     counts only alternating sums `s₁ - s₂ + s₃` formed from three pairwise distinct boundary
     elements, omitting repeated-element combinations such as `s - s + s = s` (which line 804
     explicitly permits) and `2s₁ - s₂`. When `\hat N ≤ 2`, `3 \binom{\hat N}{3} = 0` even when
     nonnegative solutions exist and satisfy the conjecture.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_11449.not_heShiueVenkatConjectureAt_three_five_seven_15`,
    `Papers.arxiv_2106_11449.not_heShiueVenkatConjectureAt_five_seven_eleven_33`, and
    `Papers.arxiv_2106_11449.not_heShiueVenkatConjecture`
    (`Papers/arxiv_2106_11449/AlternatingConjecture.lean`).
  - `Papers.arxiv_2106_11449.consequence_counterexample_one_two_three_1`
    (`Papers/arxiv_2106_11449/AlternatingConjecture.lean`): at `(p, q, ℓ, n) = (1, 2, 3, 1)`,
    `Papers.arxiv_2106_11449.HeShiueVenkatConjectureAt 1 2 3 1` holds with `\hat N = 2` and
    `N(1, 2, 3, 1) = 1 > 0 = 3 \binom{2}{3}`.
- **Amended statements**:
  - Positive worked instances: `Papers.arxiv_2106_11449.heShiueVenkatConjectureAt_six_nine_twenty_84`,
    `Papers.arxiv_2106_11449.heShiueVenkatConjectureAt_one_two_three_14`,
    `Papers.arxiv_2106_11449.heShiueVenkatIndexedConjectureAt_one_two_three_14`, and
    `Papers.arxiv_2106_11449.heShiueVenkatConjectureAt_five_seven_eleven_71`.
  - Sharp conditional cardinality bounds:
    `Papers.arxiv_2106_11449.threeVarSolCount_le_card_union_of_heShiueVenkatConjectureAt`
    (`N ≤ M + 2 \binom{M}{2} + 3 \binom{M}{3}` for `M = |\widehat S|`),
    `Papers.arxiv_2106_11449.threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt`
    (`N ≤ \hat N + 2 \binom{\hat N}{2} + 3 \binom{\hat N}{3}`), and
    `Papers.arxiv_2106_11449.threeVarSolCount_le_distinct_of_heShiueVenkat`
    (`N ≤ \hat N + 3 \binom{\hat N}{3}` when every non-boundary solution uses three pairwise
    distinct elements of `\widehat S`, verified non-vacuously by
    `Papers.arxiv_2106_11449.threeVarSolCount_le_distinct_nonvacuous_six_nine_twenty_84`).

## Source & Attribution

- **Original Work**: *On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction Approach* by Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat (`arXiv:2106.11449v1`, https://arxiv.org/abs/2106.11449).
- **Copyright**: Copyright © 2021 Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat. Retained under the Creative Commons Attribution 4.0 International license.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: Consistent with Section 5 of `CC BY 4.0`, the source material and this adapted formalization are provided "as-is" and without warranties of any kind.
- **Adaptation & Modification Notice**: The Lean 4 modules in `Papers/arxiv_2106_11449/` (together with `Papers/arxiv_2106_11449.lean`, and `README.md`) constitute an AI-generated mathematical formalization adapted and modified from the definitions, theorems, examples, remarks, and conjecture of `arXiv:2106.11449v1`, including explicit boundary hypotheses and repaired statements documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by Tian-Xiao He, Peter J.-S. Shiue, or Rama Venkat.

## Mathematical Scope

All declarations live strictly in `namespace Papers.arxiv_2106_11449` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars.

- Every definition, theorem, proposition, lemma, generating-function remark, and worked example in Sections 1–3 of `arXiv:2106.11449v1` is formalized on canonical carriers (`Nat.Partition.restricted`, `Nat.denumerant`, `Nat.denumerantSeries`, `FrobeniusNumber`, finite and set-level nonnegative Diophantine solution sets over `ℕ` and `ℤ`, formal `PowerSeries`, convergent real series `HasSum`, real `iteratedDeriv` at `0`, `Complex.exp`, and `round`).
- The open alternating-sum problem posed in Section 3 (Equation (43), lines 799–805) and its proposed binomial bound (lines 900–905) are formalized as `Prop` predicates (`Papers.arxiv_2106_11449.HeShiueVenkatConjectureAt`, `Papers.arxiv_2106_11449.HeShiueVenkatIndexedConjectureAt`, `Papers.arxiv_2106_11449.HeShiueVenkatConjecture`). We prove that the conjecture holds on all three worked examples of the paper (`(6, 9, 20, 84)`, `(1, 2, 3, 14)`, and `(5, 7, 11, 71)`), prove unconditional counterexamples showing that the general global conjecture does not hold even for pairwise coprime primes `0 < p < q < ℓ` with all three boundary sets nonempty (`(3, 5, 7, 15)` and `(5, 7, 11, 33)`), and prove sharp conditional cardinality bounds assuming `Papers.arxiv_2106_11449.HeShiueVenkatConjectureAt` together with a non-vacuity witness on `(6, 9, 20, 84)`.
- Statement discrepancies and minor typographical slips in `arXiv:2106.11449v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2106.11449v1`) | Lean module | Key formalized results (in `Papers.arxiv_2106_11449`) |
|:--- |:--- |:--- |
| Section 1 (lines 131–162), Section 2 Proposition 2.3 & 4-step method (lines 448–516), Section 3 Lemma 3.1 & slice union (lines 560–597, 635–641) | `Papers/arxiv_2106_11449/Preliminaries.lean` | Sylvester's theorem (`sylvester_frobeniusNumber`), complementary pairs (`xor_mem_closure_pair`), gap count `(m - 1)(n - 1) / 2` (`ncard_pos_notMem_closure_pair`, `two_mul_ncard_pos_notMem_closure_pair`), `(9, 20)` Frobenius number `151` (`frobeniusNumber_nine_twenty`), 2- and 3-variable solution sets/counts bridged to `Nat.denumerant` (`twoVarSolCount_eq_denumerant`, `threeVarSolCount_eq_denumerant`), distinct-part partition bijections (`twoVarSolEquivRestrictedPartition`, `threeVarSolEquivRestrictedPartition`), slice decomposition (`threeVarSolFinset_eq_biUnion_slices`, `threeVarSolCount_eq_sum_twoVarSolCount`), Bézout solvability and parametrization (`exists_linear_diophantine_iff_gcd_dvd`, `linear_diophantine_eq_iff_exists_mul_div_gcd`, `linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one`), and the 4-step modular-Bézout method (`modBezout_four_step`, `twoVarSolSet_nonempty_iff_modBezout_x_nonneg`). |
| Section 1 BCS table (lines 161–172), Section 2 Theorems 2.1–2.2, `(6, 9, 20)` formulas, Example 2.4 & Remark 2.5 (lines 180–490, 518–520), Section 3 `(5, 7, 11, 71)` `z = 5` check (line 893) | `Papers/arxiv_2106_11449/ModularCounting.lean` | Brown–Chou–Shiue modular complements and 4-branch table (`bcsCoeff_sum_dichotomy`, `twoVarSolCount_bcs_table`, `restrictedPartitionCount_bcs_table`), Binner's closed form and solution parametrization (`twoVarSolCount_eq_one_add_binnerBound`, `mem_twoVarSolSet_iff_binner`, `binner_two_three_28`), Theorem 2.1 (`threeVarSolCount_eq_sum_twoVarSolCount_div_gcd`, `threeVarSolCount_eq_sum_restrictedPartitionCount_div_gcd`), Theorem 2.2 (`threeVarSolCount_eq_sum_filter_sliceMaxIndex`, `threeVarSolCount_cast_int_eq_sum_filter_sliceMaxIndex`, `mem_threeVarSolSet_iff_sliceMaxIndex`, `threeVarSolFinset_eq_biUnion_sliceMaxIndex`), `(6, 9, 20)` modulo-`3` formulas and evaluations at `n = 39, 46, 50, 84`, and `sliceParams_five_seven_eleven_71_z5`. |
| Section 2 Remark 2.6 (lines 522–555) & Section 3 Remark 3.4 (lines 718–767) | `Papers/arxiv_2106_11449/GeneratingFunctions.lean` | Formal generating series bridged to `Nat.denumerantSeries` (`twoVarDenumerantSeries`, `twoVarDenumerantSeries_eq_denumerantSeries`, `threeVarDenumerantSeries`, `threeVarDenumerantSeries_eq_denumerantSeries`), convergent real series on `(-1, 1)` (`hasSum_twoVarSolCount_mul_pow`, `hasSum_threeVarSolCount_mul_pow`), Taylor `iteratedDeriv` formulas at `0` (`twoVarSolCount_eq_iteratedDeriv_div_factorial`, `threeVarSolCount_eq_iteratedDeriv_div_factorial`), `t = 0` derivative convolution (`iteratedDeriv_inv_one_sub_pow_three_zero`), `(1, 2)` closed form (`twoVarSolCount_one_two_cast_real`), and `(1, 2, 3)` partial fractions, trigonometric formula, `< 1/2` error bound, and nearest-integer formula (`one_div_one_sub_mul_one_sub_sq_mul_one_sub_cube`, `threeVarSolCount_one_two_3_cast_real`, `round_threeVarSolCount_one_two_3`). |
| Section 3 Order-reduction method & Proposition 3.2 (lines 573–633) | `Papers/arxiv_2106_11449/OrderReduction.lean` | Reduced two-variable system solvability (`exists_reduced_diophantine_iff_gcd_dvd`, `exists_reduced_diophantine_of_pairwise_coprime`), boundary solution sets and `K₁, K₂, K₃` intervals (`boundarySolSet1`–`3`, `mem_boundarySolSet1_iff_exists_k_rat`–`3`), rational and integer affine combinations (`threeVarSolSet_rat_comb_eq`, `threeVarSolSet_int_comb_mem`, `threeVarSolSet_comb_mem_of_sum_eq_one`, `threeVarSolSet_alternating_mem`), and non-integrality counterexample (`not_mem_nat_rat_comb_one_two_three_14`). |
| Section 3 Example 3.3, worked systems, Conjecture & Consequence (lines 643–906) | `Papers/arxiv_2106_11449/AlternatingConjecture.lean` | Complete worked analyses of `(6, 9, 20, 84)`, `(1, 2, 3, 14)`, and `(5, 7, 11, 71)`, `HeShiueVenkatConjectureAt` positive instances, unconditional refutations (`not_heShiueVenkatConjecture`), non-vacuity witness (`threeVarSolCount_le_distinct_nonvacuous_six_nine_twenty_84`), and sharp conditional upper bounds (`threeVarSolCount_le_countSum_of_heShiueVenkatConjectureAt`, `threeVarSolCount_le_distinct_of_heShiueVenkat`). |
| Umbrella | `Papers/arxiv_2106_11449.lean` | Public re-export of all five modules above. |
