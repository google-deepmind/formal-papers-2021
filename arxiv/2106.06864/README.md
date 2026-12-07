# On the Refinement of Certain Statistics on Alternating Words

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"* (`arXiv:2106.06864v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*, `arXiv:2106.06864v1` (`On-the-Refinement-of-Certain-Statistics-on-Alternating-Words.tex`).

### 1. Section 2, Theorem 2.2 (lines 115–119): Boundary case `(m, j) = (1, 1)`

- **Compiled statement**: For integers `n ≥ 2`, `m ≥ 1`, and `1 ≤ j ≤ n`,
  $$a^n_{m,j} = \sum_{\ell=0}^{\lfloor (m-1)/2 \rfloor} (-1)^{\ell + \lfloor (m-1)/2 \rfloor} a_\ell C\!\left(n - j + \left\lfloor \frac{m-1}{2} \right\rfloor - \ell,\, m - 1 - 2\ell\right),$$
  where `a_0 = 1` and `a_\ell = \sum_{i=1}^\ell (-1)^{i+1} C(n + i - 1, 2i) a_{\ell - i}`.
- **Note**: When `m = 1` and `j = 1`, a path starting at the first plate must have its first reflection at a plate `j' > 1`, so `a^n_{1,1} = 0`, whereas the formula evaluates at `(m, j) = (1, 1)` to `(-1)^0 a_0 C(n - 1, 0) = 1`. (For odd `m = 2r + 1 ≥ 3` and `j = 1`, both `a^n_{2r+1,1}` and the alternating sum vanish: the final reflection cannot occur at plate `1`, and in the inductive proof at line 133 the inner sum `\sum_{j'=1}^{j-1} C(n - j' + r - 1 - \ell, 2r - 1 - 2\ell)` is empty when `j = 1`, while the telescoping identity `\sum_{j'=1}^{j-1} C(...) = C(n + r - \ell - 1, 2r - 2\ell) - C(n - j + r - \ell, 2r - 2\ell)` holds vacuously as `0` at `j = 1` alongside `a^n_{2r+1,1} = 0`.)
- **Lean counterexample & amended theorem** (`Papers/arxiv_2106_06864/AlternatingPaths.lean`):
  - `lastPlatePathCount_one_firstPlate_counterexample`: proves that for every `n ≥ 2`, `lastPlatePathCount n 1 ⟨0, _⟩ = 0` whereas the unamended sum evaluates to `1`.
  - `lastPlatePathCount_closed_form`: proves the closed form for all `2 ≤ n`, `1 ≤ m`, and `j : Fin n` under `(hmj : m ≠ 1 ∨ j.val ≠ 0)` (excluding the boundary pair `(m, j) = (1, 1)` in 1-based indexing).

### 2. Section 3, Theorem 3.8 (lines 237–243): Boundary case `n = 2`

- **Compiled statement**: For `n ≥ 2` and `v \in \mathbb{Z}^n` with `v_1 v_n \neq 0`, if `v \cdot \mathbf{1}` is odd then
  $$m^n_v = m^n_{v - e_1 - e_2} + m^n_{v - e_n} + \sum_{\substack{u \in \mathbb{Z}^{n-2} \\ u \cdot \mathbf{1}\text{ odd}}} m^{n-2}_u m^n_{v - \overline{u} - e_1} + \sum_{\substack{0 \neq u \in \mathbb{Z}^{n-2} \\ u \cdot \mathbf{1}\text{ even}}} m^{n-2}_u m^n_{v - \overline{u} - e_n},$$
  and if `v \cdot \mathbf{1}` is even then
  $$m^n_v = m^n_{v - e_n - e_{n-1}} + m^n_{v - e_1} + \sum_{\substack{u \in \mathbb{Z}^{n-2} \\ u \cdot \mathbf{1}\text{ odd}}} m^{n-2}_u m^n_{v - r(\overline{u}) - e_n} + \sum_{\substack{0 \neq u \in \mathbb{Z}^{n-2} \\ u \cdot \mathbf{1}\text{ even}}} m^{n-2}_u m^n_{v - r(\overline{u}) - e_1}.$$
- **Note**: When `n = 2`, plates `2` and `n` coincide (`e_2 = e_n`), so paths whose first reflection is at plate `2` and paths whose first reflection is at plate `n` are identical rather than disjoint. Consequently, for `v = (1, 2)` (`v \cdot \mathbf{1} = 3` odd), `m^2_{(1,2)} = 1`, whereas the right-hand side evaluates to `m^2_{(0,1)} + m^2_{(1,1)} = 1 + 1 = 2`; and for `v = (1, 1)` (`v \cdot \mathbf{1} = 2` even), `m^2_{(1,1)} = 1`, whereas the right-hand side evaluates to `m^2_{(0,0)} + m^2_{(0,1)} = 1 + 1 = 2`. For all `n ≥ 3`, the four-class recursion holds verbatim (note that `m^{n-2}_{e_1} = 0` because a path within `n - 2` plates cannot start at plate `1` and have its sole reflection at plate `1`).
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2106_06864/PathCountRecursion.lean`):
  - `pathCount_two_recursion_counterexample_even` and `pathCount_two_recursion_counterexample_odd`: verify `m^2_{(1,1)} = 1` vs. `2` and `m^2_{(1,2)} = 1` vs. `2`.
  - `pathCount_recursion_odd` and `pathCount_recursion_even`: prove the four-class recursion for all `n ≥ 3`.

### 3. Section 5, Corollary 5.5 (lines 602–612): Missing odd-weight family `(α, β, α + β + 1)`

- **Compiled statement**: For `(a_1, a_2, a_3) \in \mathbb{Z}^3` with `a_1, a_2, a_3 \ge 0` and `a_1 + a_2 + a_3` odd, there exists a path corresponding to `(a_1, a_2, a_3)` if and only if either:
  1. `a_1 + a_2 \ge a_3`, `a_2 + a_3 \ge a_1`, and `a_3 + a_1 \ge a_2`; or
  2. there exists `\alpha \ge 0` such that `(a_1, a_2, a_3) = (\alpha, \alpha + 1, 0)`.
- **Note**: For any integers `\alpha, \beta \ge 0`, the vector `(a_1, a_2, a_3) = (\alpha, \beta, \alpha + \beta + 1)` has `a_1 + a_2 + a_3 = 2(\alpha + \beta) + 1` odd, violates `a_1 + a_2 \ge a_3` (since `a_1 + a_2 = \alpha + \beta < \alpha + \beta + 1 = a_3`), and has `a_3 \ge 1 > 0` (so it does not lie in branch (2)). Yet the down-up alternating word obtained by concatenating `\alpha` copies of `31`, `\beta` copies of `32`, and a terminal `3` (e.g., `31323` for `(1, 1, 3)`) starts at plate `1` (`3 > 1`) and has reflection vector `(\alpha, \beta, \alpha + \beta + 1)`.
- **Lean counterexamples & amended theorem** (`Papers/arxiv_2106_06864/PathExistence.lean`):
  - `exists_path_odd_counterexample_113` and `exists_path_odd_family_counterexample`: construct valid paths for `(1, 1, 3)` and for every `(α, β, α + β + 1)` (`α, β : ℕ`) while proving that neither condition (1) nor condition (2) holds.
  - `exists_path_three_odd_iff`: proves the complete equivalence including the third branch `a₁ + a₂ + 1 = a₃` (`(α, β, α + β + 1)` for `α, β : ℕ`). (For `n \ge 1`, branches (1) and (2) account for `C(n + 1, 2) + 1` vectors of total weight `2n + 1`, and adding the `n + 1` vectors `(\alpha, \beta, n + 1)` with `\alpha + \beta = n` from branch (3) yields `C(n + 1, 2) + (n + 1) + 1 = C(n + 2, 2) + 1`, matching Theorem 5.6's formula `b^3_{2n+1} = C(n + 2, 2) + 1` formalized in `distinctVecCount_three_odd`.)

## Source & Attribution

- **Title**: *On the Refinement of Certain Statistics on Alternating Words*
- **Author(s)**: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, Yuan-Ting Huang
- **Copyright**: Copyright © 2021 Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, Yuan-Ting Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06864 (`arXiv:2106.06864v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and numerical example in Sections 1–5 of `arXiv:2106.06864v1` is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero megatheorem axioms. All declarations live inside `namespace Papers.arxiv_2106_06864`.

Three boundary/edge-case discrepancies in the compiled preprint (`arXiv:2106.06864v1`) are documented with explicit counterexamples and proved in their sharp amended forms; see `## Formalization Notes`.

## Canonical Mathematical Representation

- **Glass plates `{1, …, n}`**: `Fin n` (`0 < 1 < … < n - 1`).
- **Down-up alternating words & glass-plate reflection paths**: `IsAlternatingWord` (`w₀ > w₁ < w₂ > …`) and `GlassPath n`, equipped with starting-plate predicates (`StartsAtPlate`, `StartsAtFirstPlate`), reflection-multiplicity vectors `reflectionVec : Fin n → ℤ`, and path/word statistics `pathCount` (`N(v)`), `pathCountFrom`, `totalPathCount` (`a^n_m`), `distinctVecCount` (`b^n_m`), `alternatingWordCount` (`N_{n,m}`), and `lastPlatePathCount` (`a^n_{m,j}`).
- **Multivariate generating functions**: `MvPowerSeries (Fin n) R` (`genSeries`, `revSeries`, `evenSeries`), numerator/denominator polynomials `MvPolynomial (Fin n) ℤ` (`nuPoly`, `dePoly`), and rational identities in `FractionRing (MvPowerSeries (Fin n) R)`.
- **Higher-order arithmetic sequences**: `fwdDiff (1 : ℕ)` from `Mathlib.Algebra.Group.ForwardDiff`.

## Module Map

| Paper Section | Compiled Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–3 (Core Defs) | Definition 1.1, Definition 2.1 | `Papers/arxiv_2106_06864/Defs.lean` | `IsAlternatingWord`, `GlassPath`, `GlassPath.StartsAtPlate`, `GlassPath.StartsAtFirstPlate`, `GlassPath.reflectionVec`, `pathCount`, `pathCountFrom`, `totalPathCount`, `distinctVecCount`, `alternatingWordCount`, `lastPlatePathCount` |
| Section 1 & Section 3 (Reversal) | Example 1.2, `N_{n,m} = a^n_m`, `N(v) = N(revVec v)` | `Papers/arxiv_2106_06864/PathCountDecomposition.lean` | `pathCountFrom_eq_split`, `pathCountFrom_eq_two_step`, `pathCount_eq_pathCount_revVec`, `alternatingWordCount_eq_totalPathCount`, `example_1_2_totalPathCount`, `example_1_2_pathCount_211`, `example_1_2_distinctVecCount` |
| Section 2 | Theorem 2.2 (closed form of `a^n_{m,j}`), `(m, j) = (1, 1)` disproof | `Papers/arxiv_2106_06864/AlternatingPaths.lean` | `totalPathCount_eq_sum_lastPlatePathCount`, `sec2AuxSeq`, `lastPlatePathCount_even`, `lastPlatePathCount_odd`, `lastPlatePathCount_one_firstPlate_counterexample`, `lastPlatePathCount_closed_form` |
| Section 3 (Part 1) | Definitions 3.1–3.2, Lemma 3.3, Remark 3.4, Lemma 3.5, Remark 3.9 | `Papers/arxiv_2106_06864/GeneratingFunctions.lean` | `genSeries`, `revSeries`, `genSeries_two_eq_div`, `pathCount_two_eq`, `genSeries_eq_sub`, `pathCount_of_last_eq_zero`, `pathCount_snoc_zero`, `evenSeries` |
| Section 3 (Part 2) | Polynomial structure, parity & coprimality of `nu(D^n_1)`, `de(D^n_1)` | `Papers/arxiv_2106_06864/GeneratingFunctionPolynomials.lean` | `nuPoly`, `dePoly`, `dePoly_mul_genSeries`, `nuPoly_sub_one_support_odd`, `dePoly_support_even`, `isRelPrime_nuPoly_dePoly`, `evenSeries_genSeries_mul_dePoly` |
| Section 3 (Part 3) | Theorem 3.6 (`D^n_1` recursion), Example 3.7 (`D^3_1`) | `Papers/arxiv_2106_06864/GeneratingFunctionsRecursions.lean` | `genSeries_mul_dePoly_pred`, `genSeries_eq_mul_inv_pred`, `genSeries_eq_div_pred`, `nuPoly_three`, `dePoly_three`, `genSeries_three_eq_div` |
| Section 3 (Part 4) | Theorem 3.8 (four-class recursion for `m^n_v = N(v)`), `n = 2` disproofs | `Papers/arxiv_2106_06864/PathCountRecursionBijection.lean`, `Papers/arxiv_2106_06864/PathCountRecursion.lean` | `padInnerVec`, `padInnerVecTo`, `pathCount_recursion_raw`, `pathCount_two_recursion_counterexample_even`, `pathCount_two_recursion_counterexample_odd`, `pathCount_recursion_odd`, `pathCount_recursion_even` |
| Section 4 (Part 1) | Definitions 4.1, 4.3, Lemma 4.5 (Tick Lemma), Theorem 4.7 | `Papers/arxiv_2106_06864/ThreePlatesDiagonals.lean` | `mEntry`, `mEntry_zero`, `mEntry_tick_recursion`, `diagSeq`, `nonzeroDiags_eq_Icc`, `length_sortedDiags`, `diagSeq_one_pos` |
| Section 4 (Part 2) | Definition 4.4, Theorems 4.7–4.8, Lemma 4.9, Theorem 4.10, Example 4.11, Theorem 4.12 | `Papers/arxiv_2106_06864/ThreePlatesClosedForm.lean` | `diffSeq`, `IsArithSeqOfOrder`, `leadingTerm`, `isArithSeqOfOrder_diagSeq_even`, `isArithSeqOfOrder_diagSeq_odd`, `leadingTerm_diagSeq`, `leadingTerm_diffSeq_diagSeq_binomial_ratio`, `example_4_10_pathCount_757`, `pathCount_three_closed_form`, `mEntry_closed_form` |
| Section 5 (Part 1) | Definitions 5.1–5.2, Lemma 5.3, Theorem 5.4, Corollary 5.5 | `Papers/arxiv_2106_06864/PathExistence.lean` | `pathOfWord`, `Connectable`, `connectPaths`, `connectable_basic_pairs`, `exists_path_three_even_iff`, `exists_path_odd_counterexample_113`, `exists_path_odd_family_counterexample`, `exists_path_three_odd_iff` |
| Section 5 (Part 2) | Theorem 5.6 (`b^3_{2n}`, `b^3_{2n+1}`) & non-degenerate witnesses | `Papers/arxiv_2106_06864/ThreePlatesVectorCounts.lean` | `distinctVecCount_three_zero`, `distinctVecCount_three_one`, `distinctVecCount_three_even`, `distinctVecCount_three_odd`, `intended_domain_nonvacuity_witness` |
