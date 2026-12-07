# Refined Eulerian Numbers and Ballot Permutations (`arXiv:2102.08508v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`).

## Formalization Notes

The notes below record statement discrepancies found in the compiled text of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations*, `arXiv:2102.08508v1` (`main.tex`), together with compiling counterexamples on canonical carriers and verified repairs under the paper's standing assumptions.

---

### 1. Section 1 (`main.tex` lines 246–252): Prose Definition vs. Equation (1.3) for $U(n, d, j)$

#### Printed statement
For $n \ge 2$, $1 \le j \le n$, and $0 \le d \le n$, the prose defines $U(n, d, j)$ as *"the number of permutations of length $n$ with $d - 1$ descents or $n - d - 1$ ascents and first letter $j$"*, immediately followed by Equation (1.3):
$$U(n, d, j) = A(n, n - d - 1, j) + A(n, d - 1, j).$$

#### Discrepancy and counterexample
For a permutation $\pi \in \mathfrak{S}_n$, $\mathrm{asc}(\pi) = n - 1 - \mathrm{des}(\pi)$, so having $n - d - 1$ ascents is equivalent to having $d$ descents rather than $n - d - 1$ descents; moreover, an unmultiplied set union counts elements satisfying both conditions once rather than with multiplicity $2$. Under the paper's standing bounds $n \ge 2$, $1 \le j \le n$, $0 \le d \le n$:
- At $(n, d, j) = (2, 0, 1)$, the prose set includes the identity permutation $12$ (since $\mathrm{asc}(12) = 1 = n - d - 1$), giving cardinality $1$, whereas Eq. (1.3) gives $A(2, 1, 1) + A(2, -1, 1) = 0$ (`proseSymmRefinedCount_two_zero_one_ne` in [`Sequences.lean`](Papers/arxiv_2102_08508/Sequences.lean)).
- At $(n, d, j) = (2, 1, 1)$, the prose set counts $12$ once (cardinality $1$), whereas Eq. (1.3) gives $A(2, 0, 1) + A(2, 0, 1) = 2$ (`proseSymmRefinedCount_two_one_one_ne` in [`Sequences.lean`](Papers/arxiv_2102_08508/Sequences.lean)).
- Subsequent formulas in Sections 2–4 also rely on the boundary case $n = 1$, where Eq. (1.3) gives $U(1, 0, 1) = U(1, 1, 1) = 1$ (`symmRefinedEulerian_one_zero_one`, `symmRefinedEulerian_one_one_one`).

#### Formalization
Equation (1.3) $U(n, d, j) = A(n, n - d - 1, j) + A(n, d - 1, j)$ (`symmRefinedEulerian` in [`Sequences.lean`](Papers/arxiv_2102_08508/Sequences.lean)) is the intended definition used throughout Eq. (1.4) and Sections 2–4.

---

### 2. Section 2 (`main.tex` lines 412–413 and 423–424, Proposition 2.5): Missing Factor $t$ in the Denominator of $U(t, x, y)$

#### Printed statement
Both Proposition 2.5 (`main.tex` lines 412–413) and the final line of its proof (`main.tex` lines 423–424) print the closed form of $(\hat{U}(t, x, y) - \hat{U}(t, -x, y)) / 2$ inside $\mathrm{D}^{t,x}$ with denominator
```tex
2\brk1{e^{(t-1)x(y+1)}}-1\brk1{t-e^{(t-1)x(y+1)}}
```
omitting the factor $t$ multiplying $e^{(t - 1) x (y + 1)}$ in the first factor.

#### Discrepancy and counterexample
1. Under the intended bracketed grouping $2 (e^{(t - 1) x (y + 1)} - 1) (t - e^{(t - 1) x (y + 1)})$, the denominator has zero constant term (`constantCoeff_printed_bracketed_denom_eq_zero` in [`RefinedEulerianGF.lean`](Papers/arxiv_2102_08508/RefinedEulerianGF.lean)), so it is not invertible in $\mathbb{Q}\llbracket t, x, y \rrbracket$, and even after clearing denominators the $t^0 x^1 y^1$ coefficient of the identity fails ($0 \ne 2$, `printed_bracketed_denom_mul_ne`).
2. Under the literal LaTeX brace grouping $2[e^{(t - 1) x (y + 1)}] - 1[t - e^{(t - 1) x (y + 1)}] = 3 e^{(t - 1) x (y + 1)} - t$, the denominator is invertible with constant term $3$, yielding $t^0 x^1 y^1$ coefficient $2/3 \ne 1 = U(1, 0, 1)$ (`oddSymmRefinedGF_ne_printed_literal_denom` in [`RefinedEulerianGF.lean`](Papers/arxiv_2102_08508/RefinedEulerianGF.lean)).

#### Formalization
Restoring the factor $t$ from Corollary 2.4 gives the denominator $2 (t e^{(t - 1) x (y + 1)} - 1) (t - e^{(t - 1) x (y + 1)})$, which is proved in `denom_mul_hatSymmRefinedGF_sub_neg` and `oddSymmRefinedGF_eq_diagonalUpperOp` ([`RefinedEulerianGF.lean`](Papers/arxiv_2102_08508/RefinedEulerianGF.lean)).

---

### 3. Section 3.1 (`main.tex` line 440, Theorem 3.1 / Equation (3.1)): Inner Summation Upper Bound $k \le l - 1$ Omits $k = l$

#### Printed statement
For $n \ge 3$, $2 \le j \le n - 1$, and $0 \le d \le n - 1$, Equation (3.1) prints:
$$E(n, d, j) = \sum_{l=1}^{n-2} \sum_{k=0}^{l-1} \sum_{u=0}^{j-2} \binom{j-2}{u} \binom{n-j-1}{l-1-u} A(n - l - 2, d - k - 1) U(l, k, u + 1) + V(n - 2, d - 1, j - 1) - V(n - 2, d - 2, j - 1)$$
(also writing draft symbol $V$ for $A$).

#### Discrepancy and counterexample
In Case 2 of the proof (`main.tex` lines 473–489), the suffix $j \pi_{n-l+2} \cdots \pi_n$ of length $l$ can have $l - 1$ descents ($k - 1 = l - 1$), which requires the $k = l$ summand $U(l, l, u + 1) = A(l, l - 1, u + 1)$ (and in fact the $l = n - 2$ boundary computation at `main.tex` line 508 itself writes $\sum_{k=0}^l$). Without the $k = l$ term, Equation (3.1) differs from $E(n, d, j)$ within the standing hypotheses $n \ge 3$, $2 \le j \le n - 1$, $0 \le d \le n - 1$:
- At $(n, d, j) = (3, 2, 2)$, the printed RHS evaluates to $-1$ whereas $E(3, 2, 2) = 0$ (`printedRecEndjRHS_three_two_two_ne` in [`FactorEulerianGF.lean`](Papers/arxiv_2102_08508/FactorEulerianGF.lean)).
- At $(n, d, j) = (4, 2, 2)$, the printed RHS evaluates to $1$ whereas $E(4, 2, 2) = 2$ (counting $3142$ and $3241$; `printedRecEndjRHS_four_two_two_ne` in [`FactorEulerianGF.lean`](Papers/arxiv_2102_08508/FactorEulerianGF.lean)).

#### Formalization
Extending the inner summation upper bound from $l - 1$ to $l$ ($\sum_{k=0}^l$, or equivalently $\sum_{k=0}^{\min(d - 1, l)}$) gives the exact combinatorial recurrence proved in `factorEulerian_eq_sum` and `factorEulerian_eq_sum_min` ([`FactorEulerianGF.lean`](Papers/arxiv_2102_08508/FactorEulerianGF.lean)) and aligns with Theorem 3.2.

---

### Minor Typographical Notes (Non-Substantive)

- In Remark 2.3 (`main.tex` lines 386–388), the text writes *"for $1 \le j \le n$"* and $\sum_{i=1}^\infty j^{l-1} (j + 1)^{n - l} x^j$ in place of *"for $1 \le l \le n$"* and $\sum_{j=1}^\infty j^{l-1} (j + 1)^{n - l} x^j$. This index naming typo is normalized cleanly in `toPowerSeries_refinedEulerianPoly` ([`FactorEulerianFormula.lean`](Papers/arxiv_2102_08508/FactorEulerianFormula.lean)).
- In the proof of Theorem 1.4 (`main.tex` line 789), a stray closing parenthesis appears in $B(t, x + x y))$.

## Source & Attribution

- **Title**: *Refined Eulerian numbers and ballot permutations*
- **Author(s)**: Tongyuan Zhao, Yue Sun, Feng Zhao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.08508 (`arXiv:2102.08508v1`); DOI: https://doi.org/10.1016/j.aam.2021.102300; Advances in Applied Mathematics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration lives strictly inside `namespace Papers.arxiv_2102_08508` and is exported through [`Papers/arxiv-2102.08508.lean`](Papers/arxiv_2102_08508/).
- **Coverage**: Every compiled definition, lemma, proposition, theorem, corollary, and remark in `main.tex` (`arXiv:2102.08508v1`, lines 1–1060) is formalized. Three printed statement discrepancies found in the preprint are documented, shown not to hold as stated via counterexample on canonical carriers, and repaired in `## Formalization Notes`. Two concrete non-vacuity checks on `Perm (Fin 3)` (`nonvacuity_theorem12_n3_d1`, `nonvacuity_theorem14_n3_d1_j2`) verify non-degeneracy of the main theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2102.08508.lean`](Papers/arxiv_2102_08508/) | Root export importing all 15 leaf modules |
| [`Defs.lean`](Papers/arxiv_2102_08508/Defs.lean) | Permutation height $h(\pi)$, prefix statistics, ballot permutations $\mathscr{B}_n$, ballot numbers $b_n$, Dyck permutations, cycle orbits, Spiro's statistic $M(\pi)$, odd-order permutations $\mathscr{O}_n$, word and cyclic factors |
| [`Sequences.lean`](Papers/arxiv_2102_08508/Sequences.lean) | Integer-indexed counts $A(n, d)$, $b(n, d)$, $A(n, d, j)$, $U(n, d, j)$ (Eqs. 1.3–1.4 + Note #1), $E(n, d, j)$, $b_{n,d}(i, j)$, $b(n, d, j)$, $p_{n,d}(i, j)$, $l(n, d)$, polynomials $A_n(t)$, $A_n^{\langle j \rangle}(t)$ |
| [`GeneratingSeries.lean`](Papers/arxiv_2102_08508/GeneratingSeries.lean) | Multi-indices `fin2`/`fin3`/`fin4`, multivariate EGFs, substitutions, upper diagonal truncation $\mathrm{D}^{t,x}$, Laurent embeddings and `laurentSubstXYZInvY` |
| [`EulerianEGF.lean`](Papers/arxiv_2102_08508/EulerianEGF.lean) | Eulerian exponential generating function $A(t, x)$ and closed form |
| [`RefinedEulerianGF.lean`](Papers/arxiv_2102_08508/RefinedEulerianGF.lean) | Section 2: Lemma 2.1, Theorem 2.2 ($A(t, x, y)$), Corollary 2.4 ($\hat{U}(t, x, y)$), Proposition 2.5 ($U(t, x, y)$ + Note #2) |
| [`LowestPointBijection.lean`](Papers/arxiv_2102_08508/LowestPointBijection.lean) | Lowest-point reversal-concatenation splitting/gluing bijection for ballot permutations |
| [`OddSingleCycle.lean`](Papers/arxiv_2102_08508/OddSingleCycle.lean) | Single-cycle Spiro formula $l(n, d) = 2 A(n - 1, d - 1)$ and single-cycle $1nj$ count |
| [`OddOrderExponential.lean`](Papers/arxiv_2102_08508/OddOrderExponential.lean) | Cycle-decomposition exponential formula for $O(t, x)$ |
| [`BallotEnumeration.lean`](Papers/arxiv_2102_08508/BallotEnumeration.lean) | Wang–Zhao quadratic identity (`[WZ20a, Thm 3.7]`), Theorem 1.3 ($B(t, x)$), Theorem 1.1 ($b_n$ via double factorials) |
| [`OddOrderCycles.lean`](Papers/arxiv_2102_08508/OddOrderCycles.lean) | Section 3.3: Theorem 3.5 recurrence for $p_{n,d}(1, j)$ and factorization $P(t, x, y) = t x^2 y\, O(t, x + x y)\, U(t, x, y)$ |
| [`CyclicFactorToeplitz.lean`](Papers/arxiv_2102_08508/CyclicFactorToeplitz.lean) | Cyclic-shift conjugation invariance $p_{n,d}(i, j) = p_{n,d}(1, j - i + 1)$ and Laurent bridge `toLaurentVar2Of4_evalXYZInvY` |
| [`BallotFactorGF.lean`](Papers/arxiv_2102_08508/BallotFactorGF.lean) | Section 3.2: Theorem 3.3 recurrence for $b(n, d, j)$, Theorem 3.4 ($B(t, x, y)$ equation), upper-diagonal uniqueness |
| [`FactorEulerianGF.lean`](Papers/arxiv_2102_08508/FactorEulerianGF.lean) | Section 3.1: Theorem 3.1 combinatorial recurrence for $E(n, d, j)$ (+ Note #3) |
| [`FactorEulerianFormula.lean`](Papers/arxiv_2102_08508/FactorEulerianFormula.lean) | Remark 2.3 (Worpitzky series for $A_n^{\langle l \rangle}(x)$) and Theorem 3.2 closed form for $E(t, x, y)$ |
| [`WangZhangTheorem.lean`](Papers/arxiv_2102_08508/WangZhangTheorem.lean) | Theorem 1.2 (Spiro), Theorem 3.6, Theorem 1.4 (Wang–Zhang), Theorem 4.1 (Stanley), and `Perm (Fin 3)` witnesses |

## Main Results Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `ballotNumber_eq_doubleFactorial` | `BallotEnumeration.lean` |
| Theorem 1.2 | `ballotEulerian_eq_oddOrderSpiroCount_nat`, `card_ballotPermFinset_descentCount_eq_oddOrder` | `WangZhangTheorem.lean` |
| Eq. (1.1)–(1.2) | `eulerianFullGF_eq_div`, `eulerianGF_eq_sub_one`, `eulerianGF_eq_expOneSubTX_div` | `EulerianEGF.lean` |
| Theorem 1.3 | `ballotEulerianGF_eq_formalExp` | `BallotEnumeration.lean` |
| Theorem 1.4 | `ballotFactorGF_eq_two_mul_oddCycleSingleGF`, `ballotFactorCount_one_add_symm_eq_two_mul_oddCycleFactorCount`, `symmBallotFactor_eq_two_mul_oddCycleFactorCount_all` | `WangZhangTheorem.lean` |
| Eq. (1.3)–(1.4) | `symmRefinedEulerian_def`, `symmRefinedEulerian_sub` (see Note #1) | `Sequences.lean` |
| Lemma 2.1 & Eqs. (2.2)–(2.3) | `refinedEulerian_rec`, `refinedEulerian_rec_succ`, `refinedEulerian_succ_third` | `RefinedEulerianGF.lean` |
| Theorem 2.2 | `t_sub_exp_mul_refinedEulerianGF`, `refinedEulerianGF_eq_div` | `RefinedEulerianGF.lean` |
| Remark 2.3 | `toPowerSeries_refinedEulerianPoly`, `toPowerSeries_refinedEulerianPoly_mul_inv` | `FactorEulerianFormula.lean` |
| Corollary 2.4 | `hatSymmRefinedGF_eq_subst`, `t_sub_exp_mul_hatSymmRefinedGF`, `hatSymmRefinedGF_eq_div` | `RefinedEulerianGF.lean` |
| Proposition 2.5 | `two_mul_oddSymmRefinedGF_add_flipTX`, `oddSymmRefinedGF_eq_diagonalUpperOp` (see Note #2) | `RefinedEulerianGF.lean` |
| Theorem 3.1 | `factorEulerian_eq_sum_min`, `factorEulerian_eq_sum` (see Note #3) | `FactorEulerianGF.lean` |
| Theorem 3.2 | `factorEulerianGF_eq_subst`, `sq_t_sub_exp_mul_factorEulerianGF`, `factorEulerianGF_eq_div` | `FactorEulerianFormula.lean` |
| Theorem 3.3 | `factorEulerian_add_pred_eq_sum_ballot_nat`, `factorEulerian_add_pred_eq_sum_ballot` | `BallotFactorGF.lean` |
| Theorem 3.4 | `ballotFactorGF_mul_flipTX_add`, `toLaurentFirstVar_ballotFactorGF_mul_add` | `BallotFactorGF.lean` |
| Theorem 3.5 | `oddCycleFactorCount_one_eq_sum`, `oddCycleFactorCount_one_eq_sum_int` | `OddOrderCycles.lean` |
| Theorem 3.6 | `oddCycleSingleGF_eq_mul_ballotEulerianGF` | `WangZhangTheorem.lean` |
| Toeplitz invariance (Sec. 1/4) | `oddCycleFactorCount_succ_succ`, `oddCycleFactorCount_toeplitz` | `CyclicFactorToeplitz.lean` |
| Theorem 4.1 | `one_sub_y_z_mul_oddCycleFullGF`, `oddCycleFullGF_eq_div`, `toLaurentVar2Of4_oddCycleFullGF` | `WangZhangTheorem.lean` |

## Verification

Build and inspect the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_08508'
lake exe axioms --module 'Papers.arxiv_2102_08508'
```
