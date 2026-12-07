# Multiple Sums and Partition Identities (`arXiv:2102.00821v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roudy El Haddad, *Multiple Sums and Partition Identities*
(`arXiv:2102.00821v1`, *Notes on Number Theory and Discrete Mathematics* 28(2), 200–233 (2022)).

## Source & Attribution

- **Title**: *Multiple Sums and Partition Identities*
- **Author(s)**: Roudy El Haddad
- **Copyright**: Copyright © 2021 Roudy El Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00821 (`arXiv:2102.00821v1`); DOI:
  https://doi.org/10.7546/nntdm.2022.28.2.200-233; *Notes on Number Theory and Discrete Mathematics*,
  28(2), 200–233 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled sections, definitions, lemmas, theorems, corollaries, and
examples (Sections 1–6) of `Multiple_Sums_Arxiv.tex`
(`arXiv:2102.00821v1`). Every declaration is exported strictly inside `namespace Papers.arxiv_2102_00821`
and proved unconditionally with zero `sorry`s. In particular, the closed-form multiple zeta block
evaluations $\zeta(\{4\}^m)$ and $\zeta(\{6\}^m)$ (labeled `Conjecture 5.1` and `Conjecture 5.2` in
the paper) are proved directly from Euler's complex sine product formula.

Five typographical/statement discrepancies in `arXiv:2102.00821v1` are explicitly refuted by
counterexample theorems under standard Lean axioms and proved in sharp repaired form matching the
source proofs; see [Formalization Notes](#formalization-notes). Tacit domain boundary conditions from the informal text
are stated explicitly where mathematically required (`1 ≤ p` in even-weight MZV series, `1 ≤ n` in
the finite MZV limit, `m + k ≤ f.natDegree` and `k < f.natDegree` for derivative root relations,
`b i ≠ 0` in the generalized binomial theorem, and both `m ≤ n` truncated `n - m + 1` and
untruncated `n + 1 - m` lower indices for Stirling numbers of the first kind).

## Module Map

| Module | Source Coverage | Key Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2102_00821/Defs.lean) | Sec. 1 & 6.1 | `multipleSum`, `symmMultipleSum`, `recurrentSum`, strictly/weakly monotone tuple equivalences |
| [`Variation.lean`](Papers/arxiv_2102_00821/Variation.lean) | Sec. 2 | One-step, full, truncated, and nested recursive (`iterVar`) variation formulas and `m = 2`, `p = 2`, `p = m - 2` examples |
| [`Partitions.lean`](Papers/arxiv_2102_00821/Partitions.lean) | Sec. 3.1–3.2 | Alternating Stirling row sum, multiplicity bounds, `altWeight`, `unsignedWeight`, Cauchy's cycle-type formula |
| [`PartitionWeights.lean`](Papers/arxiv_2102_00821/PartitionWeights.lean) | Sec. 3.2 | Subpartition binomial-multiplicity identities, Pochhammer and binomial weight sums |
| [`Reduction.lean`](Papers/arxiv_2102_00821/Reduction.lean) | Sec. 3.2–3.3, 6.1 | Symmetric multiple-sum and recurrent-sum partition reductions, constant-one and consecutive-product corollaries, `m = 1..4` cases |
| [`SetPartitions.lean`](Papers/arxiv_2102_00821/SetPartitions.lean) | Sec. 3.4 | Set-partition shape counts (`finpartitionsOfShape`), fiber/orbit partitions, isotropy sign cancellation |
| [`GeneralReduction.lean`](Papers/arxiv_2102_00821/GeneralReduction.lean) | Sec. 3.4 | General reduction over sequence permutations, remark forms, `m = 2, 3` examples |
| [`EvenZetaBlocks.lean`](Papers/arxiv_2102_00821/EvenZetaBlocks.lean) | Sec. 5.2 prereq | Unconditional proofs of $\zeta(\{4\}^m)$ and $\zeta(\{6\}^m)$ via Euler's sine product |
| [`Polynomials.lean`](Papers/arxiv_2102_00821/Polynomials.lean) | Sec. 4.1–4.3 | Viète coefficient–root formulas, higher-derivative root relations + Sec. 4.2 disproof/repair, generalized binomial theorem |
| [`MultipleZetaLimits.lean`](Papers/arxiv_2102_00821/MultipleZetaLimits.lean) | Sec. 4.3 | Finite and infinite MZV sum-product identities and limits (`zeta_sum_*`, `limit_zeta_sum_*`) |
| [`MultiplePowerSums.lean`](Papers/arxiv_2102_00821/MultiplePowerSums.lean) | Sec. 5.1 | Faulhaber power sums, multiple power-sum reductions, unsigned Stirling number identities, `m = 2, 3` cases |
| [`MultipleHarmonic.lean`](Papers/arxiv_2102_00821/MultipleHarmonic.lean) | Sec. 5.2 | Even-weight MZV partition/Bernoulli reductions, even zeta values (`2k = 2..18`), blocks of twos/fours/sixes + disproofs/repairs, depth decay |
| [`OddEvenPartitions.lean`](Papers/arxiv_2102_00821/OddEvenPartitions.lean) | Sec. 6 | Parity-split recurrent vs. symmetric multiple-sum identities (`m = 2, 3, 4`), odd/even partition weights and binomial identities + disproofs/repairs |

Root umbrella: [`../arxiv-2102.00821.lean`](Papers/arxiv_2102_00821/).

## Upstream Carriers & Prerequisites Reused

- Integer partitions & Stirling numbers: `Nat.Partition`, `TauCeti.Combinatorics.Enumerative.Partition.Basic`,
  `PaperLib.Combinatorics.Enumerative.Stirling`, `PaperLib.Combinatorics.Enumerative.Twelvefold`.
- Finite set partitions & permutation orbits: `Finpartition`, `TauCeti.Order.Partition.Finpartition`,
  `TauCeti.GroupTheory.Perm.OrbitCount.Basic`.
- Polynomials, Viète, Pochhammer & Bernoulli: `Mathlib.RingTheory.Polynomial.Vieta`,
  `Mathlib.RingTheory.Polynomial.Pochhammer`, `Mathlib.Algebra.Polynomial.Derivative`,
  `Mathlib.NumberTheory.Bernoulli`.
- Riemann zeta & multiple zeta values: `Mathlib.NumberTheory.LSeries.RiemannZeta`,
  `Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd`,
  `PaperLib.NumberTheory.Harmonic.OddHarmonic`, and
  `PaperLib.NumberTheory.MultipleZeta.{Basic,MultipleHarmonic,EvenTwoProduct,FiniteBernoulli,HarmonicRegularization}`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2102_00821'
```

## Formalization Notes

All items below concern typographical or statement discrepancies found in the compiled LaTeX source
`Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`: Roudy El Haddad,
*Multiple Sums and Partition Identities*, *Notes on Number Theory and Discrete Mathematics* 28(2),
200–233 (2022)). In each case, the paper's proof or surrounding context matches the sharp repaired
statement proved in Lean, and the literal printed formula is refuted by an explicit theorem proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Omitted falling-factorial leading factor in the Section 4.2 derivative factorization setup**
   (`Multiple_Sums_Arxiv.tex:1075`, `Multiple_Sums_Arxiv.tex:1099`, `arXiv:2102.00821v1`)
   - **Printed statement**: Both the Section 4.2 theorem setup (`line 1075`) and `Corollary 4.1`
     setup (`line 1099`) write
     $$f^{(k)}(x) = \sum_{i=0}^{n-k} a_{(k);i} x^i = \sum_{j=k}^n \frac{j!}{(j-k)!} a_j x^{j-k} = a_n (x - r_{(k);1})\cdots(x - r_{(k);n-k}),$$
     omitting the factor $\frac{n!}{(n-k)!}$ on the leading coefficient $a_n$.
   - **Disproof**: `Papers.arxiv_2102_00821.section_4_2_setup_factorization_disproof` in
     [`Polynomials.lean`](Papers/arxiv_2102_00821/Polynomials.lean) exhibits $f = X^2 \in \mathbb{Q}[X]$ and $k = 1$, where
     $f' = 2X \ne 1 \cdot (X - 0)$.
   - **Repaired form**: The proof (`line 1087`) already computes the exact leading coefficient
     $a_{(k);n-k} = \frac{n!}{(n-k)!} a_n$. We formalize the exact factorization
     `Papers.arxiv_2102_00821.iterate_derivative_eq_descFactorial_mul_prod_roots` and derive the
     unmodified conclusions of Section 4.2 (`factorial_div_mul_sum_partitions_polyRootSeq_eq_iterate_derivative`,
     `sum_polyRootSeq_div_natDegree_eq_iterate_derivative`, and
     `roots_sum_div_natDegree_eq_iterate_derivative`).

2. **Omitted `(-1)^m` factor in the middle zeta-partition sums of Section 5.2**
   (`Theorem 5.3` at `Multiple_Sums_Arxiv.tex:1373` and `1390`, `Conjecture 5.1` at `line 1439`,
   and `Conjecture 5.2` at `line 1476`, `arXiv:2102.00821v1`)
   - **Printed statement**: The middle partition-sum expressions in `Theorem 5.3`, `Conjecture 5.1`,
     and `Conjecture 5.2` write
     $$\sum_{\sum i \cdot y_{k,i} = m} \prod_{i=1}^{m} \frac{(-1)^{y_{k,i}}}{y_{k,i}!\, i^{y_{k,i}}} (\zeta(2ip))^{y_{k,i}}$$
     (with $p = 1, 2, 3$, i.e., $\zeta(2i)$, $\zeta(4i)$, and $\zeta(6i)$ respectively) without the
     leading sign factor $(-1)^m$ present in `Theorem 5.2` (`line 1307`).
   - **Disproofs**: For odd $m$ (such as $m = 1$), the middle expression is negative while the left-
     and right-hand sides are strictly positive. We prove refutations at $m = 1$:
     - `Papers.arxiv_2102_00821.theorem_5_3_missing_sign_counterexample`
     - `Papers.arxiv_2102_00821.conjecture_5_1_missing_sign_counterexample`
     - `Papers.arxiv_2102_00821.conjecture_5_2_missing_sign_counterexample`
   - **Repaired forms**: Restoring $(-1)^m$ yields the exact identities proved in
     `Papers.arxiv_2102_00821.theorem_5_3_zeta`,
     `Papers.arxiv_2102_00821.conjecture_5_1_zeta`, and
     `Papers.arxiv_2102_00821.conjecture_5_2_zeta` in
     [`MultipleHarmonic.lean`](Papers/arxiv_2102_00821/MultipleHarmonic.lean).

3. **Finite upper summation limit `n` instead of `\infty` in the `m = 3` examples of `Conjecture 5.1` and `Conjecture 5.2`**
   (`Multiple_Sums_Arxiv.tex:1463–1465`, `Multiple_Sums_Arxiv.tex:1498–1500`, `arXiv:2102.00821v1`)
   - **Printed statement**: In both `m = 3` examples, the single-variable sums inside the middle
     polynomial expressions are written with finite upper bound $\sum_{N=1}^{n}$ rather than
     $\sum_{N=1}^{\infty}$.
   - **Disproofs**: At $n = 1$, each middle expression evaluates to $\frac{1}{6} - \frac{1}{2} + \frac{1}{3} = 0$,
     whereas the exact MZV values $\pi^{12}/681080400$ and $2\pi^{18}/64965492466875$ are strictly
     positive:
     - `Papers.arxiv_2102_00821.conjecture_5_1_example_three_finite_n_counterexample`
     - `Papers.arxiv_2102_00821.conjecture_5_2_example_three_finite_n_counterexample`
   - **Repaired forms**: Replacing the finite upper bound with $\infty$ gives
     `Papers.arxiv_2102_00821.conjecture_5_1_example_three` and
     `Papers.arxiv_2102_00821.conjecture_5_2_example_three` in
     [`MultipleHarmonic.lean`](Papers/arxiv_2102_00821/MultipleHarmonic.lean).

4. **Lower index `N = 1` instead of `N = q` on the right-hand side of the Section 6.1 `m = 2` example**
   (`Multiple_Sums_Arxiv.tex:1553`, `Multiple_Sums_Arxiv.tex:1558`, `arXiv:2102.00821v1`)
   - **Printed statement**: Both `m = 2` equations derived from `Theorem 6.1` keep lower bound $q$
     on the left-hand sums while writing $\bigl(\sum_{N=1}^n a_N\bigr)^2$ and
     $\sum_{N=1}^n a_N^2$ on the right-hand side.
   - **Disproofs**: At $q = 2$, $n = 3$ (satisfying $n \ge q + m - 1$), and $a_N \equiv 1$ over
     $\mathbb{Q}$, the left-hand sum and difference evaluate to $4$ and $2$, whereas the literal
     right-hand sides evaluate to $9$ and $3$:
     - `Papers.arxiv_2102_00821.example_6_1_two_literal_disproof`
     - `Papers.arxiv_2102_00821.example_6_1_two_sub_literal_disproof`
   - **Repaired forms**: Using lower bound $N = q$ yields
     `Papers.arxiv_2102_00821.recurrentSum_add_symmMultipleSum_two` and
     `Papers.arxiv_2102_00821.recurrentSum_sub_symmMultipleSum_two` in
     [`OddEvenPartitions.lean`](Papers/arxiv_2102_00821/OddEvenPartitions.lean).

5. **Incorrect binomial index `n - m + 1` instead of `n + m - 1` in `Theorem 6.4`**
   (`Multiple_Sums_Arxiv.tex:1708`, `Multiple_Sums_Arxiv.tex:1712`, `arXiv:2102.00821v1`)
   - **Printed statement**: `Theorem 6.4` states both even- and odd-partition sums as
     $$\frac{1}{2}\left[\binom{n - m + 1}{m} \pm (-1)^m \binom{n}{m}\right],$$
     whereas the proof on `line 1730` cites the exact multichoose sum $\binom{n + m - 1}{m}$.
   - **Disproofs**: At $m = 2$ and $n = 3$ over $\mathbb{Q}$, the even- and odd-partition sums equal
     $\frac{9}{2}$ and $\frac{3}{2}$, while $\frac{1}{2}[\binom{3-2+1}{2} \pm \binom{3}{2}]$ yields
     $2$ and $-1$:
     - `Papers.arxiv_2102_00821.theorem_6_4_literal_disproof`
     - `Papers.arxiv_2102_00821.theorem_6_4_odd_literal_disproof`
   - **Repaired forms**: Restoring $\binom{n + m - 1}{m}$ yields
     `Papers.arxiv_2102_00821.sum_even_prod_div_factorial_mul_natCast_div_pow` and
     `Papers.arxiv_2102_00821.sum_odd_prod_div_factorial_mul_natCast_div_pow` in
     [`OddEvenPartitions.lean`](Papers/arxiv_2102_00821/OddEvenPartitions.lean).
