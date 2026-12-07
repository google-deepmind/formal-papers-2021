# Formalization of `arXiv:2101.03576`: *On $3-2-1$ values of finite multiple harmonic $q$-series at roots of unity*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Well-definedness of `q`-integers in Theorem A**: Because Theorem A sums up to $k = n$ with $[k]_q$ in denominators, `MultipleZeta.hpt_qBinom_duality` assumes $[k]_q \neq 0$ for $1 \le k \le n$ (implied by `Papers.arxiv_2101_03576.hpt_qBinom_duality_of_pow_ne_one` under $q^m \neq 1$ for $1 \le m \le n$), whereas cyclotomic sums $z_n$ stop at $n - 1$ and only require $[k]_\zeta \neq 0$ for $1 \le k < n$.
- **Theorem 3.1 upper index convention**: In `main.tex`, display `(7)` specifies `1 ≤ j_1 ≤ j_2 ≤ ⋯ ≤ j_w < n`, matching the substitution of `n - 1` into `Theorem A` (`1 ≤ j_i ≤ n - 1`), whereas the following prose sentence repeats Theorem A's `1 ≤ j_i ≤ n`. The formalization follows display `(7)` (`Fin (n - 1)` with `+ 1`, i.e., `1 ≤ j_i < n`).
- **Existence of limits in Corollary 1.1**: Since `cyclotomicQHarmonicLimit` uses `Filter.limUnder`, both the explicit `Tendsto` convergence for each individual summand (`tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one` and `tendsto_cyclotomicQHarmonic_of_two_le`) and the resulting limit equations are proved so that the limit statements are non-vacuous.
- **Typographical misprints in the source LaTeX**: Line 77 writes `1 = q + ⋯ + q^{n-1}` (for `1 + q + ⋯ + q^{n-1}`) and line 217 writes `k_{a+2} < ⋯ < k_{a+b+1} ≤ n` (for `< n`, matching `H_{n-1}`); neither affects the mathematical content formalized here.

None.

All compiled theorems, lemmas, and corollaries in `main.tex` (`2021-01-10`) hold mathematically as stated under the paper's standing assumptions (`n ≥ 1` positive integer, `1 ≤ s_i` in Section 3). Minor LaTeX typographical misprints (`1=q+⋯+q^{n-1}` on line 77, `≤ n` on line 217, and `1 ≤ j_i ≤ n` in the prose on line 266 contradicting `< n` in display `(7)` on line 263) are purely typographical and noted in `Papers/arxiv_2101_03576/README.md`.

## Source & Attribution

- **Title**: *On $3-2-1$ values of finite multiple harmonic $q$-series at roots of unity*
- **Author(s)**: Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso
- **Copyright**: Copyright © 2021 Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03576 (`arXiv:2101.03576v1`); arXiv math.NT (2021, staged preprint dated `2021-01-10`; no separate version metadata file is present in the source archive)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2101_03576.lean`, `Papers/arxiv_2101_03576/*.lean`, and supporting `PaperLib/NumberTheory/MultipleZeta/` leaves) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved theorems, lemmas, corollaries, and witnesses are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external or paper-specific axioms:

- **Proved results**: All finite identities, homogeneous formulas `(1)`–`(3)`, HPT $q$-binomial duality (`Theorem A`), cyclotomic duality (`Theorem 3.1`), reversal identities (`Lemma 2.1`), the two main $3-2-1$ identities (`Theorem 1.1` and `Theorem 1.2`), existence and evaluations of the cyclotomic limits (`Corollary 1.1`), and all stated special cases of `Conjecture 1.1` (`t = 1`, `d_j = 0` for all `j`, and `t = 0`).
- **Open conjecture**: `Conjecture 1.1` (`Cyclic-sum`) is open in general and is formalized faithfully as `Prop` predicates (`Papers.arxiv_2101_03576.CyclicSumConjecturePartOne`, `Papers.arxiv_2101_03576.CyclicSumConjecturePartTwo`, `Papers.arxiv_2101_03576.CyclicSumConjecture`).

## Module Structure & Source Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1: $H_n(\mathbf{s}; \mathbf{t}; q)$, $H_n^\star(\mathbf{s}; \mathbf{t}; q)$, $z_n(\mathbf{s}; \zeta_n)$, $z_n^\star(\mathbf{s}; \zeta_n)$ | `PaperLib.NumberTheory.MultipleZeta.QHarmonicSum` | `MultipleZeta.qHarmonicSum`, `MultipleZeta.qHarmonicStarSum`, `MultipleZeta.cyclotomicQHarmonic`, `MultipleZeta.cyclotomicQHarmonicStar` |
| Section 1, Eq. `(1)` (`[BTT:20]`, `[Zh13]`) | `PaperLib.NumberTheory.MultipleZeta.QHarmonicSum` | `MultipleZeta.cyclotomicQHarmonic_replicate_one` |
| Section 1, Eq. `(2)` (`[BTT:20]`, `[HPT]`) | `PaperLib.NumberTheory.MultipleZeta.HomogeneousQHarmonic` | `MultipleZeta.cyclotomicQHarmonic_replicate_two` |
| Section 1, Eq. `(3)` (`[BTT:20]`, `[HPT]`) | `PaperLib.NumberTheory.MultipleZeta.CubicQHarmonic` | `MultipleZeta.cyclotomicQHarmonic_replicate_three` |
| Section 1: $\xi(\mathbf{s}) = \lim_{n \to \infty} z_n(\mathbf{s}; e^{2\pi i/n})$ & scaling limits (`n → ∞`) | `PaperLib.NumberTheory.MultipleZeta.QHarmonicLimit` | `MultipleZeta.cyclotomicQHarmonicLimit`, `MultipleZeta.tendsto_choose_add_mul_factorial_div_pow`, `MultipleZeta.tendsto_natCast_mul_one_sub_exp_root` |
| Section 1: convergence of $\xi(\mathbf{s})$ for $s_i \ge 2$ & $(\{1\}^a, 2, \{1\}^b)$ | `PaperLib.NumberTheory.MultipleZeta.CyclotomicMzvLimit`, `PaperLib.NumberTheory.MultipleZeta.SingleTwoLimit` | `MultipleZeta.tendsto_cyclotomicQHarmonic_of_two_le`, `MultipleZeta.tendsto_cyclotomicQHarmonic_replicate_one_two_replicate_one` |
| Section 2, Lemma 2.1 (``, Eq. `(5)` & star eq.) | `Papers.arxiv_2101_03576.Reflection` | `Papers.arxiv_2101_03576.qHarmonicSum_cyclotomic_reverse`, `Papers.arxiv_2101_03576.qHarmonicStarSum_cyclotomic_reverse`, `Papers.arxiv_2101_03576.cyclotomicQHarmonic_eq_neg_one_pow_qHarmonicSum_reverse`, `Papers.arxiv_2101_03576.cyclotomicQHarmonicStar_eq_neg_one_pow_qHarmonicStarSum_reverse` |
| Section 1 & 2, Theorem 1.1 (``) | `Papers.arxiv_2101_03576.Reflection` | `Papers.arxiv_2101_03576.cyclotomicQHarmonic_two_three_two_add_symm` |
| Section 3, Lemma 3.1 (``) | `PaperLib.NumberTheory.MultipleZeta.QBinomialDuality` | `MultipleZeta.qBinom_cyclotomic_sub_one_eq`, `MultipleZeta.qBinom_cyclotomic_sub_one` |
| Section 3, Theorem A (`[HPT]`, Thm 8.1) | `PaperLib.NumberTheory.MultipleZeta.QBinomialDuality`, `Papers.arxiv_2101_03576.Duality` | `MultipleZeta.hpt_qBinom_duality`, `Papers.arxiv_2101_03576.hpt_qBinom_duality_of_pow_ne_one` |
| Section 3, Theorem 3.1 (``, Eq. `(7)`) | `PaperLib.NumberTheory.MultipleZeta.QBinomialDuality` | `MultipleZeta.cyclotomicQHarmonic_eq_mixedMono` |
| Section 1 & 3, Theorem 1.2 (``) | `Papers.arxiv_2101_03576.Duality` | `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm`, `Papers.arxiv_2101_03576.cyclotomicQHarmonic_one_two_one_add_symm_of_pos` |
| Section 1, Corollary 1.1 (``) | `Papers.arxiv_2101_03576.CyclicLimits` | `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_one_two_one_add_symm`, `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_one_two_one_add_symm`, `Papers.arxiv_2101_03576.tendsto_cyclotomicQHarmonic_two_three_two_add_symm`, `Papers.arxiv_2101_03576.cyclotomicQHarmonicLimit_two_three_two_add_symm` |
| Section 1, Conjecture 1.1 (`Cyclic-sum`) | `Papers.arxiv_2101_03576.CyclicLimits` | `Papers.arxiv_2101_03576.cyclicInterleave`, `Papers.arxiv_2101_03576.CyclicSumConjecturePartOne`, `Papers.arxiv_2101_03576.CyclicSumConjecturePartTwo`, `Papers.arxiv_2101_03576.CyclicSumConjecture` |
| Section 1, Proved cases of Conjecture 1.1 (`t = 1`, `d_j = 0`, `t = 0`) | `Papers.arxiv_2101_03576.CyclicLimits` | `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_one`, `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_one`, `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_const_zero`, `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_const_zero`, `Papers.arxiv_2101_03576.cyclicSumConjecturePartOne_zero`, `Papers.arxiv_2101_03576.cyclicSumConjecturePartTwo_zero` |
