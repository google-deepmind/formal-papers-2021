# A New Method for Constructing Linear Codes with Small Hulls (`arXiv:2103.10874v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liqin Qian, Xiwang Cao, Wei Lu, and Patrick Solé, *"A new method for constructing linear codes with small hulls"*, `arXiv:2103.10874v1` (2021).

## Formalization Notes

The notes below record two statement discrepancies in the compiled LaTeX source of Liqin Qian, Xiwang Cao, Wei Lu, and Patrick Solé, *"A new method for constructing linear codes with small hulls"*, `arXiv:2103.10874v1` (`新建文件夹/qianhullcodes.tex`), together with compiling counterexamples and repaired formalizations.

### 1. Section 5.2, Theorem 5.3: Missing Oddness Hypothesis on `r`

- **Source statement (`arXiv:2103.10874v1`, Section 5.2, Theorem 5.3)**: Let $r$ be a prime, $m \ge 1$ an integer, $N > 1$ a divisor of $r^m - 1$, $q = p^s$ an odd prime power with $p \ne r$, $4 \mid (q - 1)$, $N \mid (q - 1)$, and $(r^m - 1)/N$ odd. Then $C_{(\phi, v)}$ with $v = \beta^{(q-1)/4}$ is a $[2r^m, r^m]$ linear code over $\mathbb{F}_q$ with a one-dimensional Euclidean hull.
- **Note**: The hypothesis that $r$ is odd is omitted. When $r = 2$, the field $\mathbb{F}_{2^m}$ has characteristic $2$, so $-1 = 1$ in $\mathbb{F}_{2^m}^*$ and $\phi(-1) = \phi(1) = 1$ rather than $(-1)^{(r^m - 1)/N} = -1$. Consequently, the eigenvalues of $P P^T$ follow the $\phi(-1) = 1$ formula of Equation (10) rather than the $\phi(-1) = -1$ formula of Equation (9), and the Euclidean hull need not have dimension $1$.
- **Counterexample (`Papers.arxiv_2103_10874.theorem_5_3_counterexample` in [`OneDimHull.lean`](Papers/arxiv_2103_10874/OneDimHull.lean))**: Taking $r = 2$, $m = 3$, $N = 7$, $p = q = 29$, $E = \mathrm{GF}(8)$, $F = \mathbb{Z}/29\mathbb{Z}$, $\beta = 3 \in (\mathbb{Z}/29\mathbb{Z})^*$, and $\alpha \in \mathrm{GF}(8)^*$ a root of $X^3 + X + 1$, every stated hypothesis holds ($2^3 - 1 = 7$ is odd, $N = 7$ divides both $2^3 - 1$ and $29 - 1$, $(2^3 - 1)/7 = 1$ is odd, and $4 \mid 28$), yet $\dim_{\mathbb{F}_{29}} \mathrm{Hull}(C_{(\phi, v)}) = 2 \ne 1$.
- **Amended theorem (`Papers.arxiv_2103_10874.isOneDimHull_of_odd_div` in [`OneDimHull.lean`](Papers/arxiv_2103_10874/OneDimHull.lean))**: Adding the hypothesis `Odd r` restores $\phi(-1) = (-1)^{(r^m - 1)/N} = -1$ and establishes `IsOneDimHull` unconditionally.

### 2. Section 4, Example 4.7: Dependence on the Choice of Primitive Element in $\mathbb{F}_{25}^*$

- **Source statement (`arXiv:2103.10874v1`, Section 4, Example 4.7)**: For $r = 2, m = 2, N = 3, p = 5, q = 25$, and $v = \beta^2$ where $\beta$ is a primitive element of $\mathbb{F}_{25}^*$, the Construction B code $C_{(\phi, v)}$ is an $[8, 4, 4]_{25}$ Almost MDS LCD code.
- **Note**: Whether $C_{(\phi, \beta^2)}$ is LCD depends on which of the $\varphi(24) = 8$ primitive elements $\beta \in \mathbb{F}_{25}^*$ is chosen. Specifically, $C_{(\phi, \beta^2)}$ is LCD if and only if $\beta^4 - 2\beta^2 - 1 = 0$:
  - The four primitive roots of the quartic factor $X^4 - 2X^2 - 1 = (X^2 + 4X + 2)(X^2 + X + 2) \in \mathbb{F}_5[X]$ (two roots of the Conway polynomial $X^2 + 4X + 2$ and two roots of $X^2 + X + 2$) satisfy $\beta^4 - 2\beta^2 - 1 = 0$, yielding an $[8, 4, 4]_{25}$ Almost MDS LCD code.
  - The four primitive roots of the quartic factor $X^4 + 2X^2 - 1 = (X^2 + 2X + 3)(X^2 + 3X + 3) \in \mathbb{F}_5[X]$ (two roots of $X^2 + 2X + 3$ and two roots of $X^2 + 3X + 3$) satisfy $\beta^4 + 2\beta^2 - 1 = 0$ (hence $\beta^4 - 2\beta^2 - 1 = \beta^2 \ne 0$), yielding an $[8, 4, 4]_{25}$ Almost MDS code whose Euclidean hull has dimension $1$ (`IsOneDimHull`) rather than $0$.
- **Counterexample & sharp characterization (`Papers.arxiv_2103_10874.example_4_7_counterexample`, `example_4_7_almostMDS`, `example_4_7_of_conway` in [`LCDExampleB.lean`](Papers/arxiv_2103_10874/LCDExampleB.lean))**: `example_4_7_almostMDS` proves that for every primitive root $\beta \in \mathrm{GF}(25)^*$, the code $C_{(\phi, \beta^2)}$ has parameters $[8, 4, 4]_{25}$ and is Almost MDS, with $C_{(\phi, \beta^2)}.\mathrm{IsLCD} \iff \beta^4 - 2\beta^2 - 1 = 0$. `example_4_7_of_conway` proves the LCD conclusion whenever $\beta^2 + 4\beta + 2 = 0$, while `example_4_7_counterexample` constructs an explicit primitive root $\beta \in \mathrm{GF}(25)^*$ with $\beta^2 + 2\beta + 3 = 0$ for which $C_{(\phi, \beta^2)}$ is not LCD and satisfies `IsOneDimHull`.

## Source & Attribution

- **Title**: *A new method for constructing linear codes with small hulls*
- **Author(s)**: Liqin Qian, Xiwang Cao, Wei Lu, Patrick Sole
- **Copyright**: Copyright © 2021 Liqin Qian, Xiwang Cao, Wei Lu, Patrick Sole (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10874 (`arXiv:2103.10874v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every definition, construction, lemma, proposition, theorem, corollary, and concrete example across Sections 1–6 of `arXiv:2103.10874v1` (`新建文件夹/qianhullcodes.tex`) is formalized, including the open conjecture in Section 6 (Conjecture 6.3) stated as explicit `Prop` predicates (`MinDistConjecturePart1`, `MinDistConjecturePart2`, `MinDistConjecture`) and proved in the concrete base case `(q_1, q_2) = (3, 5)`.
- **Statement clarifications**: Two source claims requiring minor clarification (the missing oddness hypothesis `Odd r` in Theorem 5.3 and the primitive-element polynomial dependence in Example 4.7) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2103_10874.lean`: Root umbrella importing `PaperLib.InformationTheory.Coding.SmallHull` and all `Papers.arxiv_2103_10874.*` modules.
- [`PaperLib/InformationTheory/Coding/SmallHull.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/SmallHull.lean): Reusable Euclidean hull (`Submodule.hull`), one-dimensional hull (`Submodule.IsOneDimHull`), Almost MDS (`Submodule.IsAlmostMDS`), systematic `[I | P]` Gram/hull criteria, and quinary witnesses.
- [`Papers/arxiv_2103_10874/CharacterSums.lean`](Papers/arxiv_2103_10874/CharacterSums.lean): Section 2 finite-field multiplicative/additive character orthogonality and Gauss sum lemmas (`sum_units_mulHom_*`, `sum_addChar_*`, `gaussPairSum_*`).
- [`Papers/arxiv_2103_10874/CodeConstruction.lean`](Papers/arxiv_2103_10874/CodeConstruction.lean): Section 3 multiplicative character `mulHomOfPrimRoots`, trace additive character `traceAddChar`, systematic generator matrices `codeMatrix` and `systematicCode`, and eigenvalues/characteristic polynomial of $P P^T$ (`charpoly_codeMatrix_mul_transpose`).
- [`Papers/arxiv_2103_10874/LCDConstructions.lean`](Papers/arxiv_2103_10874/LCDConstructions.lean): Section 4 Constructions A and B of LCD codes (`lcd_constructionA_of_dvd_prime_pow_sub`, `lcd_constructionA_of_card_sq`, `lcd_constructionA_of_dvd_prime_pow_add`, `lcd_constructionA_of_not_dvd_pow_sub*`, `exists_eval_constructionBPoly_ne_neg_one`, `exists_lcd_constructionB`).
- [`Papers/arxiv_2103_10874/LCDExamples.lean`](Papers/arxiv_2103_10874/LCDExamples.lean): Section 4 concrete Construction A examples: quaternary `[14, 7, 5]_4` LCD code (`example_4_2`) and quinary `[6, 3, 3]_5` Almost MDS LCD code (`example_4_3`).
- [`Papers/arxiv_2103_10874/LCDExampleB.lean`](Papers/arxiv_2103_10874/LCDExampleB.lean): Section 4 concrete Construction B example over $\mathbb{F}_{25}$ (`example_4_7`, `example_4_7_of_conway`, `example_4_7_almostMDS`), together with counterexample `example_4_7_counterexample` for non-Conway primitive elements.
- [`Papers/arxiv_2103_10874/OneDimHull.lean`](Papers/arxiv_2103_10874/OneDimHull.lean): Section 5 constructions of systematic codes with one-dimensional Euclidean hull (`isOneDimHull_charTwo`, repaired `isOneDimHull_of_odd_div` with `r = 2` counterexample `theorem_5_3_counterexample`, `isOneDimHull_of_even_div`, `isOneDimHull_of_even_div_of_map_card_ne_one`), hull generator characterization (`hull_eq_span_hullGenerator`), and invertible-block minimum distance helpers.
- [`Papers/arxiv_2103_10874/OneDimHullExampleGF4.lean`](Papers/arxiv_2103_10874/OneDimHullExampleGF4.lean): Section 5.1, Example 5.2 quaternary `[26, 13, 8]_4` one-dimensional hull code and `[26, 1, 26]_4` hull (`example_5_2`).
- [`Papers/arxiv_2103_10874/OneDimHullExampleGF49.lean`](Papers/arxiv_2103_10874/OneDimHullExampleGF49.lean): Section 5.2, Example 5.4 `[18, 9, 8]_{49}` one-dimensional hull code and `[18, 1, 18]_{49}` hull (`example_5_4`).
- [`Papers/arxiv_2103_10874/OneDimHullExamples.lean`](Papers/arxiv_2103_10874/OneDimHullExamples.lean): Section 5.2, Examples 5.5 and 5.8 `[14, 7, 7]_{25}` Almost MDS (`example_5_5`) and `[14, 7, 6]_{25}` (`example_5_8`) one-dimensional hull codes with `[14, 1, 14]_{25}` hulls.
- [`Papers/arxiv_2103_10874/MinimumDistance.lean`](Papers/arxiv_2103_10874/MinimumDistance.lean): Section 6 square-ordered cyclic matrix diagonalization (`codeMatrix_mul_diagBasisMatrix_eq_smul_diagonal`), minimum Hamming distance lower bounds (`hammingMinDist_ge_succ_of_linearIndependent*`), Remark 6.2 (`two_le_hammingMinDist_systematicCode`, `three_le_hammingMinDist_systematicCode`), and Conjecture 6.3 (`MinDistConjecturePart1`, `MinDistConjecturePart2`, `MinDistConjecture`, plus concrete verification `minDistConjecturePart1_zmod3_zmod5`).
