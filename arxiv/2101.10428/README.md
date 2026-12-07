# A Linear Division-Based Recursion with Number Theoretic Applications (`arXiv:2101.10428v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan L. Merzel's preprint *A Linear Division-Based Recursion with Number
Theoretic Applications* (`arXiv:2101.10428v1`).

## Scope

Every formalizable definition, remark, lemma, application, claim, and proposition in the compiled
manuscript (`main.tex`, `arXiv:2101.10428v1`) is formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no external axiomatized pillars or unproven conjecture hypotheses.

## Modules

- `Papers.arxiv_2101_10428.DivisionRecursion` (`Papers/arxiv-2101.10428/DivisionRecursion.lean`):
  - Section 1 Remark: `Papers.arxiv_2101_10428.summable_pnat_mul_of_bdd`,
    `Papers.arxiv_2101_10428.tendsto_tsum_pnat_mul_of_tendsto_of_bdd` (dominated limit swap for
    absolutely convergent complex series).
  - Section 2 Lemma: `Papers.arxiv_2101_10428.linearDivisionRecursion_expand`,
    `Papers.arxiv_2101_10428.tendsto_div_self_of_linearDivisionRecursion`,
    `Papers.arxiv_2101_10428.tendsto_div_self_of_linearDivisionRecursion_real` (asymptotic limit
    $D \alpha / (m - \beta)$ for $G(N) = \alpha F(\lfloor N / m \rfloor) + \beta G(\lfloor N / m
    \rfloor)$ with $m > 1$ and $|\beta| < m$).
- `Papers.arxiv_2101_10428.NaturalDensityAndOddDivisibility`
  (`Papers/arxiv-2101.10428/NaturalDensityAndOddDivisibility.lean`):
  - Natural density on `Set ℕ`: `Papers.arxiv_2101_10428.HasNaturalDensity` (abbreviating the
    canonical `PaperLib` predicate `ProbabilityTheory.HasAsymptoticDensity`) with uniqueness,
    boundedness, and `{1, ..., N}` counting-limit bridges.
  - Section 2 Application 1: `Papers.arxiv_2101_10428.IsOddlyDivisible`,
    `Papers.arxiv_2101_10428.IsEvenlyDivisible`, `Papers.arxiv_2101_10428.oddlyDivisibleCount`,
    `Papers.arxiv_2101_10428.oddlyDivisibleCount_rec`,
    `Papers.arxiv_2101_10428.hasNaturalDensity_isOddlyDivisible` (natural density $1 / (m + 1)$),
    and `Papers.arxiv_2101_10428.hasNaturalDensity_isEvenlyDivisible` (natural density
    $m / (m + 1)$).
- `Papers.arxiv_2101_10428.SquarefreeMultipleDensity`
  (`Papers/arxiv-2101.10428/SquarefreeMultipleDensity.lean`):
  - Section 2 Application 2: `Papers.arxiv_2101_10428.hasNaturalDensity_squarefree`
    (unconditional $6/\pi^2$ density of squarefree positive integers),
    `Papers.arxiv_2101_10428.squarefreeMultipleCount_div_eq_add`,
    `Papers.arxiv_2101_10428.hasNaturalDensity_squarefree_mul_prime`,
    `Papers.arxiv_2101_10428.hasNaturalDensity_squarefree_dvd_primes`, and
    `Papers.arxiv_2101_10428.hasNaturalDensity_squarefree_dvd_coprime` (general coprime $(a, b)$
    squarefree density formula of Ron Brown).
- `Papers.arxiv_2101_10428.TotientMultipleSums`
  (`Papers/arxiv-2101.10428/TotientMultipleSums.lean`):
  - Section 3 Erdős–Shapiro theorem: `Papers.arxiv_2101_10428.tendsto_sum_totient_div_self`,
    `Papers.arxiv_2101_10428.tendsto_totientDivSum_one`.
  - Section 3 Claim and Proposition: `Papers.arxiv_2101_10428.totientDivSum`,
    `Papers.arxiv_2101_10428.totientDivSum_prime_pow_mul`,
    `Papers.arxiv_2101_10428.tendsto_totientDivSum_mul_prime_pow`,
    `Papers.arxiv_2101_10428.tendsto_totientDivSum_div`.
  - Numerical test cases: `Papers.arxiv_2101_10428.prop_limit_five`,
    `Papers.arxiv_2101_10428.prop_limit_200`, `Papers.arxiv_2101_10428.prop_limit_12348`.
- `Papers.arxiv_2101_10428` (`Papers/arxiv-2101.10428.lean`): umbrella re-export.

## Formalization Notes

Minor typographical and intermediate-display discrepancies in the compiled manuscript
`arXiv:2101.10428v1` (`main.tex`) are handled without affecting any
stated theorem:

1. **Section 2 Lemma proof, finite expansion display `(*)` (`main.tex`
   lines 152–158, `arXiv:2101.10428v1`)**:
   - The printed remainder term writes $\frac{\alpha \beta^{j-1}}{m^j} \frac{G(\lfloor N / m^j
     \rfloor)}{N / m^j}$ instead of $\frac{\beta^j}{m^j} \frac{G(\lfloor N / m^j \rfloor)}{N / m^j}$.
     Because $G(0) = 0$, the remainder vanishes once $m^j > N$, so the Section 2 Lemma and the
     subsequent infinite-series identity remain valid.
   - Counterexample under all standing hypotheses:
     `Papers.arxiv_2101_10428.section2_proof_display_counterexample` ($m = 2$, $\alpha = 2$,
     $\beta = 1$, $D = 1$, $F(N) = N$, $j = 1$, $N = 4$).
   - Repaired finite expansion: `Papers.arxiv_2101_10428.linearDivisionRecursion_expand`.

2. **Section 3 Claim proof, intermediate prime-power decomposition
   (`main.tex` lines 301–304, `arXiv:2101.10428v1`)**:
   - When splitting $\sum_{p^j t \mid n \le N} \frac{\varphi(n)}{n}$ over $A_1 = \{i \in A : p \mid
     i\}$ and $A_2 = \{i \in A : p \nmid i\}$, the intermediate lines place the factor $\frac{p-1}{p}$
     on $A_1$ and $1$ on $A_2$, reversing the actual weights ($1$ on $A_1$ and $\frac{p-1}{p}$ on
     $A_2$); lines 305–306 then recover the correct combination $\frac{p-1}{p} \sum_{t \mid i \le
     \lfloor N / p^j \rfloor} \frac{\varphi(i)}{i} + \frac{1}{p} \sum_{pt \mid i \le \lfloor N / p^j
     \rfloor} \frac{\varphi(i)}{i}$.
   - Counterexample under all standing hypotheses:
     `Papers.arxiv_2101_10428.section3_proof_weight_swap_counterexample` ($p = 2$, $j = 1$,
     $t = 1$, $N = 4$).
   - Repaired exact decomposition: `Papers.arxiv_2101_10428.totientDivSum_prime_pow_mul`.

3. **Minor notational/typesetting slips**:
   - Prose cross-references refer to the Section 1 Remark as "Lemma 1" (`main.tex` line 166), the
     Section 2 Lemma as "Lemma 2" (line 219), and a cited result from Ron Brown's private
     communication as `[?] Lemma 3` (line 210).
   - Application 2 (line 206) prints $\prod_{i=1}^k \frac{1}{p_k + 1}$ with subscript $p_k$ where
     $p_i$ is intended.
   - Section 3's third numerical test case (lines 253–254) specifies $N = 10000000$ in the header and
     reports `.00002153` ($0.0000215317\dots$), while omitting one zero (`1000000`) in the displayed
     fraction; the Claim statement (line 260) writes $k$ where the exponent in line 264 is $j$ (and
     similarly $p^k$ in line 293); and lines 298–304 mix the summation index $n \in A_1, A_2$ with
     summand variable $i$.

## Source & Attribution

- **Title**: *A Linear Division-Based Recursion with Number Theoretic Applications*
- **Author**: Jonathan L. Merzel
- **Source**: `arXiv:2101.10428v1` (2021-01-25), <https://arxiv.org/abs/2101.10428>
- **Copyright**: Copyright © 2021 Jonathan L. Merzel (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of warranties**: The original preprint is licensed under CC BY 4.0 without warranties
  (see Section 5 of the CC BY 4.0 legal code).
- **Modification / adaptation notice**: The Lean 4 modules in `Papers/arxiv-2101.10428/` and
  `Papers/arxiv-2101.10428.lean`, together with this `README.md`, are an AI-generated formalization
  adapted from the source preprint.
- **Non-endorsement**: No endorsement by the original author is implied.
