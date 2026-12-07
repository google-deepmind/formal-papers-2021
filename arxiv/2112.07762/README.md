# Proofs of Two Formulas of Vladeta Jovovic (`arXiv:2112.07762`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aritram Dhar's paper *"Proofs of Two Formulas of Vladeta Jovovic"* (`arXiv:2112.07762`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Proofs of Two Formulas of Vladeta Jovovic*
- **Author(s)**: Aritram Dhar
- **Copyright**: Copyright © 2021 Aritram Dhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07762 (`arXiv:2112.07762v2`); The Mathematics Student; 93; Nos. 1-2; January - June (2024); 24-29
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All definitions, identities, bijective proofs, generating-function transformations, and numerical examples from `arXiv:2112.07762` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formula 1 (Analytic & Bijective)**: For every integer $n \ge 1$, the number $a(n)$ of partitions of $n$ whose smallest part occurs at least twice satisfies
  $$a(n) = 2 p(n) - p(n + 1).$$
- **Formula 2 (Bijective)**: For every integer $n \ge 1$, $a(n)$ equals $p(2n, n)$, the number of partitions of $2n$ whose largest and smallest parts differ by $n$.
- **Generating Function for $G_m(q)$**: For every integer $m \ge 1$ and $\lvert q \rvert < 1$,
  $$G_m(q) = \sum_{n=1}^\infty a_m(n) q^n = \sum_{k=1}^\infty \frac{q^{mk}}{(q^k; q)_\infty}.$$

## Module Structure

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella module | [`Papers/arxiv_2112_07762.lean`](Papers/arxiv_2112_07762/) | Re-exports `Basic`, `Analytic`, and `Bijective` |
| Sections 1–2 & setup | [`Papers/arxiv_2112_07762/Basic.lean`](Papers/arxiv_2112_07762/Basic.lean) | `smallestPartAtLeastSet`, `aSeqM`, `aSet`, `aSeq`, `bSeqInt`, `bSeq`, `cSet`, `cSeq`, `dSet`, `dSeq`, `fixedDiffSet`, `pFixedDiff`, `fSet`, `restrictedGe`, `pGe`, `aSeq_add_cSeq`, `card_partition_add_dSeq`, `smallestPartAtLeastFiberEquiv`, `aSeqM_eq_sum`, `card_partition_five`, `card_partition_six`, `card_partition_seven`, `aSeq_six`, `bSeqInt_six`, `pFixedDiff_twelve_six` |
| Section 3 & $G_m(q)$ | [`Papers/arxiv_2112_07762/Analytic.lean`](Papers/arxiv_2112_07762/Analytic.lean) | `genFunGm`, `genFunA`, `genFunB`, `summable_pGe_mul_pow`, `tsum_pGe_mul_pow`, `tsum_card_partition_mul_pow`, `genFunGm_eq_tsum`, `genFunA_eq_tsum`, `genFunA_eq_qPochhammer_series`, `genFunA_eq_heine`, `genFunA_eq_cauchy_diff`, `genFunA_eq_closed_form`, `genFunA_eq_genFunB`, `formula1_analytic_int`, `formula1_analytic` |
| Sections 4–6 | [`Papers/arxiv_2112_07762/Bijective.lean`](Papers/arxiv_2112_07762/Bijective.lean) | `bijectionCD`, `cSeq_eq_dSeq`, `formula1_bijective_add`, `formula1_bijective_int`, `formula1_bijective`, `bijectionAF`, `formula2_bijective`, `jovovic_formulas`, `jovovic_formulas_nat` |
| Formalization notes | `## Formalization Notes` | `None.` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2112_07762'
```
