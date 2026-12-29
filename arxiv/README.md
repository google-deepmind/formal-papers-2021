# Formalization of *Fruit Diophantine Equation* (`arXiv:2108.02640v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Dipramit Majumdar and B. Sury, *Fruit Diophantine Equation*, [arXiv:2108.02640v2](https://arxiv.org/abs/2108.02640v2).

## Source & Attribution

- **Title**: *Fruit Diophantine Equation*
- **Author(s)**: Dipramit Majumdar, B. Sury
- **Formalization author**: zyz758
- **Source**: https://arxiv.org/abs/2108.02640v2 (`arXiv:2108.02640v2`; v1 submitted 2021-08-05, v2 submitted 2021-08-07)
- **Copyright**: Copyright © 2021 Dipramit Majumdar and B. Sury
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are a modified, adapted work generated with AI assistance from the source preprint. Mathematical definitions, lemmas, and theorem proofs were translated into Lean 4. No endorsement by or affiliation with the original authors is implied.
- A later journal version appeared in *The Mathematical Gazette* 107(569) (2023), 302–306. This package formalizes only the arXiv v2 version.

## Mathematical Scope

The package formalizes both results in the paper:

1. **Theorem 1.1**: the Diophantine equation $y^2 - xyz + z^2 = x^3 - 5$ has no solution in integers.
2. **Theorem 1.2**: for every integer $k$, the elliptic curve with Weierstrass equation $Y^2 - kXY = X^3 - (k^2 + 5)$ has no integral point.

The proof follows the elementary argument in the paper: parity reductions for $x$, congruences modulo 4, 8, 3 and 9, and quadratic reciprocity for primes congruent to 5 or 7 modulo 12. The helper declarations are `private`; the public results are the two theorems below. The paper's final remarks mention small-$k$ LMFDB computations and examples; these are illustrative, not part of the proof, and are not formalized.

## Theorem-to-Lean correspondence

| Paper result | Lean declaration | Source file |
| --- | --- | --- |
| Theorem 1.1 | `Papers.arxiv_2108_02640.theorem_1_1` | [Main.lean](Papers/arxiv_2108_02640/Main.lean) |
| Theorem 1.2 | `Papers.arxiv_2108_02640.theorem_1_2` | [Main.lean](Papers/arxiv_2108_02640/Main.lean) |

## Build

The package pins Lean `v4.37.0` and PaperLib `v4.37.0`. From this directory:

```bash
lake exe cache get
lake build
```

## Formalization Notes

- All declarations are proved without `sorry` and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
- The theorem statements agree with arXiv:2108.02640v2; no mathematical hypotheses were changed, and no additional assumptions are used.
- Theorem 1.2 is obtained from Theorem 1.1 by substituting a purported integral point into Theorem 1.1 with the third variable equal to $k$.
