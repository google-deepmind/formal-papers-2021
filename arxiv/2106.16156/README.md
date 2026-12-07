# A Semi-Finite Proof of Jacobi's Triple Product Identity (`arXiv:2106.16156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun-Ming Zhu, *A semi-finite proof of Jacobi's triple product identity*
(`arXiv:2106.16156v1`, *The American Mathematical Monthly*, 2015), proved in full under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A semi-finite proof of Jacobi's triple product identity*
- **Author(s)**: Jun-Ming Zhu
- **Copyright**: Copyright © 2021 Jun-Ming Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.16156 (`arXiv:2106.16156v1`); The American Mathematical Monthly 2015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Infrastructure

All definitions, intermediate identities, uniform convergence estimates, and the main triple product
theorem are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
following Zhu's semi-finite argument using only Euler's first $q$-exponential identity (1.2)
(plus direct verification at $q = 0$; Euler's second $q$-exponential identity from Section 1 is
also recalled for completeness). All $q$-Pochhammer symbols and Euler's $q$-exponential
identities reuse canonical upstream declarations:

- `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`)
- `QCalculus.complexQPochhammer` and `QCalculus.qPochhammer_mul_inv_pow_eq` (`PaperLib.Analysis.QCalculus.QBinomial`)
- `QCalculus.hasSum_euler_qPochhammerInf`, `QCalculus.summable_norm_euler_qPochhammerInf`, and `QCalculus.hasSum_inv_qPochhammer_mul_pow` (`PaperLib.Analysis.QCalculus.QGauss`)

## Main Declarations

| Source Label (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_16156.*`) | Description |
|:--- |:--- |:--- |
| §1 (unnumbered definitions) | `tprod_one_sub_mul_pow_eq_qPochhammerInf`, `complexQPochhammer_intCast_eq_div` | Infinite-product and integer-order $q$-Pochhammer characterizations |
| Theorem 1.1, eq. (1.1) | `summable_jacobi_triple_product`, `jacobi_triple_product`, `hasSum_jacobi_triple_product` | Jacobi's triple product identity for $\lVert q \rVert < 1$, $z \ne 0$ |
| §1, eq. (1.2) | `summable_euler_pos`, `hasSum_euler_pos`, `tsum_euler_pos` | Euler's first $q$-exponential identity |
| §1 (unnumbered display) | `hasSum_euler_neg`, `tsum_euler_neg` | Euler's second $q$-exponential identity |
| §2, eq. (2.1) | `semiFinite_tsum_shift`, `semiFinite_tsum_factor`, `semiFinite_identity`, `summable_semiFinite`, `hasSum_semiFinite_identity` | Zhu's semi-finite identity for $0 < \lVert q \rVert < 1$, $z \ne 0$, $m \in \mathbb{N}$ |
| §2 (unnumbered branch split) | `inv_complexQPochhammer_qPow_succ_neg_of_le`, `qPochhammer_qPow_succ_sub_eq_zero_of_lt`, `inv_complexQPochhammer_qPow_succ_neg_of_lt`, `semiFinite_split` | Negative-index vanishing/inversion and bilateral branch decomposition |
| §2 ($m \to \infty$) | `tendstoUniformlyOn_semiFinite_pos`, `tendstoUniformlyOn_semiFinite_neg`, `tendstoUniformlyOn_semiFinite_lhs`, `tendstoUniformlyOn_semiFinite_rhs` | Uniform convergence on compact subsets of $\mathbb{C} \setminus \{0\}$ |
| — | `semiFinite_identity_witness`, `jacobi_triple_product_witness` | Non-vacuity and nonvanishing witnesses |

## Module Map

| File | Contents | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_16156.lean` | Public umbrella module | Entire paper |
| `Papers/arxiv_2106_16156/SemiFinite.lean` | Integer-order $q$-Pochhammer lemmas, Euler's $q$-exponentials, semi-finite identity, and branch decomposition | §1 (definitions, (1.2), second $q$-exponential); §2 ((2.1), branch decomposition) |
| `Papers/arxiv_2106_16156/JacobiTripleProduct.lean` | Uniform bounds & convergence on compact subsets of $\mathbb{C} \setminus \{0\}$, $q = 0$ case, Jacobi's triple product identity, and non-vacuity witnesses | Theorem 1.1, eq. (1.1); §2 ($m \to \infty$ limit) |

## Formalization Notes

None.
