# Shared Values of Meromorphic Functions on a Compact Riemann Surface (`arXiv:2103.07917v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhiguo Ding and Michael E. Zieve, *Shared values of meromorphic functions on a compact Riemann surface* (`arXiv:2103.07917v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Shared values of meromorphic functions on a compact Riemann surface*
- **Author(s)**: Zhiguo Ding, Michael E. Zieve
- **Copyright**: Copyright © 2021 Zhiguo Ding, Michael E. Zieve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07917 (`arXiv:2103.07917v1`); DOI: https://doi.org/10.1080/17476933.2021.1882439; Complex Variables and Elliptic Equations, 67 (2022), 1524-1528
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: All mathematical definitions, lemmas, theorems, corollaries, and the Ballico-inequality obstruction in `main.tex` (`arXiv:2103.07917v1`, Sections 1–3) are formalized in `namespace Papers.arxiv_2103_07917`. Section 4 is a literature survey containing no new proofs.
- **Canonical carriers**: Meromorphic functions (`TauCeti.RiemannSurface.MeromorphicFunction X`), finite holomorphic maps (`TauCeti.RiemannSurface.FiniteHolomorphicMap`), analytic degree (`TauCeti.RiemannSurface.degree`), ramification degree (`TauCeti.RiemannSurface.ramificationDegree`), surface genus (`TauCeti.surfaceGenus X`), and the Möbius action of `PSL(2, ℂ)` on the Riemann sphere `OnePoint ℂ`.

## Formalization Notes

None.

## Module Map & Results

| Paper item (`main.tex`) | Lean module | Main declaration(s) |
| :--- | :--- | :--- |
| Definition of `S` (line 107) | `MoebiusZeroBound` | `Papers.arxiv_2103_07917.sharedValues` |
| Lemma 2.1 (lines 137–146) | `PoleDegree` | `Papers.arxiv_2103_07917.degree_eq_finsum_poleOrder`, `Papers.arxiv_2103_07917.degree_sub_le` |
| Möbius normalization & zeros of `p - q` (lines 149–175) | `MoebiusZeroBound` | `Papers.arxiv_2103_07917.exists_psl_infty_notMem_image`, `Papers.arxiv_2103_07917.pslSmulMero`, `Papers.arxiv_2103_07917.degree_pslSmulMero`, `Papers.arxiv_2103_07917.ncard_eq_zero_le_degree`, `Papers.arxiv_2103_07917.ncard_preimage_le_degree_sub` |
| Riemann–Hurwitz genus form & (2.2)/(2.3) (lines 150–165) | `RiemannHurwitzGenus`, `SharedValues` | `Papers.arxiv_2103_07917.two_mul_surfaceGenus_sub_two_eq`, `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le`, `Papers.arxiv_2103_07917.ncard_sub_two_mul_degree_sub_ncard_preimage_le_mero` |
| (2.4), (2.5), (2.6), finiteness of `S` (lines 167–184) | `SharedValues` | `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_sub_ncard_preimage_le`, `Papers.arxiv_2103_07917.ncard_preimage_le_degree_add`, `Papers.arxiv_2103_07917.ncard_sub_two_mul_max_degree_le_of_finite_subset`, `Papers.arxiv_2103_07917.ncard_le_two_add_div_of_finite_subset`, `Papers.arxiv_2103_07917.sharedValues_finite` |
| Theorem 1.2, (1.3) (lines 113–118) | `SharedValues` | `Papers.arxiv_2103_07917.sharedValues_ncard_sub_two_mul_max_degree_le` |
| Corollary 1.4, (1.5) (lines 122–127) | `SharedValues` | `Papers.arxiv_2103_07917.sharedValues_ncard_sub_four_mul_max_degree_le` |
| Section 3 Ballico obstruction, (3.1) (lines 203–215) | `SharedValues` | `Papers.arxiv_2103_07917.no_upper_bound_from_ballico_inequalities` |
| Non-vacuity & sharpness witnesses on `OnePoint ℂ` | `SharedValues` | `Papers.arxiv_2103_07917.exists_sharedValues_witness_equal_degree`, `Papers.arxiv_2103_07917.exists_sharedValues_witness_distinct_degrees` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2103_07917
```
