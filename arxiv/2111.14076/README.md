# Structural Theorems on the Distance Sets over Finite Fields (`arXiv:2111.14076`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Doowon Koh, Minh Quy Pham, and Thang Pham, *Structural theorems on the
distance sets over finite fields* (`arXiv:2111.14076`; *Forum Mathematicum*, 2023,
DOI `10.1515/forum-2022-0140`), from the compiled source `main.tex`.

## Source & Attribution

- **Title**: *Structural theorems on the distance sets over finite fields*
- **Author(s)**: Doowon Koh, Minh Quy Pham, Thang Pham
- **Copyright**: Copyright © 2021 Doowon Koh, Minh Quy Pham, Thang Pham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14076 (`arXiv:2111.14076v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete, `sorry`-free formalization of every compiled definition, lemma, proposition,
  theorem, and corollary in Sections 1–6 of `main.tex` over finite
  fields `F` of odd characteristic (`ringChar F ≠ 2`, or `Fintype.card F % 4 = 3` in the cases that
  already imply odd characteristic). Commented-out passages and draft text appearing after
  `\end{document}` in `main.tex` are excluded as non-compiled material.
- **Concrete Verification**: Every module includes explicit finite-field witnesses over `ZMod 3`,
  `ZMod 5`, and `GaloisField 3 2` confirming non-vacuity and sharpness (including isotropic
  subspaces attaining equality in the main square-distance-set bounds).

## Section-to-Module Mapping

| Paper section / labels | Lean module | Main declarations (`Papers.arxiv_2111_14076.FiniteFieldDistance.*`) |
| :--- | :--- | :--- |
| Sec. 1 (Defs: $\Delta$, $\Delta_x$, $\mathcal{SQ}$, $\mathcal{ZR}$, square distance sets), Sec. 2 (DFT, Plancherel, ``, ``, `\eqref{ComSqu}`, ``) | [`FourierPrelims.lean`](Papers/arxiv_2111_14076/FourierPrelims.lean) | `sqNorm`, `sqDist`, `distSet`, `pinnedDistSet`, `sqDistCount`, `zeroDistCount`, `IsSquareDistSet`, `normFourier`, `normFourier_inversion`, `plancherel_normFourier`, `quadGaussSum_traceAddChar_one`, `quadGaussSum_one_pow`, `sum_addChar_mul_sq_add_mul`, `pair_mvPolynomial_sub_zero_count_eq_fourier` |
| Sec. 2–3 (`\eqref{conDe}`, ``, `\eqref{FFC}`, `\eqref{MainForm}`, `\eqref{A+F}`, `\eqref{triv}`, `\eqref{S0Fourier}`, `\eqref{Omezero}`, `\eqref{defA0}`) | [`ConeAndSphereFourier.lean`](Papers/arxiv_2111_14076/ConeAndSphereFourier.lean) | `coneNorm`, `coneSet`, `zeroSphere`, `liftCylinder`, `normFourier_setIndicator_coneSet`, `normFourier_setIndicator_zeroSphere`, `omegaPos`, `omegaNeg`, `omegaZero`, `sq_card_mul_le_omegaZero`, `omegaZero_eq_odd`, `omegaZero_le_min_odd`, `sqDistCount_add_half_zeroDistCount_eq_cone`, `sqDistCount_add_half_zeroDistCount_eq_sum`, `half_zeroDistCount_eq_sum` |
| Sec. 3 (``, ``, ``, ``) | [`ExactFormulas.lean`](Papers/arxiv_2111_14076/ExactFormulas.lean) | `sqDistCount_add_half_zeroDistCount_odd_cases`, `sqDistCount_add_half_zeroDistCount_even`, `sqDistCount_add_half_zeroDistCount_even_two_mod_four`, `sqDistCount_add_half_zeroDistCount_even_cases`, `half_zeroDistCount_odd_cases`, `half_zeroDistCount_even_cases` |
| Sec. 1 & 4 (``, ``) | [`SquarePlusZeroBounds.lean`](Papers/arxiv_2111_14076/SquarePlusZeroBounds.lean) | `sqDistCount_add_zeroDistCount_le_of_three_three`, `sqDistCount_add_zeroDistCount_le_of_odd_one_or_one`, `sqDistCount_add_zeroDistCount_le_of_two_three`, `sqDistCount_add_zeroDistCount_le_of_even_zero_or_one`, `sqDistCount_add_zeroDistCount_le`, `card_le_of_isSquareDistSet_three_three`, `card_le_of_isSquareDistSet_odd_one_or_one`, `card_le_of_isSquareDistSet_two_three`, `card_le_of_isSquareDistSet_even_zero_or_one`, `card_le_of_isSquareDistSet` |
| Sec. 1, 5 & 6 (``, ``, ``) | [`SquareDistBounds.lean`](Papers/arxiv_2111_14076/SquareDistBounds.lean) | `sqDistCount_le_of_three_three_ge`, `sqDistCount_le_of_three_three_le`, `sqDistCount_le_of_odd_one_or_one`, `sqDistCount_odd_bounds`, `sqDistCount_le_of_even`, `sqDistCount_le_of_two_three`, `sqDistCount_le_of_even_zero_or_one_ge`, `sqDistCount_le_of_even_zero_or_one_le`, `sqDistCount_even_bounds` |
| Umbrella export | [`../arxiv-2111.14076.lean`](Papers/arxiv_2111_14076/) | Re-exports all five modules |

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, and corollaries in
`main.tex` (Sections 1–6, strictly before `\end{document}`) hold
as stated under the paper's standing assumptions (finite fields $\mathbb{F}_q$ of odd
characteristic). Commented-out passages and uncompiled draft text after `\end{document}` are
excluded from the compiled source.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2111_14076'
lake exe module-system PaperLib Papers
```
