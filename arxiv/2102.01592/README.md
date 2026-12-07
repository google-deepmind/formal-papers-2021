# Solution of the Kac--Bernstein functional equation on Abelian groups in the class of positive functions (`arXiv:2102.01592v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by G. M. Feldman, *"Solution of the Kac--Bernstein functional equation on Abelian groups in the class of positive functions"*, `arXiv:2102.01592v1` (`https://arxiv.org/abs/2102.01592`).

## Source & Attribution

- **Title**: *Solution of the Kac--Bernstein functional equation on Abelian groups in the class of positive functions*
- **Author(s)**: G. M. Feldman
- **Copyright**: Copyright © 2021 G. M. Feldman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01592 (`arXiv:2102.01592v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and remark counterexamples compiled in `main.tex` (`arXiv:2102.01592v1`) are formalized in `Papers.arxiv_2102_01592`:

## Section-to-Module Map

| Paper section / label | Lean module (`Papers/arxiv_2102_01592/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 1–3 definitions (``, ``, ``–``) | [`Defs.lean`](Papers/arxiv_2102_01592/Defs.lean) | Multiple subgroups $X^{(n)}$ (`nsmulSubgroup`), order-$2$-free quotient characterizations, coset constancy (`IsCosetConst`), `IsKacBernsteinPair`, `IsSymmetricKacBernstein`, `IsHermitianFun`, `IsUnitCircleChar`, `IsSignValued`, and unit-circle character extension (`exists_isUnitCircleChar_extends`). |
| Section 1 (``) & Section 2 (``, ``, ``, ``, ``, ``, ``) | [`PositiveSolutions.lean`](Papers/arxiv_2102_01592/PositiveSolutions.lean) | Real degree remarks (``), Djokovi\'c's representation (``), degree-`≤ 2` decomposition (``), finite-difference decomposition (``), positive solution theorem (``), remark converse (``), $X^{(2)} = X$ specialization (``), Kannappan's Theorem A on $\mathbb{R}$ (``), symmetric positive equation (``), and a non-degenerate witness on $\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. |
| Section 3 remarks (``, ``, ``, ``, ``, ``) | [`Examples.lean`](Papers/arxiv_2102_01592/Examples.lean) | $(\mathbb{Z}/4\mathbb{Z})^2$ sharpness counterexample (``, ``), non-sufficiency of unconstrained $X^{(4)}$ representations and $X^{(2)}$-coset-constant sufficiency (``), $\mathbb{Z}^2$ symmetric example $f(m, n) = \exp(i \pi m n)$ (``), and completeness converses (``, ``). |
| Section 3 theorems (``, ``, ``, ``) | [`HermitianSolutions.lean`](Papers/arxiv_2102_01592/HermitianSolutions.lean) | General nowhere-vanishing Hermitian representation (``), index-$2$ and $2$-divisible refinements (``, ``), symmetric nowhere-vanishing Hermitian characterization (``), piecewise support-subgroup representation when $X^{(2)} = X$ (``), and non-degenerate witnesses on $(\mathbb{Z}/4\mathbb{Z})^2$ and $\mathbb{R} \times \mathbb{Z}/3\mathbb{Z}$. |
| Umbrella export | [`../arxiv-2102.01592.lean`](Papers/arxiv_2102_01592/) | Exports all submodules of `Papers.arxiv_2102_01592`. |
| Formalization notes notes | `## Formalization Notes` | Confirms zero discrepancies in `arXiv:2102.01592v1`. |
