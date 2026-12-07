# Sparsity-Probe: Analysis tool for Deep Learning Models (`arXiv:2105.06849v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Ben-Shaul and Dekel's *Sparsity-Probe:
Analysis tool for Deep Learning Models* (`arXiv:2105.06849v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ido Ben-Shaul and Shai Dekel, *Sparsity-Probe: Analysis tool for Deep Learning Models*,
`arXiv:2105.06849v1` (`SIMODS_main.tex`).

None.

## Source & Attribution

- **Title**: *Sparsity-Probe: Analysis tool for Deep Learning Models*
- **Author(s)**: Ido Ben-Shaul, Shai Dekel
- **Copyright**: Copyright © 2021 Ido Ben-Shaul, Shai Dekel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06849 (`arXiv:2105.06849v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, and proposition in `SIMODS_main.tex` (Sections
2.4, 3.1–3.3, 4.2, and Appendix A) is formalized in Lean 4 under standard Lean axioms, without
custom axioms or external pillars. The empirical neural-network and synthetic-dataset experiments
(training runs, plots, and benchmark tables in Sections 4 and 5) are outside the scope of
formal theorem proving and are not formalized.

Note on totalized edge guards: `transitionIndex` evaluates to `2` when the finite-sparsity set
`finiteSparsityTauSet f F ⊆ (0, 2)` is empty, and `BinaryPartitionTree.IsRefining` explicitly
requires `Bornology.IsBounded T.root` so `Metric.diam` is non-degenerate on cell regions.

## Module Map

- `Papers/arxiv_2105_06849.lean`: Root export module importing all formalization leaves.
- `Papers/arxiv_2105_06849/Defs.lean`: Linear and non-linear separability, empirical means and
  variance-split costs, finite decision trees and random forests, continuum binary partition
  trees, geometric wavelets, $\tau$-sparsity, transition index $\tau^*$, derivative-angle
  estimator, and $\alpha$-score.
- `Papers/arxiv_2105_06849/SeparabilityAndWavelets.lean`: Hyperplane and smooth-boundary
  separability characterizations, concentric-sphere separation example, Pythagorean empirical
  variance-split identity, finite tree/forest wavelet reconstruction, and continuum wavelet $L^2$
  norm and multiscale telescoping identities.
- `Papers/arxiv_2105_06849/SparsityAndIndices.lean`: Monotonicity of $\ell_\tau$-quasinorms and
  $\tau$-sparsity, $\tau \to 0^+$ $\ell_0$-sparsity limit, forest double-sum equivalence, cutoff
  characterization of $\tau^*$, strict antitonicity/bijectivity of $\alpha^*$, and derivative-angle
  bounds for the numerical estimator.
- `Papers/arxiv_2105_06849/IsotropicDyadicTree.lean`: 2D non-adaptive isotropic dyadic partition
  tree $\mathcal{T}_I$, closed/open dyadic enclosures, Lebesgue cell areas, axis-alignment, mesh
  refinement, and even-depth dyadic grid indexing.
- `Papers/arxiv_2105_06849/SmoothSeparator2D.lean`: Smooth boundary curve-chart covering bounds and
  proof of Lemma 3.1 (`tau-example-2d`) for compact smooth-boundary domains in $[0, 1]^2$.
- `Papers/arxiv_2105_06849/AdaptiveCubeTree.lean`: Explicit adaptive axis-aligned tree construction,
  finite-depth continuum reconstruction, proof of Lemma 3.2 (`existence-tau-index`), and a
  concrete two-cube non-vacuity witness on $[0, 1]^2$.
- `Papers/arxiv_2105_06849/SmoothDiskSharpness.lean`: Sharpness lower bound for $0 < \tau \le 1$,
  exact threshold equivalence $N_\tau(f, \mathcal{T}_I) < \infty \iff \tau > 1$, and exact
  evaluations $\tau^* = 1$ and $\alpha^* = 1/2$ on the closed disk $\overline{B}((1/2, 1/2), 1/4)$.
- `Papers/arxiv_2105_06849/WaveletConvergence.lean`: Unique leaf-cell lookup characterization for
  finite trees and random forests, continuum multiscale wavelet convergence at continuity points,
  multiscale $L^2$ orthogonality of combined child detail wavelets, and $C^\infty$ smoothness of
  `forestTauSparsityReal` on $(0, \infty)$ for finite-support forests.
- `## Formalization Notes`: Source discrepancy log (`None.`).
