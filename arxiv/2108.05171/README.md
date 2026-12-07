# Translation-Invariant $N$-Body Harmonic Oscillator Hamiltonian (`arXiv:2108.05171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Some specific solutions to the translation-invariant $N$-body harmonic
oscillator Hamiltonian* by Cintia T. Willemyns and Claude Semay (`arXiv:2108.05171v1`,
`J. Phys. Commun. 5 (2021) 115002`), verified entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All compiled mathematical definitions, matrix-element formulas, diagonalization criteria,
energy spectra, and specializations in `main.tex` are formalized
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with a minor summation-bound
discrepancy in the fourth term of Eq. (7) documented, refuted on a two-body counterexample,
and repaired in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Some specific solutions to the translation-invariant $N$-body harmonic oscillator Hamiltonian*
- **Author(s)**: Cintia T. Willemyns, Claude Semay
- **Copyright**: Copyright © 2021 Cintia T. Willemyns, Claude Semay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05171 (`arXiv:2108.05171v1`); DOI: https://doi.org/10.1088/2399-6528/ac314e; J. Phys. Commun. 5 (2021) 115002
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and its accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers/arxiv_2108_05171/`)
- `Papers/arxiv_2108_05171/Defs.lean`: translation-invariant $N$-body harmonic oscillator potential,
  classical Hamiltonian $H_{\mathrm{ho}}$, relative Schrödinger operator, Jacobi interaction
  matrices $\mathbb{F}$, $\mathbb{G}$, $\mathbb{J} = \mathbb{F} + \mathbb{G}$, orthogonal mode
  rotation, decoupling, and diagonal spectrum results.
- `Papers/arxiv_2108_05171/MatrixElements.lean`: closed-form entries for $\mathbb{F}_{ii}$,
  $\mathbb{F}_{ij<i}$, $\mathbb{G}_{ii}$, and $\mathbb{G}_{ij<i}$, positivity of $\Gamma_F$ and
  $\Gamma_G$, sharp Eq. (7) repair with two-body counterexample, and three-body evaluations.
- `Papers/arxiv_2108_05171/DiagonalCases.lean`: particle-permutation invariance, diagonalization
  under $k_i = \rho m_i$ and $g_{ij} = g_{1j}\alpha_i/\alpha_1$, combined, one-body, two-body,
  and mass-product ($g_{ij} = \beta m_i m_j$) energy formulas, and non-vacuity witnesses (including
  negative one-body couplings with positive $\omega_i^2$).
- [Formalization Notes](#formalization-notes): formalization note and counterexample for the lower limit of the
  fourth sum in Eq. (7).

### Shared Library Foundations (`PaperLib/`)
- `PaperLib/Analysis/SpecialFunctions/IsotropicHarmonicOscillator.lean`: $D$-dimensional
  isotropic quantum harmonic oscillator and $K$ decoupled $D$-dimensional isotropic oscillators
  on `EuclideanSpace ℝ (Fin D)` and `PiLp 2`.
- `PaperLib/Dynamics/NBody/SequentialJacobi.lean`: arbitrary-$N$ caterpillar Jacobi tree,
  sequential Jacobi matrix $\mathbb{B}(\alpha)$, invertible completion, mass-weighted
  orthogonality, coordinate/momentum reconstruction, and relative Schrödinger kinetic decoupling.

## Key Declarations

| Source item (`main.tex`) | Lean 4 declaration (`Papers.arxiv_2108_05171`) |
| :--- | :--- |
| Eq. (1) | `nBodyHarmonicPotential`, `nBodyHarmonicClassicalH`, `nBodyHarmonicOp` |
| Eqs. (2), (3) | `nBodyHarmonicClassicalH_decoupled`, `nBodyHarmonicOp_comp_modeRotate`, `exists_nBodyHarmonicEigenfun` |
| Eq. (4) | `matF`, `matG`, `matJ`, `isHermitian_matF`, `isHermitian_matG`, `isHermitian_matJ` |
| Eqs. (5), (6) | `gammaF`, `gammaF_pos`, `matF_diag`, `matF_of_lt`, `matF_symm`, `matF_of_gt` |
| Eq. (7) (repaired & literal note) | `matG_diag`, `matG_diag_literal_eq_add`, `matG_diag_literal_of_diag_zero`, `matG_diag_literal_counterexample` |
| Eq. (8) | `gammaG`, `gammaG_pos`, `matG_of_lt`, `matG_symm`, `matG_of_gt` |
| Particle-1 relabeling invariance | `nBodyHarmonicPotential_comp_equiv`, `nBodyHarmonicClassicalH_comp_equiv`, `nBodyHarmonicOp_comp_equiv` |
| $k_i = \rho m_i$ diagonalization | `matF_eq_diagonal_of_proportional`, `isHermitian_matF_eigenvalues_of_proportional` |
| $g_{ij} = g_{1j}\alpha_i/\alpha_1$ diagonalization | `twoBodyPropEigenvalue`, `matG_eq_diagonal_of_proportional`, `isHermitian_matG_eigenvalues_multiset_of_proportional` |
| Combined $E_{\mathrm{ho}}$ formula (Eq. (9)) | `matJ_eq_diagonal_of_proportional`, `nBodyHarmonicClassicalH_of_proportional`, `exists_nBodyHarmonicEigenfun_of_proportional` |
| Eqs. (10), (11), (12) ($E_{\mathrm{ho}}^{1B}$, $E_{\mathrm{ho}}^{2B}$, mass-product) | `exists_nBodyHarmonicEigenfun_oneBody`, `exists_nBodyHarmonicEigenfun_twoBody`, `matG_eq_diagonal_of_massProd`, `exists_nBodyHarmonicEigenfun_of_massProd` |

## Formalization Notes

1. **Lower summation index in the diagonal two-body matrix element $\mathbb{G}_{ii}$
   (Eq. (7), `arXiv:2108.05171v1`)**

   In Eq. (7), the fourth term in the diagonal entry $\mathbb{G}_{ii}$ is printed as
   $$
     \frac{\sum_{l=i+1}^{N} g_{i+1,\,l}}{\alpha_{i+1}},
   $$
   which begins the sum at $l = i + 1$ and therefore includes the diagonal coefficient
   $g_{i+1,\,i+1}/\alpha_{i+1}$. In the defining sum (Eq. (4)), $\mathbb{G}_{lm}$ runs strictly
   over ordered pairs $i < j$, so $g_{i+1,\,i+1}$ never contributes to $\mathbb{G}_{ii}$.

   - **Counterexample (`Papers.arxiv_2108_05171.matG_diag_literal_counterexample`)**: Verified
     under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for $N = 2$,
     $\alpha = (1, 1)$, and symmetric couplings $g_{ab} = 1$, where $\mathbb{G}_{00} = 2$ while
     the literal printed right-hand side evaluates to $3$ (exceeding $\mathbb{G}_{00}$ by
     $g_{i+1,\,i+1}/\alpha_{i+1}$, as quantified in
     `Papers.arxiv_2108_05171.matG_diag_literal_eq_add`).
   - **Agreement under vanishing diagonal couplings
     (`Papers.arxiv_2108_05171.matG_diag_literal_of_diag_zero`)**: Under the implicit convention
     $g_{i+1,\,i+1} = 0$, the literal printed formula holds verbatim.
   - **Sharp repair (`Papers.arxiv_2108_05171.matG_diag`)**: Replacing the lower bound $l = i + 1$
     with $l = i + 2$ (`Finset.Ioi ⟨i.1 + 1, _⟩`) yields the exact identity for arbitrary
     couplings $g$ and supports all downstream diagonalization and energy-spectrum results,
     including the specialization $g_{ij} = g_{1j}\alpha_i/\alpha_1$ (where extending the ansatz to
     $i = j$ would otherwise produce a nonzero diagonal term).
