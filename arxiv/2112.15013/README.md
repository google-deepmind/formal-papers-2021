# Matrix Element Representation of Special Functions Associated with Toric Varieties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On a matrix element representation of special functions associated with toric varieties* (`arXiv:2112.15013v1`) by A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin.

## Source & Attribution

- **Title**: *On a matrix element representation of special functions associated with toric varieties*
- **Author(s)**: A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin
- **Copyright**: Copyright © 2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15013 (`arXiv:2112.15013v1`); contributed to *Proceedings of the Nankai Symposium on Mathematical Dialogue 2021* (arXiv math.AG, 2021-12-30).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository formalizes the complete mathematical development of `arXiv:2112.15013v1` in Lean 4 (`v4.36.0`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

1. **Symplectic toric reduction and mirror fiber measures**: the standard symplectic form $\Omega$ on $\mathbb{C}^N$, compact torus actions $T^n \subset T^N$, momentum maps, the dual Lie-algebra projection $m : \mathrm{Lie}(T^N)^* \to \mathrm{Lie}(T^n)^*$ and its $(N-n)$-dimensional kernel, symplectic quotients $\mathbb{C}^N /\!/_\xi T^n$, multiplicative Haar measure $\prod_{i=1}^N dt_i / t_i$ on $\mathbb{R}_+^N$, and coarea Dirac-delta mirror fiber measures $\omega_q$.
2. **Equivariant mirror potential and Givental mirror periods**: the $T^N$-equivariant Landau–Ginzburg mirror potential $\mathcal{F}(t, \lambda) = \sum_{i=1}^N (-t_i + \mathrm{i}\lambda_i \log t_i)$, Bochner integrability and $C^\infty$ smoothness of the Givental mirror period $\Psi_\lambda(q)$ under surjectivity of $m$ and column positivity of the charge matrix, nascent Dirac-delta convergence, and strict positivity at $\lambda = 0$.
3. **Non-reductive oscillator Lie algebra representation**: the differential-operator representation $\pi_{\lambda, c}$ of the $(3N+1)$-dimensional non-reductive oscillator Lie algebra $\mathcal{L}_N = \mathfrak{h}_N \rtimes (\mathfrak{gl}_1)^N$ on $C^\infty(\mathbb{R}_+^N, \mathbb{C})$, vanishing of the Casimir-type polynomials $\mathcal{C}_\alpha$, multi-index Weyl–Euler falling-factorial normal ordering, the multiplicative Haar Hermitian pairing $\langle a, b \rangle$, the right and left vectors $|\psi_R\rangle$ and $|\psi_L\rangle$, and the Cartan scaling group $e^{\sum_{j=1}^N y^j H_j}$.
4. **Matrix element representation, Theorem 1, and Corollary 1**: the oscillator matrix element $\Psi_\lambda(e^y) = \langle \psi_L | e^{\sum_{j=1}^N y^j H_j} | \psi_R \rangle$, nascent Dirac-delta pairing limit, the mirror integral representation (`\eqref{ToricW}`), ambient GKZ differential equations (`\eqref{EQQ}`), kernel differential equations (`\eqref{EQQ2}`), factorization through $x^\alpha = \sum_{i=1}^N y^i m_i^\alpha$ (`\eqref{ToricW0}`), coincidence with the Givental mirror period (`\eqref{wavefunc}`), and reduced GKZ hypergeometric equations (`\eqref{EQQ4}`).
5. **Complex projective space example ($Z = \mathbb{P}^\ell$)**: the diagonal $S^1$ action on $\mathbb{C}^{\ell+1}$, canonical homeomorphism $\mathbb{C}^{\ell+1} /\!/_\xi S^1 \simeq_{\mathrm{t}} \mathbb{C}\mathbb{P}^\ell$ for $\xi_0 > 0$, one-variable mirror period and oscillator matrix element representation $\langle \psi_L | e^{x \sum_{i=1}^{\ell+1} a_i H_i} | \psi_R \rangle$ independent of weights $\sum_{i=1}^{\ell+1} a_i = 1$, defining constraints, vanishing operator $\mathcal{C}_{\ell+1}$, and the one-dimensional quantum differential equation $\{\prod_{i=1}^{\ell+1} (\mathrm{i}\lambda_i - \partial_x) - e^x\}\Psi_\lambda(e^x) = 0$.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2112_15013` and are re-exported by [`Papers/arxiv_2112_15013.lean`](Papers/arxiv_2112_15013/):

- [`ToricReduction.lean`](Papers/arxiv_2112_15013/ToricReduction.lean): standard symplectic structure on $\mathbb{C}^N$, compact subtorus actions, momentum maps, dual projection `toricProj`, symplectic quotients `ToricSymplecticQuotient`, multiplicative Haar measure `posOrthantHaar`, and coarea Dirac-delta fiber measure `toricDeltaMeasure`.
- [`ToricMirrorPeriod.lean`](Papers/arxiv_2112_15013/ToricMirrorPeriod.lean): Givental mirror potential `mirrorPotential`, integrand `giventalIntegrand`, reduced wavefunction `toricReducedWavefunction`, mirror period `mirrorPeriod`, $C^\infty$ smoothness, nascent Dirac-delta convergence, and positivity at $\lambda = 0$.
- [`OscillatorRep.lean`](Papers/arxiv_2112_15013/OscillatorRep.lean): oscillator Lie algebra representation `piRep`, non-reductivity `not_hasCentralRadical_oscillatorLie`, Casimir-type polynomials `casimirPolyRep`, multi-index Weyl–Euler normal ordering, multiplicative Haar Hermitian pairing `orthantPairing`, Cartan scaling operator `expSumH`, and distributional pairing `psiL`.
- [`MatrixElement.lean`](Papers/arxiv_2112_15013/MatrixElement.lean): oscillator matrix element `toricMatrixElement`, nascent Dirac-delta pairing limit, Theorem 1 (`toricMatrixElement_eq_integral`, `toricMatrixElement_gkz_eq`, `toricMatrixElement_ker_eq`), and Corollary 1 (`toricMatrixElement_eq_toricReducedWavefunction`, `toricReducedWavefunction_eq_mirrorPeriod`, `toricReducedWavefunction_gkz_eq`).
- [`ProjectiveSpace.lean`](Papers/arxiv_2112_15013/ProjectiveSpace.lean): complex projective space example $\mathbb{P}^\ell = \mathbb{C}^{\ell+1} /\!/ S^1$, quotient homeomorphism `projSymplecticQuotientHomeomorph`, wavefunction `projWavefunction`, matrix element identity `projWavefunction_eq_toricMatrixElement`, defining constraints, vanishing operator `projCasimirOp`, and quantum differential equation `projWavefunction_qde`.

Supporting reusable Lie-algebraic and differential-operator infrastructure is formalized in `PaperLib/Algebra/HeisenbergOscillator/Basic.lean` (`LieAlgebra.HeisenbergLie`, `LieAlgebra.AbelianTorusLie`, `LieAlgebra.OscillatorLie`) and `PaperLib/Algebra/HeisenbergOscillator/WeylEuler.lean` (`Ring.fallingFactorialProd`, `Analysis.PosOrthantSmooth`, `Analysis.orthantE`, `Analysis.orthantF`, `Analysis.orthantH`, `Analysis.orthantC`, `Analysis.psiR`).

## Source Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2112_15013`) | Module |
|:--- |:--- |:--- |
| Symplectic form $\Omega$ on $\mathbb{C}^N$, torus actions, momentum maps | `stdSymplecticForm`, `stdSymplecticForm_fderiv_polarCoord`, `toricSubtorusHom`, `stdMomentumMap`, `subtorusMomentumMap`, `ToricSymplecticQuotient` | `ToricReduction.lean` |
| Dual projection  and kernel relations  | `toricProj`, `toricProj_single_one`, `mem_ker_toricProj_iff`, `finrank_ker_toricProj` | `ToricReduction.lean` |
| Mirror data $(Y_q, \mathcal{F}, \omega_q)$ () | `posOrthantHaar`, `toricConstraint`, `toricDeltaMeasure`, `mirrorPotential`, `giventalIntegrand` | `ToricReduction.lean`, `ToricMirrorPeriod.lean` |
| Givental mirror period  | `toricReducedWavefunction`, `mirrorPeriod`, `contDiff_toricReducedWavefunction`, `tendsto_nascentDelta_mirrorPeriod` | `ToricMirrorPeriod.lean` |
| Oscillator Lie algebra $\mathcal{L}_N$ and representation $\pi_{\lambda, c}$ | `LieAlgebra.OscillatorLie`, `piRep`, `piRep_eGen`, `piRep_fGen`, `piRep_hGen`, `piRep_cGen`, `not_hasCentralRadical_oscillatorLie` | `OscillatorRep.lean` |
| Defining constraints , explicit vectors , pairing  | `orthantPairing`, `orthantPairing_self_eq_zero_iff`, `piRep_eGen_one_psiR`, `expSumH`, `psiL`, `psiL_prod_fGen_pow`, `psiL_sum_hGen_of_mem_ker` | `OscillatorRep.lean` |
| Matrix element  and Theorem 1 (, ) | `toricMatrixElement`, `tendsto_orthantPairing_psiLApprox_expSumH_psiR`, `toricMatrixElement_eq_integral`, `contDiff_toricMatrixElement`, `toricMatrixElement_gkz_eq`, `toricMatrixElement_ker_eq`, `toricMatrixElement_basis_ker_eq` | `MatrixElement.lean` |
| Corollary 1 () | `toricMatrixElement_eq_toricReducedWavefunction`, `toricReducedWavefunction_eq_mirrorPeriod`, `toricReducedWavefunction_gkz_eq` | `MatrixElement.lean` |
| Example $Z = \mathbb{P}^\ell = \mathbb{C}^{\ell+1} /\!/ S^1$ (, , QDE) | `projChargeMatrix`, `projSymplecticQuotientHomeomorph`, `projWavefunction`, `projWavefunction_eq_integral`, `projWavefunction_eq_toricMatrixElement`, `toricMatrixElement_mul_eq_of_sum_eq_one`, `proj_psiR_eGen`, `proj_psiL_prod_fGen`, `proj_psiL_hGen_sub_hGen_expSumH_psiR`, `projCasimirOp_eq_zero`, `projWavefunction_qde` | `ProjectiveSpace.lean` |
