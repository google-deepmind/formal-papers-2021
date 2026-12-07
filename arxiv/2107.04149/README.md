# Euler-Rodrigues Formula for Three-Dimensional Rotation via Fractional Powers of Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Flank D. M. Bezerra and Lucas A. Santos, *Euler-Rodrigues formula for three-dimensional rotation via fractional powers of matrices* (`arXiv:2107.04149`).

## Formalization Notes

1. **Branch restriction needed for the principal logarithm in Remark 2.11 (`main.tex:328-335`)**
   - **Compiled statement**: Remark 2.11 states that for the rotation matrix $A(\hat{n}, \theta)$ about a unit axis $\hat{n} = (n_1, n_2, n_3)$, the principal logarithm is given by
     $$\log A(\hat{n}, \theta) = \theta G = \begin{bmatrix} 0 & -\theta n_3 & \theta n_2 \\ \theta n_3 & 0 & -\theta n_1 \\ -\theta n_2 & \theta n_1 & 0 \end{bmatrix}$$
     without restricting the rotation angle $\theta$.
   - **Explanation and counterexample**: Because $A(\hat{n}, \theta)$ is $2\pi$-periodic in $\theta$ while the principal matrix logarithm takes eigenvalues with imaginary part in $(-\pi, \pi]$, the identity holds if and only if $\theta \in (-\pi, \pi)$ (where the nonzero eigenvalues $\pm i\theta$ of $\theta G$ lie in the open strip $\{z \in \mathbb{C} : |\operatorname{Im}(z)| < \pi\}$). For $\theta = 2\pi$ and $\hat{n} = (0, 0, 1)$, we have $A(\hat{n}, 2\pi) = I$, so the principal logarithm is $\log A(\hat{n}, 2\pi) = \log I = 0$, whereas $2\pi G \ne 0$.
   - **Formalization**:
     - Counterexample at $\theta = 2\pi$: `Papers.arxiv_2107_04149.remark2_11_two_pi_counterexample` in `Papers/arxiv_2107_04149/EulerRodrigues.lean`.
     - Sharp amended identity for $\theta \in (-\pi, \pi)$: `Papers.arxiv_2107_04149.principalRealMatrixLog_rotAxisMatrix` and `Papers.arxiv_2107_04149.realMatrixRpow_rotAxisMatrix` in `Papers/arxiv_2107_04149/EulerRodrigues.lean`.

## Source & Attribution

- **Title**: *Euler-Rodrigues formula for three-dimensional rotation via fractional powers of matrices*
- **Author(s)**: Flank D. M. Bezerra, Lucas A. Santos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.04149 (`arXiv:2107.04149v1`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and remarks in `main.tex` (`arXiv:2107.04149`) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For Remark 2.11 (`main.tex:328-335`), the principal logarithm identity $\log A(\hat{n}, \theta) = \theta G$ is proved on the sharp principal branch interval $\theta \in (-\pi, \pi)$ together with a counterexample at $\theta = 2\pi$ (see `## Formalization Notes`).

## Module Structure

- `Papers/arxiv_2107_04149.lean`: Root module re-exporting the formalization.
- `Papers/arxiv_2107_04149/FractionalPowers.lean`: Spectral condition `HasNoNonposRealEigenvalues`, principal fractional matrix powers `complexMatrixRpow` and `realMatrixRpow` (Definition 2.1), power composition `(A^α)^β = A^(αβ)` (Proposition 2.2(ii)), and Balakrishnan's resolvent integral representation (Proposition 2.2(i)).
- `Papers/arxiv_2107_04149/RotationPiHalf.lean`: Three-dimensional counterclockwise rotation by $\pi/2$ about a unit axis `rotPiHalfMatrix` (Lemma 2.3), its matrix exponential semigroup `expRotPiHalfMatrix` (Remark 2.4), the Rodrigues angle-and-axis parameterization `rodriguesMatrix` (Remark 2.5), and explicit evaluation of $A^\alpha(\hat{n}, \pi/2)$ for $0 \le \alpha \le 1$ (Theorem 2.6 and Corollary 2.7).
- `Papers/arxiv_2107_04149/EulerRodrigues.lean`: Definition of general rotations $A(\hat{n}, \theta) := A^{2\theta/\pi}(\hat{n}, \pi/2)$ (Definition 2.8), equivalence $A(\hat{n}, \theta) = R(\hat{n}, \theta)$ for all $\theta \in \mathbb{R}$ (Theorem 2.9), uniform continuity and infinitesimal generator $G = [\hat{n}]_\times$ of $\{A(\hat{n}, \theta) : \theta \in \mathbb{R}\}$ (Corollary 2.10), and principal logarithm on $(-\pi, \pi)$ with $\theta = 2\pi$ counterexample (Remark 2.11).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2107_04149` |
|:--- |:--- |
| Definition 2.1 (`main.tex:79-81`) | `HasNoNonposRealEigenvalues`, `complexMatrixRpow`, `realMatrixRpow` |
| Proposition 2.2(i) (`main.tex:86-92`, ``) | `balakrishnan_integral_formula`, `balakrishnan_integral_entry` |
| Proposition 2.2(ii) (`main.tex:93-97`) | `complexMatrixRpow_rpow` |
| Lemma 2.3 (`main.tex:104-136`, ``, ``) | `rotPiHalfMatrix`, `rotPiHalfMatrix_mulVec_eq`, `rotPiHalfMatrix_rightHanded_basis`, `rotPiHalfMatrix_mem_specialOrthogonalGroup`, `rotPiHalfMatrix_hasNoNonposRealEigenvalues` |
| Remark 2.4 (`main.tex:138-150`) | `expRotPiHalfMatrix`, `exp_smul_rotPiHalfMatrix` |
| Remark 2.5 (`main.tex:152-175`, ``) | `kroneckerDelta3`, `leviCivita3`, `rodriguesEntry`, `rodriguesMatrix` |
| Theorem 2.6 (`main.tex:179-233`, ``) | `realMatrixRpow_rotPiHalfMatrix` |
| Corollary 2.7 (`main.tex:235-237`) | `realMatrixRpow_rotPiHalfMatrix_eq_rodrigues` |
| Definition 2.8 (`main.tex:241-246`, ``) | `rotAxisMatrix`, `rotAxisMatrix_def` |
| Theorem 2.9 (`main.tex:251-298`, ``) | `rotAxisMatrix_eq_rodrigues` |
| Corollary 2.10 (`main.tex:300-326`) | `rotAxisMatrix_eq_matrix`, `rotAxisMatrix_zero`, `rotAxisMatrix_add`, `rotAxisMatrix_neg`, `uniformContinuous_rotAxisMatrix`, `uniformContinuous_rotAxisMatrix_mulVec`, `hasDerivAt_rotAxisMatrix_zero`, `tendsto_rotAxisMatrix_generator`, `rotAxisMatrix_eq_exp_crossProductMatrix` |
| Remark 2.11 (`main.tex:328-335`) | `principalRealMatrixLog_rotAxisMatrix`, `realMatrixRpow_rotAxisMatrix`, `remark2_11_two_pi_counterexample` |
