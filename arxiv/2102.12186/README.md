# Formalization of `arXiv:2102.12186v1`: Componentwise Backward Stable $O(n^2)$ Structured QR for Colleague Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kirill Serkh and Vladimir Rokhlin, *"A Provably Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague Matrices"* (`arXiv:2102.12186v1`, `manuscript.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorem axioms (see [`## Formalization Notes`](#formalization-notes) for four local source repairs with verified counterexamples and explicit quantitative constants).

## Overview & Module Structure

The formalization establishes componentwise backward stability of explicit unshifted and shifted structured $QR$ algorithms on $n \times n$ lower-Hessenberg matrices of the form $A + p q^*$ (where $A$ is Hermitian and $p, q \in \mathbb{C}^n$), together with end-to-end backward stability for polynomial rootfinding via Good's Chebyshev colleague matrices:

- [`Papers/arxiv_2102_12186.lean`](Papers/arxiv_2102_12186/): Root module re-exporting all paper modules.
- [`Papers/arxiv_2102_12186/PlaneRotations.lean`](Papers/arxiv_2102_12186/PlaneRotations.lean): IEEE-style real/complex floating-point arithmetic (`flDiv`, `flSqrt`, `flCAdd`, `flCSub`, `flCMul`, `flCDiv`), exact and floating-point $\mathrm{SU}(2)$ plane rotations (`elimRot2`, `flElimRot2`), forward error bounds (`lem_su2`, `lem_rot`), and $n \times n$ adjacent-plane embeddings (`planeEmbed`, `planeSweepProd`).
- [`Papers/arxiv_2102_12186/Defs.lean`](Papers/arxiv_2102_12186/Defs.lean): Rank-one updates (`rankOne`), the structured lower-Hessenberg class $\mathcal{F}_n$ (`IsStructuredHessenberg`), generator reconstructions (`hermitianFromGenerators`, `lem_apr1`, `upperHessenbergFromTriGenerators`, `lem_tpr1`, plus `counterexample_lem_apr1_swapped_lower`), upper-Hessenberg and upper-triangular Frobenius seminorms `‖·‖_H` and `‖·‖_T` (`upperHessenbergSeminorm`, `upperTriangularSeminorm`), and adjacent-plane sweep invariance/contraction (`lem_hesstri`).
- [`PaperLib/NumericalAnalysis/LinearAlgebra/ColleagueMatrix.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/ColleagueMatrix.lean): Paper-independent Chebyshev polynomial combinations (`Polynomial.Chebyshev.chebyshevCombo`, `Polynomial.Chebyshev.monicChebyshevCombo`), Good's Chebyshev–Jacobi operator (`Matrix.colleagueJacobi`), colleague matrices (`Matrix.colleagueMatrix`), Good's determinant and characteristic-polynomial linearization theorems (`Matrix.det_sub_colleagueMatrix`, `Matrix.charpoly_colleagueMatrix`, `Matrix.isRoot_monicChebyshevCombo_iff_isRoot_charpoly_colleagueMatrix`), resolvent adjugate identity (`Matrix.adjugate_sub_colleagueJacobi_mulVec_last`), and spectral confinement (`Matrix.abs_eigenvalues_colleagueJacobi_le_one`).
- [`Papers/arxiv_2102_12186/ColleagueStability.lean`](Papers/arxiv_2102_12186/ColleagueStability.lean): Discrete Bernstein-ellipse orthogonality, componentwise perturbation bound for colleague linearizations (`thm_coefbnds` and `counterexample_thm_coefbnds_unscaled_en`), non-monic scaling invariance (`rem_nonmonic`), and linearization rootfinding backward stability (`thm_linbackstab`).
- [`Papers/arxiv_2102_12186/SweepElimination.lean`](Papers/arxiv_2102_12186/SweepElimination.lean): Superdiagonal elimination sweep (`algElim`, Algorithm 1) with exact zero-rounding correctness (`algElim_zero_correct`) and polynomial-in-$n$ floating-point forward error analysis ($O(n^2)$ in the upper-Hessenberg matrix seminorm and $O(n)$ in `p`; `lem_elim`, Lemma 4.1).
- [`Papers/arxiv_2102_12186/SweepRotBack.lean`](Papers/arxiv_2102_12186/SweepRotBack.lean): Hessenberg rotation-back sweep (`algRotBack`, Algorithm 2) with exact zero-rounding correctness (`algRotBack_zero_correct`) and linear-in-$n$ floating-point forward error analysis (`lem_rotback`, Lemma 4.2).
- [`Papers/arxiv_2102_12186/SweepForwardError.lean`](Papers/arxiv_2102_12186/SweepForwardError.lean): Full-sweep forward error (`thm_sweeperr`, Theorem 4.3), single-sweep backward stability (`lem_backstab1`, Lemma 4.4), shifted and unshifted multi-sweep backward stability (`lem_backstabiter_shifted`, `lem_backstabiter`, Lemma 4.5), and counterexamples `counterexample_ahatdef_swapped_lower` and `counterexample_lem_backstabiter_unbounded_k`.
- [`Papers/arxiv_2102_12186/QRAlgorithms.lean`](Papers/arxiv_2102_12186/QRAlgorithms.lean): Deflation operators, subdiagonal termination checks, eigenvalue extraction, $2 \times 2$ Wilkinson shift (`wilkinsonShift2x2`), Algorithms 3 and 4 (`algQRNoShift`, `algQRShift`), single-stage backward stability (`runQRStage_backstab`), and literal Algorithm 3 Line 6 counterexample (`counterexample_algQRNoShift_literal_d`).
- [`Papers/arxiv_2102_12186/BackwardStability.lean`](Papers/arxiv_2102_12186/BackwardStability.lean): Unified inductive prefix backward stability (`runQR_prefix_backstab`) and componentwise backward stability of explicit unshifted and shifted structured $QR$ (`thm_qrunshift`, Theorem 4.6; `thm_qrshift`, Theorem 4.7).
- [`Papers/arxiv_2102_12186/ColleagueRootfinding.lean`](Papers/arxiv_2102_12186/ColleagueRootfinding.lean): Good's colleague matrix recalls, end-to-end componentwise backward stability for monic and non-monic Chebyshev rootfinding (`thm_colleague_qrunshift_backstab`, `thm_nonmonic_colleague_qrunshift_backstab`, `thm_colleague_qrshift_backstab`, `thm_nonmonic_colleague_qrshift_backstab`), and unconditional non-degenerate joint-hypothesis witnesses (`nonvacuous_thm_qrunshift`, `nonvacuous_thm_qrshift`, `nonvacuous_colleague_qrunshift`, `nonvacuous_nonmonic_colleague_qrunshift`, `nonvacuous_colleague_qrshift`, `nonvacuous_nonmonic_colleague_qrshift`).

## Source-to-Lean Correspondence

| Manuscript Item | Location (`manuscript.tex`) | Lean Declaration(s) in `Papers.arxiv_2102_12186` |
|---|---|---|
| Lemma 2.1 | `manuscript.tex:443-462` | `hermitianFromGenerators`, `eq_hermitianFromGenerators`, `lem_apr1`, `counterexample_lem_apr1_swapped_lower` |
| Lemma 2.2 | `manuscript.tex:470-487` | `upperHessenbergFromTriGenerators`, `eq_upperHessenbergFromTriGenerators`, `lem_tpr1` |
| Definition 2.1 | `manuscript.tex:494-515` | `upperHessenbergSeminorm`, `upperTriangularSeminorm` |
| Lemma 2.3 | `manuscript.tex:522-532` | `IsAdjacentPlaneMatrix`, `lem_hesstri_eq`, `lem_hesstri_norm_le`, `lem_hesstri` |
| Definition 2.2 (floating-point model) | `manuscript.tex:541-561` | `flDiv`, `flSqrt`, `flCAdd`, `flCSub`, `flCMul`, `flCDiv` (extending `PaperLib.NumericalAnalysis.FloatingPoint.Basic`: `FloatingPoint.{IsFloatRound,flAdd,flSub,flMul}`) |
| Lemma 2.4 | `manuscript.tex:571-592` | `elimRot2`, `flElimRot2`, `norm_flElimRot2_sub_le`, `lem_su2` |
| Lemma 2.5 | `manuscript.tex:600-612` | `flMatVec2`, `lem_rot`, `lem_rot_apply`, `lem_rot_map_star` |
| Section 2.3 (Colleague Linearization) | `manuscript.tex:631-679` | `colleagueMatrix`, `det_sub_colleagueMatrix_recall`, `charpoly_colleagueMatrix_recall`, `isRoot_monicChebyshevCombo_iff_isRoot_charpoly_colleagueMatrix_recall` |
| Theorem 2.6 | `manuscript.tex:685-706` | `thm_coefbnds`, `counterexample_thm_coefbnds_unscaled_en` |
| Remark 2.1 | `manuscript.tex:738-762` | `rem_nonmonic` |
| Theorem 2.7 | `manuscript.tex:851-867` | `thm_linbackstab` |
| Section 3 (Class $\mathcal{F}_n$) | `manuscript.tex:893-1002` | `IsStructuredHessenberg`, `isStructuredHessenberg_colleague`, `qrSweep_isStructuredHessenberg_and_charpoly` |
| Algorithm 1 | `manuscript.tex:1232-1366` | `algElim`, `algElim_zero_correct` |
| Algorithm 2 | `manuscript.tex:1478-1550` | `algRotBack`, `algRotBack_zero_correct` |
| Algorithm 3 | `manuscript.tex:1556-1585` | `algQRNoShift`, `algQRNoShiftLiteralD`, `counterexample_algQRNoShift_literal_d` |
| Algorithm 4 | `manuscript.tex:1589-1642` | `wilkinsonShift2x2`, `algQRShift` |
| Lemma 4.1 | `manuscript.tex:1670-1715` | `elimBhat`, `lem_elim_offDiag`, `lem_elim` |
| Lemma 4.2 | `manuscript.tex:2401-2446` | `rotBackAhat`, `lem_rotback_approx`, `lem_rotback` |
| Theorem 4.3 | `manuscript.tex:2685-2736` | `qrSweepAhat`, `thm_sweeperr_offDiag`, `thm_sweeperr`, `counterexample_ahatdef_swapped_lower` |
| Lemma 4.4 | `manuscript.tex:2849-2883` | `lem_backstab1` |
| Lemma 4.5 | `manuscript.tex:2931-2966` | `qrMultiSweep`, `qrShiftedMultiRun`, `lem_backstabiter_shifted`, `lem_backstabiter`, `counterexample_lem_backstabiter_unbounded_k` |
| Theorem 4.6 | `manuscript.tex:3037-3057` | `thm_qrunshift`, `nonvacuous_thm_qrunshift` |
| Theorem 4.7 | `manuscript.tex:3347-3372` | `thm_qrshift`, `nonvacuous_thm_qrshift` |
| Colleague QR Rootfinding | `manuscript.tex:3426-3460` | `thm_colleague_qrunshift_backstab`, `thm_nonmonic_colleague_qrunshift_backstab`, `thm_colleague_qrshift_backstab`, `thm_nonmonic_colleague_qrshift_backstab`, `nonvacuous_colleague_qrunshift`, `nonvacuous_nonmonic_colleague_qrunshift`, `nonvacuous_colleague_qrshift`, `nonvacuous_nonmonic_colleague_qrshift` |

Section 5 (`Numerical Results`, `manuscript.tex:3423-4140`) reports empirical Fortran 77, MATLAB, and Advanpix multiprecision rootfinding experiments on test polynomials and CPU timings; its mathematical reduction for non-monic Chebyshev series (`manuscript.tex:3439-3459`) is formalized in `rem_nonmonic` and `thm_nonmonic_colleague_qrshift_backstab`.

## Formalization Notes

1. **Strictly lower generator entry in Lemma 2.1 and Theorem 4.3 (`manuscript.tex:456`, `manuscript.tex:2712`, `arXiv:2102.12186v1`)**:
   In Lemma 2.1 (`manuscript.tex:456`) and the definition of $\hat{A}$ in Theorem 4.3 (`manuscript.tex:2712`), the strictly lower branch $j < i - 1$ prints $-q_j p_i^*$ instead of $-q_i p_j^*$. By Hermitian symmetry $A = A^*$ and upper-band vanishing $(A + p q^*)_{j, i} = 0$ for $j < i - 1$, one has $a_{i, j} = \overline{a_{j, i}} = \overline{-p_j q_i^*} = -q_i p_j^*$ (matching `manuscript.tex:1777`). Both `Papers.arxiv_2102_12186.counterexample_lem_apr1_swapped_lower` and `Papers.arxiv_2102_12186.counterexample_ahatdef_swapped_lower` establish that $-q_j p_i^*$ fails on $3 \times 3$ colleague matrices, while `hermitianFromGenerators`, `lem_apr1`, and `thm_sweeperr` prove the repaired formula $-q_i p_j^*$.

2. **Scaling by $\|c\|$ on $\epsilon_n$ in Theorem 2.6 (`manuscript.tex:703-704`, `arXiv:2102.12186v1`)**:
   In Theorem 2.6 (`manuscript.tex:703-704`), the perturbation bound on the Chebyshev coefficients is stated as $\|\delta c\| \lesssim \epsilon_n + \epsilon_q + \|c\| \epsilon_A$. Expanding $(e_n + \delta e_n)(q + \delta q)^* = e_n q^* + \delta e_n q^* + e_n \delta q^* + \delta e_n \delta q^*$ produces the rank-one perturbation $\delta e_n q^*$ of norm $\|\delta e_n\| \|q\| \approx \|c\| \epsilon_n$. `Papers.arxiv_2102_12186.counterexample_thm_coefbnds_unscaled_en` proves that no $c$-independent constant $K$ bounds $\|\delta c\|_2 \le K \epsilon_n$ at $n = 2$ when $\delta A = 0$ and $\delta q = 0$, while `Papers.arxiv_2102_12186.thm_coefbnds` proves the repaired bound $\|\delta c\|_2 \le 512 n^4 (\epsilon_q + \|\tilde c\|_2 (\epsilon_n + \epsilon_A))$ where $\tilde c = (c_0, \dots, c_{n-1}, 1)$.

3. **Eigenvalue extraction in Algorithm 3, Line 6 (`manuscript.tex:1582`, `arXiv:2102.12186v1`)**:
   In Algorithm 3 (`manuscript.tex:1582`), Line 6 prints $\lambda \gets d$ instead of $\lambda_i \gets d_i + p_i q_i^*$ (compare Algorithm 4, Line 12 at `manuscript.tex:1639`). When $p_i q_i^* \neq 0$, setting $\lambda_i \gets d_i$ omits the rank-one diagonal term even in exact arithmetic ($u = 0$). `Papers.arxiv_2102_12186.counterexample_algQRNoShift_literal_d` proves that literal Line 6 (`algQRNoShiftLiteralD`) violates backward stability at $u = 0$ on a $2 \times 2$ matrix with $A + p q^* = I_2$, while `algQRNoShift` and `Papers.arxiv_2102_12186.thm_qrunshift` establish componentwise backward stability for the repaired Line 6 assignment $\lambda_i \gets d_i + p_i q_i^*$.

4. **Iteration-count growth in Lemma 4.5 (`manuscript.tex:2963-2965`, `arXiv:2102.12186v1`)**:
   In Lemma 4.5 (`manuscript.tex:2963-2965`), the informal $\lesssim$ bounds $\|\delta A\| \lesssim \|A\| u$, $\|\delta p\| \lesssim \|p\| u$, and $\|\delta q\| \lesssim \|q\| u$ omit the polynomial dependence on the iteration count $k$ and dimension $n$ as well as the small-step hypothesis $(k + 1)^2 n^2 u \lesssim 1$. `Papers.arxiv_2102_12186.counterexample_lem_backstabiter_unbounded_k` proves on a $2 \times 2$ colleague matrix that no $k$-independent constant $K$ holds across all $k \in \mathbb{N}$ for $u > 0$, while `Papers.arxiv_2102_12186.lem_backstabiter` and `Papers.arxiv_2102_12186.lem_backstabiter_shifted` prove explicit quantitative bounds with $(k + 1)^2 n^2$ and $k n$ factors under $262144 (k + 1)^2 (n + 1)^2 u \le 1$.

## Source & Attribution

- **Title**: *A Provably Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague Matrices*
- **Author(s)**: Kirill Serkh, Vladimir Rokhlin
- **Copyright**: Copyright © 2021 Kirill Serkh, Vladimir Rokhlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12186 (`arXiv:2102.12186v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
