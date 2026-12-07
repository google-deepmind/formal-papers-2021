# Eigenvalue Bounds for Double Saddle-Point Systems (`arXiv:2110.13328v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Susanne Bradley and Chen Greif, *Eigenvalue Bounds for Double Saddle-Point Systems* (`arXiv:2110.13328v2`, October 25, 2021; `bg22_tech_report.tex`; published version DOI: `10.1093/imanum/drac077`).

## Scope

- **Mathematical scope**: All compiled theorems, propositions, lemmas, corollaries, assumptions, tightness witnesses, and matrix-level PDE-constrained optimization (PDECO) models in Sections 1–5 are formalized (`Prop. 1`, `Lem. 1–3`, `Cor. 1–3`, `Thm. 1–4`, `Assump. 5`, `Thm. 6`, Cai et al. `D = E = 0` specialization, Section 2.3 tightness examples, distributed/boundary Poisson control operators, and an unconditional proof of the Pearson–Wathen `[1/2, 1]` Schur-complement bound). The Q1 finite-element mesh discretization assembly and MATLAB runtime plots of Section 5 are numerical experiments outside the algebraic/spectral matrix scope.
- **Upfront source discrepancies & repairs**: Three mathematical/proof-step discrepancies in the compiled source text—Lemma 2 (`(M + N)⁻¹ M` symmetry), the scalar factor `β` vs `β⁻¹` in the Section 5.2 expression for `(C S₁⁻¹ Cᵀ)⁻¹ E`, and the Section 2.2 proof assumptions on `K_{E=0}` inertia and `yᵀ Cᵀ C y` when `p < m` or `C` is rank-deficient—are repaired cleanly and accompanied by verified Lean counterexamples, alongside minor notation typos (including missing tildes in Corollary 3). See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Eigenvalue Bounds for Double Saddle-Point Systems*
- **Author(s)**: Susanne Bradley, Chen Greif
- **Copyright**: Copyright © 2021 Susanne Bradley, Chen Greif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13328v2 (`arXiv:2110.13328v2`, submitted October 25, 2021); arXiv math.NA; journal publication DOI: https://doi.org/10.1093/imanum/drac077
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Summary | Source Correspondence |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2110_13328/Defs.lean) | Block matrices (`saddleK`, `saddleK0`, `saddleK₂`, `saddleKE0`), Schur complements (`schur1`, `schur2`), exact/inexact preconditioners (`precondM`, `approxPrecondM`), `HasSpectralEquiv`, block extrema (`minEig`, `maxEig`, `minSing`, `maxSing`), and characteristic cubic polynomials | Sec. 1–4 (`(1)`–`(3)`, `(5)`–`(6)`, `(10)`, `(16)`, `(19)`, `(28)`–`(33)`) |
| [`Inertia.lean`](Papers/arxiv_2110_13328/Inertia.lean) | Block-`LDLᵀ` factorization, Proposition 1, Lemma 1, `E = 0` full-rank inertia, Corollary 1, degenerate cubic root, `modelCubicPoly` & `precCubicPoly` root separation | Sec. 2.1, Sec. 3 (`Prop. 1`, `Lem. 1`, `Cor. 1`, Eq. `(24)`) |
| [`UnpreconditionedBounds.lean`](Papers/arxiv_2110_13328/UnpreconditionedBounds.lean) | Silvester–Wathen `2 × 2` negative upper bound + Cauchy interlacing, Rayleigh-quotient extremal bounds, `z`-eliminated lower positive bound, Theorem 1, Corollary 2, and Section 2.3 tightness witnesses | Sec. 2.2–2.3 (`Thm. 1`, `Cor. 2`, Sec. 2.3) |
| [`PreconditionedInertia.lean`](Papers/arxiv_2110_13328/PreconditionedInertia.lean) | Split-preconditioning similarity bridge (`splitPrecondK`), orthogonal-complement & Schur-congruence proof of Theorem 2, and Lemma 2 disproof + repaired symmetrized bound | Sec. 3.1–3.2 (`Thm. 2`, `Lem. 2`) |
| [`PreconditionedBounds.lean`](Papers/arxiv_2110_13328/PreconditionedBounds.lean) | Exact characteristic-polynomial factorization for Theorem 3 (`D = 0`) and `D = E = 0` (Cai et al. Theorem 2.2), plus unconditional proof of Theorem 4 (`D, E ≥ 0`, without rank assumptions) | Sec. 3.2 (`Thm. 3`, `Thm. 4`, Cai et al. `Thm. 2.2`) |
| [`InexactPreconditionedBounds.lean`](Papers/arxiv_2110_13328/InexactPreconditionedBounds.lean) | Normalized approximate blocks (`approxSplitPrecondK`), spectral ratios `etaD`/`etaE`, Lemma 3, Theorem 6, and Corollary 3 | Sec. 4 (`Assump. 5`, `Lem. 3`, `Thm. 6`, `Cor. 3`) |
| [`PDECOApplications.lean`](Papers/arxiv_2110_13328/PDECOApplications.lean) | Distributed & boundary Poisson control models, unconditional Pearson–Wathen `[1/2, 1]` equivalence, intended-domain joint non-vacuity witnesses, and Section 2.2 counterexamples | Sec. 5 (`(34)`–`(40)`), Sec. 2.2 & non-vacuity |

## Source-to-Lean Correspondence

- **Solvability & Inertia (Section 2.1)**: `saddleK_eq_ldlt`, `prop1_necessary_i`, `prop1_necessary_ii`, `prop1_necessary_iii`, `prop1_sufficient`, `prop1_solvability`; `lem1_posInertia_saddleK`, `lem1_negInertia_saddleK`, `lem1_inertia_saddleK`; `cor1_cubicPoly_roots`.
- **Unpreconditioned Bounds & Tightness (Sections 2.2–2.3)**: `thm_bounds_unprec`, `cor_bounds_unprec2`, `cor_bounds_unprec2_of_hasFullRowRank`, `tightness_unprec_one_by_one`, `tightness_unprec_neg_upper`, `tightness_unprec_pos_lower`.
- **Preconditioned Inertia & Lemma 2 (Sections 3.1–3.2)**: `thm_inertia_precond` (`thm_inertia_precond_eigenvalues`, `thm_inertia_precond_charpoly`); `lem2_counterexample_not_isSymm`, `lem2_symmetrized_posSemidef_le_one`.
- **Exact Preconditioned Bounds (Section 3.2)**: `thm_bounds_prec_d0` (`D = 0`, arbitrary rank of `C`), `thm_bounds_prec_d0_e0` (`D = E = 0`, Cai et al. Theorem 2.2), and `thm_bounds_prec` (covers both `D ≠ 0, E = 0` and `D, E ≠ 0` without rank assumptions).
- **Inexact Preconditioned Bounds (Section 4)**: `HasSpectralEquiv`, `etaD`, `etaE`, `lem_blockBounds`, `thm_inexact_precon_bounds`, `cor_inexact_precon_bounds_d0`, `cor_inexact_precon_bounds_e0`, `cor_inexact_precon_bounds_de0`.
- **PDECO Models & Joint Witnesses (Section 5)**: `pdecoDistK_charpoly_eq_flip`, `pdecoDist_unprec_bounds`, `pdecoDist_exactPrecond_bounds`, `pearsonWathen_spectralEquiv`, `pdecoDist_inexactPrecond_bounds`, `pdecoBnd_unprec_bounds`, `pdecoBnd_exactPrecond_bounds`, `exists_doubleSaddle_joint_witness`, and `pdecoDist_fin2_witness`.

## Formalization Notes

This section records mathematical and typographical discrepancies observed while formalizing Susanne Bradley and Chen Greif, *Eigenvalue Bounds for Double Saddle-Point Systems* (`arXiv:2110.13328v2`, October 25, 2021; `bg22_tech_report.tex`), along with the verified Lean counterexamples and repaired formulations proved under standard Lean axioms in `Papers.arxiv_2110_13328`.

### 1. Statement and Proof Discrepancies with Verified Counterexamples

#### 1.1 Lemma 2: Symmetry of `(M + N)⁻¹ * M` (`bg22_tech_report.tex:653-656`)

- **Compiled source statement**: Lemma 2 states that if `M` and `N` are symmetric positive semidefinite matrices such that `M + N` is positive definite, then `(M + N)⁻¹ M` is symmetric positive semidefinite with all eigenvalues in `[0, 1]` (citing Horn & Johnson, *Matrix Analysis*, 1985, Theorem 7.7.3).
- **Discrepancy**: Because `(M + N)⁻¹` and `M` need not commute, `(M + N)⁻¹ M` is generally not symmetric (and hence not symmetric positive semidefinite). Note also that Horn & Johnson (1985, Theorem 7.7.3) characterizes the Loewner order `M ≤ M + N` rather than symmetry of the unsymmetric product `(M + N)⁻¹ M`.
- **Lean counterexample**: `lem2_counterexample_not_isSymm` ([`PreconditionedInertia.lean`](Papers/arxiv_2110_13328/PreconditionedInertia.lean)) constructs on `Fin 2` the matrices
  `M = diag(1, 0)` and `N = [[1, 1], [1, 2]]`, verifying `M.PosSemidef`, `N.PosSemidef`, `(M + N).PosDef`, and `¬ ((M + N)⁻¹ * M).IsSymm` (since `((M + N)⁻¹ * M) 0 1 = 0 ≠ -1 / 3 = ((M + N)⁻¹ * M) 1 0`).
- **Repaired formulation**: The valid symmetric matrix is the congruent matrix `S = (M + N)^{-1/2} M (M + N)^{-1/2}`, which is symmetric positive semidefinite (`0 ≤ S ≤ I`), shares the exact characteristic polynomial (splitting over `ℝ`) and spectrum of `(M + N)⁻¹ M`, and has all eigenvalues in `[0, 1]` (`lem2_symmetrized_posSemidef_le_one`).

#### 1.2 Section 5.2: Scalar Factor in `(C S₁⁻¹ Cᵀ)⁻¹ E` (`bg22_tech_report.tex:1179`)

- **Compiled source expression**: For the reordered distributed Poisson control system `K_flip` (`A = β M`, `B = -M`, `C = K`, `D = 0`, `E = M`, with `0 < β`), Section 5.2 writes
  `(C S₁⁻¹ Cᵀ)⁻¹ E = β (K M⁻¹ K)⁻¹ M`.
- **Discrepancy**: Since `S₁ = B A⁻¹ Bᵀ = (-M)(β M)⁻¹(-M) = β⁻¹ M`, we have `C S₁⁻¹ Cᵀ = K (β⁻¹ M)⁻¹ Kᵀ = β K M⁻¹ K`, and inverting gives `(C S₁⁻¹ Cᵀ)⁻¹ E = β⁻¹ (K M⁻¹ K)⁻¹ M`. The factor is `β⁻¹`, not `β`.
- **Lean counterexample and repair**: `pdecoDist_etaE_mat_eq` ([`PDECOApplications.lean`](Papers/arxiv_2110_13328/PDECOApplications.lean)) proves `(K * (β⁻¹ • M)⁻¹ * Kᵀ)⁻¹ * M = β⁻¹ • (K * M⁻¹ * K)⁻¹ * M` for arbitrary `M.PosDef`, `K.PosDef`, and `β ≠ 0`; `pdecoDist_etaE_mat_counterexample` refutes the literal `β` factor on `Fin 1` with `M = 1`, `K = 1`, and `β = 1 / 4`.

#### 1.3 Section 2.2: Inertia of `K_{E=0}` and `yᵀ Cᵀ C y` Inequality (`bg22_tech_report.tex:432, 473`)

- **Compiled source proof steps**: In the proof of the lower bound on positive eigenvalues in Theorem 1:
  1. Line 432 states that `K` and `K_{E=0}` have the same inertia by Theorem 2 (Theorem 2 assumes full row rank of `B` and `C`, whereas Theorem 1 allows rank-deficient `B, C`).
  2. Line 473 bounds `yᵀ Cᵀ C y ≥ (σ_min^C)² yᵀ y` for `y ∈ ℝ^m` (`C ∈ ℝ^{p × m}`).
- **Discrepancy**:
  1. When `C` is rank-deficient, `K_{E=0}` is singular (`nullity ≠ 0`) even when `S₂ = E + C S₁⁻¹ Cᵀ` is positive definite, so `K_{E=0}` need not have the inertia `(n + p, m, 0)` of `K`.
  2. Whenever `p < m` (the generic rectangular case within the standing assumption `n ≥ m ≥ p` at line 82), `ker(C)` has dimension at least `m - p ≥ 1`, so nonzero vectors `y ∈ ker(C)` satisfy `yᵀ Cᵀ C y = 0 < (σ_min^C)² yᵀ y` even when `C` has full row rank (`σ_min^C > 0`).
- **Lean counterexamples and unconditional proof**:
  - `saddleKE0_inertia_counterexample` ([`PDECOApplications.lean`](Papers/arxiv_2110_13328/PDECOApplications.lean)) constructs on `Fin 1` with `A = B = E = 1` and `C = D = 0` a system satisfying all standing assumptions (`A, S₁, S₂` SPD, `D, E` PSD, `K` invertible with `nullity = 0`) while `(saddleKE0 A B C D).nullity ≠ 0`.
  - `unprec_pos_lower_ker_C_counterexample` ([`PDECOApplications.lean`](Papers/arxiv_2110_13328/PDECOApplications.lean)) verifies on `C = !![1, 0]` (`C.HasFullRowRank`, `0 < minSing C`) and `y = ![0, 1] ≠ 0` that `y ⬝ᵥ (Cᵀ * C) *ᵥ y = 0 < minSing C ^ 2 * (y ⬝ᵥ y)`.
  - `thm1_pos_lower` and `thm_bounds_unprec` ([`UnpreconditionedBounds.lean`](Papers/arxiv_2110_13328/UnpreconditionedBounds.lean)) hold unconditionally without rank assumptions by handling `minSing C = 0` via `cubicMidRoot_eq_zero_of_c_zero` (`p⁺_min = 0`) and, when `0 < minSing C`, eliminating `x` and `y` in favor of `z ∈ ℝ^p` where `‖Cᵀ z‖₂ ≥ σ_min^C ‖z‖₂` holds unconditionally.

### 2. Typographical and Notation Notes

- **Corollary 3 (`bg22_tech_report.tex:992`)**: The first bullet (`D = 0, E ≠ 0`) writes `M^{-1/2} K M^{-1/2}` without tildes, whereas the corollary applies to the approximate preconditioner `M̃^{-1/2} K M̃^{-1/2}` (compare Theorem 6 at line 960 and Figure 3 at line 1173; for the exact preconditioner `M`, Theorem 3 provides tighter bounds independent of `αᵢ, βᵢ, η_E`). `cor_inexact_precon_bounds_d0`, `cor_inexact_precon_bounds_e0`, and `cor_inexact_precon_bounds_de0` ([`InexactPreconditionedBounds.lean`](Papers/arxiv_2110_13328/InexactPreconditionedBounds.lean)) are stated on `approxPrecondM` and `approxSplitPrecondK`.
- **Section 1 notation table (`bg22_tech_report.tex:195`)**: The `E` row prints `μ_i^D` instead of `μ_i^E` in the notation column.
- **Section 2.2 block-inverse formula (`bg22_tech_report.tex:404-420`)**: The `(1, 2)` and `(2, 1)` blocks of `K⁻¹` and the factors at lines 414 and 419 omit or swap the transpose on `C̄ = [0, C]` (`C̄ᵀ` vs `C̄`).
- **Section 5 boundary-control objective (`bg22_tech_report.tex:1055`)**: The boundary norm `‖g‖_{L_2(∂Ω)}²` is printed as `‖g‖_{L_2(Ω)}²`, and Figures 2 and 3 are mistakenly prefixed with `"Section"` (rendering as `"Section 2"` and `"Section 3"`) at lines 1131 and 1177.
