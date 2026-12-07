# New Public-Key Crypto-System EHT (`arXiv:2103.01147`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, algebraic decryption
identities, cryptanalytic lattice reductions, Lemma 1 (``), decryption failure
probability analysis, Kullback–Leibler divergence formulas, and asymptotic bounds from Alessandro
Budroni and Igor Semaev, *New Public-Key Crypto-System EHT* (`arXiv:2103.01147`).

All mathematical statements in `main.tex` are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical C
implementation timings and FrodoKEM benchmark tables (Section 7) as well as the experimental
simulation plot (Figure 1) are software/empirical measurements rather than formal mathematical
theorems and are outside the theorem scope.

## Source & Attribution

- **Title**: *New Public-Key Crypto-System EHT*
- **Author(s)**: Alessandro Budroni, Igor Semaev
- **Copyright**: Copyright © 2021 Alessandro Budroni, Igor Semaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01147 (`arXiv:2103.01147v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Correspondence

Every declaration lives in `namespace Papers.arxiv_2103_01147` and is re-exported by
`Papers/arxiv_2103_01147.lean`.

| Source section / item (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §2 Discrete normal `p_σ[a]` (`L51-55`, eq. `(2)`) | `Defs.lean` | `discreteGaussianPMF`, `discreteGaussianPMF_eq`, `truncatedDiscreteGaussian`, `sum_truncatedDiscreteGaussian` |
| §4.2, §4.5–4.7 Private/public key, encryption, decryption (`L71-101`, `L172-196`) | `Defs.lean` | `blockDiagT`, `EHTPrivateKey`, `EHTPrivateKey.publicKey`, `encrypt`, `EHTPrivateKey.decryptPreprocess_eq`, `EHTPrivateKey.decrypt_coord_eq`, `EHTPrivateKey.decrypt_candidate_residual`, `EHTPrivateKey.zero_noise_exact_recovery`, `ehtPrivateKey_nonvacuous` |
| §4.7–4.8 Log-likelihood & Euclidean ball test (`L191-207`, eqs. `(3)`–`(5)`) | `Defs.lean` | `logLikelihoodStat`, `contNormalLogTerm_eq`, `ballRadiusSq`, `contLogLikelihoodStat_pos_iff_ball` |
| §4.10 Lower-block-triangular variant (`L238-254`) | `Defs.lean` | `variantT`, `variantT_mulVec_apply`, `variant_decrypt_coord_eq` |
| §4.3 Method 1: sparse `±1` matrix (`L107-114`) | `MatrixConstructions.lean` | `sparseSignMatrix`, `sparseSignMatrix_row_sqNorm`, `sparseSignMatrix_sum_dotProduct_eq_zero` |
| §4.3 Method 2: projective plane (`L115-117`) | `MatrixConstructions.lean` | `projPlaneMatrix`, `projPlaneMatrix_card`, `projPlaneMatrix_row_sqNorm`, `projPlaneMatrix_dot_abs_eq_one`, `projPlaneOfField_order` |
| §4.3 Method 3: Walsh–Hadamard `C = P (I_r ⊗ H) Q` (`L119-136`) | `MatrixConstructions.lean` | `walshHadamard`, `walshHadamard_mul_self`, `walshHadamard_isHadamard`, `hadamardBlockDiag_reindex_prodComm`, `hadamardC_mul_transpose`, `hadamardC_row_sqNorm`, `hadamardC_row_orthogonal`, `hadamardC_inv_mod` |
| §4.4 Permutation `P*`, weak-key elimination, Tables 1–2 (`L140-169`) | `MatrixConstructions.lean` | `hadamardC_rowSupport_eq_iff`, `IsPStarSpec`, `pStar_no_weak_keys`, `exists_pStar_of_pow_two_le`, `exists_pStar_of_pow_two_dvd`, `tableP_weak_pairs`, `tablePStar_no_weak_pairs` |
| §6 Proposed parameters, Table 3 (`L439-460`) | `MatrixConstructions.lean` | `EHTParamSet`, `ehtLightA`–`ehtHighB`, `proposedParams_valid` |
| §5.1 Primal attack & covolume `q^m` (`L261-271`) | `Cryptanalysis.lean` | `qaryLattice_covolume`, `primal_recover_x`, `primal_elim_eq`, `primal_unparenthesized_eq_false`, `primalMatrixA'_mulVec_eq_zero`, `primalSubmatrixB_mulVec_eq_zero`, `primalSubmatrixB_lattice_covolume`, `primal_expected_sqNorm` |
| §5.2 Multiple encryptions (`L278-282`) | `Cryptanalysis.lean` | `multipleEncryptions_sampleMean_law` |
| §5.3.1–5.3.2 Equivalent/private key lattices (`L289-338`, eqs. `(6)`–`(7)`) | `Cryptanalysis.lean` | `eqKeyBarA`, `eqKey_barC_mul_barA`, `eqKey_barC_sqNorm_le`, `eqKey_lattice_covolume`, `privateKey_pair_eq`, `support_restricted_pair_eq`, `weakKey_collinear_span` |
| §5.3.4 Factorization `Ā = Ī R̄`, `L(t₂, ..., t_k)`, **Lemma 1** (``, `L374-427`) | `Cryptanalysis.lean` | `eqKeyBarA_eq_barI_mul_barR`, `barC_mul_barA_of_mul_barI`, `barC_mul_barI_iff_memLatticeL`, `latticeL_covolume`, `basicVector_memLatticeL`, `lemma_lattice_1`, `short_barC_collinear`, `lemma_lattice_1_nonvacuous` |
| §4.8 `χ²_k` acceptance, ball volume, union bounds & linear code (`L175`, `L208-218`) | `ProbabilityAnalysis.lean` | `acceptProb_eq_chiSquared`, `allCorrectProb_eq_pow`, `euclideanBall_volume_formula`, `euclideanBall_volume_div_q_pow`, `wrongAccept_union_bound`, `totalDecryptionFailure_union_bound`, `linearCode_codim_two_fraction` |
| Appendix 1 KL divergence, `k = O(1)`, covariance of `C e` (`L639-654`) | `ProbabilityAnalysis.lean` | `klDiv_uniform_eq_sum_log`, `gaussian_expected_log_q_density`, `asymptoticKRatio_tendsto`, `asymptoticKRatio_isBigO_one`, `law_C_mulVec_gaussian`, `covMatrix_C_mulVec_gaussian`, `hadamardC_mulVec_indep_gaussian` |

## Upstream Libraries Reused

This formalization builds directly on canonical mathematical carriers from `Mathlib` and `TauCeti`:

- `TauCeti.Probability.Distributions.DiscreteGaussian.Basic` (`discreteGaussianWeightReal`, `discreteGaussianMeasure`) for the discrete normal distribution on `ℤ`.
- `Mathlib.Combinatorics.Configuration` (`Configuration.ProjectivePlane`, `Configuration.ofField`) for finite projective planes.
- `Mathlib.LinearAlgebra.Matrix.HadamardMatrix` (`Matrix.IsHadamard`) and `Mathlib.LinearAlgebra.Matrix.Kronecker` (`⊗ₖ`) for the Walsh–Hadamard construction.
- `Mathlib.Algebra.Module.ZLattice.Basic` and `Mathlib.Algebra.Module.ZLattice.Covolume` (`IsZLattice`, `ZLattice.covolume`) for all cryptanalytic lattice covolumes.
- `TauCeti.Probability.Distributions.ChiSquared.Basic` and `TauCeti.Probability.Distributions.Gaussian.ChiSquared` (`chiSquaredMeasure`, `map_sum_sq_pi_gaussianReal`) for the `χ²_k` decryption acceptance probability.
- `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls` (`EuclideanSpace.volume_ball`) for the `k`-dimensional Euclidean ball volume.
- `TauCeti.InformationTheory.Coding.Basic` (`TauCeti.LinearCode`) for linear `𝔽_q`-codes.
- `Mathlib.InformationTheory.KullbackLeibler.Basic` (`InformationTheory.klDiv`) and `TauCeti.InformationTheory.KullbackLeibler.Finite` for discrete Kullback–Leibler divergence.
- `Mathlib.Probability.Distributions.Gaussian.Multivariate`, `TauCeti.Probability.Distributions.Gaussian.Affine`, and `TauCeti.Probability.Moments.Covariance` (`multivariateGaussian`, `covMatrix`) for the distribution and covariance of `C e`.

## Formalization Notes

1. **Missing parentheses in Section 5.1 (`main.tex:262`, `arXiv:2103.01147`)**: From
   $A_1 x - e_1 = y_1$, the text writes the intermediate step $x = A_1^{-1} e_1 + y_1$ without
   parentheses around $(e_1 + y_1)$, while immediately using the intended parenthesized identity
   $x = A_1^{-1}(e_1 + y_1)$ in the very next formula $A_2 A_1^{-1} e_1 - e_2 - y_2 + A_2 A_1^{-1} y_1 = 0$
   on the same line. The formalization proves the intended identity in
   `Papers.arxiv_2103_01147.primal_recover_x` and `primal_elim_eq`, and records a concrete
   compiling counterexample to the literal unparenthesized step in
   `Papers.arxiv_2103_01147.primal_unparenthesized_eq_false` (with prime $q = 5$, $A_1 = [2]$,
   $x = [3]$, $e_1 = [0]$, $y_1 = [1]$).
2. **Row-count bound in Section 5.1 (`main.tex:265`, `arXiv:2103.01147`)**: The primal-attack
   submatrix $B$ is formed by selecting $m$ rows from the $(kn - n) \times (kn + 1)$ matrix $A'$,
   which requires $m \le kn - n$ rather than the stated $m \le kn$. In `primalSubmatrixB` and
   `primalSubmatrixB_lattice_covolume`, this is formalized via an arbitrary row-selection
   embedding `sel : Fin m ↪ Fin r` (with $r = kn - n$).
3. **Kronecker factor order in Section 4.3, Method 3 (`main.tex:119-125`, `arXiv:2103.01147`)**:
   The prose writes $C = P (H \otimes I_r) Q$ alongside the explicit block-diagonal display
   $\mathrm{diag}(H, \dots, H) = I_r \otimes H$. Both matrices are permutation-similar by
   coordinate swap (`hadamardBlockDiag_reindex_prodComm`), so they define the same family of
   trapdoor matrices under secret permutations $P, Q$; we use the block-diagonal `I_r ⊗ H` to
   match the block-support analysis of Section 4.4 and Tables 1–2.
4. **Subscript order in Section 4.7 (`main.tex:194`, `arXiv:2103.01147`)**: Prose line 194 writes
   $t_{ij} a - z_{j + k(i - 1)}$, whereas equation `(3)` (`main.tex:192`) and `main.tex:203` write
   $t_{ji} a - z_{j + k(i - 1)}$ consistently with the indexing of $T$ in Section 4.2. The
   formalization follows equation `(3)`.
