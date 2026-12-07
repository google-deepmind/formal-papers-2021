# Formalization of *Estimating and increasing the structural robustness of a network*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Silvia Noschese and Lothar Reichel, *Estimating and increasing the structural robustness of a network* (`arXiv:2103.00247v2`, submitted `2021-02-27`, revised `2021-10-05`).

## Formalization Notes

All citations below refer to `paper.tex` (`arXiv:2103.00247v2`, revised `2021-10-05`).

---

### 1. Digit Transposition in Example 2.1 Spectral Impact

- **Source location**: Section 2, Example 2.1 (`paper.tex`, line 329).
- **Note**: For the $25 \times 25$ symmetric tridiagonal Toeplitz adjacency matrix `A` with unit off-diagonal weights ($\sigma = 1$), reducing the middle edge weights $a_{13,14}$ and $a_{14,13}$ (0-indexed `(12, 13)` and `(13, 12)`) by $\varepsilon = 0.1$ yields $\rho(A) = 2\cos(\pi/26) \approx 1.985418$ and $\rho(\widetilde{A}) \approx 1.973080$. Line 329 reports the relative spectral impact as
  $$s_{13,14}^{(\rho(A))} = 0.006241.$$
  However, both the exact eigenvalues and the paper's own rounded values give
  $$\frac{\rho(A) - \rho(\widetilde{A})}{\rho(A)} = \frac{1.985417748\ldots - 1.973079987\ldots}{1.985417748\ldots} \approx 0.00621419,$$
  which rounds to `0.006214`; the final two digits appear transposed (`41` for `14`).
- **Lean verification and enclosure** (`Papers/arxiv_2103_00247/NetworkExamples.lean`):
  - `ex21Matrix` is proved symmetric, irreducible, and loop-free (`isNetworkAdjMatrix_ex21Matrix`, `isSymm_ex21Matrix`, `isIrreducible_ex21Matrix`).
  - `symmSpectralImpact_ex21Matrix_mid_mem_Ioo` proves via certified rational Collatz–Wielandt bounds that
    $$\mathrm{symmSpectralImpact}\ \mathrm{ex21Matrix}\ 12\ 13\ (1/10) \in \left(\frac{62140}{10^7}, \frac{62145}{10^7}\right) = (0.0062140, 0.0062145).$$
  - `symmSpectralImpact_ex21Matrix_mid_lt_erratum` deduces strictly $\mathrm{symmSpectralImpact}\ \mathrm{ex21Matrix}\ 12\ 13\ (1/10) < 0.006241$.

---

### 2. One-Sided vs. Two-Sided Differentiability of $\rho(A + \varepsilon E)$ in Section 3.1

- **Source location**: Section 3.1 (`paper.tex`, lines 581–586).
- **Note**: Lines 581–586 write
  $$\rho(A + \varepsilon E) = \rho(A) + \varepsilon \frac{\mathbf{v}^T E \mathbf{u}}{\mathbf{v}^T \mathbf{u}} + O(\varepsilon^2) \qquad \text{for } |\varepsilon| \text{ sufficiently small},$$
  citing Wilkinson's perturbation expansion for simple eigenvalues. While the simple Perron eigenvalue branch $\lambda(\varepsilon)$ (satisfying $(A + \varepsilon E)\mathbf{u}(\varepsilon) = \lambda(\varepsilon)\mathbf{u}(\varepsilon)$ with $\lambda(0) = \rho(A)$) indeed satisfies this expansion for two-sided small $|\varepsilon|$, the *spectral radius* $\rho(A + \varepsilon E) = \max_{\mu \in \sigma(A + \varepsilon E)} |\mu|$ can fail to be differentiable from the left ($\varepsilon < 0$) when $A$ is a bipartite (2-periodic) irreducible network adjacency matrix, because $A$ also has the eigenvalue $-\rho(A)$ whose magnitude can dominate $\lambda(\varepsilon)$ for $\varepsilon < 0$. On $\varepsilon \ge 0$ (as chosen on line 600, "We let $\varepsilon > 0$"), nonnegativity makes $A + \varepsilon E$ entrywise nonnegative and Perron–Frobenius identifies $\rho(A + \varepsilon E) = \lambda(\varepsilon)$, so the right-hand expansion holds verbatim. Likewise, the sparsity-preserving structured perturbations in Sections 3.2 and 3.3 preserve nonnegativity of $A + \varepsilon E$ on a two-sided neighborhood of $\varepsilon = 0$, so both $\lambda(\varepsilon)$ and $\rho(A + \varepsilon E)$ have two-sided derivatives at $0$.
- **Lean counterexample and sharp formulations** (`Papers/arxiv_2103_00247/StructuredPerturbations.lean`):
  - `not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two` constructs the bipartite $2 \times 2$ symmetric, irreducible, loop-free network adjacency matrix $A = \mathrm{symmTridiagToeplitz}\ 2\ 1 = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$, proves `perronCondNumber A = 1`, proves that `Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A) = 1` for every $\varepsilon \in [-2, 0]$ (since $-1$ remains in the spectrum and the infinity operator norm stays $1$), and concludes
    $$\neg \mathrm{HasDerivAt}\ (\varepsilon \mapsto \rho(A + \varepsilon E))\ (\kappa(\rho(A)))\ 0.$$
  - The accurate positive-side and simple-branch statements are formalized as:
    - `exists_perronBranch_hasDerivAt_wilkinsonMatrix` (two-sided `HasDerivAt` for the simple Perron eigenvalue branch $\lambda(\varepsilon)$),
    - `hasDerivWithinAt_perronRoot_wilkinsonMatrix` (right derivative `HasDerivWithinAt` on $[0, \infty)$ for $\varepsilon \mapsto \rho(A + \varepsilon E)$),
    - `hasDerivAt_perronRoot_supportWilkinsonPerturb` (two-sided `HasDerivAt` for $S$-structured perturbations),
    - `hasDerivAt_perronRoot_tridiagToeplitzWilkinsonPerturb` (two-sided `HasDerivAt` for $\mathcal{T}$-structured perturbations).

## Source & Attribution

- **Title**: *Estimating and increasing the structural robustness of a network*
- **Author(s)**: Silvia Noschese, Lothar Reichel
- **Copyright**: Copyright © 2021 Silvia Noschese, Lothar Reichel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00247v2 (`arXiv:2103.00247v2`, submitted 2021-02-27, revised 2021-10-05); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper definitions, theorems, and helpers reside inside `namespace Papers.arxiv_2103_00247`.
- **Covered scope**: All mathematical definitions, theorems, propositions, remarks, sensitivity formulas, structured perturbation optimizations, analytical examples (`2.1`, `2.3`, `3.1`), and synthetic tridiagonal projection structural results across Sections 1–3 and Section 4.2 of `paper.tex`.
- **Out-of-scope empirical computations**:
  - **Section 2, Example 2.2** (`paper.tex`, lines 463–476): numerical spectrum plot on a MATLAB `rand`-generated `100 × 100` matrix; the general relative Hoffman–Wielandt / Bhatia Frobenius inequality (`sqrt_sum_sq_eigenvalues₀_sub_div_le_relFrobeniusDist`) and a concrete `3 × 3` witness exhibiting strictly smaller projected Perron root (`exists_symm_tridiag_perronRoot_proj_lt`) are formalized.
  - **Section 4.1** (Sections 4.1.1–4.1.3; `paper.tex`, lines 836–945) and **`Air500`-specific numerics in Section 4.2** (Sections 4.2.1–4.2.2; `paper.tex`, lines 946–995): MATLAB and Eigtool experiments on the external datasets `Air500` (`500 × 500`), `Airlines` (`235 × 235`), and `Enron` (`36692 × 36692`), which are not distributed with the arXiv source. In Section 4.2, all general mathematical results (`tridiagPart`, monotonicity `perronRoot_tridiagPart_le`, irreducibility preservation under weight reduction vs. disconnection upon edge removal, and Toeplitz projection mean preservation) are proved alongside a complete `3 × 3` asymmetric synthetic witness (`synthFin3Adj_properties`).
  - **Section 5** (`paper.tex`, lines 996–1003): narrative concluding remarks.
- **Statement discrepancies**: Two verified discrepancies in `paper.tex` (a digit transposition in Example 2.1 and a one-sided vs. two-sided differentiability subtlety for `ρ(A + ε E)` in Section 3.1) are documented with machine-checked counterexamples and exact amended results in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Paper references / lines | Lean module | Headline declarations |
|:--- |:--- |:--- |:--- |
| §1 & §2 (up to Prop. 1) | Sections 1–2, Eqs. (1)–(4), Remark 1 (lines 52–261) | [`NetworkRobustness.lean`](Papers/arxiv_2103_00247/NetworkRobustness.lean) | `IsNetworkAdjMatrix`, `perronRoot_le_of_edgeWeight_le`, `perronRoot_lt_of_edgeWeight_lt`, `sisVectorField`, `existsUnique_sis_solution_on_Ici`, `sis_exponential_decay_of_div_lt_inv_perronRoot`, `eigenvalueCondNumber`, `perronCondNumber`, `hasDerivAt_spectralImpact`, `hasDerivAt_symmSpectralImpact`, `perronRoot_pow_le_l2_opNorm_pow`, `l2_opNorm_pow_eq_perronRoot_pow_of_isSymm`, `pow_apply_eq_sum_weightedWalks`, `perronRoot_le_l2_opNorm_le_frobenius_norm` |
| §2 Symmetric tridiagonal Toeplitz | Section 2, Eq. (5), Proposition 1 (lines 263–315) | [`TridiagonalToeplitz.lean`](Papers/arxiv_2103_00247/TridiagonalToeplitz.lean) | `zeroDiagTridiag`, `tridiagToeplitz`, `symmTridiagToeplitz`, `isIrreducible_zeroDiagTridiag_iff`, `not_isIrreducible_zeroDiagTridiag_of_zero_edge`, `perronRoot_symmTridiagToeplitz`, `perronVec_symmTridiagToeplitz`, `symmTridiagPerronVec_lt_mid_of_odd`, `symmTridiagPerronVec_lt_mid_of_even`, `symmTridiagEdgeProd_lt_mid_of_even`, `symmTridiagEdgeProd_lt_mid_of_odd`, `charpoly_symmTridiagToeplitz` |
| §2 Facial masks & nonsymmetric Toeplitz | Section 2, Eqs. (6)–(7), Example 2.2, Proposition 2, Remark 2 (lines 383–505) | [`NonsymmTridiagonal.lean`](Papers/arxiv_2103_00247/NonsymmTridiagonal.lean) | `maskAdjMatrix`, `isIrreducible_maskAdjMatrix`, `tridiagToeplitzProj`, `zeroDiagTridiagToeplitzSubspace`, `frobenius_norm_sub_tridiagToeplitzProj_le_and_eq_iff`, `relFrobeniusDist`, `sqrt_sum_sq_eigenvalues₀_sub_div_le_relFrobeniusDist`, `exists_symm_tridiag_perronRoot_proj_lt`, `diag_inv_mul_tridiagToeplitz_mul_diag`, `perronRoot_tridiagToeplitz`, `perronVec_tridiagToeplitz`, `spectrum_complex_tridiagToeplitz_real_and_neg_paired`, `perronRoot_tridiagToeplitz_lt_symmetrized` |
| §3 Structured Wilkinson perturbations | Sections 3.1–3.3, Eqs. (8)–(10) (lines 533–828) | [`StructuredPerturbations.lean`](Papers/arxiv_2103_00247/StructuredPerturbations.lean) | `exists_nonneg_mulVec_eq_perronRoot_smul`, `exists_reducible_nonunique_perron_eigenvector`, `existsUnique_unit_perronVecs`, `perron_sensitivity_le_perronCondNumber`, `wilkinsonMatrix_attains_perronCondNumber`, `exists_perronBranch_hasDerivAt_wilkinsonMatrix`, `hasDerivWithinAt_perronRoot_wilkinsonMatrix`, `not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two`, `exists_perronCondNumber_gt`, `supportProj`, `supportWilkinsonPerturb`, `supportPerronCondNumber`, `hasDerivAt_perronRoot_supportWilkinsonPerturb`, `tridiagToeplitzWilkinsonPerturb`, `tridiagToeplitzPerronCondNumber_le_support_le_perron`, `hasDerivAt_perronRoot_tridiagToeplitzWilkinsonPerturb`, `tridiagToeplitzWilkinsonPerturb_symm_eq_uniform`, `intendedDomain_nonvacuity_section3` |
| §2 Ex. 2.1 & 2.3, §3.1 Ex. 3.1, §4.2 | Examples 2.1, 2.3, and 3.1; Sections 4.2.1–4.2.2 (lines 317–349, 507–531, 628–642, 946–995) | [`NetworkExamples.lean`](Papers/arxiv_2103_00247/NetworkExamples.lean) | `perronRoot_mem_Icc_of_pos_mulVec`, `ex21Matrix`, `symmSpectralImpact_ex21Matrix_mid_mem_Ioo`, `symmSpectralImpact_ex21Matrix_mid_lt_erratum`, `symmSpectralImpact_ex21Matrix_bdry_lt_mid`, `ex23Matrix`, `symmetrized_ex23Matrix_eq_ex21Matrix`, `edgeSensitivityCoeff_ex23Matrix_le_mid`, `ex23Matrix_firstOrder_impact`, `spectralImpact_ex23Matrix_mem_Ioo`, `ex31Matrix`, `ex31Circulant`, `spectrum_complex_ex31Circulant`, `wilkinsonMatrix_ex31Matrix_lt_bottomLeft`, `tridiagPart`, `tridiagPart_edge_reduce_isIrreducible_and_perronRoot_lt`, `not_isIrreducible_tridiagPart_edge_remove`, `synthFin3Adj_properties` |
| Umbrella export | Sections 1–3 & 4.2 | [`../arxiv_2103_00247.lean`](Papers/arxiv_2103_00247/) | Public re-export of all five modules |
