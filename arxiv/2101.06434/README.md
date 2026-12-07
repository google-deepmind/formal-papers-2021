# Symbol-Based Multigrid Analysis for Block-Circulant and Block-Toeplitz Systems (`arXiv:2101.06434`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Symbol-Based Analysis for Multigrid Methods for Block-Circulant and Block-Toeplitz Systems*
- **Author(s)**: Matthias Bolten, Marco Donatelli, Paola Ferrari, Isabella Furci
- **Copyright**: Copyright © 2022 Matthias Bolten, Marco Donatelli, Paola Ferrari, Isabella Furci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06434 (`arXiv:2101.06434v2`); DOI: https://doi.org/10.1137/21m1390554; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Summary

All declarations in `Papers/arxiv_2101_06434.lean` and `Papers/arxiv_2101_06434/*.lean` live inside `namespace Papers.arxiv_2101_06434` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Summary of the formalized sections relative to `file.tex` (`arXiv:2101.06434v2`, published 2022-03-01, DOI `10.1137/21m1390554`):

- **Section 2 (Algebraic TGM & V-Cycle Theory)**: Formalizes Theorem 2.1 (Ruge–Stüben two-grid convergence, with compiling counterexamples to the unguarded two-sided bound and sharp repaired theorems), the recursive Galerkin V-cycle iteration `mgmIterMatrix`, Napov–Notay Corollary 3.1 (repaired levelwise denominator/numerator formulation and 3-level counterexample), and Lemma 2.2 for damped Richardson smoothers.
- **Section 3 (Block-Toeplitz, Block-Circulant, Eigenvalue Continuity, Cutting Projectors)**: Formalizes ordered continuous eigenvalue functions for Hermitian symbols (Lemma 3.1), multilevel block-Toeplitz matrices, unitary Fourier diagonalization of block-circulant matrices, odd/even cutting matrices, and the coarse-grid Galerkin symbol identity for $\hat{\mathbf{f}}$.
- **Section 4 (Block-Circulant TGM & V-Cycle Optimality)**: Formalizes the single-zero spectral hypothesis (4.1), Conditions `(i)`–`(iii)` (with faithful eigenvector-branch Condition `(iii)`), sharp repaired Theorem 4.1 (`satisfiesApproxProperty_of_loewner_bound`, `satisfiesApproxProperty_of_quadratic_zero_and_vec_bound`, `satisfiesApproxProperty_of_quadratic_zero` for arbitrary $d \ge 1$ and arbitrary multiplicity of eigenvalue `1`, and `satisfiesApproxProperty_of_conditionIII_fin_one` for arbitrary-order scalar symbols) alongside a non-diagonal rotating-eigenvector order-4 counterexample to the literal $d \ge 2$ statement, Lemmas 4.3–4.4, Remark 4.5 and repaired Lemma 4.6 (with both scaling and non-normal counterexamples), Lemma 4.7 / repaired item 5 (with `(λ^{(1)})^2` sign counterexample), and repaired Lemma 4.8 / level-independent block-circulant V-cycle contraction (with non-normal counterexample).
- **Section 5 ($\mathbb{Q}_r$ Lagrangian FEM Multigrid)**: Formalizes the 1D $\mathbb{Q}_r$ FEM space, Galerkin stiffness matrix $K_n^{(r)}$, Lax–Milgram existence/uniqueness, generating symbol $\mathbf{f}_{\mathbb{Q}_r}(\theta)$ and Theorem 5.1 for all degrees $r \ge 1$ (including the $n^{-1} K_n^{(r)}$ scaling correction), scalar linear interpolation $\mathbf{p}_{L_r}$ (Lemma 5.2, uniform Gram positivity for all $r \ge 1$, even-$r$ idempotence, and an analytic proof of the odd-$r$ determinant formula $\det(\mathbf{p}_{L_{2m+1}}(\theta+\pi)\mathbf{p}_{L_{2m+1}}(\theta+\pi)^H) = e^{-2i\theta}(e^{i\theta}-1)^4 = 16\sin^4(\theta/2)$ for **all** $m \in \mathbb{N}$, upgrading the source text's numerical check in Section 5.4), and the geometric FEM projector $\mathbf{p}_{G_r}$ (Lemma 5.3, dilation determinant, Gram determinant formula, and Conditions `(i)`–`(ii)` for all $r \ge 1$), end-to-end TGM approximation and contraction bounds for both projectors across all $r \ge 1$, and end-to-end level-independent V-cycle contraction `< 1` for $r = 2$ with both linear interpolation and the geometric projector. In Section 5.5, Table 1 (`file.tex` lines 1808–1824) reports empirical Gauss–Seidel iteration counts for $a(x) \in \{1, x^2 + 1, e^x - 2x\}$, whereas the mathematical V-cycle convergence result for the 1D elliptic boundary-value problem in Section 5.1 with $r = 2$ is established analytically for Richardson smoothers in `FEMVCycle.lean` and `FEMVCycleContraction.lean`.
- **Section 6 (Multilevel Tensor-Product Extension)**: Formalizes multidimensional block-circulant symbols, Kronecker tensor-product prolongations $\mathbf{p}^{(m)}_{\mathbf{r}}$, multilevel Conditions `(i)`–`(iii)`, Lemmas 6.1–6.4, a 2D anisotropic counterexample to literal Lemma 6.5, and four sharp repaired multilevel Condition `(iii)` theorems (`6.5A`–`6.5C` and `m = 1`).

## Formalization Notes

All notes below record minor statement or proof discrepancies identified in `file.tex` (`arXiv:2101.06434v2`), each accompanied by a compiling standard-Lean-axioms counterexample under the stated source hypotheses and sharp repaired theorems preserving every downstream result.

1. **Theorem 2.1 (`file.tex` lines 181–197)**:
   - *Note*: The conclusion $\gamma \ge \alpha_{\mathrm{post}}$ uses non-surjectivity of $P$ ($k < n$, violated when $P = I_2$), and the denominator $(1 + \alpha_{\mathrm{pre}}/\gamma)^{-1}$ in the two-sided contraction bound requires either projected pre-smoothing (`SatisfiesProjectedPreSmoothing`) or $A$-adjoint post-smoothing (`SatisfiesPostSmoothing A (A⁻¹ * V_preᴴ * A) α_pre`) rather than plain pre-smoothing alone (even when $A > 0$, $\operatorname{rank}(P) = k < n$, and $V_{\mathrm{pre}}$ is $A$-self-adjoint).
   - *Counterexamples* (`TwoGridConvergence.lean`): `Papers.arxiv_2101_06434.exists_postSmoothing_gt_approx_surjective_fin_two`, `Papers.arxiv_2101_06434.exists_counterexample_tgm_preSmoothing_fin_two`.
   - *Repaired theorems* (`TwoGridConvergence.lean`): `le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty`, `hermitianOpNorm_tgmIterMatrix_le_of_preSmoothing`, `hermitianOpNorm_tgmIterMatrix_le_of_projectedPreSmoothing`, `hermitianOpNorm_tgmIterMatrix_le_of_adjointPostSmoothing`, `hermitianOpNorm_tgmIterMatrix_le_of_selfAdjoint`, `hermitianOpNorm_tgmIterMatrix_richardson_le`.

2. **Section 2.2 V-Cycle Bound (`file.tex` lines 235 and 240)**:
   - *Note*: Line 235 fixes the finest level $0$ inside the numerator $1 - \rho(\mathrm{TGM}(A_{n_0}, V_{n_0}^\nu, V_{n_0}^\nu, P_{n_0,k_0}))$ of $\min_\ell$ instead of using the level-$\ell$ contraction factor, and line 240 omits the conjugate-transpose $^H$ on the second factor $P_{n_\ell,k_\ell}$ in $\pi_{A_{n_\ell}}$.
   - *Counterexample* (`VCycleConvergence.lean`): `Papers.arxiv_2101_06434.exists_counterexample_vcycle_finest_numerator` (3-level hierarchy `Fin 3 → Fin 2 → Fin 1` with $\mathrm{TGM}_0 = 0$ and $\|\mathrm{MGM}_0\|_{A_0} = 6561/10000 > 0$).
   - *Repaired definitions & theorems* (`TwoGridDefs.lean`, `VCycleConvergence.lean`): `galerkinProjector`, `hermitianOpNorm_mgmIterMatrix_le`, `spectralRadius_mgmIterMatrix_le`.

3. **Theorem 4.1 (`file.tex` lines 503–518)**:
   - *Note*: Literal Theorem 4.1 assumes (4.1) and Conditions `(i)`–`(iii)` without a quadratic-zero order assumption or eigenvector-alignment condition between the rotating null-eigenvector $q_{\bar{\jmath}}(\theta)$ of $\mathbf{f}(\theta)$ and the eigenvalue-$1$ eigenspace of $\mathbf{s}(\theta)$. For $d = 2$ with $\mathbf{f}(\theta) = R(\theta - \theta_0)\,\mathrm{diag}((2 - 2\cos(\theta - \theta_0))^2, 1)\,R(\theta - \theta_0)^H$ (an order-$4$ zero at $\theta_0 = 2\pi / 3$ with rotating null-branch $R(\theta - \theta_0) q_0$) and $\mathbf{p}(\theta) = \mathrm{diag}((1 + e^{i(\theta - \theta_0)})^2, 1)$, all literal hypotheses (4.1) and `(i)`–`(iii)` hold — even with `1` a simple eigenvalue of $\mathbf{s}(\theta_0)$ and constant unit-eigenvector branch $w(\theta) = q_0 = [1, 0]^T$ giving $(1 - \mu(\theta))/\lambda_{\min}(\mathbf{f}(\theta)) \to 1 / 16$ — and $\mathcal{A}_{2^t}(\mathbf{f}) > 0$ for all $t \ge 1$, yet the $O(\theta - \theta_0)$ misalignment component along $[0, 1]^T$ prevents any uniform $\gamma > 0$ from satisfying the approximation property across dyadic levels. Uniform TGM approximation holds in full generality whenever $\mathbf{f}$ has a quadratic lower bound (`satisfiesApproxProperty_of_quadratic_zero`, for all $d \ge 1$ and arbitrary multiplicity of eigenvalue `1` of $\mathbf{s}(\theta_0)$) or in the scalar case $d = 1$ for arbitrary zero order (`satisfiesApproxProperty_of_conditionIII_fin_one`).
   - *Counterexample* (`CirculantTGMLemmas.lean`): `Papers.arxiv_2101_06434.exists_counterexample_tgmopt_order_four`.
   - *Repaired theorems* (`CirculantTGM.lean`, `CirculantTGMQuadratic.lean`): `satisfiesApproxProperty_of_loewner_bound`, `satisfiesApproxProperty_of_quadratic_zero_and_vec_bound`, `satisfiesApproxProperty_of_quadratic_zero`, `satisfiesApproxProperty_of_conditionIII_fin_one`.

4. **Lemma 4.6 (`file.tex` lines 950–961, 1038–1040)**:
   - *Note*: Lines 1038–1040 omit the factor $|\lambda_{\bar{\jmath}}|^2$ in the denominator (giving limit $c / |\lambda_{\bar{\jmath}}|^2$ rather than $c$ even when $d = 1$), and for $d \ge 2$ with non-normal $\mathbf{p}$ off-diagonal terms shift the eigenvalue ratio even when $|\lambda_{\bar{\jmath}}| = 1$.
   - *Counterexamples* (`CirculantConditionIII.lean`): `Papers.arxiv_2101_06434.exists_counterexample_lemma_condition_iii_scale`, `Papers.arxiv_2101_06434.exists_counterexample_lemma_condition_iii_nonnormal`.
   - *Repaired theorems* (`CirculantConditionIII.lean`): `tendsto_conditionIII_of_unitary_diagonal` (4.6A), `satisfiesSymbolConditionIII_of_rayleigh_zero` (4.6B).

5. **Lemma 4.7 (`file.tex` lines 1166, 1250, 1255)**:
   - *Note*: Item 5 and its proof write $(\lambda^{(1)})^2$ in place of $|\lambda^{(1)}|^2$; for purely imaginary $\lambda^{(1)} = 2i$, the literal line-1250 expression vanishes whereas $\hat{\mathbf{f}}(2\theta)/\mathbf{f}(\theta) \to \frac{1}{2}|\lambda^{(1)}|^2 + 2 = 4$.
   - *Counterexample* (`CirculantVCycleCoarse.lean`): `Papers.arxiv_2101_06434.exists_counterexample_lemma_properties_f_hat_f_sign`.
   - *Repaired theorems* (`CirculantVCycleCoarse.lean`): `satisfiesSingleZeroSymbol_coarseSymbol`, `exists_coarseSymbol_quadratic_zero`.

6. **Section 4.2 & Lemma 4.8 (`file.tex` lines 1070, 1135–1136, 1268–1285)**:
   - *Note*: Line 1070 omits $^H$ on the second $P_{n_\ell, k_\ell}$, line 1135 writes $\mathbf{p}(\theta)^H$ instead of $\mathbf{p}(\theta+\pi)^H$ in $Z_{2,2}(\theta)$, and for non-normal $d \ge 2$ symbols $\mathbf{p}$ the eigenvalue-ratio limit in Lemma 4.8 alone leaves $\|\pi_{A_n}\|_2$ unbounded across dyadic grid sizes.
   - *Counterexample* (`CirculantVCycle.lean`): `Papers.arxiv_2101_06434.exists_counterexample_vcycle_nonnormal`.
   - *Repaired theorems* (`CirculantVCycleProjector.lean`, `CirculantVCycle.lean`): `opNorm_vCycleSymbolProjector_le_of_bounds`, `exists_galerkinProjector_blockCirculant_bounded`, `hermitianOpNorm_mgmIterMatrix_blockCirculant_le`.

7. **Section 5.1 / Theorem 5.1 Scaling (`file.tex` lines 1340–1343)**:
   - *Note*: Lines 1340 and 1343 write $\{T_n(\mathbf{f})\}_n = \{n K_n^{(r)}\}_n$; under the 1D stiffness form $\int_0^1 u' v'\,dx$ on mesh width $h = 1/n$, $K_n^{(r)}$ scales like $n$, so $[T_n(\mathbf{f}_{\mathbb{Q}_r})]_- = n^{-1} K_n^{(r)}$.
   - *Witness* (`LagrangeSymbolSpectral.lean`): `Papers.arxiv_2101_06434.exists_femStiffness_scaling_discrepancy`.
   - *Repaired theorems* (`LagrangeStiffness.lean`, `LagrangeSymbolSpectral.lean`): `femStiffnessMatrix_inv_smul_eq_blockToeplitz_submatrix`, `lagrangeStiffnessSymbol_order_zero`.

8. **Section 5.2 Odd-Degree Block $A_3$ (`file.tex` lines 1453–1464)**:
   - *Note*: For odd $r = 2m + 1$, line 1453 writes $T_r(2 + 2\cos\theta) K^{\mathrm{Even}}_{r, (r+1)/2}$, whose last column is identically zero, whereas the explicitly displayed matrix $A_3$ (and its row-sum property in Section 5.2) is the top $r$ rows of $T_{r+1}(2 + 2\cos\theta) K^{\mathrm{Even}}_{r+1, (r+1)/2}$.
   - *Witness* (`LinearInterpSymbol.lean`): `Papers.arxiv_2101_06434.exists_linInterpMatA3_truncation_discrepancy`.
   - *Repaired theorems* (`LinearInterpSymbol.lean`): `linInterpMatA3_eq_submatrix_blockToeplitz_mul_downsamplingEven`, `toeplitzProjector_linInterpSymbol_eq`.

9. **Section 5.5 ($r = 2$) Gram Matrix (`file.tex` lines 1786–1789)**:
   - *Note*: Lines 1786–1789 write the $r = 2$ Gram matrix with constant off-diagonal entries $2$, whereas the wrap-around term $2e^{\pm 2i\theta}$ gives $\begin{bmatrix} 12 & 2 + 2e^{2i\theta} \\ 2 + 2e^{-2i\theta} & 12 \end{bmatrix}$ (equal to $4$ at $\theta = 0$), consistent with the general $r \times r$ formula on lines 1540–1546.
   - *Witness* (`LinearInterpGram.lean`): `Papers.arxiv_2101_06434.exists_linInterpSymbol_gram_two_discrepancy`.
   - *Repaired theorems* (`LinearInterpGram.lean`): `conjTranspose_linInterpSymbol_mul_self_add`, `posDef_linInterpSymbol_gram`.

10. **Section 5.3 Gram Determinant (`file.tex` lines 1691, 1696–1697)**:
    - *Note*: Lines 1691 and 1696–1697 write $\det(\mathbf{p}_{G_r}^H \mathbf{p}_{G_r}) = (\det \mathbf{p}_{G_r})^2$ without the modulus $|\cdot|^2$, yielding a non-real value (e.g. $-i/8$ at $r = 2, \theta = \pi/2$) in place of $|\det \mathbf{p}_{G_r}|^2 = (2 \pm 2\cos\theta)^{r+1} / 2^{r(r+1)}$.
    - *Witness* (`GeometricProjector.lean`): `Papers.arxiv_2101_06434.exists_geomProjectorSymbol_det_gram_discrepancy`.
    - *Repaired theorems* (`GeometricProjector.lean`): `det_conjTranspose_mul_geomProjectorSymbol`, `det_geomProjectorSymbol_add_pi_mul_conjTranspose`.

11. **Lemma 6.5 (`file.tex` lines 2001–2018)**:
    - *Note*: Literal Lemma 6.5 claims that 1D Condition `(iii)` along each coordinate guarantees the full multivariable Condition `(iii)` limit in Section 6. Whenever two 1D Condition `(iii)` limits differ ($c_1 \ne c_2$), the multivariable ratio has distinct directional limits along coordinate axes and does not converge.
    - *Counterexample* (`Multilevel.lean`): `Papers.arxiv_2101_06434.exists_counterexample_limit_s_multi_anisotropic`.
    - *Repaired theorems* (`Multilevel.lean`): `multilevelSymbolProjector_ratio_global_le` (6.5A), `multilevelSymbolProjector_ratio_eventually_le` (6.5B, uniform neighborhood bound sufficient for multilevel TGM optimality), `tendsto_multilevelSymbolProjector_ratio_zero` (6.5C), `satisfiesMultilevelSymbolConditionIII_fin_one`.

## Module Inventory

| Section | Module | Main Contents |
| :--- | :--- | :--- |
| Umbrella | [`Papers/arxiv_2101_06434.lean`](Papers/arxiv_2101_06434/) | Public re-export of all 30 modules |
| §2.1 | [`TwoGridDefs.lean`](Papers/arxiv_2101_06434/TwoGridDefs.lean) | `tgmIterMatrix`, `galerkinProjector`, smoothing & approximation predicates, Richardson smoothing |
| §2.1 | [`TwoGridConvergence.lean`](Papers/arxiv_2101_06434/TwoGridConvergence.lean) | Ruge–Stüben Theorem 2.1 counterexamples, three sharp repaired TGM convergence theorems, `Fin 2` witnesses |
| §2.2 | [`VCycleDefs.lean`](Papers/arxiv_2101_06434/VCycleDefs.lean) | `mgmIterMatrix`, Kato–Szyld oblique projection bound, Napov–Notay energy congruence |
| §2.2 | [`VCycleConvergence.lean`](Papers/arxiv_2101_06434/VCycleConvergence.lean) | Repaired Napov–Notay Corollary 3.1 (`hermitianOpNorm_mgmIterMatrix_le`, `spectralRadius_mgmIterMatrix_le`) and 3-level counterexample |
| §2.2 | [`VCycle.lean`](Papers/arxiv_2101_06434/VCycle.lean) | Lemma 2.2 (`hermitianOpNorm_galerkinProjector_richardson_nu_sq_le`, `hermitianOpNorm_galerkinProjector_richardson_sq_le`) and concrete `Fin 2` V-cycle witness |
| §3.1 | [`BlockToeplitz.lean`](Papers/arxiv_2101_06434/BlockToeplitz.lean) | Continuous ordered eigenvalues (Lemma 3.1), `blockToeplitz`, multilevel block-Toeplitz matrices |
| §3.1 | [`BlockCirculant.lean`](Papers/arxiv_2101_06434/BlockCirculant.lean) | Fourier grid points, block-DFT diagonalization, `blockCirculant`, spectral identities |
| §3.2 | [`CuttingProjector.lean`](Papers/arxiv_2101_06434/CuttingProjector.lean) | `downsamplingOdd`/`Even`, `circulantProjector`, `toeplitzProjector`, `coarseSymbol` |
| §4.1 | [`CirculantSymbolDefs.lean`](Papers/arxiv_2101_06434/CirculantSymbolDefs.lean) | Trigonometric polynomial symbols, `SatisfiesSingleZeroSymbol`, Conditions `(i)`–`(iii)` |
| §4.1 | [`CirculantAliasing.lean`](Papers/arxiv_2101_06434/CirculantAliasing.lean) | $2d \times 2d$ Fourier aliasing projection, Loewner equivalence, density-grid extension |
| §4.1 | [`CirculantConditionII.lean`](Papers/arxiv_2101_06434/CirculantConditionII.lean) | Lemmas 4.3 & 4.4 and Rayleigh residual estimates |
| §4.1 | [`CirculantTGM.lean`](Papers/arxiv_2101_06434/CirculantTGM.lean) | Repaired Theorem 4.1 (`satisfiesApproxProperty_of_loewner_bound`, `satisfiesApproxProperty_of_quadratic_zero_and_vec_bound`) |
| §4.1 | [`CirculantTGMQuadratic.lean`](Papers/arxiv_2101_06434/CirculantTGMQuadratic.lean) | Full quadratic-zero Theorem 4.1 (`satisfiesApproxProperty_of_quadratic_zero`) & arbitrary-order scalar Theorem 4.1 (`satisfiesApproxProperty_of_conditionIII_fin_one`) |
| §4.1 | [`CirculantTGMLemmas.lean`](Papers/arxiv_2101_06434/CirculantTGMLemmas.lean) | Non-diagonal rotating-eigenvector Theorem 4.1 order-4 counterexample & Remark 4.5 |
| §4.1 | [`CirculantConditionIII.lean`](Papers/arxiv_2101_06434/CirculantConditionIII.lean) | Lemma 4.6 counterexamples & sharp repaired eigenbranch Condition `(iii)` theorems |
| §4.2 | [`CirculantVCycleCoarse.lean`](Papers/arxiv_2101_06434/CirculantVCycleCoarse.lean) | Lemma 4.7 items 1–5 (`satisfiesSingleZeroSymbol_coarseSymbol`, `exists_coarseSymbol_quadratic_zero`) & sign discrepancy witness |
| §4.2 | [`CirculantVCycleProjector.lean`](Papers/arxiv_2101_06434/CirculantVCycleProjector.lean) | Fourier representation of `galerkinProjector` & uniform Repaired Lemma 4.8 symbol bound |
| §4.2 | [`CirculantVCycle.lean`](Papers/arxiv_2101_06434/CirculantVCycle.lean) | Non-normal counterexample to literal Lemma 4.8 & level-independent V-cycle contraction theorem |
| §5.1 | [`LagrangeFEMSpace.lean`](Papers/arxiv_2101_06434/LagrangeFEMSpace.lean) | Piecewise polynomial spaces $V_n^{(r)}, W_n^{(r)}$, Lagrange nodal basis $\phi_j^{n,r}$, partition of unity |
| §5.1 | [`LagrangeStiffness.lean`](Papers/arxiv_2101_06434/LagrangeStiffness.lean) | Galerkin stiffness matrix $K_n^{(r)}$, Lax–Milgram well-posedness, generating symbol $\mathbf{f}_{\mathbb{Q}_r}$ |
| §5.1 | [`LagrangeSymbolSpectral.lean`](Papers/arxiv_2101_06434/LagrangeSymbolSpectral.lean) | Theorem 5.1 for all $r \ge 1$, $r = 2$ closed form, scaling discrepancy witness |
| §5.2 | [`LinearInterpSymbol.lean`](Papers/arxiv_2101_06434/LinearInterpSymbol.lean) | `linInterpSymbol`, cutting blocks $A_1, A_2, A_3$, $A_3$ truncation discrepancy witness, global Toeplitz factorization |
| §5.2 | [`LinearInterpGram.lean`](Papers/arxiv_2101_06434/LinearInterpGram.lean) | Lemma 5.2, exact $r \times r$ Gram identity, $r = 2$ discrepancy witness, uniform Condition `(i)` positivity |
| §5.4 | [`LinearInterpSpectral.lean`](Papers/arxiv_2101_06434/LinearInterpSpectral.lean) | Even-$r$ idempotence $\mathbf{s}^2 = \mathbf{s}$, analytic odd-$r$ determinant formula for all $r = 2m + 1$, $r = 2$ spectral bounds |
| §5.3 | [`GeometricProjector.lean`](Papers/arxiv_2101_06434/GeometricProjector.lean) | Dyadic mesh nesting, `geomProjectorSymbol`, Lemma 5.3, dilation determinant, Gram discrepancy witness, Conditions `(i)`–`(ii)` |
| §5.4 | [`FEMOptimality.lean`](Papers/arxiv_2101_06434/FEMOptimality.lean) | End-to-end TGM approximation bounds and contraction `< 1` for $\mathbb{Q}_r$ FEM (`r ≥ 1`) |
| §5.5 | [`FEMVCycle.lean`](Papers/arxiv_2101_06434/FEMVCycle.lean) | Quadratic ($r = 2$) coarse self-similarity & uniform Galerkin projector bounds |
| §5.5 | [`FEMVCycleContraction.lean`](Papers/arxiv_2101_06434/FEMVCycleContraction.lean) | End-to-end level-independent V-cycle contraction `< 1` for $\mathbb{Q}_2$ FEM (`linInterpSymbol 2` & `geomProjectorSymbol 2`) |
| §6 | [`MultilevelDefs.lean`](Papers/arxiv_2101_06434/MultilevelDefs.lean) | Multilevel Kronecker symbols and multilevel Conditions `(i)`–`(iii)` |
| §6 | [`Multilevel.lean`](Papers/arxiv_2101_06434/Multilevel.lean) | Lemmas 6.1–6.4, anisotropic 2D counterexample to literal Lemma 6.5, and sharp repaired eigenbranch Condition `(iii)` theorems (`6.5A`–`6.5C`, `m = 1`) |
