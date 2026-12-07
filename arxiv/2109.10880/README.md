# Generalized T-Product Tensor Bernstein Bounds (`arXiv:2109.10880v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shih Yu Chang and Yimin Wei, *"Generalized T-product Tensor Bernstein Bounds"* (`arXiv:2109.10880v2`, compiled source `TProd_Major_Ind_v3.tex`).

## Source & Attribution

- **Title**: *Generalized T-product Tensor Bernstein Bounds*
- **Author(s)**: Shih Yu Chang, Yimin Wei
- **Copyright**: Copyright © 2021 Shih Yu Chang, Yimin Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10880 (`arXiv:2109.10880`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2109_10880` and are exported via the root module [`Papers/arxiv_2109_10880.lean`](Papers/arxiv_2109_10880/).
- **Zero `sorry`s, standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with zero new or imported megatheorems or conjecture axioms. All cited prerequisites (including Aubrun's non-asymptotic GUE right-tail inequality, Hirschman's complex-strip interpolation theorem, Hiai–König–Tomamichel's log-majorization approximation lemma, and tensor Lie–Trotter formulas) are proved inside the workspace under standard Lean axioms.
- **Repaired statements and formalized counterexamples**: Every compiled definition, lemma, and theorem (all 28 labeled items in `TProd_Major_Ind_v3.tex`) is proved in sharp/repaired form. Where the source preprint contains typographical slips, omitted regularity/monotonicity/convergence hypotheses, dimension conflations between `N` and `m`, or mutually inconsistent simultaneous GUE and subexponential assumptions, [Formalization Notes](#formalization-notes) documents each discrepancy and [`ErrataWitnesses.lean`](Papers/arxiv_2109_10880/ErrataWitnesses.lean) proves both standard-Lean-axioms counterexamples to the literal printed misstatements and nontrivial `m = 2, p = 2, N = 2` joint non-vacuity witnesses for the repaired §4.1–4.3 theorems.

## Module Architecture

| Module | Summary of Contents |
| :--- | :--- |
| [`TProdCore.lean`](Papers/arxiv_2109_10880/TProdCore.lean) | `Tensor3D`, `bcirc`, `unfold`/`fold`, `tProd`, `tIdentity`, `tTranspose`/`tConjTranspose`, `IsTPSD`/`IsTPD`, `tLe`, Kronecker DFT `kronDFT`, and TPD/TPSD frequency-block equivalences |
| [`SymmetricGauge.lean`](Papers/arxiv_2109_10880/SymmetricGauge.lean) | Symmetric gauge continuity, zero/pos dichotomy, Fan dominance, `symmetricGauge_holder`, `StrongLogMajorizedBy`, and convex majorization transfer |
| [`LogMajorizationApprox.lean`](Papers/arxiv_2109_10880/LogMajorizationApprox.lean) | Strict-positivity approximation lemma for strong log-majorization (`exists_pos_strongLogMajorized_seq`) |
| [`IntegralAverage.lean`](Papers/arxiv_2109_10880/IntegralAverage.lean) | Extended geometric-mean integral `expIntegralLog`, simultaneous convex-combination integral approximation, and Bochner symmetric-gauge inequalities |
| [`TProdSpectral.lean`](Papers/arxiv_2109_10880/TProdSpectral.lean) | `sliceTrace` and `spectralTrace` properties, `tBlockEigVec`/`tEigVec`, `tEigMax`/`tEigMin`, `tDet`, and `tEigenDecomp_complex`/`tEigenDecomp_real` |
| [`TProdVariational.lean`](Papers/arxiv_2109_10880/TProdVariational.lean) | `freqVec` Parseval identities, T-product Courant–Fischer theorems, and Stiefel trace sum characterizations |
| [`HirschmanStrip.lean`](Papers/arxiv_2109_10880/HirschmanStrip.lean) | Hirschman strip probability kernels `hirschmanBeta`, `hirschmanBetaZero`, `θ → 0⁺` convergence, and scalar/matrix strip interpolation |
| [`TProdNorms.lean`](Papers/arxiv_2109_10880/TProdNorms.lean) | Cyclic shift automorphism, block-circulant closure of `tPow`/`tExp`/`tCfc`/`tLog`/`tRpow`/`tAbs`/`tCpow`, and determinant identities |
| [`GueTail.lean`](Papers/arxiv_2109_10880/GueTail.lean) | Non-asymptotic GUE eigenvalue/singular-value right-tail bounds, `IsGUETensorEnsemble`, marginal slice law, and product-space existence |
| [`UnitarilyInvariantNorm.lean`](Papers/arxiv_2109_10880/UnitarilyInvariantNorm.lean) | `tSingVec`, `tSingMax`, `tUINorm`, `kyFanGaugeSeminorm`/`tKyFanNorm`, `tOpNorm`, and `schattenGaugeSeminorm`/`tSchattenNorm` |
| [`AntisymProduct.lean`](Papers/arxiv_2109_10880/AntisymProduct.lean) | Antisymmetric Kronecker compound `tCompound`, exterior-power isomorphism, multiplicative/power/complex-power/norm identities |
| [`LieTrotter.lean`](Papers/arxiv_2109_10880/LieTrotter.lean) | Normed-algebra and T-product Lie–Trotter product formulas (`tProd_lieTrotter`) and `θ → 0⁺` product-power limit |
| [`MajorizationIntegralThms.lean`](Papers/arxiv_2109_10880/MajorizationIntegralThms.lean) | Measurability and convex bridges together with integral-average weak and strong majorization equivalences |
| [`WeakLogMajorizationIntegral.lean`](Papers/arxiv_2109_10880/WeakLogMajorizationIntegral.lean) | Weak log-majorization integral-average forward theorems (`MonotoneOn` repair and `[0, ∞)` continuous version) |
| [`WeakLogMajorizationEquiv.lean`](Papers/arxiv_2109_10880/WeakLogMajorizationEquiv.lean) | Converse implications and three-way equivalences for weak log-majorization with integral average |
| [`StrongLogMajorizationIntegral.lean`](Papers/arxiv_2109_10880/StrongLogMajorizationIntegral.lean) | Lemma 6 helpers and strong log-majorization integral-average forward theorems over `[RCLike 𝕜]` |
| [`StrongLogMajorizationEquiv.lean`](Papers/arxiv_2109_10880/StrongLogMajorizationEquiv.lean) | Converse implications and three-way equivalences for strong log-majorization with integral average |
| [`RCLikeTensorBridge.lean`](Papers/arxiv_2109_10880/RCLikeTensorBridge.lean) | `hirschmanMeasure`/`hirschmanMeasureZero`, `tToComplex`, `tCpow_toComplex`, and spectral `[RCLike 𝕜]` transfer bridges |
| [`KyFanInequalities.lean`](Papers/arxiv_2109_10880/KyFanInequalities.lean) | T-singular value addition weak majorization, Ky Fan `k`-norm product/sum inequalities, and polynomial TPSD bounds |
| [`GueMoments.lean`](Papers/arxiv_2109_10880/GueMoments.lean) | `tEigMaxComplex`, `psiTail`, `phiTail`, and expectation bounds for `λ_max(exp(γ X))` and `σ_max(X)` under `IsGUETensorEnsemble` |
| [`SubexpBernstein.lean`](Papers/arxiv_2109_10880/SubexpBernstein.lean) | Subexponential Loewner MGF bound, GUE/subexponential inconsistency disproof, and Ky Fan MGF expectation bounds |
| [`HirschmanCompound.lean`](Papers/arxiv_2109_10880/HirschmanCompound.lean) | Determinant invariance, compound Hirschman strip bound, and pre-limit strong log-majorization norm inequalities |
| [`MultivariateNorm.lean`](Papers/arxiv_2109_10880/MultivariateNorm.lean) | Multivariate T-product tensor norm inequalities (`θ → 0⁺` limit) over `ℂ`, `[RCLike 𝕜]`, and `ℝ` |
| [`KyFanTailBounds.lean`](Papers/arxiv_2109_10880/KyFanTailBounds.lean) | Deterministic Hirschman–Young bound and repaired §4.1 Ky Fan `k`-norm polynomial tail bounds (`prob_tKyFanNorm_tCfc_poly_sum_le_sharp`) |
| [`TensorBernsteinBounds.lean`](Papers/arxiv_2109_10880/TensorBernsteinBounds.lean) | Repaired §4.2 GUE extreme T-eigenvalue Bernstein bounds (`prob_tEigMaxComplex_sum_gue_le_sInf`, `prob_tEigMinComplex_sum_gue_le_sInf`) and §1/§4.3 subexponential generalized tensor Bernstein bounds |
| [`ErrataWitnesses.lean`](Papers/arxiv_2109_10880/ErrataWitnesses.lean) | Standard-Lean-axioms counterexamples for compiled discrepancies and nontrivial `m = 2, p = 2, N = 2` joint non-vacuity witnesses |

## Source Correspondence (`TProd_Major_Ind_v3.tex`)

| Paper Item | Section / Line | Principal Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 1.1 (Generalized T-product Tensor Bernstein Bound, restatable §1 & §4.3) | §1, L148–172 | `prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf`, `not_joint_hypotheses_generalized_tensor_bernstein`, `exists_joint_witness_kyFan_and_subexp` |
| Theorem 1 (TPD/TPSD frequency-block relation) | §2.1, L296–306 | `isTPSD_complex_iff_freq`, `tensor_psd_iff_freq`, `isTPD_complex_iff_freq`, `tensor_pd_iff_freq` |
| Lemma 1 (T-product trace properties) | §2.1, L318–338 | `sliceTrace_linear_comb`, `spectralTrace_linear_comb`, `sliceTrace_tTranspose`, `spectralTrace_tTranspose`, `sliceTrace_tProd_comm`, `spectralTrace_tProd_comm` |
| Theorem 2 (Symmetric T-eigenvalue decomposition) | §2.1, L393–403 | `tEigenDecomp_complex`, `tEigenDecomp_real`, `isTPD_iff_tEigVec_pos`, `isTPSD_iff_tEigVec_nonneg` |
| Theorem 3 (Courant–Fischer for T-product tensors) | §2.1, L437–448 | `courantFischer_tProd_max_min`, `courantFischer_tProd_min_max`, `courantFischer_tProd_global_max_min`, `courantFischer_tProd_global_min_max` |
| Theorem 4 (Extreme T-eigenvalues sum representation) | §2.1, L489–509 | `stiefel_trace_max_sum_tBlockEigVec`, `stiefel_trace_min_sum_tBlockEigVec` |
| Lemma 2 (Hölder inequality for gauge functions) | §2.2, L611–619 | `symmetricGauge_holder_two`, `symmetricGauge_holder_finset`, `symmetricGauge_holder` |
| Lemma 3 (Antisymmetric Kronecker product properties) | §2.3, L681–695 | `tCompound_transpose`, `tCompound_mul`, `continuous_tCompound`, `posSemidef_tCompound`, `tCompound_tRpow`, `abs_tCompound`, `tCompound_tCpow`, `l2_opNorm_tCompound` |
| Lemma 4 (Convex majorization preservation; Hiai Lemma 1) | §3.1, L765–769 | `majorizedBy_weaklySubmajorizedBy_comp_convex`, `weaklySubmajorizedBy_comp_convex_monotone`, `isWeaklyMajorizedBy_comp_convex_monotone` |
| Lemma 5 (Positive log-majorization approximation; Hiai Lemma 12) | §3.1, L773–781 | `exists_pos_strongLogMajorized_seq` |
| Theorem 5 (Weak majorization with integral average) | §3.2, L797–808 | `weakSubmajorized_integral_tUINorm_le`, `weakSubmajorized_integral_iff_forall_tUINorm` |
| Theorem 6 (Strong majorization with integral average) | §3.2, L848–859 | `majorized_integral_tUINorm_le`, `majorized_integral_iff_forall_tUINorm` |
| Theorem 7 (Weak log-majorization with integral average) | §3.3, L898–916 | `weakLogMajorized_integral_iff`, `weakLogMajorized_integral_iff_forall_tUINorm_le`, `weakLogMajorized_integral_iff_forall_tUINorm_add_le`, `refutes_weak_log_maj_without_monotone` |
| Theorem 8 (Strong log-majorization with integral average) | §3.3, L1106–1124 | `strongLogMajorized_integral_iff`, `strongLogMajorized_integral_iff_forall_tUINorm_le`, `strongLogMajorized_integral_iff_forall_tUINorm_add_le` |
| Lemma 6 (Log-determinant & negative-power integrability) | §3.3, L1310–1318 | `integrable_log_re_tDet_of_inv_integrable`, `tendsto_inv_mul_log_integral_schatten_one_tRpow_neg` |
| Lemma 7 (Lie product formula for tensors) | §3.4, L1343–1352 | `tProd_lieTrotter`, `tendsto_l2_opNorm_bcirc_tPow_prod_tExp`, `tendsto_frobenius_bcirc_tPow_prod_tExp` |
| Theorem 9 (Multivariate tensor norm inequalities) | §3.4, L1406–1422 | `multivariate_tUINorm_exp_sum_tLog_le`, `multivariate_tUINorm_exp_sum_tLog_add_le`, `multivariate_tUINorm_exp_sum_tLog_le_real`, `multivariate_tUINorm_exp_sum_tLog_add_le_real` |
| Lemma 8 (T-eigenvalue sum representation; restates Theorem 4) | §4.1, L1513–1528 | `stiefel_trace_max_sum_tBlockEigVec`, `stiefel_trace_min_sum_tBlockEigVec` |
| Lemma 9 (T-singular value majorization relation) | §4.1, L1596–1604 | `tSingVec_add_isWeaklyMajorizedBy`, `tSingVec_add_weaklySubmajorizedBy`, `tSingVec_sum_isWeaklyMajorizedBy` |
| Lemma 10 (Ky Fan inequalities for product of tensors) | §4.1, L1625–1637 | `tKyFanNorm_rpow_tAbs_prod_le`, `tKyFanNorm_rpow_tAbs_prod_le_sum` |
| Lemma 11 (Ky Fan inequalities for sum of tensors) | §4.1, L1678–1688 | `tKyFanNorm_rpow_tAbs_sum_le` |
| Theorem 10 (Ky Fan k-norm tail bound for polynomial of tensor sum) | §4.1, L1726–1744 | `prob_tEigMax_tCfc_poly_sum_le`, `prob_tOpNorm_tCfc_poly_sum_le`, `prob_tKyFanNorm_tCfc_poly_sum_le_sharp`, `prob_tKyFanNorm_tCfc_poly_sum_le`, `refutes_thm_kyFan_prob_bound_literal` |
| Definition 1 (Random symmetric GUE T-product tensor structure) | §4.2, L1793–1804 | `IsGUETensorEnsemble`, `exists_gueTensorEnsemble`, `exists_iIndepFun_gueTensorEnsemble` |
| Lemma 12 (Expectation of largest T-eigenvalue of tensor exponential) | §4.2, L1811–1822 | `psiTail`, `integrable_tEigMaxComplex_tExp`, `integral_tEigMaxComplex_tExp_le`, `not_integrableOn_literal_psi_integrand` |
| Theorem 11 (GUE extreme T-eigenvalue Bernstein bound; shares duplicate LaTeX label with Theorem 1.1) | §4.2, L1856–1874 | `prob_tEigMaxComplex_sum_gue_le_sInf`, `prob_tEigMinComplex_sum_gue_le_sInf`, `refutes_gue_eigMin_negative_scale`, `refutes_prob_eigMax_eq_singMax_gue`, `exists_joint_witness_gue_bernstein` |
| Lemma 13 (Subexponential Bernstein MGF bound) | §4.3, L1914–1932 | `tExp_smul_tLe_subexp`, `tExp_smul_tLe_subexp_of_isTPD` |
| Lemma 14 (Expectation of largest T-singular value of GUE tensor) | §4.3, L1946–1957 | `phiTail`, `integrable_tSingMax`, `integral_tSingMax_le` |
| Lemma 15 (Ky Fan k-norm MGF bound for subexponential random tensors) | §4.3, L1983–1998 | `not_isGUETensorEnsemble_and_ae_tPow_tLe`, `integrable_tKyFanNorm_tExp_smul_of_subexp`, `integral_tKyFanNorm_tExp_smul_le_subexp_integral_min`, `integral_tKyFanNorm_tExp_smul_le_subexp_min` |

## Formalization Notes

Statement discrepancies, typographical slips, and omitted hypotheses observed in the compiled source `TProd_Major_Ind_v3.tex` of Shih Yu Chang and Yimin Wei, *"Generalized T-product Tensor Bernstein Bounds"* (`arXiv:2109.10880v2`), together with their sharp repairs and counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataWitnesses.lean`](Papers/arxiv_2109_10880/ErrataWitnesses.lean). Every item listed below corresponds to a compiled statement discrepancy; all 28 core paper items are formally proved in their repaired or sharp forms.

### 1. T-Product Definition and DFT Block-Diagonalization (§2.1)

1. **Literal T-product display (§2.1, `TProd_Major_Ind_v3.tex:215`)**:
   - **Source text**: Prints $\mathcal{C} \star \mathcal{D} \stackrel{\mathrm{def}}{=} \mathrm{fold}(\mathrm{bcirc}(\mathcal{C}) \cdot \mathrm{unfold}(\mathcal{C}))$, repeating $\mathcal{C}$ on the right.
   - **Counterexample & repair**: `Papers.arxiv_2109_10880.refutes_tProd_literal_display` exhibits $C = \mathcal{I}_{2,2,2}$ and $D = 0$ where the literal display fails. The formalization defines `tProd C D := fold (bcirc C * unfold D)` (`TProdCore.lean`).

2. **DFT block-diagonalization dimensions (§2.1 & Theorem 1, `TProd_Major_Ind_v3.tex:265, 301`)**:
   - **Source text**: For $\mathcal{C} \in \mathbb{R}^{m \times m \times p}$, writes $(\mathbf{F}_m^{\mathrm{H}} \otimes \mathbf{I}_m) \mathrm{Diag}(\mathbf{C}_i : 1 \le i \le m) (\mathbf{F}_m \otimes \mathbf{I}_m)$ and labels the diagonal blocks $\mathbf{A}_i$ in the accompanying prose (`TProd_Major_Ind_v3.tex:268`).
   - **Repair**: Formalized with the exact block-circulant unitary transformation `kronDFT p m = F_p ⊗ I_m` yielding `p` diagonal blocks of size `m × m` (`TProdCore.lean`, `TProdSpectral.lean`).

3. **Trace definitions (§2.1, `TProd_Major_Ind_v3.tex:313, 411`)**:
   - **Source text**: Defines $\mathrm{Tr}(\mathcal{C}) = \sum_{i=1}^m \sum_{k=1}^p c_{iik}$ (the sum of traces of all $p$ frontal slices) while the post-Theorem 2 identity (`TProd_Major_Ind_v3.tex:411`) equates $\mathrm{Tr}(\mathcal{C})$ to the sum of all $p m$ T-eigenvalues (`p * (C 0).trace`).
   - **Repair**: Both `sliceTrace` (`TProd_Major_Ind_v3.tex:313`) and `spectralTrace` (`TProd_Major_Ind_v3.tex:411`) are formalized with full linearity, transpose invariance, and cyclic commutativity (`TProdSpectral.lean`).

4. **Notation in Courant–Fischer and antisymmetric product (`TProd_Major_Ind_v3.tex:443, 691, 699`)**:
   - **Source text**: Theorem 3 writes `n` for `m` (`TProd_Major_Ind_v3.tex:443`) and `p` for `m` in the index bound (`TProd_Major_Ind_v3.tex:457`); Lemma 3 item 6 writes $z \in \mathbb{E}$ for $z \in \mathbb{C}$ (`TProd_Major_Ind_v3.tex:691`) and `\mathfrak{H}^k` for `\mathfrak{H}^{\wedge k}` (`TProd_Major_Ind_v3.tex:699`).
   - **Repair**: Formalized with consistent dimensions (`m`, `p`) and complex exponents `z : ℂ` (`TProdVariational.lean`, `AntisymProduct.lean`).

### 2. Majorization and Multivariate Norm Inequalities (§3.2–3.3)

5. **Omitted monotonicity in weak log-majorization (Theorem 7, `TProd_Major_Ind_v3.tex:898–916`)**:
   - **Source text**: States the three-way equivalence between (1) $\vec{\lambda}(\mathcal{C}) \prec_{w \log} \exp \int \log \vec{\lambda}(\mathcal{D}_\tau)\,d\nu(\tau)$, (2) $\Vert f(\mathcal{C})\Vert_\rho \le \exp \int \log \Vert f(\mathcal{D}_\tau)\Vert_\rho\,d\nu(\tau)$, and (3) $\Vert g(\mathcal{C})\Vert_\rho \le \int \Vert g(\mathcal{D}_\tau)\Vert_\rho\,d\nu(\tau)$ without assuming `f` and `g` are nondecreasing on $(0, \infty)$.
   - **Counterexample & repair**: `Papers.arxiv_2109_10880.refutes_weak_log_maj_without_monotone` exhibits $C = \mathcal{I}_{2,2,1}$, $D_\tau = \mathrm{diag}(2, 1)$, and $f(x) = g(x) = x^{-1}$, which satisfies `ContinuousOn`, nonnegativity, `log`-`exp` convexity, and `exp` convexity yet violates both norm inequalities for the Ky Fan $2$-norm. Adding `MonotoneOn · (Set.Ioi 0)` restores all three-way equivalences (`WeakLogMajorizationIntegral.lean`, `WeakLogMajorizationEquiv.lean`), while continuity on $[0, \infty)$ forces monotonicity automatically.

6. **Almost-everywhere TPD requirement in strong log-majorization (Theorem 8 & Lemma 6, `TProd_Major_Ind_v3.tex:1106–1124, 1310–1318`)**:
   - **Source text**: Assumes $\int_\Omega \Vert \mathcal{D}_\tau^{-\varrho}\Vert_\rho\,d\nu(\tau) < \infty$ for TPSD tensors without explicitly stating that $\mathcal{D}_\tau$ is invertible (TPD) $\nu$-almost everywhere (`TProd_Major_Ind_v3.tex:1322` deduces this during the proof), and `TProd_Major_Ind_v3.tex:1303` prints `1/p` for `1/\varrho`.
   - **Repair**: Formalized with `∀ᵐ τ ∂ν, IsTPD (D τ)` alongside integrability of the negative-power Schatten trace norm (`StrongLogMajorizationIntegral.lean`, `StrongLogMajorizationEquiv.lean`).

7. **Hirschman interpolation and compound exponent (proof of Theorem 9, `TProd_Major_Ind_v3.tex:1437, 1469`)**:
   - **Source text**: `TProd_Major_Ind_v3.tex:1437` prints `\cos(\pi t)` instead of `\cosh(\pi t)` (compare `TProd_Major_Ind_v3.tex:1414`), and `TProd_Major_Ind_v3.tex:1469` prints a spurious outer `1/\theta` exponent inside the right-hand integral `\log \vec{\lambda} | \prod C_i^{1 + \iota t} |^{1/\theta}`.
   - **Repair**: Uses `\cosh(\pi t)` (`HirschmanStrip.lean`) and the exact $\theta$-cancelled right-hand integral (`HirschmanCompound.lean`, `MultivariateNorm.lean`).

### 3. Ky Fan Tail Bounds, GUE Bounds, and Subexponential Bernstein Bounds (§1, §4.1–4.3)

8. **Ky Fan `k`-norm tail bound (Theorem 10, `TProd_Major_Ind_v3.tex:1726–1779`)**:
   - **Source text**:
     - Proof line `TProd_Major_Ind_v3.tex:1751` equates $\mathrm{Pr}(\Vert g(S)\Vert_{(k)} \ge \theta)$ with $\mathrm{Pr}(\Vert \exp(t g(S))\Vert_{(k)} \ge \exp(\theta t))$ without dividing the exponent by $\min(k, p m)$ or restricting to TPSD $g(S)$, leading to $\exp(-\theta t)$ instead of $\exp(-\theta t / \min(k, p m))$ in the theorem conclusion (`TProd_Major_Ind_v3.tex:1738`).
     - Prints the coefficient exponent `a_l^{l s}` (`TProd_Major_Ind_v3.tex:1739, 1764, 1771`) instead of `a_l^s` (arising from $(a_l x^l)^s = a_l^s x^{l s}$).
     - Conflates the summand count `N` with the tensor dimension `m`.
   - **Counterexamples & repair**: Refuted literally under all standing and local theorem hypotheses by `Papers.arxiv_2109_10880.refutes_eq2_kyFan_equality_of_pos`, `Papers.arxiv_2109_10880.refutes_nonTPSD_kyFan_markov_step`, `Papers.arxiv_2109_10880.refutes_thm_kyFan_prob_bound_literal`, and `Papers.arxiv_2109_10880.refutes_poly_bound_a_pow_ls`. Repaired with sharp $\exp(-\theta t / \min(k, p m))$, canceled outer factor $\min(k, p m)$, sharp `a_l^s`, and arbitrary `N` (`KyFanTailBounds.lean`).

9. **GUE tensor ensemble structure (Definition 1, `TProd_Major_Ind_v3.tex:1793–1804`)**:
   - **Source text**: Writes $\mathcal{X} \in \mathbb{R}^{m \times m \times p}$ while requiring each Fourier block $\mathbf{X}_i$ (including the $0$-th block) to have complex strictly upper-triangular entries with independent real and imaginary Gaussian parts of variance `1/(2 m)`.
   - **Repair**: Formulated on complex Hermitian tensors `Tensor3D (Fin m) (Fin m) p ℂ` (`IsGUETensorEnsemble`, `GueTail.lean`), while general `[RCLike 𝕜]` covers both real and complex tensors elsewhere.

10. **GUE exponential and singular-value tail integrals (Lemma 12 & Lemma 14, `TProd_Major_Ind_v3.tex:1811–1847, 1946–1979`)**:
    - **Source text**:
      - `TProd_Major_Ind_v3.tex:1817, 1842` prints $+c_2 m (y - 2)^{3/2}$ instead of $-c_2 m (y - 2)^{3/2}$ inside the exponential, integrates from $-\infty$ instead of $2$ (ignoring the baseline $\mathrm{Pr}(\lambda_1 > y) \le 1$ on $y \le 2$), omits the $p$-block union factor, and omits the negative-$\gamma$ negation case.
      - `TProd_Major_Ind_v3.tex:1951, 1974–1976` integrates $d_1 \exp(-d_2 m z^{3/2})$ from $-2$ instead of $0$ (ignoring the $\mathrm{Pr}(\sigma_1 > y) \le 1$ baseline contribution `2` on $[0, 2]$) and omits the $2 p$ union factor.
    - **Counterexample & repair**: `Papers.arxiv_2109_10880.not_integrableOn_literal_psi_integrand` proves non-integrability of the literal `+ c₂ m (y - 2)^{3/2}` integrand on `(2, ∞)`. Replaced by convergent integrals `psiTail` and `phiTail` (`GueMoments.lean`).

11. **GUE tensor Bernstein bound for extreme T-eigenvalues (Theorem 11, `TProd_Major_Ind_v3.tex:1856–1904`)**:
    - **Source text**: Uses `Ψ(m, -m t, c₁, c₂)` for $\lambda_{\min}$ (`TProd_Major_Ind_v3.tex:1869`, which can be negative for `-m t < 0`), asserts $\mathrm{Pr}(\lambda_{\max} \ge \theta_1) = \mathrm{Pr}(\sigma_{\max} \ge \theta_1)$ (`TProd_Major_Ind_v3.tex:1882`), and conflates summand count `N` with slice dimension `m`.
    - **Counterexamples & repair**: `Papers.arxiv_2109_10880.psiTail_neg_lt_zero`, `Papers.arxiv_2109_10880.refutes_gue_eigMin_negative_scale`, and `Papers.arxiv_2109_10880.refutes_prob_eigMax_eq_singMax_gue` refute the negative-scale `psiTail` expression and the equality $\mathrm{Pr}(\lambda_{\max} \ge \theta_1) = \mathrm{Pr}(\sigma_{\max} \ge \theta_1)$. The repaired theorems apply the Markov argument directly to $\lambda_{\max}$ and $-\sum X_j$ with positive scale `N * t` and arbitrary `N ≥ 1` (`TensorBernsteinBounds.lean`).

12. **Incompatibility of GUE and almost-sure subexponential moment bounds, and generalized Bernstein bound (Lemma 15 & Restatable Theorem 1.1, `TProd_Major_Ind_v3.tex:148–172, 1983–2050`)**:
    - **Source text**: Simultaneously assumes the Gaussian GUE structure (Definition 1, whose support is unbounded) and the uniform almost-sure operator power bound $\mathcal{X}_j^q \preceq \frac{q!}{2}\mathcal{A}^2$ for all $q \ge 2$, omits the convergence threshold $N n s t < 1$ (and $0 \le \theta < 1$ in Lemma 15), prints an extra `𝔼` in line 2020 (`θ 𝔼 Φ`), omits clamping $k$ to $\min(k, p m)$ and dividing $\theta t$ by $\min(k, p m)$, and prints `a_l^{l s}` instead of `a_l^s`.
    - **Counterexamples & repair**: `Papers.arxiv_2109_10880.not_joint_hypotheses_generalized_tensor_bernstein` (and `not_isGUETensorEnsemble_and_ae_tPow_tLe`) proves that Gaussian GUE tensors cannot satisfy $\mathcal{X}^q \preceq \frac{q!}{2}\mathcal{A}^2$ almost surely. The formalization drops the contradictory GUE assumption in the subexponential Bernstein theorems—proving them for general measurable Hermitian subexponential random tensors (`prob_tKyFanNorm_tCfc_poly_sum_subexp_unif_le_sInf`, with optional `phiTail` when the right-tail bound holds)—while proving `exists_joint_witness_kyFan_and_subexp` and `exists_joint_witness_gue_bernstein` to verify non-vacuity on nontrivial `2 × 2 × 2` random tensors (`TensorBernsteinBounds.lean`, `ErrataWitnesses.lean`).
