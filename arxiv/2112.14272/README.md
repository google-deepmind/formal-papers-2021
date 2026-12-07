# Formalization of *An Algebraic Approach for the Weak Coupling of Multiple Lohe Tensor Models* (`arXiv:2112.14272v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An algebraic approach for the weak coupling of multiple Lohe tensor models*
- **Author(s)**: Seung-Yeal Ha, Dohyun Kim, Hansol Park
- **Copyright**: Copyright © 2021 Seung-Yeal Ha, Dohyun Kim, Hansol Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14272 (`arXiv:2112.14272v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Double matrix model on $\mathbf{U}(d_1) \times \mathbf{U}(d_2)$ and fixed-frame state-locking (`main.tex:321, 325–349`, Section 2.2)**:
   - On $\mathbf{U}(d_1) \times \mathbf{U}(d_2)$, the coupling terms in (2.7) vanish identically along the $\mathbf{U}(1)$ center gauge $U_j(t) = e^{\mathrm{i}(\theta_j - \omega_j t)} I_{d_1}$, $V_j(t) = e^{-\mathrm{i}(\theta_j - \omega_j t)} I_{d_2}$, falsifying homogeneous convergence of `matLyap` (`Papers.arxiv_2112_14272.prop23_unitary_counterexample`), heterogeneous state-locking (`Papers.arxiv_2112_14272.prop24_stateLocking_unitary_counterexample`), and orbital stability (`Papers.arxiv_2112_14272.prop24_orbitalStability_unitary_counterexample`).
   - Even on $\mathbf{SO}(d_1) \times \mathbf{SO}(d_2)$ (where $\mathbf{U}(1)$ center phases are absent), constant-frame state-locking $U_i(t) \to X_i^\infty P$ (`main.tex:344`) fails when heterogeneous skew-symmetric drifts $A_j$ satisfy $\sum_j A_j \neq 0$ (`Papers.arxiv_2112_14272.prop24_stateLocking_so_drift_counterexample`), and holds instead in the co-rotating frame $P(t) = U_0(t)$, $Q(t) = V_0(t)$ (`Papers.arxiv_2112_14272.realDoubleMatrix_stateLocking_and_orbitalStability`). Additionally, `main.tex:321` repeats $H_i - H_j$ in $\mathcal{D}(\mathcal{G})$ and `main.tex:339` writes $\kappa_1$ for $\kappa$.
2. **Gradient flow sign in the alignment potential (`main.tex:1528–1539`, Section 5.4)**:
   - For $\mathcal{V}(\{T_j\}) = \frac{\kappa}{2N} \sum_{i,j=1}^N \langle T_i, T_j \rangle_{\mathrm{F}}$ (`main.tex:1509`), Remark 5.3 (`main.tex:1531, 1536`) writes $-\nabla \mathcal{V}|_{TM}$, whereas the right-hand sides equal $+\nabla \mathcal{V}|_{TM} = -\nabla(-\mathcal{V})|_{TM}$ (`Papers.arxiv_2112_14272.sphere_gradient_sign_counterexample`, `Papers.arxiv_2112_14272.sphereTangentProj_gradient_sphereDoublePotential`, `Papers.arxiv_2112_14272.unitaryTangentProj_gradient_fusedPotential`).
3. **Non-cancellativity of `CharSymbolQuot 1` and Remark 5.5(2) rank hypothesis (`main.tex:1898–1937`, Section 5.6)**:
   - While rank-zero units are invertible and hence cancellative, the quotient monoid `CharSymbolQuot 1` is not cancellative (`Papers.arxiv_2112_14272.charSymbolQuot_not_isCancelMul`): a positive-rank antisymmetric factor has an index-shuffling symmetry that absorbs a $-1$ phase unit from a rank-1 factor. Consequently, invoking Johnson's cancellative Lemma 5.5 at `main.tex:1898–1908` requires a direct cancellation-free proof of Corollary 5.4 via $2 \times 2$ primal refinement (`Papers.arxiv_2112_14272.CharSymbolQuot.primal_refinement`, `Papers.arxiv_2112_14272.charSymbolQuot_unique_factorization`).
   - Remark 5.5(2) (`main.tex:1929–1933`) requires positive rank $m_j \ge 1$ (`1 ≤ (C j).rank`) alongside standing normalization $d_i \ge 2$ (`Papers.arxiv_2112_14272.entryCountBound_false_without_rank_pos`, `Papers.arxiv_2112_14272.CharSymbol.entryCount_sum_le`, `Papers.arxiv_2112_14272.CharSymbol.entryCount_ratio_le`).
4. **Heterogeneous sphere–matrix practical aggregation (`main.tex:2163–2230`, Section 6.2)**:
   - Equation (6.12) (`main.tex:2167`) writes `min` instead of `max`, allowing $\kappa = 1$ with $\mathcal{D}(\Omega) \gg \kappa$ to fail sphere aggregation (`Papers.arxiv_2112_14272.t62_min_counterexample`); lines `2200` and `2215` claim strict initial increase of $\mathcal{A}(\mathcal{X})$ and $\mathcal{D}(\mathcal{U})$ (`Papers.arxiv_2112_14272.t62_align_decrease_counterexample`); line `2171` omits the outer square root in $\limsup_{t\to\infty} \mathcal{D}(\mathcal{X}(t)) \le \sqrt{1 - \sqrt{1 - 8\mathcal{D}(\Omega)/(\kappa\mathcal{A}(\mathcal{U}^0))}}$ (cf. line `2226`); and lines `2206–2208` omit the factor $2\|I_n - G_{ij}\|_{\mathrm{F}}$ in the skew-symmetric drift estimate. Both the sharp $\limsup$ estimates and `ExhibitsPracticalAggregation` are proved under the joint `max` coupling thresholds in `Papers.arxiv_2112_14272.sphereMatrix_heterogeneous_asymptotic_bound` and `Papers.arxiv_2112_14272.sphereMatrix_practical_aggregation_heterogeneous`.
5. **Minor editorial details in `main.tex`**:
   - Homogeneous Theorem 6.1 (`main.tex:2105–2115`) requires positive coupling $\kappa > 0$ (since $\kappa = 0$ leaves initial configurations stationary); Section 6.1 (`main.tex:2044`) takes the off-diagonal minimum for $\mathcal{A}(\mathcal{X})$ (vacuous at $N = 1$, where the full minimum agrees with the off-diagonal minimum for all $N \ge 2$ by `smSphereAlign_eq_inf'_offDiag`), and lines `2077, 2184` write $d$ in place of $n$ in $\|U_i - U_j\|_{\mathrm{F}}^2 = 2(n - g_{ij})$.

## Module Map

All modules live under `Papers/arxiv_2112_14272/` inside `namespace Papers.arxiv_2112_14272` and are re-exported by `Papers/arxiv_2112_14272.lean`:

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| `MatrixComparison.lean` | Sections 2, 6 | Finite-family ODE barrier/comparison/entrance lemmas, Ha–Ryoo orthogonal trace inequalities, integrable-forcing asymptotic decay (Lemma 6.3 / Cho–Ha–Huang–Jin–Ko Lemma A.1) |
| `CharacteristicSymbol.lean` | Sections 1, 3.1, 4.2, 5.1, 6.0 | `TensorIdx`, `TensorSpace`, `NatFreqTensor`, `CouplingTensor`, `CharSymbol`, associative `Monoid (CharSymbol N)` (Lemmas 5.1–5.2, Propositions 5.1 & 5.2), real characteristic symbols (Definition 6.1 & Proposition 6.1) |
| `DoubleSphere.lean` | Section 2.1 | Decoupled & coupled double sphere models (2.2)–(2.3), unit-sphere invariance, global well-posedness, Proposition 2.1 & witness |
| `LoheTensorModel.lean` | Sections 1, 3.1, 6.0 | General rank-`m` LT model (1.1)/(3.1), Frobenius-norm conservation, global well-posedness, real-subspace invariance (Remark 6.1) |
| `LowRankReductions.lean` | Sections 3.2, 4.1 | Lohe Hermitian sphere, Kuramoto, swarm sphere, generalized Lohe matrix, and Lohe matrix reductions (3.3)–(3.11), plus $U(2)$ Pauli parametrization (4.1)–(4.2) |
| `DoubleMatrix.lean` | Sections 2.1, 2.2 | Proposition 2.2, unitary double matrix models (2.6)–(2.7), unitary invariance, global well-posedness |
| `DoubleMatrixCounterexamples.lean` | Section 2.2 | Section 2.2 functionals and $\mathbf{U}(d_1) \times \mathbf{U}(d_2)$ center-gauge counterexamples to Propositions 2.3 and 2.4 |
| `DoubleMatrixAggregation.lean` | Section 2.2 | Real $\mathbf{SO}(d_1) \times \mathbf{SO}(d_2)$ Cauchy theory, drift counterexample to constant-$P$ Prop. 2.4, repaired Proposition 2.3 & witness |
| `DoubleMatrixDynamics.lean` | Section 2.2 | Repaired Proposition 2.4 in co-rotating frame $P(t) = U_0(t)$: state-locking, orbital stability, and non-degenerate witness |
| `DoubleMatrixEquivalence.lean` | Section 2.2 | Proposition 2.5: equivalence between double matrix model (2.7) and rank-4 LT model |
| `IndexShuffling.lean` | Section 5.5 | Index-shuffling operators $\sigma \in \mathfrak{S}_m$, solution covariance (Lemma 5.3), and symmetry (Corollary 5.3) |
| `QuotientMonoid.lean` | Section 5.5 | Equivalence relation $\sim$, Lemma 5.4, commutative quotient monoid `CharSymbolQuot N` (Theorem 5.3) |
| `SymmetryFactorization.lean` | Section 5.6 | Rank-0 unit characterization, Kuramoto inverses, Johnson's Lemma 5.5, non-cancellativity of `CharSymbolQuot 1` |
| `PrimalRefinement.lean` | Section 5.6 | Cancellation-free $2 \times 2$ primal refinement in `CharSymbolQuot N` |
| `FactorizationBounds.lean` | Section 5.6 | Equivalence of irreducible and prime elements, unconditional unique factorization (Corollary 5.4), Remark 5.5(2) entry-count bounds & sharpness counterexample |
| `MultipleTensor.lean` | Sections 4.2, 5.2 | Gain/loss master identity, Theorem 4.1, multiple tensor well-posedness, Theorem 5.1 & permutation corollary (Corollary 5.1) |
| `ZeroFreeFlow.lean` | Section 4.3 | Centroid monotonicity `d/dt ‖T_c‖² ≥ 0` and unconditional commutator vanishing via generalized Barbalat lemma |
| `LowRankWeakCoupling.lean` | Section 5.3 | Weak coupling of same-rank (Kuramoto, swarm sphere) and different-rank (Kuramoto + swarm sphere = quantum Lohe) LT models |
| `GradientFlow.lean` | Section 5.4 | Alignment potentials (Section 5.4), tensor-product factorizations, explicit Hilbert gradients, Theorem 5.2, $n$-factor Corollary 5.2, Remark 5.3 sphere/unitary instantiations, and sign counterexample |
| `SphereMatrixModel.lean` | Section 6.0 | Complex unitary and real (6.3) sphere–matrix models on $\mathbb{S}^{d-1} \times \mathbf{SO}(n)$, manifold invariance, global well-posedness |
| `SphereMatrixFunctionals.lean` | Section 6.0 | Rank-3 tensor reduction, Definition 6.2, alignment/diameter functionals, derivative identities, extremal coupling estimates |
| `HomogeneousAggregation.lean` | Section 6.1 | Lemma 6.1, Theorem 6.1 exponential complete aggregation, and witness |
| `HeterogeneousAggregation.lean` | Section 6.2 | Repaired Theorem 6.2 practical aggregation, literal counterexamples (`t62_min_counterexample`, `t62_align_decrease_counterexample`), and heterogeneous witness |
| `PartiallyHomogeneous.lean` | Section 6.3 | Lemma 6.2, Theorem 6.3 convergence to a partially locked state, and witness |
