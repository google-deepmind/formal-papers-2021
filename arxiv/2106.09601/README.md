# Lean 4 Formalization of `arXiv:2106.09601v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of E. Boffo and P. Schupp, *"A gravitational action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras"* (`arXiv:2106.09601v1`, JHEP 12 (2021) 143).

## Formalization Notes

This note documents five local discrepancies identified during the Lean 4 formalization of E. Boffo and P. Schupp, *"A gravitational action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras"*, `arXiv:2106.09601v1` (`gradedPA_non-geom-fluxes2.tex`, JHEP 12 (2021) 143). Each discrepancy is accompanied by counterexamples proved under standard Lean axioms in `Papers/arxiv_2106_09601/ErrataWitnesses.lean` (and `Papers/arxiv_2106_09601/GaugeInvariance.lean` for non-constant backgrounds in Note 5) together with the exact amended statement proved across the corresponding formalization modules.

---

### 1. Deformed Dorfman bracket six-term expansion (Section 3.2, Eq. (3.3), `gradedPA_non-geom-fluxes2.tex:409`)

- **Compiled statement**: In the six-term expansion of $\langle [U, V]'_D, W \rangle'$ for $U = (X, \sigma)$, $V = (Y, \tau)$, $W = (Z, \omega)$, the sixth term is printed as
  $$+\,\rho(V)^i \, \rho(W)\!\cdot\!(\sigma - (g - B)(X))_i.$$
- **Note**: Expanding the deformed Dorfman bracket from the canonical Dorfman bracket via the generalized vielbein $\mathcal{E}$ differentiates the entire pairing $\langle \sigma - (g - B)(X), \rho(V) \rangle$ along $\rho(W)$, rather than only the 1-form factor $\sigma - (g - B)(X)$. The two expressions differ by $\langle \sigma - (g - B)(X), \rho(W)\!\cdot\!\rho(V) \rangle$.
- **Counterexample**: `Papers.arxiv_2106_09601.erratum_eq3_3_counterexample` constructs smooth sections on $\mathbb{R}^4$ with $g = I_4$ and invertible constant skew $B$ where the printed sixth term evaluates to $0$ while the true sixth term evaluates to $1$.
- **Formalization**: The exact global six-term expansion with $+\,\rho(W)\langle \sigma - (g - B)(X), \rho(V) \rangle$ is proved in `Papers.arxiv_2106_09601.dorfmanBracket_courantPairing_six_term` (`Papers/arxiv_2106_09601/CourantAlgebroids.lean`).

---

### 2. Anchor-homomorphism requirement for curvature tensoriality and symmetry of $\mathrm{Ric}_G$ (Section 4.3, `gradedPA_non-geom-fluxes2.tex:639–650`; Section 5.1, `gradedPA_non-geom-fluxes2.tex:682`)

- **Compiled statements**:
  1. Section 4.3 defines $\mathrm{Riem}(U, V, W) = [\widetilde{\nabla}_U, \widetilde{\nabla}_V] W - \widetilde{\nabla}_{\llbracket U, V \rrbracket} W$ and treats it as a tensor ($C^\infty(M)$-linear in $W$).
  2. Section 5.1 (line 682) describes $\mathrm{Ric}_G^{jk}$ as completely symmetric in $(j, k)$.
- **Note**: (In Section 4.1, Definition 4.2 explicitly assumes the Jacobi identity for $\llbracket \cdot, \cdot \rrbracket$ when asserting $\mathrm{d}_\rho^2 = 0$; `GeneralizedLie.lean` proves $\mathrm{d}_\rho^2 = 0$ under that Jacobi hypothesis and $C^\infty(M)$-faithfulness in `dRho1_dRho0_eq_zero_of_jacobi` and `dRho2_dRho1_eq_zero_of_jacobi`, while `dRho1_dRho0_eq_zero_iff` and `erratum_def4_2_dRho_sq_nonzero` record the sharp anchor-morphism equivalence $\rho(\llbracket U, V \rrbracket) = [\rho(U), \rho(V)]_{\mathrm{Lie}}$.) For the generalized curvature and contravariant Ricci tensor, however, without requiring $\rho(\llbracket U, V \rrbracket) = [\rho(U), \rho(V)]_{\mathrm{Lie}}$ (respectively $[\rho^j, \rho^k] (\ln\det G^{-1}) = 0$):
  1. In the third argument of $\mathrm{Riem}$, $\mathrm{Riem}(U, V, f W) - f\,\mathrm{Riem}(U, V, W) = \big([\rho(U), \rho(V)]_{\mathrm{Lie}}(f) - \rho(\llbracket U, V \rrbracket)(f)\big)\, W$.
  2. For the symmetric contravariant connection $\Gamma_G + \mathcal{Y}$ with anchor $\rho^j = (G^{-1} + \Pi)^{j\bullet}$, the antisymmetric part of $\mathrm{Ric}_G^{jk}$ is
     $$\mathrm{Ric}_G^{jk} - \mathrm{Ric}_G^{kj} = -\tfrac{1}{2}\,[\rho^j, \rho^k] (\ln\det G^{-1}),$$
     which is nonzero whenever $[\rho^j, \rho^k] (\ln\det G^{-1}) \neq 0$.
- **Counterexamples**: Proved on $\mathbb{R}^4$ with smooth positive-definite $G^{-1}$ and invertible skew $\Pi$ in `Papers.arxiv_2106_09601.erratum_eq4_27_riem_not_linear_in_third_arg` and `Papers.arxiv_2106_09601.erratum_line682_ricG_not_symmetric` (and `Papers.arxiv_2106_09601.erratum_def4_2_dRho_sq_nonzero` witnesses the necessity of the Jacobi/anchor-morphism hypothesis for $\mathrm{d}_\rho^2 = 0$).
- **Repairs**: Exact characterizations and defect formulas are proved in `Papers.arxiv_2106_09601.dRho1_dRho0_eq_zero_of_jacobi`, `Papers.arxiv_2106_09601.dRho2_dRho1_eq_zero_of_jacobi`, and `Papers.arxiv_2106_09601.dRho1_dRho0_eq_zero_iff` (`GeneralizedLie.lean`), `Papers.arxiv_2106_09601.generalizedRiemann_smul_right_sub` and `Papers.arxiv_2106_09601.generalizedRiemann_smul_right_of_anchor_bracket` (`SubbundleConnections.lean`), and `Papers.arxiv_2106_09601.contravariantSymRicciCoord_sub_swap` and `Papers.arxiv_2106_09601.contravariantSymRicciCoord_symm_of_anchor_bracket_zero` (`OpenFluxAction.lean`).

---

### 3. Sign of the first term in $\mathcal{X}^{ki}{}_j$ and resulting coefficients in $S[G^{-1}, \Pi]$ (Section 4.2, Eqs. (4.20)–(4.21), `gradedPA_non-geom-fluxes2.tex:622–627`; Section 5.1, Eq. (5.5), `gradedPA_non-geom-fluxes2.tex:699–700`)

- **Compiled statements**:
  1. The displayed definition of $\mathcal{X}^{ki}{}_j$ in Section 4.2 (Eq. (4.20)) prints $\mathcal{X}^{ki}{}_j = -\tfrac{1}{2} Q^{ki}{}_j + G_{jl} G^{[k|m} Q^{|i]l}{}_m$.
  2. The immediately following contravariant connection decomposition (Eq. (4.21)) prints $\tilde{\Gamma}^{ki}{}_j = \Gamma_G^{ki}{}_j + \mathcal{Y}^{ki}{}_j + \tfrac{1}{2} R^{ki}{}_j + \mathcal{X}^{ki}{}_j$, and the surrounding text asserts $\mathcal{X}^{ki}{}_k = 0$ and total skew-symmetry of the raised torsion $\mathrm{T}^{ijk} = 2 R^{ijk} + 4 \mathcal{X}^{ijk}$.
  3. The expanded open-string action $S[G^{-1}, \Pi]$ in Section 5.1 (Eq. (5.5)) prints the flux terms as
     $$-\tfrac{1}{12} R^2 + \tfrac{3}{4}\big(Q^{jn}{}_m(G^{pm} Q^{lk}{}_p - 2 Q^{ml}{}_p G^{pk})\big) G_{jl} G_{nk} - \big(\tfrac{1}{6} Q^{jn}{}_s + \tfrac{2}{3} G_{rs} G^{jp} Q^{nr}{}_p\big) R^{slk} G_{jl} G_{nk}.$$
- **Note**: Expanding the cotangent connection formula in Section 4.2 (Eq. (4.17)) directly produces $-\tfrac{1}{2} Q^{ik}{}_j = +\tfrac{1}{2} Q^{ki}{}_j$ in the first summand of $\mathcal{X}^{ki}{}_j$. With the printed minus sign, $\mathcal{X}_{\mathrm{printed}}^{ki}{}_k \neq 0$, the contravariant connection decomposition fails, and the raised torsion fails total skew-symmetry. Moreover, carrying out the contraction and integration by parts of the open-string Ricci contraction in Section 5.1 with the true $\mathcal{X}^{ki}{}_j = +\tfrac{1}{2} Q^{ki}{}_j + G_{jl} G^{[k|m} Q^{|i]l}{}_m$ yields the unified torsion-squared Lagrangian
  $$\mathrm{R}_G - \tfrac{1}{48} \mathrm{T}^2 = \mathrm{R}_G - \tfrac{1}{12} R^2 - \tfrac{1}{4}\big(Q^{jn}{}_m(G^{pm} Q^{lk}{}_p + 2 Q^{ml}{}_p G^{pk})\big) G_{jl} G_{nk} - \tfrac{1}{2} Q^{jn}{}_s R^{slk} G_{jl} G_{nk},$$
  which differs from the printed coefficients in Section 5.1 (notice in particular that $G_{rs} G^{jp} Q^{nr}{}_p R^{slk} G_{jl} G_{nk} = Q^{jn}{}_s R^{slk} G_{jl} G_{nk}$, so the printed $QR$ term sums to $-\tfrac{5}{6} Q^{jn}{}_s R^{slk} G_{jl} G_{nk}$ rather than $-\tfrac{1}{2}$, and the printed $Q^2$ term has $+\tfrac{3}{4}$ and $-2$ rather than $-\tfrac{1}{4}$ and $+2$).
- **Counterexamples**: Proved on $\mathbb{R}^4$ with $G^{-1} = I_4$ and invertible skew $\Pi$ in `Papers.arxiv_2106_09601.erratum_eq4_25_printed_trace_nonzero`, `Papers.arxiv_2106_09601.erratum_eq4_26_printed_conn_fails`, `Papers.arxiv_2106_09601.erratum_eq4_25_printed_torsion_not_totally_skew`, and `Papers.arxiv_2106_09601.erratum_eq5_5_printed_action_differs`.
- **Repairs**: With `qTorsionPart` (`+1/2 Q^{ki}_j`), zero trace (`sum_qTorsionPart_trace_eq_zero`), the contravariant connection decomposition (`contravariantConnSymbol_eq_flux_decomp`), total skew-symmetry of $\mathrm{T}^{ijk}$ (`contravariantTorsionCoord_swap_first_two`, `contravariantTorsionCoord_cyclic`, `contravariantTorsionCoord_swap_last_two`), the equivalence of $-\tfrac{1}{48}\mathrm{T}^2$ with the repaired expanded formula (`openFluxLagrangianUnified_eq_expanded`), and the action integral (`integral_openActionRicciContraction_eq_unified`, `integral_openActionRicciContraction_eq_expanded`) all hold identically.

---

### 4. Half-density transport and skew-contraction conditions in Section 5.1 (`gradedPA_non-geom-fluxes2.tex:691` and `695`)

- **Compiled statements**:
  1. Line 691 writes $(G^{-1} + \Pi)^{jl} \partial_l(\sqrt{\det G^{-1}}\, w) = \sqrt{\det G^{-1}}\,(\Gamma_G^{kj}{}_k + \mathcal{Y}^{kj}{}_k) w = \sqrt{\det G^{-1}}\,\tilde{D}_G^j w$ and uses this to integrate $\sqrt{\det G^{-1}}\,\tilde{D}_G^i U_i$ by parts into a pure coordinate divergence.
  2. Line 695 writes the uncontracted tensor equation $\tilde{D}_G^l \Pi_{jk} \equiv G_{jn} G_{rk}(G^{-1} + \Pi)^{lm} \partial_m \Pi^{nr} = G_{jn}(\tfrac{1}{3} R^{lnr} + G^{lm} Q^{nr}{}_m) G_{rk}$.
- **Note**:
  1. For non-constant scalar $w$, the product rule gives an additional $+\sqrt{\det G^{-1}}\,(G^{-1} + \Pi)^{jl} \partial_l w$ term in the middle expression of line 691. Passing from $\sqrt{\det G^{-1}}\,\tilde{D}_G^i U_i$ to $\partial_l\big(\sum_j (G^{-1} + \Pi)^{jl}\sqrt{\det G^{-1}}\,U_j\big)$ incurs the anchor-divergence remainder $-\sum_j \sqrt{\det G^{-1}}\,U_j \sum_l \partial_l (G^{-1} + \Pi)^{jl}$, which vanishes when the anchor is divergence-free ($\sum_l \partial_l (G^{-1} + \Pi)^{jl} = 0$).
  2. Line 695 fails uncontracted for individual triples $(l, n, r)$ because the connection terms in $\tilde{D}_G^l \Pi^{nr}$ and the non-cyclic terms in $\Pi^{lm}\partial_m\Pi^{nr} - \tfrac{1}{3} R^{lnr}$ only cancel upon contraction with a totally skew-symmetric 3-tensor $W_{lnr}$ (which is indeed the case in the action, where $W$ is proportional to the totally skew torsion $\mathrm{T}$).
- **Counterexamples**: Proved on $\mathbb{R}^4$ with positive-definite $G^{-1}$ and invertible skew $\Pi$ in `Papers.arxiv_2106_09601.erratum_line691_nonconstant_w_counterexample`, `Papers.arxiv_2106_09601.erratum_line691_anchor_divergence_counterexample`, and `Papers.arxiv_2106_09601.erratum_line695_uncontracted_counterexample`.
- **Repairs**: Proved in `Papers.arxiv_2106_09601.anchor_coordDeriv_sqrtDet_mul`, `Papers.arxiv_2106_09601.sqrtDet_mul_contravariantDivSym1_eq`, `Papers.arxiv_2106_09601.sqrtDet_mul_contravariantDivSym1_eq_of_div_zero` (`OpenFluxAction.lean`), and `Papers.arxiv_2106_09601.contravariantSymCovDeriv02_lowered_pi`, `Papers.arxiv_2106_09601.sum_skew_mul_contravariantSymCovDeriv20_pi_eq`, `Papers.arxiv_2106_09601.sum_skew_mul_anchor_deriv_pi_eq` (`OpenActionIntegral.lean`).

---

### 5. Separate vs. combined gauge invariance and constant-background restriction under $\Pi \mapsto \Pi + \delta\Pi$ (Section 5.2, `gradedPA_non-geom-fluxes2.tex:734`)

- **Compiled statement**: Line 734 asserts that holding the anchor fixed, $R^{ijk}$ and $\mathcal{X}^{ki}{}_j$ (Section 4.2) are each invariant under $\Pi \mapsto \Pi + \delta\Pi$.
- **Note**:
  1. On a constant background $(G^{-1}_0, \Pi_0)$ with $\Pi_0 \neq 0$ and fixed anchor $A = G^{-1}_0 + \Pi_0$, the antisymmetrized bivector gauge shift $\delta\Pi^{[\bullet\bullet]}$ of Section 5.2 (Eq. (5.8)) induces nonzero individual shifts in both $R$ and $\mathcal{X}$ (opposite in sign with ratio $-2$). However, their torsion combination $\mathrm{T}^{ijk} = 2 R^{ijk} + 4 \mathcal{X}^{ijk}$ — and consequently the repaired flux action density $-\tfrac{1}{48}\sqrt{\det G^{-1}}\,\mathrm{T}^2$ — is strictly invariant.
  2. When either $G^{-1}(x)$ or $\Pi_0(x)$ is non-constant, even the combined fixed-anchor torsion shift $\delta\mathrm{T}^{ijk} = 2\,\delta R^{ijk} + 4\,\delta\mathcal{X}^{ijk}$ generically fails to vanish under $\Pi \mapsto \Pi + \delta\Pi$ because the coordinate fluxes $Q^{ij}{}_k = \partial_k \Pi^{ij}$ and $R^{ijk}$ use partial derivatives rather than covariant derivatives, so derivatives of the background fields $G^{-1}(x)$ or $\Pi_0(x)$ inside $\delta\Pi$ do not cancel. Both halves of the constant-background restriction $(G^{-1}_0, \Pi_0)$ in `GaugeInvariance.lean` are therefore sharp.
- **Counterexamples**: Proved on $\mathbb{R}^4$ with smooth positive-definite $G^{-1}$ and invertible skew $\Pi_0$:
  - `Papers.arxiv_2106_09601.erratum_sec5_2_separate_flux_noninvariance` (constant $G^{-1}_0 = I_4$, invertible constant skew $\Pi_0$: $R$-shift $= 1 \neq 0$, $\mathcal{X}$-shift $= -\tfrac{1}{2} \neq 0$, while $2 R_{\mathrm{shift}} + 4 \mathcal{X}_{\mathrm{shift}} = 0$);
  - `Papers.arxiv_2106_09601.erratum_sec5_2_nonconstant_metric_torsion_noninvariance` (non-constant $G^{-1}(x)$, invertible constant skew $\Pi_0$: $2\,\delta R + 4\,\delta\mathcal{X} = -2 \neq 0$);
  - `Papers.arxiv_2106_09601.erratum_sec5_2_nonconstant_bivector_torsion_noninvariance` (constant $G^{-1}_0 = I_4$, non-constant invertible skew $\Pi_0(x)$: $2\,\delta R + 4\,\delta\mathcal{X} = 2 \neq 0$).
- **Formalization**: Combined fixed-anchor gauge invariance of $\mathrm{T}^{ijk}$ and the repaired flux action density on a constant background $(G^{-1}_0, \Pi_0)$ is proved in `Papers.arxiv_2106_09601.torsionFixedAnchorShift_gauge_eq_zero`, `Papers.arxiv_2106_09601.fixedAnchorTorsion_gauge_invariant`, and `Papers.arxiv_2106_09601.fixedAnchorFluxActionDensity_gauge_invariant` (`Papers/arxiv_2106_09601/GaugeInvariance.lean`).

## Source & Attribution

- **Title**: *A gravitational action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras*
- **Author(s)**: E. Boffo, P. Schupp
- **Copyright**: Copyright © 2021 E. Boffo, P. Schupp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.09601 (`arXiv:2106.09601v1`); DOI: https://doi.org/10.1007/JHEP12(2021)143; arXiv hep-th (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every theorem, lemma, construction, and computation across all 16 modules in `namespace Papers.arxiv_2106_09601` (`Papers/arxiv_2106_09601/*.lean`) is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Global differential-geometric structures (exact Courant algebroids, 1-gerbe $B$-shifts, tangent/cotangent splittings, $H$-twisted Levi-Civita connection, generalized Riemann curvature, and the global NS-NS gravitational action) are formalized on canonical smooth manifold, differential form, vector bundle, Riemannian metric, and generalized tangent bundle carriers from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Formalization notes**: Five local discrepancies in `arXiv:2106.09601v1` (in Section 3.2 Eq. (3.3), Section 4.3 / Section 5.1 on $\mathrm{Riem}$ and $\mathrm{Ric}_G$, Section 4.2 / Section 5.1 on $\mathcal{X}^{ki}{}_j$ and $S[G^{-1}, \Pi]$, Section 5.1 lines 691 & 695, and Section 5.2 line 734) are documented in [Formalization Notes](#formalization-notes) with explicit smooth $\mathbb{R}^4$ counterexamples and amended theorems. Section 6 (*Discussion and outlook*) is prose commentary with no further theorem statements.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §2.1, §2.4, §3.1, §4.1, §4.3 | `splitPairingMatrix`, `generalizedMetricMatrix`, `openMetricInv`, `openMetric`, `openBivector`, `deformationFrame`, `deformedPairingMatrix`, `PreCourantAlgebroid`, `CourantAlgebroid`, `GeneralizedLieBracket`, `AnchoredConnection`, `generalizedTorsion`, `generalizedRiemann` |
| `CoordinateFluxes.lean` | §2.1, §4.2 | `coordDeriv`, `hFluxCoord`, `qFluxCoord`, `rFluxCoord`, `contravariantChristoffel`, `bivectorMetricShift`, `qTorsionPart`, `qTorsionPartPrinted`, `contravariantConnSymbol`, `contravariantSymConn`, `contravariantTorsionCoord` |
| `GeneratingMetric.lean` | §2.1 Remark (lines 94–106) | `genMetricGeneratingFn`, `genMetricTransformedCoord`, `oddFiberBracket_genMetricTransformedCoord` |
| `GradedPoisson.lean` | §2.1 (Eqs. (2.1)–(2.7)) | `oddFiberBracket`, `isSuperPoissonBracket_oddFiberBracket`, `quadraticOddElement`, `IsOddLieAlgebra`, `homologicalVectorField_sq_eq_zero`, `canonicalDualAnchor`, `canonicalHFluxTensor` |
| `FrameConnection.lean` | §2.2 (Eqs. (2.8)–(2.14)) | `moser_infinitesimal_identity`, `frameMetric`, `frameConnMatrix`, `frameCurvature_frameConnMatrix_eq_zero`, `coordDeriv_matrix_inv` |
| `DeformedPoisson.lean` | §2.2 (Eqs. (2.13)–(2.19)) | `jacobi_momentum_fiber_iff_metricity`, `frameConnMatrix_metric_compatible`, `jacobi_momenta_iff_lie_and_secondBianchi`, `jacobi_fiber_momenta_iff_curvature_commutator`, `SatisfiesDeformedMasterAt`, `satisfiesDeformedMasterAt_pullback_zero` |
| `ExplicitDeformation.lean` | §2.3–§2.4 (Eqs. (2.20)–(2.31)) | `deformed_hamiltonian_first_order_master`, `qExact_gauge_variation_eq_zero`, `qExactGenerator`, `qExact_bracket_diff_part_eq_zero_iff`, `frameConnMatrix_deformationFrame_blocks`, `deformedAnchor_action`, `satisfiesDeformedMasterAt_deformationFrame` |
| `CourantAlgebroids.lean` | §3.1–§3.2 (Def. 3.1, Eqs. (3.1)–(3.3)) | `exactCourantAlgebroid`, `gerbeTransition_twistedDorfmanBracket`, `CourantAlgebroid.pullback`, `coordDeformedDorfman_pairing_eq_frameCovDeriv`, `dorfmanBracket_courantPairing_six_term` |
| `GeneralizedLie.lean` | §4.1 (Defs. 4.1–4.3, Prop. 4.4, Eqs. (4.1)–(4.10)) | `GeneralizedLieBracket.subBilinear`, `coordGenLieBracket_jacobi`, `vQ_derivedBracket_antisymm_eq_coordGenLieBracket`, `dRho0`, `dRho1`, `dRho2`, `dRho1_dRho0_eq_zero_of_jacobi`, `dRho2_dRho1_eq_zero_of_jacobi`, `dRho1_dRho0_eq_zero_iff`, `extractedConnection_torsion_self`, `extractedConnPairing_eq_torsion_add_covDeriv` |
| `SubbundleConnections.lean` | §4.2–§4.3 (Eqs. (4.11)–(4.24)) | `tangentSplitting`, `cotangentSplitting`, `hTwistedConnection`, `isMetricCompatible_hTwistedConnection`, `apply_torsion_hTwistedConnection`, `dorfmanBracket_sCanonicalLift_eq_two_apply_hTwistedConnection`, `contravariantConnSymbol_eq_flux_decomp`, `contravariantTorsionCoord_cyclic`, `generalizedRiemann_smul_right_sub`, `generalizedRiemann_tangent_eq_curvatureOperator` |
| `FluxActions.lean` | §4.3, §5.1 (NS-NS action setup) | `coordFormAnchoredConn`, `coordCotangentRicciOfConn`, `nsFluxOneForm`, `nsFluxVectorField`, `nsRicciContraction`, `contMDiff_nsFluxVectorField`, `hasCompactSupport_nsFluxVectorField` |
| `NSNSAction.lean` | §5.1 (closed-string NS-NS action, Eq. (5.1)) | `nsRicciContraction_add_divergence_eq`, `integral_nsRicciContraction_sub_eq_zero`, `integral_nsRicciContraction_eq` |
| `OpenFluxAction.lean` | §5.1 (open-string Ricci decomposition, Eqs. (5.2)–(5.3), lines 682 & 691) | `contravariantRicciCoord_eq_decomp`, `sum_contravariantSymConn_trace_eq_half_log_det`, `contravariantSymRicciCoord_sub_swap`, `anchor_coordDeriv_sqrtDet_mul`, `sqrtDet_mul_contravariantDivSym1_eq`, `contravariantSymCovDeriv20_inv_eq_zero`, `contravariantSymCovDeriv02_inv_eq_zero` |
| `OpenActionIntegral.lean` | §5.1 (open-string $Q, R$-flux action, Eqs. (5.4)–(5.5), line 695) | `contravariantSymCovDeriv02_lowered_pi`, `sum_skew_mul_contravariantSymCovDeriv20_pi_eq`, `sum_skew_mul_anchor_deriv_pi_eq`, `openActionRicciContraction`, `openFluxLagrangianUnified_eq_expanded`, `sqrtDet_mul_openActionRicciContraction_add_div_eq`, `integral_openActionRicciContraction_eq_unified`, `integral_openActionRicciContraction_eq_expanded` |
| `GaugeInvariance.lean` | §5.2 (bivector and $B$-field gauge invariance, Eqs. (5.6)–(5.8)) | `kerAnchorTangentGraph`, `kerAnchorCotangentGraph`, `bFieldGaugeFromQExact`, `hFluxCoord_add_exactTwoForm`, `integral_nsRicciContraction_add_exteriorDeriv`, `openBivectorGaugeVar_eq_qExactGenerator`, `nonHamiltonianQCheck_kerAnchor_eq_zero`, `torsionFixedAnchorShift_gauge_eq_zero`, `fixedAnchorFluxActionDensity_gauge_invariant`, `erratum_sec5_2_nonconstant_metric_torsion_noninvariance`, `erratum_sec5_2_nonconstant_bivector_torsion_noninvariance` |
| `ErrataWitnesses.lean` | Formalization notes 1–5 & non-vacuity | `erratum_eq3_3_counterexample`, `erratum_def4_2_dRho_sq_nonzero`, `erratum_eq4_27_riem_not_linear_in_third_arg`, `erratum_line682_ricG_not_symmetric`, `erratum_eq4_25_printed_trace_nonzero`, `erratum_eq4_26_printed_conn_fails`, `erratum_eq4_25_printed_torsion_not_totally_skew`, `erratum_eq5_5_printed_action_differs`, `erratum_line691_nonconstant_w_counterexample`, `erratum_line691_anchor_divergence_counterexample`, `erratum_line695_uncontracted_counterexample`, `erratum_sec5_2_separate_flux_noninvariance`, `joint_R4_intended_domain_nonvacuity` |

## Statement-by-Statement Correspondence

- **Definition 3.1** (Section 3.1, `gradedPA_non-geom-fluxes2.tex:368–376`): `Papers.arxiv_2106_09601.CourantAlgebroid` (`Defs.lean`), instantiated on `TauCeti.GeneralizedTangentSection` in `exactCourantAlgebroid` and pulled back along frame isomorphisms in `CourantAlgebroid.pullback` (`CourantAlgebroids.lean`).
- **Definition 4.1** (Section 4.1, `gradedPA_non-geom-fluxes2.tex:438–444`): `Papers.arxiv_2106_09601.GeneralizedLieBracket` (`Defs.lean`) and holonomic/derived realizations (`GeneralizedLie.lean`).
- **Definition 4.2** (Section 4.1, `gradedPA_non-geom-fluxes2.tex:474–489`): `dRho0`, `dRho1`, `dRho2`, `dRho1_dRho0_eq_zero_of_jacobi`, `dRho2_dRho1_eq_zero_of_jacobi`, and `dRho1_dRho0_eq_zero_iff` (`GeneralizedLie.lean`; see Note 2 in `## Formalization Notes`).
- **Definition 4.3** (Section 4.1, `gradedPA_non-geom-fluxes2.tex:507–514`, including the generalized torsion equation): `Papers.arxiv_2106_09601.AnchoredConnection`, `Papers.arxiv_2106_09601.generalizedTorsion` (`Defs.lean`), and `Papers.arxiv_2106_09601.generalizedTorsionBilinear` (`GeneralizedLie.lean`).
- **Proposition 4.4** (Section 4.1, `gradedPA_non-geom-fluxes2.tex:517–524`): `extractedConnection`, `extractedConnection_isMetricCompatible`, `extractedConnection_torsion_self`, `extractedConnPairing_eq_torsion_add_covDeriv`, `extractedConnection_unique`, and `preCourant_axioms_of_metric_skewTorsion` (`GeneralizedLie.lean`).
- **Closed-string NS-NS action** (Section 5.1, `gradedPA_non-geom-fluxes2.tex:661–664`): `Papers.arxiv_2106_09601.integral_nsRicciContraction_eq` (`NSNSAction.lean`) and $B$-field gauge invariance `Papers.arxiv_2106_09601.integral_nsRicciContraction_add_exteriorDeriv` (`GaugeInvariance.lean`).
- **Open-string $Q, R$-flux action** (Section 5.1, `gradedPA_non-geom-fluxes2.tex:699–700`, amended; see Formalization notes 3–4): `Papers.arxiv_2106_09601.integral_openActionRicciContraction_eq_unified` and `Papers.arxiv_2106_09601.integral_openActionRicciContraction_eq_expanded` (`OpenActionIntegral.lean`), together with `Papers.arxiv_2106_09601.fixedAnchorFluxActionDensity_gauge_invariant` (`GaugeInvariance.lean`).
