# Formalization of `arXiv:2105.07017`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Bendokat and Ralf Zimmermann, *Efficient Quasi-Geodesics on the
Stiefel Manifold* (`arXiv:2105.07017`, `quasigeodesics_arxiv.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every mathematical definition, identity, proposition, algorithm specification, and quantitative
error bound in Sections 2–3 of `quasigeodesics_arxiv.tex` is formalized in `namespace
Papers.arxiv_2105_07017` using canonical shared carriers (`Matrix.IsOrthonormalCols`,
`skewAdjoint`, `Matrix.orthogonalGroup`, `Matrix.CompactSVD`, `Matrix.FullSVD`,
`NormedSpace.exp`, `NormedSpace.log`, `LieAlgebra.principalRealMatrixLog`, and
`Matrix.Norms.L2Operator`):

- **Section 2** (`Defs.lean`): Stiefel manifold $\mathrm{St}(n, p)$, tangent space
  parameterization $\Delta = U A + U_\perp B$, existence of orthonormal completions, canonical
  metric $g_U(\Delta_1, \Delta_2) = \mathrm{tr}(\Delta_1^T(I_n - \tfrac{1}{2} U U^T)\Delta_2)$,
  covariant acceleration $D_t\dot{\gamma}(t)$ (eq. (4)), quasi-geodesics, geodesics, curve length,
  and equality of the full and economy-size QR Riemannian exponential formulas.
- **Section 3.1** (`EconomyQuasiGeodesics.lean`): retraction $\mathcal{RS}$, equivalence of the
  intrinsic, block-exponential, and compact-SVD representations, **Proposition 1**
  (`prop:simple_retraction`, all six properties plus geodesic characterization $B A = 0$),
  **Algorithm 1** (`alg:simple_quasigeodesic`), and repaired **Proposition 2** (`prop:QG`)
  together with counterexamples documenting the missing orientation/logarithm hypothesis when
  $\det(\tilde{U}^T U) < 0$ (see [Formalization Notes](#formalization-notes)).
- **Section 3.2** (`ShortQuasiGeodesics.lean`, `BCHBound.lean`, `Algorithm2BCH.lean`): Cartan
  decomposition $\mathfrak{so}(p+q) = \mathfrak{v} \oplus \mathfrak{h}$ and bracket relations,
  factorization rewrite with arbitrary $c \in \mathfrak{so}(p)$, **Proposition 3**
  (`eq:short_quasigeodesic_prop`, all seven properties plus $2p \le n$ necessity and geodesic
  criterion $C B = 0$), fourth-order BCH expansion of $C(c)$ and cancellation at
  $c_1 = -\frac{1}{6} b a b^T$, rigorous Duhamel–Picard proof of the fifth-order bound
  $\|C(c_1)\|_2 \le (\frac{7}{216} + \frac{1}{1-\delta})\delta^5$ for
  $\delta = \max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$, and **Algorithm 2**
  (`alg:short_quasigeodesic`) end-to-end correctness.
- **Sections 4–5**: Section 4 reports numerical experiments on $\mathrm{St}(200, 30)$ and
  $\mathrm{St}(200, p)$ (Figure 1, Table 1) and a matrix-size complexity remark; Section 5 is
  prose conclusion and outlook. These empirical benchmarks carry no formal theorem statements.

## Module Map

| File | Contents | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2105_07017/Defs.lean` | Section 2 geometry & block-exponential calculus | `Stiefel`, `StiefelTangent`, `IsOrthonormalCompletion`, `exists_orthonormalCompletion`, `canonicalInner`, `covariantAccel`, `IsQuasiGeodesic`, `IsGeodesic`, `riemExp_eq_riemExpEconomy`, `exp_fromBlocks_skew_diagonal` |
| `Papers/arxiv_2105_07017/EconomyQuasiGeodesics.lean` | Section 3.1 economy-size quasi-geodesics | `IsStiefelRetraction`, `contDiff_uncurry_simpleRetraction`, `isStiefelRetraction_simpleRetraction`, `proposition_1`, `proposition_2`, `proposition_2_of_isUnit_add_one`, `prop2_counterexample_stiefel_2_1`, `prop2_counterexample_stiefel_3_2` |
| `Papers/arxiv_2105_07017/ShortQuasiGeodesics.lean` | Section 3.2 short quasi-geodesics & Cartan decomposition | `cartanV`, `cartanH`, `skewAdjoint_eq_cartanV_add_cartanH`, `proposition_3`, `two_mul_le_of_stiefel_orth`, `exists_orth_compactSVD`, `algShortQuasiGeodesic_spec` |
| `Papers/arxiv_2105_07017/BCHBound.lean` | Section 3.2 fourth-order BCH expansion & fifth-order $C$-block bound | `bchOrder4_toBlocks₂₂`, `bchOrder4_toBlocks₂₂_c1`, `hasDerivAt_exp_comp`, `bch_remainder_bound`, `norm_shortQG_C_block_le`, `exists_bch_bound_nontrivial` |
| `Papers/arxiv_2105_07017/Algorithm2BCH.lean` | End-to-end Algorithm 2 + fifth-order $C$-block bound | `algShortQuasiGeodesic_bch_spec` |

## Source & Attribution

- **Title**: *Efficient Quasi-Geodesics on the Stiefel Manifold*
- **Author(s)**: Thomas Bendokat, Ralf Zimmermann
- **Copyright**: Copyright © 2021 Thomas Bendokat, Ralf Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07017 (`arXiv:2105.07017v1`); DOI: https://doi.org/10.1007/978-3-030-80209-7_82; arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following source discrepancy was identified during formalization of
`quasigeodesics_arxiv.tex` (`arXiv:2105.07017`).

### 1. Missing Orientation / Matrix-Logarithm Domain Hypothesis in Proposition 2 and Algorithm 1

- **Location**: `quasigeodesics_arxiv.tex:270-289` (`alg:simple_quasigeodesic` and `prop:QG`,
  `arXiv:2105.07017`), with the same Step 3 logarithm step in Algorithm 2
  (`quasigeodesics_arxiv.tex:385-402`, `alg:short_quasigeodesic`).
- **Source statement**: Proposition 2 states without further hypothesis on $U, \tilde{U} \in
  \mathrm{St}(n, p)$ that Algorithm 1 returns a quasi-geodesic $\gamma$ connecting $U$ and
  $\tilde{U}$, where Step 2 forms the orthogonal polar factor $R := \tilde{Q}\tilde{R}^T \in
  \mathrm{O}(p)$ from an SVD $\tilde{U}^T U = \tilde{Q}\tilde{S}\tilde{R}^T$ and Step 4 sets
  $A := \log_m(R^T)$ (principal matrix logarithm, defined at `quasigeodesics_arxiv.tex:172`).
- **Discrepancy**: When $\det(\tilde{U}^T U) < 0$, every SVD of $\tilde{U}^T U$ yields an
  orthogonal factor $R$ with $\det(R) = -1$. Since $\det(\exp_m(A)) = e^{\mathrm{tr}(A)} > 0$ for
  every real matrix $A \in \mathbb{R}^{p \times p}$, no real matrix $A$ (and in particular no
  skew-symmetric $A \in \mathfrak{so}(p)$) satisfies $\exp_m(A) = R^T$. Even when $\det(R) = 1$,
  the real principal matrix logarithm requires that $-1$ is not an eigenvalue of $R$ (i.e.,
  $R^T + I_p$ is invertible), though a non-principal real skew-symmetric logarithm always exists
  for $R \in \mathrm{SO}(p)$.
- **Formal counterexamples** (proved under standard Lean axioms in
  `Papers/arxiv_2105_07017/EconomyQuasiGeodesics.lean`):
  - `Papers.arxiv_2105_07017.prop2_counterexample_stiefel_2_1`: $U = (1, 0)^T$,
    $\tilde{U} = (-1, 0)^T \in \mathrm{St}(2, 1)$ give $\det(R) = -1$ for every full SVD of
    $\tilde{U}^T U$, so no real matrix $A$ satisfies $\exp_m(A) = R^T$.
  - `Papers.arxiv_2105_07017.prop2_counterexample_stiefel_3_2`: $U = \begin{pmatrix} 1 & 0 \\
    0 & 1 \\ 0 & 0 \end{pmatrix}$, $\tilde{U} = \begin{pmatrix} -1 & 0 \\ 0 & 1 \\ 0 & 0
    \end{pmatrix} \in \mathrm{St}(3, 2)$ likewise force $\det(R) = -1$ and non-existence of any
    real logarithm $A$ with $\exp_m(A) = R^T$.
- **Sharp repair**: Assuming $A \in \mathfrak{so}(p)$ satisfies $\exp_m(A) = R^T$ (or concretely
  assuming $R^T + I_p$ is invertible and taking $A = \log_{\mathrm{prin}}(R^T)$ via
  `LieAlgebra.principalRealMatrixLog`), every conclusion of Proposition 2 holds verbatim:
  `Papers.arxiv_2105_07017.proposition_2` and
  `Papers.arxiv_2105_07017.proposition_2_of_isUnit_add_one`. Likewise,
  `Papers.arxiv_2105_07017.algShortQuasiGeodesic_spec` and
  `Papers.arxiv_2105_07017.algShortQuasiGeodesic_bch_spec` establish the full specification of
  Algorithm 2 under the same explicit logarithm hypothesis on Step 3 (and for Step 8, the
  principal logarithm automatically exists and is skew-symmetric whenever
  $\max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$).
