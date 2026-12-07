# Complex Solutions to Maxwell's Equations (`arXiv:2101.09534v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sachin Munshi and Rongwei Yang, *Complex solutions to Maxwell's equations* (arXiv metadata title: *Maxwell's Equations in Complex Variables*, `arXiv:2101.09534v1`, 2021).

## Formalization Notes

The following minor sign and constant discrepancies appear in Sachin Munshi and Rongwei Yang, *Complex solutions to Maxwell's equations* (`arXiv:2101.09534v1`, 2021). All main theorems of the paper remain valid as corrected below.

### 1. Sign of $E_1, B_1$ in Example 4.4 (Section 4.1, line 611)

- **Source location**: `arXiv:2101.09534v1`, Section 4.1, Example 4.4, display following eq. (4.14) (`\label{eq:3.30}`, lines 590–612).
- **Note**: For $\tau(z) = f_1(dz_1 + d\bar{z}_1) + f_2(dz_2 + d\bar{z}_2)$ with $f_1(z) = m z_1 + c_1$ and $f_2(z) = m z_2 + c_2$, eq. (4.14) (lines 606–607) holds with $F = d\tau = m(dz_1\wedge d\bar{z}_1 + dz_2\wedge d\bar{z}_2) = -2im(dx_0\wedge dx_1 + dx_2\wedge dx_3)$. Comparing with eq. (3.10) (also eq. (1.4), `\label{eq:3.17}`), $F = -dx_0\wedge(E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3) - B_1\,dx_2\wedge dx_3 + B_2\,dx_1\wedge dx_3 - B_3\,dx_1\wedge dx_2$, matching the $dx_0\wedge dx_1$ and $dx_2\wedge dx_3$ coefficients yields $-E_1 = -2im$ and $-B_1 = -2im$, hence $E_1 = B_1 = +2im$ rather than $-2im$ (line 611).
- **Lean verification**: [`Papers.arxiv_2101_09534.example_4_4_printed_sign_counterexample`](Papers/arxiv_2101_09534/Euclidean.lean) (counterexample to $E_1 = B_1 = -2im$ for $m \neq 0$) and [`Papers.arxiv_2101_09534.example_4_4`](Papers/arxiv_2101_09534/Euclidean.lean) (amended statement with $E_1 = B_1 = +2im$).

### 2. Self-Duality of Example 4.7 (Section 4.1, line 713)

- **Source location**: `arXiv:2101.09534v1`, Section 4.1, Example 4.7 (line 713).
- **Note**: The manuscript proposes $f_1 = 2\bar{z}_1 - z_2$, $f_2 = z_1 + 2\bar{z}_2$, $f_{\bar{1}} = z_1 + \bar{z}_1$, $f_{\bar{2}} = z_2 + \bar{z}_2$ as an example satisfying the harmonic vacuum condition of Theorem 4.5 while failing Euclidean self-duality and anti-self-duality. However, for these potentials we have
  $$\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1 = 1 - 2 = -1 = 1 - 2 = \partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2,$$
  and $\partial_1 f_{\bar{2}} - \bar{\partial}_2 f_1 = \partial_2 f_{\bar{1}} - \bar{\partial}_1 f_2 = 0$, so $F_\omega$ is in fact Euclidean self-dual. Modifying $f_{\bar{1}}$ to $2z_1 + \bar{z}_1$ (keeping $f_1, f_2, f_{\bar{2}}$ unchanged) preserves harmonicity and $\bar{\partial}_1 f_1 + \bar{\partial}_2 f_2 + \partial_1 f_{\bar{1}} + \partial_2 f_{\bar{2}} = 7$ (constant) while giving $\partial_1 f_{\bar{1}} - \bar{\partial}_1 f_1 = 0 \neq -1 = \partial_2 f_{\bar{2}} - \bar{\partial}_2 f_2$, which is neither Euclidean self-dual nor anti-self-dual.
- **Lean verification**: [`Papers.arxiv_2101_09534.example_4_7_printed_is_selfDual`](Papers/arxiv_2101_09534/Euclidean.lean) (counterexample to non-self-duality of the printed potentials) and [`Papers.arxiv_2101_09534.example_4_7_repaired`](Papers/arxiv_2101_09534/Euclidean.lean) (verified repaired example).

### 3. Intermediate Sign in the Proof of Corollary 4.10 (Section 4.2, lines 794–798)

- **Source location**: `arXiv:2101.09534v1`, Section 4.2, proof of Corollary 4.10 (lines 794–798).
- **Note**: The statement of Corollary 4.10 (lines 786–789) is exact. In its proof, substituting the Minkowski self-duality relations $F_{2\bar{1}} = i F_{12}$, $F_{\bar{1}\bar{2}} = i F_{1\bar{2}}$, and $F_{2\bar{2}} = i F_{1\bar{1}}$ of eq. (4.24) (`\label{eq:3.34}`) into eq. (4.5) (`\label{eq:angle}`, lines 521–522) gives $2(i+1)\overline{(i-1)}|F_{1\bar{2}}|^2 = -2(1+i)^2|F_{1\bar{2}}|^2 = -4i|F_{1\bar{2}}|^2$ for the third term (whereas line 794 of the manuscript wrote $+2(1+i)^2|F_{1\bar{2}}|^2$), yielding
  $$\langle \mathbf{E}, \mathbf{B}\rangle = -4i\left(|F_{1\bar{1}}|^2 + |F_{12}|^2 + |F_{1\bar{2}}|^2\right)$$
  (and $+4i(|F_{1\bar{1}}|^2 + |F_{12}|^2 + |F_{1\bar{2}}|^2)$ in the anti-self-dual case), rather than $-|F_{1\bar{2}}|^2$ inside the parentheses.
- **Lean verification**: [`Papers.arxiv_2101_09534.cor_4_10_selfDual`](Papers/arxiv_2101_09534/Minkowski.lean), [`Papers.arxiv_2101_09534.cor_4_10_antiSelfDual`](Papers/arxiv_2101_09534/Minkowski.lean), and [`Papers.arxiv_2101_09534.cor_4_10_real`](Papers/arxiv_2101_09534/Minkowski.lean).

### 4. Scalar Factor in Example 4.12 (Section 4.2, line 836)

- **Source location**: `arXiv:2101.09534v1`, Section 4.2, Example 4.12 (line 836).
- **Note**: For $f_1(z) = z_1^2 h(z_2) + g(z_2)$ and $f_2(z) = \frac{z_1^3}{3}\partial_2 h(z_2)$ with entire functions $g, h$, under the d'Alembertian $\Box = \partial_{x_0}^2 - \partial_{x_1}^2 - \partial_{x_2}^2 - \partial_{x_3}^2 = 2(\partial_1^2 + \bar{\partial}_1^2 - 2\partial_2\bar{\partial}_2)$ of eq. (4.20) (`\label{eq:3.19b}`) and Lemma 4.8 (eq. (4.22)), we have $\partial_1^2(z_1^2) = 2$ and $\partial_1^2(z_1^3/3) = 2 z_1$, so
  $$\Box f_1(z) = 4 h(z_2), \qquad \Box f_2(z) = 4 z_1 \partial_2 h(z_2)$$
  (printed as $2 h(z_2)$ and $2 z_1 \partial_2 h(z_2)$). All qualitative conclusions of Example 4.12 and Corollary 4.13 (non-wavelikeness of $\omega$ when $h \neq 0$ and wavelikeness of $F_\omega$) hold without change.
- **Lean verification**: [`Papers.arxiv_2101_09534.example_4_12`](Papers/arxiv_2101_09534/MinkowskiSolutions.lean) and [`Papers.arxiv_2101_09534.cor_4_13`](Papers/arxiv_2101_09534/MinkowskiSolutions.lean).

### 5. Orientation Sign and Coefficients in Corollary 5.1 and Section 5 Co-Differential Displays (lines 888, 912–917, and 930–937)

- **Source location**: `arXiv:2101.09534v1`, Section 5, Corollary 5.1 (line 888), eqs. (5.1)–(5.4) (`\label{eq:3.38}`–`\label{eq:3.41}`, lines 906–918), and the two unnumbered $d\star F_\omega$ displays (lines 930–937).
- **Note**:
  1. In eq. (5.3) (`\label{eq:3.40}`, line 912), taking the exterior derivative of eq. (5.2) (`\label{eq:3.39}`) yields $\frac{1}{2}(\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}})\,dz_1\wedge dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2 = +2(\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}})\,dx_0\wedge dx_1\wedge dx_2\wedge dx_3$ (the manuscript writes $dz_1\wedge d\bar{z}_1\wedge dz_2\wedge d\bar{z}_2 = -dz_1\wedge dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$). With $\star(dx_0\wedge dx_1\wedge dx_2\wedge dx_3) = -1$ (line 915), eq. (5.1) (`\label{eq:3.38}`) gives $d^*_{\mathrm{Mink}}\omega = \star_{\mathrm{Mink}} d\star_{\mathrm{Mink}}\omega = -2(\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}})$ in eq. (5.4) (`\label{eq:3.41}`), so the Minkowski sum in Theorem 4.15 is $-\frac{1}{2} d^*_{\mathrm{Mink}}\omega$ in Corollary 5.1 (printed as $+\frac{1}{2} d^*_{\mathrm{Mink}}\omega$ on line 888), matching the real-variable formula $d^*\omega = -(\partial_{x_0}\phi + \partial_{x_1} A_1 + \partial_{x_2} A_2 + \partial_{x_3} A_3)$ on line 924.
  2. In the unified Euclidean identity (lines 930–932), the coefficients of $\nabla^2 f_j, \nabla^2 f_{\bar{j}}$ are $\frac{1}{2}\nabla^2$ rather than $2\nabla^2$, and the second and fourth basis terms carry minus signs:
     $$d\star_{\mathrm{Eucl}} F_\omega = \left(\tfrac{1}{2}\nabla^2 f_2 + \tfrac{1}{2}\partial_2 d^*\omega\right)dz_1\wedge dz_2\wedge d\bar{z}_1 - \left(\tfrac{1}{2}\nabla^2 f_1 + \tfrac{1}{2}\partial_1 d^*\omega\right)dz_1\wedge dz_2\wedge d\bar{z}_2 + \left(\tfrac{1}{2}\nabla^2 f_{\bar{2}} + \tfrac{1}{2}\bar{\partial}_2 d^*\omega\right)dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2 - \left(\tfrac{1}{2}\nabla^2 f_{\bar{1}} + \tfrac{1}{2}\bar{\partial}_1 d^*\omega\right)dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2.$$
  3. In the unified Minkowski identity (lines 936–937), the operator is $\Box$ (first-order in $\Box$, printed as $\Box^2$), and the basis order for $f_{\bar{1}}$ and $f_1$ is $dz_1\wedge dz_2\wedge d\bar{z}_2$ and $dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2$ respectively:
     $$2\,d\star_{\mathrm{Mink}} F_\omega = \left(-\Box f_2 - \partial_2 d^*\omega\right)dz_1\wedge dz_2\wedge d\bar{z}_1 + \left(-\Box f_{\bar{1}} - \bar{\partial}_1 d^*\omega\right)dz_1\wedge dz_2\wedge d\bar{z}_2 + \left(-\Box f_{\bar{2}} - \bar{\partial}_2 d^*\omega\right)dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2 + \left(-\Box f_1 - \partial_1 d^*\omega\right)dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2.$$
- **Lean verification**: [`Papers.arxiv_2101_09534.cor_5_1`](Papers/arxiv_2101_09534/LorenzGauge.lean), [`Papers.arxiv_2101_09534.codiffMink1_complexPotentialForm`](Papers/arxiv_2101_09534/LorenzGauge.lean), [`Papers.arxiv_2101_09534.codiffMink1_potentialOneForm`](Papers/arxiv_2101_09534/LorenzGauge.lean), [`Papers.arxiv_2101_09534.extDeriv_hodgeEucl2_curvatureForm_eq_laplacian_codiff`](Papers/arxiv_2101_09534/LorenzGauge.lean), [`Papers.arxiv_2101_09534.two_mul_extDeriv_hodgeMink2_curvatureForm_eq_dAlembert_codiff`](Papers/arxiv_2101_09534/LorenzGauge.lean), and [`Papers.arxiv_2101_09534.cor_5_2_eucl`](Papers/arxiv_2101_09534/LorenzGauge.lean) / [`Papers.arxiv_2101_09534.cor_5_2_mink`](Papers/arxiv_2101_09534/LorenzGauge.lean).

### 6. Sign Conventions in the Differential-Form Maxwell Equations (Section 3.2, lines 437–457)

- **Source location**: `arXiv:2101.09534v1`, Section 3.2, eqs. (3.9)–(3.12) (`\label{eq:3.16}`–`\label{eq:3.19}`, lines 437–457).
- **Note**:
  1. For $\omega = \phi\,dx_0 - A_1\,dx_1 - A_2\,dx_2 - A_3\,dx_3$ (line 437) with $\mathbf{B} = \nabla \times \mathbf{A}$ and $\mathbf{E} = -\partial_{x_0}\mathbf{A} - \nabla\phi$ (eqs. (3.2)–(3.3), `\label{eq:3.9}`–`\label{eq:3.10}`), exterior differentiation yields $d\omega = +dx_0 \wedge (E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3) - B_1\,dx_2 \wedge dx_3 + B_2\,dx_1 \wedge dx_3 - B_3\,dx_1 \wedge dx_2$, whereas eq. (3.10) (also eq. (1.4), `\label{eq:3.17}`, lines 450–451, used consistently throughout Section 4) prints $-dx_0 \wedge (E_1\,dx_1 + E_2\,dx_2 + E_3\,dx_3)$.
  2. Under the $(+,-,-,-)$ Minkowski metric $\mathrm{diag}(1,-1,-1,-1)$ of eq. (2.2) (`\label{eq:3.19a}`) and Example 2.9, for the Faraday $2$-form $F$ of eq. (3.10) and $J = \rho\,dx_0 + J_1\,dx_1 + J_2\,dx_2 + J_3\,dx_3$ (eq. (3.9), `\label{eq:3.16}`), $dF = 0$ and $\star_{\mathrm{Mink}} d\star_{\mathrm{Mink}} F = J$ are equivalent to $\nabla \cdot \mathbf{B} = 0$, $\nabla \times \mathbf{E} - \partial_{x_0}\mathbf{B} = 0$, $\nabla \cdot \mathbf{E} = \rho$, and $\nabla \times \mathbf{B} + \partial_{x_0}\mathbf{E} = \mathbf{J}$ (which corresponds to eqs. (3.1a)–(3.1d) under time-reversal / $\mathbf{B} \mapsto -\mathbf{B}$ when $\mathbf{J} = 0$).
- **Lean verification**: [`Papers.arxiv_2101_09534.extDeriv_potentialOneForm_eq_faradayForm`](Papers/arxiv_2101_09534/Maxwell.lean), [`Papers.arxiv_2101_09534.isMinkMaxwell_faradayForm_iff`](Papers/arxiv_2101_09534/Maxwell.lean), [`Papers.arxiv_2101_09534.isMinkVacuumMaxwell_faradayForm_iff_isClassicalVacuumMaxwell`](Papers/arxiv_2101_09534/Maxwell.lean), and [`Papers.arxiv_2101_09534.eq_3_19_current_sign_counterexample`](Papers/arxiv_2101_09534/Maxwell.lean).

## Source & Attribution

- **Manuscript Title**: *Complex solutions to Maxwell's equations* (arXiv metadata title: *Maxwell's Equations in Complex Variables*)
- **Authors**: Sachin Munshi, Rongwei Yang
- **Source**: [`arXiv:2101.09534v1`](https://arxiv.org/abs/2101.09534v1) (`math.AP`, submitted 2021-01-23)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Attribution Notice**: Adapted (AI-generated Lean 4 formalization) from Sachin Munshi and Rongwei Yang, *Maxwell's Equations in Complex Variables* (`arXiv:2101.09534v1`, copyright © 2021 the authors, CC BY 4.0). Mathematical definitions, theorem statements, and proofs are formalized in Lean 4 without warranties; no endorsement by the original authors is implied.

## Scope

All results from Sections 1–5 of `arXiv:2101.09534v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 1 & Section 2 (`Coords.lean`, `Forms.lean`)**: Identification $\mathbb{R}^4 \simeq \mathbb{C}^2$ via $z_1 = x_0 + i x_1$ and $z_2 = x_2 + i x_3$, Wirtinger derivatives $\partial_1, \partial_2, \bar{\partial}_1, \bar{\partial}_2$, Euclidean Laplacian $\nabla^2$, Minkowski d'Alembertian $\Box$ (Lemma 4.8), complex differential $k$-forms on $\mathbb{C}^2$, Dolbeault decomposition $d = \partial + \bar{\partial}$, Euclidean and Minkowski Hodge star operators $\star$, and self-dual / anti-self-dual 2-form criteria.
- **Section 3 (`Maxwell.lean`)**: Classical 3-vector Maxwell equations, differential-form Maxwell equations $dF = 0$ and $d\star F = \star J$, Remark 3.1, complex potential 1-form $\omega = f_1\,dz_1 + f_2\,dz_2 + f_{\bar{1}}\,d\bar{z}_1 + f_{\bar{2}}\,d\bar{z}_2$, curvature 2-form $F_\omega = d\omega$, electric and magnetic field extraction $(\mathbf{E}, \mathbf{B})$, and energy density / orthogonality identities.
- **Section 4.1 (`Euclidean.lean`)**: Euclidean self-duality / anti-self-duality criteria for $F_\omega$, holomorphic vacuum solutions (Corollary 4.1, Proposition 4.2, Corollary 4.3), non-holomorphic self-dual solutions (Example 4.4), inhomogeneous Maxwell equations and characterization of harmonic vacuum solutions (Theorem 4.5 / Theorem 1.1), and Examples 4.6 and 4.7.
- **Section 4.2 (`Minkowski.lean`, `MinkowskiSolutions.lean`)**: Wavelike potentials and curvature 2-forms (Definition 4.9), Minkowski Hodge star $\star_{\mathrm{Mink}} F_\omega$, self-duality / anti-self-duality criteria, orthogonality of $\mathbf{E}$ and $\mathbf{B}$ (Corollary 4.10), holomorphic vacuum solutions (Proposition 4.11), non-holomorphic vacuum solutions (Example 4.12), non-wavelike complex solutions (Corollary 4.13 / Theorem 1.2), and general Minkowski vacuum characterization (Theorem 4.15).
- **Section 5 (`LorenzGauge.lean`, `GaugeInvariance.lean`)**: Euclidean and Minkowski co-differentials $d^*\omega$, Hodge Laplacians $\Delta$, Lorenz gauge condition ($d^*\omega$ constant, Corollary 5.1), unified expressions for $d\star F_\omega$, equivalence of Lorenz gauge, harmonicity/wavelikeness, and HL-harmonicity (Corollary 5.2), gauge transformations $\omega' = \omega + du$, and harmonicity / wavelikeness of vacuum curvature fields (Corollary 5.3).

Minor sign and constant discrepancies in intermediate formulas of `arXiv:2101.09534v1` are documented with verified counterexamples and corrected theorems in `## Formalization Notes`.

## Module Map

| File | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Coords.lean`](Papers/arxiv_2101_09534/Coords.lean) | §2.1, §4.2 (Lem. 4.8) | `spacetimeToC2`, `del1`, `del2`, `delBar1`, `delBar2`, `euclLaplacian`, `dAlembert`, `dAlembertReal_eq_dAlembert` |
| [`Forms.lean`](Papers/arxiv_2101_09534/Forms.lean) | §2.2–§2.3 | `FormC2`, `extDeriv_zeroForm_eq_del_add_delBar`, `hodgeEucl1`–`hodgeEucl4`, `hodgeMink2`, `hodgeMink3`, `IsEuclSelfDual2`, `IsMinkSelfDual2` |
| [`Maxwell.lean`](Papers/arxiv_2101_09534/Maxwell.lean) | §3 (Rem. 3.1) | `IsClassicalMaxwell`, `IsEuclMaxwell`, `IsMinkMaxwell`, `extDeriv_potentialOneForm_eq_faradayForm`, `isMinkMaxwell_faradayForm_iff`, `remark_3_1_*`, `complexPotentialForm`, `curvatureForm`, `ebInner_eq` |
| [`Euclidean.lean`](Papers/arxiv_2101_09534/Euclidean.lean) | §4.1, §1 (Thm. 1.1) | `cor_4_1`, `prop_4_2`, `cor_4_3`, `example_4_4`, `thm_4_5`, `example_4_6`, `example_4_7_repaired` |
| [`Minkowski.lean`](Papers/arxiv_2101_09534/Minkowski.lean) | §4.2 (Def. 4.9, Cor. 4.10) | `IsWavelikePotential`, `IsWavelikeCurvature`, `cor_4_10_selfDual`, `cor_4_10_antiSelfDual`, `cor_4_10_real` |
| [`MinkowskiSolutions.lean`](Papers/arxiv_2101_09534/MinkowskiSolutions.lean) | §4.2, §1 (Thm. 1.2) | `prop_4_11`, `example_4_12`, `cor_4_13`, `thm_4_15` |
| [`LorenzGauge.lean`](Papers/arxiv_2101_09534/LorenzGauge.lean) | §5 (Cor. 5.1, Cor. 5.2) | `codiffEucl1`, `codiffMink1`, `hodgeLaplacianEucl1`, `hodgeLaplacianMink1`, `cor_5_1`, `cor_5_2_eucl`, `cor_5_2_mink` |
| [`GaugeInvariance.lean`](Papers/arxiv_2101_09534/GaugeInvariance.lean) | §5 (Cor. 5.3) | `gauge_transform_curvatureForm`, `gauge1_eucl`, `gauge2_mink`, `cor_5_3_eucl`, `cor_5_3_mink`, `cor_5_3_via_gauge_*` |
| [`../arxiv_2101_09534.lean`](Papers/arxiv_2101_09534/) | All | Top-level barrel module re-exporting all submodules |
