# Formalization of *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Pascal Steinke's *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019v1`, 2021-12-11), verified inside `namespace Papers.arxiv_2112_06019` on top of canonical carriers in `Mathlib`, `TauCeti`, and `PaperLib.Analysis.OperatorBV`, with the entire package proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source `BVA_Inequalities_arxiv.tex` of Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions*, `arXiv:2112.06019v1` (2021-12-11). Note that `BVA_Inequalities_arxiv.tex` uses a single shared `theorem` counter across theorems, corollaries, propositions, and numbered remarks. Every discrepancy / constant refinement below is accompanied by a concrete witness in `Papers/arxiv_2112_06019/ErrataWitnesses.lean` proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Outer-normal jump sign in extension by zero (Corollary 3)

- **Compiled location**: `BVA_Inequalities_arxiv.tex`, Corollary 3 (Section 2.2, lines 383–391; display equation at line 388).
- **Printed statement**: Specifies $\nu \colon \partial\Omega \to \mathbb{R}^d$ as the **outer** unit normal of $\Omega$ (line 390) and writes
  $$\mathbb{A} \overline{u} = \mathbb{A} u \llcorner \Omega + (\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^{d-1}\llcorner\partial\Omega,$$
  where $v \otimes_{\mathbb{A}} \xi \coloneqq \sum_{j=1}^d \xi_j \mathbb{A}_j v = \mathbb{A}[\xi](v)$ (line 320).
- **Note**: With $\nu$ the **outer** unit normal of $\Omega$, the Gauss–Green theorem $\int_\Omega \mathrm{div}\,\Phi\,dx = \int_{\partial\Omega} \langle \Phi, \nu \rangle\,d\mathcal{H}^{d-1}$ gives, for every test field $\varphi \in C_c^\infty(\mathbb{R}^d; W)$,
  $$\int_{\mathbb{R}^d} \langle \mathbf{1}_\Omega u, \mathbb{A}^* \varphi \rangle\,dx = -\int_\Omega \langle \varphi, d(\mathbb{A} u) \rangle + \int_{\partial\Omega} \langle \varphi, \mathbb{A}[\nu](\mathrm{tr}\,u) \rangle\,d\mathcal{H}^{d-1} = -\int_{\mathbb{R}^d} \langle \varphi, d\bigl((\mathbb{A} u)\llcorner\Omega - (\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^{d-1}\llcorner\partial\Omega\bigr) \rangle.$$
  Thus the boundary jump carries a **minus** sign for the outer normal (or `+` for the inner unit normal), while the total variation still adds ($|\mathbb{A}(\mathbf{1}_\Omega u)|(\mathbb{R}^d) = |\mathbb{A} u|(\Omega) + \int_{\partial\Omega} \|\mathbb{A}[\nu](\mathrm{tr}\,u)\|\,d\mathcal{H}^{d-1}$) because $\Omega$ and $\partial\Omega$ are disjoint.
- **Witness**: `Papers.arxiv_2112_06019.erratum1_extension_by_zero_outerNormal_sign` ($d = 1$, $\Omega = (-1, 1)$, $\mathbb{A} = \nabla$, $u \equiv 1$: $\mathbf{1}_{(-1, 1)}$ has distributional derivative $\delta_{-1} - \delta_1 = -(\mathrm{tr}(u) \otimes_{\nabla} \nu)\,\mathcal{H}^0\llcorner\{-1, 1\}$, which differs from the `+` sign).
- **Formalized statement**: `Papers.arxiv_2112_06019.extension_by_zero_for_bva` records the exact distributional derivative measure with `-` for `TauCeti.outerNormal` together with the exact additive total-variation identity.

---

### 2. Boundary containment assumption for the trace Poincaré inequality (Remark 7 & Theorem 8)

- **Compiled location**: `BVA_Inequalities_arxiv.tex`, Remark 7 (Section 3.3, line 680) and Theorem 8 (Section 3.3, line 719).
- **Printed statement**: Assumes an open set $\omega \subset \mathbb{R}^d$ such that $\Omega \cap \omega \neq \emptyset$ has Lipschitz boundary and a nonempty Lipschitz hypersurface $\Gamma \subseteq \partial\omega \cap \overline{\Omega}$, defining $\mathrm{tr}_\Gamma u$ as the trace on $\Omega \cap \omega$ restricted to $\Gamma$.
- **Note**: The set $\partial\omega \cap \overline{\Omega}$ strictly contains $\partial(\Omega \cap \omega) \cap \partial\omega$ whenever $\partial\omega$ touches $\partial\Omega$ away from $\overline{\Omega \cap \omega}$. In that case $\Gamma$ can be disjoint from $\overline{\Omega \cap \omega}$, so $\mathcal{H}^{d-1}\llcorner(\partial(\Omega \cap \omega) \cap \Gamma) = 0$; the restricted trace vanishes identically, making $\Pi_\Gamma(\mathrm{tr}_\Gamma u) = 0$ even for nonzero nullspace elements such as constants $u \equiv 1$.
- **Witness**: `Papers.arxiv_2112_06019.erratum2_trace_poincare_insufficient_boundary_assumption` ($d = 1$, $\Omega = (-2, 2)$, $\omega = (-3, -2) \cup (1, 2)$ so $\Omega \cap \omega = (1, 2)$ is a bounded Lipschitz domain, $\Gamma = \{-2\} \subseteq \partial\omega \cap \overline{\Omega}$, yet $\Gamma \cap \overline{\Omega \cap \omega} = \emptyset$, $\mathcal{H}^0\llcorner(\partial(\Omega \cap \omega) \cap \Gamma) = 0$, and $u \equiv 1$ violates $\|u - 0\|_{L^1(\Omega)} \le C |\nabla u|(\Omega) = 0$).
- **Amended hypothesis**: `Papers.arxiv_2112_06019.trace_poincare_inequality_for_bva` replaces $\Gamma \subseteq \partial\omega \cap \overline{\Omega}$ by $\Gamma \subseteq \partial(\Omega \cap \omega)$.

---

### 3. Generic constant reuse across aligned display lines in the trace-style Sobolev inequality (Theorem 11)

- **Compiled location**: `BVA_Inequalities_arxiv.tex`, Theorem 11 (Section 3.4, lines 892–920; aligned display at lines 902–918).
- **Printed statement**: States that there exists $C > 0$ such that for all $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$,
  $$\|u\|_{L^{d/(d-1)}(\Omega)} \le C \bigl(|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1(\partial\Omega)}\bigr) \le C \bigl(|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)}\bigr).$$
- **Refinement**: Following standard PDE convention, $C$ denotes a generic constant allowed to change between lines by an operator-dependent factor $\max(1, \|\mathbb{A}\|)$. Interpreting both occurrences of $C > 0$ as the **same** literal real number fails whenever $\|\mathbb{A}\| > 1$, because $\|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1(\partial\Omega)}$ can exceed $\|\mathrm{tr}(u)\|_{L^1(\partial\Omega)}$ while $|\mathbb{A} u|(\Omega) = 0$.
- **Witness**: `Papers.arxiv_2112_06019.erratum3_sobolev_trace_same_constant_counterexample` ($d = 1$, $\Omega = (-1, 1)$, $\mathbb{A} = 2\nabla$, $u \equiv 1$: $|\mathbb{A} u|(\Omega) = 0$, $\|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1(\partial\Omega)} = 2 \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)} > 0$, so $C (0 + \|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1}) \le C (0 + \|\mathrm{tr}(u)\|_{L^1})$ fails for every $C > 0$).
- **Formalized statements**: `Papers.arxiv_2112_06019.sobolev_ineq_trace_style` proves the two-step chain with explicit constants $C_1 > 0$ and $C_2 = C_1 \max(1, \|\mathbb{A}\|)$, and `Papers.arxiv_2112_06019.sobolev_ineq_trace_style_norm` provides the single-constant outer bound $\|u\|_{L^{d/(d-1)}(\Omega)} \le C (|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)})$.

## Source & Attribution

- **Title**: *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions*
- **Author(s)**: Pascal Steinke
- **Copyright**: Copyright © 2021 Pascal Steinke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.06019 (`arXiv:2112.06019`, specifically `arXiv:2112.06019v1`, 2021-12-11); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Map

Note that `BVA_Inequalities_arxiv.tex` uses a separate counter for `definition` (Definitions 1–3) and a single shared counter for `theorem` / `corollary` / `proposition` / `remark` (Theorems 1, 2, Corollary 3, Theorems 4, 5, Proposition 6, Remark 7, Theorem 8, Corollary 9, Theorems 10, 11).

| Paper item (`BVA_Inequalities_arxiv.tex`) | Module | Lean declaration(s) in `Papers.arxiv_2112_06019` |
|:--- |:--- |:--- |
| Section 1 variational functional $\mathscr{F}[v]$ & $W^{\mathbb{A}, 1}(\Omega)$ coercivity (lines 208–216) | `Coercivity.lean` | `energyFunctional`, `energyFunctional_def`, `energyFunctional_ge_mul_weakDerivLp_norm`, `energyFunctional_coercive_wap1_hypersurface`, `energyFunctional_coercive_wap1_boundary` |
| Definition 1 (Section 2.1, line 240) | `Defs.lean` | `symbolFromMatrices`, `symbolFromMatrices_apply`, `firstOrderApply_symbolFromMatrices` |
| Definition 2 (Section 2.1, line 257) & Riesz / LSC / strict-density remarks (lines 288–304) | `Defs.lean`, `Coercivity.lean` | `BVAOn`, `bvaNorm_eq`, `adjointSymbolCLM_symbolFromMatrices`, `firstOrderApply_adjointSymbolCLM_symbolFromMatrices`, `memBVA_iff_exists_hasADerivMeasure`, `bva_aTotalVariationOn_lowerSemicontinuous`, `bva_smooth_strict_approximation` |
| Definition 3 ($\mathbb{K}$-ellipticity & finite-dimensional nullspace, Section 2.2, line 306) | `Defs.lean` (`OperatorBV`) | `fullGrad_isCElliptic`, `symmGrad_isCElliptic` (using `OperatorBV.IsEllipticSymbol`, `OperatorBV.IsCEllipticSymbol`, `OperatorBV.aNullspace`) |
| Theorem 1 (characterization of $\mathbb{C}$-ellipticity, Section 2.2, line 346) | `Defs.lean` | `characterization_of_c_ellipticity` |
| Theorem 2 (trace operator for $\mathrm{BV}^{\mathbb{A}}$, Section 2.2, line 369) | `Defs.lean` | `trace_for_bva` |
| Corollary 3 (extension by zero for $\mathrm{BV}^{\mathbb{A}}$, Section 2.2, line 383; see Formalization Notes §1) | `Defs.lean` | `extension_by_zero_for_bva` |
| Theorem 4 (compact embedding for $\mathrm{BV}^{\mathbb{A}}$, Section 2.2, line 395) | `Defs.lean` | `bva_compact_embedding` |
| Section 3.1 projection, Equation (1), & mean-value specialization | `Defs.lean` | `l1_estimate_projection`, `gradVecSymbol`, `isCEllipticSymbol_gradVecSymbol`, `nullspaceProjection_eq_meanValue_fullGrad`, `bvaOfNullPoly` |
| Section 3.2 nullspace rigidity & Theorem 5 (uniform Poincaré inequality for $\mathrm{BV}^{\mathbb{A}}$, line 526) | `Poincare.lean` | `exists_aNullPolySpace_ae_eq_of_aTotalVariationOn_eq_zero`, `subsetNullspaceProjectionL`, `subsetNullspaceProjectionCLM`, `uniform_poincare_inequality_for_bva` |
| Proposition 6 (characterization of $\mathbb{R}$-ellipticity, Section 3.3, line 643) | `TracePoincare.lean` | `characterization_of_r_ellipticity` |
| Remark 7 (Section 3.3, line 676) & Figure 1 (line 685) | `TracePoincare.lean` | `subdomainTraceCLM`, `subdomainTraceCLM_ae_eq_of_continuousOn`, `choice_of_trace_left_right_example`, `figure_for_gamma_witness` |
| Theorem 8 (trace Poincaré inequality for $\mathrm{BV}^{\mathbb{A}}$, Equation (4), Section 3.3, line 715; see Formalization Notes §2) | `TracePoincare.lean` | `hypersurfaceNullspaceProjectionL`, `hypersurfaceNullspaceProjectionCLM`, `trace_poincare_inequality_for_bva` |
| Section 3.3 ball-scaling remark (line 822) | `ScalingMeasure.lean`, `ScalingNullspace.lean`, `BallScaling.lean` | `aTotalVariationOn_comp_scaleShift`, `rescaleNullPoly`, `nullspaceProjectionL_eq_iff`, `subdomainTraceCLM_self_eq_bvaFrontierTraceCLM`, `ball_trace_poincare_linear_scaling` |
| Corollary 9 (trace Poincaré inequality for $W^{\mathbb{A}, p}$, Section 3.3, line 828) & $W^{\mathbb{A}, p}$ trace-uniqueness remark (line 841) | `TracePoincareWAp.lean` | `wapOfNullPoly`, `hypersurfaceNullspaceProjectionLpL`, `hypersurfaceNullspaceProjectionLpCLM`, `trace_poincare_inequality_p`, `trace_unique_for_wap` |
| Theorem 10 (Gagliardo–Nirenberg–Sobolev inequality, Equation (5), Section 3.4, line 868) & cancelling remark (line 889) | `Sobolev.lean` | `gns_for_bva`, `c_elliptic_implies_cancelling` |
| Theorem 11 (trace-style Sobolev inequality, Section 3.4, line 892; see Formalization Notes §3) & Section 3.4 $L^1$ trace estimate (lines 852–864) | `Sobolev.lean` | `sobolev_ineq_trace_style`, `sobolev_ineq_trace_style_norm`, `l1_norm_le_aTotalVariation_add_trace` |
| Formalization notes & constant-refinement witnesses | `ErrataWitnesses.lean` | `erratum1_extension_by_zero_outerNormal_sign`, `erratum2_trace_poincare_insufficient_boundary_assumption`, `erratum3_sobolev_trace_same_constant_counterexample` |

## Upstream Horizon Modules (`PaperLib.Analysis.OperatorBV`)

Paper-independent carriers, foundational results, and literature pillars developed for this area live in `PaperLib/Analysis/OperatorBV/` (`Symbol`, `Basic`, `VariationMeasure`, `Distribution`, `Hypersurface`, `Nullspace`, `REllipticity`, `Projection`, `OperatorSobolev`, `TraceBase`, `Trace`, `CompactnessBase`, `Compactness`, `SobolevBase`, `Sobolev`, `KornBase`, and `Korn`), together with the unconditional compactness and Korn proof modules in `PaperLib/Analysis/BoundedVariation/OperatorBV/` (`SymbolFactorization`, `LipschitzStarCover`, `AveragedTaylor`, `SmithKernel`, `StarShapedMollification`, `SmithCutoffOperator`, and `StarShapedCompactness`).

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_06019
lake exe axioms --root Papers
```
