# Formalization of `arXiv:2108.10199v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections*
- **Author(s)**: Tekin Dereli, Keremcan Doğan
- **Copyright**: Copyright © 2021 Tekin Dereli, Keremcan Doğan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10199 (`arXiv:2108.10199v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization (`Papers.arxiv_2108_10199`, exported by [`Papers/arxiv_2108_10199.lean`](Papers/arxiv_2108_10199/)) covers all compiled mathematical definitions, constructions, propositions, corollaries, and proofs in `main.tex` (`arXiv:2108.10199v1`, Sections 2–3) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are built on smooth manifold and vector-bundle carriers (`IsManifold I ∞ M`, `ContMDiffVectorBundle ∞ F V I`, smooth function rings `C^∞⟮I, M; ℝ⟯`, smooth sections `Cₛ^∞⟮I; F, V⟯`, tangent/Lie-algebroid and differential-form APIs from `TauCeti`, and alternating wedge algebra from `PaperLib`). Eight statement/equation adjustments identified in `arXiv:2108.10199v1` are formalized in repaired form in the main modules and paired with real-manifold counterexamples (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Source Coverage | Summary |
| --- | --- | --- |
| [`AnchoredBundle.lean`](Papers/arxiv_2108_10199/AnchoredBundle.lean) | Section 3 (`main.tex:195–270`) | `EForm`, `AnchoredBundle`, `EConn`, `LinearEConn`, `eNonMetricity`, `connDiff`, `eSecondCovDeriv` |
| [`ContractionAndMetrics.lean`](Papers/arxiv_2108_10199/ContractionAndMetrics.lean) | Section 3 (`main.tex:250–340`) | Germ locality, local dual frames, basis-independent `traceContractL`, `EMetric`, `EMetric.sharp` (`g⁻¹`) |
| [`ManifoldMetricAffine.lean`](Papers/arxiv_2108_10199/ManifoldMetricAffine.lean) | Section 2 (`main.tex:60–194`) | Tangent-bundle exterior calculus, Palais/`d²=0`/Cartan magic, torsion, curvature, Bianchi & Ricci identities, Koszul & Levi-Civita |
| [`ManifoldLocalFrame.lean`](Papers/arxiv_2108_10199/ManifoldLocalFrame.lean) | Section 2 (`main.tex:75–194`) | Moving-frame anholonomy & connection coefficients, Cartan structure equations, differential Bianchi identities |
| [`AlmostLeibniz.lean`](Papers/arxiv_2108_10199/AlmostLeibniz.lean) | Section 3 (`Proposition 3.1`–`Proposition 3.3`, `Corollary 3.1`–`Corollary 3.2`) | Algebroid hierarchy, admissibility, `ConnAdmissibleEquiv`, `modifiedBracket`, `eTorsionOp`, repaired `Proposition 3.3` & `main.tex:400` |
| [`ProjectedBracket.lean`](Papers/arxiv_2108_10199/ProjectedBracket.lean) | Section 3 (`Proposition 3.4`, `Corollary 3.3`) | `LocalityProjector`, `projModifiedBracket`, `eCurvatureOp`/`eCurvatureTensor`, repaired `Proposition 3.4` & `main.tex:469`, `eCurvatureCoeff_localFrame` |
| [`ExamplesAlgebroids.lean`](Papers/arxiv_2108_10199/ExamplesAlgebroids.lean) | Section 3 (`Proposition 3.5`) | Almost-Lie, `H`-twisted Lie, Almost-Courant, `StandardCourantBundle` (`TM ⊕ T*M`), `Proposition 3.5` characterization |
| [`HigherCourant.lean`](Papers/arxiv_2108_10199/HigherCourant.lean) | Section 3 (`Proposition 3.6`) | `LeibnizAlgebroid`, `HigherCourantBundle` (`TM ⊕ Λ^{p+1} T*M`), `higherDorfmanBracket`, repaired `Proposition 3.6`, `p = 0` bridge |
| [`ConformalCourant.lean`](Papers/arxiv_2108_10199/ConformalCourant.lean) | Section 3 (`Proposition 3.7`) | Line-bundle `LineBundleEMetric`, `LineBundleEMetric.sharp`, `ConformalCourantAlgebroid`, `Proposition 3.7` characterization |
| [`BianchiAndCartan.lean`](Papers/arxiv_2108_10199/BianchiAndCartan.lean) | Section 3 (`Proposition 3.8`–`Proposition 3.9`, `main.tex:666–770`) | `unprojDefect`, repaired `eFirstBianchi_unprojected`/`eSecondBianchi_unprojected` (`Proposition 3.8`), `eRicciIdentity` (`Proposition 3.9`), `2`-forms, `bracketExtDeriv` |
| [`ProjectedExtDeriv.lean`](Papers/arxiv_2108_10199/ProjectedExtDeriv.lean) | Section 3 (`main.tex:715–770`) | `eExtDeriv` (`d(∇)`), `projEExtDeriv` (`\hat{d}(∇)`), graded Leibniz rules, general-degree `bracketExtDeriv_sq_apply` (`main.tex:744`) |
| [`ProjectedCartan.lean`](Papers/arxiv_2108_10199/ProjectedCartan.lean) | Section 3 (`Proposition 3.10`–`Proposition 3.12`) | Cartan structure equations (`Proposition 3.10`), `eProjTorsionOp`, repaired `Proposition 3.11`, `Proposition 3.12` differential Bianchi identities |
| [`LeviCivitaKoszul.lean`](Papers/arxiv_2108_10199/LeviCivitaKoszul.lean) | Section 3 (`Proposition 3.13`–`Proposition 3.14`) | `IsELeviCivita`, `IsEKoszul`, `Proposition 3.13` equivalence, `almostLieLeviCivita`, Schouten decomposition (`Proposition 3.14`) |
| [`GradedEFormCalculus.lean`](Papers/arxiv_2108_10199/GradedEFormCalculus.lean) | Section 3 (`main.tex:1146`) | Fiberwise `EForm` rank bound (`p > rank(E)`) and graded commutative algebra `EFormAlgebra` |
| [`LeibnizCartanCalculus.lean`](Papers/arxiv_2108_10199/LeibnizCartanCalculus.lean) | Section 3 (`Proposition 3.15`–`Proposition 3.17`, `Corollary 3.4`) | `E`-Leibniz derivatives, `Proposition 3.15`, Cartan magic (`Proposition 3.16`, `Corollary 3.4`), `Proposition 3.17`, graded derivations |
| [`Witnesses.lean`](Papers/arxiv_2108_10199/Witnesses.lean) | Joint domain witnesses | Euclidean global frame & flat connection setup; non-vacuity witnesses on `T(ℝ²)` and `𝕋^{p+1}(ℝ^d)` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) | Counterexamples (`Proposition 3.3`, `Proposition 3.4`, `main.tex:400`, `Proposition 3.6`) | Euclidean-manifold counterexamples for `Proposition 3.3`, `Proposition 3.4`, `main.tex:400`, and `Proposition 3.6` in degrees `p_paper = 1, 2` |
| [`BianchiErrataWitnesses.lean`](Papers/arxiv_2108_10199/BianchiErrataWitnesses.lean) | Projected witness & counterexamples (`main.tex:469`, `Proposition 3.8`, `main.tex:744`, `Proposition 3.11`) | Rank-4 `StandardCourantBundle (𝓡 2) ℝ²` projected witness and counterexamples for `main.tex:469`, `Proposition 3.8`, `main.tex:744`, and `Proposition 3.11` |

## Formalization Notes

This section records mathematical adjustments made relative to the compiled LaTeX source `main.tex` (*'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections*, `arXiv:2108.10199v1`), together with their repaired formalizations and counterexamples.

### Statement and Equation Adjustments

1. **Proposition 3.3 (`main.tex:373`, Section 3)**: The statement asks only that $(E, \rho, [\cdot,\cdot]_E)$ be an almost-Leibniz algebroid (omitting left-Leibniz compatibility with the locality operator $L$), whereas its proof (`main.tex:387`) applies left-Leibniz compatibility to cancel $L(Df, u, v)$. Without that hypothesis, $[u, v]_E^\nabla$ can fail the left-Leibniz rule for an almost-dull algebroid.
   - **Counterexample**: [`counterexample_pc2_without_ec5`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) on `StandardCourantBundle (𝓡 1) ℝ¹` with `L = 0` and standard flat connection.
   - **Repaired formalization**: `modifiedAlmostDull` and `modifiedAlmostLie` in [`AlmostLeibniz.lean`](Papers/arxiv_2108_10199/AlmostLeibniz.lean) assume `LocalAlmostLeibnizAlgebroid A`.

2. **Anholonomy decomposition after Proposition 3.3 (`main.tex:400`, Section 3)**: When `L(e^a, ∇'_{X_a} u, v) = L(e^a, ∇'_{X_a} v, u)`, the text writes `\gamma^a{}_{b c} = \gamma(\nabla')^a{}_{b c} + \Gamma(\nabla')^d{}_{a b} L^{e a}{}_{d c}`. The contracted indices on the second term are swapped; expanding `∇'_{X_a} X_b` yields `\gamma^a{}_{b c} = \gamma(\nabla')^a{}_{b c} + \Gamma(\nabla')^e{}_{d b} L^{a d}{}_{e c}`.
   - **Counterexample**: [`counterexample_ec19b`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) on `StandardCourantBundle (𝓡 1) ℝ¹` yields `1 ≠ 0` for the printed RHS at `(a, b, c) = (0, 1, 1)`.
   - **Repaired formalization**: `modAnholonomyCoeff_localFrame` and `anholonomyCoeff_decomp_of_symm_contraction` in [`AlmostLeibniz.lean`](Papers/arxiv_2108_10199/AlmostLeibniz.lean).

3. **Projected modified anholonomy coefficients (`main.tex:469`, Section 3)**: The second equality prints `\hat{\gamma}(\nabla)^a{}_{b c} = \gamma^a{}_{b c} - \Gamma(\nabla)^e{}_{d b} L^{a f}{}_{e c} \mathcal{P}^d{}_f`, placing the projector index on the `e^d` slot of `L` rather than on its output slot (`\Gamma(\nabla)^e{}_{d b} \mathcal{P}^a{}_f L^{f d}{}_{e c}`).
   - **Counterexample**: [`counterexample_ec26`](Papers/arxiv_2108_10199/BianchiErrataWitnesses.lean) on `StandardCourantBundle (𝓡 2) ℝ²` yields `0 ≠ -1` at `(a, b, c) = (0, 0, 1)`.
   - **Repaired formalization**: `projModAnholonomyCoeff_localFrame` in [`ProjectedBracket.lean`](Papers/arxiv_2108_10199/ProjectedBracket.lean).

4. **Proposition 3.4 (`main.tex:481`, Section 3)**: Like Proposition 3.3, the statement omits left-Leibniz compatibility between `[·, ·]_E` and `L`, and omits the locality-projector axioms for `\mathcal{P}`.
   - **Counterexample**: [`counterexample_pc3_without_ec5`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) on `StandardCourantBundle (𝓡 1) ℝ¹` with `L = 0` and `\mathcal{P} = id`.
   - **Repaired formalization**: `projModifiedPreDull` and `projModifiedPreLie` in [`ProjectedBracket.lean`](Papers/arxiv_2108_10199/ProjectedBracket.lean) take `B : LocalPreLeibnizAlgebroid A` and `P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid`.

5. **Proposition 3.6 (`main.tex:593, 620`, Section 3)**: On a higher-Courant algebroid `(\mathbb{T}^{p_{\mathrm{paper}}}(M), \rho, [\cdot,\cdot]_D, g)` (with paper degree `p_paper = p + 1 >= 1`), Proposition 3.6 states that `\nabla` is admissible iff `\iota_w d(g(u, v)) = g(\nabla_w u, v) + g(u, \nabla_w v)` for all `w \in \mathfrak{X}(E)`.
   - First, `d(g(u, v))` is a tangent `p_paper`-form while `w` is a section of `𝕋^{p_paper}(M)`, so the interior product acts through the anchor `\rho(w)` (as `main.tex:626` itself writes).
   - Second, even with `\iota_{\rho(w)}`: at `p_paper = 1` (`p = 0`), adding a nonzero term `(e^1 w) \cdot u` along `\ker \rho` preserves admissibility while violating `\iota_{\rho(w)} d(g(u, v)) = g(\nabla_w u, v) + g(u, \nabla_w v)`; and at `p_paper >= 2` (`p >= 1`), `higherCourantFlatConn` is admissible while **no** linear `E`-connection satisfies the printed identity (`pr_1^*(e^a) \wedge (\cdot)` skew-symmetrizes over all `p_paper` arguments).
   - **Counterexamples**: [`counterexample_ec31_deg_zero`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) (`p_paper = 1` on `𝕋¹(ℝ¹)`) and [`counterexample_ec31_deg_one`](Papers/arxiv_2108_10199/ErrataWitnesses.lean) (`p_paper = 2` on `𝕋²(ℝ²)`).
   - **Repaired formalization**: `higherCourant_isAdmissibleConn_iff` in [`HigherCourant.lean`](Papers/arxiv_2108_10199/HigherCourant.lean) gives the exact alternating exterior-sum equivalence over tangent vector fields `Z \in \mathfrak{X}(M)` (`higherCourantInclVec Z`), together with `higherCourant_zero_ec31_of_isAdmissibleConn` and `higherCourant_zero_ec31b` at `p_paper = 1`.

6. **Proposition 3.8 (`main.tex:670–673`, Section 3)**: Both unprojected algebraic Bianchi identities contain sign and index slips:
   - First identity (`main.tex:670`): prints `+ \nabla_{(1 - \mathcal{P}) L(e^a, \nabla_{X_a} u, v)} w + [[u, v]_E^\nabla, w]_E^\nabla` instead of `- \nabla_{(1 - \mathcal{P}) L(e^a, \nabla_{X_a} u, v)} w - [[u, v]_E^\nabla, w]_E^\nabla`.
   - Second identity (`main.tex:671–673`): in the first two defect terms inside the cyclic sum over `(u, v, w)`, prints `(u, v)` instead of `(v, w)` and flips the signs of all three defect terms (`+ \nabla_u \nabla_{K(u, v)} w' - \nabla_{K(u, v)} \nabla_u w' - \nabla_{K([v, w]_E^\nabla, u)} w'` instead of `- \nabla_u \nabla_{K(v, w)} w' + \nabla_{K(v, w)} \nabla_u w' + \nabla_{K([v, w]_E^\nabla, u)} w'`, where `K = (1 - \mathcal{P}) L`).
   - **Counterexample**: [`counterexample_ec34`](Papers/arxiv_2108_10199/BianchiErrataWitnesses.lean) on rank-4 `StandardCourantBundle (𝓡 2) ℝ²` disproves both printed equations (`2 • X_3 ≠ 0` and `X_2 ≠ 0`).
   - **Repaired formalization**: `eFirstBianchi_unprojected` and `eSecondBianchi_unprojected` in [`BianchiAndCartan.lean`](Papers/arxiv_2108_10199/BianchiAndCartan.lean).

7. **Squared projected exterior derivative (`main.tex:744`, Section 3)**: Prints `\hat{d}(\nabla)^2 \Omega = \Omega(Assoc([\cdot,\cdot]_E^{\hat{\nabla}}))`, omitting the overall minus sign (`-\Omega(Assoc([\cdot,\cdot]_E^{\hat{\nabla}}))` for `1`-forms, and the general alternating contraction with `-1` in arbitrary degree `p + 1`).
   - **Counterexample**: [`counterexample_ec42`](Papers/arxiv_2108_10199/BianchiErrataWitnesses.lean) on `T(ℝ³)` with a zero-anchor pre-Lie bracket gives `1 ≠ -1`.
   - **Repaired formalization**: `bracketExtDeriv_sq_one_form` in [`BianchiAndCartan.lean`](Papers/arxiv_2108_10199/BianchiAndCartan.lean) and general-degree `bracketExtDeriv_sq_apply` / `projEExtDeriv_sq_apply` in [`ProjectedExtDeriv.lean`](Papers/arxiv_2108_10199/ProjectedExtDeriv.lean).

8. **Proposition 3.11 (`main.tex:834`, Section 3)**: The first projected algebraic Bianchi identity prints `+ [[u, v]_E^{\hat{\nabla}}, w]_E^{\hat{\nabla}}` inside the cyclic sum instead of `- [[u, v]_E^{\hat{\nabla}}, w]_E^{\hat{\nabla}}` (the second identity at `main.tex:835` is exact).
   - **Counterexample**: [`counterexample_ec50`](Papers/arxiv_2108_10199/BianchiErrataWitnesses.lean) on `T(ℝ³)` yields a difference of `2 • X_0 ≠ 0`.
   - **Repaired formalization**: `eFirstBianchi_projected` in [`ProjectedCartan.lean`](Papers/arxiv_2108_10199/ProjectedCartan.lean).

### Minor Proof-Display and Notation Notes

The following typographical slips appear in intermediate proof displays or surrounding prose in `main.tex` without affecting the corresponding proposition statements:

- `main.tex:617` (proof of Proposition 3.6): omits the degree factor `p` in `d\omega = E^r \wedge \iota_{x_r} d\omega`.
- `main.tex:629`: writes `\rho L(\Omega, u, v)` omitting `= 0`.
- `main.tex:826`: omits the frame index `^a` on `\hat{T}^a(\nabla)`.
- `main.tex:937` (proof of Proposition 3.12): omits `\wedge` in `R^a{}_c(\nabla) \omega^c{}_b(\nabla)` (Proposition 3.12 itself is exact).
- `main.tex:973–974` (proof of Proposition 3.13): switches the sign/combination inside the brackets relative to `main.tex:968–969` (whose signs are exact).
- `main.tex:1018` (proof of Proposition 3.14): prints `g(T(\nabla)(u, w), w)` instead of `g(T(\nabla)(u, w), v)` (Proposition 3.14 itself is exact).
- `main.tex:1056` (proof of Proposition 3.15): writes `- g([u, v]_E^\nabla, w)` in place of `- g([v, u]_E^\nabla, w) = + g([u, v]_E^\nabla, w)` (Proposition 3.15 itself is exact).
- `main.tex:1123–1126` (proof of Proposition 3.17): writes `[u, \cdot]_E^\nabla` and `[u, v]_E^\nabla` (and omits `\Omega` on `(\iota_v \mathcal{L}_u)`) instead of `[u, \cdot]_E` and `[u, v]_E` (Proposition 3.17 itself is exact).
