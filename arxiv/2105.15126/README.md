# Formalization of *How Many Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 1–3 of J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`, 2021-05-24). Section 4 consists of historical remarks and the bibliography lists references.

All mathematical results across Sections 1–3 are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s. Three minor statement discrepancies in the source preprint (in the prolonged Medolaghi operator $\Omega^4$, the $6 \times 6$ prolongation determinant, and the Christoffel trace formula) are refuted by explicit counterexamples and proved in repaired form as documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *How Many Structure Constants Do Exist in Riemannian Geometry*
- **Author(s)**: J. -F. Pommaret
- **Copyright**: Copyright © 2021 J. -F. Pommaret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.15126 (`arXiv:2105.15126v1`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2105.15126v1` (`main.tex`).
- **Scope**: Every mathematical definition, lemma, example, and remark in Sections 1, 2 (Examples 2.1–2.2), and 3 (Lemma 3.1, Remarks 3.2–3.3). No mathematical claims appear in Section 4 (historical conclusion).
- **Discrepancies**: Three formula discrepancies in `main.tex` are logged in [Formalization Notes](#formalization-notes), each paired with a formal counterexample theorem and the repaired downstream proof inside `Papers.arxiv_2105_15126`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2105_15126`, exported through [`Papers/arxiv_2105_15126.lean`](Papers/arxiv_2105_15126/), and build on reusable upstream library infrastructure including `PaperLib.Geometry.GeometricStructures.SpencerDelta`, `PaperLib.Geometry.GeometricStructures.ProlongedSymbol`, `PaperLib.Geometry.GeometricStructures.Pseudogroups`, and `PaperLib.Dynamics.Interval.Schwarzian`, as well as `TauCeti` Christoffel-symbol, differential-form, and contact-geometry APIs.

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2105_15126.lean`](Papers/arxiv_2105_15126/) | Umbrella | Publicly imports all 10 paper modules |
| [`OneDimExamples.lean`](Papers/arxiv_2105_15126/OneDimExamples.lean) | §1, §2 (Ex. 2.1) | Lie derivative flows, bracket closure (`VectorField.lieBracket`), linearized Vessiot CC, 1D affine/Killing/projective pseudogroups, `Dynamics.schwarzian` & constant-free equation |
| [`PlanarNonTensorial.lean`](Papers/arxiv_2105_15126/PlanarNonTensorial.lean) | §2 (Ex. 2.2) | Planar partial derivatives, Jacobian determinant, hyperbolic affine pseudogroup, invariants `invPhi1`–`invPhi9`, `ex22Omega1`–`ex22Omega3`, Jacobian density transport |
| [`PlanarProlongation.lean`](Papers/arxiv_2105_15126/PlanarProlongation.lean) | §2 (Ex. 2.2) | $6 \times 6$ prolongation matrix (`det_ex22ProlongMatrix` + counterexample), rational recovery, `ex22Omega4`–`ex22Omega8` (+ counterexample), Vessiot equations & linear Jacobi condition `c' = c''` |
| [`PlanarEquivalence.lean`](Papers/arxiv_2105_15126/PlanarEquivalence.lean) | §2 (Ex. 2.2) | Jet-projection criterion, symbol homology $F_2 \simeq \Lambda^2 T^* \otimes g_1$ ($\dim = 1$), flat 2nd-order CC, gauge rescaling $c \mapsto c/a$, diagonal Möbius $\bar{c} = -2$, non-solvability of equivalence |
| [`RiemannianStructure.lean`](Papers/arxiv_2105_15126/RiemannianStructure.lean) | §3 | 2D Euclidean isometry pseudogroup, metric pullbacks, Christoffel symbols & `TauCeti` bridges (`christoffelSecondKind`, `christoffelOfJet`), trace identity $\partial_i \log\sqrt{\det\omega}$ (+ counterexample) |
| [`RiemannianCurvature.lean`](Papers/arxiv_2105_15126/RiemannianCurvature.lean) | §3 | Killing and connection Medolaghi operators, flat Riemann CC, Riemann/Ricci/skew-Ricci tensors, Lemma 3.1 (affine Spencer complex, snake chase, Vessiot flatness), curvature Lie derivatives |
| [`RiemannianProlongation.lean`](Papers/arxiv_2105_15126/RiemannianProlongation.lean) | §3 | Metric pullback functoriality, Killing-to-connection prolongation identity, planar $n=2$ Ricci entries, Spencer splitting $4 = 1 + 3$, planar Killing symbol $\dim F_2 = 1$ |
| [`RiemannianVessiot.lean`](Papers/arxiv_2105_15126/RiemannianVessiot.lean) | §3 | Conformal Killing rigidity ($\bar\omega = a\omega$), first and second Vessiot equations $(c_1, c_2)$, scaling laws, general-$n$ Levi-Civita elimination $c_2 = 0$, Euclidean non-vacuity witness |
| [`RiemannianMetricModels.lean`](Papers/arxiv_2105_15126/RiemannianMetricModels.lean) | §3 (Rem. 3.2) | Poincaré upper half-plane witness ($c_1 = -1, c_2 = 0$), split metric `splitFlatMetric` ($\det = -1$) matching Example 2.2, linearized CC, non-equivalence with Euclidean metric |
| [`ContactStructure.lean`](Papers/arxiv_2105_15126/ContactStructure.lean) | §3 (Rem. 3.3) | Contact $1$-form $\alpha = dx^1 - x^3 dx^2$ bridged to `TauCeti.standardContactForm`, unimodularity of strict contactomorphisms, Vessiot equations & $c' c'' = 0$ with witnesses for both branches |
| [`PaperLib/Geometry/GeometricStructures/SpencerDelta.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/GeometricStructures/SpencerDelta.lean) | Shared theory | Degree-2/3 Spencer $\delta$-sequences, algebraic curvature spaces, and planar Ricci trace contraction |
| [`PaperLib/Geometry/GeometricStructures/ProlongedSymbol.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/GeometricStructures/ProlongedSymbol.lean) | Shared theory | Jet-projection epimorphism criterion, prolonged-symbol snake-chase compatibility, and planar Killing symbol benchmark ($\mathfrak{so}(2)$) |

## Formalization Notes

### Formalization Errata and Notes (`arXiv:2105.15126v1`)

Formalized source: J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*, `arXiv:2105.15126v1` (`2021-05-24`), `main.tex`.

Three literal formulas in the preprint exhibit minor factor/log discrepancies under the paper's standing definitions; each has a verified counterexample and sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), leaving all downstream conclusions intact. Six minor typographic slips with unambiguous mathematical intent are also noted for reference.

### Statement Discrepancies and Repairs

### 1. Parenthesization of the Prolonged Medolaghi Coefficient in $\Omega^4$ (`main.tex:99`)

- **Literal source formula (`main.tex:99`)**:
  `{\Omega}^4 \equiv {\xi}^1_{11}+ {\omega}^1 {\xi}^2_{11} + {\omega}^4{\xi}^1_1 + 2({\omega}^5 - {\omega}^1 {\omega}^4){\xi}^2_1 + {\xi}^r {\partial}_r {\omega}^4 = 0`.
- **Discrepancy and counterexample**: Differentiating $\Phi^4 = y^1_{11} / y^1_1$ along an infinitesimal flow or eliminating second-order derivatives in $\partial_2 \Omega^4 - \partial_1 \Omega^5$ yields $(2\omega^5 - \omega^1 \omega^4)\xi^2_1$, without the factor $2$ multiplying $\omega^1 \omega^4$. Using the literal coefficient $2(\omega^5 - \omega^1 \omega^4)$ breaks the differential elimination identity (`main.tex:108`): for constant $\omega^1 = \omega^4 = \omega^5 = \omega^6 = 1$ (which satisfies the prolongation relations $\partial_1 \omega^1 - \omega^5 + \omega^1 \omega^4 = 0$ and $\partial_2 \omega^1 - \omega^6 + \omega^1 \omega^5 = 0$) and $\xi(x^1, x^2) = (0, x^1 x^2)$, the literal expression yields $\partial_2 \Omega^4_{\mathrm{lit}} - \partial_1 \Omega^5 = -1 \neq 0$ at $0$, proved in `Papers.arxiv_2105_15126.ex22Omega4_parenthesis_counterexample` (`PlanarProlongation.lean`).
- **Repair**: `Papers.arxiv_2105_15126.ex22Omega4` defines $\Omega^4$ with $(2\omega^5 - \omega^1 \omega^4)\xi^2_1$, and `Papers.arxiv_2105_15126.ex22_elim_omega45` proves the exact elimination identity `main.tex:108`, supporting the Vessiot quotient equation `ex22_vessiot_quotient1_eq_zero` and linear Jacobi identity `ex22_vessiot_constants_eq`.

### 2. Missing Square in the $6 \times 6$ Prolongation Matrix Determinant (`main.tex:106`)

- **Literal source claim (`main.tex:106`)**: For the six linear relations in $(\omega^4, \dots, \omega^9)$ (`main.tex:103-105`), "The determinant of the $6 \times 6$ matrix with respect to $(\omega^4, \dots, \omega^9)$ is $\omega^3(1 - \omega^1\omega^2) \neq 0$."
- **Discrepancy and counterexample**: The coefficient matrix `ex22ProlongMatrix ω₁ ω₂ ω₃` of the six equations (`main.tex:103-105`) in $(\omega^4, \omega^5, \omega^6, \omega^7, \omega^8, \omega^9)$ has determinant $-(\omega^3)^2 (1 - \omega^1 \omega^2)$ (`det_ex22ProlongMatrix`), because both rows 5 and 6 carry factors of $\omega^3$. At $(\omega^1, \omega^2, \omega^3) = (0, 0, 2)$, the matrix determinant is $-4$ with absolute value $4 \neq 2 = |\omega^3(1 - \omega^1\omega^2)|$, showing that the difference is not merely a row/column sign convention (`Papers.arxiv_2105_15126.det_ex22ProlongMatrix_ne_unsquared`, `PlanarProlongation.lean`).
- **Repair**: Both $\omega^3(1 - \omega^1\omega^2)$ and $-(\omega^3)^2(1 - \omega^1\omega^2)$ vanish on the exact same locus $\omega^3(1 - \omega^1\omega^2) = 0$. Using the exact matrix determinant `- (ω₃ ^ 2 * (1 - ω₁ * ω₂))`, rational elimination (`ex22_rational_omega4`) and unique recovery (`ex22_prolong_unique`) hold identically wherever $\omega^3(1 - \omega^1\omega^2) \neq 0$.

### 3. Omitted Logarithm in the Christoffel Trace Identity (`main.tex:186`)

- **Literal source formula (`main.tex:186`)**: `{\gamma}^r_{ri} = \frac{1}{2} {\omega}^{rs}{\partial}_i{\omega}_{rs} = {\partial}_i(\det(\omega))^{\frac{1}{2}}`.
- **Discrepancy and counterexample**: By Jacobi's formula, $\frac{1}{2} \omega^{rs} \partial_i \omega_{rs} = \frac{1}{2} (\det\omega)^{-1} \partial_i(\det\omega) = \partial_i \log((\det\omega)^{1/2})$ (for $\det\omega > 0$); the logarithm is omitted in `main.tex:186`. On the smooth positive-definite 2D metric $\omega(x) = \mathrm{diag}(e^{2 x^1}, 1)$ at $x = (1, 0)$, the Christoffel trace is $\gamma^r_{r1} = 1$ while $\partial_1 (\det\omega)^{1/2} = e \neq 1$, proved in `Papers.arxiv_2105_15126.erratumMetric186_trace_ne_partial_sqrt_det` (`RiemannianStructure.lean`).
- **Repair**: `Papers.arxiv_2105_15126.sum_coordChristoffel_eq_riemPartial_log_sqrt_det` proves $\gamma^r_{ri} = \partial_i \log\sqrt{\det\omega} = \frac{1}{2}\partial_i(\det\omega)/\det\omega$ for $2 \times 2$ symmetric metrics with $\det\omega > 0$, and downstream transport lemmas (`sqrt_det_killing_transport`, `vessiot_second_eq_of_skewRicciLieDeriv`) use the exact square-root determinant transport law.

### Typographic Notes

The following typographical slips in `main.tex` are unambiguous from surrounding equations and are formalized with their intended mathematical definitions:

- `main.tex:100`: In the display for $\Omega^5$, an `=` sign appears in place of `+` between $\omega^4 \xi^1_2$ and $(\omega^6 - \omega^1 \omega^5)\xi^2_1$ (formalized in `ex22Omega5`).
- `main.tex:101`: In the display for $\Omega^6$, `++` appears before $2\omega^6 \xi^2_2$ (formalized in `ex22Omega6`).
- `main.tex:147`: The third Euclidean Killing component is printed with superscript ${\Omega}^{22}$ instead of subscript ${\Omega}_{22}$, whereas `main.tex:148` writes $d_{11}{\Omega}_{22}$ (formalized in `killingMedolaghi_euclidMetric2_entries` and `killingMedolaghi_euclidMetric2_cc`).
- `main.tex:183`: On the right-hand side of $2\Phi_{kr}\Phi^r_{ij} \equiv d_i\Phi_{rj} + d_j\Phi_{ir} - d_r\Phi_{ij}$, the index `r` is printed where the free index `k` belongs (contrast the left-hand side of `main.tex:183`, formalized in `two_mul_sum_metric_coordChristoffel`).
- `main.tex:208`: In the top-right term of the Lemma 3.1 commutative diagram, `T^* \otimes S_2 T^* \otimes T^*` is printed in place of `T^* \otimes S_2 T^* \otimes T`, matching `main.tex:210` and `main.tex:218` (formalized in `lemma3_1_affine_spencer`).
- `main.tex:237`: An extra opening parenthesis appears in `\frac{1}{2} ((\rho_{ij} + \rho_{ji}) = c_1 \omega_{ij}` (formalized in `vessiot_first_eq_of_ricciLieDeriv`).
