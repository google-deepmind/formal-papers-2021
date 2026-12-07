# A Classification of Conformally Flat Generalized Ricci Recurrent Pseudo-Riemannian Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tee-How Loo and Avik De**, *"A classification of conformally flat
generalized Ricci recurrent pseudo-Riemannian manifolds"* (`arXiv:2107.05389v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Signature Scope in Theorem 1.1

- **Source location**: `main.tex` (`arXiv:2107.05389v1`),
  Theorem 1.1 (lines 80–86), together with the standing signature range in Section 2
  (line 97: *"Let $M$ be an $n$-dimensional pseudo-Riemannian manifold, $n\geq 3$, with index $q$
  ($0\leq q\leq n$)"*) and the concluding sentence of Section 2 (lines 304–305).
- **Note**: Theorem 1.1 states that a conformally flat generalized Ricci recurrent
  pseudo-Riemannian manifold is an Einstein manifold and, *"in particular, it is either a de Sitter
  space or an anti-de Sitter space"*. In standard differential-geometric and relativistic
  terminology, de Sitter and anti-de Sitter spaces have Lorentzian signature (index $1$), whereas
  Section 2 explicitly permits arbitrary pseudo-Riemannian index $0 \leq q \leq n$ (including
  positive-definite Riemannian metrics with $q = 0$). As lines 303–304 of Section 2 establish, the
  tensor-calculus proof shows for every index $0 \leq q \leq n$ that $(M, g)$ is an Einstein
  manifold of non-zero constant sectional curvature ($\kappa > 0$ or $\kappa < 0$); specializing to
  Lorentzian signature yields the locally de Sitter or locally anti-de Sitter spacetime dichotomy of
  Corollary 1.1 (lines 88–90).
- **Counterexample in Lean**:
  `Papers.arxiv_2107_05389.exists_roundSphere3_conformallyFlat_generalizedRicciRecurrent_not_deSitter`
  in `Papers/arxiv_2107_05389/Examples.lean` shows that the compact, connected, geodesically
  complete round unit 3-sphere $(S^3, g_{S^3})$ ($n = 3 \geq 3$, Riemannian index $q = 0$) is
  locally conformally flat (`IsLocallyConformallyFlat`) and generalized Ricci recurrent
  (`IsGeneralizedRicciRecurrent`), is Einstein (`IsEinsteinWith roundSphere3Metric 2`) of constant
  sectional curvature $\kappa = 1 > 0$, and has signature $(3, 0)$ everywhere, so it is neither a
  locally de Sitter spacetime nor a locally anti-de Sitter spacetime (`¬ IsLocallyDeSitterSpacetime
  m g` and `¬ IsLocallyAntiDeSitterSpacetime m g` for every $m \in \mathbb{N}$).
- **Amended statement in Lean**:
  `Papers.arxiv_2107_05389.conformally_flat_generalizedRicciRecurrent_classification` in
  `Papers/arxiv_2107_05389/Classification.lean` proves that every preconnected locally conformally
  flat generalized Ricci recurrent smooth pseudo-Riemannian manifold of dimension $n \geq 3$ (and
  arbitrary signature) is Einstein and has constant strictly positive ($\kappa > 0$) or strictly
  negative ($\kappa < 0$) sectional curvature. Its Lorentzian specialization
  `Papers.arxiv_2107_05389.conformally_flat_generalizedRicciRecurrent_spacetime_classification`
  (and the 4-dimensional specialization
  `conformally_flat_generalizedRicciRecurrent_spacetime4_classification`) establishes Corollary 1.1
  (`IsLocallyDeSitterSpacetime m g ∨ IsLocallyAntiDeSitterSpacetime m g`).

## Source & Attribution

- **Title**: *A classification of conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds*
- **Author(s)**: Tee-How Loo, Avik De (listed in arXiv metadata as Avik De, Loo-Tee How)
- **Copyright**: Copyright © 2021 Tee-How Loo, Avik De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.05389 (`arXiv:2107.05389v1`, submitted 2021-07-08); DOI: https://doi.org/10.1142/S0219887822500232; arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, curvature and Bianchi contractions, case analyses, and
classification results of `arXiv:2107.05389v1` on smooth Hausdorff manifolds `(M, g)` equipped with
a smooth symmetric nondegenerate pseudo-Riemannian metric `g : ContMDiffNondegenerateMetric` and its
Levi-Civita connection `g.leviCivitaConnection`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Generalized Ricci recurrent `(GR)_n` and Ricci recurrent `(R)_n` structures**:
  `IsGeneralizedRicciRecurrentEq`, `IsGeneralizedRicciRecurrentWith`,
  `IsGeneralizedRicciRecurrent` (`\nabla_u \mathrm{Ric}(v, w) = A(u)\,\mathrm{Ric}(v, w) +
  B(u)\,g(v, w)` on non-flat `(M, g)` with non-zero smooth 1-forms `A` and `B`), and reduction to
  Patterson's Ricci recurrent condition when `B = 0` (`isGeneralizedRicciRecurrentEq_zero_right`).
- **Pseudo-Riemannian conformal rescaling and Bianchi identities**: conformal rescaling `rescale` of
  indefinite metrics, local conformal flatness `IsLocallyConformallyFlat`, conformal transformation
  laws of the Schouten, Weyl, and Cotton tensors, twice-contracted second Bianchi identity
  `2 \mathrm{div}_g \mathrm{Ric} = dR`, Schur's Einstein constancy theorem in dimension `n \neq 2`,
  the second covariant derivative Ricci commutator `secondDerivRicci_sub_swap`, and ODE propagation
  of parallel bilinear tensor fields along smooth chart segments.
- **Classification of conformally flat `(GR)_n` manifolds (`n \geq 3`, preconnected `M`)**:
  - **Case (I) — Non-lightlike recurrence 1-form** (`g(A^\sharp, A^\sharp) \neq 0`): unit
    decomposition, proportionality `B = \lambda A`, constancy `d\lambda = 0`, refutation of
    `R + n\lambda \neq 0`, and pointwise Einstein reduction `\mathrm{Ric}_x = (R(x)/n)\,g_x`.
  - **Case (II) — Lightlike recurrence 1-form** (`g(A^\sharp, A^\sharp) = 0`, `A_x \neq 0`):
    existence of a local smooth conjugate null vector field `K` (`g(K, K) = 0`, `A(K) = -1`),
    proportionality `B = -\lambda A` and `R = n\lambda`, rank-1 Ricci decomposition
    `\mathrm{Ric} = \lambda g + \tau A \otimes A`, Ricci-commutation identity for `\nabla A`, and
    metric-trace refutation of `\tau \neq 0` when `\lambda \neq 0`.
  - **Global Theorem 1.1 (`conformally_flat_generalizedRicciRecurrent_classification`)**: every
    preconnected locally conformally flat `(GR)_n` pseudo-Riemannian manifold of dimension `n \geq 3`
    (without assuming `A` is nowhere zero or of globally constant causal character) is an Einstein
    manifold and has constant strictly positive (`\kappa > 0`) or strictly negative (`\kappa < 0`)
    sectional curvature. As documented in `## Formalization Notes`, for non-Lorentzian indices `q \neq 1` (such
    as the Riemannian round 3-sphere `S^3`, `q = 0`) constant sectional curvature `\kappa \neq 0`
    replaces the Lorentzian-specific phrasing *"de Sitter space or anti-de Sitter space"*.
  - **Corollary 1.1 (`conformally_flat_generalizedRicciRecurrent_spacetime_classification` and
    `conformally_flat_generalizedRicciRecurrent_spacetime4_classification`)**: every preconnected
    locally conformally flat `(GR)_{m+1}` Lorentzian spacetime of spatial dimension `m \geq 2`
    (in particular `m = 3` for 4-dimensional spacetimes) is either a locally de Sitter spacetime
    (`IsLocallyDeSitterSpacetime m g`, `\kappa > 0`) or a locally anti-de Sitter spacetime
    (`IsLocallyAntiDeSitterSpacetime m g`, `\kappa < 0`), and never both. Because conformal flatness
    and `(GR)_n` are local differential conditions, the spacetime classification characterizes the
    local constant-curvature geometry.
- **Concrete witnesses and sharpness**: 4-dimensional locally de Sitter (`\kappa = 1`) and locally
  anti-de Sitter (`\kappa = -1`) conformally flat `(GR)_4` spacetimes on `\mathbb{R}^4`, the
  compact geodesically complete round 3-sphere `(S^3, g_{S^3})`, and a 2-dimensional Lorentzian
  conformally flat `(GR)_2` counterexample showing that `n \geq 3` cannot be relaxed to `n = 2`.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, `(GR)_n`, `(R)_n`, Einstein, constant curvature, locally dS/AdS (Eq. (1)) | `Papers/arxiv_2107_05389/Defs.lean` | `IsRicciRecurrent`, `IsGeneralizedRicciRecurrent`, `IsEinstein`, `HasConstantSectionalCurvature`, `IsLocallyDeSitterSpacetime`, `IsLocallyAntiDeSitterSpacetime` |
| Section 2 background: Bianchi contractions, Schur constancy, `\nabla^2 \mathrm{Ric}` commutator, parallel propagation | `Papers/arxiv_2107_05389/BianchiIdentities.lean` | `metricTrace_derivRicciTensor_eq_mvfderiv_scalarCurvature`, `two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`, `eq_of_isOpen_isPreconnected_ricciTensor_eq_smul`, `secondDerivRicci_sub_swap` |
| Section 2 background: pseudo-Riemannian conformal rescaling, Weyl and Cotton tensors | `Papers/arxiv_2107_05389/ConformalFlatness.lean` | `rescale`, `IsLocallyConformallyFlat`, `weylTensor_rescale`, `cottonTensor_rescale` |
| Section 2 preliminaries (Eqs. (2)–(7)) | `Papers/arxiv_2107_05389/Section2Conformal.lean` | `curvatureTensor_eq_of_isLocallyConformallyFlat`, `derivRicciTensor_sub_eq_of_isLocallyConformallyFlat`, `mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq`, `two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq`, `oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat` |
| Section 2, Case (I): timelike or spacelike `A^i` (Eqs. (8)–(15)) | `Papers/arxiv_2107_05389/NonLightlikeCase.lean` | `oneForm_B_eq_eps_beta_smul`, `two_mul_ricciTensor_eq_of_unit_decomp`, `mvfderiv_lambda_eq_zero_of_unit_decomp`, `ricciTensor_eq_scalarCurvature_div_of_normSq_ne_zero` |
| Section 2, Case (II): lightlike `A^i` (Eqs. (16)–(25)) | `Papers/arxiv_2107_05389/LightlikeCase.lean` | `exists_contMDiff_conjugateNull_nhds`, `oneForm_B_eq_neg_lambda_smul_of_lightlike`, `ricciTensor_eq_lambda_add_tau_of_lightlike`, `lightlike_covDeriv_commutator_eq`, `ricciTensor_eq_scalarCurvature_div_of_eventually_lightlike` |
| Section 1 & Section 2 conclusion: Theorem 1.1 and Corollary 1.1 | `Papers/arxiv_2107_05389/Classification.lean` | `isEinstein_of_isLocallyConformallyFlat_isGeneralizedRicciRecurrent`, `conformally_flat_generalizedRicciRecurrent_classification`, `conformally_flat_generalizedRicciRecurrent_spacetime_classification`, `conformally_flat_generalizedRicciRecurrent_spacetime4_classification` |
| Concrete spacetime witnesses, `S^3` signature counterexample, and `n = 2` sharpness | `Papers/arxiv_2107_05389/Examples.lean` | `exists_deSitter4_conformallyFlat_generalizedRicciRecurrent`, `exists_antiDeSitter4_conformallyFlat_generalizedRicciRecurrent`, `exists_roundSphere3_conformallyFlat_generalizedRicciRecurrent_not_deSitter`, `exists_dim2_conformallyFlat_generalizedRicciRecurrent_not_isEinstein` |
| Paper umbrella | `Papers/arxiv_2107_05389.lean` | Re-exports all modules above |
