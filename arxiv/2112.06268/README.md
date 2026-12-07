# Identification of a Reversible Catenary System by the Measure of One Compartment (`arXiv:2112.06268`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in B. Fadis, B. Hebri, and S. Khelifa, *Identification of a reversible catenary system by the measure of one compartment*, verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All main theorem, proposition, and lemma statements of B. Fadis, B. Hebri, and S. Khelifa, *Identification of a reversible catenary system by the measure of one compartment* (`arXiv:2112.06268`), hold as stated and are proved in Lean 4 under standard Lean axioms. Below is one minor typographical discrepancy observed in a displayed proof step.

### 1. Omitted Factor in Expanded Denominator in the Proof of Theorem 3.4

- **Source location**: `arXiv:2112.06268`, Section 3.2, proof of Theorem 3.4, `main.tex`, line 524.
- **Printed expression**:
  $$k_{(j+1)j} = \frac{\Delta_j^{j+1} - k_{(j-1)j}\Delta_{j-1}^j - k_{jj}\Delta_j^j}{\Delta_{j+1}^j} = \frac{\Delta_j^{j+1} - k_{(j-1)j}\Delta_{j-1}^j - k_{jj}\Delta_j^j}{k_{12} k_{23} \cdots a k_{(j-1)j}}.$$
- **Note**: By Lemma 2.3 (lines 308–312), the superdiagonal moment in the denominator is
  $$\Delta_{j+1}^j = a \prod_{i=1}^{j} k_{i(i+1)} = a k_{12} k_{23} \cdots k_{(j-1)j} k_{j(j+1)},$$
  whereas the expanded denominator on line 524 omits the final factor $k_{j(j+1)}$ (producing $\Delta_j^{j-1}$ instead of $\Delta_{j+1}^j$). Whenever $k_{j(j+1)} \ne 1$, the two displayed quotients disagree.
- **Impact and repair**: Neither Proposition 3.3(ii) (which writes $\Delta_{j+1}^j$) nor Theorem 3.4 is affected: the factor $k_{j(j+1)}$ has already been identified two lines earlier (line 519, $k_{j(j+1)} = -(k_{j(j-1)} + k_{jj})$), so the full product $\Delta_{j+1}^j = a \prod_{i=1}^j k_{i(i+1)} = \Delta_j^{j-1} k_{j(j+1)}$ is known at step $j$.
- **Lean verification**:
  - **Counterexample**: `Papers.arxiv_2112_06268.erratum_th1_proof_denom_counterexample` in `Papers/arxiv_2112_06268/SpectralExistence.lean` constructs a physical $4$-compartment positive open reversible catenary system (`standardCatenaryMatrix 4 2 1 1`, with forward rates $k_{i(i+1)} = 2$, backward rates $k_{(j+1)j} = 1$, outflow $k_{1e} = 1$, and bolus $a = 1$) together with its exact modal ODE solution (having pairwise distinct strictly negative real eigenvalues), and proves at $j = 2$ (0-based index `1`) that $\Delta_3^2 = 4 \ne 2 = a k_{12}$, giving quotient $2 \ne 1 = k_{32}$ when $k_{23}$ is omitted, versus $1 = k_{32}$ with $\Delta_3^2 = a k_{12} k_{23}$.
  - **Amended identity and algorithm**: `Papers.arxiv_2112_06268.delta_diag_eq_prod` (`Preliminary.lean`), `Papers.arxiv_2112_06268.backward_mid_eq_div`, and `Papers.arxiv_2112_06268.identifyMatrix_eq` (`Identification.lean`).

## Source & Attribution

- **Title**: *Identification of a reversible catenary system by the measure of one compartment*
- **Author(s)**: B. Fadis, B. Hebri, S. Khelifa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.06268 (`arXiv:2112.06268v1`); arXiv math.DS (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, lemmas, propositions, remarks, theorems, and the constructive identification algorithm of `arXiv:2112.06268` are formalized in `namespace Papers.arxiv_2112_06268` on standard Mathlib carriers (`Matrix (Fin n) (Fin n) ℝ`, `HasDerivWithinAt`, `Real.exp`, `Matrix.IsHermitian.eigenvectorBasis`, and `Equiv.Perm (Fin n)`) under standard Lean axioms:

- **Compartmental catenary ODE & modal algebra** (Section 2.1): tridiagonal exchange structure, reversible/irreversible dichotomy, ODE system `(S1)` and its equivalence to $x'(t) = k^T x(t)$, bolus injection initial conditions `(2.1)`, half-line exponential linear independence, uniqueness of modal parameters up to mode permutation, and derivation of the modal algebraic equations `(2.2)`.
- **Preliminary moment relations** (Section 2.2): moment identities and recurrences (equations `(2.3)`–`(2.6)`), sub-diagonal moment vanishing (proved for all $n > 3$ and specialized to $n > 4$), superdiagonal product formula, nonvanishing of $\Delta_{l+1}^l$, primary-compartment observability ($\beta_i^1 \ne 0$ for all modes), and the environment outflow conservation formula $k_{1e} = -a / \sum_i (\beta_i^{1*} / \lambda_i^*)$.
- **Identification propositions, constructive algorithm, and main theorem** (Section 3): primary-compartment and interior-compartment explicit algebraic relations (, ), explicit recursive identification functions `identifyOutflow`, `identifyMatrix`, `identifyBeta` with exact recovery proofs, and identifiability both from primary modal parameters and directly from measuring the primary-compartment trajectory $x_1(t)$ on $[0, \infty)$.
- **Spectral existence & intended-domain witnesses**: self-contained proof (via positive diagonal symmetrization and a negative sum-of-squares quadratic form) that every physical positive open reversible catenary matrix (`IsOpenPositiveCatenary`, $n > 3$) has pairwise distinct strictly negative real eigenvalues and admits a modal ODE solution for every bolus dose $a \in \mathbb{R}$, together with a uniform $n$-compartment family `standardCatenaryMatrix` and a compiling counterexample to a denominator typo inside the proof of  (see `## Formalization Notes`).

Note: Cherruault's empirical least-squares fitting functional $J$ in Section 2.1 (measuring discrete samples $\overline{x}_1(t_j)$ to estimate $(\beta_i^{1*}, \lambda_i^*)$) is treated as observational motivation; the formalization establishes identifiability directly both from exact primary-compartment trajectory observations $x_1(t)$ on $[0, \infty)$ and from the extracted modal parameters $(\lambda_i^*, \beta_i^{1*})$.

## Section-to-Module Mapping

| Paper Section / Item | Source Location (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 (catenary matrix, `(S1)`, `(2.1)`, `(2.2)`, $\Delta_j^l$) | lines 48–181 | `Papers/arxiv_2112_06268/Defs.lean` | `IsCatenaryMatrix`, `IsReversibleCatenary`, `IsIrreversibleCatenary`, `IsOpenPositiveCatenary`, `IsCatenaryODESolution`, `IsModalRepresentation`, `HasPrimaryInjection`, `IsCatenaryModalSystem`, `delta`, `isCatenaryODESolution_iff_transpose_mulVec`, `isCatenaryModalSystem_iff_transpose_mulVec`, `eq_zero_of_sum_mul_rexp_eq_zero_on_Ici`, `modal_params_unique_up_to_perm`, `isCatenaryModalSystem_of_ode` |
| Lemma 2.1 (`(2.3)`–`(2.6)`) | lines 184–255 | `Papers/arxiv_2112_06268/Preliminary.lean` | `delta_zero_initial`, `delta_first_one`, `delta_first_succ`, `delta_mid_succ`, `delta_last_succ`, `delta_moment_relations` |
| Lemma 2.2 | lines 257–307 | `Papers/arxiv_2112_06268/Preliminary.lean` | `delta_eq_zero_of_sub_ge_two`, `delta_eq_zero_of_four_lt` |
| Lemma 2.3 & Remark 2.4 | lines 308–364 | `Papers/arxiv_2112_06268/Preliminary.lean` | `delta_diag_eq_prod`, `delta_diag_ne_zero`, `beta_first_ne_zero`, `outflow_eq_neg_div_sum` |
| Proposition 3.1 & Remark 3.2 | lines 371–411 | `Papers/arxiv_2112_06268/Identification.lean` | `diag_zero_eq_div`, `backward_zero_eq_div`, `beta_one_eq_div`, `first_compartment_relations` |
| Proposition 3.3 | lines 412–466 | `Papers/arxiv_2112_06268/Identification.lean` | `diag_mid_eq_div`, `backward_mid_eq_div`, `beta_succ_eq_div`, `interior_compartment_relations` |
| Theorem 3.4 & Section 3.3 algorithm | lines 467–544 | `Papers/arxiv_2112_06268/Identification.lean` | `identifyOutflow`, `identifyMatrix`, `identifyBeta`, `identifyOutflow_eq`, `identifyMatrix_eq`, `identifyBeta_eq`, `reversible_catenary_identifiable_from_modal`, `reversible_catenary_identifiable_from_primary_measure` |
| Section 2.1 spectral property & Section 3.2 proof-step note | lines 123–128, 524 | `Papers/arxiv_2112_06268/SpectralExistence.lean` | `open_positive_catenary_spectral_existence`, `open_positive_catenary_identifiable`, `standardCatenaryMatrix`, `isOpenPositiveCatenary_standardCatenaryMatrix`, `erratum_th1_proof_denom_counterexample` |

## Building

```bash
lake build
```
