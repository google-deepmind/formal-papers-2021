# Formalization of `arXiv:2109.04937v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean metrics. Oscillator-related and Kepler-related systems*
- **Author(s)**: Jose F. Carinena, Manuel F. Ranada, Mariano Santander
- **Copyright**: Copyright © 2021 Jose F. Carinena, Manuel F. Ranada, Mariano Santander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04937 (`arXiv:2109.04937v1`); J. Phys. A : Math. Theor. vol. 54, 10, 105201 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, curvature calculations, complex Poisson-bracket identities, algebraic syzygies, and Propositions 1–8 from `arXiv:2109.04937v1` (Sections 1–4 and the Section 6 Appendix) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All Hamiltonian systems are stated on open submanifolds of $T^*\mathbb{R}^3 \cong \mathbb{R}^3 \times \mathbb{R}^3$ equipped with the canonical symplectic 2-form `Dynamics.stdSymplecticFormOn`, using `TauCeti.SmoothTwoForm.IsIntegrableSystem` and `Dynamics.IsMaximallySuperintegrable` (from `PaperLib.Dynamics.Hamiltonian.SuperintegrabilityExt`). All three conformally Euclidean 3-metrics are constructed as `Bundle.ContMDiffRiemannianMetric` instances whose Levi-Civita connections, sectional curvatures, and scalar curvatures are computed from first principles.

Two minor formula discrepancies in `arXiv:2109.04937v1` (Section 2.2 display preceding Eq. (16) and Sections 3.1–3.2 Eqs. (24)–(25) / (32)–(33)) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes). In addition, Proposition 1 includes the exact non-degeneracy condition `(k₁, k₂, k₃, k₄, λ) ≠ (0, 0, 0, 0, 0)`, paired with a formal proof (`mfderivRank_free_le`, `not_isMaximallySuperintegrable_free`) that the five quadratic Fradkin integrals have Jacobian rank at most 3 in the free-motion limit.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module(s) | Key Declarations |
|---|---|---|
| Shared phase space, octants, centrifugal angular momenta $K_{Ji}$, complex brackets | `Papers.arxiv_2109_04937.Basic` | `E3`, `Phase3`, `octantPhaseSet`, `signReflect`, `kj1`, `kj2`, `kj3`, `complexPoissonBracket`, `complexPoissonBracket_mul_conj_zero` |
| Section 1: Sundman transformation, conformal vector-field identity, Liouville systems (Eqs. (1)–(3)) | `Papers.arxiv_2109_04937.SundmanLiouville` | `sundmanLagrangian_mechanical`, `hamiltonianVectorField_mul`, `flat_conformal_discrepancy`, `liouville_sum_integrals_eq_zero`, `liouville_isFirstIntegral` |
| Conformal 3-metric curvature laws | `Papers.arxiv_2109_04937.ConformalGeometry` | `conformalEuclideanMetric`, `sectionalCurvature_conformalEuclideanMetric`, `scalarCurvature_conformalEuclideanMetric` |
| Metrics 1, 2, 3 curvatures (Eqs. (10)–(12), (35)–(37), (46)–(49)) | `Papers.arxiv_2109_04937.MetricCurvatures` | `sectionalCurvature_isotropicConformal_*`, `scalarCurvature_isotropicConformal`, `sectionalCurvature_anisotropicConformal_*`, `scalarCurvature_anisotropicConformal`, `sectionalCurvature_keplerConformal_*`, `scalarCurvature_keplerConformal` |
| Section 2.1 (Eqs. (4)–(9), Proposition 1) & Section 6 Appendix (Fradkin matrix $[K_{ij}]$) | `Papers.arxiv_2109_04937.IsotropicOscillator`, `IsotropicOscillatorSuperint` | `ham111MuOn`, `diagQuad`, `offDiagQuad`, `isIntegrableSystem_diagQuad`, `prop1_isMaximallySuperintegrable`, `mfderivRank_free_le`, `fradkinMatrix`, `fradkinMatrix_isSymm` |
| Section 2.2 (Eqs. (13)–(17), Proposition 2) & Eq. (16) counterexamples | `Papers.arxiv_2109_04937.SmorodinskyWinternitz`, `SmorodinskyWinternitzSuperint` | `hamSWMuOn`, `swK1Lam`, `swK2Lam`, `swK3Lam`, `isIntegrableSystem_swQuad`, `prop2_isMaximallySuperintegrable`, `swK2LamSourceVerbatim_counterexample_nondegenerate` |
| Section 3.1 (Eqs. (18)–(26), Proposition 3, $K_5$ syzygy, $K_{6a,6b,6c}$, Eqs. (24)–(25) sign witness) | `Papers.arxiv_2109_04937.Oscillator112Euclidean`, `Oscillator112EuclideanSuperint` | `hamK234On`, `k123EucOn`, `k5Euc`, `k6aEuc`, `k6bEuc`, `k6cEuc`, `matK6Euc_det_eq_k5Euc_sq`, `wedge_k1234_k5Euc_eq_zero`, `prop3_isMaximallySuperintegrable_k6a`, `prop3_isMaximallySuperintegrable_k6b`, `prop3_isMaximallySuperintegrable_k6c`, `erratum_eq24_im_ne_k5Euc` |
| Section 3.2 (Eqs. (27)–(34), Proposition 4, $K_{5\lambda}$ syzygy, $K_{6a\lambda,6b\lambda,6c\lambda}$, Eqs. (32)–(33) sign witness) | `Papers.arxiv_2109_04937.Oscillator112Conformal`, `Oscillator112ConformalSyzygy`, `Oscillator112ConformalSuperint` | `ham112MuOn`, `k123LamOn`, `k5Lam`, `k6aLam`, `k6bLam`, `k6cLam`, `matK6Lam_det_eq_k5Lam_sq`, `wedge_k1234_k5Lam_eq_zero`, `prop4_isMaximallySuperintegrable_k6a`, `prop4_isMaximallySuperintegrable_k6b`, `prop4_isMaximallySuperintegrable_k6c`, `erratum_eq32_im_ne_k5Lam` |
| Section 4.1 (Eqs. (38)–(41), Propositions 5 & 6) | `Papers.arxiv_2109_04937.KeplerEuclidean` | `hamK234KeplerOn`, `isIntegrableSystem_kepler`, `mKepler`, `prop5_complexPoissonBracket`, `k4Kepler`, `prop6_isMaximallySuperintegrable` |
| Section 4.2 (Eqs. (42)–(45), Propositions 7 & 8) | `Papers.arxiv_2109_04937.KeplerConformal`, `KeplerConformalSuperint` | `hamKMuOn`, `isIntegrableSystem_keplerMu`, `mKeplerMu`, `prop7_complexPoissonBracket`, `k4KeplerMu`, `prop8_isMaximallySuperintegrable` |

## Shared Library Module

General Hamiltonian superintegrability definitions and helper lemmas used across the paper were placed in the standalone module:

- `PaperLib.Dynamics.Hamiltonian.SuperintegrabilityExt` (`namespace Dynamics`): `IsSuperintegrable`, `IsMaximallySuperintegrable`, `stdSymplecticFormOn`, `wedgeOneForms`, quadratic integral composition lemmas, conformal bracket identities, weighted polynomial-matrix determinant non-vanishing, and real-analytic regularity propagation.

## Verification

Build the paper and its shared library module with:

```bash
lake build PaperLib.Dynamics.Hamiltonian.SuperintegrabilityExt Papers.arxiv_2109_04937
```

## Formalization Notes

This note records two minor formula discrepancies observed in the compiled LaTeX source of `arXiv:2109.04937v1` (*Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean metrics. Oscillator-related and Kepler-related systems*, J. F. Cariñena, M. F. Rañada, M. Santander), together with verified Lean 4 counterexamples and repaired statements.

---

### 1. Typographical misprint in $K_{2\lambda}$ (Section 2.2, display preceding Eq. (16))

- **Location**: `arXiv:2109.04937v1`, Section 2.2 (unnumbered display immediately preceding Eq. (16)).
- **Source formula**:
  $$K_{2\lambda} = p_y^2 + 2\left(k_1 y^2 + \frac{k_2}{x^2}\right) + 2\lambda y^2 H_\mu.$$
  The centrifugal barrier term is printed as $k_2/x^2$ instead of $k_3/y^2$.
- **Mathematical discrepancy**: With $k_2/x^2$ in place of $k_3/y^2$, the claimed energy-sum identity $K_{1\lambda} + K_{2\lambda} + K_{3\lambda} = 2 H_\mu$ fails whenever $k_2 \neq k_3$, and the Poisson brackets $\{K_{2\lambda}, H_\mu\}$ and $\{K_{1\lambda}, K_{2\lambda}\}$ do not vanish whenever $k_2 \neq 0$.
- **Lean counterexamples** (`Papers.arxiv_2109_04937.SmorodinskyWinternitz`):
  - `swK2LamSourceVerbatim_counterexample_at` / `swK2LamSourceVerbatim_counterexample`: at $(k_1, k_2, k_3, k_4, \lambda) = (0, 1, 0, 0, 0)$ and $z_0 = ((1,1,1), (1,0,0)) \in \text{swDomain}(0)$, the verbatim formula gives $K_{1\lambda} + K_{2\lambda} + K_{3\lambda} = 5 \neq 3 = 2 H_\mu$, $\{K_{2\lambda}, H_\mu\}(z_0) = -4 \neq 0$, and $\{K_{1\lambda}, K_{2\lambda}\}(z_0) = 8 \neq 0$.
  - `swK2LamSourceVerbatim_counterexample_nondegenerate`: at strictly positive couplings and non-zero curvature $(k_1, k_2, k_3, k_4, \lambda) = (1, 2, 1, 1, 1/4)$ and $z_0 = ((1,1,1), (1,0,0)) \in \text{swDomain}(1/4)$, the verbatim formula violates all three identities ($62 \neq 60$, $-32 \neq 0$, and $32 \neq 0$).
- **Repaired formula and proofs**: Replacing $k_2/x^2$ by $k_3/y^2$ (`swK2Lam`) restores the full symmetry in $(x,y,z)$ and satisfies `swK1Lam_add_swK2Lam_add_swK3Lam`, `isFirstIntegral_swQuad`, `poissonBracket_swQuad`, `isIntegrableSystem_swQuad`, and Proposition 2 (`prop2_isMaximallySuperintegrable`).

---

### 2. Sign discrepancy between $\operatorname{Im}(M_1 M_2^*)$ and the explicit formula for $K_5$ / $K_{5\lambda}$ (Sections 3.1–3.2, Eqs. (24)–(25) and Eqs. (32)–(33))

- **Location**: `arXiv:2109.04937v1`, Section 3.1 (Eqs. (24)–(25)) and Section 3.2 (Eqs. (32)–(33)).
- **Source formulas**: For $M_1 = K_{RL1} + i \frac{\sqrt{2 k_4}}{z} x p_x$ and $M_2 = K_{RL2} + i \frac{\sqrt{2 k_4}}{z} y p_y$ (and their conformal counterparts $M_{1\mu}, M_{2\mu}$), Eqs. (24) and (32) state
  $$K_5 = \operatorname{Im}(M_1 M_2^*), \qquad K_{5\lambda} = \operatorname{Im}(M_{1\mu} M_{2\mu}^*),$$
  whereas Eqs. (25) and (33) print
  $$K_5 = \frac{\sqrt{2 k_4}}{z}(y p_y)(K_{RL1}) - \frac{\sqrt{2 k_4}}{z}(x p_x)(K_{RL2})$$
  and analogously for $K_{5\lambda}$.
- **Mathematical discrepancy**: Expanding $(a + i b)(c - i d) = (a c + b d) + i (b c - a d)$ gives
  $$\operatorname{Im}(M_1 M_2^*) = \frac{\sqrt{2 k_4}}{z}\bigl((x p_x) K_{RL2} - (y p_y) K_{RL1}\bigr) = -K_5,$$
  and similarly $\operatorname{Im}(M_{1\mu} M_{2\mu}^*) = -K_{5\lambda}$. Because $K_5$ and $-K_5$ differ only by an overall sign, all conservation laws, functional-dependence identities, and determinant formulas ($\det[M_{K6}] = K_5^2$) are unaffected, while the pointwise equality $\operatorname{Im}(M_1 M_2^*) = K_5$ fails wherever $K_5 \neq 0$.
- **Lean counterexamples & exact identities**:
  - Euclidean case (`Papers.arxiv_2109_04937.Oscillator112Euclidean`): `im_m1Euc_mul_star_m2Euc_eq_neg_k5Euc` proves $\operatorname{Im}(M_1 M_2^*) = -K_5$, and `erratum_eq24_im_ne_k5Euc` exhibits $(k_1, k_2, k_3, k_4) = (1, 1, 1, 1/2)$ and $u = ((1,1,1), (1,2,3)) \in \text{octantPhaseDomain}$ where $\operatorname{Im}(M_1 M_2^*) = -2 \neq 2 = K_5$.
  - Conformal case (`Papers.arxiv_2109_04937.Oscillator112Conformal`): `im_m1Mu_mul_star_m2Mu_eq_neg_k5Lam` proves $\operatorname{Im}(M_{1\mu} M_{2\mu}^*) = -K_{5\lambda}$, and `erratum_eq32_im_ne_k5Lam` exhibits $(\lambda, k_1, k_2, k_3, k_4) = (1/12, 1, 1, 1, 1/2)$ and $u = ((1,1,1), (1,2,3)) \in \text{anisoPhaseDomain}(1/12)$ where $\operatorname{Im}(M_{1\mu} M_{2\mu}^*) = -43/6 \neq 43/6 = K_{5\lambda}$.
- **Repaired relation**: $\operatorname{Im}(M_1 M_2^*) = -K_5$ (equivalently $K_5 = \operatorname{Im}(M_1^* M_2)$) and $\operatorname{Im}(M_{1\mu} M_{2\mu}^*) = -K_{5\lambda}$ (equivalently $K_{5\lambda} = \operatorname{Im}(M_{1\mu}^* M_{2\mu})$).
