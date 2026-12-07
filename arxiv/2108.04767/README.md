# Symmetries and Riemann Invariants (`arXiv:2108.04767v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled mathematical content of A. Michel Grundland, *Symmetries and
Riemann Invariants* (`arXiv:2108.04767v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of
A. Michel Grundland, *Symmetries and Riemann Invariants*, `arXiv:2108.04767v1`
(`conference_pavel2021.tex`, lines 1–481 up to `\end{document}`),
together with their formal repairs and counterexample witnesses in `Papers.arxiv_2108_04767`.

### 1. Compatibility Condition on $\psi^s(r^1, \dots, r^k)$ in the Implicit Hodograph Formula (`eqs. (1.11)–(1.12)`)

- **Source location**: `conference_pavel2021.tex`, Section 1, step `5)`, lines 293–312,
  equations `(1.11)` and `(1.12)`.
- **Source statement**: Step `5)` states that a solution $\lambda^s$ of `(1.10)` determines the
  solution of the uncoupled Pfaffian wave system
  $$dr^s = \xi^s(x)\,\lambda^s(r^1, \dots, r^k), \qquad s = 1, \dots, k \qquad (1.11)$$
  in the implicit form
  $$\lambda^s_\mu(r^1, \dots, r^k)\,x^\mu = \psi^s(r^1, \dots, r^k), \qquad (1.12)$$
  "where the $\psi^s$ are arbitrary functions of $r^1, \dots, r^k$."
- **Mathematical observation**: When $k \ge 2$, completely unconstrained functions
  $\psi^1, \dots, \psi^k$ of all $k$ variables $(r^1, \dots, r^k)$ in `(1.12)` introduce
  off-diagonal cross-derivatives $\partial r^\ell / \partial x^\nu$ ($s \neq \ell$) upon implicit
  differentiation, so $dr^s$ fails in general to be proportional to $\lambda^s(r)$ alone as
  required by `(1.11)`. Differentiating `(1.12)` shows that the off-diagonal coefficients
  $\sum_\mu (\partial \lambda^s_\mu / \partial r^\ell)\,x^\mu - \partial \psi^s / \partial r^\ell$
  vanish along the level set `(1.12)` precisely when $\psi^1, \dots, \psi^k$ satisfy the same
  first-order Darboux compatibility system
  $$\frac{\partial \psi^s}{\partial r^\ell} = a^s_\ell(r)\,\psi^s + b^s_\ell(r)\,\psi^\ell
    \qquad (s \neq \ell)$$
  satisfied by each coordinate component $\lambda^s_\mu$ under `(1.7)` (in agreement with the
  generalized hodograph formulation in Grundland & Żelazny, *J. Math. Phys.* **24** (1983),
  2305–2329, where the general solution of this linear system depends on $k$ arbitrary functions of
  a single variable rather than $k$ unconstrained functions of $k$ variables).
- **Counterexample witness**: `Papers.arxiv_2108_04767.not_satisfiesPfaffianWaveSystem_unconstrained_psi`
  (`Papers/arxiv_2108_04767/Characteristics.lean`) exhibits constant linearly independent wave
  covectors $\tilde{\lambda}^0 = (1, 0)$, $\tilde{\lambda}^1 = (0, 1)$ on $\mathbb{R}^2$ ($p = k = 2$)
  satisfying `(1.10)` with $\alpha = \beta = 0$, together with smooth functions
  $\psi^0(r_0, r_1) = r_0 + r_1$ and $\psi^1(r_0, r_1) = r_1$. The unique global solution of
  `(1.12)` is $r(x_0, x_1) = (x_0 - x_1, x_1)$, whose first component has differential
  $dr^0 = dx_0 - dx_1$, which admits no scalar factor $\xi^0(x)$ satisfying
  $dr^0 = \xi^0(x)\,\tilde{\lambda}^0$.
- **Formalization**: `Papers.arxiv_2108_04767.satisfiesPfaffianWaveSystem_of_implicitHodographEq`
  and `Papers.arxiv_2108_04767.satisfiesHydrodynamicSystem_of_implicitHodographCharacteristics`
  (`Papers/arxiv_2108_04767/Characteristics.lean`) establish the exact implicit-differentiation
  implication from `(1.12)` to `(1.11)` and to `(1.1)` under the matching Darboux compatibility
  equations for $\tilde{\lambda}^s$ and $\psi^s$ and nonvanishing diagonal denominators.

### Minor Typographic Notes (Not Mathematical Discrepancies)

The presentation slides also contain three minor typographic slips that are handled transparently
in the formalization:
1. In `conference_pavel2021.tex`, line 281 (`eq. (1.8)`), $\gamma^\alpha_s(f^1, \dots, f^k)$ is
   written with upper index $k$ instead of $q$, whereas $\gamma^\alpha_s$ is defined on the
   $q$-dimensional hodograph space $\mathfrak{B} \subset \mathbb{R}^q$ (line 249) and line 285
   (`eq. (1.9)`) writes $u = (f^1(r^1, \dots, r^k), \dots, f^q(r^1, \dots, r^k))$.
2. In `conference_pavel2021.tex`, line 386 (`eq. (2.9)`), the summation sign is printed as
   $\sum_{i,j=1}^k (\Lambda^{-1})^\ell_j \lambda^j_a \partial/\partial x^\ell$ with subscript $i$
   in place of the summed index $\ell \in \{1, \dots, k\}$.
3. In `conference_pavel2021.tex`, line 421, the restriction bar is printed with superscripts
   $\bar{u}^{k+1} = \dots = \bar{u}^p = 0$ for the transverse partial derivatives
   $\bar{u}_{k+1} = \dots = \bar{u}_p = 0$ of `eq. (2.13)` (lines 412 and 435).

## Source & Attribution

- **Title**: *Symmetries and Riemann Invariants*
- **Author(s)**: A. Michel Grundland
- **Copyright**: Copyright © 2021 A. Michel Grundland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04767 (`arXiv:2108.04767v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX source `conference_pavel2021.tex` (lines 1–481 up to
`\end{document}`; uncompiled material appearing after `\end{document}` on lines 482–744 and
`%`-commented text on line 368 are outside the compiled document).

Every definition, construction, intermediate equation, and mathematical claim in Section 1
(*Multiple Riemann Waves for Hydrodynamic Systems*, equations `(1.1)`–`(1.12)`) and Section 2
(*Symmetries and Riemann Wave Solutions*, equations `(2.1)`–`(2.14)`, the subsequent unnumbered
conditional symmetry system display, and the concluding comparison between generalized
characteristics and conditional symmetry reduction) is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or
conditional conjecture hypotheses.

## Module Map

All declarations live inside `namespace Papers.arxiv_2108_04767` and are re-exported by the
top-level umbrella `Papers/arxiv_2108_04767.lean`:

| Module | Contents & Source Correspondence (`conference_pavel2021.tex`) |
|:--- |:--- |
| `Papers/arxiv_2108_04767/Defs.lean` | Coordinate partial derivatives (`coordDeriv`), first-order homogeneous hydrodynamic-type PDE systems `A^i(u) u_i = 0` (`SatisfiesHydrodynamicSystem`, `eq. (1.1)`), wave pencils and characteristic kernels (`wavePencil`, `HasNontrivialWaveKernel`, `SatisfiesWaveRelation`, `eqs. (1.4)–(1.5)`), linear Riemann invariants (`riemannInvariant`, `riemannInvariants`, `eqs. (1.3), (2.1)`), simple and `k`-wave equations (`SatisfiesSimpleWaveEq`, `SatisfiesKWaveEq`, `eqs. (1.2), (2.2)`), implicit-differentiation matrices (`phiMatrix`, `phiMatrixFromPartials`, `leadingWaveMatrix`, `eqs. (2.4), (2.8)`, and the unnumbered conditional symmetry display), and horizontal space-shear symmetry vector fields (`spaceShearField`, `IsGraphTangentOn`, `eqs. (2.5)–(2.7)`). |
| `Papers/arxiv_2108_04767/Characteristics.lean` | Generalized method of characteristics (`Section 1`, `eqs. (1.1)–(1.12)`): simple-wave implicit chain rule (`coordDeriv_of_simpleWaveEq`), rank-at-most-`1` bound (`finrank_range_fderiv_le_one_of_simpleWaveEq`), and characteristic kernel necessity (`hasNontrivialWaveKernel_of_simpleWaveSolution`); `k`-wave tangent-map decomposition and rank-at-most-`k` bound (`HasWaveTangentDecomposition`, `finrank_range_fderiv_le_of_hasWaveTangentDecomposition`, `satisfiesHydrodynamicSystem_of_waveTangentDecomposition`); hodograph involutivity, rescaling invariance, and Frobenius commutation criterion (`SatisfiesHodographInvolutivity`, `satisfiesHodographInvolutivity_smul`, `lieBracket_smul_smul_eq_zero_iff`); local Frobenius existence of holonomic parametrizations from commuting vector fields and converse Lie-bracket vanishing (`exists_holonomicParametrization_of_lieBracket_eq_zero`, `SatisfiesHolonomicParametrization`, `lieBracket_eq_zero_of_holonomicParametrization`); derivation of the second-order linear differential constraints (`SatisfiesSecondOrderWaveConstraint`, `satisfiesSecondOrderWaveConstraint_of_normalizedInvolutivity`, `eq. (1.10)`); and Pfaffian wave systems, compatible implicit hodograph differentiation, and `k`-wave synthesis (`SatisfiesPfaffianWaveSystem`, `SatisfiesImplicitHodographEq`, `satisfiesPfaffianWaveSystem_of_implicitHodographEq`, `satisfiesHydrodynamicSystem_of_implicitHodographCharacteristics`, `eqs. (1.11)–(1.12)`). |
| `Papers/arxiv_2108_04767/SymmetryReduction.lean` | Implicit Riemann `k`-waves and graph symmetries (`Section 2`, `eqs. (2.1)–(2.8)`): local existence, `C^n` smoothness, automatic `φ(x)` invertibility, and local uniqueness near `x = 0` (`localKWaveSolution`, `contDiffAt_localKWaveSolution`, `eventuallyEq_of_satisfiesKWaveEq_nhds_zero`, `exists_open_nhds_satisfiesKWaveEq`); exact tangent-map formula via `φ(x)⁻¹` (`phiMatrix_mulVec_coordDeriv_riemannInvariants`, `coordDeriv_of_satisfiesKWaveEq`, `eqs. (2.3)–(2.4)`); differential rank bound `≤ k` (`finrank_range_fderiv_le_of_satisfiesKWaveEq`); directional annihilation and both infinitesimal and finite-time autonomous ODE flow invariance of `{(x, u(x))}` (`sum_mul_coordDeriv_eq_zero_of_waveOrthogonal`, `isGraphTangentOn_of_waveOrthogonal`, `mem_graph_of_autonomousIntegralCurve_spaceShearField`, `eqs. (2.5)–(2.7)`); and reduction of `A^i(u) u_i = 0` to the coupled wave-pencil equation (`satisfiesHydrodynamicSystem_iff_reducedKWaveEq`, `eq. (2.8)`). |
| `Papers/arxiv_2108_04767/Rectification.lean` | Coordinate rectification and conditional symmetry reduction (`Section 2`, `eqs. (2.9)–(2.14)` and the unnumbered conditional symmetry system display): canonical horizontal symmetry fields (`canonicalSymmetryField`), linear independence (`linearIndependent_canonicalSymmetryField`), wave orthogonality (`sum_lam_mul_canonicalSymmetryDir_eq_zero`), and pairwise commutativity (`lieBracket_canonicalSymmetryField`); rectifying coordinates (`rectifyingCoordMap`), explicit closed-form inverse (`invRectifyingCoordMap`), `C^n` partial diffeomorphism (`rectifyingOpenPartialHomeomorph`), and pushforward/pullback rectification to `∂/∂x̄^a` (`fderiv_rectifyingCoordMap_canonicalSymmetryField`, `pullback_rectifyingCoordMap_transverse`, `eqs. (2.10)–(2.11)`); characterization of `ū = f(x̄^1, ..., x̄^k)` as the general solution of `ū_{k+1} = ... = ū_p = 0` (`exists_leadingProfile_of_satisfiesRectifiedInvariance`, `satisfiesRectifiedInvariance_univ_iff`, `eqs. (2.12)–(2.13)`); and transformed hydrodynamic PDE together with equivalence to the overdetermined conditional symmetry system (`hydrodynamicSum_eq_rectifiedSystemSum`, `totalRiemannDeriv_eq_phiMatrix_inv_mul_lam`, `SatisfiesConditionalSymmetrySystem`, `satisfiesHydrodynamicSystem_kWave_iff_conditionalSymmetrySystem`, `eq. (2.14)` and the unnumbered conditional symmetry system display). |
| `Papers/arxiv_2108_04767/Comparison.lean` | Synthesis and constraint relaxation (`Objective` line 170 & lines 439–441): inclusion proving that every homogeneous Riemann `k`-wave constructed via generalized characteristics is invariant under the canonical symmetry generators and solves the rectified conditional symmetry system (`conditionalSymmetrySystem_of_characteristicsKWave`, `exists_open_nhds_localKWave_conditionalSymmetry_iff`), paired with an explicit nonlinear `p = 3, q = 2, k = 2` hydrodynamic system and exact rank-`2` double-wave solution (`relaxationSolution`) obtained via conditional symmetry reduction whose wave covectors violate both `eq. (1.7)` and `eq. (1.10)` (`exists_conditionalSymmetryKWave_not_secondOrderConstrained`). |
