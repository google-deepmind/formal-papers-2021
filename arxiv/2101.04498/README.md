# Immortal Branching Processes (`arXiv:2101.04498v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. L. Krapivsky and S. Redner, *"Immortal Branching Processes"*,
`arXiv:2101.04498v3` (`Physica A` 571, 125853 (2021)).

## Source & Attribution

- **Title**: *Immortal Branching Processes*
- **Author(s)**: P. L. Krapivsky, S. Redner
- **Copyright**: Copyright © 2021 P. L. Krapivsky, S. Redner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04498v3 (`arXiv:2101.04498v3`); DOI: https://doi.org/10.1016/j.physa.2021.125853; Physica A 571, 125853 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

The analytical results across Sections 1–4 and Appendices A and B of `arXiv:2101.04498v3` (Section 5
is narrative discussion) are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms. All
declarations are isolated inside `namespace Papers.arxiv_2101_04498` and stated on canonical
`Mathlib` and `PaperLib` carriers (`MeasureTheory.Measure ℕ`, `MeasureTheory.Measure (ℕ × ℕ)`,
`Real.Gamma`, `Real.upperIncompleteGamma`, `Real.eulerMascheroniConstant`, and
`Asymptotics.IsSlowlyVarying`).

Key highlights of the formalization:
- **Section 2 (Classical critical branching)**: Exact geometric distribution `criticalBranchingProb`,
  probability measure `criticalBranchingMeasure`, master-equation verification, exponential ansatz
  uniqueness, full $\ell^1$-uniqueness (`eq_criticalBranchingProb_of_isCriticalBranchingSol`),
  moment recurrence (`hasDerivAt_criticalBranchingMoment`), divergence of mean extinction time, and
  scaling limit $t^2 P_{m(t)}(t) \to e^{-\mu}$.
- **Section 3 & Appendix A (Branching without extinction)**: Laplace-domain recurrence (Eq. (7)),
  repaired generating function ODE (Eq. (8)), exact Laplace solution Eq. (9)
  via $E_1(s)$, canonical time-domain Volterra renewal construction `noExtinctionProb` and
  probability measure `noExtinctionMeasure`, master-equation verification (`isNoExtinctionSol_noExtinctionProb`),
  impossibility of the exponential ansatz (`not_isNoExtinctionSol_criticalExpAnsatz`), Chapman–Kolmogorov
  symmetry (`noExtinctionProb_one_eq_tsum_sq`) and antitonicity of $P_1(t)$, and unconditional
  Hardy–Littlewood–Karamata Tauberian & monotone-density proofs of $m P_m(t) \ln t \to 1$, moment
  growth $\langle m^k \rangle(t) \sim (k-1)!\, t^k / \ln t$, and exponential scaling
  $m(t)\ln t\, P_{m(t)}(t) \to e^{-\mu}$.
- **Section 4 & Appendix B (Branching with input & two-type branching)**: Single-type immigration
  branching (`immigrationBranchingProb`, `immigrationBranchingMeasure`, Gamma scaling limit, and
  algebraic moment growth), two-type generating function PDE Eq. (25), method of characteristics
  Eqs. (26)–(27), repaired Riccati reduction Eq. (30), master-equation-to-PDE
  bridge (`isTwoTypeGenFunPDE_twoTypeGenFun_of_sol`), characteristic uniqueness
  (`twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde`), and for $r = 1/4, \gamma = 1$, exact closed-form
  joint distribution `twoTypeSpecialProb`, nonnegativity, probability measure on $\mathbb{N} \times \mathbb{N}$,
  master-equation verification (`isTwoTypeBranchingSol_twoTypeSpecialProb`), and all four marginal/slice
  laws (`twoTypeProgenitorProb`, `twoTypePostMitoticProb`, `twoTypeEmptyProb`, `twoTypeProgenitorOnlyProb`).

## Formalization Notes

Two minor typographical sign/scaling discrepancies in intermediate equations of `arXiv:2101.04498v3`
were identified, disproved via counterexamples under standard Lean axioms, and repaired in the
downstream derivations:

1. **Sign of $+z$ in the Laplace-domain generating function ODE (Section 3, Eq. (8) in `arXiv:2101.04498v3`)**:
   - *Discrepancy*: Eq. (8) prints the generating function ODE for
     $\mathcal{P}(s, z) = \sum_{m \ge 1} \widetilde{P}_m(s) z^m$ as
     $$s\,\mathcal{P} = (z - 1)^2 \frac{d\mathcal{P}}{dz} + (z - 1)\widetilde{P}_1(s) - z.$$
     Summing Eq. (7) against $z^m$ over $m \ge 1$ yields
     $+z$ rather than $-z$:
     $$s\,\mathcal{P}(s, z) = (z - 1)^2 \frac{\partial\mathcal{P}}{\partial z}(s, z) + (z - 1)\widetilde{P}_1(s) + z.$$
     Under the substitution $\zeta = 1 / (1 - z)$ ($z = 1 - 1/\zeta$), the $+z$ form transforms
     into Eq. (A.1),
     $s\mathcal{P} = \frac{d\mathcal{P}}{d\zeta} + 1 - \frac{\widetilde{P}_1(s) + 1}{\zeta}$,
     which is the equation solved in Appendix A.
   - *Lean formalization*:
     - Counterexample on every valid master-equation solution at every $z \in (-1, 1) \setminus \{0\}$
       and unconditionally on `noExtinctionProb`:
       `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_ode_printed_false`
       (`Papers/arxiv_2101_04498/NoExtinctionLaplace.lean`) and
       `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_noExtinctionProb_ode_printed_false`
       (`Papers/arxiv_2101_04498/NoExtinctionExistence.lean`).
     - Repaired statement:
       `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_ode`
       (`Papers/arxiv_2101_04498/NoExtinctionLaplace.lean`).

2. **Factors of $\gamma^{-1}$ in the general-$\gamma$ Riccati characteristic ODE (Section 4, Eq. (30) in `arXiv:2101.04498v3`)**:
   - *Discrepancy*: Under Eq. (28) $y(t) - 1 = (Y - 1)e^{\gamma(t - T)}$ and Eq. (29)
     $u(t) = \gamma(1 - Y)e^{\gamma(t - T)}$, we have $1 - y = u / \gamma$ and
     $\frac{du}{dt} = \gamma u$. Substituting into the first characteristic equation of Eq. (26)
     $\frac{dx}{dt} = x(1 - y) - r(x - y)^2$ gives
     $$\frac{dx}{du} = \frac{x}{\gamma^2} - \frac{r}{\gamma u}\left(x - 1 + \frac{u}{\gamma}\right)^2,$$
     whereas Eq. (30) prints $\frac{dx}{du} = \frac{x}{\gamma}$ and $(x - 1 + u)^2$ without the
     $\gamma^{-1}$ scaling factors. At $\gamma = 1$ (the case analyzed in Appendix B), both
     expressions coincide identically.
   - *Lean formalization*:
     - Counterexample at $\gamma = 2, r = 0, Y = 0$:
       `Papers.arxiv_2101_04498.characteristic_riccati_ode_printed_false`
       (`Papers/arxiv_2101_04498/TwoTypeBranching.lean`).
     - Repaired general-$\gamma$ statement and $\gamma = 1$ specialization:
       `Papers.arxiv_2101_04498.characteristic_riccati_ode` and
       `Papers.arxiv_2101_04498.characteristic_riccati_ode_gamma_one`
       (`Papers/arxiv_2101_04498/TwoTypeBranching.lean`).

## Module Overview

- **`Papers/arxiv_2101_04498.lean`**: Top-level module re-exporting all 13 leaf modules.
- **`Papers/arxiv_2101_04498/CriticalBranching.lean`**: Section 2 (Eqs.
  (3)–(5)) — classical critical birth-death branching process $P_m(t) = t^{m-1}/(1+t)^{m+1}$
  for $m \ge 1$ and $P_0(t) = t/(1+t)$, probability measure construction on $\mathbb{N}$,
  master-equation verification, exponential ansatz uniqueness, and divergence of the mean
  survival time $\int_0^\infty (1 - P_0(t))\,dt = \infty$ and $\int_0^\infty t P_1(t)\,dt = \infty$.
- **`Papers/arxiv_2101_04498/CriticalBranchingMoments.lean`**: Section 2 (Eq. (5) and moment
  formulas) and Section 3 (Eq. (18)) — uniqueness of normalized
  master-equation solutions, integer moments $M_k(t) = \sum_{m \ge 1} m^k P_m(t)$, closed forms
  for $M_0, M_1, M_2$, derivative recurrence
  $\frac{dM_k}{dt} = \sum_{j=0}^{k-2}\binom{k}{j}(1 + (-1)^{k-j})M_{j+1}$, and long-time scaling
  limit $t^2 P_{m(t)}(t) \to e^{-\mu}$ as $m(t)/t \to \mu \ge 0$ (in particular,
  $t^2 P_m(t) \to 1$ for fixed $m \ge 1$).
- **`Papers/arxiv_2101_04498/ImmigrationBranching.lean`**: Section 1 (Eq. (2))
  and Section 4 (Eqs. (19)–(22)) — critical branching with steady cell input
  at rate $\beta$, exact gamma-ratio population distribution
  $P_m(t) = \frac{\Gamma(m + \beta - 1)}{\Gamma(\beta)\Gamma(m)} \frac{t^{m-1}}{(1+t)^{m-1+\beta}}$,
  generating function $\sum_{m \ge 1} P_m(t) z^m = z(1 + t - tz)^{-\beta}$, scaling limit
  $t P_{m(t)}(t) \to \mu^{\beta - 1} e^{-\mu} / \Gamma(\beta)$, mean mortal progenitor count
  $\beta t$ (`tsum_sub_one_mul_immigrationBranchingProb`), and algebraic moment growth
  $M_k(t) / t^k \to \Gamma(k + \beta)/\Gamma(\beta)$.
- **`Papers/arxiv_2101_04498/NoExtinctionLaplace.lean`**: Section 3 (Eqs.
  (6)–(9)) — immortal branching process with single-cell death suppressed, Laplace-domain
  recurrence relations (Eq. (7)), repaired generating function ODE (Eq. (8)),
  and transformation to $\zeta = 1 / (1 - z)$.
- **`Papers/arxiv_2101_04498/NoExtinctionLaplaceSol.lean`**: Appendix A (Eqs.
  (A.1)–(A.5)) — exact solution of the Laplace-domain generating function ODE via the exponential
  integral $E_1(s) = \Gamma(0, s)$, elimination of the growing exponential mode $\Phi(s) = 0$,
  and Taylor coefficient extraction yielding Eq. (9).
- **`Papers/arxiv_2101_04498/NoExtinctionExistence.lean`**: Section 3 —
  canonical Volterra renewal construction of $P_1(t)$ and $P_m(t)$ (`noExtinctionProb`),
  probability measure `noExtinctionMeasure`, verification of `IsNoExtinctionSol`, Laplace-domain
  identification, Chapman–Kolmogorov symmetry, antitonicity of $P_1(t)$, and moment renewal law.
- **`Papers/arxiv_2101_04498/NoExtinctionAsymptotics.lean`**: Section 3 (Eqs.
  (10)–(18)) — small-$s$ Laplace asymptotics $\widetilde{P}_1(s) \sim [s(-\ln s - \gamma)]^{-1}$,
  inductive long-time decay $P_m(t) \sim (m \ln t)^{-1}$ given $P_1(t) \sim (\ln t)^{-1}$,
  exact moment ODEs (Eq. (14a)), and asymptotic ansatz-consistency checks.
- **`Papers/arxiv_2101_04498/NoExtinctionTrueAsymptotics.lean`**: Section 3 —
  impossibility of the exponential ansatz (`not_isNoExtinctionSol_criticalExpAnsatz`) and
  unconditional time-domain asymptotics for `noExtinctionProb` via Hardy–Littlewood–Karamata
  Tauberian inversion and Landau–Karamata monotone density: $m P_m(t) \ln t \to 1$,
  $\langle m^k \rangle(t) / ((k-1)!\, t^k / \ln t) \to 1$, and $m(t)\ln t\, P_{m(t)}(t) \to e^{-\mu}$.
- **`Papers/arxiv_2101_04498/TwoTypeBranching.lean`**: Section 4 (Eqs.
  (23)–(31)) and Appendix B (Eqs. (B.1)–(B.8)) — two-type progenitor /
  post-mitotic branching process with steady progenitor input, joint generating function PDE
  (Eq. (25)), characteristic ODEs (Eq. (26)), repaired Riccati reduction
  (Eq. (30)), and exact $r = 1/4, \gamma = 1$ generating function and marginal laws.
- **`Papers/arxiv_2101_04498/TwoTypePDEBridge.lean`**: Section 4 and Appendix B — termwise partial
  derivatives of `twoTypeGenFun`, master-equation-to-PDE bridge
  (`isTwoTypeGenFunPDE_twoTypeGenFun_of_sol`), characteristic uniqueness off and on the diagonal
  $X + Y = 2$ (`twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde`,
  `twoTypeGenFun_eq_twoTypeSpecialGenFun_of_pde_of_add_eq_two`), and non-vacuity witnesses
  (`isTwoTypeGenFunPDE_twoTypeSpecialGenFun_characteristic_hypotheses`).
- **`Papers/arxiv_2101_04498/TwoTypeJointDist.lean`**: Appendix B — exact closed-form two-type
  joint distribution `twoTypeSpecialProb` for $r = 1/4, \gamma = 1$, boundary specializations,
  and 2D generating function identity `twoTypeGenFun_twoTypeSpecialProb`.
- **`Papers/arxiv_2101_04498/TwoTypeJointMeasure.lean`**: Appendix B — compound-Poisson
  nonnegativity (`twoTypeSpecialProb_nonneg`), total probability normalization
  (`hasSum_twoTypeSpecialProb`), probability measure on $\mathbb{N} \times \mathbb{N}$
  (`instIsProbabilityMeasureTwoTypeSpecial`), and exact progenitor and post-mitotic marginals.
- **`Papers/arxiv_2101_04498/TwoTypeJointMaster.lean`**: Section 4 and Appendix B — termwise time
  differentiation and verification that `twoTypeSpecialProb` solves the two-type master equation
  Eq. (24) (`isTwoTypeBranchingSol_twoTypeSpecialProb`).
