# Formalization of `arXiv:2111.12882`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed point*
- **Author(s)**: Eduardo Garibaldi, Irene Inoquio-Renteria
- **Copyright**: Copyright © 2022 Eduardo Garibaldi, Irene Inoquio-Renteria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12882 (`arXiv:2111.12882v1`); DOI: https://doi.org/10.1007/s11005-022-01573-8; Letters in Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of every compiled definition, construction,
lemma, proposition, theorem, and corollary in `main.tex`
(`arXiv:2111.12882`, DOI `10.1007/s11005-022-01573-8`).

All declarations are proved inside `namespace Papers.arxiv_2111_12882` solely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorems, and zero conjecture axioms.

As documented in [Formalization Notes](#formalization-notes), Proposition 16 (`Prop1`, `main.tex:917-921`) requires
the sharp radius bound $r \in (0, \min(\varrho_1, \varrho_0 / 2))$ rather than arbitrary
$r \in (0, \varrho_1)$. Both the explicit counterexample (`counterexample_literal_prop1`) and the
repaired Gibbs theorem (`proposition_gibbs_repaired`) are proved in `Gibbs.lean`, preserving
Theorem 3 (`theorem_2_equilibrium_and_gibbs`) and Corollaries 4 and 5 in full.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2111_12882.lean](Papers/arxiv_2111_12882/) | Root module importing all nine paper submodules. |
| [Defs.lean](Papers/arxiv_2111_12882/Defs.lean) | Family $\mathscr{F}$ (`IsIndifferentExpandingCoeff`, `InFamilyF`), concave moduli `IsConcaveModulus`, `HasModulus`, `modulusSeminorm`, `IsTCompatible`, `transferOpFun`, pressures, `dynamicBall`, `IsJacobian`. |
| [LiftAndDual.lean](Papers/arxiv_2111_12882/LiftAndDual.lean) | Real lift `liftOfCoeff`, inverse branches `branchInv`, bounded linear operators `transferOp` / `transferOpComplex`, and Riesz–Markov–Kakutani dual `transferDualMeasure` / `normalizedTransferDual`. |
| [Compatibility.lean](Papers/arxiv_2111_12882/Compatibility.lean) | Quantitative expansion (Lemma 6), topological exactness, dynamic-ball injectivity, sufficient condition for $T$-compatibility (Proposition 7), and Birkhoff distortion bounds. |
| [Moduli.lean](Papers/arxiv_2111_12882/Moduli.lean) | Concavity and condition `(1)` verification for `omega = V^2, Omega = V`, Manneville–Pomeau maps `mannevilleCoeff` and `alphaBetaModulus`, slowly varying maps `slowlyVaryingCoeff` and iterated-log moduli `iterLog2Modulus` / `slowPotModulus`, and `doubleLegendreModulus`. |
| [TransferOperator.lean](Papers/arxiv_2111_12882/TransferOperator.lean) | Eigenproperties (`proposition_eigenproperties`), equicontinuity (`equicontinuous_and_bounded_normalized_iterates`), uniform convergence (`proposition_convergence_of_iterates`), spectral maximality (`proposition_eigenvalue_maximality`), and Theorem 2 (`theorem_1_ruelle_perron_frobenius`). |
| [RokhlinFormula.lean](Papers/arxiv_2111_12882/RokhlinFormula.lean) | Markov branch partition `branchPartition` / `branchOpenArc`, generating property, Rokhlin's formula (`theorem_rokhlin_formula`, `lemma_partition_and_rokhlin_formula`), and Lemma 13 (`lemma_4_eigenmeasure_jacobian`). |
| [EquilibriumPressure.lean](Papers/arxiv_2111_12882/EquilibriumPressure.lean) | Lower bound (`lemma_log_chi_le_openCoverPressure`), open-cover pressure (`openCoverPressure_eq_log_chi`), `potential_zero_lt_log_chi`, variational upper bound (`freeEnergy_le_log_chi`), and equilibrium uniqueness (`proposition_equilibrium_state`). |
| [Gibbs.lean](Papers/arxiv_2111_12882/Gibbs.lean) | Repaired Gibbs proposition (`proposition_gibbs_repaired`), Theorem 3 (`theorem_2_equilibrium_and_gibbs`), and literal-radius counterexample (`exists_counterexample_literal_prop1`, `counterexample_literal_prop1`). |
| [Corollaries.lean](Papers/arxiv_2111_12882/Corollaries.lean) | Corollaries 4 and 5 (`corollary_A_manneville_pomeau`, `corollary_B_slowly_varying`) and concrete non-vacuity witnesses (`exists_nonvacuous_manneville_rpf_gibbs_witness`, `exists_nonvacuous_slowly_varying_witness`). |

## Statement Correspondence (`main.tex`)

| Paper Label / Section | Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1.1 Family $\mathscr{F}$, $\mathcal{M}$, $\mathscr{C}_\omega(\mathbb{T})$ | `main.tex:99-119` | `IsIndifferentExpandingCoeff`, `InFamilyF`, `IsConcaveModulus`, `HasModulus`, `modulusSeminorm` |
| Definition 1 (`modulosepreimagens`) | `main.tex:123-136` | `IsTCompatibleWith`, `IsTCompatible` |
| §1.1 $\omega = V^2, \Omega = V$ illustration | `main.tex:145-148` | `compat_liminf_sq_self` |
| §1.2 $\mathscr{L}_f$, $\mathscr{L}_f^*$, $P(T, f)$ | `main.tex:184-202` | `transferOp`, `transferDualMeasure`, `variationalPressure`, `openCoverPressure` |
| Theorem 2 (`t:Theorem 1`) | `main.tex:208-217` | `theorem_1_ruelle_perron_frobenius` |
| Theorem 3 (`t:Theorem 2`) | `main.tex:221-229` | `theorem_2_equilibrium_and_gibbs` |
| Corollary 4 (`corA`) | `main.tex:235-240` | `corollary_A_for_any_concave_alphaBeta`, `corollary_A_manneville_pomeau` |
| Corollary 5 (`corB`) | `main.tex:246-253` | `corollary_B_for_any_concave_thresholds`, `corollary_B_slowly_varying` |
| Lemma 6 (`desigualdade distancia`) | `main.tex:276-281` | `exists_expanding_radius_props`, `lemma_expanding_dist`, `lemma_expanding_dist_inFamilyF` |
| Proposition 7 (`compatibilidadesuficiente`) | `main.tex:318-324` | `proposition_sufficient_compatibility_with_radius`, `proposition_sufficient_compatibility` |
| §2 Double Legendre modulus | `main.tex:389-423` | `doubleLegendreModulus`, `isConcaveModulus_doubleLegendreModulus`, `legendreTruncated_le_doubleLegendreModulus`, `legendreBase_le_doubleLegendreModulus` |
| Proposition 8 (`autoequacoes`) | `main.tex:447-450` | `proposition_eigenproperties` |
| Lemma 9 (unlabelled equicontinuity lemma) | `main.tex:550-552` | `equicontinuous_and_bounded_normalized_iterates` |
| Proposition 10 (`convergence of iterates`) | `main.tex:606-608` | `proposition_convergence_of_iterates` |
| Proposition 11 (`final teorema inicial`) | `main.tex:642-645` | `proposition_eigenvalue_maximality` |
| Theorem (unnumbered, Rokhlin formula) | `main.tex:710-717` | `theorem_rokhlin_formula_of_branches`, `theorem_rokhlin_formula` |
| Lemma 12 (`Partition and Rokhlin formula`) | `main.tex:721-729` | `lemma_partition_and_rokhlin_formula` |
| Lemma 13 (`lem: lem 4`) | `main.tex:755-758` | `lemma_4_eigenmeasure_jacobian` |
| Lemma 14 (`pressure log`) | `main.tex:808-810` | `lemma_log_chi_le_openCoverPressure`, `openCoverPressure_eq_log_chi` |
| Proposition 15 (`Conditions 1 2 and 3`) | `main.tex:847-849` | `proposition_equilibrium_state` |
| Proposition 16 (`Prop1`) | `main.tex:917-921` | `proposition_gibbs_repaired` (repaired radius), `counterexample_literal_prop1` (disproof of literal statement) |

## Canonical Shared Carriers Reused

- Circle $\mathbb{T}$ and arcs: `UnitAddCircle` (`Mathlib.Topology.Instances.AddCircle.Real`) and `Dynamics.circleIoo`, `Dynamics.circleNearestLift` (`PaperLib.Dynamics.Circle.OrderCocycle`).
- Borel probability measures and fixed-point theorems: `MeasureTheory.ProbabilityMeasure`, `TauCeti.schauderFixedPoint_compactConvex` (`TauCeti.Analysis.Convex.SchauderFixedPoint`), `TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact`, `Dynamics.exists_isFixedPt_probabilityMeasure` (`PaperLib.Topology.FixedPoint.ProbabilityMeasure`), `BoundedContinuousFunction.arzela_ascoli`.
- Regular variation and iterated logarithms: `Asymptotics.IsRegularlyVaryingAtZero`, `Asymptotics.IsSlowlyVarying` (`PaperLib.Analysis.Asymptotics.RegularVariation`), `Real.iteratedLog`, `Real.iteratedExp` (`PaperLib.Analysis.SpecialFunctions.IteratedLog`).
- Entropy, Rokhlin formula, KL divergence, and open covers: `MeasureTheory.kolmogorovSinaiEntropy` (`PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic`), `Dynamics.IsGeneratingPartition` (`PaperLib.Dynamics.IntervalMap.GeneratingPartition`), `Dynamics.branchCondProbOf`, `Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_nonpos`, `Dynamics.kolmogorovSinaiEntropy_toReal_add_integral_log_eq_zero_iff` (`PaperLib.Dynamics.IntervalMap.BranchEntropy`), `Dynamics.IsOpenCover`, `Dynamics.dynSetCover` (`PaperLib.Dynamics.TopologicalEntropy.OpenCover`).

## Formalization Notes

This file records statement discrepancies encountered while formalizing Eduardo Garibaldi and
Irene Inoquio-Renteria, *A Ruelle–Perron–Frobenius theorem for expanding circle maps with an
indifferent fixed point* (`arXiv:2111.12882`, *Letters in Mathematical Physics*, 2022, DOI
`10.1007/s11005-022-01573-8`).

### 1. Radius condition in Proposition 16 (`Prop1`, `main.tex:917-921`)

- **Compiled source statement (`main.tex:917-921`, `arXiv:2111.12882`)**:
  Proposition 16 (`Prop1`) states that the unique equilibrium measure $\mu = h\nu$ satisfies the
  two-sided Gibbs estimate
  $$K_r^{-1} \le \frac{\mu(B(x, n, r))}{e^{S_n f(x) - n P(T, f)}} \le K_r$$
  for **every** $r \in (0, \varrho_1)$, where $\varrho_1 > 0$ is an arbitrary witness radius from
  Definition 1 (`modulosepreimagens`, `main.tex:123-136`).

- **Discrepancy**:
  Definition 1 (`modulosepreimagens`) places no upper bound relating $\varrho_1$ to the
  preimage-separation radius $\varrho_0$ of Lemma 6 (`desigualdade distancia`, `main.tex:276-281`),
  even though the proof of Proposition 7 (`compatibilidadesuficiente`, `main.tex:336`)
  explicitly chooses $\varrho_1 \le \varrho_0 / 2$. When $\varrho_1$ exceeds half the separation
  between consecutive preimages of $0$, a dynamic ball $B(x, n, r)$ of radius
  $r \in (\varrho_0/2, \varrho_1)$ need not lie within a single backward-orbit branch: multiple
  distinct branches remain inside $B(0, n, r)$ along the whole orbit of length $n$, causing
  $\mu(B(0, n, r)) / e^{S_n f(0) - n P(T, f)}$ to diverge linearly in $n$.

- **Formalized counterexample (standard Lean axioms only)**:
  In `Papers/arxiv_2111_12882/Gibbs.lean`, we instantiate all standing hypotheses of Definition 1
  and Theorem 2 (`t:Theorem 1`) on:
  - $V(x) = 20 \sqrt{x}$ ($x \ge 0$), $\sigma = 1/2$ ($N_V = 21$, $a_{20} \approx 0.9675$),
  - $\omega(x) = x^{3/4}$ and $\Omega(x) = x^{1/4}$ ($x \ge 0$),
  - $f \equiv 0$, $\varrho_1 = 0.045 = 9/200$, $C_1 = 1.8 = 9/5$, and radius
    $r = 0.04 = 1/25 \in (0, \varrho_1)$.

  For the unique equilibrium state $\mu$ (here $\chi = 21$, $h \equiv 1$, $P(T, 0) = \log 21$),
  the $n + 1$ disjoint cylinder images $\psi_{20}^k \circ \psi_0^{n-k}((0, 0.04))$ ($0 \le k \le n$)
  all lie inside $B(0, n, 0.04)$, yielding
  $$\frac{\mu(B(0, n, 0.04))}{e^{S_n 0(0) - n P(T, 0)}} \ge (n + 1) \mu((0, 0.04)) \xrightarrow[n\to\infty]{} +\infty.$$

  - Witness theorem: `Papers.arxiv_2111_12882.exists_counterexample_literal_prop1`
  - Refutation of the unrestricted `r ∈ (0, ϱ₁)` statement:
    `Papers.arxiv_2111_12882.counterexample_literal_prop1`

- **Sharp repair (`Papers.arxiv_2111_12882.proposition_gibbs_repaired`)**:
  Restricting $r \in (0, \min(\varrho_1, \varrho_0 / 2))$ (where $\varrho_0 > 0$ is a preimage
  separation radius satisfying $T z_1 = T z_2 \land z_1 \ne z_2 \implies \varrho_0 \le d(z_1, z_2)$)
  restores injectivity of $T^n|_{B(x, n, r)}$, the pre-orbit identification
  $T^n(B(x, n, r)) = T(B(T^{n-1}(x), 1, r))$, and the full two-sided Gibbs inequality for every
  $r \in (0, \min(\varrho_1, \varrho_0 / 2))$. Since Theorem 3 (`t:Theorem 2`, `main.tex:226`) and
  Corollaries 4 and 5 (`corA`, `corB`) assert only *"for every sufficiently small $r > 0$"*
  ($\exists r_0 > 0, \forall r \in (0, r_0)$), they hold in full without modification.

- **Note on the uniform lower-bound step (`main.tex:959-962`)**:
  In proving $\inf_{y \in \mathbb{T}} \mu(B(y, 1, r)) > 0$, the manuscript asserts that the mixing
  time $M_y$ of $B(y, 1, r)$ is locally constant in $y$ and selects a half-open arc inside
  $B(y, 1, r)$ mapped bijectively onto $\mathbb{T}$. In the formalization
  (`uniform_pos_dynamicBall_one` in `Papers/arxiv_2111_12882/Gibbs.lean`), we instead cover the
  compact circle $\mathbb{T}$ by finitely many balls $B(y_i, \eta_i)$ ($\eta_i \in (0, r/2)$)
  with $T(B(y_i, \eta_i)) \subseteq B(T y_i, r/2)$ so that $B(y_i, \eta_i) \subseteq B(y, 1, r)$
  for every $y \in B(y_i, \eta_i)$, directly proving $\mu(B(y_i, \eta_i)) > 0$ via topological
  exactness and the finite cylinder partition.
