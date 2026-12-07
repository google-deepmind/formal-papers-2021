# Parameter Concentration in Quantum Approximate Optimization (`arXiv:2103.11976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in V. Akshay, D. Rabinovich, E. Campos, and
J. Biamonte, *Parameter Concentration in Quantum Approximate Optimization* (`arXiv:2103.11976v1`,
March 2021; published as Phys. Rev. A **104**, L010401, 2021, DOI:
`10.1103/PhysRevA.104.L010401`).

All formalized definitions and theorems live in `namespace Papers.arxiv_2103_11976`, build on
canonical `Cslib`, `CslibFrontier`, and `Mathlib` quantum and analytic carriers, and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Parameter Concentration in Quantum Approximate Optimization*
- **Author(s)**: V. Akshay, D. Rabinovich, E. Campos, J. Biamonte
- **Copyright**: Copyright © 2021 V. Akshay, D. Rabinovich, E. Campos, J. Biamonte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11976v1 (`arXiv:2103.11976v1`, March 2021); DOI: https://doi.org/10.1103/PhysRevA.104.L010401
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers

- **Quantum state space & basis**: `Cslib.Quantum.Qubits` (`CslibFrontier.Computability.Circuit.Quantum.Basic`), `Cslib.Quantum.ket` (`CslibFrontier.Foundations.Quantum.Measurement`), and `Cslib.Quantum.pauliX` (`CslibFrontier.Foundations.Quantum.Pauli`).
- **Matrix exponentials**: `NormedSpace.exp`, `Matrix.exp_diagonal`, `Matrix.exp_conj` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`).
- **Asymptotics & calculus**: `Asymptotics.IsBigO`, `HasDerivAt`, `Real.summable_nat_rpow_inv`, `cauchySeq_of_summable_dist`.

## Module Structure & Main Results

| Source section / equation (`main.tex`) | Module | Lean declaration(s) (`Papers.arxiv_2103_11976.*`) |
| :--- | :--- | :--- |
| Sec. 2, Def. 1 (`main.tex:84-89`) | `Defs.lean` | `QAOAParams`, `QAOAParams.InDomain`, `QAOAParams.sqDist`, `ParameterConcentratesWith`, `ParameterConcentrates`, `ParameterConcentratesWith.exists_isBigO_seq` |
| Sec. 3, eq. (1) (`main.tex:100-105`) | `Defs.lean` | `plusState`, `sitePauliX`, `mixerHamiltonian`, `targetProj`, `problemHamiltonian`, `mixerUnitary`, `phaseUnitary`, `phaseUnitary_eq`, `mixerUnitary_apply`, `qaoaState`, `qaoaAmplitude`, `qaoaOverlap`, `qaoaEnergy` |
| Sec. 3, eq. (2) (`main.tex:107-111`) | `Defs.lean`, `GeneralDepth.lean` | `qaoaEnergy_eq_one_sub_overlap`, `IsOptimalParams`, `optimalParamSet`, `isOptimalParams_iff_max_overlap`, `optimalParamSet_nonempty`, `sInf_qaoaEnergy_eq_one_sub_sSup_qaoaOverlap` |
| Sec. 3–4, general-$p$ structure | `GeneralDepth.lean` | `scaledAmplitude`, `qaoaAmplitude_eq_scaledAmplitude`, `qaoaOverlap_target_indep`, `qaoaAmplitude_succ`, `qaoaOverlap_reflect`, `norm_scaledAmplitude_le`, `tendsto_scaledAmplitude_leadingAnsatz` |
| Sec. 4.1, eqs. (4), (5) (`main.tex:125-137`) | `DepthOne.lean` | `g1`, `F1`, `qaoaAmplitude_ofOne`, `qaoaOverlap_ofOne`, `F1_reflect` |
| Sec. 4.1, eqs. (6), (7), (8) & $\gamma = \pi - 2\beta$ (`main.tex:139-154`) | `DepthOne.lean` | `hasDerivAt_F1_gamma`, `hasDerivAt_F1_beta`, `dF1_gamma_eq_zero_of_isOptimal`, `dF1_beta_eq_zero_of_isOptimal`, `beta_eq_and_gamma_of_isOptimal_one`, `beta_eq_of_isOptimal_one`, `tan_gamma_eq_of_isOptimal_one`, `tan_half_gamma_eq_of_isOptimal_one` |
| Sec. 4.1, eqs. (9), (10), small-$n$ curve & eq. (11) (`main.tex:155-179`) | `DepthOne.lean` | `asymptotics_one_primary`, `betaApproxOne`, `gammaApproxOne`, `sqDist_approxOne`, `parameterConcentratesWith_one`, `parameterConcentrates_one` |
| Sec. 4.2, eq. (13) (`main.tex:188-191`) | `DepthTwoPrelim.lean` | `g2`, `F2`, `qaoaAmplitude_ofTwo`, `qaoaOverlap_ofTwo`, `F2_reflect` |
| Sec. 4.2, eq. (14) (`main.tex:192-196`) | `DepthTwoLoc.lean` | `localize_two_primary` |
| Sec. 4.2, eqs. (15)–(18) (`main.tex:198-211`) | `DepthTwoRefinement.lean` | `asymptotics_two_primary` |
| Sec. 4.2, eq. (20) (`main.tex:224-228`) | `DepthTwo.lean` | `parameterConcentratesWith_two`, `parameterConcentrates_two` |
| Sec. 5, convergence for $l > 2$ vs. $l \le 2$ (`main.tex:287-290`) & exact witnesses | `Discussion.lean` | `exists_limit_of_sqDist_le`, `exists_convergent_seq_of_parameterConcentratesWith`, `exists_convergent_optimal_one`, `exists_convergent_optimal_two`, `exists_nonconvergent_of_le_two`, `isOptimalParams_one_n1`, `denominators_vanish_one_n1`, `isOptimalParams_one_n2` |

## Formalization Notes

- **Scope of analytical vs. empirical content**: Sections 2, 3, 4.1 ($p = 1$), 4.2 ($p = 2$), and
  5 (convergence threshold $l > 2$ vs. non-convergence for $0 < l \le 2$) are formalized in full.
  Section 4.3 (`Parameter concentration for p ≥ 3`, `main.tex:242-275`, Figures 3–4, Table I) and
  the region-specific fitting ansatz eq. (19) (`main.tex:217-222`) report numerical
  optimizations and empirical fits rather than analytical theorems, and are accordingly outside the
  analytical theorem scope.
- **Tangent stationarity forms at $n = 1$**: In Section 4.1 (`main.tex:141-146`,
  `arXiv:2103.11976v1`), the tangent forms eqs. (6) and (7) divide by $\cos\gamma$,
  $\cos(n\beta) - \cos^n\beta$, and $2\cos^n\beta\sin\beta - \sin((n+1)\beta)$. At $n = 1$, the
  global maximizer $(\pi/2, \pi/4)$ makes all three denominators vanish simultaneously (witnessed
  under standard Lean axioms by `isOptimalParams_one_n1` and `denominators_vanish_one_n1`). The
  cleared-denominator stationarity equations, eq. (8), and the exact relation
  $\gamma = \pi - 2\beta$ (primary branch) / $\gamma = 3\pi - 2\beta$ (symmetric branch) are proved
  for all $n \ge 1$ (`beta_eq_and_gamma_of_isOptimal_one`), while the tangent forms eqs. (6)
  and (7) are proved with explicit non-vanishing denominators for all $n \ge 2$
  (`tan_gamma_eq_of_isOptimal_one`, `tan_half_gamma_eq_of_isOptimal_one`, witnessed at $n = 2$ by
  `isOptimalParams_one_n2`).
