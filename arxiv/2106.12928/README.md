# Exploration-Exploitation in Multi-Agent Competition: Convergence with Bounded Rationality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.12928v1` (*Exploration-Exploitation in Multi-Agent
Competition: Convergence with Bounded Rationality*) by Stefanos Leonardos, Georgios Piliouras, and
Kelly Spendlove, proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record verified mathematical discrepancies in `arXiv:2106.12928v1` (Stefanos
Leonardos, Georgios Piliouras, and Kelly Spendlove, *Exploration-Exploitation in Multi-Agent
Competition: Convergence with Bounded Rationality*). Formal counterexamples to the literal printed
statements are compiled in `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean`.

1. **Proposition C.1 (`appendix_v2.tex`, line 428; `arXiv:2106.12928v1`)**:
   - **Printed claim**: Assumes `$a_2 > 2 a_1$` together with the interior Nash condition
     (Appendix C.3) and concludes that for `$T_y > T_y^{\text{crit}} = (b_2 - b_1) (\ln(a_2 / a_1 - 1))^{-1}$`,
     the boundary resting point is `$(1, (1 + \exp((b_2 - b_1)/T_y))^{-1})$`.
   - **Note**: Under the interior Nash condition, `$a_1 < 0$` (and `$a_2 < a_1 < 0$`), so multiplying
     the ratio inequality `$a_2 / a_1 > 2$` (`appendix_v2.tex:423`) by `$a_1 < 0$` reverses the
     inequality to **`$a_2 < 2 a_1$`** (`a2Param A < 2 * a1Param A`). When literal `$2 a_1 < a_2$`
     holds (while the interior Nash condition holds), `$\ln(a_2 / a_1 - 1) < 0$` so
     `critTempUpper A B < 0`, and for `$T_y > 0$` the equilibrium coordinate `$x$` decreases toward
     `$0$` instead of `$1$`.
   - **Counterexample**: `counterexample_prop_2by2_literal_inequality` in
     `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean` gives `$A = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$`,
     `$B = \begin{pmatrix} 2 & 1 \\ 5 & 0 \end{pmatrix}$`,
     which satisfies `HasInteriorNash2x2 A B` and `2 * a1Param A < a2Param A`, has
     `critTempUpper A B < 0`, and converges at `$T_y = 1/2 > \mathrm{critTempUpper}\,A\,B$` to an
     interior resting point rather than `$(1, \dots)$`.
   - **Formalization**: Formalized in `Papers/arxiv_2106_12928/TwoByTwoEdgeCase.lean` across all three
     regimes: `$a_2 < 2 a_1$` (`tendsto_interiorRest_of_lt_critTempUpper`,
     `tendsto_upperBoundary_of_critTempUpper_lt`), `$a_2 = 2 a_1$`
     (`tendsto_interiorRest_of_a2_eq_two_a1`), and `$2 a_1 < a_2$`
     (`tendsto_interiorRest_of_lt_critTempLower`, `tendsto_lowerBoundary_of_critTempLower_lt`).

2. **Asymmetric Matching Pennies payoff matrix `$\mathbf{B}$` (`experiments.tex`, line 9; `arXiv:2106.12928v1`)**:
   - **Printed claim**: Defines
     `$\mathbf{A} = \begin{pmatrix} 2 & -2 \\ 0 & 2 \end{pmatrix}$`,
     `$\mathbf{B} = \begin{pmatrix} 4 & 0 \\ -4 & -4 \end{pmatrix}$`,
     and states that `$\mathbf{A} + 0.5\,\mathbf{B}^\top = 0$` with unique Nash equilibrium
     `((1/3, 2/3), (2/3, 1/3))`.
   - **Note**: With `ampsBPrinted`, the `$(0, 0)$` entry of `$\mathbf{A} + 0.5\,\mathbf{B}^\top$`
     is `$2 + 2 = 4 \neq 0$`; `twoByTwoGame ampsA ampsBPrinted` is not weighted zero-sum for any
     positive weights, and `binProfile (1/3) (2/3)` is not a Nash equilibrium.
   - **Counterexample**: `counterexample_amps_printed_matrices` in
     `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean`.
   - **Formalization**: Reversing the signs in column 0 to
     `ampsBCorrected = ![![-4, 0], ![4, -4]]` gives `ampsA + (1/2) • ampsBCorrectedᵀ = 0`, unique
     Nash `binProfile (1/3) (2/3)`, and matches the `$T_x = 0, T_y = 10$` limit `(0, (1 + exp(-2/5))⁻¹)`
     in Figure 2 (`ampsCorrected_properties`).

3. **Proposition A.1 time-rescaling in statement (`appendix_v2.tex`, lines 40–49; `arXiv:2106.12928v1`)**:
   - **Printed claim**: States that under Boltzmann selection Eq. (20) and Q-updates
     `$\dot Q_i(t) = \alpha[r_i(t) - Q_i(t)]$`, the probabilities `$x_i(t)$` satisfy the unrescaled
     ODE Eq. (21) without an `$\alpha / T$` factor or explicit time-rescaling
     (whereas the proof at `appendix_v2.tex:72-76` derives the factor `$\alpha / T$` and rescales
     `$t \mapsto (\alpha / T) t$`).
   - **Note**: For `$\alpha \neq T$` (e.g., `$\alpha = 1/2$`, `$T = 1$`), the literal
     time-derivative `$\dot x_i(t)$` carries the prefactor `$\alpha / T$` and differs from the RHS
     of Eq. (21).
   - **Counterexample**: `counterexample_prop_main_unrescaled` in
     `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean` verifies the derivative discrepancy at
     every strictly positive time `$t > 0$` (matching Eq. (20)'s `$t > 0$` domain).
   - **Formalization**: Formalized in `Papers/arxiv_2106_12928/QLearningDerivation.lean` both in unrescaled
     form (`hasDerivAt_boltzmann_qlearning_unrescaled`, explicitly carrying `α / T`) and with the
     explicit time-rescaling `$s \mapsto (T / \alpha) s$` (`hasDerivAt_boltzmann_qlearning_rescaled`).

4. **Algorithm 1 line 12 parenthesization (`appendix_v2.tex`, line 474; `arXiv:2106.12928v1`)**:
   - **Printed expression**: Writes `$z(k) \gets \exp(z(k)/(z(k)+1))$` inside Algorithm 1 line 12,
     whereas the prose on `appendix_v2.tex:452` writes `$\exp(z(k))/(\exp(z(k))+1)$`.
   - **Note**: For `$z > 0$` (e.g., `$z = 1$`), `$\exp(z/(z+1)) > 1$`, leaving `$(0, 1)$` and
     rendering `$\ln((1 - q(k))/(1 - z(k)))$` in line 18 undefined on `$\mathbb{R}$`.
   - **Counterexample**: `counterexample_alg_visual_parentheses` in
     `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean`.
   - **Formalization**: Formalized with Mathlib's `Real.sigmoid z = (1 + Real.exp (-z))⁻¹ = Real.exp z / (Real.exp z + 1)`
     in `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean` (`convexOn_logitSlicePotential`).

## Source & Attribution

- **Title**: *Exploration-Exploitation in Multi-Agent Competition: Convergence with Bounded Rationality*
- **Author(s)**: Stefanos Leonardos, Georgios Piliouras, Kelly Spendlove
- **Copyright**: Copyright © 2021 Stefanos Leonardos, Georgios Piliouras, Kelly Spendlove (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12928 (`arXiv:2106.12928v1`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `PaperLib/Optimization/GameTheory/PolymatrixGame.lean`: Reusable paper-independent
  polymatrix game structure (`GameTheory.PolymatrixGame`), pairwise constant-sum transformation,
  and Cai–Candogan–Daskalakis–Papadimitriou (`Cai16`) decomposition on `SimpleGraph`.
- `Papers/arxiv_2106_12928.lean`: Top-level public export module (`Papers.arxiv_2106_12928`).
- `Papers/arxiv_2106_12928/Defs.lean`: Simplex interior spaces and `TauCeti.stdSimplexBoundary`
  bridge, `IsWeightedZeroSum`, weighted payoff-equivalence and Property 2 (Appendix B),
  Boltzmann choice distribution (`ProbabilityTheory.gibbsWeight`), Q-learning ODE `qLearningField`,
  `IsQRE`, KL divergences (Definition 1, Eqs. 12–13), symmetrized KL identity (Property 1), discrete
  Pinsker inequality, and Lemma 4.3 (Eq. 16).
- `Papers/arxiv_2106_12928/QLearningDerivation.lean`: Exponential discounting updates and EWA
  equivalence (Proposition 3.1, Eq. 8), temperature limit behavior (Remark 1), and
  continuous/discrete-time Boltzmann Q-learning derivations (Proposition A.1, Eqs. 20–21,
  including time-rescaled continuous derivation and discrete softmax derivation).
- `Papers/arxiv_2106_12928/Convergence.lean`: Existence and fixed-point characterization of QRE via
  Brouwer's fixed-point theorem (Theorem 3.2, Eqs. 9–11), global forward invariance of
  the product simplex interior and `TauCeti.stdSimplexBoundary`, unique global ODE trajectories on
  the interior, KL time-derivative identity (Lemma 4.2, Eq. 24), and exponential
  convergence to the unique QRE in weighted KL, $L^1$, and individual KL divergence (Theorem 4.1,
  Eq. 14).
- `Papers/arxiv_2106_12928/TwoByTwoEdgeCase.lean`: Planar $2 \times 2$ one-player exploration
  edge case (`T_x = 0`, `T_y ≥ 0`) with an interior Nash equilibrium (Appendix C.3): Hamiltonian
  cycling at `T_y = 0`, critical threshold classification and global trajectory convergence across
  `a_2 < 2 a_1`, `a_2 = 2 a_1`, and `2 a_1 < a_2` (Proposition C.1 and Remark 2).
- `Papers/arxiv_2106_12928/NetworkExamplesAndErrata.lean`: $(n+2)$-player match-mismatch network
  zero-sum polymatrix game (Section 5, Eq. 17: continuum of mixed Nash equilibria and distinct payoffs
  for odd $n$), Rock-Paper-Scissors (Appendix C.2), Asymmetric Matching Pennies (Section 5),
  Algorithm 1 logit-plane slice KL potential convexity, and compiling counterexamples
  for the four formalization notes documented in `## Formalization Notes`.

## Verification Scope

- Every mathematical definition, lemma, proposition, property, theorem, remark, and algorithm in
  the compiled source (`arxiv_version.tex`, `introduction.tex`, `polymatrix.tex`,
  `experiments.tex`, `appendix_v2.tex` of `arXiv:2106.12928v1`) is formalized inside
  `namespace Papers.arxiv_2106_12928` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
  carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical plot visualizations (the figures in Section 5 and Appendix C) are outside
  theorem statements; the underlying analytical structures (AMPs, RPS, match-mismatch ZSPG, and
  Algorithm 1 logit-slice convexity) are formally proved.
- Four minor formalization notes in `arXiv:2106.12928v1` (sign condition in Proposition C.1, matrix
  `B` sign reversal in AMPs, missing `(α / T)` time-rescaling in Proposition A.1's statement, and
  parenthesization in Algorithm 1 line 12) are recorded with formal counterexamples and repairs in
  `## Formalization Notes`.
