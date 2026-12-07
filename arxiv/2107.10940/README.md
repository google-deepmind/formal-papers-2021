# Epidemic Conditions with Temporary Link Deactivation on a Network SIR Disease Model (`arXiv:2107.10940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, ordinary differential equations, network Markov transition kernels, and analytical epidemic threshold derivations in Hannah Scanlon and John Gemmer, *Epidemic Conditions with Temporary Link Deactivation on a Network SIR Disease Model* (`arXiv:2107.10940v1`, 2021-07-22).

## Formalization Notes

All citations below refer to compiled text in `main.tex` (`arXiv:2107.10940v1`, 2021-07-22). Four mathematical statement discrepancies were identified during formalization; each is accompanied by a compiling Lean 4 counterexample on the paper's intended parameter/graph domain and a sharp amended theorem.

### 1. Positivity Characterization of $p_2^*$ (`main.tex:457`, Section 3.3)

- **Compiled statement**: Following Equation (19) (`main.tex:455`, $p_2^* = p_1^* - \gamma(1 - 1/R_0)$), `main.tex:457` states: *"Note, necessary and sufficient conditions for $p_2^*$ to be a positive number are that $p_1^* > 0$, which implies that $R_0 > 1$, and $\gamma < p_1^* R_0 / (R_0 - 1)$."*
- **Note**: While the stated conditions are unconditionally sufficient for $p_2^* > 0$ when $\beta, \gamma, \langle k \rangle > 0$, the necessity of $p_1^* > 0$ requires $R_0 > 1$. When $0 < R_0 < 1$, the term $-\gamma(1 - 1/R_0) = \gamma(1/R_0 - 1)$ is positive and grows as $O(\beta^{-1})$ as $\beta \to 0^+$, whereas $p_1^* = \beta(\langle k \rangle / 2 - 3/2) - \gamma \to -\gamma$, so $p_2^* > 0$ holds with $p_1^* < 0$ for sufficiently small $\beta > 0$.
- **Counterexample**: `Papers.arxiv_2107_10940.counterexample_critDeactRate2_pos_with_critDeactRate1_neg` ([`SeverityAnalysis.lean`](Papers/arxiv_2107_10940/SeverityAnalysis.lean)) evaluates Table 1's benchmark parameter family ($\langle k \rangle = 12$, $\gamma = 1/5$, $r = 9/10$) at $\beta = 1/200 \in (0, 1]$ and $p = 0 \in [0, 5/2]$, yielding $R_0 = 3/10 < 1$ and $p_1^* = -71/400 < 0$, while $p_2^* = 347/1200 > 0$.
- **Amended statements**: `Papers.arxiv_2107_10940.critDeactRate2_pos_of_critDeactRate1_pos` proves unconditional sufficiency for all $\beta, \gamma, \langle k \rangle > 0$, and `Papers.arxiv_2107_10940.critDeactRate2_pos_iff_of_one_lt_R0` proves the exact equivalence $0 < p_2^* \iff 0 < p_1^* \land \gamma < p_1^* R_0 / (R_0 - 1)$ under the epidemic condition $1 < R_0$ ([`SeverityAnalysis.lean`](Papers/arxiv_2107_10940/SeverityAnalysis.lean)).

### 2. Initial Concavity Signs in Regions I–IV (`main.tex:462`, Section 3.3)

- **Compiled statement**: Partitioning the $(\beta, p)$ parameter plane using $\beta^*$ ($R_0 = 1$), $p_1^*$, and $p_2^*$ (Figure 7), `main.tex:462` states:
  - Region I ($R_0 < 1$): $\dot{I}(0) < 0$, $\ddot{S}(0) < 0$, and $\ddot{I}(0) < 0$.
  - Region II ($R_0 > 1$, $p > p_1^*$): $\dot{I}(0) > 0$, $\ddot{S}(0) < 0$, and $\ddot{I}(0) < 0$.
  - Region III ($R_0 > 1$, $p_2^* < p < p_1^*$): $\dot{I}(0) > 0$, $\ddot{S}(0) > 0$, and $\ddot{I}(0) < 0$.
  - Region IV ($R_0 > 1$, $p < p_2^*$): $\dot{I}(0) > 0$, $\ddot{S}(0) > 0$, and $\ddot{I}(0) > 0$.
- **Note**:
  1. Differentiating the node equations $\dot{S} = -\beta [SI]$ and $\dot{I} = \beta [SI] - \gamma I$ (Equation (10), `main.tex:307–308`) along any solution yields the exact identity $\ddot{S}(t) + \ddot{I}(t) = -\gamma \dot{I}(t)$. Consequently, when $\gamma > 0$ and $\dot{I}(0) > 0$, $\ddot{S}(0)$ and $\ddot{I}(0)$ cannot both be positive, making the printed Region IV sign triple impossible.
  2. Consistent with the Introduction (`main.tex:156`, *"if $p > p_1^*$ then $\lim_{I(0) \to 0} I(0)^{-1} \ddot{S}(0) > 0$"*) and `main.tex:445` ($\ddot{S} = -\beta \dot{[SI]}$), $\lim_{I_0 \to 0} I_0^{-1} \ddot{S}(0) = \beta \langle k \rangle (p - p_1^*)$. In `main.tex:462`, the sign reported for $\ddot{S}(0)$ across all four regions is the sign of $\dot{[SI]}(0) = -\beta^{-1} \ddot{S}(0)$, reversing $\ddot{S}(0)$ throughout (and similarly swapping the prose labels *"accelerating"* and *"decelerating"* for $I$ and $S$ in Region III).
  3. In Region I ($R_0 < 1$, $p \ge 0$), $p_1^* < 0 \le p$ implies $\lim_{I_0 \to 0} I_0^{-1} \ddot{S}(0) > 0$, and whenever $0 \le p < p_2^*$ (as in Item 1 above), $\lim_{I_0 \to 0} I_0^{-1} \ddot{I}(0) = \beta \langle k \rangle (p_2^* - p) > 0$ as well.
- **Counterexamples**:
  - `Papers.arxiv_2107_10940.not_pos_secondDeriv_S_and_I` ([`ODEDynamics.lean`](Papers/arxiv_2107_10940/ODEDynamics.lean)) proves from `secondDeriv_S_add_secondDeriv_I_eq` that no trajectory of the 14-ODE system with $\gamma > 0$ can satisfy $\dot{I}(t) > 0$, $\ddot{S}(t) > 0$, and $\ddot{I}(t) > 0$ simultaneously.
  - `Papers.arxiv_2107_10940.regionI_printed_signs_counterexample` ([`SeverityAnalysis.lean`](Papers/arxiv_2107_10940/SeverityAnalysis.lean)) exhibits an actual maximal 14-ODE trajectory at Table 1's parameters ($N = 100$, $\langle k \rangle = 12$, $\gamma = 1/5$, $r = 9/10$, $\beta = 1/200$, $p = 0$, $I_0 = 1/1000$) satisfying $R_0 = 3/10 < 1$ and $\dot{I}(0) < 0$, while $\ddot{S}(0) > 0$ and $\ddot{I}(0) > 0$.
- **Amended statements**: `Papers.arxiv_2107_10940.regionI_small_I0_signs_of_gt_p2`, `Papers.arxiv_2107_10940.regionI_small_I0_signs_of_lt_p2`, `Papers.arxiv_2107_10940.regionII_small_I0_signs`, `Papers.arxiv_2107_10940.regionIII_small_I0_signs`, and `Papers.arxiv_2107_10940.regionIV_small_I0_signs` ([`SeverityAnalysis.lean`](Papers/arxiv_2107_10940/SeverityAnalysis.lean)) prove the exact small-$I_0$ signs of $(\dot{I}(0), \dot{[SI]}(0), \ddot{S}(0), \ddot{I}(0))$ along all 14-ODE trajectories across all four regions, with Table 1 inhabitation witnesses `tableOne_regionI_gt_p2_witness` through `tableOne_regionIV_witness`.

### 3. Initial Concavity $\ddot{I}(0)$ at $R_0 = 1$ in the Classic SIR Model (`main.tex:487`, Section 4)

- **Compiled statement**: Comparing the adaptive 14-ODE model against Equation (1) (`main.tex:49–55`), `main.tex:487` states: *"This is in contrast with the standard $SIR$ model in which $R_0 = 1$ is the condition in which both $\dot{I}(0)$ and $\ddot{I}(0)$ changes sign."*
- **Note**: For the classic SIR system $\dot{S} = -\beta S I$, $\dot{I} = \beta S I - \gamma I$, $\dot{R} = \gamma I$ initialized at $(S(0), I(0), R(0)) = (1 - I_0, I_0, 0)$, differentiating $\dot{I}$ gives $\ddot{I}(0) = I_0(-\beta^2(1 - I_0)I_0 + (\beta(1 - I_0) - \gamma)^2)$, so $\lim_{I_0 \to 0} I_0^{-1} \ddot{I}(0) = (\beta - \gamma)^2 = \gamma^2(R_0 - 1)^2 \ge 0$. This normalized initial acceleration vanishes at $R_0 = 1$ and is strictly positive on both sides $R_0 < 1$ and $R_0 > 1$, rather than changing sign across $R_0 = 1$ (whereas $\lim_{I_0 \to 0} I_0^{-1} \dot{I}(0) = \beta - \gamma$ and $\lim_{I_0 \to 0} I_0^{-1} \ddot{S}(0) = -\beta(\beta - \gamma)$ both change sign at $R_0 = 1$).
- **Counterexample**: `Papers.arxiv_2107_10940.classicSIR_counterexample_secondDerivI_pos_of_R0_lt_one` ([`ClassicModels.lean`](Papers/arxiv_2107_10940/ClassicModels.lean)) constructs an actual classic SIR solution at $\beta = 1/10$, $\gamma = 1/5$, $I_0 = 1/100$ ($R_0 = 1/2 < 1$) satisfying $\dot{I}(0) < 0$ and $\ddot{I}(0) > 0$.
- **Amended statements**: `Papers.arxiv_2107_10940.tendsto_classicSIR_initDerivI_div`, `Papers.arxiv_2107_10940.tendsto_classicSIR_initSecondDerivS_div`, `Papers.arxiv_2107_10940.tendsto_classicSIR_initSecondDerivI_div`, `Papers.arxiv_2107_10940.classicSIR_initSecondDerivI_limit_nonneg`, and `Papers.arxiv_2107_10940.classicSIR_initSecondDerivI_limit_pos_iff` ([`ClassicModels.lean`](Papers/arxiv_2107_10940/ClassicModels.lean)).

### 4. Excess-Degree Inequality in the Friendship Paradox Discussion (`main.tex:489`, Section 4)

- **Compiled statement**: Discussing the moment closure assumption $\langle k \rangle_{\mathrm{ex}} = \langle k \rangle - 1$, `main.tex:489` states: *"However, the random variables $k$ and $k_{\mathrm{ex}}$ have different distributions and the relationship between their averages is an inequality called the 'friendship paradox' where $\langle k \rangle_{\mathrm{ex}} \geq \langle k \rangle + 1$ [9]."*
- **Note**: For a finite undirected simple graph with positive average degree $\langle k \rangle = \mathbb{E}[k] > 0$, the mean neighbor degree is $\frac{\mathbb{E}[k^2]}{\mathbb{E}[k]} = \langle k \rangle + \frac{\mathrm{Var}(k)}{\langle k \rangle} \ge \langle k \rangle$, so the mean excess degree (excluding the traversed edge) satisfies $\langle k \rangle_{\mathrm{ex}} = \frac{\mathbb{E}[k(k - 1)]}{\mathbb{E}[k]} = \langle k \rangle - 1 + \frac{\mathrm{Var}(k)}{\langle k \rangle} \ge \langle k \rangle - 1$, with equality on every regular graph. Writing $+ 1$ in place of $- 1$ reverses the sign of the unit shift and fails on every nonempty regular graph of positive degree (including the $12$-regular $100$-vertex ring lattice from Section 2.1 / Table 1).
- **Counterexample**: `Papers.arxiv_2107_10940.ringLattice_100_12_counterexample_excessDegree` (specializing `Papers.arxiv_2107_10940.meanExcessDegree_lt_averageDegree_add_one_of_isRegularOfDegree` in [`NetworkModel.lean`](Papers/arxiv_2107_10940/NetworkModel.lean)) proves on `SimpleGraph.regularCirculantGraph 100 12` that $\langle k \rangle = 12$ and $\langle k \rangle_{\mathrm{ex}} = 11 < 13 = \langle k \rangle + 1$.
- **Amended statements**: `Papers.arxiv_2107_10940.meanNeighborDegree_eq_averageDegree_add_var_div`, `Papers.arxiv_2107_10940.meanExcessDegree_eq_averageDegree_sub_one_add_var_div`, `Papers.arxiv_2107_10940.averageDegree_le_meanNeighborDegree`, `Papers.arxiv_2107_10940.averageDegree_sub_one_le_meanExcessDegree`, and `Papers.arxiv_2107_10940.meanExcessDegree_eq_averageDegree_sub_one_iff` ([`NetworkModel.lean`](Papers/arxiv_2107_10940/NetworkModel.lean)).

### Minor Typographical Notes (No Statement Impact)

- `main.tex:156`: writes $p > p_1$ without the asterisk for $p_1^*$.
- `main.tex:187`: writes $D_{j, 1}^{k + 1}$ for $D_{j, i}^{k + 1}$ (explicitly stated to be symmetric for all $i, j$ on `main.tex:196`).
- `main.tex:451`: omits the factor $\frac{1}{I_0}$ on the right-hand side of $\lim_{I_0 \to 0} \frac{1}{I_0} [\ddot{I}](0) = \lim_{I_0 \to 0} (\beta [\dot{SI}](0) - \gamma \dot{I}(0))$, while keeping the factor in the subsequent evaluation (`main.tex:453–455`).
- `main.tex:502`: omits the division symbol before $(\langle k \rangle [B])^2$ in inline prose immediately preceding the displayed fraction in `main.tex:504`.

## Source & Attribution

- **Title**: *Epidemic Conditions with Temporary Link Deactivation on a Network SIR Disease Model*
- **Authors**: Hannah Scanlon and John Gemmer (Department of Mathematics and Statistics, Wake Forest University)
- **Copyright**: Copyright © 2021 Hannah Scanlon and John Gemmer, retained under the license below.
- **Source**: [https://arxiv.org/abs/2107.10940](https://arxiv.org/abs/2107.10940) (`arXiv:2107.10940v1`, 2021-07-22; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2107_10940.lean` and `Papers/arxiv_2107_10940/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint by translating its mathematical models, analytical threshold derivations, and structural properties into machine-checked Lean 4 definitions and theorems. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every analytical definition, discrete-time stochastic network transition rule, compartment ordinary differential equation system, conservation law, small-$I_0$ initial-derivative limit, critical deactivation threshold ($R_0$, $\beta^*$, $p_1^*$, $p_2^*$), positivity characterization, and four-region parameter partition in the paper is formalized in `namespace Papers.arxiv_2107_10940`. Empirical Monte Carlo sample-path simulations and numerical `ode45` contour plots (Sections 2.2, 3.1, 3.2, and Figure 7 in Section 3.3) are not re-executed numerically in Lean; their exact mathematical objects — the discrete-time node/edge transition probabilities (`nodeTransPMF`, `edgeDeactProb`, `edgeReactProb`), the relative $L^2$ error functionals $E$ and $F$ (`relL2Error`), the $12$-regular $100$-vertex initial ring lattice (`SimpleGraph.regularCirculantGraph 100 12`), the small-$S$ cutoff vector field (`cutoffVectorField`), and the analytical boundary curves ($\beta^*$, $p_1^*$, $p_2^*$) — are formalized directly.
- **Formalization notes**: Four statement discrepancies in `arXiv:2107.10940v1` (lines 457, 462, 487, and 489) are documented in `## Formalization Notes` alongside compiling counterexamples on the paper's intended parameter/graph domains and sharp amended statements.

## Module Structure

- Umbrella module: [`Papers/arxiv_2107_10940.lean`](Papers/arxiv_2107_10940/) (`Papers.arxiv_2107_10940`)
- Upstream `PaperLib` modules reused:
  - `PaperLib.Analysis.ODE.AutonomousFlow` (`ODE.exists_maximalSolutionOn_open`, `ODE.eqOn_Ici_of_contDiffOn_open`)
  - `PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree` (`SimpleGraph.averageDegree`)
  - `PaperLib.Combinatorics.SimpleGraph.DegreeSequence` (`SimpleGraph.regularCirculantGraph`, `SimpleGraph.isRegularOfDegree_regularCirculantGraph`)

| Module | Source sections (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2107_10940/Defs.lean) | Sections 1.2–1.3, 2.2–2.3, 3.3 | `momentClosure`, `Params`, `tableOneParams`, `Compartment`, `State`, `totalNodes`, `totalEdges`, `posS`, `unclosedVectorField`, `vectorField`, `cutoffVectorField`, `simInitState`, `initState`, `basicReproNumber`, `criticalBeta`, `critDeactRate1`, `critDeactRate2` |
| [`ClassicModels.lean`](Papers/arxiv_2107_10940/ClassicModels.lean) | Sections 1.1–1.2, Section 4 (line 487), Appendix | `appendix_momentClosure_derivation`, `classicSIRField`, `classicR0`, `classicSIR_total_eq_const`, `tendsto_classicSIR_initDerivI_div`, `tendsto_classicSIR_initSecondDerivS_div`, `tendsto_classicSIR_initSecondDerivI_div`, `classicSIR_counterexample_secondDerivI_pos_of_R0_lt_one`, `classicSISField`, `pairwiseSISUnclosedField`, `pairwiseSISClosedField`, `pairwiseSIS_wellMixed_reduces_to_classicSIS` |
| [`NetworkModel.lean`](Papers/arxiv_2107_10940/NetworkModel.lean) | Sections 2.1–2.2, Section 4 (line 489) | `card_edgeFinset_eq_averageDegree_mul_card_div_two`, `averageDegree_ringLattice_100_12`, `card_edgeFinset_ringLattice_100_12`, `degreeVariance`, `meanNeighborDegree`, `meanExcessDegree`, `averageDegree_sub_one_le_meanExcessDegree`, `ringLattice_100_12_counterexample_excessDegree`, `NodeState`, `activeInfectedNeighbors_eq_card`, `nodeTransPMF`, `edgeDeactProb`, `edgeReactProb`, `rr_undirected_reactivation_prob`, `relL2Error_eq_sqrt_sum` |
| [`ODEDynamics.lean`](Papers/arxiv_2107_10940/ODEDynamics.lean) | Section 2.3, Section 3.3 (lines 445, 451, 460) | `totalNodes_eq_const_along_vectorField`, `totalEdges_eq_const_along_vectorField`, `contDiffOn_vectorField_posS`, `exists_maximalSolution_posS`, `exists_maximalSolution_simInitState`, `exists_maximalSolution_initState`, `deriv_deriv_S_of_solution`, `deriv_deriv_I_of_solution`, `secondDeriv_S_add_secondDeriv_I_eq`, `not_pos_secondDeriv_S_and_I`, `IsDiseaseFreeEquilibrium`, `deactivatedEdges_eq_zero_of_p_eq_zero`, `ending_R_eq_cumulative_infections` |
| [`SeverityAnalysis.lean`](Papers/arxiv_2107_10940/SeverityAnalysis.lean) | Section 1.3, Section 3.3 (lines 408–463) | `init_deriv_SI_div_eq`, `tendsto_initDerivI_div`, `tendsto_initDerivSI_div`, `tendsto_initSecondDerivS_div`, `tendsto_initSecondDerivI_div`, `critDeactRate1_eq_in_terms_of_R0`, `critDeactRate2_eq_in_terms_of_R0`, `critDeactRate1_pos_iff`, `critDeactRate2_pos_of_critDeactRate1_pos`, `critDeactRate2_pos_iff_of_one_lt_R0`, `counterexample_critDeactRate2_pos_with_critDeactRate1_neg`, `InRegionI`–`InRegionIV`, `region_partition_of_ne_boundaries`, `regionI_small_I0_signs_of_gt_p2`, `regionI_small_I0_signs_of_lt_p2`, `regionII_small_I0_signs`, `regionIII_small_I0_signs`, `regionIV_small_I0_signs`, `regionI_printed_signs_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2107_10940
```
