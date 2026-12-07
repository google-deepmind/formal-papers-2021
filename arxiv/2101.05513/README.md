# Lean 4 Formalization of `arXiv:2101.05513`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper:** *Local classical MAX-CUT algorithm outperforms $p=2$ QAOA on high-girth regular graphs*
**Author:** Kunal Marwaha
**Source:** [`arXiv:2101.05513`](https://arxiv.org/abs/2101.05513), DOI [`10.22331/q-2021-04-20-437`](https://doi.org/10.22331/q-2021-04-20-437) (*Quantum* 5, 437, 2021)

## Source & Attribution

- **Title**: *Local classical MAX-CUT algorithm outperforms $p=2$ QAOA on high-girth regular graphs*
- **Author(s)**: Kunal Marwaha
- **Copyright**: Copyright © 2021 Kunal Marwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05513 (`arXiv:2101.05513v2`); DOI: https://doi.org/10.22331/q-2021-04-20-437
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the analytical definitions, algebraic derivations, exact closed-form formulas, and separation theorems of `arXiv:2101.05513` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **QAOA$_1$ and QAOA$_2$ MAX-CUT expectation formulas (Section 2, Appendices B.1–B.3):** Full Hilbert-space matrix-exponential definitions on $|V|$ qubits (`2^{|V|} × 2^{|V|}` complex matrices over `V → Bool`), Heisenberg conjugation, product-state trace factorization and crossover elimination, and exact proofs of the graph-size-independent formulas `qaoa1_expectedCutFraction_eq` (girth $> 3$) and `qaoa2_expectedCutFraction_eq` (girth $> 5$).
- **QAOA$_2$ correctness checks and performance theorems (Section 2, Section 3, Appendix C):** Reductions to $p = 1$ when $(\gamma_1, \beta_1) = (0, 0)$ or $(\gamma_2, \beta_2) = (0, 0)$, simplification to the $D = 2$ ring formula, the global upper bound $\le 5/6$ for QAOA$_2$ at $D = 2$ via rational Bloch-sphere rotations, and the strict separation theorem showing optimal QAOA$_2$ strictly outperforms optimal QAOA$_1$ on every $D$-regular graph of girth $> 5$ for every $D \ge 2$.
- **$1$-step and $2$-step threshold algorithms (Section 3, Appendix D):** General $m$-step threshold dynamics on uniform random initial spin assignments, exact derivation of the $1$-step formula on triangle-free regular graphs and the full Appendix D $2$-step formula on regular graphs of girth $> 5$, together with kernel-verified exact rational evaluations for $D \in \{2, 3, 4\}$.
- **Local classical outperformance at $D = 2$ (Section 3, Table I):** Formalization of Hastings' $2$-step local linear algorithm, exact $6$-vertex path reduction on any $2$-regular graph of girth $> 5$, kernel-verified zero-tie proof and exact cut fraction $19463 / 23328 \approx 0.83432$ for Marwaha's parameters ($c_0 = 17.96$, $c_1 = 0.56$, alphabet $[-0.49, -0.45, 0.01, 0.03, 0.29, 0.85]$), and the unconditional separation `local_classical_outperforms_qaoa2_deg2` against QAOA$_2$ at all angles.
- **Concrete non-degenerate witnesses:** Instantiation of the main theorems on the $6$-cycle $C_6$ ($2$-regular, girth $6$) and the $14$-vertex Heawood graph ($3$-regular, girth $6$).

**Scope notes:** The paper's empirical SciPy numerical optimizations and plots across $3 \le D < 500$ (Figures 1–2 and numerical optimization entries in Table I for $D \ge 3$), together with the open conjectures for $D \ge 500$ and general constant $p$ (Section 4), are empirical computations or informal conjectures rather than analytical theorems, and are not asserted as axioms.

## Module Structure

| Module | Purpose |
| --- | --- |
| `Papers/arxiv_2101_05513.lean` | Umbrella module re-exporting all 13 submodules |
| `Papers/arxiv_2101_05513/Defs.lean` | Multi-qubit Pauli operators, QAOA Hamiltonians/unitaries, closed-form formulas, high-girth neighborhood lemmas |
| `Papers/arxiv_2101_05513/PauliAlgebra.lean` | Multi-qubit Pauli algebra, matrix exponentials, `xExpProd`/`zzExpProd`, Heisenberg conjugation |
| `Papers/arxiv_2101_05513/ProductStateTrace.lean` | Initial state $\rho_0 = |+\rangle\langle+|^{\otimes |V|}$, support locality (`ActsOn`), dephasing, crossover elimination |
| `Papers/arxiv_2101_05513/QAOA1.lean` | Appendix B.1 QAOA$_1$ trace evaluation, exact cut fraction, and global optimum `qaoa1OptValue` |
| `Papers/arxiv_2101_05513/QAOA2Engine.lean` | Master factorization, multi-vertex crossover elimination, and QAOA$_2$ commutation engine |
| `Papers/arxiv_2101_05513/QAOA2Factors.lean` | Appendix B.2–B.3 local operator factors (`mFactor`, `gFactor`, `fvFactor`) and Boolean-sum reductions to $\alpha, \kappa$ |
| `Papers/arxiv_2101_05513/QAOA2TermB.lean` | Appendix B.2 exact evaluation of $B_1$ and $B_2$ for girth $> 4$ |
| `Papers/arxiv_2101_05513/QAOA2Formula.lean` | Appendix B.3 exact evaluation of $E$ and Section 2 Main Theorem for QAOA$_2$ (`girth > 5`) |
| `Papers/arxiv_2101_05513/QAOA2Analysis.lean` | Appendix C.1–C.2 checks, $D = 2$ upper bound $\le 5/6$, QAOA$_2 >$ QAOA$_1$ for all $D \ge 2$, Table I $D = 4$ witness |
| `Papers/arxiv_2101_05513/ThresholdFormulas.lean` | General $m$-step threshold definitions, Appendix D closed-form formulas, and exact rational evaluations ($D \in \{2, 3, 4\}$) |
| `Papers/arxiv_2101_05513/ThresholdAnalysis.lean` | Uniform Boolean expectation engine and proofs of $1$-step (`girth > 3`) and $2$-step (`girth > 5`) threshold formulas |
| `Papers/arxiv_2101_05513/LocalClassicalDeg2.lean` | $2$-step local linear algorithm, $6$-vertex path reduction at $D = 2$, exact cut fraction $19463/23328$, and separation vs. QAOA$_2$ |
| `Papers/arxiv_2101_05513/Witnesses.lean` | General girth-$>5$ criterion and concrete non-degenerate witnesses on $C_6$ and the Heawood graph |

## Formalized Results Mapped to the Paper

All declarations live in `namespace Papers.arxiv_2101_05513`.

| Paper Section / Claim | Lean Declaration(s) | Key Hypotheses |
| --- | --- | --- |
| §2: QAOA$_p$ operators $\rho_0, J, C, C_{uv}, U, f_{p,uv}$ | `initialState`, `mixingHamiltonian`, `problemHamiltonian`, `edgeCutOp`, `qaoaUnitary`, `qaoa1Unitary`, `qaoa2Unitary`, `qaoaEdgeCutProb`, `qaoaExpectedCutFraction`, `isDensityMatrix_initialState` | Finite `SimpleGraph V` |
| §2 Theorem: Exact QAOA$_2$ formula $f_2(\gamma_1, \beta_1, \gamma_2, \beta_2)$ | `qaoa2Alpha`, `qaoa2Kappa`, `qaoa2Formula`, `qaoa2FormulaReal`, `qaoa2_edgeCutProb_eq`, `qaoa2_expectedCutFraction_eq` | `G.IsRegularOfDegree D`, `5 < G.egirth`, `G.edgeFinset.Nonempty` |
| App. B.1: Term $A$ & QAOA$_1$ formula + optimum | `trace_qaoa1_zz`, `qaoa1_edgeCutProb_eq`, `qaoa1_expectedCutFraction_eq`, `qaoa1OptValue`, `qaoa1Formula_le_opt`, `qaoa1Formula_attains_opt` | `G.IsRegularOfDegree D`, `3 < G.egirth`, `G.edgeFinset.Nonempty` |
| App. B.2: Terms $B_1$ and $B_2$ | `qaoa2_termB1_eq`, `qaoa2_termB2_eq` | `G.IsRegularOfDegree D`, `4 < G.egirth`, `G.Adj u v` |
| App. B.3: Term $E$ | `qaoa2_termE_eq` | `G.IsRegularOfDegree D`, `5 < G.egirth`, `G.Adj u v` |
| App. C.1: Reduction of $f_2$ to $f_1$ | `qaoa2Alpha_zero_left`, `qaoa2Formula_zero_left`, `qaoa2Formula_zero_right` | All $D \in \mathbb{N}$ and angles |
| App. C.2: Simplification at $D = 2$ | `qaoa2Alpha_two`, `qaoa2Kappa_two`, `qaoa2Formula_two`, `qaoa2FormulaReal_two` | All angles |
| §3: QAOA$_2$ upper bound $\le 5/6$ at $D = 2$ | `qaoa2FormulaReal_two_le_five_sixths`, `qaoa2_expectedCutFraction_two_le_five_sixths` | `G.IsRegularOfDegree 2`, `5 < G.egirth`, `G.edgeFinset.Nonempty` |
| Abstract & §2: QAOA$_2$ strictly beats QAOA$_1$ for all $D \ge 2$ | `qaoa2_strictly_outperforms_qaoa1`, `qaoa2_outperforms_qaoa1_on_graph` | `2 ≤ D`, `G.IsRegularOfDegree D`, `5 < G.egirth`, `G.edgeFinset.Nonempty` |
| §3: $1$-step and $m$-step threshold algorithms | `thresholdStep`, `thresholdRun`, `thresholdEdgeCorr`, `thresholdEdgeCutProb`, `thresholdExpectedCutFraction`, `threshold1_edgeCorr_eq`, `threshold1_expectedCutFraction_eq` | `G.IsRegularOfDegree (n + 1)`, `3 < G.egirth`, `G.edgeFinset.Nonempty` |
| §3 & App. D: Exact $2$-step threshold formula | `binomProb`, `threshFn`, `z1Plus`, `z1Minus`, `pPlus`, `pMinus`, `hProb`, `q2Arg`, `q2Arg_cast_eq`, `z2Side`, `threshold2CorrFormula`, `threshold2CutFractionFormula`, `threshold2_edgeCorr_eq`, `threshold2_expectedCutFraction_eq` | `G.IsRegularOfDegree (n + 1)`, `5 < G.egirth`, `G.edgeFinset.Nonempty` |
| App. A Table I: Exact rational threshold improvements ($D \in \{2, 3, 4\}$) | `threshold1_impr_two`, `threshold1_impr_three`, `threshold1_impr_four`, `threshold2_impr_two`, `threshold2_impr_three`, `threshold2_impr_four_3_4`, `threshold2_impr_four_3_3`, `threshold2_four_lt_table_entry` | Exact rational identities over $\mathbb{R}$ |
| §3 & Table I: $D = 2$ local classical algorithm outperforms QAOA$_2$ | `linearStep`, `linear2Step`, `linear2ExpectedCutFraction`, `linear2_edgeCutProb_deg2_eq`, `marwahaDeg2Alphabet`, `marwahaDeg2C0`, `marwahaDeg2C1`, `marwaha_deg2_no_ties`, `marwaha_deg2_edgeCutProb_eq`, `marwaha_deg2_expectedCutFraction_eq`, `local_classical_outperforms_qaoa2_deg2` | `G.IsRegularOfDegree 2`, `5 < G.egirth`, `G.edgeFinset.Nonempty` |
| Non-degenerate witnesses ($C_6$ and Heawood graph) | `cycle6Graph`, `heawoodGraph`, `five_lt_egirth_of_no_short_cycles`, `witness_qaoa2_cycle6`, `witness_threshold2_cycle6`, `witness_local_classical_beats_qaoa2_cycle6`, `witness_qaoa2_heawood`, `witness_threshold2_heawood` | Concrete finite graphs of girth $6 > 5$ |

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.egirth`, `SimpleGraph.IsRegularOfDegree`, `NormedSpace.exp`, `Matrix.trace`, `Matrix.IsHermitian`, `Finset.noncommProd`, `HasDerivAt`, and trigonometric/real analysis libraries.
- **`Cslib`**: `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.IsDensityMatrix`, and `Cslib.Quantum.pureState` (`Cslib.Quantum.Basic`).
- **`CslibFrontier`**: `Cslib.BitString.signVal` (`CslibFrontier.Foundations.Data.BitString.Sign`).

## Formalization Notes

During formal verification of the exact analytical formulas against the numerical summary in Appendix A, Table I (`arXiv:2101.05513`), we observed two small discrepancies in the $D = 4$ row, neither of which affects the paper's analytical derivations (Appendices B–D) or its qualitative conclusions:

1. **Transposed `Modified Threshold_1` and `QAOA_2` entries in Table I, row $D = 4$:** Row $D = 4$ lists `0.2161` under `Modified Threshold_1` and `0.1693` under `QAOA_2`, whereas `0.2161` corresponds to optimal QAOA$_2$ at $D = 4$ (and `0.1693` is the `Modified Threshold_1` value from Hastings). Using exact rational angles, `Papers.arxiv_2101_05513.qaoa2FormulaReal_four_exceeds_table_entry` proves under standard Lean axioms that
   $$\frac{21}{100} < f_2\!\left(4,\, \arcsin\tfrac{5}{13},\, \tfrac{1}{2}\arcsin\tfrac{4}{5},\, \arcsin\tfrac{3}{5},\, \tfrac{1}{2}\arcsin\tfrac{8}{17}\right) - \frac{1}{2},$$
   showing that optimal QAOA$_2$ improvement at $D = 4$ strictly exceeds `0.21 > 0.1693`.
2. **`Threshold_2` entry in Table I, row $D = 4$:** Row $D = 4$ lists `0.2128 (3, 4)` under `Threshold_2`. Exact evaluation of the Appendix D formula gives improvement
   $$\frac{3297751}{16777216} \approx 0.196561 \quad \text{at } (\tau_1, \tau_2) = (3, 4)$$
   (`Papers.arxiv_2101_05513.threshold2_impr_four_3_4`), while the global maximum over all $(\tau_1, \tau_2) \in \mathbb{N}^2$ is attained at $(\tau_1, \tau_2) = (3, 3)$ with exact improvement
   $$\frac{3555909}{16777216} \approx 0.211949 < 0.2128$$
   (`Papers.arxiv_2101_05513.threshold2_impr_four_3_3` and `Papers.arxiv_2101_05513.threshold2_four_lt_table_entry`). This leaves the paper's conclusion at $D = 4$ intact, as the $2$-step threshold algorithm remains strictly below QAOA$_2$ at $D = 4$.
