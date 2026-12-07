# Formalization of `arXiv:2110.09569v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system, `sorry`-free, using Lean with standard
axioms `[propext, Classical.choice, Quot.sound]`) of the mathematical models, mixed-integer linear
programming (MILP) formulations, exactness theorems, and combinatorial domain characterizations
from:

> Theodore P. Papalexopoulos, Christian Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and
> David Belanger, *Constrained Discrete Black-Box Optimization using Mixed-Integer Programming*,
> `arXiv:2110.09569v3`, ICML 2022 (PMLR 162).

---

## Formalization Notes

Two statement discrepancies were identified in the compiled source
`ms.tex` (`arXiv:2110.09569v3`, Theodore P. Papalexopoulos,
Christian Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, *Constrained
Discrete Black-Box Optimization using Mixed-Integer Programming*). Both items are documented below
with their exact compiled source location, mathematical explanation, compiling Lean
counterexample, and repaired/sharp statement.

---

### Note 1 — Appendix G.2 (Eqs. (6)–(7))

1. **Exact source location**: `ms.tex`, Appendix G.2, Eqs. (1)–(7), lines 795–805
   (`arXiv:2110.09569v3`). Note that Appendix G.2 resets the LaTeX equation counter via
   `\setcounter{equation}{0}`, so Appendix G.2's Eqs. (1)–(5) collide in numbering with
   main-body Eqs. (1)–(5).
2. **Mathematical explanation**: Constraint (1) (line 797) fixes the null indicators
   at the input and output vertices to $z_1 = z_V = 0$. Constraints (6) and (7)
   (lines 802–803) are printed as
   \[
     \sum_{i=1}^{j-1} m_{i,j} \ge 1 - z_j \quad (1 \le j \le V),
     \qquad
     \sum_{j=i+1}^{V} m_{i,j} \ge 1 - z_i \quad (1 \le i \le V).
   \]
   Including $j = 1$ in Eq. (6) gives the empty sum $\sum_{i=1}^0 m_{i,1} = 0$ on the
   left-hand side and $1 - z_1 = 1$ on the right-hand side ($0 \ge 1$); symmetrically, including
   $i = V$ in Eq. (7) gives the empty sum $\sum_{j=V+1}^V m_{V,j} = 0 \ge 1 - z_V = 1$.
   Consequently, the literal printed MILP `(1)–(7)` is unsatisfiable for every $V \ge 2$ and $M$.
   As described in the accompanying prose on line 807, excluding the input node from incoming flow
   ($1 < j \le V$) and the output node from outgoing flow ($1 \le i < V$) removes both spurious
   constraints and yields an exact characterization of valid NAS-Bench-101 cells.
   (In addition, line 798 prints the operation set size as $S$ where lines 789 and 797 write
   $|\mathcal{S}|$.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2110_09569/NasBenchMilp.lean`):
   - `Papers.arxiv_2110_09569.SatisfiesNasBenchMilpPrinted.flowin_zero_absurd`: proves `(1 : ℝ) ≤ 0`
     at index `j = 0` (`1`-indexed `j = 1`) from `SatisfiesNasBenchMilpPrinted V M S m w z` for any
     `2 ≤ V`.
   - `Papers.arxiv_2110_09569.SatisfiesNasBenchMilpPrinted.flowout_last_absurd`: proves
     `(1 : ℝ) ≤ 0` at index `i = V - 1` (`1`-indexed `i = V`).
   - `Papers.arxiv_2110_09569.not_satisfiesNasBenchMilpPrinted`: proves
     `¬ SatisfiesNasBenchMilpPrinted V M S m w z` for all `2 ≤ V`, `M`, `S`, `m`, `w`, `z`.
4. **Repaired exact theorems** (`Papers/arxiv_2110_09569/NasBenchMilp.lean`):
   - `Papers.arxiv_2110_09569.SatisfiesNasBenchMilp`: restricts Eq. (6) to `0 < j.1`
     (`1 < j ≤ V`) and Eq. (7) to `i.1 + 1 < V` (`1 ≤ i < V`).
   - `Papers.arxiv_2110_09569.toNasCell` and
     `Papers.arxiv_2110_09569.exists_satisfiesNasBenchMilp_symmetry_nasCellIso`: prove full
     soundness and completeness (including symmetry breaking Eq. (8) across
     isomorphism classes), instantiated at `V = 7, M = 9, S = 3` in
     `Papers.arxiv_2110_09569.witness_satisfiesNasBenchMilp_and_symmetry`.

---

### Note 2 — Appendix A (Negative Big-$M$ Bounds)

1. **Exact source location**: `ms.tex`, Appendix A, lines 478–481 (`arXiv:2110.09569v3`).
2. **Mathematical explanation**: After presenting the asymmetric ReLU constraints
   (4')–(5'),
   \[
     0 \le y \le M_0 \alpha, \qquad
     w^\top x + b \le y \le w^\top x + b + M_1 (1 - \alpha), \qquad
     \alpha \in \{0, 1\},
   \]
   the prose remarks (line 480) that if $M_0 < 0$ or $M_1 < 0$, one *"may (in fact, must) replace
   the formulation by $y = 0$ or $y = w^\top x + b$ respectively... This replacement must be done
   because the formulation assumes nonnegative $M_0$ and $M_1$ for feasibility."* Eliminating
   $\alpha$ via $y = 0$ (when $M_0 \le 0$) or $y = w^\top x + b$ (when $M_1 \le 0$) is a valid
   presolve simplification. However, nonnegativity of $M_0$ and $M_1$ is not necessary for
   feasibility of (4')–(5'): on any nonempty domain $\Omega'$,
   valid upper bounds satisfy $0 \le M_0 + M_1$, so at most one bound can be negative, and whenever
   one bound is negative while the other remains valid on $\Omega'$, the MILP constraints
   themselves remain feasible ($\alpha = 0, y = 0$ when $M_0 < 0$; $\alpha = 1, y = w^\top x + b$
   when $M_1 < 0$). Only the opposite binary branch becomes infeasible.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2110_09569/ReluMilp.lean`):
   - `Papers.arxiv_2110_09569.reluBigM_feasible_neg_M0_witness`: constructs a valid
     1-dimensional instance (`w = ![1]`, `b = -2`, `x = ![1]`, `M₀ = -1 < 0`, `M₁ = 1`) satisfying
     both pre-activation bounds and `IsReluBigM (-1) 1 w b x 0 0`.
   - `Papers.arxiv_2110_09569.reluBigM_feasible_neg_M1_witness`: constructs a valid
     1-dimensional instance (`w = ![1]`, `b = -2`, `x = ![3]`, `M₀ = 1`, `M₁ = -1 < 0`) satisfying
     both pre-activation bounds and `IsReluBigM 1 (-1) w b x 1 1`.
4. **Sharp exact theorems** (`Papers/arxiv_2110_09569/ReluMilp.lean`):
   - `Papers.arxiv_2110_09569.exists_isReluBigMScalar_iff`,
     `Papers.arxiv_2110_09569.exists_isReluBigM_iff`: establish exactness whenever
     $w^\top x + b \le M_0$ and $-(w^\top x + b) \le M_1$, with no sign restriction on $M_0, M_1$.
   - `Papers.arxiv_2110_09569.not_both_neg_of_valid_bounds`,
     `Papers.arxiv_2110_09569.not_isReluBigM_one_of_neg`,
     `Papers.arxiv_2110_09569.not_isReluBigM_zero_of_neg`,
     `Papers.arxiv_2110_09569.isReluBigM_zero_of_nonpos_bounds`,
     `Papers.arxiv_2110_09569.isReluBigM_affine_of_neg_nonpos_bounds`: establish both the sound
     presolve eliminations and exact feasibility of the remaining binary branch.

## Source & Attribution

- **Title**: Constrained Discrete Black-Box Optimization using Mixed-Integer Programming
- **Authors**: Theodore P. Papalexopoulos, Christian Tjandraatmadja, Ross Anderson, Juan Pablo
  Vielma, and David Belanger
- **Copyright**: `Copyright 2022 by the author(s).` (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2110.09569> (`arXiv:2110.09569v3`, `ms.tex`;
  ICML 2022, PMLR 162)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_09569.lean` and
  `Papers/arxiv_2110_09569/*.lean`), and `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint `arXiv:2110.09569v3`, released under Apache-2.0.
  Statements and proofs have been translated into Lean 4, with explicit formalization notes and
  repaired boundary ranges documented in `## Formalization Notes`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

---

## Mathematical Scope

This formalization covers all mathematical definitions, formulations, and theoretical claims in
the compiled source `ms.tex` (`arXiv:2110.09569v3`):

- **Included**:
  - Discrete black-box problem setting, sequential MBO histories, acquisition optimization,
    no-repeat trajectory guarantees, exact MILP decoding and dual-bound optimality certificates,
    MINLPLib primal gap properties, and unit-hypercube corner characterizations (Section 2.1
    Algorithm 1; Sections 3.1, 3.4, 5; Appendix D).
  - One-hot binary encodings, LP relaxation, binary no-good cuts via Hamming distance, and
    tightened RHS-2 cuts with strict LP-relaxation strengthening (Section 3.3).
  - Single-neuron and multi-layer ReLU Big-$M$ MILP formulations over
    `TauCeti.Neuromanifold.MLPSpec` and `Optimization.IsMlpBigMFeasible`, interval-arithmetic
    bounds, LP-relaxation bound tightening, recursive layer propagation, and negative Big-$M$
    branch elimination (Section 3.3; Appendix A).
  - Fully-connected binary Ising negative-energy objective, fine-balance subset-equality
    constraints, well-definedness and feasibility preservation of the `ConEvo` procedural mutator,
    exact Vandermonde feasible-set cardinality `(choose (2 * m) m) ^ k`, and the `< 10^{-6}`
    uniform rejection-sampling bound at `n = 100, k = 10` (Section 4.3; Appendices B.4, C.6,
    E.2.3).
  - NAS-Bench-101 cell DAG specification on `Digraph`, unsatisfiability of the literal printed
    flow constraints `(1)–(7)`, soundness and completeness of the repaired MILP `(1)–(7')` with
    symmetry-breaking `(8)` across cell isomorphism classes, and concrete `V = 7, M = 9, S = 3`
    witnesses (Section 6; Appendix G.2).
  - End-to-end three-component `NN+MILP` acquisition MILP combining one-hot domain encodings,
    RHS-2 no-good cuts, and ReLU Big-$M$ networks (`Linear`, `FC(16)`, `FC(32)`, `FC(16,16)`),
    with joint constrained Ising and NAS-Bench-101 `FC(16)` instantiations (Algorithm 2 in
    Section 2.1; Sections 3.3–3.4, 4.3, 6; Appendix E.3.2 Table 2).
- **Outside formal scope**: Empirical neural-network training trajectories, stochastic gradient
  descent optimization, MILP solver runtime statistics, and benchmark reward curves on TFBind,
  RandomMLP, BBOB, MINLPLib, and NAS-Bench-101 datasets (Sections 4.1–4.2, 4.4, 5, 6; Appendices
  B.1–B.3, C.1–C.5, C.7, D empirical curves, E.1–E.2.2, E.3 timing logs, F, G.3).

---

## Module Architecture

| Module | Paper Sections | Key Formalized Contents |
|---|---|---|
| [`ProblemSetting.lean`](Papers/arxiv_2110_09569/ProblemSetting.lean) | Alg. 1, §§3.1, 3.3–3.4, 5; App. D | `IsBlackBoxOpt`, `IsAcquisitionOpt`, `bestObservedReward`, `trajectory_noRepeat_of_budget`, `trajectory_noRepeat`, `IsExactMilpFormulation`, `suboptimality_le_dualGap`, `primalGap`, `extremePoints_unitBoxVec` |
| [`OneHotNoGood.lean`](Papers/arxiv_2110_09569/OneHotNoGood.lean) | §3.3 | `oneHotEncode`, `IsOneHotVec`, `IsOneHotLPRelax`, `oneHotEquiv`, `noGoodExpr_eq_hammingDist`, `hammingDist_oneHotEncode`, `satisfiesNoGoodCut_two_iff_ne_of_isOneHotVec`, `strict_lp_tightening_witness` |
| [`ReluMilp.lean`](Papers/arxiv_2110_09569/ReluMilp.lean) | §3.3; App. A | `IsReluBigMScalar`, `IsReluBigM`, `isReluBigMScalar_iff_isReluBigMNeuron`, `intervalUpper`, `intervalNegUpper`, `lpUpper_valid_and_le_intervalUpper`, `propPreBounds`, `evalPrefix_mem_propBounds`, `IsMlpBigM`, `exists_isMlpBigM_iff_of_box`, negative-$M$ witnesses |
| [`ConstrainedIsing.lean`](Papers/arxiv_2110_09569/ConstrainedIsing.lean) | §4.3; Apps. B.4, C.6, E.2.3 | `isingObj`, `isingObjReal`, `IsFineBalanced`, `conEvoNetChange`, `exists_conEvoCounterFlip`, `conEvoMutate_preserves_isFineBalanced`, `card_fineBalanced_partition_eq_pow`, `card_fineBalanced_prob_lt_ten_neg_six` |
| [`NasBenchMilp.lean`](Papers/arxiv_2110_09569/NasBenchMilp.lean) | §6; App. G.2 | `NasOp`, `NasCell`, `NasCellIso`, `SatisfiesNasBenchMilpPrinted`, `not_satisfiesNasBenchMilpPrinted`, `SatisfiesNasBenchMilp`, `SatisfiesNasBenchSymmetry`, `toNasCell`, `exists_satisfiesNasBenchMilp_symmetry_nasCellIso`, `exists_milp_representative_iff_symmetry` |
| [`NnMilpFramework.lean`](Papers/arxiv_2110_09569/NnMilpFramework.lean) | Alg. 2, §§3.3–3.4, 4.3, 6; App. E.3.2 (Table 2) | `flatOneHot`, `IsNnMilpFeasible`, `isExactMilpFormulation_nnMilp_unitBox`, `exists_nnMilp_opt_of_nonempty_unitBox`, `nnMilp_dualGap_guarantee`, `nnMilp_outer_loop_noRepeat`, `nnMilp_outer_loop_noRepeat_witness`, `fc16Spec`, `isingFineBalFc16_nnMilp_witness`, `nasBench_fc16_cell_bridge` |
| [`../arxiv_2110_09569.lean`](Papers/arxiv_2110_09569/) | Umbrella | Re-exports all six modules |

---

## Verification & Source Notes

- Built and checked in Lean `v4.36.0` (`lake build`,
  `lake exe runLinter --no-build`,
  `lake exe axioms --module Papers.arxiv_2110_09569`, `lake exe module-system`).
- All theorems use standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
- Two formalization notes regarding `ms.tex:802–803` and `ms.tex:478–481` (`arXiv:2110.09569v3`)
  are recorded with compiling Lean counterexamples and amended formulations in
  `## Formalization Notes`.
