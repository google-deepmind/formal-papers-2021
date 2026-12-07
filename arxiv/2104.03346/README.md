# Optimal Resource Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization Framework

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, problem transformations, optimization theorems,
and algorithmic guarantees in `arXiv:2104.03346v1`.

## Formalization Notes

The notes below record discrepancies encountered in the compiled LaTeX source
`Large_IRS_SWIPT.tex` (`arXiv:2104.03346v1`) under the paper's
standing assumptions, together with compiling Lean counterexamples and amended formulations.

### 1. Theorem 1 (`Large_IRS_SWIPT.tex:441`), Relaxed `(prob6)` (`line 562`), and Appendix Proof (`lines 887–920`)

- **Compiled statement**: Theorem 1 (`Large_IRS_SWIPT.tex:441`) states that for any
  $\Gamma_{\mathrm{req}_k} > 0$, the optimal solution $\mathbf{W}_k^*$ of the rank-relaxed problem
  `(prob3)` always satisfies $\mathrm{Rank}(\mathbf{W}_k^*) = 1$ for every $k \in \mathcal{K}$.
  Section IV-C (`Large_IRS_SWIPT.tex:562`) analogously asserts that dropping `C9` from `(prob6)`
  yields a rank-one beamforming matrix by the same Appendix argument, and further asserts that as
  $\chi \to \infty$, Algorithm 2 asymptotically converges to a locally optimal solution of `(prob2)`
  in polynomial time.
- **Note**: The statements do not hold as written, and the Appendix derivation relies on
  intermediate steps that fail in the continuous relaxation:
  1. *Non-uniqueness of rank even for fixed binary mode selections*: With strictly positive
     dimensions ($N_{\mathrm{T}} = 2$, $K = 1$, $J = 1$, $S = 1$, $T = 1$, $P^{\max} = 10$,
     $\sigma_{\mathrm{I}_0}^2 = 4$, $E_{\mathrm{req}_0} > 0$), orthogonal IR and ER channels in
     $\mathbb{C}^2$, and uniquely forced binary $b \equiv 1$, rank-relaxed `(prob3)` admits a
     global minimizer with $\mathbf{W}_0^* = \mathbf{I}_2$ of rank $2$ and $\mathbf{V}^* = \mathbf{0}$,
     because power in the ER direction can be carried equivalently by $\mathbf{W}_0$ or by
     $\mathbf{V}$ at the same total transmit power.
     Formalized witness:
     `Papers.arxiv_2104_03346.theorem1_fixed_binary_counterexample`
     in `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean`.
  2. *Non-existence of any rank-one optimum in the continuous relaxations `(prob3)` and `(prob6)`*:
     With strictly positive dimensions ($N_{\mathrm{T}} = 2$, $K = 1$, $J = 1$, $S = 2$, $T = 1$,
     $P^{\max} = 1$, $E_{\mathrm{req}_0} > 0$), zero direct link, and orthogonal tile channels
     $\mathbf{e}_0, \mathbf{e}_1$, the continuous big-M relaxation `(prob3)` attains optimal
     objective value $1$ at $\tilde{b} \equiv 1/2$ and $\mathbf{W}_0^* = \tfrac{1}{2}\mathbf{I}_2$
     (rank $2$), whereas no feasible solution of `(prob3)` with $\mathrm{Rank}(\mathbf{W}_0) \le 1$
     attains objective $1$. Moreover, on the rank-relaxed SCA subproblem `(prob6)` centered at
     $b_{\mathrm{prev}} \equiv 1/2$, the surrogate penalty shifts the objective by the constant
     $\chi$, so the same rank-$2$ obstruction holds for every $\chi \in \mathbb{R}$.
     Formalized witnesses:
     `Papers.arxiv_2104_03346.theorem1_relaxed_prob3_no_rankOne_optimum` and
     `Papers.arxiv_2104_03346.prob6_relaxed_rankTwo_counterexample`
     in `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean`.
  3. *Appendix proof gaps (`Large_IRS_SWIPT.tex:896–920`)*: The proof asserts that
     $\widetilde{\mathbf{W}}_{k,s,t,p,q} = \tilde{\beta}_{s,t,p,q}\mathbf{W}_k$ always holds in
     the continuous big-M relaxation (`line 896`; valid for binary $\tilde{\beta} \in \{0,1\}$, not
     fractional $\tilde{\beta} \in (0,1)$); writes $\mathbf{W}_k$ in place of $\mathbf{W}_r$ in
     the multiuser interference term of the Lagrangian (`line 902`); assumes an index with
     $\tilde{\beta}^*_{s^\circ,t^\circ,p^\circ,q^\circ} = 1$ (`line 910`); omits all 4-tuples
     differing in fewer than four coordinates from $(s^\circ, t^\circ, p^\circ, q^\circ)$ in
     $\mathbf{\Delta}_k^*$ (`line 918`, writing simultaneous per-coordinate exclusions instead of
     $(s,t,p,q) \ne (s^\circ,t^\circ,p^\circ,q^\circ)$); and concludes
     $\mathrm{Rank}(\mathbf{Z}^*_{k,s^\circ,t^\circ,p^\circ,q^\circ}) \ge N_{\mathrm{T}} - 1$,
     which fails in the rank-2 counterexamples above.
  4. *Non-convergence of Algorithm 2 under rank-relaxed `(prob6)` (`Large_IRS_SWIPT.tex:562`)*:
     Because Algorithm 2 solves the rank-relaxed `(prob6)` subproblem (Step 3, `line 570`), on
     `rankTwoRelaxedProb` (well-posed, $E_{\mathrm{req}_0} > 0$, admitting a `(prob2)`-feasible
     solution of objective $4$), starting at `rankTwoRelaxedAlloc` ($b_{\mathrm{prev}} \equiv 1/2$,
     $\mathrm{Rank}(\mathbf{W}_0) = 2$) makes the constant sequence $x_m = \mathrm{rankTwoRelaxedAlloc}$
     an exact `IsScaSequence` minimizer for every fixed $\chi \in \mathbb{R}$ as well as for any
     penalty schedule $\chi_m : \mathbb{N} \to \mathbb{R}$. It converges trivially to
     `rankTwoRelaxedAlloc` while failing `Prob2Feasible`, binary constraint `C4` ($b_{0,0} = 1/2$),
     and rank-1 constraint `C9` ($\mathrm{Rank}(\mathbf{W}_0) = 2$) at every iteration.
     Formalized witness:
     `Papers.arxiv_2104_03346.alg2_chi_infty_nonconvergence_counterexample`
     in `Papers/arxiv_2104_03346/ScaAlgorithm.lean`.
- **Formalization**: For any **fixed binary** SOS1 transmission mode selection $b_{s,t} \in \{0,1\}$
  (the fixed-mode subproblem solved to extract beamforming vectors and compute upper bounds for
  `(prob2)`), whenever $(\mathbf{W}_k, \mathbf{V})$ is feasible (or optimal) for the fixed-binary
  SDR with $\Gamma_{\mathrm{req}_k} > 0$ and $\sigma_{\mathrm{I}_k}^2 > 0$, one can explicitly
  construct $\mathbf{w}'_k = (\mathbf{h}_{\mathrm{I},k}^H \mathbf{W}_k \mathbf{h}_{\mathrm{I},k})^{-1/2}
  \mathbf{W}_k \mathbf{h}_{\mathrm{I},k}$, $\mathbf{W}'_k = \mathbf{w}'_k(\mathbf{w}'_k)^H$,
  and $\mathbf{V}' = \mathbf{V} + \sum_k (\mathbf{W}_k - \mathbf{W}'_k)$ achieving the exact
  same objective value, preserving all SINR and non-linear EH constraints (and the $P^{\max}$ power
  box whenever $\sum_k \mathrm{Tr}(\mathbf{W}_k) + \mathrm{Tr}(\mathbf{V}) \le P^{\max}$), with
  $\mathrm{Rank}(\mathbf{W}'_k) = 1$ for all $k$. Formalized in
  `Papers.arxiv_2104_03346.rankOne_reconstruction_fixed_binary`,
  `Papers.arxiv_2104_03346.rankOne_optimal_fixed_binary`, and
  `Papers.arxiv_2104_03346.prob2Feasible_of_fixedBinarySDRFeasible` in
  `Papers/arxiv_2104_03346/RankOneSDR.lean`, and bridged to `roundedCandidate` in
  `Papers/arxiv_2104_03346/BranchAndBoundModel.lean`. For Algorithm 2 on rank-relaxed `(prob6)`,
  `Papers/arxiv_2104_03346/ScaAlgorithm.lean` proves unconditional monotonic descent
  (`sca_monotone_descent`), objective convergence (`sca_obj_converges`), and finite relative-descent
  stopping (`sca_stopping_criterion_reached`).

### 2. Reversed Auxiliary Inequality `C̃2b` in Appendix Problem `(prob7)` (`Large_IRS_SWIPT.tex:893–894`)

- **Compiled statement**: In `(prob7)` (`Large_IRS_SWIPT.tex:893–894`), the epigraph
  reformulation of `C̃2` introduces $\theta_j$ subject to `C̃2a:` $C_{\mathrm{req}_j} \ge
  \exp(-\varrho_j \theta_j)$ and `C̃2b:` $\theta_j \ge P_j^{\mathrm{ER}}$.
- **Note**: Because $t \mapsto \exp(-\varrho_j t)$ is decreasing for $\varrho_j > 0$,
  imposing $\theta_j \ge P_j^{\mathrm{ER}}$ decouples $\theta_j$ from $P_j^{\mathrm{ER}}$ from
  above: choosing $\theta_j$ sufficiently large satisfies both `C̃2a` and `C̃2b` even when
  $P_j^{\mathrm{ER}}$ violates `C̃2` (verified on a well-posed instance with $N_{\mathrm{T}} = 1$,
  $K = 1$, $J = 1$, $S = 1$, $T = 1$, and $E_{\mathrm{req}_0} > 0$).
  Formalized counterexample: `Papers.arxiv_2104_03346.prob7Paper_counterexample` in
  `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean`.
- **Formalization**: Reversing `C̃2b` to $\theta_j \le P_j^{\mathrm{ER}}$ restores exact equivalence
  between `(prob7)` and rank-relaxed `(prob3)`. Formalized in
  `Papers.arxiv_2104_03346.prob7Corrected_iff_prob3Relaxed` in
  `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean`.

### 3. Branch-and-Bound Indexing (`Large_IRS_SWIPT.tex:467, 491`) and Bound-Update Swap (Algorithm 1, Line 9, `line 495`)

- **Compiled statements**:
  1. Constraint `C̄4` of subproblem `(prob4)` (`Large_IRS_SWIPT.tex:467`) and Algorithm 1 Line 5
     (`line 491`) write $b_{s,t}^{(j)} \in \mathcal{B}_{s,t}^{(j)},~\forall s \in
     \mathcal{S}\setminus\{s^*\},~ t \in \mathcal{T}\setminus\{t^*\}$ rather than all pairs
     $(s, t) \ne (s^*, t^*)$ (and also omit the virtual direct-link tile $t = 0$). For
     $|\mathcal{S}| \ge 2$ and $|\mathcal{T}| \ge 2$, this omits constraints on pairs sharing only
     one coordinate with $(s^*, t^*)$ (the same coordinate-exclusion notation also appears at
     `line 918` in the Appendix).
     Formalized witness: `Papers.arxiv_2104_03346.c4Bar_printed_omission_witness` in
     `Papers/arxiv_2104_03346/BranchAndBoundModel.lean`.
  2. Algorithm 1 Line 9 (`Large_IRS_SWIPT.tex:495`) states: "update $L^{(j)}$ and $U^{(j)}$ as
     the smallest upper bound $F_{\mathrm{U}}(\cdots)$ and lower bound $F_{\mathrm{L}}(\cdots)$,
     respectively," transposing $L^{(j)}$ and $U^{(j)}$. On `rankTwoRelaxedProb` initialized via
     `bnbInit`, $F_{\mathrm{L}} = 1 < 4 = F_{\mathrm{U}} = F^*$, so assigning $L = F_{\mathrm{U}} = 4$
     and $U = F_{\mathrm{L}} = 1$ produces $U < L$ and violates $L \le F^* \le U$.
     Formalized witness: `Papers.arxiv_2104_03346.alg1_line9_swap_counterexample` in
     `Papers/arxiv_2104_03346/BranchAndBound.lean`.
- **Formalization**: `BranchAndBoundModel.lean` and `BranchAndBound.lean` preserve domain constraints on
  all $(s, t) \ne (s^*, t^*)$ (including virtual tile $t = 0$ in `BnbBox`) when branching on
  $(s^*, t^*)$, and update $L^{(j)}$ from active-frontier lower bounds and $U^{(j)}$ from
  feasible binary incumbents, proving bound validity, monotonicity, finite termination, and
  $\varepsilon$-global optimality.

### 4. Omission of Maximum Transmit Power `P^{max}` in `(prob1)` (`Large_IRS_SWIPT.tex:338–344` vs. `C7`–`C8`, `line 380`)

- **Compiled statement**: Section III-C problem `(prob1)` (`Large_IRS_SWIPT.tex:338–344`)
  minimizes $\sum_{k \in \mathcal{K}} \|\mathbf{w}_k\|^2 + \mathrm{Tr}(\mathbf{V})$ subject to
  `C1`–`C5` with no maximum transmit-power constraint, whereas Section IV-A (`line 380`)
  introduces $P^{\max}$ inside big-M LMI constraints `C7`–`C8` of `(prob2)` (forcing
  $\mathbf{w}_k \mathbf{w}_k^H \preceq P^{\max}\mathbf{I}_{N_{\mathrm{T}}}$ and
  $\mathbf{V} \preceq P^{\max}\mathbf{I}_{N_{\mathrm{T}}}$) and treats `(prob2)` as equivalent
  to `(prob1)`.
- **Note**: When $P^{\max}$ excludes lower-power `(prob1)`-feasible policies, optimal
  solutions of `(prob2)` need not lift optimal solutions of unboxed `(prob1)`. Specifically, on a
  well-posed instance with $N_{\mathrm{T}} = 2$, $K = 1$, $J = 1$, $S = 1$, $T = 1$,
  $P^{\max} = 1$, $\mathbf{h}_{\mathrm{I},0} = \mathbf{e}_0$,
  $\mathbf{h}_{\mathrm{E},0} = 2\mathbf{e}_0 + \mathbf{e}_1$, $\Gamma_{\mathrm{req}_0} = 1$,
  $\sigma_{\mathrm{I}_0}^2 = 1$, and $E_{\mathrm{req}_0} = \Upsilon_0^{\mathrm{EH}}(9/2)$, unboxed
  `(prob1)` attains objective $9/8$ at $\mathbf{w}_1 = \sqrt{9/8}\,\mathbf{e}_0$,
  $\mathbf{V}_1 = \mathbf{0}$, whereas every `Prob1BoxFeasible` policy has objective at least
  $3/2$ and every `Prob2Feasible` allocation has objective at least $6$; the boxed policy
  $(\mathbf{w}_{\mathrm{box}} = \mathbf{e}_0, \mathbf{V}_{\mathrm{box}} = \mathrm{diag}(0, 1/2),
  b_1 \equiv 1)$ lifts to a `(prob2)`-optimal solution (`prob2Obj = 6`) that fails
  `IsProb1Optimal`.
  Formalized witness: `Papers.arxiv_2104_03346.prob1_vs_prob2_pMax_divergence` in
  `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean`.
- **Formalization**: `Papers/arxiv_2104_03346/ProblemTransform.lean` proves both the unconditional
  optimality equivalence `prob1Box_optimal_iff_prob2_optimal` between big-M boxed `(prob1)`
  (`IsProb1BoxOptimal`) and `(prob2)`, and the exact equivalences
  `prob1_optimal_iff_prob2_optimal` and `prob2_optimal_iff_exists_prob1_optimal` for original
  unboxed `(prob1)` (`IsProb1Optimal`) under the explicit valid big-M budget assumption
  $\exists (\mathbf{w}_0, \mathbf{V}_0, b_0),\, \mathrm{Prob1Feasible}(\mathbf{w}_0, \mathbf{V}_0, b_0)
  \land \mathrm{prob1Obj}(\mathbf{w}_0, \mathbf{V}_0) \le P^{\max}$ (using
  `prob1BoxFeasible_of_prob1Obj_le`).

## Source & Attribution

- **Title**: *Optimal Resource Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization Framework*
- **Author(s)**: Dongfang Xu, Vahid Jamali, Xianghao Yu, Derrick Wing Kwan Ng, Robert Schober
- **Copyright**: Copyright © 2021 Dongfang Xu, Vahid Jamali, Xianghao Yu, Derrick Wing Kwan Ng, Robert Schober (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03346 (`arXiv:2104.03346v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2104_03346` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
megatheorems.

- **Formalized mathematical content** (Sections II–IV and Appendix of `arXiv:2104.03346v1`):
  - Non-linear logistic energy harvesting model (`EhCircuit`), zero-input/zero-output property,
    strict monotonicity, and exact equivalence `C2 ↔ Ĉ2`.
  - Tile and transmission-mode (TT) channel representation with virtual direct-link tile `t = 0`,
    physics-based channel model, single-element single-scatterer specialization (Remark 1), and
    mode pre-selection Criteria 1–3.
  - Section IV-A big-M transformations (`C6`–`C8`), automatic PSD power bounds, rank-one PSD
    factorization, unconditional equivalence between big-M boxed `(prob1)` (`IsProb1BoxOptimal`)
    and `(prob2)` (`prob1Box_optimal_iff_prob2_optimal`), exact equivalence between original unboxed
    `(prob1)` (`IsProb1Optimal`) and `(prob2)` under a valid big-M power budget
    `∃ w₀ V₀ b₀, Prob1Feasible P w₀ V₀ b₀ ∧ prob1Obj w₀ V₀ ≤ P.pMax`
    (`prob1_optimal_iff_prob2_optimal`, `prob2_optimal_iff_exists_prob1_optimal`) with `(T + 1)^2`
    objective scaling, and a concrete `(prob1)` vs. `(prob2)` divergence witness
    (`prob1_vs_prob2_pMax_divergence`, logged in `## Formalization Notes`) when `P^{max}` excludes lower-cost
    `(prob1)` policies.
  - Section IV-B and Appendix SDR analysis: convexity and lower-bound validity of rank-relaxed
    `(prob3)`, counterexamples and repairs logged in `## Formalization Notes` (Theorem 1, Section IV-C
    rank-relaxed `(prob6)`, Algorithm 2 `χ → ∞` local-optimality convergence, and Appendix `(prob7)`
    constraint `C̃2b`), and the sharp fixed-binary rank-1 SDR reconstruction theorem.
  - Section IV-B rounding rule `(rounding)`, partitioning `(partition)`, subproblems `(prob4)`,
    `C̄4` omission witness, feasible-set compactness and attainment, optimal `roundedCandidate`
    bridged to fixed-binary rank-1 SDR, and Algorithm 1 invariants, bound monotonicity, pruning
    soundness, finite termination, `ε`-global optimality, and Algorithm 1 Line 9 bound-swap witness.
  - Section IV-C difference-of-convex binary reformulation (`C4 ↔ C4a ∧ C4b`), compactness of the
    `(prob3)`/`(prob5)`/`(prob2)` feasible sets, Theorem 2 exact penalty convergence as `χ_i → ∞`,
    SCA majorization `(prob6)`, Algorithm 2 monotonic descent and finite stopping criterion
    (alongside the `alg2_chi_infty_nonconvergence_counterexample` logged in `## Formalization Notes`),
    Remark 2 real coordinate space equivalence (`liftedAllocationEquivReal`), physics-based tile
    aggregation (`tileAggregatedChannel`, `physicsTileSwiptProblem`), LMI-block counts, explicit
    threshold and asymptotic `M`-independent per-iteration polynomial complexity scaling
    (`remark2_lt_elementwise_cubic`, `remark2_asymptotic_ratio_zero`,
    `remark2_independent_of_irs_elements`), and a concrete multi-user intended-domain feasibility
    witness (`swipt_intended_domain_witness`).
- **Simulation plots and solver notes**: Section V presents Monte Carlo numerical simulation plots
  and hardware parameter tables, and Section IV references numerical convex solvers (such as CVX)
  and external interior-point runtime citations in Remark 2 as engineering context; the algebraic
  LMI-block counts and `M`-independent complexity scaling expressions of Remark 2 are formalized in
  `Papers/arxiv_2104_03346/ScaAlgorithm.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2104_03346.lean` | Umbrella module re-exporting all 10 formalization leaves |
| `Papers/arxiv_2104_03346/SystemModel.lean` | System model, non-linear EH, TT/physics channels, Remark 1, Criteria 1–3 |
| `Papers/arxiv_2104_03346/Defs.lean` | `SwiptProblem`, `LiftedAllocation` (+ topology/mixing), `(prob1)`–`(prob6)`, BnB structures |
| `Papers/arxiv_2104_03346/MatrixBounds.lean` | Shared PSD, Cauchy–Schwarz, big-M entry bounds, rank-1 minor, and closedness lemmas |
| `Papers/arxiv_2104_03346/ProblemTransform.lean` | Big-M equivalences `C6`–`C8`, rank-one factorization, boxed & budget-valid `(prob1) ↔ (prob2)` |
| `Papers/arxiv_2104_03346/RankOneSDR.lean` | Relaxed `(prob3)` convexity/lower bound and sharp fixed-binary rank-1 SDR reconstruction |
| `Papers/arxiv_2104_03346/Theorem1Counterexamples.lean` | Counterexamples for `(prob1)` `P^{max}` divergence, Theorem 1, `(prob6)`, and `(prob7)` (`C̃2b`) |
| `Papers/arxiv_2104_03346/PenaltyMethod.lean` | DC binary equivalence, compactness, and Theorem 2 exact penalty convergence |
| `Papers/arxiv_2104_03346/ScaAlgorithm.lean` | SCA surrogate `(prob6)`, Algorithm 2 descent/counterexample, Remark 2 scaling, witness |
| `Papers/arxiv_2104_03346/BranchAndBoundModel.lean` | Rounding, partitioning, `(prob4)`, compactness, `C̄4` witness, `roundedCandidate`–SDR bridge |
| `Papers/arxiv_2104_03346/BranchAndBound.lean` | Algorithm 1 invariant, bound monotonicity, termination, `ε`-optimality, Line 9 witness |
| `## Formalization Notes` | Compiled-source discrepancies with compiling counterexamples and repairs |
