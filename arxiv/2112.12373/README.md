# Decentralized Multi-Task Stochastic Optimization With Compressed Communications (`arXiv:2112.12373v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Navjot Singh, Xuanyu Cao, Suhas Diggavi, and Tamer Başar, *Decentralized Multi-Task Stochastic Optimization With Compressed Communications*, `arXiv:2112.12373v1` (https://arxiv.org/abs/2112.12373, submitted 2021-12-23).
- **Counterexample modules**: `Papers/arxiv_2112_12373/ErrataSample.lean` and `Papers/arxiv_2112_12373/ErrataBandit.lean` (verified under standard Lean axioms).

Every discrepancy below is accompanied by a concrete counterexample constructed on genuine domain carriers satisfying all standing and local assumptions of `arXiv:2112.12373v1` (including strict positivity of local cost functions $f_i : \mathcal{X} \times \Xi_i \to \mathbb{R}^+$, constraint symmetry, Assumptions A.1–A.5, feasibility/optimality of $\mathbf{x}^*$, and contraction of the compression operator), together with the corresponding adjusted formulation proved in the main formalization modules.

---

### 1. Directed vs. Undirected Edge Count $m$ in Primal Gradient Bounds

- **Source location**: `formulation.tex` lines 3, 5 (`|\mathcal{E}| = m` undirected edges) vs. `algorithm.tex` line 6 ($\boldsymbol{\lambda} \in \mathbb{R}^m$ stacking all ordered neighbor pairs $i \in [n], j \in \mathcal{N}_i$), used in Fact 2(b) (`proof.tex` line 27, , and `appendix_oracle.tex` lines 79, 102) and Proposition 1(i) (`proof_bandit.tex` line 118, ).
- **Note**: In an undirected simple graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$, stacking $\lambda_{ij}$ over all $i \in [n]$ and $j \in \mathcal{N}_i$ produces $2|\mathcal{E}|$ directed edge entries (`dirEdgeCount G = 2 * G.edgeFinset.card`). In `appendix_oracle.tex` lines 79–102, Cauchy–Schwarz is applied across $1 + \sum_{i=1}^n |\mathcal{N}_i| = 1 + 2|\mathcal{E}|$ summands; substituting the undirected edge count $|\mathcal{E}|$ for $m$ makes the $(1 + m)$ prefactor too small by $|\mathcal{E}|$.
- **Counterexample**: `Papers.arxiv_2112_12373.erratum_m_undirected_fact2b` (`ErrataSample.lean`) constructs a two-node complete-graph problem on $K_2$ (`G.edgeFinset.card = 1`, `dirEdgeCount G = 2`) where $\mathbb{E}\|\nabla_{\mathbf{x}}\mathcal{L}_2(\mathbf{x}^{(2)}, \boldsymbol{\lambda}^{(2)})\|^2 = 72$, strictly exceeding $(1 + |\mathcal{E}|)(G^2 + \tilde{G}^2 \mathbb{E}\|\boldsymbol{\lambda}^{(2)}\|^2) = 52$.
- **Formalization resolution**: All dual vectors and $(1 + m)$ prefactors in `SampleAlgorithm.lean`, `SampleConvergence.lean`, `BanditBounds.lean`, `BanditSaddle.lean`, and `BanditConvergence.lean` use `dirEdgeCount G` ($= 2|\mathcal{E}|$), under which `fact2_primal_grad_bound` (`52` replaced by `(1 + 2) * 26 = 78 ≥ 72`) and `prop1_bandit_grad_bound_i` hold unconditionally.

---

### 2. Square-Root Expression in $C^2$ Definition

- **Source location**: `thr_result_sample.tex` line 28 (immediately following Theorem 1, ).
- **Note**: Theorem 1 defines $C^2 := \sqrt{\sum_{i=1}^n \sum_{j \in \mathcal{N}_i} C_{ij}^2}$ instead of $C^2 := \sum_{i=1}^n \sum_{j \in \mathcal{N}_i} C_{ij}^2$ (so that $C = \sqrt{\sum_{i,j} C_{ij}^2}$ matches $\|\mathbf{g}(\mathbf{x})\|_2 \le C$ in Fact 2(a), `proof.tex` line 26 and `appendix_oracle.tex` line 63). Taking an extra square root inside $C^2$ violates Fact 2(a) whenever $\sum_{i,j} C_{ij}^2 > 1$ and the constraint bounds are tight.
- **Counterexample**: `Papers.arxiv_2112_12373.erratum_C_sq_sqrt_typo` (`ErrataSample.lean`) evaluates a two-node quadratic problem with $\sum_{e} C_e^2 = 450$ at $t = 0$ ($\boldsymbol{\lambda}^{(1)} = \mathbf{0}$), where $\|\nabla_{\boldsymbol{\lambda}}\mathcal{L}_1(\mathbf{x}^{(1)}, \boldsymbol{\lambda}^{(1)})\|^2 = 450 > 2\sqrt{450}$.
- **Formalization resolution**: `constrValNormSq P` is defined as $\sum_{e} C_e^2$ and `constrValNorm P` as $\sqrt{\sum_{e} C_e^2}$ (`Problem.lean`), under which `fact2_dual_grad_bound` and `prop1_bandit_grad_bound_ii` hold.

---

### 3. Extraneous Vector Factor $\mathbf{u}$ in Smoothed Function Definition

- **Source location**: `objective_bandit.tex` lines 5 and 16 (preceding and inside Fact 4, ).
- **Note**: The smoothed scalar function is written as $\tilde{\phi}(\mathbf{x}) = \mathbb{E}_{\mathbf{u} \sim U(\mathbb{B})}[\phi(\mathbf{x} + \zeta \mathbf{u})\mathbf{u}]$, multiplying the scalar integrand by the vector $\mathbf{u} \in \mathbb{B}$ (a transcription slip from the spherical gradient identity $\nabla\tilde{\phi}(\mathbf{x}) = \frac{d}{\zeta}\mathbb{E}_{\mathbf{u} \sim U(\mathbb{S})}[\phi(\mathbf{x} + \zeta \mathbf{u})\mathbf{u}]$). Because $\mathbf{u} \mapsto -\mathbf{u}$ is measure-preserving on the unit ball $\mathbb{B}$, $\mathbb{E}_{\mathbf{u} \sim U(\mathbb{B})}[\phi(\mathbf{x} + \zeta \mathbf{u})\mathbf{u}]$ is vector-valued and constant on affine functions $\phi(\mathbf{x}) = \langle \mathbf{c}, \mathbf{x} \rangle + b$, so its derivative with respect to $\mathbf{x}$ vanishes instead of equaling $\frac{d}{\zeta}\mathbb{E}_{\mathbf{u} \sim U(\mathbb{S})}[\phi(\mathbf{x} + \zeta \mathbf{u})\mathbf{u}] = \mathbf{c}$.
- **Counterexample**: `Papers.arxiv_2112_12373.erratum_bandit_smoothing_extraneous_u` (`ErrataSample.lean`) proves on $\phi(x) = x_0 + 5 > 0$ that $x \mapsto \mathbb{E}_{u \sim U(\mathbb{B})}[\phi(x + \zeta u) u]$ is independent of $x$ (zero derivative), whereas the standard scalar ball smoothing $\tilde{\phi}(x) = \mathbb{E}_{u \sim U(\mathbb{B})}[\phi(x + \zeta u)]$ satisfies Fact 4(i)–(ii) with gradient $e_0 \ne 0$.
- **Formalization resolution**: `BanditAlgorithm.lean` uses canonical scalar uniform-ball smoothing `NonsmoothOptimization.ballSmoothedFun` ($\tilde{\phi}(\mathbf{x}) = \mathbb{E}_{\mathbf{u} \sim U(\mathbb{B})}[\phi(\mathbf{x} + \zeta \mathbf{u})]$), proving Fact 4(i) (`fact4_convexOn`, `convexOn_ballSmoothedFun_shrunkSet`) and Fact 4(ii) (`fact4_hasGradientAt`, `fact4_gradient`).

---

### 4. Omitted Smoothing-Radius Condition $\zeta \le r$ in Theorem 2

- **Source location**: `thr_result_bandit.tex` lines 5–18 (Theorem 2, ).
- **Note**: Algorithm 2 (`algo_bandit.tex` line 3) defines the shrunk domain $\widetilde{\mathcal{X}} = (1 - \zeta/r)\mathcal{X} \oplus (\zeta/r)\mathbf{y}_0$ requiring $\zeta \in (0, r]$ so that $\alpha = \zeta / r \in (0, 1]$ keeps $\widetilde{\mathcal{X}} \subseteq \mathcal{X}$ and perturbed queries $\mathbf{x} \pm \zeta \mathbf{u} \in \mathcal{X}$. Theorem 2 sets $\zeta = 1 / T$ and requires $T \ge 256 a^2 (1 + m)\tilde{G}^2 / \omega^2$, which does not enforce $1 / T \le r$ when $r$ or $a \tilde{G}$ is small. When $\zeta = 1 / T > r$, $(1 - \zeta / r)\mathcal{X} + (\zeta / r)\mathbf{y}_0$ reflects and dilates $\mathcal{X}$ outside $\mathcal{X}$, violating the objective suboptimality bound `\eqref{eq:thmb_1}`.
- **Counterexample**: `Papers.arxiv_2112_12373.erratum_thm2_omitted_zeta_le_r` (`ErrataBandit.lean`) constructs an instance satisfying all stated hypotheses of Theorem 2 with $T = 1$, $\zeta = 1 > r = 1/4$, where $\mathbb{E}[F(\bar{\mathbf{x}}^{(T)}_{\mathrm{avg}})] - F(\mathbf{x}^*)$ strictly exceeds the right-hand side of `\eqref{eq:thmb_1}`.
- **Formalization resolution**: `thm2_bandit_opt` (`BanditConvergence.lean`) includes the explicit hypothesis `hζr : ζ ≤ r`.

---

### 5. Omitted Initial-Distance Term $\frac{2R}{a\sqrt{T}}$ in Theorem 2 Constraint Bound `\eqref{eq:thmb_2}`

- **Source location**: `thr_result_bandit.tex` lines 12–16 (`\eqref{eq:thmb_2}` in Theorem 2) vs. `proof_bandit.tex` lines 327–336.
- **Note**: In `proof_bandit.tex` line 327, taking the square root of $\frac{4R^2}{\eta^2} + \cdots$ correctly produces the leading term $\frac{2R}{\eta}$ for $\mathbb{E}[\sum_{t=1}^T g_{ij}(\mathbf{x}_i^{(t)}, \mathbf{x}_j^{(t)})]$. Dividing by $T$ and substituting $\eta = a / \sqrt{T}$ yields $\frac{2R}{\eta T} = \frac{2R}{a\sqrt{T}}$ (matching the analogous term $\frac{2R}{a\sqrt{T}}$ retained in Theorem 1's constraint bound `\eqref{eq:thm_2}`, `thr_result_sample.tex` line 25), but this summand was inadvertently omitted when writing lines 333–336 of `proof_bandit.tex` and `\eqref{eq:thmb_2}` of `thr_result_bandit.tex`. Note that the overall asymptotic rate $\mathcal{O}(T^{-1/4})$ is unaffected because $\frac{2R}{a\sqrt{T}} = \mathcal{O}(T^{-1/2})$.
- **Counterexample**: `Papers.arxiv_2112_12373.erratum_thm2_omitted_init_term` (`ErrataBandit.lean`) constructs an instance satisfying $\zeta \le r$ and all stated hypotheses of Theorem 2 ($T = 10000$, $a = 10$, $r = 10000$, $R = 20000$, $\zeta = 10^{-4} \le r$) where $\mathbb{E}[g_{ij}(\bar{\mathbf{x}}_{i,\mathrm{avg}}^{(T)}, \bar{\mathbf{x}}_{j,\mathrm{avg}}^{(T)})] \ge 0.9899 > 0.74$, strictly exceeding the unamended right-hand side of `\eqref{eq:thmb_2}` while satisfying the amended bound once $+\frac{2R}{a\sqrt{T}} = 40$ is restored.
- **Formalization resolution**: `thm2_bandit_opt_constr` and `thm2_bandit_opt` (`BanditConvergence.lean`) include the $+ 2 R / (a \sqrt{T})$ term derived in `proof_bandit.tex` line 327.

## Source & Attribution

- **Title**: *Decentralized Multi-Task Stochastic Optimization With Compressed Communications*
- **Author(s)**: Navjot Singh, Xuanyu Cao, Suhas Diggavi, Tamer Basar
- **Copyright**: Copyright © 2021 Navjot Singh, Xuanyu Cao, Suhas Diggavi, Tamer Basar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12373 (`arXiv:2112.12373`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all compiled mathematical assumptions (`A.1`–`A.5`), definitions, algorithms (Algorithms 1 and 2), facts (`Fact 1`–`Fact 5`), lemmas (`Lemma 1`–`Lemma 4`), propositions (`Proposition 1`–`Proposition 2`), and main convergence theorems (`Theorem 1` and `Theorem 2`) in `SCDB_DecMT_arxiv.tex` (`arXiv:2112.12373v1`), strictly inside `namespace Papers.arxiv_2112_12373` over `Mathlib`, `TauCeti`, and `PaperLib`.

- **Non-theorem simulation boundary**: Empirical plots and numerical benchmark curves in `expts.tex` (Figure 1, `plots/*.png`) are simulation figures rather than theorem statements and are not formalized; instead, the paper's underlying decentralized QCQP formulation (`\eqref{eq:qcqp}`) is instantiated concretely (`qcqpWitnessProblem`) as joint non-vacuity witnesses (`qcqpWitnessProblem_joint_witness`, `qcqp_thm1_joint_witness`, `qcqp_thm2_joint_witness`) verifying that all theorem hypotheses hold simultaneously on an intended-domain problem. Un-`\input`ed orphan files (`algo_personalized.tex`, `explore.tex`) outside `\end{document}` are excluded.
- **Compiled-source repairs**: Theorem 2 (`thm2_bandit_opt`) and the directed edge count $m = 2|\mathcal{E}|$ (`dirEdgeCount G`) incorporate the sharp mathematical repairs documented with verified Lean counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents & Main Declarations |
| --- | --- |
| [`Papers/arxiv_2112_12373.lean`](Papers/arxiv_2112_12373/) | Public root umbrella exporting all submodules |
| [`Problem.lean`](Papers/arxiv_2112_12373/Problem.lean) | Directed edges (`DirEdge`, `dirEdgeCount`), compression operators (`CompressionOp`, `IsCompressionOp`, `detScaleComp`, `randCoordComp`), problem & assumptions (`MultiTaskProblem`, `AssumpA1`–`AssumpA5`, `IsFeasible`, `IsOptimal`, `IsRegularProblem`), `fact1_proj_bound`, `fact3_F_diff_bound`, `qcqpWitnessProblem_joint_witness` |
| [`SampleAlgorithm.lean`](Papers/arxiv_2112_12373/SampleAlgorithm.lean) | Sample-feedback infinite-product probability space (`SampleStochasticSource`, `mkCanonicalSampleSource`, `qcqpCanonicalSource`), modified Lagrangian (`modLagrangian`, `primalGradL`, `dualGradL`), Algorithm 1 iterates (`samplePrimalState`, `sampleDualState`, `sampleAvgState`, `sampleRunningAvg`), `fact2_dual_grad_bound`, `fact2_primal_grad_bound`, `lemma2_sample_error_bound` |
| [`SampleConvergence.lean`](Papers/arxiv_2112_12373/SampleConvergence.lean) | `lemma1_sample_saddle_bound`, `sample_error_sum_bound`, `delta_quadratic_interval_bounds`, `thm1_sample_opt_obj`, `thm1_sample_opt_constr`, `thm1_sample_opt`, `qcqp_thm1_joint_witness` |
| [`BanditAlgorithm.lean`](Papers/arxiv_2112_12373/BanditAlgorithm.lean) | Interior shrunk domain (`shrunkSet`), ball-smoothing `fact4_convexOn` / `fact4_hasGradientAt` / `fact4_gradient`, `fact5_cost_diff_sq_bound`, `BanditStochasticSource`, `mkCanonicalBanditSource`, two-point estimator `banditGradEst`, `banditLagrangian`, `banditSurrogate`, Algorithm 2 iterates (`banditPrimalState`, `banditDualState`, `banditAvgState`, `banditRunningAvg`) |
| [`BanditBounds.lean`](Papers/arxiv_2112_12373/BanditBounds.lean) | Step $L^2$/integrability API, `prop1_bandit_grad_bound_i`, `prop1_bandit_grad_bound_ii`, `lemma4_bandit_error_bound`, `sum_bandit_error_bound`, `prop2_bandit_surrogate_eq` |
| [`BanditSaddle.lean`](Papers/arxiv_2112_12373/BanditSaddle.lean) | `lemma3_bandit_saddle_bound`, `bandit_proofb_11_ineq` (chaining Lemma 3, Proposition 2, Proposition 1, and Lemma 4), `norm_banditDualState_le_div`, `bandit_smoothed_lower_bound`, `bandit_smoothed_shrunkOpt_upper_bound`, `bandit_dual_constr_shrunkOpt_bound`, `bandit_proofb_13_ineq` |
| [`BanditConvergence.lean`](Papers/arxiv_2112_12373/BanditConvergence.lean) | `integrable_expectedCost_banditAvgState`, `integrable_constr_banditAvgState`, `thm2_bandit_opt_obj`, `thm2_bandit_opt_constr`, `thm2_bandit_opt`, `qcqp_thm2_joint_witness` |
| [`ErrataSample.lean`](Papers/arxiv_2112_12373/ErrataSample.lean) | Verified counterexamples for undirected vs. directed edge count $m$ (`erratum_m_undirected_fact2b`), the $C^2 := \sqrt{\sum C_{ij}^2}$ typo (`erratum_C_sq_sqrt_typo`), and the extraneous $\mathbf{u}$ factor in ball smoothing (`erratum_bandit_smoothing_extraneous_u`) |
| [`ErrataBandit.lean`](Papers/arxiv_2112_12373/ErrataBandit.lean) | Verified counterexamples for omitted $\zeta \le r$ in Theorem 2 (`erratum_thm2_omitted_zeta_le_r`) and omitted $+\frac{2R}{a\sqrt{T}}$ in Theorem 2's constraint bound (`erratum_thm2_omitted_init_term`) |
