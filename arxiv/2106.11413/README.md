# A Note on the Interpretation of Distributed Delay Equations (`arXiv:2106.11413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Doldo and Jamol Pender, *"A Note on the Interpretation of Distributed Delay Equations"* (`arXiv:2106.11413v1`, submitted 2021-06-21), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Formalization Notes

None. Every mathematical claim, identity, limit, and model comparison in the compiled source (`distributed_delay.tex`, `arXiv:2106.11413v1`, submitted 2021-06-21) holds under standard regularity hypotheses (nonnegative delay law, continuous initial history on $(-\infty, 0]$ bounded on the past when the delay support is unbounded, and independent identically distributed delay samples).

## Source & Attribution

- **Title**: *A Note on the Interpretation of Distributed Delay Equations*
- **Author(s)**: Philip Doldo, Jamol Pender
- **Copyright**: Copyright © 2021 Philip Doldo, Jamol Pender (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11413 (`arXiv:2106.11413v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, derivations, Strong Law limits, operator-averaging identities, and model-comparison results in Sections 1, 1.1, 1.2, and 2 of `arXiv:2106.11413v1`, formulated universe-polymorphically for trajectories taking values in an arbitrary real Banach space $E$ (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`) under standard Lean axioms:

1. **Sampling DDEs with a random delay (Section 1 & Section 1.1, `SamplingSLLN.lean`)**:
   - Sample-path realizations `randomDelaySol α φ Δ ω` solving $\dot{v}(t) = \alpha \cdot v(t - \Delta(\omega))$ whenever $\Delta(\omega) \ge 0$ (`isConstantDelaySol_randomDelaySol`, `ae_isConstantDelaySol_randomDelaySol`).
   - Empirical $M$-sample solution average `sampledMeanSol α φ Δ M ω t` and Bochner expectation `expectedRandomDelaySol α μ φ t`.
   - Almost-sure Strong Law of Large Numbers convergence $v_{R_M}(\omega, t) \to \mathbb{E}[v_\Delta(t)] = \int v_\delta(t)\,\mathrm{d}\mu(\delta)$ both pointwise (`tendsto_sampledMeanSol_ae`) and simultaneously across all $t \in \mathbb{R}$ on a single full-measure event (`tendsto_sampledMeanSol_forall_ae`) for any i.i.d. delay sequence (`ProbabilityTheory.IsIIDSample`) supported on $[0, \infty)$ and any bounded continuous history $\phi$ on $(-\infty, 0]$.
   - Probability density integral representation $v_R(t) = \int_0^\infty f_\Delta(\delta) \cdot v_\delta(t)\,\mathrm{d}\delta$ for density-induced delay measures and `Dynamics.IsTimeDelayKernel` densities (`expectedRandomDelaySol_eq_pdf_of_density`, `expectedRandomDelaySol_eq_pdf`, `expectedRandomDelaySol_real_eq_pdf`), alongside the deterministic distributed-delay equation $\dot{u}(t) = \alpha \cdot \mathbb{E}[u(t - \Delta)]$ (`distributedDelaySol`, `hasDerivWithinAt_distributedDelaySol_expectation`).

2. **Discrete random delays and multi-delay operator averaging (Section 1.2, `DiscreteMultiDelay.lean`)**:
   - Discrete delay law `discreteDelayMeasure d p` ($\sum_{k=0}^{m-1} p_k \delta_{d_k}$), component constant-delay trajectories (`isConstantDelaySol_component`), and sample-multiplicity counts `sampleCount Δ d k M ω` satisfying $\sum_k M_k(\omega) = M$ (`sum_sampleCount_eq`) and $v_{R_M}(\omega, t) = \sum_k (M_k(\omega)/M) \cdot v_k(t)$ (`sampledMeanSol_eq_sum_sampleCount`).
   - Almost-sure convergence $M_k(\omega)/M \to p_k$ (`tendsto_sampleCount_div_ae`) and simultaneous convergence $v_{R_M}(\omega, t) \to v_R(t) = \sum_k p_k v_k(t)$ (`sampledLimitDiscrete`, `tendsto_sampledMeanSol_discrete_ae`) for arbitrary continuous histories $\phi$ on $(-\infty, 0]$.
   - Right-hand derivative equation $\dot{v}_R(t) = \sum_k p_k \dot{v}_k(t) = \alpha \cdot \sum_k p_k v_k(t - d_k)$ (`hasDerivWithinAt_sampledLimitDiscrete`, `hasDerivWithinAt_sampledLimitDiscrete_factor`) contrasted with the multi-delay equation $\dot{v}_D(t) = \alpha \cdot \sum_k p_k v_D(t - d_k) = \left(\sum_k p_k L_k\right)[v_D](t)$ (`hasDerivWithinAt_distributedDelaySol_discrete`, `hasDerivWithinAt_distributedDelaySol_avgOp`), together with almost-sure convergence of the empirical right-hand-side delay operator `sampledDelayOp` to $\sum_k p_k L_k$ (`tendsto_sampledDelayOp_forall_ae`, `tendsto_sampledDelayOp_distributedDelaySol_ae`).

3. **Strict separation between solution sampling and model sampling (Section 1.2 & Section 2, `ComparisonAndSeparation.lean`)**:
   - Pairwise distinctness $v_{d_0} \ne v_{d_1}$ of deterministic component solutions for distinct nonnegative delays when $\alpha \ne 0$ and $c \ne 0$ (`constantDelaySol_const_ne_of_ne`, `pairwise_ne_constantDelaySol_component`).
   - Exact characterization $v_R = v_D \iff \exists \delta_0 \ge 0,\; \mu = \delta_{\delta_0}$ on any real Banach space for constant nonzero initial history and $\alpha \ne 0$ (`expectedRandomDelaySol_eq_distributedDelaySol_iff`, `exists_pos_expectedRandomDelaySol_ne_distributedDelaySol`), with immediate corollaries for non-degenerate discrete multi-delay distributions (`exists_pos_sampledLimitDiscrete_ne_distributedDelaySol`) and `Dynamics.IsTimeDelayKernel` densities (`exists_pos_expectedRandomDelaySol_ne_distributedDelaySol_of_kernel`).
   - Explicit short-horizon closed forms on $[0, \delta]$ for two-point delays $\{0, \delta\}$ (`sampledLimitDiscrete_twoPoint_eq`, `distributedDelaySol_twoPoint_eq`), pointwise separation at every $t \in (0, \delta]$ (`sampledLimitDiscrete_twoPoint_ne_distributedDelaySol_of_mem_Ioc`), the exact gap $v_R(1) - v_D(1) = (\mathrm{e}^{1/2} - 2)^2 / 2 > 0$ (`sampledLimitDiscrete_sub_distributedDelaySol_at_one`), and the combined product-space benchmark (`twoDelay_model_vs_solution_sampling_benchmark`).

## Reusable Prerequisites Added to `PaperLib`

- `PaperLib.Dynamics.DistributedDelay.MeasureLinear`: point-delay linear operators (`Dynamics.pointDelayOp`), constant-delay and measure-distributed linear DDE solution predicates (`Dynamics.IsConstantDelaySol`, `Dynamics.IsMeasureDelaySol`),linearity, and Volterra integral characterizations.
- `PaperLib.Dynamics.DistributedDelay.BieleckiWellPosedness`: global existence, uniqueness, canonical solution selectors (`Dynamics.measureDelaySol`, `Dynamics.constantDelaySol`), and delay-uniform exponential growth bounds via exponentially weighted Bielecki contraction.
- `PaperLib.Dynamics.DistributedDelay.DelayContinuity`: Dirac, discrete multi-delay, and `Dynamics.IsTimeDelayKernel` specializations, explicit zero-delay and short-horizon formulas, and joint continuity of `(δ, t) ↦ constantDelaySol α δ φ t` on $[0, \infty) \times \mathbb{R}$.
- `PaperLib.Dynamics.DistributedDelay.LaplaceResolvent`: half-line Laplace transforms for $s > |\alpha|$, scalar resolvent formulas, the exact Jensen–resolvent defect identity, and the Dirac characterization of Laplace-transform equality.

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2106_11413.lean` | Root export module re-exporting all formalization modules |
| `Papers/arxiv_2106_11413/SamplingSLLN.lean` | Sections 1 & 1.1: random-delay realizations, empirical sample mean, pointwise & simultaneous SLLN, PDF integrals, distributed-delay equation |
| `Papers/arxiv_2106_11413/DiscreteMultiDelay.lean` | Section 1.2: discrete delay laws, multiplicity counts, proportion SLLN, $v_R$ vs $v_D$ differential equations, RHS operator SLLN |
| `Papers/arxiv_2106_11413/ComparisonAndSeparation.lean` | Sections 1.2 & 2: pairwise component separation, exact non-Dirac characterization $v_R \ne v_D$, short-horizon closed forms, joint benchmark |
| `## Formalization Notes` | Formalization notes and formalization notes (`None.`) |
| `Papers/arxiv_2106_11413/formalization.yaml` | Package metadata (`v0.4`) |
