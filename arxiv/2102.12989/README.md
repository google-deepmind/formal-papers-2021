# Distributed Optimization with Coupling Constraints (`arXiv:2102.12989v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xuyang Wu, He Wang, and Jie Lu, *Distributed Optimization with Coupling Constraints* (`arXiv:2102.12989v1`, 2021).

All definitions, assumptions, constructions, propositions, lemmas, theorems, corollaries, and numerical problem models from the compiled TeX source (`nonseparable_JL08_arxiv.tex`) are formalized in `Papers.arxiv_2102_12989` with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and no external megatheorems.

## Scope and Coverage

- **Problems & Lifted Formulation**: Original coupled problem `(1)`, separated problem `(2)`, trivial separation embedding, underlying interaction graphs (Section 2.2, Cases 1–3) and existence of connected interaction graphs, dimension comparison (Remark 2), Example 1 (Way 1 and Way 2 separations and interaction graph connectivity), and the lifted formulation `(6)` with exact feasibility and optimality equivalence (Section 2.3).
- **Assumptions, Slater Duality & Multiplier Existence**: Communication weight matrix assumption (Assumption 1), Kronecker spectral/range/projection properties `(16)`–`(20)`, consensus projection lower bound, explicit connected-graph weight construction `exists_weightMatrixAssm_of_connected`, problem convexity/smoothness/Lipschitz/Slater assumptions (Assumption 2), convex descent lemma on `dom(h)`, Proposition 1(a)–(e), and existence of geometric multipliers `(47)` via intrinsic Fenchel separation (`exists_isGeometricMultiplier`).
- **IPLUX Algorithm (Centralized & Distributed)**: Step-size parameters and surrogate blocks (Sections 3.1–3.4), P-EXTRA primal-dual equivalence `(21)`–`(25)`, strong convexity and Fenchel-epigraph/coercivity well-posedness of the primal subproblem `(31)`, centralized trajectories (`IsIpluxSeq`), Table I decentralized auxiliary vectors and updates `(32)`–`(42)`, separable `x_i` subproblem `(40)` and closed-form `t_i` update `(42)`, distributed Algorithm 1 (`IsDistIpluxSeq`), exact equivalence with `IsIpluxSeq`, and trajectory existence from arbitrary valid initializations.
- **Lyapunov Descent, Feasibility & `O(1/k)` Convergence**: Matrix/Moore–Penrose lemma (Lemma 3, `(67)`–`(68)`), virtual-queue properties (Lemma 4, `(69)`–`(70)`), one-step surrogate bounds, Lyapunov potential `R(k) ≥ 0`, Lemma 1 (`(43)`), running-average convexity and Lemma 2 (`(44)`–`(46)`), Theorem 1 (`(48)`–`(51)`), and Corollary 1 (`(52)`–`(56)`) for both centralized and distributed IPLUX.
- **Section 5 Numerical Benchmark Models**: Mathematical models `(57)` (smooth quadratic, Section 5.1) and `(58)` (nonsmooth `ℓ₁`, Section 5.2), lower semicontinuity, epigraph convexity, verification of `ProbAssm`, and a joint non-vacuity witness (`nonvacuous_convergence_witness`) inhabiting all assumptions and Corollary 1 simultaneously.
- **Figures & Simulation Plots**: The six PDF figures referenced in the TeX (`network1.pdf`, `network2.pdf`, `graph.pdf`, `feasibility_plot_log.pdf`, `func_error_log.pdf`, `nonsmooth.pdf`) are absent from the source archive. Figure 1 illustrates the explicit 4-agent Example 1 in Sections 2.1–2.2 (`Example1.lean`), Table I is formalized in `DistAlgorithm.lean`, and the random-data MATLAB/CVXPY simulation plots (Figures 2–4) in Section 5 depict empirical trajectories of the formalized benchmark models `(57)`–`(58)` (`NumericalModels.lean`).

## Formalization Notes

- **Lower semicontinuity for primal subproblem attainment**: In Section 3.4, the primal update `(31)` is stated to uniquely determine `y(k+1)` from strong convexity, while Assumption 2 states convexity of `h_i` on its convex effective domain `dom(h_i)` without explicitly imposing lower semicontinuity (closedness). Because a strongly convex function on a non-closed effective domain (for example, the indicator of an open interval) need not attain its infimum, the attainment and trajectory-existence results `existsUnique_isMinOn_ipluxObj`, `exists_isIpluxSeq` (`AlgorithmSequence.lean`), and `exists_isDistIpluxSeq` (`DistAlgorithm.lean`) include the standard convex-analysis regularity hypothesis `hlsc : ∀ i, LowerSemicontinuous (P.h i)`. This hypothesis is not added to Proposition 1, Lemma 1, Lemma 2, Theorem 1, or Corollary 1, which take a valid IPLUX trajectory (`IsIpluxSeq` or `IsDistIpluxSeq`) directly, and `NumericalModels.lean` verifies `LowerSemicontinuous` for both Section 5 benchmark models `(57)`–`(58)`.
- **Standing Lean encodings**: The finite agent index set `V = {1, ..., n}` is encoded with `[Nonempty V]`, and extended real-valued functions `h_i : ℝ^{d_i} → ℝ ∪ {+∞}` are encoded in `EReal` together with the standard non-`-∞` condition (`h_ne_bot`).

## Module Map

Umbrella module: `Papers/arxiv_2102_12989.lean` (exports all 14 modules below).

1. `Papers/arxiv_2102_12989/Spaces.lean` — Componentwise order, `XSpace`, `TSpace`, `YSpace`, `USpace`, `QSpace`, `VSeqSpace`, canonical projections (`yToX`, `yToT`, `mkY`), and `kronOnesT`.
2. `Papers/arxiv_2102_12989/Problem.lean` — `OriginalProblem`, `SeparatedProblem`, `toTrivialSeparated`, `sparseNeighbors`, `sparseGraph`, `IsValidInteractionGraph`, `exists_validInteractionGraph`, `ipluxTotalDim`, and `ipluxUnseparatedTotalDim` (Remark 2).
3. `Papers/arxiv_2102_12989/LiftedProblem.lean` — Lifted problem `(6)` objective/constraints (`liftF`, `liftH`, `liftPhi`, `liftObjReal`, `liftDom`, `liftG`, `denseB`, `denseC`, `sparseB`, `sparseC`), `IsLiftedFeasible`, `liftState`, `liftState_isMinOn`, and `yToX_isMinOn`.
4. `Papers/arxiv_2102_12989/Example1.lean` — Example 1 (`example1Original`, `example1Way1`, `example1Way2`), feasibility equivalences, and connected interaction graph proofs.
5. `Papers/arxiv_2102_12989/WeightMatrix.lean` — Assumption 1 (`WeightMatrixAssm`), `WMat`, `HMat`, Kronecker properties `(16)`–`(20)`, consensus projection bound, and `exists_weightMatrixAssm_of_connected`.
6. `Papers/arxiv_2102_12989/SlaterProperties.lean` — Assumption 2 (`ProbAssm`), descent lemma on `dom(h)`, Proposition 1 (`liftG_lipschitz`, `yStar_isLiftedFeasible`, `yStar_isMinOn`), and geometric multiplier existence `(47)` (`exists_isGeometricMultiplier`).
7. `Papers/arxiv_2102_12989/Algorithm.lean` — `IpluxParams`, `Delta1`–`Delta3`, `tildeDelta2`, `tildeDelta3`, `ipluxSmoothPart`, `ipluxObjReal`, `ipluxObj`, P-EXTRA equivalence `(21)`–`(25)`, and `strongConvexOn_ipluxObjReal`.
8. `Papers/arxiv_2102_12989/AlgorithmSequence.lean` — Primal subproblem `(31)` attainment (`existsUnique_isMinOn_ipluxObj`), `IsIpluxSeq`, invariants, and `exists_isIpluxSeq`.
9. `Papers/arxiv_2102_12989/DistAlgorithm.lean` — Table I and `(32)`–`(42)` (`distRTilde`, `distR`, `distS`, `localXObjReal`, `localTObj`, `localTClosedForm`), Algorithm 1 (`IsDistIpluxSeq`), equivalence with `IsIpluxSeq`, and `exists_isDistIpluxSeq`.
10. `Papers/arxiv_2102_12989/LyapunovLemmas.lean` — `quadNormSq`, Lemma 3 (`(67)`–`(68)`), Lemma 4 (`(69)`–`(70)`), `delta1_sub_le`, `tildeDelta2_sub_le`, and `tildeDelta3_sub_le`.
11. `Papers/arxiv_2102_12989/Lyapunov.lean` — `lyapunovR`, `lyapunovR_nonneg`, `liftObjReal_succ_sub_le_lyapunovR_sub`, and Lemma 1 (`(43)`, `sum_Icc_liftObjReal_sub_le_lyapunovR`).
12. `Papers/arxiv_2102_12989/Feasibility.lean` — `quadNorm` triangle inequalities, running averages (`yBar`, `xBar`, `tBar`), convexity on `dom(h)`, and Lemma 2 (`(44)`–`(46)`, `liftG_yBar_le_div`, `kronOnesT_denseB_yBar_sub_denseC`, `norm_sparseB_yBar_sub_sparseC`).
13. `Papers/arxiv_2102_12989/Convergence.lean` — Rate constants (`convC`, `convVq`, `convVu`, `convVv`, `convRPhi`, `convRPhi'`), Theorem 1 (`(48)`–`(51)`, `convergence_rate_lifted`), and Corollary 1 (`(52)`–`(56)`, `convergence_rate_centralized`, `convergence_rate_dist`).
14. `Papers/arxiv_2102_12989/NumericalModels.lean` — Section 5 benchmark models `(57)`–`(58)` (`NumericalModelData`, `toSmoothProblem`, `toNonsmoothProblem`, `toSmoothProblem_probAssm`, `toNonsmoothProblem_probAssm`), and `nonvacuous_convergence_witness`.

## Source & Attribution

- **Title**: *Distributed Optimization with Coupling Constraints*
- **Author(s)**: Xuyang Wu, He Wang, Jie Lu
- **Copyright**: Copyright © 2021 Xuyang Wu, He Wang, Jie Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12989 (`arXiv:2102.12989v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
