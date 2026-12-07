# Parameterized Algorithms for the Steiner Arborescence Problem on a Hypercube

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Parameterized Algorithms for the Steiner Arborescence Problem
on a Hypercube* (`arXiv:2110.02830v1`) in `namespace Papers.arxiv_2110_02830`, exported via
`Papers/arxiv_2110_02830.lean`.

## Source & Attribution

- **Title**: *Parameterized Algorithms for the Steiner Arborescence Problem on a Hypercube*
- **Author(s)**: Sugyani Mahapatra, Manikandan Narayanan, N S Narayanaswamy, Vijayaragunathan Ramamoorthi
- **Copyright**: Copyright © 2021 the authors (open access under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2110.02830 (`arXiv:2110.02830v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The Minimum Steiner Arborescence (MSA) problem on the $m$-dimensional directed hypercube
$\vec{Q}_m$ takes a terminal set $R \subseteq \{0,1\}^m$ (with root $0^m$) and seeks a minimum-cost
out-arborescence in $\vec{Q}_m$ rooted at $0^m$ spanning $R$. This formalization proves all
structural preliminaries, hardness and kernelization results, exact FPT algorithms, and
polynomial-time approximation guarantees from `arXiv:2110.02830` unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on canonical upstream
carriers:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsVertexCover`, `hammingDist`, `Finset`, `Real.log`.
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.HammingGraph` (`hypercubeGraph`).
- **CslibFrontier**:
  - `CslibFrontier.Foundations.Combinatorics.Digraph.Branching` (`Digraph`, `IsOutArborescence`,
    `IsBranching`, `outParentDigraph`).
  - `CslibFrontier.Computability.Complexity.Classes.NP` (`NP`, `NPHard`, `NPComplete`,
    `IsVerifier`).
  - `CslibFrontier.Computability.Complexity.Classes.Time.SampleVerify` (`MultiTapePTM`,
    `DecidesWithBoundedErrorInTime`, `sampleVerifyPTM`).
  - `CslibFrontier.Complexity.Parameterized` & `Kernelization` (`FPT`, `IsKernelization`,
    `HasPolyKernel`).
  - `CslibFrontier.Complexity.Problems.VertexCover` & `BussKernel` (`VertexCoverInstance`,
    `VertexCover.Decision`, `VertexCover.npComplete`, `VertexCover.bussKernel`).
  - `CslibFrontier.Complexity.FineGrained` & `Padding` (`DecidableInExpTime`,
    `decidableInExpTime_of_padded`).
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`
    (`ComputableInPolyTime`, encodings `encPair`, `encList`, `encUnary`, `encBits`, `encBool`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2110_02830.lean` | Public umbrella re-exporting all 13 submodules. |
| `Papers/arxiv_2110_02830/Defs.lean` | Directed hypercube `Q⃗_m`, levels, ancestors, `lca`, `osePath`, `SteinerArborescence`, `optCost`, `optSteinerNodes`, `optPenalty`, `HasAssumption1`, `maxLevel`. |
| `Papers/arxiv_2110_02830/Prelims.lean` | Section 2 results: `obs_lca`, `claim_conflictGraphCondition`, `conflictGraph`, `lemma_vc_cg_relation_{forward,backward}`, `constructSupersets`, `lemma_optCost`, `obs_param_char_penalty`, `obs_param_char_level1_{counterexample,repaired}`, `lemma_q_opt_ge_mvc`, Assumption-1 coordinate reduction, and special cases. |
| `Papers/arxiv_2110_02830/Encoding.lean` | Concrete bitstring encoding `MSAInstance`, `encMSAInstance`, closed-vertex characterization `optCost_le_iff_exists_closed_verts`, decision sets (`MSADecision`, `MSASteinerDecision`, `MSAPenaltyDecision`, `Level2MSADecision`), and `msa_mem_NP`. |
| `Papers/arxiv_2110_02830/Complexity.lean` | Level-2 Vertex Cover equivalence and NP-completeness of all three MSA decision formulations (`msa_npComplete`, `msaSteiner_npComplete`, `msaPenalty_npComplete`). |
| `Papers/arxiv_2110_02830/Level2Kernel.lean` | Exact FPT algorithm (`level2MSA_mem_FPT`) and polynomial kernel (`isKernelization_level2Kernel`, `level2MSA_hasPolyKernel`) for level-2 instances via Buss's kernel. |
| `Papers/arxiv_2110_02830/FptTerminals.lean` | Dreyfus–Wagner dynamic programming over terminal bitmasks, deterministic `O^*(3^r)` time bound (`msa_decidableInExpTime_terminals`), and `thm_r_fpt`. |
| `Papers/arxiv_2110_02830/PenaltyDecomp.lean` | Character-splitting decompositions (`optCost_le_split`, `optCost_eq_split_of_good`, `optCost_eq_split_of_isolated`) and modular uniform sampling bound (`two_mul_bad_mod_lt`). |
| `Papers/arxiv_2110_02830/PenaltyTrial.lean` | Single randomized character-splitting trial `runTrialPad`, zero false positives (`runTrialPad_sound`), and single-trial success probability `> 4^{-q}` (`runTrialPad_prob_gt_four_pow`). |
| `Papers/arxiv_2110_02830/FptPenalty.lean` | Polynomial-time compilation of amplified trials and finite-control fair-coin `MultiTapePTM` proving `thm_q_fpt` with one-sided error `≤ 1/4` and zero false positives. |
| `Papers/arxiv_2110_02830/ApproxQ.lean` | Deterministic polynomial-time `(1 + 2 q_opt)`-approximation algorithm (`qApproxVerts`, `computableInPolyTime_qApproxVerts`, `qApproxVerts_spec`, `thm_q_approx`). |
| `Papers/arxiv_2110_02830/ApproxPHitting.lean` | Four-candidate algorithm (`pApproxExactP0`, `pApproxExactP1`, `pApproxNearAnc`, `pApproxHittingSet`, `pickBetterVerts`, `pApproxVerts`) and candidate cost bounds. |
| `Papers/arxiv_2110_02830/ApproxP.lean` | Master specification `pApproxVerts_spec`, polynomial-time proof `computableInPolyTime_pApproxVerts`, boundary counterexample `thm_p_approx_zero_steiner_counterexample`, sharp `thm_p_approx`, and unconditional `thm_p_approx_all`. |
| `Papers/arxiv_2110_02830/Witnesses.lean` | Unconditional non-degenerate joint-hypothesis witnesses (`witness_triangleTerminals`, `witness_cubeTerminals`, `witness_decision_yes_no`). |

## Paper-to-Lean Correspondence

| Paper Item | Source Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2110_02830.*`) | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Hypercube $\vec{Q}_m$, levels, ancestors | Sec. 2 (L332–381) | `QVertex`, `level`, `directedHypercube`, `IsAncestor`, `ancestors`, `descendants`, `parents`, `children` | `Defs.lean` | Exact |
| Definition (OSE) | Sec. 2 (L382–394) | `osePath`, `osePath_arcs_directed`, `osePath_arcs_length`, `osePath_reachable` | `Defs.lean` | Exact |
| Definition (LCA) | Sec. 2 (L395–403) | `lca`, `lca_isAncestor`, `isAncestor_lca_of_forall`, `lca_min_hammingDist`, `lca_unique` | `Defs.lean`, `Prelims.lean` | Exact |
| Observation 1 (`obs:lca`) | Sec. 2 (L404–413) | `obs_lca`, `optCostFrom_eq_dist_add_optCostFrom_lca` | `Prelims.lean` | Exact |
| Definition (Conflicting Characters) & Claim 1 (`lemma:conflictGraphCondition`) | Sec. 2 (L414–444) | `IsConflicting`, `HasThreeGametes`, `claim_conflictGraphCondition`, `isConflicting_iff_hasThreeGametes` | `Prelims.lean` | Exact |
| Definition (Conflict Graph) & Lemma 1 (`lemma:vc-cg-relation`) | Sec. 2 (L450–487) | `conflictGraph`, `conflictGraph_adj_iff`, `lemma_vc_cg_relation_forward`, `lemma_vc_cg_relation_backward` | `Prelims.lean` | Exact |
| Definition (Superset / Supernode) & Algorithm 1 (`subroutine:superSets`) | Sec. 2 (L489–530) | `superset`, `supernode`, `constructSupersets`, `constructSupersets_spec` | `Prelims.lean` | Exact |
| Assumption 1 (`assump:1`) & coordinate reduction | Sec. 2 (L531–562) | `HasAssumption1`, `lca_eq_zero_of_assumption1`, `hasAssumption1_restrict_active`, `optCost_eq_constOne_add_active` | `Defs.lean`, `Prelims.lean` | Exact |
| Lemma 2 (`lemma:optCost`) | Sec. 2 (L563–588) | `lemma_optCost`, `optSteinerNodes`, `optPenalty` | `Prelims.lean`, `Defs.lean` | Exact |
| Observation 2 (`obs:param-char`) | Sec. 2 (L589–595) | `obs_param_char_penalty`, `obs_param_char_level1_counterexample`, `obs_param_char_level1_repaired` | `Prelims.lean` | Part 2 exact; Part 1 repaired (see Notes) |
| Lemma 3 (`lemma:q-optAndMVC`) | Sec. 2 (L596–613) | `lemma_q_opt_ge_mvc` | `Prelims.lean` | Exact |
| MSA in NP & NP-completeness | Sec. 3 (L614–639) | `msa_mem_NP`, `msa_npComplete`, `msaSteiner_npComplete`, `msaPenalty_npComplete` | `Encoding.lean`, `Complexity.lean` | Exact |
| Claim (unnumbered, `claim:1:2:m-1:hardness`): Level-2 FPT & polynomial kernel | Sec. 1.1 (L217–220), Sec. 3 (L640–650) | `level2_optSteinerNodes_le_iff_exists_vc`, `level2MSA_mem_FPT`, `isKernelization_level2Kernel`, `level2MSA_hasPolyKernel` | `Complexity.lean`, `Level2Kernel.lean` | Exact |
| Special Cases (level-1 / conflict-free) | Sec. 3 (L614–650) | `specialCase1_optCost`, `specialCase2_optCost`, `level1_optCost` | `Prelims.lean` | Exact |
| Theorem 1 (`thm:r:fpt`): FPT in $|R|$ | Sec. 1.1 (L225–232, Table 1) | `msa_decidableInExpTime_terminals`, `thm_r_fpt` | `FptTerminals.lean` | Exact |
| Theorem 2 (`thm:q:fpt`): randomized FPT in $q_{\mathrm{opt}}$ | Sec. 1.1 (L234–244, Table 1) | `runTrialPad_sound`, `runTrialPad_prob_gt_four_pow`, `thm_q_fpt` | `PenaltyTrial.lean`, `FptPenalty.lean` | Exact |
| Theorem 3 (`thm:q:approx`): $(1 + 2 q_{\mathrm{opt}})$-approx | Sec. 1.1 (L246–254, Table 1) | `qApproxVerts`, `computableInPolyTime_qApproxVerts`, `qApproxVerts_spec`, `thm_q_approx` | `ApproxQ.lean` | Exact |
| Theorem 4 (`thm:p:approx`): $(\min(\ell-1, p_{\mathrm{opt}}/2)\cdot\min(\ell, \ln|R|+2))$-approx | Sec. 1.1 (L256–263, Table 1) | `pApproxVerts`, `computableInPolyTime_pApproxVerts`, `pApproxVerts_spec`, `thm_p_approx`, `thm_p_approx_all`, `thm_p_approx_zero_steiner_counterexample` | `ApproxPHitting.lean`, `ApproxP.lean` | Boundary repaired (see Notes) |

## Formalization Notes

1. **Level-1 node lower bound in Observation 2 (`obs:param-char`, `main.tex:589-595`, `arXiv:2110.02830v1`)**:
   The first part of Observation 2 (`obs:param-char`) states that under Assumption 1 every valid
   Steiner arborescence $T$ rooted at $0^m$ contains at least two nodes at level $1$. On the
   2-dimensional instance $R = \{00, 10, 11\} \subseteq \vec{Q}_2$ (which satisfies $0^2 \in R$,
   $m = 2$, $R \setminus \{0^2\} \neq \emptyset$, and Assumption 1), the unique optimal Steiner
   arborescence is the directed path $00 \to 10 \to 11$, which contains only one node at level $1$
   (namely $10$). This counterexample is proved unconditionally under standard Lean axioms in
   `Papers.arxiv_2110_02830.obs_param_char_level1_counterexample`, together with the sharp
   repaired characterization `Papers.arxiv_2110_02830.obs_param_char_level1_repaired` (every
   valid arborescence contains at least one level-1 node whenever $R$ has a non-root terminal, and
   contains at least two level-1 nodes whenever $R$ has no single level-1 common ancestor of
   $R \setminus \{0^m\}$). The second part of Observation 2 (`obs:param-char`, $q_{\mathrm{opt}} = 0$
   if and only if every character is good in an optimal arborescence) holds verbatim and is proved as
   `Papers.arxiv_2110_02830.obs_param_char_penalty`.

2. **Boundary guard in Theorem 4 (`thm:p:approx`, `main.tex:256-263`, `arXiv:2110.02830v1`)**:
   The approximation factor stated in Theorem 4 (`thm:p:approx`) is
   $\min(\ell - 1, p_{\mathrm{opt}} / 2) \cdot \min(\ell, \ln |R| + 2)$, where
   $\ell = \max_{t \in R} \mathrm{level}(t)$. At the boundary regimes $p_{\mathrm{opt}} = 0$
   (e.g., $R_1 = \{00, 10, 11\}$ with $\ell = 2, p_{\mathrm{opt}} = 0, \mathrm{optCost} = 2$) or
   $\ell \le 1$ (e.g., $R_2 = \{00, 10, 01\}$ with $\ell = 1, p_{\mathrm{opt}} = 0,
   \mathrm{optCost} = 2$), the literal expression evaluates to $0$ while $\mathrm{optCost} > 0$,
   so no Steiner arborescence can satisfy the unguarded ratio at these boundary values. This is
   proved under standard Lean axioms in
   `Papers.arxiv_2110_02830.thm_p_approx_zero_steiner_counterexample`. The deterministic
   polynomial-time algorithm `pApproxVerts` achieves exact optimality ($1$-approximation) whenever
   $p_{\mathrm{opt}} \le 1$ or $\ell \le 1$, and satisfies the exact literal ratio of
   Theorem 4 (`thm:p:approx`) whenever $1 \le p_{\mathrm{opt}}$ and $2 \le \ell$
   (`Papers.arxiv_2110_02830.thm_p_approx`), as well as the unconditional bound
   $\max(1, \min(\ell - 1, p_{\mathrm{opt}} / 2) \cdot \min(\ell, \ln |R| + 2)) \cdot
   \mathrm{optCost}$ for all $0^m \in R$ (`Papers.arxiv_2110_02830.thm_p_approx_all`).

3. **Sections 4–5 of `main.tex` (`arXiv:2110.02830v1`)**:
   In the `arXiv:2110.02830v1` manuscript, Section 1.1 and Table 1 state all four main theorems
   (Theorems 1–4: `thm:r:fpt`, `thm:q:fpt`, `thm:q:approx`, `thm:p:approx`) with algorithmic
   summaries, while Sections 4 and 5 contain brief introductory outlines. This formalization
   supplies complete, self-contained, `sorry`-free proofs of all four main theorems under standard
   Lean axioms.
