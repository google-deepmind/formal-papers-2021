# Extending Merge Resolution to a Family of Proof Systems (`arXiv:2112.11044`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sravanthi Chede and Anil Shukla, *Extending Merge Resolution to a Family of Proof Systems* (`arXiv:2112.11044`, 2021), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All sound definitions, lemmas, propositions, claims, examples, remarks, and theorems from Sections 2–6 (including soundness and refutational completeness of `MRes-R`, `MRes-M` simulation of `MRes`, linear-time conversion of any `MRes-R` proof into `MRes-T`, and the $2^{n-1}$ lower bound for regular `MRes-R` refutations of $\mathsf{CR}_n$) are proved unconditionally. For Section 5.3 (`eFrege+∀red` simulation of `MRes-T` and `MRes-R`), we formalize a counterexample to the single-bit `Induction 2` case (iii) step (`ind2_oneBit_counterexample`) and establish the exact unconditional equivalence between polynomial simulation of `MRes-T`/`MRes-R` by `eFrege+∀red` and polynomial boundedness of propositional Extended Frege (`PropositionalEFregePolyBounded`), together with unconditional positive simulations for certified, select-isomorphic, and unbounded-size `MRes-T` refutations (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Extending Merge Resolution to a Family of Proof Systems*
- **Author(s)**: Sravanthi Chede, Anil Shukla
- **Copyright**: Copyright © 2021 Sravanthi Chede, Anil Shukla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11044 (`arXiv:2112.11044v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on upstream propositional logic, QBF, and Frege infrastructure from `Cslib` (`Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.QBF`, `Cslib.Logic.PL.Frege`) and `CslibFrontier` (`CslibFrontier.Logics.Propositional.Resolution`, `CslibFrontier.Logics.Propositional.Frege.Resolution`) alongside `Mathlib`. All paper declarations live inside `namespace Papers.arxiv_2112_11044` and are re-exported by [arxiv-2112.11044.lean](Papers/arxiv_2112_11044/).

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2112_11044/Defs.lean) | `PCNF`, partial strategies, consistency (`≃`), union (`∘`), if-else (`⋈`), `StrategyRepr`, `MRes-R`, regularity |
| [Soundness.lean](Papers/arxiv_2112_11044/Soundness.lean) | `lemma_sound`, `MergeMap`, `remark_same_function`, `MResProof`, `theorem_3`, `claim_4`, Examples 1–2 |
| [Completeness.lean](Papers/arxiv_2112_11044/Completeness.lean) | Unconditional refutational completeness of `MRes` and `MRes-R` (`mres_complete`, `mresR_complete`) |
| [MResT.lean](Papers/arxiv_2112_11044/MResT.lean) | `TNode`, `TGraph`, `tGraphRepr`, `hash_truth_table`, `theorem_8`, `prop_mrest_simulates_mres`, Example 3 |
| [CompletionQBF.lean](Papers/arxiv_2112_11044/CompletionQBF.lean) | `CRVar`, `completionQBF`, `completionQBF_isFalse`, verified 26-line regular `MRes-T` witness `cr2_regular_refutation` |
| [LowerBound.lean](Papers/arxiv_2112_11044/LowerBound.lean) | Border subgraph (`S'`, `S`), `CR.claim_7`, `CR.claim_8`, `CR.lemma_6`, `CR.theorem_lb`, `CR.thm_reg_meresr_lower` |
| [EFrege.lean](Papers/arxiv_2112_11044/EFrege.lean) | `EFrege`, `frege_complete_tautology`, `PropositionalEFregePolyBounded`, `EFregeAllRed`, soundness |
| [EFregeTwoBit.lean](Papers/arxiv_2112_11044/EFregeTwoBit.lean) | Two-bit `(d, v)` prefix-respecting extension encoding of shared `T`-DAGs (`buildTwoBitExts`, `eval_twoBit_sound`) |
| [EFregeSimulation.lean](Papers/arxiv_2112_11044/EFregeSimulation.lean) | `HasConsistencyCert`, `theorem_simulation_certified`, unbounded simulation (`efregeAllRed_simulates_mresT_unbounded`) |
| [EFregeBarrier.lean](Papers/arxiv_2112_11044/EFregeBarrier.lean) | 1-bit counterexample (`ind2_oneBit_counterexample`), linear-size barrier QBF `barrierQBF`, `barrierQBF_mresT_refutation` |
| [EFregeProjection.lean](Papers/arxiv_2112_11044/EFregeProjection.lean) | Expansion-Projection Theorem (`efregeAllRed_barrierQBF_to_efrege`) and polynomial simulation predicates |
| [EFregeRelabel.lean](Papers/arxiv_2112_11044/EFregeRelabel.lean) | Variable-relabeling transport and forward barrier (`efrege_polyBounded_of_efregeAllRed_polySimulates_mresT`) |
| [EFregeEquiv.lean](Papers/arxiv_2112_11044/EFregeEquiv.lean) | Gate-CNF converse and exact equivalences for `MRes-T` and `MRes-R` vs. `PropositionalEFregePolyBounded` |
| [EFregeIsoSelect.lean](Papers/arxiv_2112_11044/EFregeIsoSelect.lean) | `TNodeIsoChain` and unconditional polynomial simulation of select-isomorphic `MRes-T` (`efregeAllRed_simulates_isoSelect_mresT`) |

## Paper-to-Lean Coverage

| Source Item (`samplepaper.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §2–3.1 QBFs, strategies, Definitions 1–3 (`L227–452`, ) | `PCNF`, `OptConsistent`, `Strategy.Consistent`, `Strategy.union`, `Strategy.ite` | `Defs.lean` |
| §3.2 Definition of `MRes-R` (`L453–467`) | `StrategyRepr`, `MResRProof`, `MResRRefutation`, `IsRegularOn`, `IsRegular` | `Defs.lean` |
| Lemma 1 (`L472–506`, ) | `mresR_line_sound`, `lemma_sound` | `Soundness.lean` |
| Remark 1 (`L513–516`, ) | `MergeMap`, `MergeMap.Iso`, `remark_same_function` | `Soundness.lean` |
| Theorem 1 (`L517–535`, ) | `MResProof`, `MResRefutation`, `theorem_3` | `Soundness.lean` |
| Claim 1 (`L537–547`, ) | `claim_4`, `mres_complete`, `mresR_complete` | `Soundness.lean`, `Completeness.lean` |
| Examples 1–2 (`L550–620`, , ) | `eg_completeness`, `eg_motivation` | `Soundness.lean` |
| §5.1 `T`-graphs & Fig. 2(a) (`L630–693`) | `TNode`, `TGraph`, `tGraphRepr`, `hash_truth_table`, `MResTRefutation` | `MResT.lean` |
| Example 3 (`L694–725`, ) | `exp_mresT` | `MResT.lean` |
| Theorem 2 (`L739–787`, ) | `mresRToMResT`, `theorem_8` | `MResT.lean` |
| Proposition 1 (`L791–793`, ) | `mresToMResT`, `prop_mrest_simulates_mres` | `MResT.lean` |
| §2.2 & §5.3 `eFrege+∀red` (`L301–314`, `L794–803`) | `EFrege`, `EFregeAllRed`, `EFrege.sound`, `EFregeAllRed.sound` | `EFrege.lean` |
| Induction 1 (`L826–842`, ) | `phase2_forall_red` | `EFregeSimulation.lean` |
| Induction 2 (`L845–874`, ) | `ind2_oneBit_counterexample`, `ind2_oneBit_counterexample_concrete`, `phase1_certified` | `EFregeBarrier.lean`, `EFregeSimulation.lean` |
| Theorem 3 (`L804–907`, ) | `theorem_simulation_certified`, `efregeAllRed_simulates_isoSelect_mresT`, `efregeAllRed_simulates_mresT_unbounded`, `efregeAllRed_polySimulates_mresT_iff_efrege_polyBounded` | `EFregeSimulation.lean`, `EFregeIsoSelect.lean`, `EFregeEquiv.lean` |
| Theorem (`L911–913`, `eFrege+∀red` simulates `MRes-R`) | `efregeAllRed_simulates_mresR_unbounded`, `efregeAllRed_polySimulates_mresR_iff_efrege_polyBounded` | `EFregeSimulation.lean`, `EFregeEquiv.lean` |
| §2.3 & §6 Completion Formulas $\mathsf{CR}_n$ (`L315–329`, `L920–926`) | `CRVar`, `completionQBF`, `completionQBF_wellFormed`, `completionQBF_isFalse`, `cr2_regular_refutation` | `CompletionQBF.lean` |
| Claim 2 / Claim 7 (`L990–1014`, ) | `CR.claim_7`, `CR.claim_7_b` | `LowerBound.lean` |
| Claim 3 / Claim 8 (`L1016–1060`, ) | `CR.claim_8`, `CR.claim_8_b` | `LowerBound.lean` |
| Lemma 2 / Lemma 6 (`L969–987`, ) | `CR.lemma_6` | `LowerBound.lean` |
| Theorem 5 (`L949–966`, ) | `CR.theorem_lb` | `LowerBound.lean` |
| Theorem 6 (`L1062–1064`, ) | `CR.thm_reg_meresr_lower` | `LowerBound.lean` |

## Formalization Notes

1. **Section 5.3 (`Induction 2` case (iii), `samplepaper.tex:872–874`, `Theorem \ref{theorem:simulation}` at `samplepaper.tex:804–907`, and the corollary theorem at `samplepaper.tex:911–913`, `arXiv:2112.11044`)**:
   - **1-bit `Induction 2` counterexample**: In `Induction 2` case (iii) (`samplepaper.tex:872–874`), a single Boolean extension variable $s^u_{i, k}$ is used to encode each `T`-graph node (whose semantics takes values in $\{0, 1, *\}$), and the proof argues that at a `#`-union node $r(u, i) = r(u, j) \# r(u, k)$, the case $s^u_{i, r(u, i)} \neq s^u_{i, r(u, j)}$ only occurs when the entire strategy $T^u_j$ is syntactically the trivial leaf `*`. As witnessed by `Papers.arxiv_2112_11044.ind2_oneBit_counterexample` and `Papers.arxiv_2112_11044.ind2_oneBit_counterexample_concrete` (under standard Lean axioms), for two consistent non-trivial partial strategies $H_1, H_2$ with disjoint non-empty domains ($H_1(\alpha_0) = 0, H_1(\alpha_1) = *$ and $H_2(\alpha_0) = *, H_2(\alpha_1) = 1$), any 1-bit encoding `enc : Option Bool → Bool` separating $0$ and $1$ forces the merged strategy $H_1 \circ H_2$ to disagree with at least one parent on an input where that parent is `*`, even though neither parent is constantly `*`.
   - **Exact proof-complexity characterization**: Switching to a faithful two-bit encoding $(d^u_i, v^u_i)$ (`EFregeTwoBit.lean`) makes every `#`-union consistency check explicit as the propositional formula $d^u_a \to d^u_b \to (v^u_a \leftrightarrow v^u_b)$. Because the `MRes-R` / `MRes-T` resolution rule (`samplepaper.tex:457–465, 745–752`) permits taking the `#`-union of any two semantically consistent strategies without requiring a short proof of consistency, any unsatisfiable propositional CNF $\psi$ on $n$ variables embeds into a linear-size false QBF $\Phi_\psi$ (`barrierQBF n ψ`) that admits a linear-size `MRes-T` refutation (`barrierQBF_mresT_refutation`) while any `eFrege+∀red` refutation of $\Phi_\psi$ projects with linear-plus-polynomial overhead to a propositional `eFrege` refutation of $\psi$ (`efregeAllRed_barrierQBF_to_efrege`). Combining this barrier with a Tseitin gate-CNF converse (`EFregeEquiv.lean`), we prove unconditionally:
     - `Papers.arxiv_2112_11044.efregeAllRed_polySimulates_mresT_iff_efrege_polyBounded`: `EFregeAllRedPolySimulatesMResT ↔ PropositionalEFregePolyBounded`,
     - `Papers.arxiv_2112_11044.efregeAllRed_polySimulates_mresR_iff_efrege_polyBounded`: `EFregeAllRedPolySimulatesMResR ↔ PropositionalEFregePolyBounded`.
     Thus an unconditional polynomial-size simulation of unrestricted `MRes-T` (or `MRes-R`) by `eFrege+∀red` is equivalent to proving propositional Extended Frege polynomially bounded (which would imply $\mathsf{NP} = \mathsf{coNP}$).
   - **Unconditional positive simulations**: Under standard Lean axioms we prove:
     - `Papers.arxiv_2112_11044.theorem_simulation_certified`: polynomial-size `eFrege+∀red` simulation of any `MRes-T` refutation accompanied by propositional `eFrege` consistency certificates at its `#`-union steps;
     - `Papers.arxiv_2112_11044.efregeAllRed_simulates_isoSelect_mresT`: unconditional polynomial-size simulation whenever every `#`-union step is either trivial (`*`) or witnessed by an explicit shared-DAG isomorphism chain (`TNodeIsoChain`), recovering the polynomial simulation of original `MRes`;
     - `Papers.arxiv_2112_11044.efregeAllRed_simulates_mresT_unbounded` and `Papers.arxiv_2112_11044.efregeAllRed_simulates_mresR_unbounded`: unconditional simulation of all valid `MRes-T` and `MRes-R` refutations without polynomial size restriction.
2. **Section 4.2 (`Theorem \ref{theorem_3}`, `samplepaper.tex:517–535`, `arXiv:2112.11044`)**: `theorem_3` establishes exact 1:1 line-count preservation when embedding `MRes` into `MRes-M`, while `prop_mrest_simulates_mres` gives the linear-time shared-DAG simulation in `MRes-T`.
3. **Section 6 (`Lemma \ref{lemma_6}`, `samplepaper.tex:969–987`, `arXiv:2112.11044`)**: The Lean proof of `CR.lemma_6` derives the width lower bound $n - 1 \le \mathrm{width}(C)$ directly from `CR.claim_8` (and its symmetric counterpart `CR.claim_8_b`), because all $n - 1$ distinct $X$-variables guaranteed in $C_2$ survive resolution on the $(A \cup B)$-pivot $a_n$ (or $b_n$) into $C$, avoiding the auxiliary prose remark $x_{nj} \in C_1$ at `samplepaper.tex:980`.
