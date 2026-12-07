# Quantum Speedup and Limitations on Matroid Property Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaowei Huang, Jingquan Luo, and Lvzhou Li,
*"Quantum Speedup and Limitations on Matroid Property Problems"* (`arXiv:2111.12900`).

All 14 definitions, 3 facts, and 9 theorems of the compiled paper are formalized in
`namespace Papers.arxiv_2111_12900` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or
megatheorem axioms. Every quantum lower bound and quantum upper bound operates in a single
unified quantum query model (`Cslib.Quantum.run` and `Cslib.Quantum.measureProb`) over the
full `2^n`-bit matroid independence oracle `indepOracle M : Cslib.BitString (2 ^ n)`.

## Source & Attribution

- **Title**: *Quantum Speedup and Limitations on Matroid Property Problems*
- **Author(s)**: Xiaowei Huang, Jingquan Luo, Lvzhou Li
- **Copyright**: Copyright © 2021 Xiaowei Huang, Jingquan Luo, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12900 (`arXiv:2111.12900v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2111_12900.lean` | Root umbrella importing all submodules |
| `Papers/arxiv_2111_12900/Defs.lean` | Matroid definitions (Definitions 1–14), counting invariants, `indepOracle`, and `ComputesWithError` / `ComputesMatroidFunc` / `DecidesMatroidProp` |
| `Papers/arxiv_2111_12900/QuantumTools.lean` | Ambainis's quantum adversary method (Theorem 2), Grover subset search (Theorem 1), oracle negation, state/workspace embeddings, and conditional execution |
| `Papers/arxiv_2111_12900/QuantumComposition.lean` | Coherent sequential and iterative quantum query composition (`seqComp`, `iterComp`) and repeated-stage amplification (`repeatOrStage`) |
| `Papers/arxiv_2111_12900/MatroidFamilies.lean` | Uniform matroids $U_{r,n}$, single-missing-base matroids $A^1_{r,n}$, and two-missing-base matroids $A^2_{r,n}$ with invariant and oracle separation lemmas |
| `Papers/arxiv_2111_12900/PavingAndSimpleMatroids.lean` | Paving characterization (Fact 2), difference-in-string family $\mathcal{M}_A$ (Fact 3 + boundary counterexample & sharp repair), and trivial/loopless adversary families |
| `Papers/arxiv_2111_12900/LowerBounds.lean` | Quantum query lower bounds: Theorems 3, 4, 8, and 9 (lower bounds) |
| `Papers/arxiv_2111_12900/UpperBounds.lean` | Classical and reversible quantum greedy rank (Fact 1), quantum algorithms for uniform (Theorem 5), paving (Theorem 7), and trivial/loopless matroids (Theorem 9) |
| `Papers/arxiv_2111_12900/NoisyBinarySearch.lean` | Monotone girth-threshold encoding, backtracking noisy binary search walk, and causal product-distribution Markov bounds |
| `Papers/arxiv_2111_12900/GirthAlgorithm.lean` | Bounded-error $O(\log n \sqrt{\binom{n}{\lfloor n/2 \rfloor}})$ quantum girth algorithm (Theorem 6) and joint non-vacuity witnesses |

## Source-to-Lean Correspondence

### Definitions (Section 2.1, `main.tex:204-341`)

| Source item (`main.tex`) | Lean declaration(s) | Upstream carrier(s) |
| :--- | :--- | :--- |
| Definition 1: Matroid (`L204-215`, ``) | `Matroid`, `Papers.arxiv_2111_12900.mkFinMatroid` | `Mathlib.Combinatorics.Matroid.Basic` (`Matroid`) |
| Definition 2: Independent / Dependent Set (`L217-220`) | `Matroid.Indep`, `Matroid.Dep` | `Mathlib.Combinatorics.Matroid.Basic` |
| Definition 3: Circuit, Loop, Parallel (`L222-227`) | `Matroid.IsCircuit`, `Matroid.IsLoop`, `Papers.arxiv_2111_12900.IsParallel` | `Mathlib.Combinatorics.Matroid.Loop` |
| Definition 4: Girth (`L229-233`) | `Papers.arxiv_2111_12900.matroidGirth` | `Mathlib.Combinatorics.Matroid.Circuit` |
| Definition 5: Rank (`L235-241`) | `PaperLib.Matroid.rank`, `PaperLib.Matroid.rk`, `Papers.arxiv_2111_12900.rank_eq_max_indep_ncard`, `Papers.arxiv_2111_12900.rk_eq_max_indep_ncard` | `PaperLib.Combinatorics.Matroid.Rank` |
| Definition 6: Base (`L243-251`) | `Matroid.IsBase` | `Mathlib.Combinatorics.Matroid.Basic` |
| Definition 7: Free & Trivial Matroid (`L253-258`, ``) | `Papers.arxiv_2111_12900.IsFreeMatroid`, `Papers.arxiv_2111_12900.IsTrivialMatroid` (+ equivalences to `Matroid.freeOn` / `Matroid.loopyOn`) | `Mathlib.Combinatorics.Matroid.Constructions` |
| Definition 8: Loopless Matroid (`L260-265`, ``) | `Matroid.Loopless`, `Papers.arxiv_2111_12900.loopless_iff_forall_singleton_indep` | `Mathlib.Combinatorics.Matroid.Loop` |
| Definition 9: Uniform Matroid $U_{r,n}$ (`L267-271`) | `Papers.arxiv_2111_12900.IsUniformMatroid`, `Papers.arxiv_2111_12900.uniformMatroid` | `Mathlib.Combinatorics.Matroid.Constructions` (`Matroid.unifOn`) |
| Definition 10: Paving Matroid (`L273-277`) | `Matroid.IsPaving`, `Papers.arxiv_2111_12900.IsUniformMatroid.isPaving` | `PaperLib.Combinatorics.Matroid.Paving` |
| Definition 11: Closure (`L279-285`) | `Matroid.closure`, `Papers.arxiv_2111_12900.closure_eq_setOf_rk_insert` | `Mathlib.Combinatorics.Matroid.Closure`, `PaperLib.Combinatorics.Matroid.Rank` |
| Definition 12: Flat, Hyperplane, Spanning (`L287-294`) | `Matroid.IsFlat`, `Matroid.IsHyperplane`, `Matroid.Spanning`, `Papers.arxiv_2111_12900.isHyperplane_iff_isFlat_rk_add_one` | `PaperLib.Combinatorics.Matroid.Flat` |
| Definition 13: Isomorphic Matroids (`L296-304`) | `Matroid.IsIso` | `Mathlib.Combinatorics.Matroid.Map` |
| Definition 14: Eulerian Matroid (`L306-309`) | `Papers.arxiv_2111_12900.IsEulerianMatroid` | `Mathlib.Combinatorics.Matroid.Circuit` |
| Matroid Representation & Independence Oracle (`L325-341`) | `Papers.arxiv_2111_12900.finsetEquivFin`, `Papers.arxiv_2111_12900.indepOracle`, `Papers.arxiv_2111_12900.circuitCount`, `baseCount`, `flatCount`, `hyperplaneCount`, `maxHyperplaneSize` | `Cslib.Foundations.Data.BitString` |
| Quantum Query Model (`L348-384`) | `Papers.arxiv_2111_12900.ComputesWithError`, `ComputesMatroidFunc`, `DecidesMatroidProp` | `CslibFrontier.Computability.QueryComplexity.Quantum.Search` (`Cslib.Quantum.run`, `measureProb`) |

### Theorems and Facts (`main.tex:404-868`)

| Source item (`main.tex`) | Lean module | Lean declaration(s) |
| :--- | :--- | :--- |
| Theorem 1: Grover Search on Subset $S$ (`L404-410`, ``) | `QuantumTools.lean` | `Papers.arxiv_2111_12900.grover_subset_search` (wrapping `Cslib.Quantum.or_quantum_upper_bound`) |
| Theorem 2: Ambainis's Quantum Adversary Method (`L416-432`, ``) | `QuantumTools.lean` | `Papers.arxiv_2111_12900.ambainis_quantum_adversary_method`, `Papers.arxiv_2111_12900.ambainis_one_vs_many` (extending `Cslib.Quantum.ambainis_adversary_bound` to general finite-valued functions) |
| Theorem 3: Lower Bounds for Girth & Counting (`L449-454`, ``) | `LowerBounds.lean` | `Papers.arxiv_2111_12900.girth_quantum_lower_bound` ($n \ge 2$), `circuitCount_quantum_lower_bound` ($n \ge 3$), `baseCount_quantum_lower_bound` ($n \ge 2$), `flatCount_quantum_lower_bound` ($n \ge 4$), `hyperplaneCount_quantum_lower_bound` ($n \ge 4$), `maxHyperplaneSize_quantum_lower_bound` ($n \ge 2$) |
| Theorem 4: Lower Bounds for Uniform & Eulerian (`L501-506`, ``) | `LowerBounds.lean` | `Papers.arxiv_2111_12900.uniform_quantum_lower_bound` ($n \ge 2$), `Papers.arxiv_2111_12900.eulerian_quantum_lower_bound` ($n \ge 3$) |
| Fact 1: Greedy Algorithm for Rank (`L564-569`, ``) | `UpperBounds.lean` | `Papers.arxiv_2111_12900.fact_computing_rank_classical` (bridging `Cslib.Query.matroidGreedySelect`), `Papers.arxiv_2111_12900.fact_computing_rank_quantum` (exact $n$-query reversible quantum algorithm via `Cslib.Quantum.bitQueryAlg`) |
| Theorem 5: Quantum Algorithm for Uniform Matroids (`L578-583`, ``) | `UpperBounds.lean` | `Papers.arxiv_2111_12900.uniform_quantum_upper_bound` ($\le 18 \sqrt{\binom{n}{\lfloor n/2 \rfloor}}$ queries, error $\le 1/3$) |
| Theorem 6: Quantum Algorithm for Finding Girth (`L634-639`, ``) | `GirthAlgorithm.lean` | `Papers.arxiv_2111_12900.girthQuantumAlg_computes` ($n \ge 1$), `Papers.arxiv_2111_12900.girth_quantum_upper_bound` ($n \ge 2$, $\le 3456 \ln n \sqrt{\binom{n}{\lfloor n/2 \rfloor}}$ queries, error $\le 1/3$) |
| Fact 2: Paving Circuit-to-Dependent-Set Characterization (`L712-717`, ``) | `PavingAndSimpleMatroids.lean` | `Papers.arxiv_2111_12900.exists_dep_ncard_rank_sub_one_of_isCircuit_le`, `Papers.arxiv_2111_12900.isPaving_iff_forall_card_rank_sub_one_indep` |
| Theorem 7: Quantum Algorithm for Paving Matroids (`L723-728`, ``) | `UpperBounds.lean` | `Papers.arxiv_2111_12900.paving_quantum_upper_bound` ($\le 18 \sqrt{\binom{n}{\lfloor n/2 \rfloor}}$ queries, error $\le 1/3$) |
| Fact 3: Difference in Paving/Non-Paving Base Strings (`L774-788`, ``) | `PavingAndSimpleMatroids.lean` | `Papers.arxiv_2111_12900.fact_difference_in_string_combinatorial` (all $1 \le r \le n$), `Papers.arxiv_2111_12900.fact_difference_in_string` (matroid form for $2 \le r < n$; see Formalization Notes for $r \in \{1, n\}$) |
| Theorem 8: Lower Bound for Paving Matroids (`L798-803`, ``) | `LowerBounds.lean` | `Papers.arxiv_2111_12900.paving_quantum_lower_bound` ($n \ge 3$, $\Omega(\sqrt{\binom{n}{\lfloor n/2 \rfloor} / n})$) |
| Theorem 9: Tight $\Theta(\sqrt{n})$ Bounds for Trivial & Loopless (`L850-854`, ``) | `LowerBounds.lean`, `UpperBounds.lean` | `Papers.arxiv_2111_12900.trivial_quantum_lower_bound`, `loopless_quantum_lower_bound`, `trivial_quantum_upper_bound`, `loopless_quantum_upper_bound`, `trivial_and_loopless_quantum_theta` |
| Joint Non-Vacuity Witnesses | `GirthAlgorithm.lean` | `Papers.arxiv_2111_12900.matroid_families_nonvacuity_witness`, `Papers.arxiv_2111_12900.quantum_bounds_joint_nonvacuity_witness` |

## Upstream Libraries Reused

- **Mathlib**: `Mathlib.Combinatorics.Matroid.{Basic,Circuit,Closure,Constructions,Loop,Map}`
- **PaperLib**: `PaperLib.Combinatorics.Matroid.{Rank,Flat,Paving}` (`PaperLib.Matroid.rank`, `PaperLib.Matroid.rk`, `Matroid.IsFlat`, `Matroid.IsHyperplane`, `Matroid.IsPaving`, `Matroid.isPaving_unifOn`)
- **Cslib & CslibFrontier**:
  - `Cslib.Foundations.Data.BitString` (`Cslib.BitString`)
  - `CslibFrontier.Computability.QueryComplexity.Quantum.Search` (`Cslib.Quantum.State`, `Cslib.Quantum.run`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.or_quantum_upper_bound`, `Cslib.Quantum.orRange`)
  - `CslibFrontier.Computability.QueryComplexity.Quantum.Adversary` (`Cslib.Quantum.ambainis_adversary_bound`, `Cslib.Quantum.phaseOracle`, `Cslib.Quantum.queryDifference`)
  - `CslibFrontier.Computability.QueryComplexity.Quantum.BitQuery` (`Cslib.Quantum.bitQueryAlg`, `Cslib.Quantum.run_bitQueryAlg`)
  - `CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy` (`Cslib.Query.matroidGreedySelect`, `Cslib.Query.matroidGreedySelect_isBase`, `Cslib.Query.matroidGreedySelect_queries_eq`)

## Formalization Notes

- **Boundary cases of Fact 3 (`main.tex:774-788`, ``, `arXiv:2111.12900`)**:
  Fact 3 is stated for any integer $r$ with $1 \le r \le n$ and distinct $(r-1)$-element subsets
  $A, C \subseteq V$, asserting that $\mathcal{B}_A = J_r \setminus J_A$ and
  $\mathcal{B}_C = J_r \setminus J_C$ determine matroids $\mathcal{M}_A$ and $\mathcal{M}_C$
  whose $\binom{n}{r}$-bit base encodings share at most one zero entry. At the two boundary
  values $r = 1$ (where $A = \emptyset$ and $J_A = J_1$, so $\mathcal{B}_A = \emptyset$) and
  $r = n$ (where $|J_n| = 1$ and $J_A = J_n$, so $\mathcal{B}_A = \emptyset$), the family
  $\mathcal{B}_A$ is empty and therefore cannot be the collection of bases of any matroid.
  This boundary obstruction is formalized and proved under standard Lean axioms in
  `Papers.arxiv_2111_12900.not_exists_matroid_bases_eq_pavingBaseFamily_of_boundary` together
  with concrete witnesses in `Papers.arxiv_2111_12900.pavingBaseFamily_boundary_witness`.
  The combinatorial intersection bound $|J_A \cap J_C| \le 1$ holds for all $1 \le r \le n$
  (`Papers.arxiv_2111_12900.fact_difference_in_string_combinatorial`), and the full matroid
  statement holds sharply whenever $2 \le r < n$
  (`Papers.arxiv_2111_12900.fact_difference_in_string`). In particular, Theorem 8
  (`Papers.arxiv_2111_12900.paving_quantum_lower_bound`) applies the construction at
  $r = \lfloor n/2 \rfloor + 1$, which satisfies $2 \le r < n$ for all $n \ge 3$, so Theorem 8
  holds unconditionally as stated.

- **Algorithmic realization of Theorem 6 (`main.tex:634-699`, ``, `arXiv:2111.12900`)**:
  Theorem 6 itself holds unconditionally as stated and is proved in
  `Papers.arxiv_2111_12900.girth_quantum_upper_bound` with query count
  $T \le 3456 \ln n \sqrt{\binom{n}{\lfloor n/2 \rfloor}}$ and error probability at most $1/3$.
  Because a direct constant-repetition binary search across $\Theta(\log n)$ rounds has
  cumulative failure probability growing with $\log n$ (and Algorithm 2's pseudocode at
  `main.tex:693` updates `lindex = girth` rather than `girth + 1`), our formalization
  realizes the quantum girth algorithm via backtracking noisy binary search
  (`Papers.arxiv_2111_12900.NoisyBinarySearch`) with $6$-fold constant-repetition Grover
  amplification per stage (`Papers.arxiv_2111_12900.GirthAlgorithm`), preserving the exact
  $O(\log n \sqrt{\binom{n}{\lfloor n/2 \rfloor}})$ query complexity and achieving constant
  two-sided error $\le 1/3$ across all $n \ge 2$.
