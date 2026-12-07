# Larger Corner-Free Sets from Combinatorial Degenerations (`arXiv:2111.08262v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Larger Corner-Free Sets from Combinatorial Degenerations*
- **Author(s)**: Matthias Christandl, Omar Fawzi, Hoang Ta, Jeroen Zuiddam
- **Copyright**: Matthias Christandl, Omar Fawzi, Hoang Ta and Jeroen Zuiddam
- **Source**: https://arxiv.org/abs/2111.08262 (`arXiv:2111.08262v1`); DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48; Proceedings of 13th Innovations in Theoretical Computer Science Conference (ITCS 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, examples, remarks, and open-problem equivalences in `arXiv:2111.08262v1` strictly
inside `namespace Papers.arxiv_2111_08262`, proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound` only — zero `sorry`, zero external `megatheorem`
axioms, and zero conjecture axioms).

- **Combinatorial degeneration & explicit bounds (`Theorems 3–5, 23, 25–26, 29, 31`)**:
  All weight-slice multinomial estimates, integer-programming characterizations, Bidamon–Meyniel
  acyclic-set characterization (`Theorem 31`), and explicit bounds (`\Theta(H_{\cor,\FF_3}) \ge 7`
  and `\Theta(H_{\cor,\FF_2}) \ge 39^{1/3}`, yielding Theorems 3 and 4) are proved directly.
- **NOF `Eval` complexity & probabilistic bounds (`Theorems 6–7, Prop. 16, Lemmas 17–18, Rem. 20`)**:
  All shift-covering, communication protocol, cap-set, and Bernoulli alteration bounds are proved,
  with Proposition 16 and Corollary 37 carrying the paper's standing finite-abelian /
  non-triviality hypotheses (`n \ge 1`, `|G| \ge 2` for Proposition 16's logarithmic upper bound,
  and `[AddCommGroup G] [Fintype G]` for Corollary 37). Three literal source discrepancies are
  documented with formal counterexamples and repairs in the `## Formalization Notes` section below.
- **Strassen's tightness theorem & induced matching barrier (`Theorems 8, 35–36, Cor. 37`)**:
  Strassen's 1991 tightness characterization (`Theorem 35`) is proved in full under standard Lean
  axioms via empirical type classes, random linear hashing modulo Bertrand primes into Behrend
  `3`-AP-free sets, Gibbs subadditivity, concavity, and compactness attainment, establishing
  `\tilde{Q}_{\mathrm{IM}}(H_{\cor,G}) = |G|^2` (`Corollary 37`) and `|G|^{2n - o(n)}`
  induced matchings (`Theorem 8`).
- **Table 1 small-power computations**:
  All twelve entries of Table 1 (`n = 1, 2, 3`) are proved in full: `\alpha = Q_{\mathrm{IM}} = 2, 4, 9`
  on `H_{\capset}^{\boxtimes n}` (`TableCapSet.lean`, `TableCapSetMasks.lean`) and
  `\alpha = Q_{\mathrm{IM}} = 2`, `\alpha = 8 < 9 = Q_{\mathrm{IM}}`,
  `\alpha = 24 < 32 = Q_{\mathrm{IM}}` on `H_{\cor,\FF_2}^{\boxtimes n}` (`TableCornerOneTwo.lean`,
  `TableCornerThree.lean`, `TableCornerThreeIM.lean`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1 Hypergraphs & capacity (Def. 9–12, Prop. 13) | `DirectedHypergraph`, `strongProd`, `strongPow`, `indepNum`, `shannonCapacity`, `tendsto_indepNum_strongPow_rpow` |
| `CornerDefs.lean` | §2.1 Corners, Lem. 14, Ex. 15, Rem. 20, `Eval` | `cornerHypergraph`, `cornerFreeNumber_pi_eq_indepNum_strongPow`, `f2CornerHypergraphFin4`, `multiCornerHypergraph`, `capSetHypergraph`, `evalNOFComplexity` |
| `CombDegeneration.lean` | §2.2 Def. 21, Ex. 22, Thm. 23/5, Def. 24, Eq. (2), Rem. 27 | `IsCombDegeneration`, `shannonCapacity_ge_of_combDegeneration`, `combDegenNum`, `exists_combDegenNum_eq_sSup_ilp`, `exists_counterexample_of_not_isLoopless` |
| `ExplicitBounds.lean` | §2.3 Thm. 25 (`\FF_3`), Thm. 26 (`\FF_2^{\boxtimes 3}`) | `seven_le_shannonCapacity_cornerHypergraph_zmod3`, `rpow_thirtyNine_le_shannonCapacity_cornerHypergraph_zmod2` |
| `AcyclicMethod.lean` | §2.4 Def. 28, Thm. 29, Lem. 30, Thm. 31 | `DirectedHypergraph.assocDigraph`, `IsAcyclicSet`, `shannonCapacity_ge_of_isAcyclicSet`, `tfae_shannonCapacity_eq_card_combDegen_isAcyclic`, `exists_counterexample_thm27_of_not_isLoopless` |
| `CornerNOF.lean` | §1.1 Prob. 1–2, §1.3 Thm. 6–7, §2.1–2.2 Prop. 16, Lem. 17–18, Prop. 19, Rem. 20 | `prop12_coloring_indep_set`, `lemma13_corner_nof_eval`, `tfae_problem1_zmodTwo`, `tfae_problem2_eval_corner_shannon`, `lem14_cap_sets_corners`, `thm4_prob_intro`, `thm5_prob_higher_intro`, `exists_counterexample_lem14_charTwo`, `exists_counterexample_rem16_missing_k` |
| `IntroBounds.lean` | §1.3 Thm. 3–4, §2.3 L1278–1279, L1325 | `thm1_f2_intro`, `thm2_f3_intro` |
| `TensorMethods.lean` | §3.1 Tensor restriction, Ex. 32, subrank, rank, slice rank | `CoordRestrictsTo`, `coordRestrictsTo_example28`, `arraySubrank`, `arrayRank`, `kSliceRank`, `asympSubrank_le_asympSliceRank` |
| `InducedMatchings.lean` | §3.2 Induced matchings & Lem. 33 | `IsInducedMatching`, `inducedMatchingNum`, `supportPow`, `asympInducedMatchingNum`, `shannonCapacity_le_asympInducedMatchingNum_and_le_asympSubrank` |
| `TableCapSet.lean`, `TableCapSetMasks.lean` | §1.3 Table 1 (`H_{\capset}^{\boxtimes n}`, `n = 1, 2, 3`) | `indepNum_capSetHypergraph_strongPow_one`, `inducedMatchingNum_capSetHypergraph_strongPow_two`, `indepNum_capSetHypergraph_strongPow_three`, `inducedMatchingNum_capSetHypergraph_strongPow_three` |
| `TableCornerOneTwo.lean`, `TableCornerThree.lean`, `TableCornerThreeIM.lean` | §1.3 Table 1 (`H_{\cor,\FF_2}^{\boxtimes n}`, `n = 1, 2, 3`) | `indepNum_cornerHypergraph_ZMod2_strongPow_two`, `inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two`, `indepNum_cornerHypergraph_ZMod2_strongPow_three`, `inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_three` |
| `TightnessEntropy.lean` | §3.3 Def. 34, entropy toolkit, compactness, Thm. 35 upper bound | `IsTightPi`, `IsTightSet`, `minMarginalEntropyPow`, `exists_eq_sSup_minMarginalEntropyPow`, `asympInducedMatchingNum_le_max_entropy` |
| `StrassenTypes.lean` | §3.3 Method of types, fiber regularity, `ZMod p` subspace bounds | `empType`, `card_empType_lower_bound`, `jointTypeSet`, `card_le_of_zmod_mem_span_two` |
| `StrassenHash.lean` | §3.3 Random linear hashing and pair/triple pruning | `exists_isInducedMatching_card_ge_of_isTightSet` |
| `StrassenLower.lean` | §3.3 Thm. 35 lower bound via Bertrand & Behrend | `minMarginalEntropyPow_le_asympInducedMatchingNum_of_isTightSet` |
| `StrassenTightness.lean` | §3.3 Thm. 35–36, Cor. 37 & §1.3 Thm. 8 | `asympInducedMatchingNum_eq_of_isTightSet`, `isTightSet_cornerHypergraph_adjSupport`, `asympInducedMatchingNum_cornerHypergraph_eq_sq`, `thm6_cor_tight` |

## Formalization Notes

Three minor source discrepancies in `arXiv:2111.08262v1`
(`larger-corner-free-sets-itcs-arxiv.tex`) are resolved with formal counterexamples and sharp
repairs under standard Lean axioms inside `namespace Papers.arxiv_2111_08262`:

1. **Self-loop hyperedges in Definition 9 vs. Theorems 23 and 31**
   (`larger-corner-free-sets-itcs-arxiv.tex:924-928`, `L1201-1203`, `L1224-1270`, `L1749-1754`):
   Definition 9 allows arbitrary `E ⊆ V^k` without excluding constant self-loop hyperedges
   `(v, ..., v) ∈ E`. Because `\Psi = E ∪ {(v, ..., v) : v ∈ V}` absorbs constant diagonal tuples
   into `\Phi`, the one-vertex hypergraph on `Fin 1` with `E = {(0, ..., 0)}` satisfies
   `\Psi \unrhd \Phi` with `S = {0}` and `\beta(H) = 1` (even when `k = 2`), whereas
   `\Theta(H) = 0` and every ILP-feasible solution in Equation (2) has objective `0`.
   Formal counterexamples: `Papers.arxiv_2111_08262.exists_counterexample_of_not_isLoopless`
   (`CombDegeneration.lean`) and `Papers.arxiv_2111_08262.exists_counterexample_thm27_of_not_isLoopless`
   (`AcyclicMethod.lean`). Theorem 23 (`shannonCapacity_ge_of_combDegeneration`), Theorem 31
   (`shannonCapacity_eq_card_iff_isCombDegeneration` / `shannonCapacity_eq_card_iff_isAcyclic`),
   and the ILP equivalence (`exists_combDegenNum_eq_sSup_ilp`) are proved with the explicit
   no-self-loop / `DirectedHypergraph.IsLoopless` hypothesis (satisfied by all corner and cap-set
   hypergraphs in the paper), whereas Theorem 29 (`shannonCapacity_ge_of_isAcyclicSet`) derives
   looplessness on `A` automatically from acyclicity.

2. **Characteristic `p = 2` in Lemma 18** (`larger-corner-free-sets-itcs-arxiv.tex:1060-1072`):
   The paper defines a three-term arithmetic progression as a three-element set
   `{x, x + \lambda, x + 2\lambda}` with `\lambda ≠ 0` and states
   `p^n r_3(\mathbb{F}_p^n) \le r_{\angle}(\mathbb{F}_p^n)` for prime `p` without excluding
   `p = 2`. Over `\mathbb{F}_2^n`, `2\lambda = 0`, so no three-element progression exists
   (`r_3^{\mathrm{lit}}(\mathbb{F}_2^n) = 2^n`), giving `2^n \cdot 2^n = 4^n > r_{\angle}(\mathbb{F}_2^n)`.
   Formal counterexample at `p = 2, n = 1`:
   `Papers.arxiv_2111_08262.exists_counterexample_lem14_charTwo` (`CornerNOF.lean`).
   The sharp theorem `Papers.arxiv_2111_08262.lem14_cap_sets_corners` holds for all odd primes
   `p ≠ 2`, and the general finite-abelian inequality holds under `x + z = 2 y`
   (`Papers.arxiv_2111_08262.card_mul_threeAPFreeNumber_le_cornerFreeNumber`).

3. **Missing exponent factor `k` in Remark 20** (`larger-corner-free-sets-itcs-arxiv.tex:1127`):
   Line 1127 writes `c_{k, \angle}(G^n) \le n k |G|^n \log(|G|) / r_{k, \angle}(G^n)` in the
   upper bound (while the lower bound already has `|G|^{kn}`), omitting the factor `k` in the
   exponent `|G|^{kn}` (since `(G^n)^k` has cardinality `|G|^{kn}` and Proposition 16's covering
   constant carries `|G|^{kn}`). Lines 1125 and 1135 also omit `log_2`/ceiling notation and
   additive constants absorbed into `O(\log n)`.
   Formal counterexample at `k = 3, G = \mathbb{Z}/2\mathbb{Z}`:
   `Papers.arxiv_2111_08262.exists_counterexample_rem16_missing_k` (`CornerNOF.lean`), with
   the repaired `|G|^{kn}` bounds and Theorem 7 proved in
   `Papers.arxiv_2111_08262.card_pow_le_multiCornerFreeNumber_mul_coloring`,
   `Papers.arxiv_2111_08262.multiCornerColoringNumber_covering_upper`,
   `Papers.arxiv_2111_08262.rem16_multiCornerFreeNumber_lower`, and
   `Papers.arxiv_2111_08262.thm5_prob_higher_intro`.
