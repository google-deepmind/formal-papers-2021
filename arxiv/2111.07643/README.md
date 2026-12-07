# Formalization of *Mean-field models of dynamics on networks via moment closure: an automated procedure* (`arXiv:2111.07643`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`article2col.tex` of Bert Wuyts and Jan Sieber, *"Mean-field models
of dynamics on networks via moment closure: an automated procedure"* (`arXiv:2111.07643`; note that
`SOURCE_LICENSE.txt` stages `arXiv:2111.07643` without a `vN` suffix
and records the initial `2021-11-15` submission date, while `article2col.tex` corresponds to the
revised `2022` e-print matching *Phys. Rev. E* **106**, 054312 (2022)). All Lean declarations reside
in `namespace Papers.arxiv_2111_07643`.

---

### 1. Neighborhood Extension Set Union Index in Section IV and Appendix A-I (`\eqref{eq:nbhdef}`)

- **Source location**: Section IV (`\ref{sec:diff:inv}`, unnumbered display equation
  ``, `article2col.tex`, lines 644–647) and Appendix A-I
  (`\ref{sec:Differential-and}`, `\eqref{eq:nbhdef}`, lines 2070–2073), used in `\eqref{eq:split}`
  (line 2059) and `\eqref{eq:dinvfull1}` / `\eqref{eq:ddtxa}` (lines 623–643, 2098–2108).
- **Note**: The display formula in Section IV (`lines 644–647`) and `\eqref{eq:nbhdef}`
  (`lines 2070–2073`) define the neighborhood extension family `{\cal N}_p^c(x^a)` by taking a
  union over all deletion positions `ℓ ∈ {1, …, m + 1}` whose deletion recovers `x^a` and in which
  `ℓ` is adjacent to node `p`. Summing over that union in `\eqref{eq:split}` includes distinct
  indexings of the same `(m + 1)`-node motif whenever distinct deletion indices yield `x^a`,
  overcounting external neighbor extensions.
- **Formal counterexample**: `counterexample_nbhdef_path3_split_and_dinv`
  (`NeighborhoodErratum.lean`) proves on `G = SimpleGraph.pathGraph 3` with configuration
  `X = ![0, 0, 1]`, edge motif `M = ⟨⊤, ![0, 0]⟩` (`[SS]`), node `p = 1`, state `c = 1`, and SIS
  rates `r = sisRates 1 1` from initial point-mass law `P₀ = δ_X` at `t₀ = 0` that:
  1. `(motifExtSetLiteral M 1 1).card = 4` whereas `(motifExtSet M 1 1).card = 2`;
  2. `∑ M' ∈ motifExtSetLiteral M 1 1, motifCount G X M' = 2` whereas
     `∑ M' ∈ motifExtSet M 1 1, motifCount G X M' = 1`;
  3. the left-hand side of `\eqref{eq:split}` summed over `ι` equals `1`, whereas the literal
     `\eqref{eq:nbhdef}` right-hand side evaluates to `2`; and
  4. the true master-equation derivative of `⟨[SS]⟩` at `t₀ = 0` is `0` (`HasDerivAt ... 0 0`),
     whereas the literal `\eqref{eq:ddtxa}` right-hand side evaluates to a nonzero value (`¬ HasDerivAt`).
- **Formalized statement**: Fixing the newly appended external neighbor at the canonical slot
  `m + 1` (`Fin.last m` in `0`-based indexing) defines `motifExtSet M p c` (`MomentIndicators.lean`),
  for which indicator splitting `motifIndic_mul_sum_adj_eq` and the moment-hierarchy ODEs
  `hasDerivAt_expectedMotifCount` and `hasDerivAt_expectedMotifCount_div` (`MomentHierarchy.lean`)
  hold identically for all finite graphs and reaction rates.

---

### 2. Regularity vs. Out-Motif Extension Uniformity in Section V (`\eqref{eq:cons2}`) and Appendix A-I (`\eqref{eq:alginv2}`)

- **Source location**: Section V (`\ref{sec:alg:iv}`, `\eqref{eq:cons2}`, `article2col.tex`,
  lines 717–721) and Appendix A-I (`\ref{sec:Conservation-equations}`, `\eqref{eq:alginv2}`, lines
  2128–2137).
- **Note**: Equations `\eqref{eq:cons2}` and `\eqref{eq:alginv2}` state that if vertex
  degrees are constant (`κ_i = κ`) and node `ℓ` is a stub (degree-`1` leaf) of `M`, then summing
  `[[x^a_{ℓ ↦ k}]]` over `k ∈ {1, …, n}` equals `[[x^a_{ℓ ↦ ∅}]]` (equivalently, deterministic stub
  sums equal `([a] / [a_{ℓ ↦ ∅}]) [x^a_{ℓ ↦ ∅}]`). Degree regularity alone ensures constant
  extensions for `K₂ → K₁`, and regularity plus triangle-freeness ensures constant extensions
  (`κ - 1`) for `P₃ → K₂`, but induced cycles of length `≤ m` make out-motif extension counts
  depend on the embedding of the `(m - 1)`-node base motif:
  1. On a `3`-regular graph with triangles, edges inside triangles have fewer `P₃` extensions than
     bridge edges.
  2. Even on a connected, `4`-regular, triangle-free, vertex-transitive periodic square lattice
     (`torusGrid L`, `5 ≤ L`), straight `P₃` embeddings have `3` extensions to `P₄`
     (`torusGrid_straightP3_extCount`) while bent `P₃` embeddings have `2` extensions to `P₄`
     (`torusGrid_bentP3_extCount`, since the fourth corner closes an induced `C₄`).
- **Formal counterexamples**:
  - `counterexample_alginv2_threeRegular_eight` (`MotifCounterexamples.lean`) exhibits a connected
    `3`-regular `8`-vertex graph `bridgeDiamondsGraph` and labeling `X` on which
    `∑ k, normMotifCount _ X (M.replaceLabel 2 k) ≠ normMotifCount _ X (M.deleteNode 2)`.
  - `counterexample_torusGrid_path4_stub` (`SISSquareLatticeStubs.lean`) exhibits `G = torusGrid 6`
    (connected, `4`-regular, triangle-free) and `X (x, y) = if y = 0 then 0 else 1`, where
    `∑ k, [[000k^{P₄}]] = 36 / 1008 = 1 / 28 ≠ 12 / 432 = 1 / 36 = [[000^{P₃}]]`.
- **Amended statements**:
  - `sum_motifCount_replaceLabel_of_uniform_extensions` and
    `sum_normMotifCount_replaceLabel_of_uniform_extensions` (`MotifConservation.lean`) prove exact
    deterministic conservation whenever `graphExtCount` is constant across occurrences of
    `M.deleteNode ℓ` (in particular `sum_motifCount_edge_stub_regular` for `K₂` on `κ`-regular
    graphs and `sum_motifCount_path3_stub_regular_triangleFree` for `P₃` on `κ`-regular
    triangle-free graphs).
  - `sum_normMotifCount_replaceLabel_of_spatialHom` (`MotifConservation.lean`) proves that expected
    normalized stub conservation `∑ k, ⟨[[x^a_{ℓ ↦ k}]]⟩ = ⟨[[x^a_{ℓ ↦ ∅}]]⟩` holds on arbitrary
    graphs under spatial homogeneity (`IsSpatiallyHomogeneous`).
  - `sum_motifCount_path4_add_cycle4_regular_triangleFree` (`SISSquareLatticeStubs.lean`) proves
    exact deterministic conservation on any `κ`-regular triangle-free graph when `P₄` and `C₄`
    extensions are summed together: `∑ k, ([x^{P₄}_{3 ↦ k}] + [x^{C₄}_{3 ↦ k}]) = (κ - 1) [x^{P₃}]`.

---

### 3. Pair-Product Indexing in Non-Chordal Ad-Hoc Closures `\eqref{eq:dec:nchord}`, `\eqref{eq:dec:moti:nchord}`, and `\eqref{eq:dec:mot:nchord}`

- **Source location**: Section VII.B (`\ref{sec:closuredefbg}`, `\eqref{eq:dec:nchord}`,
  `article2col.tex`, lines 1049–1051) and Section VII.C (`\ref{sec:motifdecomp}`,
  `\eqref{eq:dec:moti:nchord}` at lines 1113–1115 and `\eqref{eq:dec:mot:nchord}` at lines
  1147–1149), compared with Section VII.D Example 3 `\eqref{eq:clstar2}` (`\ref{sec:clex}`, line
  1304) and Appendix A-VI `\eqref{eq:sis:clos:SSSItre}` (`\ref{sec:MF3}`, lines 2623–2629).
- **Note**: In the ad-hoc non-chordal closure denominator:
  1. `\eqref{eq:dec:mot:nchord}` writes `\prod_{j, k}` without `k ≠ j` or `j < k`; including `j = k`
     multiplies the denominator by `\prod_j \langle\llbracket x_{J_j}\rrbracket\rangle`, canceling
     the numerator completely.
  2. `\eqref{eq:dec:nchord}` and `\eqref{eq:dec:moti:nchord}` write ordered pairs `\prod_{j, k ≠ j}`,
     which includes each unordered overlap `J_j ∩ J_k` twice (`(j, k)` and `(k, j)`), squaring the
     overlap denominator relative to the unordered-pair convention used in Section VII.D Example 3
     `\eqref{eq:clstar2}` (line 1304, covering `K_{1,3}` by three `3`-paths with three pairwise
     `2`-node overlaps, not six) and in Appendix A-VI `\eqref{eq:sis:clos:SSSItre}`.
- **Formal counterexamples**:
  - `literal_allPairs_k3_discrepancy` (`ClosureConsistency.lean`) shows on `K₃` with independent
    Bernoulli-`1/2` marginals that including `j = k` gives `(1/4)³ / ((1/4)³ (1/2)⁶) = 64 ≠ 1/8`.
  - `literal_orderedPairs_k13_discrepancy` (`ClosureConsistency.lean`) shows on `starThreeGraph`
    under the exact Markov law `starThreeMarkovDist` that ordered pairs `(j, k ≠ j)` square the
    three edge denominators, giving a value strictly unequal to `starThreeMarkovDist` (whereas the
    unordered `3`-overlap formula `\eqref{eq:clstar2}` is exact: `starThreeMarkovDist_clstar2_exact`
    in `ClosureExamples.lean`).
- **Formalized statement**: Indexing numerator bags `J : ι → Finset W` and unordered overlap bags
  `L : κ → Finset W` directly gives the unique MF1-consistency exponent `consistencyExponent J L`
  (`adHocClosure_eq_mf1_of_product`, `consistencyExponent_unique` in `ClosureConsistency.lean`).

---

### 4. Subgraph Normalization Factor in Triangle MF1 Closure `\eqref{eq:MFtria}`

- **Source location**: Section VII.D, Example 2 (`\ref{sec:clex}`, `\eqref{eq:MFtria}`,
  `article2col.tex`, lines 1273–1275).
- **Note**: Equation `\eqref{eq:MFtria}` writes the normalized triangle moment
  `\langle\llbracket abc^\triangle\rrbracket\rangle` on the left-hand side and the unnormalized
  expression `[K_3] \langle [a]\rangle \langle [b]\rangle \langle [c]\rangle / [K_1]^3` on the
  right-hand side, which retains an extra factor of `[K_3]`.
- **Formal counterexample**: `counterexample_literal_MFtria_complete_three` (`ClosureExamples.lean`)
  evaluates both expressions on `G = ⊤ : SimpleGraph (Fin 3)` (`[K₃] = 6`, `[K₁] = 3`) under the
  deterministic all-`0` distribution: `⟨[[000^△]]⟩ = 1`, whereas `[K₃] ⟨[0]⟩³ / [K₁]³ = 6 ≠ 1`.
- **Amended statements**: `triangle_mf1_normMotif_closure` (`⟨[[abc^△]]⟩ = ⟨[[a]]⟩ ⟨[[b]]⟩ ⟨[[c]]⟩`)
  and `triangle_mf1_unnorm_iff` (`⟨[abc^△]⟩ = [K₃] ⟨[a]⟩ ⟨[b]⟩ ⟨[c]⟩ / [K₁]³` when `[K₃] ≠ 0`, in
  `ClosureExamples.lean`).

---

### 5. Undirected `m`-Chain Count Formula in Appendix A-I and Table A1

- **Source location**: Appendix A-I (`\ref{sec:Conservation-equations}`, `article2col.tex`,
  lines 2147–2150) and Table A1 (`\ref{tab:Number-of-equations}`, line 2178, row `k = 5`, column
  `n_{\mathrm{ch}}`).
- **Note**: Appendix A-I states that each undirected `m`-chain (`m > 1`) with `n` states has
  `\left(\binom{n}{m}\right) = \binom{m + n - 1}{n}` labelings, yielding the cumulative formula
  `n_{\mathrm{ch}} = 2 + \sum_{m=2}^k \binom{m + n - 1}{n}` (specialized to `n = 2` in Table A1).
  First, `\binom{m + n - 1}{n}` (rather than `\binom{m + n - 1}{m}`) swaps `m` and `n` when `n ≠ 2`;
  second, even for `n = 2`, multiset counting identifies all permutations of node states rather than
  orbits of `Fin m → Fin n` under path reversal (`i ↦ m - 1 - i`). For `n = 2` and `m = 1, 2, 3, 4`,
  path-reversal orbits happen to number `2, 3, 6, 10`, matching `2` and `\binom{m + 1}{2}` for
  `m = 2, 3, 4`, so cumulative totals `2, 5, 11, 21` agree with Table A1. At `m = 5`, however,
  there are `(2^5 + 2^3) / 2 = 20` undirected `5`-chains rather than `\binom{6}{2} = 15` (for
  example, `SISSS` and `SSISS` have the same state counts `(4 S, 1 I)` but are non-isomorphic path
  motifs), giving cumulative `n_{\mathrm{ch}}(5) = 2 + 3 + 6 + 10 + 20 = 41` rather than `36` in
  Table A1.
- **Formal counterexamples**:
  - `undirectedChainCount_two_three_ne_choose` (`MotifCounterexamples.lean`): for `m = 2, n = 3`,
    `undirectedChainCount 2 3 = 6 ≠ 4 = Nat.choose 4 3`.
  - `undirectedChainCount_five_two_ne_choose` (`MotifCounterexamples.lean`): for `m = 5, n = 2`,
    `undirectedChainCount 5 2 = 20 ≠ 15 = Nat.choose 6 2`.
  - `cumChainEqCount_five_two_ne_36` (`SISEquationCounts.lean`): for `n = 2` up to `k = 5`,
    `cumChainEqCount 5 2 = 41`, whereas `2 + ∑ m ∈ Finset.Icc 2 5, Nat.choose (m + 2 - 1) 2 = 36`.
- **Amended statements**: `undirectedChainCount_eq_burnside` (`MotifCounterexamples.lean`) proves
  `2 * undirectedChainCount m n = n ^ m + n ^ ((m + 1) / 2)` for all `m, n`, and
  `cumChainEqCount_two_values` (`SISEquationCounts.lean`) proves cumulative `n = 2` chain counts
  `2, 5, 11, 21, 41` for `k = 1, 2, 3, 4, 5`.

---

### 6. Square-Lattice MF5 Equation Count `37` in Section VIII.A.3 Prose vs. `38` in Table A1

- **Source location**: Section VIII.A.3 (`\ref{sec:mf35}`, `article2col.tex`, line 1618)
  vs. Table A1 (`\ref{tab:Number-of-equations}`, line 2178, row `k = 5`, column `n_{4c}`).
- **Note**: Line 1618 states that the number of equations after elimination with conservation
  relations for MF4 and MF5 on the square lattice is `"respectively 14 and 37"`, whereas Table A1
  (line 2178) lists `n_{4c} = 38` at `k = 5`.
- **Formal resolution**: `orderSquareLatticeEqCount_values`, `cumSquareLatticeEqCount_values`,
  `orderSquareLatticeReduced_values`, `cumSquareLatticeReduced_values`, and
  `cumSquareLatticeReduced_five_ne_37` (`SISEquationCounts.lean`) classify all connected graphs up
  to `5` vertices embedding in `ℤ²`, enumerate all motif isomorphism classes for `n = 2`
  (`2, 3, 6, 24, 78`, cumulative `113` matching column `n_4`), construct the exact `ℚ`-linear
  label-sum and stub conservation matrix at each order (`conservationMatrix_faithful`), and prove
  that the remaining independent variable counts per order are `1, 1, 2, 10, 24`, with cumulative
  sum `1 + 1 + 2 + 10 + 24 = 38 ≠ 37`, confirming Table A1.

---

### 7. Diamond-Motif Subscripts in Order-3 SIS Equations `\eqref{eq:mf8}` and `\eqref{eq:mf14}`

- **Source location**: Appendix A-II (`\ref{sec:MFSIS3}`, `article2col.tex`,
  `\eqref{eq:mf8}` at lines 2261–2262 and `\eqref{eq:mf14}` at lines 2272–2273), compared with the
  `10 × 28` block matrix `Q₃₄` (`article2col.tex`, lines 2225–2238; row 3 `[SSI]` at line 2229 and
  row 9 `[SII^{\triangle}]` at line 2235, column 15 `[IISS^{\boxslash}]`).
- **Note**: In the matrix `Q₃₄`, row 3 (`[SSI]`, line 2229) and row 9 (`[SII^{\triangle}]`,
  line 2235) place entries `-2\beta` and `+2\beta` in column 15 (`[IISS^{\boxslash}]`, i.e.
  `diamondMotif 0 0 1 1` with one degree-`3` `I`, one degree-`2` `I`, and two `S` nodes). In the
  expanded display equations, however:
  1. `\eqref{eq:mf8}` for `\frac{\mathrm{d}}{\mathrm{d}t}[SSI]` writes `-2\beta[IISI^{\boxslash}]`
     (`3` `I`s, `1` `S`) instead of `-2\beta[IISS^{\boxslash}]` (`2` `I`s, `2` `S`s).
  2. `\eqref{eq:mf14}` for `\frac{\mathrm{d}}{\mathrm{d}t}[SII^{\triangle}]` writes
     `+2\beta[IIIS^{\boxslash}]` (`3` `I`s, `1` `S`, canceling the earlier
     `-2\beta[IIIS^{\boxslash}]` term) instead of `+2\beta[IISS^{\boxslash}]`.
  Infecting the susceptible node in `[SSI]` that is adjacent to both endpoints of the triangle
  produces `[SII^{\triangle}]` precisely from a `2`-`S`, `2`-`I` diamond `[IISS^{\boxslash}]`.
- **Formal counterexamples**: `counterexample_literal_mf8_diamond` and
  `counterexample_literal_mf14_diamond` (`SISOrderThree.lean`) evaluate both equations on the
  canonical 4-vertex `SimpleGraph.diamondGraph` at `t₀ = 0` from initial state `X₀ = ![0, 1, 0, 1]`
  with `β = γ = 1`, showing that `[IISS^{\boxslash}] = 1` while `[IISI^{\boxslash}] =
  [IIIS^{\boxslash}] = 0`, so the display formulas differ from the true CTMC derivatives by `-2`
  and `+2` respectively.
- **Amended statements**: `hasDerivAt_sis_SSI`, `hasDerivAt_sis_SIItr`, and the full 13-equation
  matrix verification `hasDerivAt_sisOrder3Hierarchy` (`SISOrderThree.lean`).

---

### 8. Distance-`D` Chain-Motif Correlation Formula `\eqref{eq:CabDmots}` on Cyclic Graphs

- **Source location**: Appendix A-IV (`\ref{sec:dcorrs}`, `\eqref{eq:CabDmots}`,
  `article2col.tex`, lines 2421–2430), compared with `\eqref{eq:CabD}` and `\eqref{eq:CabDn}`
  (lines 2411–2417).
- **Note**: Appendix A-IV states without a tree/acyclicity restriction that an alternative
  way to write the distance-`D` correlation `\eqref{eq:CabDn}` is the normalized `(D + 1)`-chain
  sum `C_{ab}^D = (\sum_{c_1, \dots, c_{D-1}} \llbracket a c_1 \dots c_{D-1} b \rrbracket) /
  (\llbracket a \rrbracket \llbracket b \rrbracket)` (`\eqref{eq:CabDmots}`), and applies it to the
  square lattice in Figure A3 (`\ref{fig:Steady-state-correlation}`, line 2432). On graphs with
  cycles (such
  as square lattices), `\eqref{eq:CabDmots}` does not equal `\eqref{eq:CabDn}` for `D ≥ 2`: pairs
  at shortest-path distance `D = 2` do not have a uniform number of induced `P₃` paths (`1` path for
  collinear axial pairs vs. `2` paths across a `4`-cycle diagonal), and for `D ≥ 3` an induced
  `P_{D+1}` motif can have endpoints at shortest-path distance strictly smaller than `D`.
- **Formal counterexample**: `counterexample_CabDmots_latSixGraph` (`SISCorrelations.lean`) proves
  on the connected cyclic `2 × 3` square-lattice patch `latSixGraph` at `D = 2` with configuration
  `X = ![1, 0, 0, 0, 1, 0]` (where all denominators are strictly positive: `distPairCount latSixGraph
  2 = 12`, `[P₃] = 20`, and `⟦I⟧ = 1/3`) that `distCorr latSixGraph X 2 1 1 =
  distCorrNorm latSixGraph X 2 1 1 = 3 / 2`, whereas `\eqref{eq:CabDmots}` evaluates to `9 / 10 ≠
  3 / 2`.
- **Formalized statement**: `distCorr_eq_chainSum_of_isAcyclic` (`SISCorrelations.lean`) proves that
  `\eqref{eq:CabDmots}` equals `distCorr G X D a b` (`= distCorrNorm G X D a b`) for all `D ≥ 1`
  whenever `G.IsAcyclic` holds (while for `D = 1`, `distCorr_one_eq_neighborCorr` holds on all
  nonempty finite graphs with `[K₂] = κ N`, `κ ≠ 0`).

---

### 9. Recovery Rate `γ` in `\eqref{eq:SS2homkap}` and Omitted First Coordinate in `\eqref{eq:SS2hetkap}`

- **Source location**: Appendix A-V (`\ref{sec:ss12}`, `article2col.tex`,
  `\eqref{eq:SS2homkap}` at line 2467 and `\eqref{eq:SS2hetkap}` at lines 2482–2483).
- **Note**:
  1. In `\eqref{eq:SS2homkap}`, the homogeneous MF2 endemic steady state writes
     `\llbracket I\rrbracket^* = 1 - \frac{\kappa - 1}{\kappa\beta(\kappa - 1)/\gamma - 1}` with
     general `\gamma > 0`, while the second coordinate prints
     `\llbracket IS\rrbracket^* = \frac{\beta(\kappa - 1) - 1}{\beta(\beta\kappa(\kappa - 1) - 1)}`
     (corresponding to setting `\gamma = 1`). For general `\gamma > 0`, steady-state balance
     `-\gamma\llbracket I\rrbracket^* + \kappa\beta\llbracket IS\rrbracket^* = 0` gives
     `\llbracket IS\rrbracket^* = \frac{\beta(\kappa - 1) - \gamma}{\beta(\kappa\beta(\kappa - 1)/\gamma - 1)}`
     (which reduces to the printed expression only when `\gamma = 1`).
  2. In `\eqref{eq:SS2hetkap}`, the display equation for the heterogeneous MF2 endemic triple
     `(\llbracket I\rrbracket^*, \llbracket II\rrbracket^*, \llbracket IS\rrbracket^*)_2` omits the
     opening parenthesis and the first coordinate `\llbracket I\rrbracket^*`, printing only the two
     pair coordinates `\llbracket II\rrbracket^*, \llbracket IS\rrbracket^*)`.
- **Formal counterexamples**: `counterexample_literal_SS2homkap_gamma_ne_one` and
  `counterexample_SS2hetkap_missing_first_coord` (`SISMFOneTwo.lean`).
- **Amended statements**: `sisHomMF2Endemic`, `sisHomMF2_steadyState_eq_zero`, `sisHomMF2_corrs`,
  `sisHetMF2Root`, `sisHetMF2_steadyState_eq_zero`, and `sisHetMF2_corrs` (`SISMFOneTwo.lean`).

## Source & Attribution

- **Title**: *Mean-field models of dynamics on networks via moment closure: an automated procedure*
- **Author(s)**: Bert Wuyts, Jan Sieber
- **Copyright**: Copyright © 2021 Bert Wuyts, Jan Sieber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07643 (`arXiv:2111.07643v6`; note that `SOURCE_LICENSE.txt` stages `arXiv:2111.07643` without an explicit `vN` suffix and records the initial `2021-11-15` submission date, while `article2col.tex` contains the revised `2022` e-print matching DOI https://doi.org/10.1103/PhysRevE.106.054312, *Physical Review E* **106**, 054312 (2022))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical framework and epidemic case studies of Wuyts and Sieber
(`arXiv:2111.07643`, Sections I–IX and Appendices A-I–A-VIII of `article2col.tex`) in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
megatheorems, and zero assumed open conjectures.

### Scope Boundaries and Explicit Approximation Hypotheses

1. **Exact vs. approximate moment closure**: Sections II–VI and Appendices A-I, A-II, and A-VI
   derive *exact* linear ODEs for expected induced subgraph ("motif") counts from the finite-state
   continuous-time Markov chain master equation (`hasDerivAt_expectedMotifCount`,
   `hasDerivAt_sisOrder3Hierarchy`, `hasDerivAt_sisHomMF2_eliminated`,
   `sisTFMF3_squareLattice_norm_ode`), together with exact algebraic conservation laws and linear
   elimination (`EliminationMap`). Sections VII and VIII.A and Appendix A-VI introduce
   *moment-closure approximations* based on conditional independence beyond graph distance `d` and
   spatial homogeneity. Accordingly, the closure theorems
   (`motif_junctionTree_factorization_of_isDistChordal`,
   `normMotif_junctionTree_factorization_of_spatiallyHomogeneous`) and closed mean-field ODE
   theorems (`hasDerivAt_sisMF1_of_zeroMarkov`, `hasDerivAt_figOverview_right_mf2`,
   `hasDerivAt_sisHomMF2_of_oneMarkov`, `hasDerivAt_sisHetMF2_unnorm_of_oneMarkov`,
   `hasDerivAt_sisHetMF2_of_oneMarkov`, `sisMF3_squareLattice_closed_ode`) take explicit
   `IsGlobalMarkov`, `IsSpatiallyHomogeneous`, nonvanishing-denominator, and (for non-2-chordal
   `C₄` motifs in MF3) ad-hoc `2`-clique cycle-closure hypotheses.
2. **Numerical simulations, missing figure file, and external notebook**:
   - Empirical ODE integrations and stochastic Gillespie/rejection Monte Carlo trajectories in
     Figures 2–4, A2, and A3 (`article2col.tex`, lines 1676–1683, 1719–1727, 1741–1750, 2343–2359,
     and 2432–2448) are numerical illustrations rather than mathematical theorems; the underlying feedback-control and
     conserved-contact-process Markov chains of Appendix A-III (`\ref{sec:feedback}`:
     `feedbackRate`, `conservedContactRate`, `conservedEffectiveBetaTimeAvg`) are formalized
     analytically in `SISFeedbackControl.lean`.
   - The graphic `./closure_examples.pdf` referenced in Appendix A-VIII (`\ref{sec:clexs}`, line
     2673) is absent from the staged arXiv source archive; all worked closure examples in Section
     VII.D (`\ref{sec:clex}`: `P₃`, `K₃` / Kirkwood / Keeling, and `K_{1,3}`) as well as `P₄` and
     `C₄` in Appendix A-VI are formalized directly from the compiled text in `ClosureExamples.lean`
     and `SISMFThree.lean`.
   - Appendix A-VII (`\ref{sec:MFhoeqs}`, line 2636) and Section VIII.A.3 (`\ref{sec:mf35}`)
     delegate explicit closed ODE right-hand sides for MF4 (`14` equations) and MF5 (`38`
     equations) to an external Mathematica notebook; all structural classifications and exact
     `ℚ`-rank conservation reductions up to order `5` from Table A1 (`\ref{tab:Number-of-equations}`)
     and Appendix A-I (`\ref{sec:Conservation-equations}`) are proved in `SISEquationCounts.lean`.

### Shared Upstream Carriers

All definitions and theorems are stated on shared upstream types from `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Graphs, cycles, and Cartesian products**: `SimpleGraph V`, `SimpleGraph.pathGraph`,
  `SimpleGraph.cycleGraph` (`TauCeti.Combinatorics.SimpleGraph.CycleGraph`), `SimpleGraph.boxPower`
  and `SimpleGraph.piBoxProd` (`PaperLib.Combinatorics.SpectralGraph.BoxProduct`).
- **Chordality, `d`-chordality, junction trees, and Markov fields**: `SimpleGraph.IsChordal`,
  `SimpleGraph.diamondGraph`, `SimpleGraph.IsDistChordal`, `SimpleGraph.IsJunctionTree`,
  `SimpleGraph.edgeBagSep`, `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.IsGlobalMarkov`,
  `ProbabilityTheory.cylinderMarginal`, `ProbabilityTheory.diamondMarkovDist`, and
  `ProbabilityTheory.c4RingDist` (`PaperLib.Probability.GraphicalModel.JunctionFactorization`).
- **Continuous-time Markov chains**: `jumpGenerator` and `jumpSemigroup`
  (`PaperLib.Probability.InteractingParticleSystem.JumpGenerator`).

## Section-to-Module Mapping

| Paper Section (`article2col.tex`) | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. I, II (`sec:ds-ct-mc`) & App. A-I (`sec:Differential-and`) | `NetworkCTMC.lean` | `ReactionRates`, `singleFlipRate`, `networkRate`, `probDistAt`, `hasDerivAt_probDistAt_singleFlip`, `hasDerivAt_expectedObs_singleFlip`, `sisRates` |
| Sec. III (`sec:motifs`) & App. A-I (`sec:Differential-and`) | `Motifs.lean` | `Motif`, `graphOccursAt`, `motifOccursAt`, `unlabeledCount`, `motifCount`, `normMotifCount`, `motifCount_congr`, `motifCount_eq_card_aut_mul_orbitCard` |
| Sec. V (`sec:alg:iv`), VII.D & App. A-I (`sec:Conservation-equations`) | `MotifConservation.lean` | `sum_motifCount_eq_unlabeledCount`, `sum_normMotifCount_eq_one`, `sum_motifCount_replaceLabel_of_uniform_extensions`, `sum_motifCount_path3_stub_regular_triangleFree`, `sum_normMotifCount_replaceLabel_of_spatialHom` |
| Sec. V (`sec:alg:iv`) & App. A-I (`sec:Conservation-equations`, Table A1) | `MotifCounterexamples.lean` | `undirectedChainCount_eq_burnside`, `undirectedChainCount_five_two_ne_choose`, `counterexample_alginv2_threeRegular_eight` |
| Sec. IV (`sec:diff:inv`) & App. A-I (`sec:Differential-and`) | `MomentIndicators.lean` | `motifIndic`, `expectedMotifCount`, `expectedNormMotifCount`, `extendMotifLast`, `motifExtSet`, `motifIndic_mul_sum_adj_eq`, `hasDerivAt_expectedMotifIndic` |
| Sec. IV (`sec:diff:inv`) & App. A-I (`sec:Differential-and`) | `MomentHierarchy.lean` | `hasDerivAt_expectedMotifCount`, `hasDerivAt_expectedMotifCount_div`, `expectedMotifCount_congr`, `expectedMotifCount_odeRHS_congr` |
| Sec. IV (`sec:diff:inv`) & App. A-I (`\eqref{eq:nbhdef}`) | `NeighborhoodErratum.lean` | `motifExtSetLiteral`, `motifExtSet_subset_motifExtSetLiteral`, `counterexample_nbhdef_path3_split_and_dinv` |
| Sec. VI (`sec:QE`) & VII (`sec:Closure-scheme`) | `MomentElimination.lean` | `BlockHierarchy`, `hasDerivAt_blockHierarchy`, `EliminationMap`, `hasDerivAt_eliminated`, `hasDerivAt_eliminated_closed` |
| Sec. VII.B–C (`sec:closuredefbg`, `sec:motifdecomp`) | `ClosureDecompositions.lean` | `indepBeyondDist_iff_isGlobalMarkov`, `probDistAt_factorization_of_isDistChordal`, `probDistAt_triangulated_factorization`, `IsSpatiallyHomogeneous`, `motif_junctionTree_factorization_of_isDistChordal`, `normMotif_junctionTree_factorization_of_spatiallyHomogeneous` |
| Sec. VII.B–C (`sec:closuredefbg`, `sec:motifdecomp`, `pt:exactness`) | `ClosureConsistency.lean` | `consistencyExponent`, `adHocClosure_eq_mf1_of_product`, `consistencyExponent_unique`, `literal_allPairs_k3_discrepancy`, `literal_orderedPairs_k13_discrepancy`, `latSixGraph_induce_not_distHereditary`, `not_configCondIndep_c4RingDist_0_2_given_1` |
| Sec. VII.D (`sec:clex`, Examples 1–3) & App. A-VIII | `ClosureExamples.lean` | `path3_normMotif_closure`, `path3_regular_triangleFree_closure`, `path3_er_poisson_closure`, `tendsto_erExpectedCycleCount`, `triangle_mf1_unnorm_iff`, `keeling_kirkwood_closure`, `starThree_normMotif_closure` |
| Sec. IV (`sec:diff:inv`), VIII.A (`sec:MFSIS`) & App. A-II (`sec:MFSIS3`) | `SISMasterODEs.lean` | `hasDerivAt_expectedMotifCount_sisRates`, `hasDerivAt_sis_S`, `hasDerivAt_sis_I`, `hasDerivAt_sis_SS`, `hasDerivAt_sis_IS`, `hasDerivAt_sis_II` |
| Sec. VIII.A (`sec:MFSIS`) & App. A-IV (`sec:dcorrs`) | `SISCorrelations.lean` | `neighborCorr`, `neighborCorrNorm`, `distCorr`, `distCorrNorm`, `distCorr_eq_chainSum_of_isAcyclic`, `counterexample_CabDmots_latSixGraph`, `pathGraph_normMotif_chain_factorization` |
| Fig. 1, Sec. VIII.A.1–2, VIII.B & App. A-V (`sec:ss12`) | `SISMFOneTwo.lean` | `hasDerivAt_sisMF1_of_zeroMarkov`, `sisMF1_steadyStates_iff`, `hasDerivAt_figOverview_right_mf2`, `hasDerivAt_sisHomMF2_of_oneMarkov`, `sisHomMF2_steadyState_eq_zero`, `sisHomMF2_corrs`, `hasDerivAt_sisHetMF2_unnorm_of_oneMarkov`, `hasDerivAt_sisHetMF2_of_oneMarkov`, `sisHetMF2_steadyState_eq_zero`, `sisHetMF2_third_root_inadmissible`, `sisHetMF2_corrs` |
| App. A-II (`sec:MFSIS3`: Order-3 Hierarchy & `Q₃₄`) | `SISOrderThree.lean` | `clockwiseDiamondGraph`, `hasDerivAt_sis_SSS` .. `hasDerivAt_sis_IIItr` (`10` order-3 ODEs), `sisOrder3Q34Matrix` (`10 × 28`), `sisOrder3Hierarchy`, `hasDerivAt_sisOrder3Hierarchy` (`13` equations) |
| App. A-III (`sec:feedback`: Feedback & Contact Process) | `SISFeedbackControl.lean` | `feedbackRate`, `sis_feedback_equilibrium_branch`, `conservedContactRate`, `jumpSemigroup_conservedContactRate_nodeMotif_one`, `conservedContactRate_no_absorbing_state`, `conservedContact_effectiveBeta_balance`, `tendsto_conservedEffectiveBetaTimeAvg_of_tendsto` |
| Sec. VIII.A.3 (`sec:mf35`), App. A-I & Table A1 | `SISEquationCounts.lean` | `cumChainEqCount_two_values`, `numConnectedGraphTypes_values`, `cumMotifEqCount_values`, `cumSquareLatticeEqCount_values`, `conservationMatrix_faithful`, `cumSquareLatticeReduced_values` |
| Sec. V, VIII.B (`sec:Comparison`) & App. A-VI (`sec:MF3`) | `SISSquareLattice.lean` | `torusGrid`, `hypercubicTorus`, `not_isDistChordal_torusGrid_four_mul`, `not_isDistChordal_two_torusGrid_eight`, `torusGrid_unlabeledCount_cycle4`, `torusGrid_unlabeledCount_starThree`, `torusGrid_unlabeledCount_path4` |
| Sec. V (`sec:alg:iv`), VIII.B & App. A-I (`\eqref{eq:alginv2}`) | `SISSquareLatticeStubs.lean` | `torusGrid_straightP3_extCount`, `torusGrid_bentP3_extCount`, `counterexample_torusGrid_path4_stub`, `sum_motifCount_path4_add_cycle4_regular_triangleFree`, `counterexample_path3_heterogeneous_missing_conservation` |
| Sec. VIII.A.3 (`sec:mf35`) & App. A-VI (`sec:MF3`) | `SISMFThree.lean` | `hasDerivAt_sisTFOrder3Hierarchy`, `sis_cons_node` .. `sis_cons_triple_II`, `sisTFMF3_eliminated_ode`, `sisTFMF3_squareLattice_unnorm_ode`, `sisTFMF3_squareLattice_norm_ode`, `isDistChordal_two_pathGraph_four`, `path4_normMotif_closure`, `sisMF3Closures`, `sisMF3_squareLattice_closed_ode` |
