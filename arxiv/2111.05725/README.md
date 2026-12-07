# On Two Graph Isomorphism Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Baptist Gauci and Jean Paul Zerafa, *"On two graph isomorphism problems"*, `arXiv:2111.05725v1` (2021-11-10).

## Formalization Notes

In Theorem 2.6 (``, `Manuscript.tex` lines 277–284 of `arXiv:2111.05725v1`), the connectedness criterion $\gcd(2n, a, b) = 1$ discussed in the immediately preceding paragraph (`Manuscript.tex` line 275) is used implicitly in the sufficiency proof when partitioning $V(\mathrm{Ci}[2n, \{a, b\}])$ into $q = \gcd(n, k)$ disjoint $a$-coset cycles, but is omitted from conditions (i)–(iii). As shown by the disconnected witness $\mathrm{Ci}[24, \{3, 6\}]$ at $(n, k, a, b) = (12, 3, 3, 6)$ (`counterexample_nonBipartite_circulant_disconnected`), conditions (i)–(iii) alone do not force connectedness when an odd divisor $q \ge 3$ divides $n$, $a$, and $b$. Restoring $\gcd(2n, \gcd(a, b)) = 1$ (or assuming connectedness of $\mathrm{Ci}[2n, \{a, b\}]$) yields an exact equivalence in both the fixed-$k$ and existential-$k$ formulations.

### Source Statement Notes (`arXiv:2111.05725v1`)

This section records one statement discrepancy encountered while formalizing John Baptist Gauci and Jean Paul Zerafa, *"On two graph isomorphism problems"*, `arXiv:2111.05725v1` (`Manuscript.tex`).

### 1. Omitted Connectedness Condition $\gcd(2n, a, b) = 1$ in Sufficiency of ``

- **Source location**: `Manuscript.tex` (`arXiv:2111.05725v1`), Section 2.2.2, lines 275–284 (``) and sufficiency proof (`($\Leftarrow$)`, lines 343–359).
- **Source statement**: For an odd integer $a$ and an even integer $b$ (with standing parameters $n \ge 3$, $1 \le a, b < n$, $a \ne b$), $\mathrm{Ci}[2n, \{a, b\}] \simeq A[n, k]$ if and only if there exists $1 \le k \le n / 2$ such that:
  1. $k$ is odd when $n$ is even;
  2. $\gcd(2n, a) = \gcd(n, k)$; and
  3. $b \gcd(n, k) \equiv \pm 2 \lambda a \pmod{2n}$, where $\lambda$ is the smallest (positive) integer such that $\lambda k \equiv \gcd(n, k) \pmod{n}$.
- **Explanation**: In the paragraph immediately preceding `` (line 275), the authors recall Proposition 1 of Boesch and Tindell (`\cite{boeschtindell}`), namely that $\mathrm{Ci}[2n, \{a, b\}]$ is connected if and only if $\gcd(2n, a, b) = 1$, and invoke connectedness to exclude the case where both $a$ and $b$ are even. Having opposite parity ($a$ odd and $b$ even), however, does not by itself imply $\gcd(2n, a, b) = 1$: any odd divisor $q \ge 3$ dividing $n$, $a$, and $b$ gives $\gcd(2n, a, b) \ge q > 1$. In the sufficiency proof (`($\Leftarrow$)`, lines 343–359), the $q = \gcd(n, k)$ sets $X_i = \{x_{a + ib}, x_{2a + ib}, \dots, x_{pa + ib}\}$ ($i \in \{1, \dots, q\}$) partition $V(\mathrm{Ci}[2n, \{a, b\}])$ into $q$ disjoint $p$-cycles if and only if $b$ generates the quotient modulo $\langle a \rangle$ of order $q = \gcd(2n, a)$, which holds precisely when $\gcd(q, b) = \gcd(2n, a, b) = 1$.
- **Counterexample under all standing assumptions**: Take $(n, k, a, b) = (12, 3, 3, 6)$. Then $n = 12 \ge 3$, $1 \le k = 3 \le 6 = n / 2$, $1 \le a = 3 < 12$ is odd, $1 \le b = 6 < 12$ is even, and $a \ne b$. Here $\gcd(12, 3) = 3$, the least positive integer $\lambda$ satisfying $3\lambda \equiv 3 \pmod{12}$ is $\lambda = 1$, and conditions (i)–(iii) hold:
  - (i) $k = 3$ is odd;
  - (ii) $\gcd(24, 3) = 3 = \gcd(12, 3)$;
  - (iii) $b \gcd(12, 3) = 6 \cdot 3 = 18 \equiv -6 = -2 \cdot 1 \cdot 3 \pmod{24}$.
  Yet $\gcd(24, 3, 6) = 3 \ne 1$, so $\mathrm{Ci}[24, \{3, 6\}]$ is disconnected, whereas every accordion graph $A[12, k']$ is connected (`Papers.arxiv_2111_05725.connected_accordionGraph`); therefore $\mathrm{Ci}[24, \{3, 6\}]$ is not isomorphic to $A[12, k']$ for any $k'$. This counterexample is formalized in `Papers.arxiv_2111_05725.counterexample_nonBipartite_circulant_disconnected` (`Papers/arxiv_2111_05725/CirculantIso.lean`).
- **Amended statements**: Restoring $\gcd(2n, \gcd(a, b)) = 1$ alongside conditions (i)–(iii) — or equivalently assuming connectedness of $\mathrm{Ci}[2n, \{a, b\}]$ — makes the characterization exact. Because $k$ appears free on the left-hand side of `` and existentially quantified on the right-hand side (which coincide once $k$ is fixed since $\gcd(n, k) = \gcd(2n, a)$ is odd while distinct isomorphic accordion parameters require $\gcd(n, k) = 2$ by ``), all three formulations are proved in `Papers/arxiv_2111_05725/CirculantIso.lean`:
  - `Papers.arxiv_2111_05725.quarticCirculant_iso_accordionGraph_of_odd_even_iff` (fixed-$k$ equivalence with `Nat.gcd (2 * n) (Nat.gcd a b) = 1`);
  - `Papers.arxiv_2111_05725.exists_accordionGraph_iso_quarticCirculant_of_odd_even_iff` (existential-$k$ equivalence with `Nat.gcd (2 * n) (Nat.gcd a b) = 1`);
  - `Papers.arxiv_2111_05725.quarticCirculant_iso_accordionGraph_of_odd_even_connected_iff` (equivalence for connected `quarticCirculant (2 * n) a b` characterized by conditions (i)–(iii) alone).
  In addition, following `` (`Manuscript.tex` line 80, "the least positive integer"), $\lambda$ in condition (iii) is formalized as the least positive integer $\lambda \ge 1$ satisfying $\lambda k \equiv \gcd(n, k) \pmod{n}$ (`Papers.arxiv_2111_05725.leastCongrPos`).

## Source & Attribution

- **Title**: *On two graph isomorphism problems*
- **Authors**: John Baptist Gauci and Jean Paul Zerafa
- **Copyright**: Copyright © 2021 John Baptist Gauci and Jean Paul Zerafa (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2111.05725 (formalized version: `arXiv:2111.05725v1`, dated 2021-11-10; LaTeX manuscript `Manuscript.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — license summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without representations or warranties of any kind, as set out in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2111_05725.lean` and `Papers/arxiv_2111_05725/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 (including an explicit connectedness condition and counterexample for Theorem 2.6 documented in `## Formalization Notes`).
- **Non-Endorsement Notice**: No endorsement by, sponsorship by, or affiliation with the original authors or copyright holders is implied by this adaptation.

## Mathematical Scope & Carriers

Every definition, remark, figure isomorphism, cited prerequisite result, lemma, main theorem, and corollary in the compiled manuscript `arXiv:2111.05725v1` is formalized and proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero unproven conjecture hypotheses.

All graphs and isomorphisms are modeled directly on `Mathlib`'s `SimpleGraph` and `SimpleGraph.Iso` (`≃g`) inside `namespace Papers.arxiv_2111_05725`:

- **Quartic circulant graphs** $\mathrm{Ci}[m, \{a, b\}]$: `quarticCirculant m a b`, defined on `ZMod m` as `SimpleGraph.circulantGraph {(a : ZMod m), (b : ZMod m)}`, together with `IsCirculantQuartic G` characterizing 4-regular graphs isomorphic to a quartic circulant graph (and shown equivalent to isomorphism with a general `SimpleGraph.circulantGraph S` on `ZMod m` in `isCirculantQuartic_iff_exists_circulantGraph`).
- **Accordion graphs** $A[n, k]$: `accordionGraph n k`, defined on `Fin n ⊕ Fin n` (`Sum.inl` for outer-cycle vertices $\mathcal{U}$ and `Sum.inr` for inner-cycle vertices $\mathcal{V}$) with outer and inner $n$-cycles (`SimpleGraph.cycleGraph n`), vertical spokes $u_i v_i$, and diagonal spokes $u_i v_{(i + k) \bmod n}$.
- **Cartesian products, cycles, and paths**: `SimpleGraph.boxProd` (`□`), `SimpleGraph.cycleGraph`, and `SimpleGraph.pathGraph`, used directly for Bogdanowicz's Cartesian product theorem and the cut-edge deletion / twisted-chord realizations of $A[n, k]$ on $C_{2n/\gcd(n,k)} \square P_{\gcd(n,k)}$.

## Section-to-Module Mapping

| Manuscript Section (`arXiv:2111.05725v1`) | Mathematical Content | Lean 4 Module | Key Declarations (`Papers.arxiv_2111_05725.*`) |
|:--- |:--- |:--- |:--- |
| Section 1 (``) | Quartic circulant graphs $\mathrm{Ci}[2n, \{a, b\}]$, accordion graphs $A[n, k]$, 4-regularity, connectedness | `Papers/arxiv_2111_05725/Defs.lean` | `quarticCirculant`, `IsCirculantQuartic`, `accordionGraph`, `isRegularOfDegree_quarticCirculant`, `isRegularOfDegree_accordionGraph`, `connected_accordionGraph` |
| Section 1 (``, ``) | Realizations of $A[n, k]$ from $C_{n_1} \square P_{n_2}$ ($n_2 > 1$ and $n_2 = 1$) via cut-edge deletion and twisted chord addition; $A[10, 5]$ drawing | `Papers/arxiv_2111_05725/CartesianDrawing.lean` | `accordionCutEdges`, `boxProdIsoAccordionDeleteCutEdges`, `accordionDeleteCutEdges_iso_boxProd`, `boxProdTwistedGraphIsoAccordion`, `cycleAddChordsGraphIsoAccordion`, `boxProdTwistedGraph_four_five_iso_accordion_ten_five` |
| Section 1 (`\cite{bogdanowicz}`, lines 86–93) | Bogdanowicz's criterion for $\mathrm{Ci}[n', \{a_1, a_2\}] \simeq C_{n_1} \square C_{n_2}$ | `Papers/arxiv_2111_05725/CartesianDrawing.lean` | `quarticCirculant_iso_boxProd_cycleGraph_iff` |
| Sections 1–2 (structural invariants) | Directed-edge and vertex 4-cycle multiplicities, edge-factor decompositions, alternating-square factor rigidity, two-factor component counts | `Papers/arxiv_2111_05725/FourCyclesBase.lean`, `Papers/arxiv_2111_05725/FourCycles.lean` | `c4OnEdge`, `c4AtVert`, `IsEdgeFactorDecomp`, `HasAlternatingSquares`, `iso_maps_factors_of_distinct_c4`, `iso_maps_factors_of_alternating_squares`, `singleJumpCirculant`, `accordionCycleSubgraph`, `accordionSpokeSubgraph` |
| Section 2 preliminaries (``, ``, $\psi$) | Bipartiteness of $A[n, k]$, characterization of circulant accordion graphs, bipartite circulant specialization ($k = 2$), reflection automorphism $\psi$ | `Papers/arxiv_2111_05725/Defs.lean`, `Papers/arxiv_2111_05725/CirculantIso.lean` | `isBipartite_accordionGraph_iff`, `accordionSwapIso`, `isCirculantQuartic_accordionGraph_iff`, `isCirculantQuartic_accordionGraph_of_isBipartite_iff` |
| Section 2.1 (`` & Corollary) | Triangle criterion ($k = 1$), necessary and sufficient conditions for $A[n, k_1] \simeq A[n, k_2]$ ($1 \le k_1 < k_2 \le n/2$), partner uniqueness | `Papers/arxiv_2111_05725/AccordionIso.lean` | `cliqueFree_three_accordionGraph_iff`, `cycleGraph_three_isContained_accordionGraph_iff`, `accordionGraph_iso_iff`, `accordionGraph_iso_unique_right`, `accordionGraph_fourteen_four_iso_six`, `accordionGraph_twentytwo_six_iso_eight` |
| Section 2.2 (``, ``) | Heuberger's bipartiteness criterion, Boesch–Tindell's connectedness criterion, bipartite and non-bipartite $\mathrm{Ci}[2n, \{a, b\}] \simeq A[n, k]$ characterizations | `Papers/arxiv_2111_05725/Defs.lean`, `Papers/arxiv_2111_05725/CirculantIso.lean` | `isBipartite_quarticCirculant_iff_of_connected`, `connected_quarticCirculant_two_mul_iff`, `quarticCirculant_iso_accordionGraph_of_odd_odd_iff`, `quarticCirculant_iso_accordionGraph_of_odd_even_iff`, `exists_accordionGraph_iso_quarticCirculant_of_odd_even_iff`, `quarticCirculant_iso_accordionGraph_of_odd_even_connected_iff` |
| Umbrella re-export | Public entry point re-exporting all paper modules | `Papers/arxiv_2111_05725.lean` | All `Papers.arxiv_2111_05725` declarations above |
