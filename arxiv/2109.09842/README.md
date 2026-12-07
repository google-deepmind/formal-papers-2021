# Path Homology of Directed Hypergraphs (`arXiv:2109.09842v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuri Muranov, Anna Szczepkowska, and Vladimir Vershinin,
*Path homology of directed hypergraphs*, `arXiv:2109.09842v1`, inside
`namespace Papers.arxiv_2109_09842`.

## Formalization Notes

- **Paper**: Yuri Muranov, Anna Szczepkowska, Vladimir Vershinin, *Path homology of directed hypergraphs*, `arXiv:2109.09842v1` (`main.tex`).

During the Lean 4 formalization in `namespace Papers.arxiv_2109_09842`, five localized statement and calculation discrepancies in `arXiv:2109.09842v1` were identified and accompanied by concrete counterexamples on directed hypergraphs satisfying all standing assumptions of Definition 2.1(ii), together with sharp formal repairs preserving every downstream homology theorem.

---

### 1. Lemma 3.5 (`main.tex`, lines 410–435, ``)

- **Compiled statement**: For every directed hypergraph $G = (V, E)$ and $I_1 = (0 \to 1)$, there is a natural isomorphism of path complexes $\mathfrak{C}(G \mathbin{\square} I_1) \cong [\mathfrak{C}(G)]^{\uparrow}$.
- **Note**: In Definition 2.3 (``), each endpoint set $C \in \mathbf{P}_{01}(G)$ contributes a vertical arrow $C \times \{0\} \to C \times \{1\}$ in $G \mathbin{\square} I_1$. When $C$ contains two distinct vertices $u \ne v$, the elementary $1$-path $((u, 0), (v, 1))$ lies in $\mathfrak{C}^1(G \mathbin{\square} I_1)$, whereas the prism paths $q_k^{\#}$ in $[\mathfrak{C}^1(G)]^{\uparrow}$ step vertically only via $((w, 0), (w, 1))$ at the same vertex $w$. Consequently, $[\mathfrak{C}^1(G)]^{\uparrow} \subseteq \mathfrak{C}^1(G \mathbin{\square} I_1)$ always holds, but equality and abstract isomorphism fail whenever some $C \in \mathbf{P}_{01}(G)$ has cardinality at least $2$.
- **Counterexample in Lean**: `Papers.arxiv_2109_09842.lemma35CounterexampleG` ($V = \mathrm{Fin}\,3$, single arrow $\{0\} \to \{1, 2\}$) has $15$ allowed $1$-paths in $\mathfrak{C}^1(G \mathbin{\square} I_1)$ (`ncard_paths_one_connectiveBoxProd_lemma35CounterexampleG`) versus $13$ allowed $1$-paths in $[\mathfrak{C}^1(G)]^{\uparrow}$ (`ncard_paths_one_cylinder_lemma35CounterexampleG`), so no isomorphism exists between the two path complexes (`isEmpty_iso_connectiveBoxProd_cylinder_lemma35CounterexampleG`).
- **Formalization**: `Papers.arxiv_2109_09842.cylinder_le_connectiveBoxProd` and `Papers.arxiv_2109_09842.cylinderToConnectiveBoxProd` establish the canonical inclusion $[\mathfrak{C}^1(G)]^{\uparrow} \hookrightarrow \mathfrak{C}^1(G \mathbin{\square} I_1)$ for every directed hypergraph $G$; `Papers.arxiv_2109_09842.cylinder_eq_connectiveBoxProd_iff` proves that equality holds if and only if every $C \in \mathbf{P}_{01}(G)$ is a subsingleton; and Theorem 3.6 (`firstConnectivePathHomologyIso_of_homotopyEquiv`) holds unconditionally for all directed hypergraphs via `cylinderToConnectiveBoxProd`.

---

### 2. Example 3.4 at Density $c = 1$, Degree $i = 2$ (`main.tex`, line 387, ``)

- **Compiled statement**: For the $4$-vertex, $6$-arrow directed hypergraph $G$ of Example 3.4 at density $c = 1$, line 387 writes that $\Omega_i = 0$ for $i \ge 2$.
- **Note**: In the $1$-connective digraph $\mathfrak{G}(G)$ ($1$-indexed edges $1 \to 2$, $1 \to 3$, $2 \to 3$, $2 \to 4$, $4 \to 1$), the transitive triangle $1 \to 2$, $2 \to 3$, $1 \to 3$ makes the regular $2$-path $e_{123}$ (`0`-indexed `![0, 1, 2]`) satisfy $\partial(e_{123}) = e_{23} - e_{13} + e_{12} \in \mathcal{R}_1^{\mathrm{reg}}(\mathfrak{C}^1(G))$, so $e_{123} \in \Omega_2(\mathfrak{C}^1(G); \mathbb{R}) \ne 0$.
- **Counterexample and sharp calculation in Lean**: `Papers.arxiv_2109_09842.finrank_omega_two_example34G` proves $\dim_{\mathbb{R}} \Omega_2(\mathfrak{C}^1(\mathrm{example34G}); \mathbb{R}) = 1$ (spanned by `![0, 1, 2]`), while `Papers.arxiv_2109_09842.omega_add_three_example34G_eq_bot` proves $\Omega_{m+3}(\mathfrak{C}^1(\mathrm{example34G}); R) = 0$ for all $m \ge 0$ (i.e. $\Omega_i = 0$ for $i \ge 3$). Since $\partial(e_{123})$ kills the triangle cycle $e_{12} + e_{23} - e_{13}$ while the $3$-cycle $e_{12} + e_{24} + e_{41}$ survives, all stated homology groups $H_0^{\mathbf{c}(1)}(G; \mathbb{R}) \cong H_1^{\mathbf{c}(1)}(G; \mathbb{R}) \cong \mathbb{R}$ and $H_i^{\mathbf{c}(1)}(G; \mathbb{R}) = 0$ for $i \ge 2$ hold exactly as stated (`connectivePathHomology_one_example34G_zero`, `connectivePathHomology_one_example34G_one`, `subsingleton_connectivePathHomology_one_example34G_of_ge_two`).

---

### 3. Example 3.9 Generator Count for $\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(G))$ (`main.tex`, lines 539–556, ``)

- **Compiled statement**: Lines 539–556 display $18$ regular $4$-paths as generators of $\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(G))$ on the directed hypergraph $G$ of Example 3.4.
- **Note**: In addition to those $18$ regular $4$-paths, the two $4$-step paths traversing the directed $3$-cycle $\mathbf{e}_1 = (\{1\} \to \{2\})$, $\mathbf{e}_2 = (\{2\} \to \{3, 4\})$ (or $\mathbf{e}_6 = (\{2\} \to \{4\})$), $\mathbf{e}_3 = (\{4\} \to \{1\})$ — namely $e_{24124}$ (`0`-indexed `![1, 3, 0, 1, 3]`) and $e_{41241}$ (`0`-indexed `![3, 0, 1, 3, 0]`) — are regular bold $4$-paths in $\mathfrak{B}(G)$, giving $20$ basis elements in total.
- **Counterexample and sharp calculation in Lean**: `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_24124` and `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_41241` prove that `![1, 3, 0, 1, 3]` and `![3, 0, 1, 3, 0]` belong to $\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}))$, and `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_four` proves $\dim_{\mathbb{R}} \mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R}) = 20$ (with $\dim_{\mathbb{R}} \mathcal{R}_n^{\mathrm{reg}} = 4, 8, 12, 16$ for $n = 0, 1, 2, 3$). Neither omitted path lies in $\Omega_4$ because their $d_1$-faces begin with $2 \to 1$ (`0`-indexed `1 → 0`) and $4 \to 2$ (`0`-indexed `3 → 1`), which are not edges of $H$; thus $\dim_{\mathbb{R}} \Omega_4 = 8$ (`finrank_omega_bold_example34G_add_three`), all boundary ranks (`finrank_range_and_ker_omegaBoundary_bold_example34G_zero` through `three`), and all bold homology groups (`example39_boldPathHomology_real`) hold as stated.

---

### 4. Example 3.14 Chain-Level Comparison $\Omega_n^{\mathbf{e}(3)}(G)$ vs. $\Omega_n^{\mathbf{e}(2)}(G)$ (`main.tex`, lines 1019–1036, ``)

- **Compiled statement**: On the $6$-vertex directed hypergraph $G$ of Example 3.14, lines 1019–1034 state that $\Omega_n^{\mathbf{e}(3)}(G) = \Omega_n^{\mathbf{e}(2)}(G)$ for all $n \ge 0$ (and in particular $n = 2$). Also, line 1016 prints a typographical superscript $H_i^{\mathbf{e}}(G)$ in place of $H_i^{\mathbf{e}(2)}(G)$ for $i \ge 2$ inside the $q = 2$ paragraph.
- **Note**: On the $6$-vertex hypergraph $\mathfrak{E}(G)$ with hyperedges $\{1, 2\}$, $\{1, 3\}$, $\{2, 4, 6\}$, $\{3, 5\}$, $\{4, 5, 6\}$, the $2$-chain $x = e_{245} - e_{265}$ (`0`-indexed $e_{134} - e_{154}$) has every consecutive pair in an edge of $\mathfrak{E}(G)$ and boundary $\partial x = (e_{45} - e_{65}) + (e_{24} - e_{26}) \in \mathcal{R}_1^{\mathrm{reg}}$ (since the $d_1$-faces $e_{25}$ cancel), so $x \in \Omega_2^{\mathbf{e}(2)}(G) \setminus \Omega_2^{\mathbf{e}(3)}(G)$ because neither $\{2, 4, 5\}$ nor $\{2, 6, 5\}$ is contained in a single hyperedge of $\mathfrak{E}(G)$. Equality $\Omega_n^{\mathbf{e}(3)} = \Omega_n^{\mathbf{e}(2)}$ holds instead after retracting vertex $6$ onto vertex $4$ to obtain the $5$-cycle hypergraph $D_2'$ on $\{1, 2, 3, 4, 5\}$.
- **Counterexample and sharp calculation in Lean**: `Papers.arxiv_2109_09842.example314_omegaTwo_e3_ne_e2` proves $\Omega_2(\mathfrak{H}^3(\mathfrak{E}(\mathrm{example314G})); \mathbb{R}) \ne \Omega_2(\mathfrak{H}^2(\mathfrak{E}(\mathrm{example314G})); \mathbb{R})$. Retracting vertex $6 \mapsto 4$ at both densities (`example314_homotopyEquiv_cycle5 2` and `example314_homotopyEquiv_cycle5 3`) yields the stated homology isomorphism $H_n^{\mathbf{e}(3)}(G; R) \simeq_R H_n^{\mathbf{e}(2)}(G; R)$ for all $n \ge 0$ (`example314_e3_iso_e2`) as well as $H_0^{\mathbf{e}(2)}(G; \mathbb{R}) \cong H_1^{\mathbf{e}(2)}(G; \mathbb{R}) \cong \mathbb{R}$ and $H_i^{\mathbf{e}(2)}(G; \mathbb{R}) = 0$ for $i \ge 2$ (`example314_e2_zero`, `example314_e2_one`, `example314_e2_ge_two`).

---

### 5. Proposition 3.15 Intermediate Hyperedge Inclusion (`main.tex`, lines 1085–1101, ``)

- **Compiled statement**: In the proof of Proposition 3.15, lines 1088 and 1099 write $E_1'' = \{((C \cup D) \times \{1\}, C \cup D, \{0\})\}$ (a typographical $\{0\}$ for $\{1\}$) and assert the hyperedge-set inclusion $E_{01}' \subseteq E_{01}''$ between $\mathfrak{E}(G \mathbin{\square} I_1)$ and the Dörfler–Waller product $\mathfrak{E}(G) \times I$.
- **Note**: In the Dörfler–Waller product $\mathfrak{E}(G) \times I$, hyperedges in $E_{01}''$ satisfy $\mathrm{pr}_1(A) = C \cup D$ for an arrow $C \to D \in E_G$, whereas $E_{01}'$ consists of vertical sets $C \times \{0, 1\}$ with $C \in \mathbf{P}_{01}(G)$ having $\mathrm{pr}_1(C \times \{0, 1\}) = C \subsetneq C \cup D$ (since $C \cap D = \emptyset$ and $D \ne \emptyset$). Thus $C \times \{0, 1\} \in E_{01}'$ is not itself an element of $E_{01}''$, although it is always a subset of $(C \cup D) \times \{0, 1\} \in E_{01}''$.
- **Counterexample and formalized proof in Lean**: `Papers.arxiv_2109_09842.not_edgeSet_boxProd_subset_dorflerWallerProd` disproves $(\mathfrak{E}(G \mathbin{\square} I_1)).\mathrm{edgeSet} \subseteq (\mathfrak{E}(G) \times I).\mathrm{edgeSet}$ on $G = (\{0\} \to \{1\})$ via $\{0\} \times \{0, 1\}$. Using hyperedge refinement (`exists_dorflerWaller_superset_of_mem_boxProd_edgeSet`, where every hyperedge of $\mathfrak{E}(G \mathbin{\square} I_1)$ is contained in a hyperedge of $\mathfrak{E}(G) \times I$), both claims of Proposition 3.15 — the path-complex inclusion $\mathfrak{H}^q(\mathfrak{E}(G \mathbin{\square} I_1)) \le \mathfrak{H}^q(\mathfrak{E}(G) \times I)$ (`hypergraphPathComplex_boxProd_le_dorflerWallerProd`) and strict inequality in general for all $q \ge 2$ (`hypergraphPathComplex_boxProd_lt_dorflerWallerProd_of_two_le`) — hold unconditionally as stated.

## Source & Attribution

- **Title**: *Path homology of directed hypergraphs*
- **Author(s)**: Yuri Muranov, Anna Szczepkowska, Vladimir Vershinin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.09842 (`arXiv:2109.09842v1`); arXiv math.AT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, functors, propositions, lemmas, theorems, examples, and diagram
computations in Sections 2 and 3 of `arXiv:2109.09842v1` are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
conjecture hypotheses. Five localized statement and calculation discrepancies in the compiled
preprint (together with concrete counterexamples and repairs) are recorded in
`## Formalization Notes`.

## Module Map

| Module | Paper Section & Labels | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_09842.lean` | Umbrella export | Public re-export of all modules in `namespace Papers.arxiv_2109_09842` |
| `Papers/arxiv_2109_09842/DirectedHypergraph.lean` | Section 2 (``–``) | Strict hypergraphs (`IsStrictHypergraph`), directed hypergraphs (`DirHypergraph`), morphisms and category `DirHypergraphCat`, box product `DirHypergraph.boxProd`, line digraphs $I_n$, one-step and multi-step homotopies, Proposition 2.5 (`homotopic_iff_exists_lineDigraph`), and homotopy category `HomotopyDirHypergraphCat` |
| `Papers/arxiv_2109_09842/PathComplex.lean` | Section 2 (``) | GLMY path complexes (`PathComplex`), `PathComplexCat`, cylinder `PathComplex.cylinder` and prism chain homotopy (`regPrism`), $\partial^2 = 0$ on $\Omega_*(\Pi; R)$, `pathHomologyFunctor`, and homotopy invariance (`pathHomologyIso_of_homotopyEquiv`) |
| `Papers/arxiv_2109_09842/DigraphHomotopy.lean` | Section 2, Section 3.1, Section 3.4 | Category `LooplessDigraphCat` on `PaperLib`'s `Digraph`, digraph path complex functor `digraphPathComplexFunctor`, homotopy invariance of digraph path homology on `Digraph.boxProd` and `Digraph.orientedPath 2` (`digraphPathHomologyIso_of_homotopyEquiv`) |
| `Papers/arxiv_2109_09842/Connective.lean` | Section 3.1 (``–``) | $k$-connective path complex `connectivePathComplex`, filtration maps, Proposition 3.1 (`connectivePathComplexFunctor`), Example 3.2 (`not_exists_connectivePathComplex_two_hom_example32`), Theorem 3.3 (`firstConnectivePathHomologyIsoDigraph`), Example 3.4 across all densities $k \ge 1$, Lemma 3.5 inclusion/characterization/counterexample, and Theorem 3.6 (`firstConnectivePathHomologyIso_of_homotopyEquiv`, `homotopyConnectiveHomologyFunctor`) |
| `Papers/arxiv_2109_09842/Bold.lean` | Section 3.2 (``, ``, ``, ``, ``) | Path concatenation `concatPath`, presentation `HasEdgeChainPresentation` and `IsBoldPath`, Proposition 3.7 (`boldPathComplexFunctor`), digraph comparison `boldPathHomologyDigraphEquiv`, Lemma 3.10 (`cylinderToBoldBoxProd`), and Theorem 3.11 (`boldPathHomologyIso_of_homotopyEquiv`, `homotopyBoldHomologyFunctor`) |
| `Papers/arxiv_2109_09842/BoldExample.lean` | Section 3.2 (``, ``, ``) | Singleton-endpoint natural isomorphism $H_*^{\mathbf{c}} \cong H_*^{\mathbf{b}}$ (`firstConnectivePathHomologyIsoBold_of_subsingleton`), cylinder contractibility of $\mathfrak{B}(\mathrm{example34G})$, Figure 1 digraph `example39Digraph`, and dimensions `4, 8, 12, 16, 20` of $\mathcal{R}_0^{\mathrm{reg}}, \dots, \mathcal{R}_4^{\mathrm{reg}}$ |
| `Papers/arxiv_2109_09842/BoldExampleOmega.lean` | Section 3.2 (``) | Explicit bases of $\Omega_1, \Omega_2$, and $\Omega_{m+3}$ ($m \ge 0$), $9 \times 8$ boundary matrix `example39BoundaryMatrix2`, and image/kernel ranks `(3, 5), (5, 4), (4, 4), (4, 4)` of $\partial : \Omega_{n+1} \to \Omega_n$ ($0 \le n \le 3$) |
| `Papers/arxiv_2109_09842/NonDirected.lean` | Section 3.3 (``–``, ``) | Underlying hypergraph functor `underlyingHypergraphFunctor` on `Mathlib`'s `Hypergraph` (Proposition 3.12), density-$q$ path complex `hypergraphPathComplex`, Proposition 3.13 (`firstNonDirectedPathHomologyIsoFull`), Example 3.14 at $q = 1, 2, 3$, Proposition 3.15 (`hypergraphPathComplex_boxProd_le_dorflerWallerProd`, strictness), Lemma 3.16 (`cylinderToNonDirectedTwoBoxProd`), and Theorem 3.17 (`nonDirectedTwoPathHomologyIso_of_homotopyEquiv`, `homotopyNonDirectedTwoHomologyFunctor`) |
| `Papers/arxiv_2109_09842/Natural.lean` | Section 3.4 (``–``, ``) | Natural digraph functor `naturalDigraphFunctor` (Proposition 3.18), natural path homology `naturalPathHomology`, Example 3.19 suspension of $3$-cycle (`example319_naturalPathHomology_real`), Lemma 3.20 (`naturalBoxProdIso`), and Theorem 3.21 (`naturalPathHomologyIso_of_homotopyEquiv`, `homotopyNaturalHomologyFunctor`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2109_09842'
lake exe axioms --module 'Papers.arxiv_2109_09842'
```
