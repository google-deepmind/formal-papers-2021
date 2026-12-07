# Restricted Gröbner Fans and Re-Embeddings of Affine Algebras (`arXiv:2110.05385v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Kreuzer, Le Ngoc Long, and Lorenzo Robbiano, *"Restricted Gröbner fans and re-embeddings of affine algebras"* (`arXiv:2110.05385v3`, October 11, 2021), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found in compiled claims of Martin Kreuzer, Le Ngoc Long, and Lorenzo Robbiano, *"Restricted Gröbner fans and re-embeddings of affine algebras"* (`arXiv:2110.05385v3`), together with compiling counterexamples under all standing and local hypotheses and the corresponding amended statements formalized in Lean 4.

---

### 1. Proposition 4.2(d) (`main.tex`, lines 975–979, ``)

#### Statement in Source (`arXiv:2110.05385v3`)

For an ideal $I \subseteq \mathfrak{M}$ in $P = K[x_1, \dots, x_n]$, a subset of indeterminates $Z = \{z_1, \dots, z_s\}$, $\widehat{P} = K[Y]$ ($Y = X \setminus Z$), and a term ordering $\sigma$ on $\mathbb{T}^n$, Proposition 4.2 asserts the equivalence of four conditions, where condition (a) is that $\sigma$ is a $Z$-separating term ordering for $I$, and condition (d) reads:

> (d) The reduced $\sigma$-Gröbner basis of $I$ has the shape $\{f_1, \dots, f_s, g_1, \dots, g_t\}$ where $F = (f_1, \dots, f_s)$ is a coherently $Z$-separating tuple and $\{g_1, \dots, g_t\}$ is the reduced $\sigma_Y$-Gröbner basis of $I \cap \widehat{P}$.

#### Note

Being coherently $Z$-separating (`Definition 2.1(c)`) requires the existence of *some* term ordering $\tau$ with $\mathrm{LT}_\tau(f_i) = z_i$ such that $\{\mathrm{lc}_\tau(f_i)^{-1} f_i\}$ is the reduced $\tau$-Gröbner basis of $\langle f_1, \dots, f_s \rangle$, rather than $\mathrm{LT}_\sigma(f_i) = z_i$ for the given term ordering $\sigma$. Without requiring $\mathrm{LT}_\sigma(f_i) = z_i$ for $i = 1, \dots, s$, the implication $\text{(d)} \Rightarrow \text{(a)}$ does not hold.

Specifically, in $P = \mathbb{Q}[x, y]$ with $Z = \{x\}$, $Y = \{y\}$, $\widehat{P} = \mathbb{Q}[y]$, and the lexicographic term ordering $\sigma$ satisfying $y \succ_\sigma x$, let
$$
I \;=\; \langle y^2 - x \rangle \;\subseteq\; \mathfrak{M}.
$$
- Since $\mathrm{LT}_\sigma(y^2 - x) = y^2$ has coefficient $1$, $\{y^2 - x\}$ is the reduced $\sigma$-Gröbner basis of $I$.
- Evaluating $x \mapsto y^2$ shows $I \cap \mathbb{Q}[y] = \langle 0 \rangle$, whose reduced $\sigma_Y$-Gröbner basis is $\emptyset$.
- The 1-tuple $F = (y^2 - x)$ is coherently $Z$-separating (witnessed by the lexicographic ordering $\tau$ with $x \succ_\tau y$, under which $\mathrm{LT}_\tau(y^2 - x) = x$ and $\{x - y^2\}$ is the reduced $\tau$-Gröbner basis of $\langle y^2 - x \rangle$).

Thus all literal hypotheses of Proposition 4.2(d) are satisfied with $F = (y^2 - x)$ and $\{g_1, \dots, g_t\} = \emptyset$. However, $\sigma$ is not a $Z$-separating term ordering for $I$: if $\sigma$ were $Z$-separating for $I$, then by $\text{(a)} \Rightarrow \text{(b)}$ the reduced $\sigma$-Gröbner basis $\{y^2 - x\}$ of $I$ would have to contain a polynomial with $\sigma$-leading term $x$, whereas $\mathrm{LT}_\sigma(y^2 - x) = y^2 \ne x$.

#### Lean 4 Counterexample and Amended Statement

- **Counterexample**: Formalized in [`Errata.lean`](Papers/arxiv_2110_05385/Errata.lean) via `cex42Ideal_le_idealOfVars`, `cexOrder_isReducedGroebnerBasis_cex42Ideal`, `elimIdeal_cex42Ideal_eq_bot`, `isReducedGroebnerBasis_empty_elimIdeal_cex42Ideal`, `isCoherentlySeparating_cex42Tuple`, `not_isIdealSepTermOrder_cex42Ideal`, and the bundled refutation `prop4_2_d_literal_counterexample`.
- **Formalized statement**: Formalized in [`ReEmbeddings.lean`](Papers/arxiv_2110_05385/ReEmbeddings.lean) as `char_isIdealSepTermOrder` (using the canonical reduced form $z_i - h_i$ from line 1002 of the proof in `main.tex` together with $\mathrm{LT}_\sigma(z_i - h_i) = z_i$) and `char_isIdealSepTermOrder_coherently` (adding `IsTupleSeparatingOrder Z f m`, i.e., $\mathrm{LT}_\sigma(f_i) = z_i$ for all $z_i \in Z$, to condition (d)).

---

### 2. Proposition 7.4(b) (`main.tex`, lines 1863–1875)

#### Statement in Source (`arXiv:2110.05385v3`)

In Section 7 (*$T$-Restricted Gröbner Fans*), Proposition 7.4 considers a finite set of non-unit terms $T = (t_1, \dots, t_s) \subseteq \mathbb{T}^n \setminus \{1\}$, the support variables $Z = \mathrm{Supp}(T) = \{z_1, \dots, z_m\}$, the remaining variables $Y = X \setminus Z$, the order ideal $\mathcal{O}_T = \{u \in \mathbb{T}(Z) \mid t_i \nmid u \text{ for } i = 1, \dots, s\}$, and the free $K[Y]$-submodule $M = \bigoplus_{u \in \mathcal{O}_T} u \cdot K[Y] \subseteq P = K[X]$.

Given an ideal $I \subseteq \mathfrak{M}$ and a marked reduced $\sigma$-Gröbner basis $\overline{G} \in \mathrm{GFan}_T(I)$ with $G = \{g_1, \dots, g_r\}$ ordered so that $\mathrm{LT}_\sigma(g_i) = t_i$ for $i = 1, \dots, s$, part (b) states that
$$
H \;=\; \{\, u \cdot g_j \;\mid\; u \in \mathbb{T}(Z),\; j \in \{s+1, \dots, r\},\; \mathrm{Supp}(u \cdot g_j) \subseteq M \,\}
$$
is a $\sigma_M$-Gröbner basis of the $K[Y]$-submodule $I \cap M$, where $\sigma_M$ is the restriction of $\sigma$ to $M$.

#### Note

When some $t_i \in T$ has degree $\ge 2$, multiplying $g_j$ ($j > s$) by $u \in \mathbb{T}(Z)$ can introduce tail monomials divisible by $t_1, \dots, t_s$, so $\mathrm{Supp}(u \cdot g_j) \not\subseteq M$, even though reducing $u \cdot g_j$ modulo $F = \{g_1, \dots, g_s\}$ produces an element of $I \cap M$ whose $\sigma_M$-leading term is not divisible by the $\sigma_M$-leading term of any element of $H$.

Specifically, in $P = \mathbb{Q}[x, y]$ under the lexicographic term ordering $\sigma$ with $y \succ_\sigma x$, take $T = (x^2)$ (so $Z = \{x\}$, $Y = \{y\}$, $\mathcal{O}_T = \{1, x\}$, and $M = \mathbb{Q}[y] \oplus x\mathbb{Q}[y]$) and let
$$
I \;=\; \langle g_1, g_2 \rangle \;\subseteq\; \mathfrak{M}, \qquad g_1 = x^2 - x, \quad g_2 = y - x.
$$
- $G = \{g_1, g_2\}$ is the reduced $\sigma$-Gröbner basis of $I$ with $\mathrm{LT}_\sigma(g_1) = x^2$ and $\mathrm{LT}_\sigma(g_2) = y$, so $\overline{G} \in \mathrm{GFan}_T(I)$.
- For every $u = x^k \in \mathbb{T}(Z)$ with $k \ge 1$, the product $x^k g_2 = x^k y - x^{k+1}$ has $x^{k+1} \in \mathrm{Supp}(x^k g_2)$ with $x^2 \mid x^{k+1}$, so $\mathrm{Supp}(x^k g_2) \not\subseteq M$. Consequently, $H = \{y - x\}$.
- However, $f = x y - x = x(y - x) + (x^2 - x) \in I \cap M$ does not belong to the $\mathbb{Q}[y]$-submodule generated by $H = \{y - x\}$, and its $\sigma_M$-leading term $x \cdot y$ lies in basis summand $x \cdot \mathbb{Q}[y]$ whereas $\mathrm{LT}_{\sigma_M}(y - x) = 1 \cdot y$ lies in basis summand $1 \cdot \mathbb{Q}[y]$. Hence $H$ is not a $\sigma_M$-Gröbner basis of $I \cap M$.

#### Lean 4 Counterexample and Amended Statement

- **Counterexample**: Formalized directly on `TermRestrictedModule`, `termModuleToPoly`, and `termModuleOrder` in [`Errata.lean`](Papers/arxiv_2110_05385/Errata.lean) via `cexIdeal_le_idealOfVars`, `cexOrder_isReducedGroebnerBasis`, `cexIdeal_mem_termRestrictedGroebnerFan`, `cexLiteralH_eq_singleton`, `cexF_mem_cexIdeal`, `cexF_cexInM`, `cexF_notMem_kySpan_literalH`, and `not_isModuleGroebnerBasis_cexLiteralH` (with the repaired basis on this example verified in `isModuleGroebnerBasis_cexRepaired`).
- **Formalized statement**: Formalized in [`TermRestrictedGFan.lean`](Papers/arxiv_2110_05385/TermRestrictedGFan.lean) as `isModuleGroebnerBasis_termRestricted`, replacing the raw products $u \cdot g_j$ by their normal remainders $\mathrm{NF}_F(u \cdot g_j)$ modulo $F = \{g \in G \mid \mathrm{LT}_\sigma(g) \in T\}$ for $u \in \mathbb{T}(Z)$ and $g_j \in G \setminus F$ (which automatically lie in $M$ because $\mathrm{LT}_\sigma(F) = T$). Note that in the linear indeterminate case $T = Z$ of Sections 2–5, $\mathrm{Supp}(g_j) \subseteq \mathbb{T}(Y)$ for all $j > s$, so $u = 1$ is the only admissible monomial and no reduction modulo $F$ is needed.

---

### 3. Example 7.6(b)–(c) (`main.tex`, lines 1956–1981, ``)

#### Statement in Source (`arXiv:2110.05385v3`)

Applying Proposition 7.4 to $P = \mathbb{Q}[x, y, z, w]$, $T = (x, yz)$ ($Z = (x, y, z)$, $Y = (w)$), and the reduced $\sigma$-Gröbner basis $G = \{g_1, g_2, g_3\}$ with $\mathrm{LT}_\sigma = (x, w^2, yz)$ where
$$
g_1 = x - y^2 - w + y, \quad g_2 = w^2 + w - y, \quad g_3 = yz + y^4 + 3y^2w - 2y^3 - 3yw + y^2 - 2w + 2y,
$$
part (a) correctly finds $\mathcal{O}_T = \{y^i \mid i \ge 0\} \cup \{z^j \mid j \ge 1\}$. Part (b) claims that $H = \{g_2, y g_2, y^2 g_2, \dots\}$ is a $\sigma_M$-Gröbner basis of the $\mathbb{Q}[w]$-module $I \cap M$ and hence $I \cap M = \mathbb{Q}[y, w] \cdot g_2$, and part (c) claims the $\mathbb{Q}[w]$-module isomorphism
$$
P / I \;\cong\; M / (\mathbb{Q}[y, w] \cdot g_2) \;\cong\; \mathbb{Q}[y, w] / \langle g_2 \rangle \oplus \bigoplus_{i \ge 1} \mathbb{Q}[w]\, z^i.
$$

#### Note

Because `Example 7.6` inherits the missing $\mathrm{NF}_F$ reduction from Proposition 7.4(b), for every $j \ge 1$ the product $z^j g_2 = z^j w^2 + z^j w - y z^j$ contains $-y z^j \notin M$ ($yz \in T$), so the literal un-reduced set $H = \{u g_2 \mid u \in \mathbb{T}(Z),\; \mathrm{Supp}(u g_2) \subseteq M\}$ indeed equals $\{y^i g_2 \mid i \ge 0\}$ generating $\mathbb{Q}[y, w] \cdot g_2$, yet misses the normal remainders $\mathrm{NF}_{\{g_1, g_3\}}(z^j g_2)$:

- For $j = 1$, $r = z g_2 + g_3 = \mathrm{NF}_{\{g_1, g_3\}}(z g_2) = w^2 z + w z + y^4 + 3y^2w - 2y^3 - 3yw + y^2 - 2w + 2y$ belongs to $I \cap M$. At $(x, y, z, w) = (3, 2, 1, 1)$, we have $g_1(3, 2, 1, 1) = g_2(3, 2, 1, 1) = 0$ while $r(3, 2, 1, 1) = 14 \ne 0$, so $r \notin \mathbb{Q}[y, w] \cdot g_2$. Hence $H$ is not a $\sigma_M$-Gröbner basis of $I \cap M$ and $I \cap M \ne \mathbb{Q}[y, w] \cdot g_2$.
- For part (c), quotienting both sides by $(w - 1)$ yields $\dim_{\mathbb{Q}}\bigl((P / I) / (w - 1)(P / I)\bigr) \le 1$ (since $w \equiv 1$, $y \equiv 2$, $x \equiv 3$, and $2z + 12 \equiv 0$ modulo $I + \langle w - 1 \rangle$), whereas $(M / (\mathbb{Q}[y, w] \cdot g_2)) / (w - 1)(M / (\mathbb{Q}[y, w] \cdot g_2))$ contains the $\mathbb{Q}$-linearly independent residue classes of $z$ and $z^2$ (dimension $\ge 2$, indeed infinite). Thus $P / I \not\cong_{\mathbb{Q}[w]} M / (\mathbb{Q}[y, w] \cdot g_2)$.

#### Lean 4 Counterexample and Amended Statement

- **Counterexamples**: Formalized in [`TermRestrictedExamples.lean`](Papers/arxiv_2110_05385/TermRestrictedExamples.lean) (`ex76_z_mul_g2_add_g3_mem_inter_and_notMem_span`) and [`Errata.lean`](Papers/arxiv_2110_05385/Errata.lean) via `ex76LiteralH_eq_yPow_mul_g2`, `ex76R_mem_inter`, `ex76_inter_ne_literalSpan`, `not_isModuleGroebnerBasis_ex76LiteralH`, and `not_equiv_ex76_literal_reembedding`.
- **Amended theorems**: Formalized in [`TermRestrictedExamples.lean`](Papers/arxiv_2110_05385/TermRestrictedExamples.lean) via `ex76_termOrderIdeal_eq` (part (a)), `isModuleGroebnerBasis_ex76` / `isModuleGroebnerBasis_ex76_explicit` (repaired part (b) using $\mathrm{NF}_F$), and `ex76_moduleReembedding` (repaired part (c) $P / I \simeq_{\mathbb{Q}[w]} M / (I \cap M)$).

## Source & Attribution

- **Title**: *Restricted Gr\"obner fans and re-embeddings of affine algebras*
- **Author(s)**: Martin Kreuzer, Le Ngoc Long, Lorenzo Robbiano
- **Copyright**: Copyright © 2021 Martin Kreuzer, Le Ngoc Long, Lorenzo Robbiano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05385 (`arXiv:2110.05385v3`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live inside `namespace Papers.arxiv_2110_05385` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical polynomial (`MvPolynomial σ K`), monomial-order (`MonomialOrder σ`), ideal (`Ideal`), module Gröbner basis (`MonomialOrder.IsModuleGroebnerBasis`), and regular local ring (`IsRegularLocalRing`) carriers.

- **Formalized results**: Every numbered definition, lemma, proposition, theorem, and corollary in Sections 2–7 of `arXiv:2110.05385v3`, together with the concrete mathematical examples and explicit counterexamples/repairs for the three formalization notes documented in `## Formalization Notes`:
  - Section 2: $z$-separating polynomials, $Z$-separating tuples, coherently $Z$-separating tuples, $Z$-separating term orderings and ideals, $\mathrm{Sep}_Z(I)$, Proposition 2.2(a)–(e), and Examples 2.3–2.6.
  - Section 3: $\mathrm{DLog}_Z(F)$, linear programming feasibility characterization of $Z$-separating tuples (Definition 3.1, Proposition 3.3, Definition 3.4, and Corollary 3.5), and Examples 3.2 and 3.6.
  - Section 4: $Z$-separating term orderings for ideals $I \subseteq \mathfrak{M}$ (Definition 4.1), 4-way characterization (Proposition 4.2; see `## Formalization Notes` for part (d)), Remark 4.3, $Z$-separating re-embeddings $\Phi : P / I \simeqₐ[K] \widehat{P} / (I \cap \widehat{P})$ (Definition 4.4), and independence of the chosen term ordering (Remark 4.5).
  - Section 5: Marked reduced Gröbner bases, $\mathrm{GFan}(I)$, $Z$-restricted Gröbner fans $\mathrm{GFan}_Z(I)$ (Definition 5.1), Example 5.2, the $Z$-restricted GFan projection $\Gamma_Z$ (Definition 5.3), Lemma 5.4, bijectivity of $\Gamma_Z : \mathrm{GFan}_Z(I) \to \mathrm{GFan}(I \cap \widehat{P})$ (Theorem 5.5), and Corollary 5.6.
  - Section 6: Linear part $\mathrm{Lin}_{\mathfrak{M}}(I)$ (Remark 6.1), Example 6.6 (optimal re-embedding despite $\dim_{\mathbb{Q}}(\mathrm{Lin}_{\mathfrak{M}}(I)) > |Z|$), and the affine space re-embedding criterion via regularity of $(P / I)_{\overline{\mathfrak{M}}}$ (Proposition 6.7), instantiated jointly on the concrete ideal of Example 2.6.
  - Section 7: Coherently $T$-separating families, $T$-restricted Gröbner fans $\mathrm{GFan}_T(I)$ and specialization to $\mathrm{GFan}_Z(I)$ (Definition 7.2), $T$-separating module re-embeddings $P / I \simeq_{K[Y]} M / (I \cap M)$ (Proposition 7.4, with part (b) repaired via $F$-normal remainders; see `## Formalization Notes`), Example 7.5, and Example 7.6 (part (a), repaired parts (b)–(c), and counterexamples to literal parts (b)–(c) in `## Formalization Notes`).
  - Non-theorem heuristic advice (Remark 2.7 and Remark 6.1 steps (2)–(4)), Remark 6.1 heuristic walkthroughs (Examples 6.2–6.5), and computer-algebra / LP session transcripts (Examples 3.7, 4.6, 4.7, 5.7, 7.1, and 7.3) are outside theorem scope.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2110_05385.lean`](Papers/arxiv_2110_05385/) | Barrel export | Re-exports all eight submodules |
| [`Basic.lean`](Papers/arxiv_2110_05385/Basic.lean) | Preliminaries | `mem_idealOfVars_iff`, `ComplVars`, `elimRename`, `elimIdeal`, `restrictOrder`, `IsEliminationOrder`, `blockElimOrder`, `sepSubstHom`, `sepPoly`, `sepSet`, `isReducedGroebnerBasis_sepSet_union` |
| [`Separating.lean`](Papers/arxiv_2110_05385/Separating.lean) | Section 2 | `IsVarSeparating`, `IsTupleSeparatingOrder`, `IsTupleSeparating`, `IsCoherentlySeparating`, `IsIdealSeparatingOrder`, `IsIdealSeparating`, `sepOrders`, `isVarSeparating_of_isTupleSeparating`, `isCoherentlySeparating_iff`, `exists_sepSet_isReducedGroebnerBasis_of_isIdealSeparatingOrder`, `isIdealSeparatingOrder_span_of_isTupleSeparatingOrder`, `mem_sepOrders_of_isEliminationOrder`, Examples 2.3–2.6 |
| [`LinearFeasibility.lean`](Papers/arxiv_2110_05385/LinearFeasibility.lean) | Section 3 | `dlogVar`, `dlogTuple`, `extendInt`, `IsStandardLPFFeasible`, `dlogLPFMatrix`, `dlogLPFRHS`, `isTupleSeparating_iff_exists_pos_weight`, `char_isTupleSeparating_tfae`, `isTupleSeparating_iff_isStandardLPFFeasible`, `corollary3_5`, Examples 3.2 and 3.6 |
| [`ReEmbeddings.lean`](Papers/arxiv_2110_05385/ReEmbeddings.lean) | Sections 4 & 6 | `IsIdealSepTermOrder`, `IsIdealSep`, `sepTermOrders`, `char_isIdealSepTermOrder`, `char_isIdealSepTermOrder_coherently`, `isIdealSepTermOrder_of_isEliminationOrder`, `sepReembedding`, `sepReembedding_indep`, `idealSepReembedding`, `linearPart`, `affineSpaceCriterion`, `affineSpaceReembedding`, `example2_6_affineSpaceCriterion`, Example 6.6 (`example6_6_reembedding`, `example6_6_not_isDomain`, `example6_6_optimal`) |
| [`RestrictedGFan.lean`](Papers/arxiv_2110_05385/RestrictedGFan.lean) | Section 5 | `markedBasis`, `groebnerFan`, `restrictedGroebnerFan`, `mem_restrictedGroebnerFan_iff`, `gfanProj`, `lemma5_4_eq_of_isReducedGroebnerBasis_eq_degree`, `lemma5_4_eq_of_image_degree_eq`, `eq_of_markedBasis_eq`, `theorem5_5_bijOn_gfanProj`, `corollary5_6_exists_isEliminationOrder_isReducedGroebnerBasis`, `example5_2_restrictedGroebnerFan` |
| [`TermRestrictedGFan.lean`](Papers/arxiv_2110_05385/TermRestrictedGFan.lean) | Section 7 | `IsCoherentlyTermSeparating`, `IsTermSeparatingOrder`, `termRestrictedGroebnerFan`, `termRestrictedGroebnerFan_eq_restrictedGroebnerFan`, `termSupportVars`, `termOrderIdeal`, `TermRestrictedModule`, `termModuleToPoly`, `termModuleOrder`, `termNormalRemainder`, `isModuleGroebnerBasis_termRestricted`, `termSeparatingModuleReembedding`, Example 7.5 (`range_inter_easyI_eq_span`, `example7_5_moduleReembedding`) |
| [`TermRestrictedExamples.lean`](Papers/arxiv_2110_05385/TermRestrictedExamples.lean) | Section 7 (Ex 7.6) | `ex76T`, `ex76G₁`–`ex76G₃`, `ex76Order`, `ex76Order_isReducedGroebnerBasis`, `ex76Ideal_mem_termRestrictedGroebnerFan`, `mem_termOrderIdeal_ex76T_iff`, `ex76_termOrderIdeal_eq`, `isModuleGroebnerBasis_ex76`, `ex76_moduleReembedding`, `termNormalRemainder_X2_mul_ex76G₂`, `ex76_z_mul_g2_add_g3_mem_inter_and_notMem_span` |
| [`Errata.lean`](Papers/arxiv_2110_05385/Errata.lean) | Formalization notes | `prop4_2_d_literal_counterexample`, `not_isIdealSepTermOrder_cex42Ideal`, `cexOrder_isReducedGroebnerBasis`, `cexLiteralH_eq_singleton`, `cexF_notMem_kySpan_literalH`, `not_isModuleGroebnerBasis_cexLiteralH`, `isModuleGroebnerBasis_cexRepaired`, `ex76LiteralH_eq_yPow_mul_g2`, `ex76_inter_ne_literalSpan`, `not_isModuleGroebnerBasis_ex76LiteralH`, `not_equiv_ex76_literal_reembedding` |
