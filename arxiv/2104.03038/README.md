# Simplicial and Combinatorial Versions of Higher Symmetric Topological Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amit Kumar Paul and Debasis Sen, *"Simplicial and combinatorial versions of higher symmetric topological complexity"* (`arXiv:2104.03038v1`).

## Source & Attribution

- **Title**: *Simplicial and combinatorial versions of higher symmetric topological complexity*
- **Author(s)**: Amit Kumar Paul, Debasis Sen
- **Copyright**: Copyright © 2021 Amit Kumar Paul, Debasis Sen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03038 (`arXiv:2104.03038`); arXiv math.AT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.
- **Coverage (`arXiv:2104.03038v1`, `main.tex`)**: All compiled definitions, examples, remarks, lemmas, propositions, corollaries, and main theorems (Theorem A and Theorem B) of Sections 2–4 are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`AbstractSimplicialComplex`, `orderComplex`, `barycentricSubdivision`, `IsSimplicialAction`, `AreContiguous`, `strictSectionalCategoryCount`, `EuclideanNeighborhoodRetraction`, `LowerSet.alexandrovTopology`).
- **Source discrepancies & repairs**: Four compiled statement/proof-step discrepancies in `arXiv:2104.03038v1` (left vs. right $\Sigma_n$-action formulas, missing finiteness hypotheses for infinite simplicial realization products and simplicial approximation, and continuity of $J_{n,m} \to I_n$) are documented with compiling counterexamples and verified repairs in [Formalization Notes](#formalization-notes).
- **Non-vacuity & joint satisfiability**: `Papers.arxiv_2104_03038.two_le_symmetricCC_crownPoset` (on the $4$-element `CrownPoset`, whose realization has degree-$1$ loop onto $S^1$) jointly witnesses every hypothesis of Theorem B with nontrivial invariant value $\ge 2$ for every $n \ge 2$.

## Main Results

- **Theorem A (`Papers.arxiv_2104_03038.symmetricSC_eq_symmetricTC`)**: For any finite ordered simplicial complex $K$ and $n > 0$,
  $$\mathsf{SC}^\Sigma_n(K) = \mathsf{TC}^\Sigma_n(|K|)$$
  (with abstract linear-order variant `symmetricSC_ofLinearOrder_eq_symmetricTC` and unconditional lower bound `symmetricTC_le_symmetricSC`).
- **Theorem B (`Papers.arxiv_2104_03038.symmetricCC_eq_symmetricSC`, `Papers.arxiv_2104_03038.symmetricCC_eq_symmetricTC`)**: For any finite poset $P$ and $n > 0$,
  $$\mathsf{CC}^\Sigma_n(P) = \mathsf{SC}^\Sigma_n(\mathcal{K}(P)) = \mathsf{TC}^\Sigma_n(|\mathcal{K}(P)|)$$
  (with `symmetricCC_eq_symmetricSC` holding for all $n \ge 0$).
- **Non-symmetric results**: $\mathsf{TC}_2(X) = \mathsf{TC}(X)$ (`topologicalComplexity_two_eq_tauCeti`), monotonicity and homotopy invariance of $\mathsf{TC}_n$ and $\mathsf{TC}^\Sigma_n$, ENR locally compact partition characterizations (`symmetricTC_eq_sInf_locallyCompact_section`, `symmetricTC_eq_sInf_locallyCompact_symmetricallyHomotopic`), $\mathsf{SC}_n(K) = \mathsf{TC}_n(|K|)$ (`simplicialComplexity_eq_topologicalComplexity`), and $\mathsf{CC}_n(P) = \mathsf{SC}_n(\mathcal{K}(P)) = \mathsf{TC}_n(|\mathcal{K}(P)|)$ (`combinatorialComplexity_eq_simplicialComplexity`, `combinatorialComplexity_eq_topologicalComplexity`).
- **Tanaka $n = 2$ comparison (`Papers.arxiv_2104_03038.symmetricCCLevelStage_two_eq_tanaka`)**: Equivalence of $\mathsf{CC}^{\Sigma,r}_{2,m}(P)$ with Tanaka's $\mathbb{Z}_2$-equivariant fence-reversal formulation on $J_{2m}$ for even $m$.

## Module Map

- [`SymmetricTC.lean`](Papers/arxiv_2104_03038/SymmetricTC.lean): Wedge of intervals $I_n$, sectional category, $\mathsf{TC}_n(X)$, $\mathsf{TC}^\Sigma_n(X)$, symmetric homotopies, homotopy invariance, and left/right $\Sigma_n$-action equivalence (Section 2).
- [`TopologicalComplexity.lean`](Papers/arxiv_2104_03038/TopologicalComplexity.lean): Alternative evaluation map $e'_n$, $\mathsf{TC}_2(X) = \mathsf{TC}(X)$, monotonicity in $n$, homotopy invariance of $\mathsf{TC}_n$, and contractibility criteria (Section 2).
- [`ENR.lean`](Papers/arxiv_2104_03038/ENR.lean): Euclidean Neighborhood Retracts (`IsENR`), locally compact partition characterizations for $\mathsf{TC}^\Sigma_n$ and $\mathsf{TC}_n$, and ENR proof for finite simplicial realizations (Section 2).
- [`OrderedComplex.lean`](Papers/arxiv_2104_03038/OrderedComplex.lean): Ordered simplicial complexes, cartesian products and powers, finite-complex realization homeomorphisms (plus infinite counterexample), equivariant identity approximations, mesh-shrink bounds, and symmetric contiguity (Subsections 3.1 and 3.5).
- [`RealizationProductBridge.lean`](Papers/arxiv_2104_03038/RealizationProductBridge.lean): Metric-to-weak retraction and equivariant continuous product splitting for arbitrary simplicial complexes (Lemma 3.16).
- [`SimplicialContiguity.lean`](Papers/arxiv_2104_03038/SimplicialContiguity.lean): $c$-contiguity, piecewise-linear realization homotopies (Lemma 3.9), and finite-complex equivariant simplicial approximation (Proposition 3.10 plus infinite counterexample).
- [`SimplicialSubdivision.lean`](Papers/arxiv_2104_03038/SimplicialSubdivision.lean): Subcomplex equivariance, iterated barycentric subdivisions, and subordinate open-cover subcomplexes (Subsections 3.11 and 3.13).
- [`SimplicialComplexity.lean`](Papers/arxiv_2104_03038/SimplicialComplexity.lean): Equivariant piecewise wedge homotopies on open simplicial neighborhoods and non-symmetric $\mathsf{SC}_n(K) = \mathsf{TC}_n(|K|)$ (Subsection 3.11).
- [`SymmetricSC.lean`](Papers/arxiv_2104_03038/SymmetricSC.lean): Symmetric simplicial complexity $\mathsf{SC}^\Sigma_n(K)$, approximation independence, unconditional/ENR lower bounds, stage monotonicity, and Theorem A (Subsection 3.13).
- [`CombinatorialHomotopy.lean`](Papers/arxiv_2104_03038/CombinatorialHomotopy.lean): Alexandrov finite spaces, finite fences $J_m$ and star fences $J_{n,m}$, continuous vs. combinatorial homotopy (Lemma 4.5 plus Hausdorff counterexample), and poset/contiguity bridges (Proposition 4.7, Lemma 4.8) (Subsection 4.1).
- [`CombinatorialComplexity.lean`](Papers/arxiv_2104_03038/CombinatorialComplexity.lean): Combinatorial complexity $\mathsf{CC}_n(P)$, level stages $\mathsf{CC}^{\Sigma,r}_{n,m}(P)$, monotonicity in $m$ and $r$, and $\mathsf{CC}^{\Sigma,0}_n(P) = \mathsf{TC}^\Sigma_n(P)$ (Subsections 4.9 and 4.12).
- [`SymmetricCC.lean`](Papers/arxiv_2104_03038/SymmetricCC.lean): Connected Alexandrov path-connectedness, Tanaka $n = 2$ equivalence, $\mathsf{CC}_n(P) = \mathsf{SC}_n(\mathcal{K}(P)) = \mathsf{TC}_n(|\mathcal{K}(P)|)$, Lemma 4.18(i), Theorem B, and the `CrownPoset` joint-satisfiability witness (Subsections 4.1, 4.9, and 4.12).

## Formalization Notes

This document records mathematical discrepancies identified in compiled statements and proof steps of Amit Kumar Paul and Debasis Sen, *"Simplicial and combinatorial versions of higher symmetric topological complexity"* (`arXiv:2104.03038v1`, `main.tex`), together with the corresponding compiling counterexamples and repaired formulations proved under standard Lean axioms in `Papers/arxiv-2104.03038/`.

---

### 1. Left vs. Right $\Sigma_n$-Action and Equivariance Index Order

- **Source location (`arXiv:2104.03038v1`)**: `main.tex`, Section 2 (lines 225–226), Definition 2.5 (lines 253–257), Example 3.6(a) (line 366), Proof of Proposition 3.10 Steps II–III (lines 427–453), and Subsection 4.12 (lines 744, 778).
- **Discrepancy**: Taking permutation composition $(g' \circ g)(j) = g'(g(j))$, the paper specifies a *left* action of $\Sigma_n$ on $X^n$ by $g(x_1, \dots, x_n) = (x_{g(1)}, \dots, x_{g(n)})$, together with $(g \alpha)(t_j) = \alpha(t_{g(j)})$ and equivariance conditions $f_j(gx) = f_{g(j)}(x)$ and $H(gx, t_j) = H(x, t_{g(j)})$. For $n \ge 3$, the coordinate-pullback formula $(g, x) \mapsto (j \mapsto x_{g(j)})$ satisfies $(g_1 g_2) \cdot x = g_2 \cdot (g_1 \cdot x)$ rather than left-action associativity $(g_1 g_2) \cdot x = g_1 \cdot (g_2 \cdot x)$. Moreover, for any genuine left $\Sigma_n$-action on a space $X$, requiring $f_j(g \cdot x) = f_{g(j)}(x)$ forces all components $f_j$ to agree identically for $n \ge 3$. Likewise, Steps II–III of Proposition 3.10 conjugate $(1, j)\, g\, (1, g(j))$ in right-action order.
- **Counterexamples (`SymmetricTC.lean`)**:
  - `Papers.arxiv_2104_03038.not_leftMulAction_permRightTuple`: disproves left-action associativity for `permRightTuple` on `Fin 3 → unitInterval`.
  - `Papers.arxiv_2104_03038.eq_of_leftAction_rightFormula`: proves that for any left $\Sigma_3$-action `act`, $f_j(\mathrm{act}\, g\, x) = f_{g(j)}(x)$ implies $f_i(x) = f_j(x)$ for all $i, j \in \mathrm{Fin}\, 3$ and $x \in X$.
- **Verified repair**: The formalization uses the standard left action `permActTuple g x j = x (g⁻¹ j)` and `permActPath g α w = α (g⁻¹ • w)`, with compatible equivariance $f_{g(j)}(g \cdot x) = f_j(x)$ and $H(g \cdot x, g \cdot w) = H(x, w)$ (and conjugates $((0, g(j))\, g\, (0, j))$ around the stabilizer $G_0 = \{\sigma \in \Sigma_n \mid \sigma(0) = 0\}$ in `SimplicialContiguity.lean`). Because group inversion $g \mapsto g^{-1}$ is a bijection on $\Sigma_n$, `Papers.arxiv_2104_03038.symmetricTC_eq_rightActionSectionalCategory` proves that `symmetricTC X n` equals the equivariant sectional category computed with the uninverted tuple/path formulas.

---

### 2. Finiteness Required for Geometric Realization Products and Powers

- **Source location (`arXiv:2104.03038v1`)**: `main.tex`, Subsection 3.1, Definition 3.4 (lines 347–353).
- **Discrepancy**: Definition 3.4 states without finiteness assumptions on $K$ and $L$ that $|p_1| \times |p_2| : |K \times L| \to |K| \times |L|$ is a homeomorphism and hence $|K^n| = |K|^n$. Under the standard CW / weak topology on geometric realizations (`AbstractSimplicialComplex.Realization`), this map is always a continuous bijection (`orderedProdRealizationMap_bijective`, `orderedPowerRealizationMap_bijective`), but can fail to be a homeomorphism for infinite simplicial complexes (Dowker's phenomenon).
- **Counterexample (`OrderedComplex.lean`)**:
  - `Papers.arxiv_2104_03038.not_isHomeomorph_orderedPowerRealizationMap_infinite`: constructs an infinite ordered simplicial complex on `Option (ℕ ⊕ (ℕ → ℕ))` (one countable family `ℕ` and one uncountable family `ℕ → ℕ` of $1$-simplices wedged at a common vertex `none`; uncountability is essential because the product realization map is a homeomorphism for countable complexes) for which `orderedPowerRealizationMap (ofLinearOrder K) 2 : |K^2| → |K|^2` is not a homeomorphism.
- **Verified repair**: The homeomorphisms `orderedProdRealizationHomeomorph` and `orderedPowerRealizationHomeomorph` are proved under `[Finite V]` / `[Finite W]` in `OrderedComplex.lean`. In addition, the lower bound Lemma 3.16 ($\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^{\Sigma,r}_n(K)$) still holds without finiteness (`Papers.arxiv_2104_03038.symmetricTC_le_symmetricSCStage` in `SymmetricSC.lean`) by constructing a direct equivariant continuous splitting `orderedPowerSplitMap : |K|^n → |K^n|` and `metricToWeakRetraction` in `RealizationProductBridge.lean`, avoiding the need for $|K^n| \simeq_t |K|^n$.

---

### 3. Finiteness Required for Equivariant Homotopy-to-Contiguity Approximation

- **Source location (`arXiv:2104.03038v1`)**: `main.tex`, Subsection 3.5, Proposition 3.10 (lines 415–419).
- **Discrepancy**: Proposition 3.10 omits the hypothesis that the simplicial $\Sigma_n$-complex $K$ is finite (the proof invokes compactness of $|K|$ in Step I). When $K$ is infinite, symmetrically homotopic continuous maps $|K| \to |L|$ need not admit any common finite subdivision stage $r_0$ on which simplicial approximations exist and are symmetrically contiguous.
- **Counterexample (`SimplicialContiguity.lean`)**:
  - `Papers.arxiv_2104_03038.not_prop_homotopy_to_contiguity_infinite`: exhibits an infinite $0$-dimensional simplicial $\Sigma_2$-complex `⊥` on `ℕ × Fin 2` and the path complex on `ℕ`, together with two symmetrically homotopic maps `Fin 2 → C(|K|, |L|)` for which no `r₀ : ℕ` admits symmetrically contiguous simplicial approximations `sd^{r₀}(K) → L`.
- **Verified repair**: `Papers.arxiv_2104_03038.exists_iterSubdiv_symmetricallyContiguous_of_symmetricallyHomotopic` (and `exists_iterSubdiv_sameContiguityClass_of_homotopicFamily`) include `[Finite V]`. All downstream main theorems (`Theorem A` / `symmetricSC_eq_symmetricTC` and `Theorem B` / `symmetricCC_eq_symmetricSC`, `symmetricCC_eq_symmetricTC`) carry `[Finite V]` / `[Finite P]`.

---

### 4. Nonexistence of a Continuous Map $J_{n,m} \to I_n$ Sending $m_j \mapsto 1_j$

- **Source location (`arXiv:2104.03038v1`)**: `main.tex`, Subsection 4.1, proof of Lemma 4.5 (line 615).
- **Discrepancy**: In proving that continuously symmetrically homotopic poset maps $f_1, \dots, f_n : P \to Q$ are symmetrically combinatorially homotopic, the proof sketch invokes a continuous $\Sigma_n$-map $h : J_{n,m} \to I_n$ sending the $j$-th fence to the $j$-th interval and $m_j \mapsto 1_j$ for some $m > 0$. However, in the Alexandrov $T_0$ topology, every comparable pair $a \le b$ in $J_{n,m}$ satisfies the specialization relation $a \rightsquigarrow b$, whereas $I_n$ is Hausdorff; hence every continuous map $J_{n,m} \to I_n$ collapses to a single point and cannot separate distinct endpoints $m_0 \mapsto 1_0$ and $m_1 \mapsto 1_1$ whenever $n \ge 2$ and $m \ge 1$.
- **Counterexample (`CombinatorialHomotopy.lean`)**:
  - `Papers.arxiv_2104_03038.not_exists_continuous_starFence_to_wedgeIntervals`: proves that for all `n ≥ 2` and `m ≥ 1`, no continuous map `h : C(AlexandrovSpace (StarFencePoset n m), WedgeIntervals n)` satisfies `∀ j, h (ofPoset (starFenceEndpoint n m j)) = wedgeMk n 1 j`.
- **Verified repair**: Lemma 4.5 itself (`Papers.arxiv_2104_03038.homotopicFamily_iff_combinatoriallyHomotopic` and `symmetricallyHomotopic_iff_symmetricallyCombinatoriallyHomotopic` in `CombinatorialHomotopy.lean`) holds as stated. The forward implication is proved directly without factoring through $J_{n,m} \to I_n$ by using the compact-open mapping space homeomorphism $C(P, Q) \simeq_t Q^P$ (`continuousMapHomeomorphOrderHom`) and the Lebesgue number lemma on $[0, 1]$ (`exists_fence_of_continuous_unitInterval`), together with `Equiv.swap 0 j`-conjugation and stabilizer invariance for equivariance.
