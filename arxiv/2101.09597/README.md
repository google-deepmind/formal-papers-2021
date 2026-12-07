# Almost Orthogonal Subsets of Vector Spaces over Finite Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Almost orthogonal subsets of vector spaces over finite fields*
- **Author(s)**: Ali Mohammadi, Giorgis Petridis
- **Copyright**: Copyright © 2022 Ali Mohammadi, Giorgis Petridis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09597 (`arXiv:2101.09597v2`); DOI: https://doi.org/10.1016/j.ejc.2022.103515; European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the paper *"Almost orthogonal subsets of vector spaces over finite fields"* (`arXiv:2101.09597`) by Ali Mohammadi and Giorgis Petridis.

- **Axiom profile**: Every theorem, proposition, lemma, example, remark, and counterexample is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Namespace**: All declarations are placed inside `namespace Papers.arxiv_2101_09597` and exported via [`Papers/arxiv_2101_09597.lean`](Papers/arxiv_2101_09597/).
- **Canonical carriers**: Results are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` bilinear-form, graph-theory, Ramsey, and character-sum carriers (`LinearMap.BilinForm`, `BilinForm.IsSymm`, `BilinForm.Nondegenerate`, `BilinForm.Equivalent`, `BilinForm.IsometryEquiv`, `BilinForm.restrict`, `BilinForm.orthogonal`, `Matrix.blockHyperbolic`, `SimpleGraph`, `SimpleGraph.CliqueFree`, `SimpleGraph.cliqueRamsey`, `SimpleGraph.cycleGraph`, `AddChar.FiniteField.stdAddChar`, `AddChar.sum_addSubgroup_eq_ite`).
- **Formalization notes**: Five discrepancies in `main.tex` (off-by-one shift in Lemma 3.4 for $n \ge 6$, missing $k \le q$ hypothesis in Theorem 2.3, missing non-orthogonality condition in Lemma 4.3, and intermediate proof inequalities in the even and odd cases of Proposition 6.6) are documented in [Formalization Notes](#formalization-notes), each paired with a compiling Lean counterexample and a sharp repaired theorem/proof. All main results (Theorem 2.1, Theorem 2.2, and repaired Theorem 2.3 for $2 \le k \le q$) are proved in full.

## Main Results Formalized

| Source Item | Lean Declaration(s) (`Papers.arxiv_2101_09597`) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`def:OrthogonalSets`) | `IsKLOrthogonal`, `maxKLOrthogonalCard`, `maxOrthogonalDim` | `Defs.lean` |
| Normal forms (`eqn:1stBF`, `eqn:2ndBF`, char 2) | `equivalent_oddNormalForm`, `equivalent_evenNormalForm`, `charTwo_equivalent_dotProductForm_of_odd`, `charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even`, `charTwo_equivalent_dotProduct_or_blockHyperbolic` | `BilinearStructure.lean` |
| Examples 1.2–1.4, odd-$q$ lower bounds (`eqn:AhmMohLB`), $(4, 2)$ example | `example1Set`, `example2Set`, `example3Set`, `evenGammaSet`, `ahmadi_mohammadian_odd_lower_bound`, `le_maxKLOrthogonalCard_four_two_of_epsilon_eq_one` | `Examples.lean` |
| Examples 1.5–1.7, $\mathbb{F}_2$ lower bounds (`eqn:AhmMohLB2`), Remark 6.7 | `example4Set`, `example5Set`, `example6Set`, `ahmadi_mohammadian_char_two_lower_bound`, `maxKLOrthogonalCard_dotProductForm_zmod_two_two`, `seven_le_maxKLOrthogonalCard_dotProductForm_zmod_two_four` | `ExamplesCharTwo.lean` |
| Theorem 2.1 (`thm:32OS odd`, odd $q \ge 7$ & exact $\mathcal{S}_{3,2}$) | `card_le_of_odd_card`, `maxKLOrthogonalCard_three_two_le_of_odd_card`, `maxKLOrthogonalCard_three_two_eq_of_odd_card` | `OddCharacteristic.lean` |
| Theorem 2.1 via character sums (all odd $q \ge 3$, even $n$, $\varepsilon = 1$) | `card_le_of_even_epsilon_eq_one_all_odd`, `maxKLOrthogonalCard_three_two_even_epsilon_one_le`, `maxKLOrthogonalCard_three_two_eq_of_even_epsilon_eq_one_all_odd` | `CharacterBound.lean`, `OddCharacteristic.lean` |
| Theorem 2.2 (`thm:q2even`, $\mathbb{F}_2$ & exact $\mathcal{S}_{3,2}$) | `card_le_dotProductForm_zmod_two`, `card_le_blockHyperbolic_zmod_two`, `maxKLOrthogonalCard_dotProductForm_zmod_two_eq`, `maxKLOrthogonalCard_blockHyperbolic_zmod_two_eq` | `CharTwo.lean` |
| Theorem 2.3 (`thm:k2OS`, $(k, 2)$-orthogonal sets) | `sub_add_one_mul_card_le_of_isKLOrthogonal`, `card_le_of_isKLOrthogonal_k_two`, `maxKLOrthogonalCard_k_two_le`, `thm_k2OS_unrestricted_counterexample` | `GeneralBound.lean` |

## Module Structure

- [`Defs.lean`](Papers/arxiv_2101_09597/Defs.lean): Symmetric non-degenerate bilinear forms, `oddNormalForm`, `evenNormalForm`, `dotProductForm`, `epsilon`, `subspaceEpsilon`, `IsKLOrthogonal`, `maxKLOrthogonalCard`, `maxOrthogonalDim`, neighborhoods, `nonOrthGraph`, and isometry invariance.
- [`GraphTheory.lean`](Papers/arxiv_2101_09597/GraphTheory.lean): Ramsey numbers ($R(3,3)=6$, $R(3,4)=9$, $R(3,16) \le 127$), $C_5$-characterization (Lemma 3.1), Turán's theorem (Lemma 7.2), and `nonOrthGraph` clique bridges.
- [`BilinearStructure.lean`](Papers/arxiv_2101_09597/BilinearStructure.lean): Congruence and normal-form classification (reusing `Matrix.blockHyperbolic` and `LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_one_or_blockHyperbolic`), structure of orthogonal sets (Lemma 3.2), exact maximal isotropic dimension $d_n$, Lemma 3.3, and Berlekamp's bound over $\mathbb{F}_2$ (Lemma 3.4 + counterexample and repair).
- [`CharacterSums.lean`](Papers/arxiv_2101_09597/CharacterSums.lean): Subgroup orthogonality (Lemma 5.1 via `AddChar.sum_addSubgroup_eq_ite`), trace additive character `AddChar.FiniteField.stdAddChar` and nontriviality (Lemma 5.2), bilinear character sums (Lemma 5.3), and orthogonal pair counting (Lemma 7.1).
- [`Preparations.lean`](Papers/arxiv_2101_09597/Preparations.lean): Lemmas 3.5–3.11, Remark 3.8, and Proposition 3.12 (the Ahmadi–Mohammadian $3q^{n/2}$ upper bound).
- [`GeneralBound.lean`](Papers/arxiv_2101_09597/GeneralBound.lean): Section 7 proof of Theorem 2.3, counterexample for $k > q$, division-free inequality, and sharp bound for $2 \le k \le q$.
- [`CharacterBound.lean`](Papers/arxiv_2101_09597/CharacterBound.lean): Section 5 character-sum proof of Theorem 2.1 for even $n \ge 2$, $\varepsilon(\mathcal{B}) = 1$, and all odd prime powers $q \ge 3$.
- [`Examples.lean`](Papers/arxiv_2101_09597/Examples.lean): Odd-characteristic lower-bound constructions (Examples 1.2–1.4, general $\varepsilon = \gamma$ construction, Ahmadi–Mohammadian bound, $(4, 2)$ construction).
- [`ExamplesCharTwo.lean`](Papers/arxiv_2101_09597/ExamplesCharTwo.lean): Characteristic-two lower-bound constructions (Examples 1.5–1.7, Ahmadi–Mohammadian bound over $\mathbb{F}_2$, Remark 6.7).
- [`OddCharacteristic.lean`](Papers/arxiv_2101_09597/OddCharacteristic.lean): Section 4 proof of Theorem 2.1 (Lemma 4.1, Proposition 4.2, Lemma 4.3 counterexample and repair) and exact $\mathcal{S}_{3,2}$ formulas for odd $q$.
- [`CharTwo.lean`](Papers/arxiv_2101_09597/CharTwo.lean): Section 6 proof of Theorem 2.2 (Lemmas 6.1–6.2, Propositions 6.3–6.4, Lemma 6.5, Proposition 6.6 with proof-step counterexamples and repaired proof) and exact $\mathcal{S}_{3,2}(2, n, \mathcal{B})$ formulas.

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source (`main.tex`, corresponding to `arXiv:2101.09597`) during formalization, together with compiling Lean 4 counterexamples on the paper's canonical bilinear-form carriers and the sharp repaired statements proved in this formalization.

---

### 1. Lemma 3.4 (``, `main.tex` lines 394–403): off-by-one shift for $n \ge 6$

- **Source statement**: With $(k, \ell)$-orthogonal sets defined as subsets of $\mathbb{F}_q^n \setminus \{\bm{0}\}$ (``, `main.tex` lines 134–140), Lemma 3.4 states for the dot-product form on $\mathbb{F}_2^n$ that
  $$\mathcal{S}_{2,2}(2, n, \cdot) = \begin{cases} 1 + 2^{(n-1)/2}, & n \ge 7 \text{ odd}, \\ 2^{n/2}, & n \ge 6 \text{ even}. \end{cases}$$
- **Discrepancy**: In Berlekamp's theorem on self-orthogonal / orthogonal subsets of $\mathbb{F}_2^n$, the maximal orthogonal set includes $\bm{0} \in \mathbb{F}_2^n$. Under Definition 1.1 (``), which excludes $\bm{0}$, the maximal size is reduced by $1$ for every $n \ge 6$: it equals $2^{(n-1)/2}$ for odd $n \ge 7$ and $2^{n/2} - 1$ for even $n \ge 6$. In particular, for $n = 6$ and $n = 7$ the true values are $7 \neq 2^3$ and $8 \neq 1 + 2^3$.
- **Counterexample in Lean**: `Papers.arxiv_2101_09597.berlekamp_source_formula_counterexample` (`Papers/arxiv_2101_09597/BilinearStructure.lean`) proves $\mathcal{S}_{2,2}(2, 6, \cdot) \neq 2^{6/2}$ and $\mathcal{S}_{2,2}(2, 7, \cdot) \neq 1 + 2^{(7-1)/2}$.
- **Repaired theorem**: `Papers.arxiv_2101_09597.maxKLOrthogonalCard_two_two_dotProductForm_zmod_two` (`Papers/arxiv_2101_09597/BilinearStructure.lean`) proves the exact formula for all $n \ge 1$ (giving $n$ for $n \le 5$, $2^{(n-1)/2}$ for odd $n \ge 7$, and $2^{n/2} - 1$ for even $n \ge 6$).

---

### 2. Theorem 2.3 (``, `main.tex` lines 313–319 and proof lines 1257–1260): missing hypothesis $k \le q$

- **Source statement**: For any odd prime power $q$, integer $k \ge 2$, and non-degenerate symmetric bilinear form $\mathcal{B}$ on $\mathbb{F}_q^n$, Theorem 2.3 states
  $$|S| \le \left(k - 1 + \frac{(k-1)^2}{q - k + 1}\right) (q^{n/2} + 1).$$
- **Discrepancy**: The proof (`main.tex` lines 1257–1260) derives the unconditional quadratic inequality
  $$\left(\frac{1}{k - 1} - \frac{1}{q}\right)|S| \le q^{n/2} + 1$$
  and divides both sides by $\frac{1}{k - 1} - \frac{1}{q} = \frac{q - k + 1}{q(k - 1)}$. That coefficient vanishes at $k = q + 1$ and is strictly negative for $k \ge q + 2$, reversing the inequality and yielding a negative right-hand side. For example, taking $q = 3$, $n = 2$, $k = 5$, the dot-product form on $\mathbb{F}_3^2$, and $S = \{(1, 0)\}$ gives a $(5, 2)$-orthogonal set of size $1$ with $q - k + 1 = -1 \neq 0$, whereas the stated right-hand side is $-48$.
- **Counterexample in Lean**: `Papers.arxiv_2101_09597.thm_k2OS_unrestricted_counterexample` (`Papers/arxiv_2101_09597/GeneralBound.lean`) certifies this failure for $q = 3, n = 2, k = 5$.
- **Repaired theorems**: `Papers.arxiv_2101_09597.sub_add_one_mul_card_le_of_isKLOrthogonal` proves the unconditional division-free inequality $(q - k + 1)|S| \le q(k - 1)(q^{n/2} + 1)$ for all $k \ge 2$, and `Papers.arxiv_2101_09597.card_le_of_isKLOrthogonal_k_two` / `maxKLOrthogonalCard_k_two_le` (`Papers/arxiv_2101_09597/GeneralBound.lean`) prove the sharp divided bound under the hypothesis $2 \le k \le q$.

---

### 3. Lemma 4.3 (``, `main.tex` lines 662–680): missing non-orthogonality hypothesis on $\bm{z}$

- **Source statement**: Let $q$ be an odd prime power, let $S \subset \mathbb{F}_q^n$ be $(3, 2)$-orthogonal with respect to a non-degenerate symmetric bilinear form $\mathcal{B}$, and let $\{\bm{v}, \bm{w}\} \subset S$ be linearly independent self-orthogonal vectors with $\mathcal{B}(\bm{v}, \bm{w}) \neq 0$. Lemma 4.3 (`main.tex` lines 662–668) asserts that for every $\bm{z} \in S_{\bm{vw}} = S \cap \{\bm{v}, \bm{w}\}^\perp$, one has $|R_{\bm{z}}| \le 3q^{d_n - 1} - 3$. (Section 4 subsequently invokes Lemma 4.3 under Proposition 4.2 (``) in Case 1 (`main.tex` lines 684–688), where $\bm{z} \in S_{\bm{vw}}^* = S_{\bm{vw}} \setminus (V_{\bm{v}} \cup V_{\bm{w}})$ has an edge to $R_{\bm{v}} \cup R_{\bm{w}}$.)
- **Discrepancy**: The proof (`main.tex` lines 675–680) uses $|R_{\bm{z}}| \le (|V_{\bm{v}} \cap V_{\bm{z}}| - 1) + (|V_{\bm{w}} \cap V_{\bm{z}}| - 1) + |R_{\bm{z}} \cap S_{\bm{vw}}|$ and asserts at line 679 that $V_{\bm{v}} \neq V_{\bm{z}}$ because $\bm{w} \in V_{\bm{v}} \setminus V_{\bm{z}}$ (so $|V_{\bm{z}} \cap V_{\bm{v}}| \le q^{d_n - 1}$, and symmetrically $|V_{\bm{z}} \cap V_{\bm{w}}| \le q^{d_n - 1}$). However, $\bm{z} \in \{\bm{v}, \bm{w}\}^\perp$ only prevents $\bm{v}, \bm{w}$ from lying in $R_{\bm{z}}$, not in its span $V_{\bm{z}} = \langle R_{\bm{z}} \rangle$: when $\bm{z}$ is orthogonal to $V_{\bm{w}}$ and non-orthogonal to $V_{\bm{v}}$ (or vice versa), $V_{\bm{z}}$ can equal $V_{\bm{v}}$ and contain $\bm{w}$. Specifically, in $\mathbb{F}_7^5$ with `oddNormalForm 5 1` ($d_5 = 2$), $\bm{v} = (1,1,0,0,0)$, $\bm{w} = (1,-1,0,0,0)$, $\bm{z} = (0,0,1,1,1)$, and $S = R_{\bm{v}} \cup R_{\bm{w}} \cup \{\bm{z}\}$ satisfies both Lemma 4.3's hypotheses and all Proposition 4.2 + Case 1 conditions ($\bm{z} \in S_{\bm{vw}}^*$ with an edge to $\bm{u} = (1,-1,1,-1,0) \in R_{\bm{v}}$), yet $V_{\bm{z}} = V_{\bm{v}}$, $\bm{w} \in V_{\bm{z}}$, $|R_{\bm{z}} \cap V_{\bm{v}}| = 36$, $R_{\bm{z}} \cap V_{\bm{w}} = \emptyset$, and $|R_{\bm{z}}| = 36 > 18 = 3 \cdot 7^{d_5 - 1} - 3$.
- **Counterexample in Lean**: `Papers.arxiv_2101_09597.lem_vz_source_counterexample` (`Papers/arxiv_2101_09597/OddCharacteristic.lean`).
- **Repaired theorem and impact on Theorem 2.1**: `Papers.arxiv_2101_09597.card_selfOrthNeigh_pairOrth_le` (`Papers/arxiv_2101_09597/OddCharacteristic.lean`) proves $|R_{\bm{z}}| \le 3q^{d_n - 1} - 3$ when $\bm{z}$ is either non-orthogonal to both $V_{\bm{v}}$ and $V_{\bm{w}}$, or orthogonal to both. Theorem 2.1 itself remains completely true: `Papers.arxiv_2101_09597.card_le_of_odd_card` handles the one-sided case (where $\bm{z}$ is non-orthogonal to $V_{\bm{v}}$ and orthogonal to $V_{\bm{w}}$, or symmetrically) directly, since then $R_{\bm{z}}$ misses $R_{\bm{w}}$ (or $R_{\bm{v}}$) and the $(3, 2)$-orthogonality constraint bounds the remaining contribution to $S_{\bm{v}\bm{w}}$ without needing $|R_{\bm{z}}| \le 3q^{d_n - 1} - 3$.

---

### 4. Proposition 6.6, even $n$ proof (``, `main.tex` lines 1158–1167): two intermediate inequality slips

- **Source proof steps**:
  1. Line 1160 states that for a self-orthogonal $\bm{v} \in S$ with $t = |T_{\bm{v}}| \ge 1$ non-self-orthogonal neighbors, $|S_{\bm{v}}| \le 2^{\lfloor (n - 1 - t)/2 \rfloor - 1} + t \le 2^{n/2 - 2} + 1$.
  2. Line 1166 states that $2^{n/2 - 2} \ge \frac{(n - 2)(n - 1)}{2}$ for all even $n \ge 18$.
- **Discrepancy**:
  1. At $t = 2$ (for any even $n \ge 6$), $\lfloor (n - 3)/2 \rfloor = n/2 - 2$, while Lemma 6.2 (``) only gives $|R_{\bm{v}}| \le 2^{\lfloor (n - 1 - t)/2 \rfloor}$ (not $2^{\lfloor (n - 1 - t)/2 \rfloor - 1}$), so $|S_{\bm{v}}|$ can reach $2^{n/2 - 2} + 2 > 2^{n/2 - 2} + 1$. Indeed, explicit $(3, 2)$-orthogonal sets in $\mathbb{F}_2^6$ (with $|S_{\bm{v}}| = 4 > 3$) and $\mathbb{F}_2^{12}$ (with $|S_{\bm{v}}| = 18 > 17$) violate both stated inequalities at $t = 2$.
  2. At $n = 18$, $2^{18/2 - 2} = 128 < 136 = \frac{16 \cdot 17}{2}$.
- **Counterexample in Lean**: `Papers.arxiv_2101_09597.prop6_even_step_counterexample` (`Papers/arxiv_2101_09597/CharTwo.lean`) certifies both the $n = 6$ and $n = 12$ counterexamples to line 1160 and the numerical failure $2^7 < 136$ at $n = 18$.
- **Repaired proof**: Proposition 6.6 (`Papers.arxiv_2101_09597.card_le_dotProductForm_zmod_two_of_exists_nonSelfOrth`, `Papers/arxiv_2101_09597/CharTwo.lean`) remains true for all even $n \ge 18$. The sharp bound $|S_{\bm{v}}| \le 2^{n/2 - 2} + 2$ suffices for all even $n \ge 20$ because $2^{n/2 - 2} \ge \frac{(n - 2)(n - 1)}{2} + 1$, and for $n = 18$ we replace the quadratic Ramsey bound $\binom{n - 1}{2}$ with the sharper upper bound $R(3, 16) \le 127 < 128$ (`cliqueRamsey_three_sixteen_le` in `GraphTheory.lean`).

---

### 5. Proposition 6.6, odd $n$ proof (``, `main.tex` lines 1181–1184): intermediate set-equality and degree bound

- **Source proof step**: For odd $n \ge 21$ and pairwise orthogonal $\bm{x}, \bm{y}, \bm{z} \in D$ with pairwise disjoint $R_{\bm{x}}, R_{\bm{y}}, R_{\bm{z}}$, lines 1182–1183 assert $S_{\bm{z}} = S_{\bm{z}} \cap S_{\bm{x}\bm{y}}$ and $|S_{\bm{z}}| \le 1 + 2^{(n - 1)/2 - 2}$.
- **Discrepancy**: Pairwise disjointness of $R_{\bm{x}}, R_{\bm{y}}, R_{\bm{z}}$ implies $R_{\bm{z}} \subset S_{\bm{x}\bm{y}}$, but does not prevent elements of $T_{\bm{z}}$ from lying in $S_{\bm{x}} \cup S_{\bm{y}}$ (i.e., being non-orthogonal to $\bm{x}$ or $\bm{y}$). Consequently, $S_{\bm{z}}$ can strictly contain $S_{\bm{z}} \cap S_{\bm{x}\bm{y}}$, and $|S_{\bm{z}}|$ can exceed $1 + 2^{(n - 1)/2 - 2}$. Already in $\mathbb{F}_2^7$, there is a $7$-element $(3, 2)$-orthogonal set $S$ with pairwise orthogonal $\bm{x}, \bm{y}, \bm{z} \in D$ and pairwise disjoint $R_{\bm{x}}, R_{\bm{y}}, R_{\bm{z}}$ satisfying $S_{\bm{z}} \neq S_{\bm{z}} \cap S_{\bm{x}\bm{y}}$ and $|S_{\bm{z}}| = 4 > 3 = 1 + 2^{(7-1)/2 - 2}$.
- **Counterexample in Lean**: `Papers.arxiv_2101_09597.prop6_odd_step_counterexample` (`Papers/arxiv_2101_09597/CharTwo.lean`).
- **Repaired proof**: Proposition 6.6 remains true for all odd $n \ge 21$. Applying Lemma 3.2 (``) to the orthogonal set $R_{\bm{z}} \cup \{\bm{x}, \bm{y}\}$ yields $\dim V_{\bm{z}} \le (n - 3)/2$, giving $|R_{\bm{z}}| \le 2^{(n - 1)/2 - 1} - 1$ (and $|S_{\bm{z}}| \le 2^{(n - 1)/2 - 2} + 3$ when $|T_{\bm{z}}| \ge 2$ or via the direct sum bound), which yields the exact inequality already used at `main.tex` line 1193.
