# The number of distinguishing colorings of a Cartesian product graph (`arXiv:2108.00635`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2108.00635v2` (*The number of distinguishing colorings of a
Cartesian product graph*, *Quaestiones Mathematicae*, 2024) by Saeid Alikhani and Mohammad Hadi
Shekarriz.

## Formalization Notes

The notes below record statement discrepancies identified in the staged LaTeX source
`CartesianQM.tex` (`arXiv:2108.00635v2`, updated `2024-02-08`, titled *"The number of
distinguishing colorings of a Cartesian product graph"*; published in *Quaestiones Mathematicae*,
DOI `10.2989/16073606.2023.2274580`), together with Lean counterexamples on canonical
`SimpleGraph` carriers and the corresponding amended statements.

---

### 1. Boundary Range $n \ge 2$ for $\Phi_k(P_n)$ (Section 2.1, line 168)

- **Source location**: `CartesianQM.tex`, Section 2.1, line 168
  (`arXiv:2108.00635v2`).
- **Source statement**: *"Moreover, one can easily verify that for $n, k \geq 1$, we have
  $\Phi_k(P_n) = \frac{1}{2}(k^n - k^{\lceil \frac{n}{2} \rceil})$..."*
- **Note**: At $n = 1$, the path graph $P_1$ on one vertex is asymmetric
  ($|\mathrm{Aut}(P_1)| = 1$), so every $k$-coloring is distinguishing and pairwise
  non-equivalent, giving $\Phi_k(P_1) = k$. In contrast, the formula
  $\frac{1}{2}(k^1 - k^{\lceil 1/2 \rceil}) = \frac{1}{2}(k - k) = 0$ disagrees with
  $\Phi_k(P_1) = k$ for every $k \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2108_00635.distColoringOrbitCount_pathGraph_one` and
  `Papers.arxiv_2108_00635.distColoringOrbitCount_pathGraph_one_rat_ne` in
  `Papers/arxiv_2108_00635/Thresholds.lean`.
- **Formalized statement**: For all $n \ge 2$ and all $k \ge 0$,
  $\Phi_k(P_n) = \frac{1}{2}(k^n - k^{\lceil n/2 \rceil})$, proved in both rational and exact
  natural-number forms as `Papers.arxiv_2108_00635.distColoringOrbitCount_pathGraph` and
  `Papers.arxiv_2108_00635.distColoringOrbitCount_pathGraph_nat`.

---

### 2. Necessity Direction in the Holographic Characterization (Section 3, Lemma 3.1)

- **Source location**: `CartesianQM.tex`, Section 3, lines 265, 269, 271,
  and Lemma 3.1 (lines 275–288; `arXiv:2108.00635v2`).
- **Source statement**: Section 3 defines $\check{Q}_i^{u_j}$ and $\check{Q}_i^{u_t}$ (and
  similarly $\hat{\overline{Q_i^e}}$ and $\hat{\overline{Q_i^{e'}}}$) to be *$\alpha$-equivalent*
  when there is a color-preserving isomorphism lifting $\alpha$ **or $\alpha^{-1}$**, and defines
  $G_i^f \simeq G_j^f$ when there is a total-color-preserving isomorphism from $G_i^f$ to $G_j^f$
  (where fiber colors are isomorphism classes of colored quotient layers). Lemma 3.1 states that a
  total coloring $f$ of a connected Cartesian prime factorization $G = G_1 \square \cdots \square
  G_k$ ($k \ge 2$) is distinguishing if and only if conditions (i) and (ii) hold.
- **Note**: The sufficiency direction (`(i) ∧ (ii) → f is distinguishing`) holds as stated
  (including the refinement to $\alpha \in \mathrm{Aut}^F(Q_i)$ on lines 293–294). For the
  necessity direction (`f is distinguishing → (i) ∧ (ii)`), two independent issues arise:
  1. In condition (ii), allowing each vertex $v \in V(G_i)$ to choose independently between the
     lifting of $\alpha$ and the lifting of $\alpha^{-1}$ allows a distinguishing coloring to be
     flagged as failing condition (ii) whenever $\alpha$ has order at least $3$ ($\alpha \ne
     \alpha^{-1}$). On $P_4 \square C_3$ ($k = 2$, connected Cartesian prime factors), coloring
     the four $C_3$-fibers as $(1,0,0)$, $(1,1,0)$, $(1,0,1)$, and $(0,1,0)$ produces a
     distinguishing vertex $2$-coloring satisfying condition (i), yet for the $3$-cycle rotation
     $\alpha \in \mathrm{Aut}(C_3)$ and path reversal $\beta \in \mathrm{Aut}(P_4) \setminus
     \{\mathrm{id}\}$, every fiber $\check{Q}_1^v$ is mapped color-preservingly to
     $\check{Q}_1^{\beta(v)}$ by either $\alpha$ (at $v = 0, 2$) or $\alpha^{-1}$ (at $v = 1, 3$).
  2. In condition (i), testing fiber equivalence $G_i^f \simeq G_j^f$ via un-coordinated
     color-preserving isomorphisms $\check{Q}_i^u \to \check{Q}_j^{\beta(u)}$ chosen independently
     for each $u \in V(G_i)$ fails on $P_5 \square P_5$ ($k = 2$, connected Cartesian prime
     factors): coloring $\{(0,1), (3,0), (1,4), (4,3), (1,2), (2,1)\}$ red produces a
     distinguishing vertex $2$-coloring whose row $u$ and column $u$ are color-preservingly
     isomorphic copies of $P_5$ for every $u \in \{0, 1, 2, 3, 4\}$ (via reversal for
     $u \in \{0, 1, 3, 4\}$ and identity for $u = 2$).
- **Lean counterexamples**: `Papers.arxiv_2108_00635.not_literal_alphaEquiv_necessity` (on
  $P_4 \square C_3$) and `Papers.arxiv_2108_00635.not_literal_holographic_necessity` (on
  $P_5 \square P_5$) in `Papers/arxiv_2108_00635/HolographicExamples.lean`.
- **Amended statements**:
  - Literal sufficiency (including the $\mathrm{Aut}^F(Q_i)$ refinement):
    `Papers.arxiv_2108_00635.isDistinguishing_piBoxProd_of_holographic` and
    `Papers.arxiv_2108_00635.isDistinguishing_piBoxProd_of_holographic_factorAut` in
    `Papers/arxiv_2108_00635/Holographic.lean`.
  - Exact two-sided characterizations using directed $\alpha$-liftings (`IsDirectedAlphaEquivLayer`,
    `IsDirectedAlphaEquivEdge`) and coordinated quotient isomorphisms
    (`AreCoordinatedHolographicEquiv`) for total, vertex, and edge colorings:
    `Papers.arxiv_2108_00635.isDistinguishing_piBoxProd_iff_coordinated`,
    `Papers.arxiv_2108_00635.isDistinguishing_piBoxProd_iff_coordinated_factorAut`,
    `Papers.arxiv_2108_00635.isDistinguishingVertexColoring_piBoxProd_iff_coordinated`, and
    `Papers.arxiv_2108_00635.isDistinguishingEdgeColoring_piBoxProd_iff_coordinated`.

---

### 3. Monochromatic Boundary Fibers in Example 3.1 (Section 3, lines 301–303)

- **Source location**: `CartesianQM.tex`, Section 3, Example 3.1 (lines 301–303) and Figure 1
  (lines 305–325; `arXiv:2108.00635v2`).
- **Source statement**: For $G_1 = P_4 \square P_5$ with $(2, 2)$ and $(3, 4)$ colored red and all
  other vertices black, *"for each pair of vertices $u, v \in P_4$, $P_4^u$ and $P_4^v$ are not
  $\mathrm{id}$-equivalent. Similarly, for each pair of vertices $u', v' \in P_5$, $P_5^{u'}$ and
  $P_5^{v'}$ are not $\mathrm{id}$-equivalent."*
- **Note**: In Figure 1 ($0$-based red vertices $(1, 1)$ and $(2, 3)$ on $\mathrm{Fin}\ 4
  \times \mathrm{Fin}\ 5$), the boundary rows $u = 0$ and $v = 3$ in $P_4$ (as well as columns
  $0$, $2$, and $4$ in $P_5$) are entirely black, and are therefore $\mathrm{id}$-equivalent to
  each other. What holds — and establishes the conclusion of Example 3.1 that testing only
  $\alpha = \mathrm{id}$ in Lemma 3.1(ii) is insufficient — is that condition (ii) restricted to
  $\alpha = \mathrm{id}$ holds on both factors (since reversal maps row $1$ to row $2$ and column
  $1$ to column $3$, which are not $\mathrm{id}$-equivalent).
- **Lean formalization**: `Papers.arxiv_2108_00635.idNotEnough_rows_zero_three_id_equiv` and
  `Papers.arxiv_2108_00635.idNotEnough_properties` in
  `Papers/arxiv_2108_00635/HolographicExamples.lean`.

---

### 4. Omitted `+ 1` in the Mixed-Power Distinguishing Threshold Formula (Section 4, Theorem 4.3)

- **Source location**: `CartesianQM.tex`, Section 4, Theorem 4.3, lines
  417–420 (`arXiv:2108.00635v2`).
- **Source statement**: For $G = G_1^{t_1} \square G_2^{t_2} \square \cdots \square G_k^{t_k}$
  decomposed into prime factors,
  $$\theta(G) = \max\left\{ (\theta(G_i^{t_i}) - 1) \cdot \frac{|G|}{|G_i^{t_i}|} \;:\;
    i = 1, \dots, k \right\}.$$
- **Note**: Compared with Theorem 4.1 (the special case $t_1 = \cdots = t_k = 1$), the
  display equation omits the trailing `$+ 1$`. On $G = P_2^2 \square P_3^2$ ($k = 2$, connected
  non-isomorphic Cartesian prime factors $P_2, P_3$ with $t_1 = t_2 = 2$), $|G| = 36$,
  $\theta(P_2^2) = 4$, and $\theta(P_3^2) = 7$, so the maximum without $+ 1$ equals
  $\max\{3 \cdot 9, 6 \cdot 4\} = 27$, whereas $\theta(P_2^2 \square P_3^2) = 28$. Similarly, on
  $P_2 \square P_3$ ($t_1 = t_2 = 1$), the expression without $+ 1$ gives $4$ whereas
  $\theta(P_2 \square P_3) = 5$.
- **Lean counterexamples**:
  `Papers.arxiv_2108_00635.distinguishingThreshold_pathTwoSq_box_pathThreeSq_ne_unrepaired`
  ($28 \ne 27$) and
  `Papers.arxiv_2108_00635.distinguishingThreshold_pathTwo_box_pathThree_ne_unrepaired`
  ($5 \ne 4$) in `Papers/arxiv_2108_00635/Thresholds.lean`.
- **Formalized statement**: Adding $+ 1$,
  $$\theta(G) = \max\left\{ (\theta(G_i^{t_i}) - 1) \cdot \frac{|G|}{|G_i^{t_i}|} \;:\;
    i = 1, \dots, k \right\} + 1,$$
  proved in natural-number and rational forms as
  `Papers.arxiv_2108_00635.distinguishingThreshold_piBoxProd_boxPower`,
  `Papers.arxiv_2108_00635.distinguishingThreshold_piBoxProd_boxPower_of_one_le`, and
  `Papers.arxiv_2108_00635.distinguishingThreshold_piBoxProd_boxPower_rat` in
  `Papers/arxiv_2108_00635/Thresholds.lean`.

## Source & Attribution

- **Title**: *The number of distinguishing colorings of a Cartesian product graph*
- **Author(s)**: Saeid Alikhani, Mohammad Hadi Shekarriz
- **Copyright**: Copyright © 2021 Saeid Alikhani, Mohammad Hadi Shekarriz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00635 (`arXiv:2108.00635v2`, updated `2024-02-08`,
  originally submitted `2021-08-02`); DOI: https://doi.org/10.2989/16073606.2023.2274580;
  *Quaestiones Mathematicae*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, preliminary theorem, lemma, main theorem, example, and figure in the staged
preprint (`CartesianQM.tex`, `arXiv:2108.00635v2`, Sections 1–5) is formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or custom
axioms, exported through `Papers/arxiv_2108_00635.lean` inside `namespace Papers.arxiv_2108_00635`.

In particular, the Imrich–Miller automorphism decomposition theorem for Cartesian products of
connected Cartesian prime graphs (Theorem 2.2) is proved unconditionally from Cartesian
box-product common refinement rather than assumed externally. Four statement discrepancies in the
staged `v2` preprint (including the necessity direction of Lemma 3.1 under
symmetric/un-coordinated fiber equivalence and an omitted `+ 1` in Theorem 4.3) are documented
with concrete counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Guide & Paper Correspondence

| Paper section | Module | Main formalized content |
|:--- |:--- |:--- |
| Sections 1, 2.1 & Eq. (5.1) | `Papers/arxiv_2108_00635/Defs.lean` | $D(G)$ (`distinguishingNumber`), coloring equivalence (`ColoringsEquiv`), orbit counts $\Phi_k(G)$ (`distColoringOrbitCount`) and $\varphi_k(G)$ (`exactDistColoringOrbitCount`), Eq. (2.1) (`distColoringOrbitCount_eq_sum_choose_mul`), Eq. (5.1) (`exactDistColoringOrbitCount_eq_sub_sum`), threshold $\theta(G)$ (`distinguishingThreshold`), Theorem 2.1 (`exactDistColoringOrbitCount_eq_div_card_aut`, `exactDistColoringOrbitCount_rat_eq_div_card_aut`), cycle count $c(\alpha)$ (`autCycleCount`) and Eq. (1.1) (`distinguishingThreshold_eq_sSup_autCycleCount_add_one`), motion $m(\alpha), m(G)$ and the motion lower bound (commented out in v2; `card_sub_graphMotion_add_two_le_distinguishingThreshold`), $K_n$ formulas, and $\theta(G) = 2 \iff G \cong K_2 \vee G \cong \overline{K}_2$ (`distinguishingThreshold_eq_two_iff`). |
| Section 2.2 | `Papers/arxiv_2108_00635/CartesianPrime.lean` | Cartesian primality (`IsCartesianPrime`) and relative primality (`AreRelativelyPrime`), primality of $P_n$, $K_n$, $C_n$ ($n \ne 4$), and prime-order graphs, non-primality of $C_4 \cong P_2 \square P_2$, factor layers $G_i^v$, quotient subgraphs $Q_i$ and $G \cong G_i \square Q_i$, $\mathrm{Aut}^F(G)$ (`factorAutSubgroup`), Theorem 2.2 (`aut_piBoxProd_decomposition`, `aut_piBoxProd_decomposition_unique`), $\mathrm{Aut}(G^k) \cong \mathrm{Sym}(k) \ltimes \mathrm{Aut}(G)^k$ (`boxPowerAutEquiv`, `natCard_aut_boxPower`), and automorphism classifications for $P_n$ and $C_n$. |
| Section 3 & Figures 1–3 | `Papers/arxiv_2108_00635/Holographic.lean`, `Papers/arxiv_2108_00635/HolographicExamples.lean` | Total colorings (`TotalColoring`) with vertex/edge embeddings, quotient layer liftings $\check{Q}_i^u$, cross-edge slice graphs $\overline{Q_i^e}$ and $\hat{\overline{Q_i^e}}$, Lemma 3.1 sufficiency (`isDistinguishing_piBoxProd_of_holographic`, `isDistinguishing_piBoxProd_of_holographic_factorAut`), exact two-sided characterizations (`isDistinguishing_piBoxProd_iff_coordinated`, `isDistinguishing_piBoxProd_iff_coordinated_factorAut`, vertex and edge specializations), necessity counterexamples on $P_4 \square C_3$ and $P_5 \square P_5$, and Examples 3.1–3.3 (`idNotEnough_properties`, `allRedundant_properties`, `distEx_properties`). |
| Sections 1, 2.1 & 4 | `Papers/arxiv_2108_00635/Thresholds.lean` | $D(K_{n,n}) = n + 1$, $D(P_n) = 2$, $D(C_n)$ for $n \ge 3$, $\Phi_k(P_n)$, $\theta(P_m) = \lceil m/2 \rceil + 1$, $\theta(C_n) = \lfloor n/2 \rfloor + 2$, Theorem 4.1 (`distinguishingThreshold_piBoxProd`), Theorem 4.2 (`distinguishingThreshold_boxPower`, `distinguishingThreshold_boxPower_rat`), amended Theorem 4.3 (`distinguishingThreshold_piBoxProd_boxPower`, `distinguishingThreshold_piBoxProd_boxPower_rat`), counterexamples without `+ 1`, and a 3-factor mixed-power witness $\theta(P_3^2 \square P_4^1 \square C_5^2) = 601$. |
| Section 5 & Figure 4 | `Papers/arxiv_2108_00635/Grids.lean` | $\mathrm{Aut}(P_m \square P_n) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, $\mathrm{Aut}(P_n^2) \cong D_8$, reflection-pair rotation invariance and the three $P_4 \square P_4$ colored grids of Figure 4, Theorem 5.1 (`distColoringOrbitCount_rectGrid`), Theorem 5.2 (`distColoringOrbitCount_squareGrid`), grid distinguishing numbers, and Eq. (5.1) specializations (`exactDistColoringOrbitCount_rectGrid_eq_sub_sum`, `exactDistColoringOrbitCount_squareGrid_eq_sub_sum`). |

## Verification

Build and verify this formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_00635
lake exe module-system Papers.arxiv_2108_00635
```
