# Generalized Turán Problems for $K_{2, t}$ (`arxiv-2107.10610`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dániel Gerbner, *Generalized Turán problems for $K_{2,t}$*
(`arXiv:2107.10610v1`, DOI `10.37236/10588`, *The Electronic Journal of Combinatorics*).

## Scope

- **Fidelity & Formalization notes**: Every compiled definition, construction, proposition, theorem, corollary,
  and small-$n$ benchmark in `main.tex` (lines 1–502) is formalized.
  Where literal statements in `arXiv:2107.10610v1` fail mathematically (Theorems 1.1, 1.2, 2.1,
  Corollary 2.2, Proposition 3.1 at $r = 0$ and $t = 1$, Claim 3.2, Proposition 3.3's second
  equality at $t = 2$, and Theorem 1.3 branch 4 on stars $K_{1, t + 1}$), explicit counterexamples
  and complete/sharp repairs are proved and documented in `## Formalization Notes`.

## Formalization Notes

Verified mathematical discrepancies in compiled claims of Dániel Gerbner, *Generalized Turán
problems for $K_{2,t}$* (`arXiv:2107.10610v1`, `main.tex`, DOI
`10.37236/10588`). Every counterexample and adjusted formulation below is formally proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2107_10610`.

### 1. Theorem 1.1 and Theorem 2.1 (first part): literal nice trees need not be $t$-Füredi-good (`main.tex:195–197, 295`, `arXiv:2107.10610v1`)

- **Compiled claim**: Every tree on at least 3 vertices for which the greedy $(A, B)$ process leaves
  only leaves in $B$ (`IsPaperNiceTree`) is $t$-Füredi-good for every $t \ge 2$.
- **Note**: In the greedy process (`main.tex:191`), non-leaf vertices can enter $A$ while
  having degree $> 2$ in the tree (not only degree $2$). Consequently, the 8-vertex tree
  `treeCounterex8` (two $K_{1, 2}$ stars with hubs `0` (leaves `1, 2`) and `5` (leaves `6, 7`)
  joined by the length-3 path `0 - 3 - 4 - 5`, equivalently two $K_{1, 3}$ stars joined by an edge
  between one leaf of each) satisfies `IsPaperNiceTree treeCounterex8`, yet in the girth-6 book
  graph `girth6Book` (which is $K_{2, t}$-free for all $t \ge 2$), it achieves $\Omega(n^5)$ copies
  whereas $F(n, t)$ contains only $\Theta(n^{9/2})$ copies.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.isPaperNiceTree_treeCounterex8`
  - `Papers.arxiv_2107_10610.not_isFurediGood_treeCounterex8`
- **Complete characterization and sufficient subclass**:
  - **Exact iff characterization**: A finite tree $T$ is $t$-Füredi-good ($t \ge 2$) if and only if
    $\alpha_2(T, \emptyset) = |V(T)| + 1$:
    `Papers.arxiv_2107_10610.isFurediGood_isTree_iff_alpha2_eq`.
  - **Strict generality over degree-2 reducibility**: `treeCounterex6` satisfies
    $\alpha_2(\mathrm{treeCounterex6}, \emptyset) = 7$ (`alpha2_treeCounterex6_empty`) and is
    $t$-Füredi-good for all $t \ge 2$ (`isFurediGood_treeCounterex6`), even though it is not
    `IsPinnedDegreeTwoReducible` at $\emptyset$ or $\{0\}$
    (`not_isPinnedDegreeTwoReducible_treeCounterex6_zero_and_empty`).
  - **Inductive sufficient subclass**: Requiring recursive degree-2 pinned reducibility
    (`IsPinnedDegreeTwoReducible T {v₀}`, which holds for all spiders with legs of length 2 and
    all paths $P_k$, $k \ge 3$) also implies $t$-Füredi-goodness for every $t \ge 2$:
    `Papers.arxiv_2107_10610.isFurediGood_of_isPinnedDegreeTwoReducible_singleton`,
    `Papers.arxiv_2107_10610.isFurediGood_of_isSpiderLengthTwo`,
    `Papers.arxiv_2107_10610.isFurediGood_pathGraph`.

### 2. Theorem 2.1 ("Moreover" pinned-leaf bound): fails for both $\ell = 1$ and $\ell = 2$ (`main.tex:296–299`, `arXiv:2107.10610v1`)

- **Compiled claim**: For any nice tree $T$, integer $\ell \ge 1$, leaves $v_1, \dots, v_\ell$ at
  pairwise distance $> 2$, any $K_{2, t}$-free $n$-vertex graph $G$, and any
  $x_1, \dots, x_\ell \in V(G)$,
  $\mathcal{N}'(T, v_1, \dots, v_\ell, G, x_1, \dots, x_\ell) \le (1 + o(1)) (t - 1)^{(|V(T)| - 1)/2} n^{(|V(T)| - 2\ell + 1)/2}$.
- **Note**:
  - At $\ell = 1$, the 6-vertex nice tree `treeCounterex6` with leaf `0` pinned admits $\Omega(n^3)$
    pinned copies in `girth6Book`, exceeding the claimed $O(n^{5/2})$ bound.
  - At $\ell = 2$, even the 4-vertex path $P_4$ (`pathGraph 4`), which is nice and $t$-Füredi-good,
    with its two leaves `0` and `3` (distance $3 > 2$) pinned to the two hubs of `girth6Book 0 0 m`
    admits $\Omega(n)$ pinned copies, exceeding the claimed $O(n^{1/2})$ bound.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.isPaperNiceTree_treeCounterex6`,
    `Papers.arxiv_2107_10610.not_eventually_pinnedCopyCount_le_treeCounterex6`
  - `Papers.arxiv_2107_10610.isPaperNiceTree_pathGraph_four`,
    `Papers.arxiv_2107_10610.not_eventually_pinnedCopyCount_le_pathGraph_four`
- **Complete characterization and sufficient subclasses**:
  - **Exact iff characterization**: For any finite tree $T$, pinned set $S \subseteq V(T)$, and
    $t \ge 2$, the $(1 + o(1)) (t - 1)^{(|V(T)| - 1)/2} n^{(|V(T)| - 2|S| + 1)/2}$ pinned-copy upper
    bound holds if and only if $\alpha_2(T, S) + 2|S| = |V(T)| + 1$:
    `Papers.arxiv_2107_10610.eventually_pinnedCopyCount_le_iff_alpha2_eq` (with one-way bound
    `eventually_pinnedCopyCount_le_of_alpha2`; witnessed positively on `treeCounterex6` at leaf `4`
    by `alpha2_treeCounterex6_four`).
  - **Inductive sufficient subclasses**: Under `IsPinnedDegreeTwoReducible T S` (and
    non-asymptotically under `IsOddPinnedDegreeTwoReducible T S`, including all length-2 spiders),
    the exact pinned bound holds:
    `Papers.arxiv_2107_10610.eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible`,
    `Papers.arxiv_2107_10610.pinnedCopyCount_le_of_isOddPinnedDegreeTwoReducible`,
    `Papers.arxiv_2107_10610.pinnedCopyCount_le_of_isSpiderLengthTwo`.

### 3. Corollary 2.2: attaching a literal nice tree need not preserve $t$-Füredi-goodness (`main.tex:336–338`, `arXiv:2107.10610v1`)

- **Compiled claim**: Identifying an arbitrary vertex of a $t$-Füredi-good graph $H$ with a leaf of
  a nice tree $T$ produces a $t$-Füredi-good graph $H'$.
- **Note**: Gluing the middle vertex of $H = P_3$ (which is $t$-Füredi-good) to leaf `0` of
  the literal nice tree $T = \mathrm{treeCounterex6}$ yields a graph isomorphic to `treeCounterex8`,
  which is not $t$-Füredi-good for any $t \ge 2$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.glueGraphPath3TreeCounterex6Iso`
  - `Papers.arxiv_2107_10610.not_isFurediGood_glueGraph_path3_treeCounterex6`
- **Formalization**: Identifying any vertex $u_0$ of a $t$-Füredi-good graph $H$ with a vertex $v_0$
  of a tree $T$ preserves $t$-Füredi-goodness ($t \ge 2$) under the sharp pinned exponent condition
  $\alpha_2(T, \{v_0\}) + 2 = |V(T)| + 1$ (and in particular under `IsPinnedDegreeTwoReducible T {v₀}`):
  - `Papers.arxiv_2107_10610.isFurediGood_glueGraph_of_alpha2`
  - `Papers.arxiv_2107_10610.isFurediGood_glueGraph_treeCounterex6_four`
  - `Papers.arxiv_2107_10610.isFurediGood_glueGraph`

### 4. Theorem 1.2: exponent formula for non-nice trees (`main.tex:206–209`, `arXiv:2107.10610v1`)

- **Compiled claim**: For $t \ge 2$ and any non-nice tree $T$ on at least 3 vertices,
  $\mathrm{ex}(n, T, K_{2, t}) = \Theta(n^{|L| + (|A| + s)/2})$, where $L$ is the set of leaves,
  $Q' = T[B \setminus L]$, and $T - Q'$ splits into $s$ subtrees.
- **Note**:
  - Under the literal reading where $s$ counts all connected components of $T - Q'$
    (`treeComplCoreComponents T`), the star $K_{1, 3}$ has $|L| = 3$, $|A| = 0$, $s = 3$, giving
    claimed exponent $9/2$, whereas $\mathrm{ex}(n, K_{1, 3}, K_{2, t}) \le n^4$.
  - Under the non-leaf reading where $s$ counts only connected components of $T - Q'$ meeting $A$
    (`treeNonLeafBranchCount T`), the 6-vertex non-nice tree `nonNiceCounterex6` has $|L| = 4$,
    $|A| = 1$, $s = 1$, giving claimed exponent $5$, whereas
    $\mathrm{ex}(n, \mathrm{nonNiceCounterex6}, K_{2, t}) = O(n^4)$ (true invariant
    $\alpha_2(\mathrm{nonNiceCounterex6}, \emptyset) = 8$, exponent $4$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.not_theorem_1_2_literal_completeBipartiteGraph_one_three`
  - `Papers.arxiv_2107_10610.not_theorem_1_2_nonLeaf_nonNiceCounterex6`
  - `Papers.arxiv_2107_10610.not_pow_five_isBigO_generalizedExtremalNumber_nonNiceCounterex6`
- **Adjusted formulations**:
  - Universal exact order of magnitude for every finite tree $T$ and $t \ge 2$:
    $\mathrm{ex}(n, T, K_{2, t}) = \Theta(n^{\alpha_2(T, \emptyset) / 2})$, proved via
    `Papers.arxiv_2107_10610.generalizedExtremalNumber_isTree_isTheta_alpha2` (combining
    `generalizedExtremalNumber_isTree_isBigO_alpha2` and
    `generalizedExtremalNumber_isTree_isOmega_alpha2`).
  - Validity regime of the paper's formula (with non-leaf $s$): whenever `greedyTreeA T = ∅`
    (witnessed by $K_{1, d}$ for $d \ge 3$),
    `Papers.arxiv_2107_10610.generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty`
    and `Papers.arxiv_2107_10610.generalizedExtremalNumber_completeBipartiteGraph_one_isTheta`.

### 5. Proposition 3.1 and Theorem 1.3 (branch 2): boundary cases $r = 0$ and $t = 1$ (`main.tex:158, 230, 234, 240, 380–386`, `arXiv:2107.10610v1`)

- **Compiled claim**: With the explicit convention that $p, q, r$ can be $0$ (`main.tex:230`), if
  $r \le t$ and $p + q + r > t$, then
  $\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q}) = \lfloor n / (p + q + r + 1) \rfloor \mathcal{N}(K_{2, t}, K_{p + q + r + 1}) + O(1)$,
  with exact equality when $(p + q + r + 1) \mid n$. Proposition 3.1 (`main.tex:383–386`) omits an
  explicit lower bound on $t$, inheriting the standing assumption $t \ge 2$ from `main.tex:158, 234, 380`.
- **Notes**:
  - **Boundary $r = 0$**: When $r = 0$, $K_{2, 0}^{p, q} = K_{1, p} \sqcup K_{1, q}$ is disconnected,
    so a disjoint union of cliques of order $p + q + 1$ contains $K_{2, 0}^{p, q}$ as soon as there
    are at least two components. For $(p, q, r, t) = (2, 1, 0, 2)$,
    $\mathrm{ex}(n, K_{2, 2}, K_{2, 0}^{2, 1}) \le 3$ for every $n$, giving a counterexample to both
    the divisibility identity at $n = 8$ ($3 < 6$) and the $+ O(1)$ asymptotic claim.
  - **Standing condition $t \ge 2$ (failure at $t = 1$)**: When $t = 1$ and $(p, q, r) = (1, 0, 1)$,
    $K_{2, 1}^{1, 0} \cong P_4$, and every star $K_{1, n - 1}$ is $K_{2, 1}^{1, 0}$-free
    (`free_k21Pendant_star`) while containing $\binom{n - 1}{2} = \Omega(n^2)$ copies of
    $K_{2, 1} = P_3$, strictly exceeding $\lfloor n / 3 \rfloor \mathcal{N}(K_{2, 1}, K_3) + O(1) = O(n)$
    (and failing the divisibility claim already at $n = 6$: $6 < 10$). Thus the `ht : 2 ≤ t`
    hypothesis (inherited from `main.tex:158, 234, 380`) is essential.
- **Lean 4 counterexamples and formalization**:
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k22_k20Pendant_le_three`
  - `Papers.arxiv_2107_10610.prop31_r_zero_counterexample_div`
  - `Papers.arxiv_2107_10610.prop31_r_zero_counterexample_isBigO`
  - `Papers.arxiv_2107_10610.free_k21Pendant_star`
  - `Papers.arxiv_2107_10610.prop31_t_one_counterexample_div`
  - `Papers.arxiv_2107_10610.prop31_t_one_counterexample_isBigO`
- **Formalization**: Requiring $r \ge 1$ and $t \ge 2$ ($2 \le t$, $1 \le r \le t < p + q + r$),
  Proposition 3.1 and Theorem 1.3 branch 2 hold verbatim:
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_bounds`
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd`
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_isBigO`
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_isEquivalent`

### 6. Claim 3.2: adjacent-vertex threshold when $d_G(v) \ge p + q + r + 1$ (`main.tex:400–408`, `arXiv:2107.10610v1`)

- **Compiled claim**: If $d_G(v) \ge p + q + r$, then in the auxiliary multigraph $G'$ at most
  $(p + q + r)\binom{p + q + r - 1}{t}$ edges go from $v$ to vertices $w$ with $d_G(w) \ge p + r$.
- **Note**: When $v w \in E(G)$ and $d_G(v) \ge p + q + r + 1$, the edge $v w$ consumes one
  neighbor of $w$ that cannot be reused as a pendant leaf of $w$, so $K_{2, r}^{p, q}$-freeness
  only forces $d_G(w) \le p + r$ (not $p + r - 1$). On `hubFiveK4` (five copies of $K_4$ sharing
  one hub vertex `none`) with $(p, q, r, t) = (1, 1, 2, 2)$, the graph is $K_{2, 2}^{1, 1}$-free,
  $d_G(\mathrm{none}) = 15 \ge 4$, and all $15$ neighbors $w$ have $d_G(w) = 3 = p + r$, yielding
  $15$ edges in $G'$ from `none` to $\{w : d_G(w) \ge p + r\}$, strictly exceeding
  $(p + q + r)\binom{p + q + r - 1}{t} = 12$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.hubFiveK4_free_k2rPendant`
  - `Papers.arxiv_2107_10610.hubFiveK4_claim32_counterexample`
- **Formalization**: Separating the non-adjacent bound ($d_G(w) \le p + r - 1$), the adjacent
  $d_G(v) \ge p + q + r + 1$ bound ($d_G(w) \le p + r$), the $p = 0$ vanishing case, and the
  boundary $d_G(v) = p + q + r$ sum bound completes the discharging proof of Proposition 3.1:
  - `Papers.arxiv_2107_10610.claim32_repair`
  - `Papers.arxiv_2107_10610.pairCommonChooseSum_le_of_free_k2rPendant`

### 7. Proposition 3.3 (second equality at $t = 2$): $C_4$ partite-set symmetry factor (`main.tex:422–424`, `arXiv:2107.10610v1`)

- **Compiled claim**: For $r > t > 1$,
  $\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q}) = (1 + o(1)) \mathcal{N}(K_{2, t}, F(q(n), r)) = (1 + o(1)) \binom{n}{2} \binom{r - 1}{t}$.
- **Note**: While the first asymptotic equivalence
  $\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q}) \sim \mathcal{N}(K_{2, t}, F(n, r))$ holds for all
  $2 \le t < r$, when $t = 2$ each unlabelled copy of $K_{2, 2} = C_4$ has *two* opposite pairs
  that can serve as the 2-vertex partite set (`k2tFactor 2 = 4` vs `k2tFactor t = 2` for $t \ge 3$).
  Hence $\mathcal{N}(K_{2, 2}, F(n, r)) \sim \frac{1}{2} \binom{n}{2} \binom{r - 1}{2}$, not
  $\binom{n}{2} \binom{r - 1}{2}$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.not_isEquivalent_k22_quadratic_literal`
- **Adjusted formulations**:
  - First equality for all $2 \le t < r$:
    `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent`
  - Literal second equality for $3 \le t < r$:
    `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_k2rPendant_quadratic_ge_three`
  - Corrected $t = 2$ formula ($r \ge 3$):
    `Papers.arxiv_2107_10610.generalizedExtremalNumber_k22_k2rPendant_quadratic`

### 8. Theorem 1.3 (branch 4): catch-all bipartite case omits stars $K_{1, t + 1}$ (`main.tex:242, 251`, `arXiv:2107.10610v1`)

- **Compiled claim**: For $t \ge 2$, if $F$ is a bipartite graph not covered by branches 1–3
  (i.e. $F \not\sqsubseteq K_{2, t}$ and $F \not\cong K_{2, r}^{p, q}$), then
  $\mathrm{ex}(n, K_{2, t}, F) = \Omega(n^t)$.
- **Note**: For every $t \ge 2$, the star $K_{1, t + 1}$ is bipartite, is not contained in
  $K_{2, t}$, and is not isomorphic to any $K_{2, r}^{p, q}$ (whose left part has two non-adjacent
  vertices), yet every $K_{1, t + 1}$-free graph has maximum degree $\le t$, giving
  $\mathrm{ex}(n, K_{2, t}, K_{1, t + 1}) \le n t \neq \Omega(n^t)$.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2107_10610.isBipartite_star_succ`
  - `Papers.arxiv_2107_10610.free_star_succ_k2t`
  - `Papers.arxiv_2107_10610.isEmpty_iso_star_succ_k2rPendant`
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_star_succ_le`
  - `Papers.arxiv_2107_10610.not_isOmega_generalizedExtremalNumber_k2t_star_succ`
- **Formalization**: Under the exact condition $\beta(F) \ge 3$ (`IsBetaAtLeastThree`, noted by
  the author on `main.tex:251`), the construction $K_{2, n - 2}$ yields $\Omega(n^t)$:
  - `Papers.arxiv_2107_10610.generalizedExtremalNumber_k2t_isOmega_of_isBetaAtLeastThree`

## Source & Attribution

- **Title**: *Generalized Turán problems for $K_{2,t}$*
- **Author(s)**: Dániel Gerbner
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2107.10610 (`arXiv:2107.10610v1`); DOI:
  https://doi.org/10.37236/10588; *The Electronic Journal of Combinatorics*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared Library Foundations (`PaperLib/`)

- `PaperLib.Combinatorics.ExtremalGraphTheory.FurediGraph`: Füredi's algebraic $K_{2, t}$-free
  graph $F(n, t)$ over `GaloisField`, exact vertex degrees and common-neighbor counts for special
  and regular vertices, and unconditional prime-power asymptotics $q_t(n) \sim \sqrt{(t - 1) n}$
  and $|V(F(n, t))| \sim n$ via primes in arithmetic progressions.
- `PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteTuran`: Single-vertex Zykov
  symmetrization built directly on Mathlib's `SimpleGraph.replaceVertex`, the
  Győri–Pach–Simonovits theorem for complete multipartite subgraphs in $K_k$-free graphs, and
  the Gerbner–Palmer chromatic reduction
  $\mathrm{ex}(n, H, F) - \mathrm{ex}(n, H, K_k) = o(n^{|V(H)|})$ for $\chi(F) = k \ge 2$.

### Paper Modules (`Papers.arxiv_2107_10610`)

- `Defs.lean`: `IsFurediGood`, `pinnedCopyCount`, asymptotic copy count of any finite tree in
  $F(n, t)$ (`copyCount_isTree_furediGraph_isEquivalent`, `copyCount_isTree_furediGraph_isTheta`),
  the greedy $(A, B)$ partition (`greedyTreeA`, `greedyTreeB`, `greedyTreeA_eq_of_isGreedyChain`),
  literal nice trees (`IsPaperNiceTree`), and the 2-closure / $\alpha_2$ invariants (`IsTwoClosed`,
  `twoClosure`, `score2`, `alpha2`).
- `NiceTrees.lean`: Recursive degree-2 pinned reducibility (`IsPinnedDegreeTwoReducible`,
  `IsOddPinnedDegreeTwoReducible`) and sufficient-subclass formulations of Theorems 1.1 and 2.1
  (`pinnedCopyCount_le_of_isOddPinnedDegreeTwoReducible`,
  `eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible`,
  `isFurediGood_of_isPinnedDegreeTwoReducible_singleton`).
- `NiceTreesGlue.lean`: Spiders with legs of length 2 (`IsSpiderLengthTwo`,
  `pinnedCopyCount_le_of_isSpiderLengthTwo`, `isFurediGood_of_isSpiderLengthTwo`), paths $P_k$ for
  $k \ge 3$ (`isFurediGood_pathGraph`), vertex gluing (`glueGraph`), and Corollary 2.2 gluing
  theorems (`isFurediGood_glueGraph_of_eventually_pinnedCopyCount_le`, `isFurediGood_glueGraph`).
- `NiceTreesCounterex.lean`: Girth-6 book graphs (`girth6Book`,
  `free_completeBipartiteGraph_two_girth6Book`) and explicit counterexamples refuting the literal
  statements of Theorem 1.1 (`not_isFurediGood_treeCounterex8`), Theorem 2.1 at $\ell = 1$
  (`not_eventually_pinnedCopyCount_le_treeCounterex6`) and $\ell = 2$
  (`not_eventually_pinnedCopyCount_le_pathGraph_four`), and Corollary 2.2
  (`not_isFurediGood_glueGraph_path3_treeCounterex6`).
- `NonNiceTreesCover.lean`, `NonNiceTreesDecomp.lean`, `NonNiceTreesUpper.lean`: 2-cover framework
  (`HasTwoCover`, `exists_minimal_twoCover_disjoint`, `pinnedCopyCount_le_of_hasTwoCover`,
  `pinnedCopyCount_le_of_hasTwoCover_exact`), rooted tree decomposition, and 3-state dynamic program
  proving `exists_hasTwoCover_alpha2` and `generalizedExtremalNumber_isTree_isBigO_alpha2`.
- `NonNiceTreesLower.lean`, `NonNiceTreesCounterex.lean`: Universal sharp lower bounds
  (`exists_pinnedCopyCount_isOmega_alpha2`, `generalizedExtremalNumber_isTree_isOmega_alpha2`) and
  exact order of magnitude $\mathrm{ex}(n, T, K_{2, t}) = \Theta(n^{\alpha_2(T, \emptyset) / 2})$
  for every finite tree (`generalizedExtremalNumber_isTree_isTheta_alpha2`), necessity of nice trees
  for $t$-Füredi-goodness (`card_add_two_le_alpha2_of_not_isPaperNiceTree`,
  `copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree`,
  `not_isFurediGood_of_not_isPaperNiceTree`), refutations of both readings of literal
  Theorem 1.2 (`not_theorem_1_2_literal_completeBipartiteGraph_one_three`,
  `not_theorem_1_2_nonLeaf_nonNiceCounterex6`), and the exact validity regime when
  `greedyTreeA T = ∅` (`generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty`,
  witnessed by `generalizedExtremalNumber_completeBipartiteGraph_one_isTheta`).
- `TreeCharacterization.lean`: Complete iff characterizations of Theorem 1.1
  (`isFurediGood_isTree_iff_alpha2_eq`) and Theorem 2.1
  (`eventually_pinnedCopyCount_le_iff_alpha2_eq`, `eventually_pinnedCopyCount_le_of_alpha2`), sharp
  Corollary 2.2 repair (`isFurediGood_glueGraph_of_alpha2`), and separation witnesses on
  `treeCounterex6` (`alpha2_treeCounterex6_empty`, `isFurediGood_treeCounterex6`,
  `alpha2_treeCounterex6_four`, `isFurediGood_glueGraph_treeCounterex6_four`,
  `not_isPinnedDegreeTwoReducible_treeCounterex6_zero_and_empty`).
- `CountingLinear.lean`, `CountingLinearMain.lean`: Pendant graphs $K_{2, r}^{p, q}$
  (`k2rPendant`), disjoint cliques (`disjointCliquesFin`), Proposition 3.1 for
  $2 \le t$, $1 \le r \le t < p + q + r$ (`generalizedExtremalNumber_k2t_k2rPendant_bounds`,
  `generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd`,
  `generalizedExtremalNumber_k2t_k2rPendant_isBigO`,
  `generalizedExtremalNumber_k2t_k2rPendant_isEquivalent`), Claim 3.2 counterexample and repair
  (`hubFiveK4_claim32_counterexample`, `claim32_repair`), $r = 0$ and $t = 1$ counterexamples to
  literal Proposition 3.1 (`prop31_r_zero_counterexample_div`, `prop31_r_zero_counterexample_isBigO`,
  `free_k21Pendant_star`, `prop31_t_one_counterexample_div`, `prop31_t_one_counterexample_isBigO`),
  and the $n = 14$ benchmark comparing $K_9 \sqcup K_5$ ($36$ copies) with $K_{7, 7}$ ($42$ copies;
  `copyCount_k27_k9DisjointK5`, `copyCount_k27_completeBipartiteGraph_seven_seven`,
  `le_generalizedExtremalNumber_fourteen_k27_k22Pendant`).
- `CountingQuadratic.lean`: Proposition 3.3 for $2 \le t < r$
  (`generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent`,
  `generalizedExtremalNumber_k2t_k2rPendant_quadratic_ge_three`,
  `generalizedExtremalNumber_k22_k2rPendant_quadratic`, `not_isEquivalent_k22_quadratic_literal`),
  and Theorem 1.3 branches 1 (`generalizedExtremalNumber_k2t_eq_zero_of_isContained`), 4
  (`generalizedExtremalNumber_k2t_isOmega_of_isBetaAtLeastThree` and star counterexample
  `not_isOmega_generalizedExtremalNumber_k2t_star_succ`), and 5
  (`generalizedExtremalNumber_k2t_chromaticNumber_isEquivalent`).

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Status | Formalization (`Papers.arxiv_2107_10610.*`) |
| --- | --- | --- |
| Greedy $(A, B)$ order-independence (L191) | Proved | `greedyTreeA_eq_of_isGreedyChain` |
| Tree copy count in $F(n, t)$ (L211, L285–288) | Proved | `copyCount_isTree_furediGraph_isEquivalent`, `copyCount_isTree_furediGraph_isTheta` |
| Non-nice trees not $t$-Füredi-good (L189, L211) | Proved | `card_add_two_le_alpha2_of_not_isPaperNiceTree`, `copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree`, `not_isFurediGood_of_not_isPaperNiceTree` |
| Theorem 1.1 (L195–197) | Disproved & Characterized | `not_isFurediGood_treeCounterex8`; `isFurediGood_isTree_iff_alpha2_eq`, `isFurediGood_treeCounterex6`, `isFurediGood_of_isPinnedDegreeTwoReducible_singleton`, `isFurediGood_of_isSpiderLengthTwo`, `isFurediGood_pathGraph` |
| Theorem 2.1 (L295–299) | Disproved & Characterized | `not_eventually_pinnedCopyCount_le_treeCounterex6`, `not_eventually_pinnedCopyCount_le_pathGraph_four`; `eventually_pinnedCopyCount_le_iff_alpha2_eq`, `eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible` |
| Corollary 2.2 (L336–338) | Disproved & Repaired | `not_isFurediGood_glueGraph_path3_treeCounterex6`; `isFurediGood_glueGraph_of_alpha2`, `isFurediGood_glueGraph_treeCounterex6_four`, `isFurediGood_glueGraph` |
| Theorem 1.2 (L206–209) | Disproved & Repaired | `not_theorem_1_2_literal_completeBipartiteGraph_one_three`, `not_theorem_1_2_nonLeaf_nonNiceCounterex6`; `generalizedExtremalNumber_isTree_isTheta_alpha2`, `generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty` |
| Proposition 3.1 (L383–386) | Disproved ($r=0$, $t=1$) & Repaired ($r \ge 1, t \ge 2$) | `prop31_r_zero_counterexample_div`, `prop31_r_zero_counterexample_isBigO`, `prop31_t_one_counterexample_div`, `prop31_t_one_counterexample_isBigO`; `generalizedExtremalNumber_k2t_k2rPendant_bounds`, `generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd`, `generalizedExtremalNumber_k2t_k2rPendant_isBigO`, `generalizedExtremalNumber_k2t_k2rPendant_isEquivalent` |
| Claim 3.2 (L400–402) | Disproved & Repaired | `hubFiveK4_claim32_counterexample`; `claim32_repair` |
| Small-$n$ benchmark (L420) | Proved | `copyCount_k27_k9DisjointK5`, `copyCount_k27_completeBipartiteGraph_seven_seven`, `le_generalizedExtremalNumber_fourteen_k27_k22Pendant` |
| Proposition 3.3 (L422–424) | Proved + $t = 2$ Repaired | `generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent`, `generalizedExtremalNumber_k2t_k2rPendant_quadratic_ge_three`, `generalizedExtremalNumber_k22_k2rPendant_quadratic`, `not_isEquivalent_k22_quadratic_literal` |
| Theorem 1.3 (L233–248) | Proved + Branches 2 & 4 Repaired | `generalizedExtremalNumber_k2t_eq_zero_of_isContained`, `generalizedExtremalNumber_k2t_k2rPendant_isEquivalent`, `generalizedExtremalNumber_k2t_k2rPendant_quadratic_isEquivalent`, `generalizedExtremalNumber_k2t_isOmega_of_isBetaAtLeastThree`, `not_isOmega_generalizedExtremalNumber_k2t_star_succ`, `generalizedExtremalNumber_k2t_chromaticNumber_isEquivalent` |
