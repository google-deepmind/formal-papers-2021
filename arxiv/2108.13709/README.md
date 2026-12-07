# The Density Turán Problem for Hypergraphs (`arXiv:2108.13709v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Sanitt and John Talbot, *"The density Turán problem for hypergraphs"* (`arXiv:2108.13709v2`, updated 2021-11-18; initial `v1` 2021-08-31), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Source & Attribution

- **Title**: *The density Turán problem for hypergraphs*
- **Author(s)**: Adam Sanitt, John Talbot
- **Copyright**: Copyright © 2021 Adam Sanitt, John Talbot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13709 (`arXiv:2108.13709v2`, updated 2021-11-18; initial `v1` 2021-08-31); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal definition, proposition, theorem, lemma, and proof argument authored in `arXiv:2108.13709v2` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Definitions & component reduction)**: hypergraph links `Γ_H(v)`, disjoint degree and `Δ₀(H) ≤ Δ(H)` (with equality for `2`-graphs and linear `k`-graphs), complete blow-ups `Ĥ` and `Ĥ(n)`, `H`-transversals, partial `H`-transversals, blow-up density `d(G)`, critical edge density `d_crit(H)`, equitable blow-up inflation, and reduction of `d_crit(H)` to the maximum over connected components.
- **Section 2 (Main results & lower bound)**:
  - Proposition `finite:prop`: $1 - 1/\Delta(H) \le d_{\mathrm{crit}}(H)$ for every $k$-graph with $k \ge 1$ and $E(H) \ne \emptyset$.
  - Theorem `main:thm`: $d_{\mathrm{crit}}(H) \le 1 - 1/(\alpha \Delta)$ for every $k$-graph ($k \ge 2$), $d_{\mathrm{crit}}(H) \le 1 - 1/(\beta (\Delta - 1))$ for every connected non-$\Delta$-regular $k$-graph, and $\alpha, \beta \le k(k/(k-1))^{k-1} < ke$, together with the $k = 2$ Chebyshev specialization $\beta(2, h) = 4\cos^2(\pi/(h+1)) < 4$ recovering Csikvári–Nagy's non-regular inequality $d_{\mathrm{crit}}(H) \le 1 - 1/(4(\Delta - 1))$.
  - Theorem `complete:thm`: $1 - 1/\Delta \le d_{\mathrm{crit}}(K_{k+l}^{(k)}) \le 1 - 1/((l + 1)\Delta)$ for $1 \le l < k$, via exact Dyck-path enumeration $|\mathcal{D}_{k-1}(tk + k - 1, k - 1, k + l - 1, \cdot)| = (l + 1)^t$.
- **Section 3 (Generalized $m$-Dyck paths)**: closing lemma (`full:lem`), descent-bounded Łukasiewicz/saddle-point exponential upper bound (`bound1:lem`), and height-bounded generating-series / characteristic-root exponential upper bound and $m = 1$ Chebyshev evaluation (`bound2:lem`).
- **Figures & Non-vacuity**: concrete instantiations of Figure 1 ($\hat{K}_3(2)$ and the $C_4$-free $4$-blow-up of $C_4$ with density $1/16$), Figure 2 (the 26-step partial $3$-Dyck path of height $9$ and max descent $2$), exact value $d_{\mathrm{crit}}(P_3) = 1/2$, a connected non-regular $3$-graph separating $\Delta_0 = 1 < 2 = \Delta$, and $K_5^{(3)}$.

Note on Section 2 literature context and Section 3 edge regimes:

- The three brief "Previous work" literature summaries in Section 2 (Bondy et al. 2006 on $K_3$, Csikvári–Nagy 2012 Theorem `CN:thm` via the matching polynomial, and Markström–Thomassen 2019 on $K_{k+1}^{(k)}$) are cited external context not proved or invoked in any proof of this paper (while the non-regular specialization of `CN:eq` is proved from Theorem `main:thm`).
- Minor statement and proof-step discrepancies found during formalization (missing $\{w_{z_t}^{i_t}\}$ removal in reverse reconstruction, closing-extension boundary cases in `full:lem`, and the vacuous-root regime $1 \le h < m$ in `bound2:lem`) are documented with compiling counterexamples and exact repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2108_13709.lean](Papers/arxiv_2108_13709/): root module re-exporting the entire formalization.
- [Defs.lean](Papers/arxiv_2108_13709/Defs.lean): links, `disjointDegree`, `maxDisjointDegree`, `completeBlowUp`, `IsBlowUp`, `IsTransversal`, `IsPartialTransversal`, `edgeDensityAt`, `blowUpDensity`, `criticalEdgeDensity`.
- [LowerBound.lean](Papers/arxiv_2108_13709/LowerBound.lean): blow-up density invariance, equitable blow-up reduction, connected-component reduction, and Proposition `finite:prop`.
- [AlgorithmA.lean](Papers/arxiv_2108_13709/AlgorithmA.lean): Algorithm (A) state machine, backward reconstruction, `(k - 1)`-Dyck projection, descent counting inequality, and the first inequality of Theorem `main:thm`.
- [SkeletonTree.lean](Papers/arxiv_2108_13709/SkeletonTree.lean): primal skeleton graph `H_2`, connected non-regularity degree bounds, `SkeletonTree`, `eraseLeaf`, `glueEdge`, and `minLeaf`.
- [AlgorithmB.lean](Papers/arxiv_2108_13709/AlgorithmB.lean): Algorithm (B) state machine, loop invariant, backward reconstruction, and height-bounded `(k - 1)`-Dyck projection.
- [AlgorithmBCount.lean](Papers/arxiv_2108_13709/AlgorithmBCount.lean): leaf-parent edge-fiber counting and the second inequality of Theorem `main:thm`.
- [CompleteHypergraph.lean](Papers/arxiv_2108_13709/CompleteHypergraph.lean): exact Dyck-path bijection and Theorem `complete:thm` for $K_{k+l}^{(k)}$.
- [MainResults.lean](Papers/arxiv_2108_13709/MainResults.lean): unified Theorem `main:thm`, $k = 2$ Chebyshev corollary, and Section 3 Dyck lemmas.
- [Examples.lean](Papers/arxiv_2108_13709/Examples.lean): Figure 1 & 2 witnesses, exact $d_{\mathrm{crit}}(P_3) = 1/2$, joint non-vacuity checks, and compiling errata counterexamples.

Upstream shared foundations used:
- `TauCeti.Combinatorics.Hypergraph.Basic` (`TauCeti.UniformHypergraph`)
- `PaperLib.Combinatorics.Hypergraph.Uniform` & `PaperLib.Combinatorics.Hypergraph.Component`
- `PaperLib.Combinatorics.LatticePath.{GenDyck,GenDyckPoly,GenDyckDescent,GenDyckHeight}`
- `Mathlib.Combinatorics.SimpleGraph.Acyclic`

## Formalization Notes

### Source Notes and Errata: `arXiv:2108.13709v2`

Statement and proof-step discrepancies identified while formalizing Adam Sanitt and John Talbot, *"The density Turán problem for hypergraphs"* (`arXiv:2108.13709v2`, updated 2021-11-18; initial `v1` 2021-08-31; source file `arxiv.tex`), together with the repaired formulations verified in Lean 4 (`Papers.arxiv_2108_13709`).

### 1. Reverse Reconstruction Formula (`arxiv.tex`, lines 274 and 368)

- **Source location**: Section 4 (`proof:sec`), Proof of Theorem `main:thm`, reverse-induction formulas for both Algorithm (A) (`arxiv.tex` line 274) and Algorithm (B) (`arxiv.tex` line 368).
- **Discrepancy**: For the case $r_t \ne 1$, both proofs write
  $$P_{t-1} = P_t \cup r_t.$$
  However, at step $t$ the algorithm first sets $P_t^{\mathrm{tmp}} = P_{t-1} \cup \{w_{z_t}^{i_t}\}$ (where $w_{z_t}^{i_t} \notin P_{t-1}$ since $i_t \notin \pi_H(P_{t-1})$), selects a missing edge $r_t = P_t^{\mathrm{tmp}}(e)$ containing $w_{z_t}^{i_t}$, and then updates $P_t = P_t^{\mathrm{tmp}} \setminus r_t$. Consequently, $P_t \cup r_t = P_{t-1} \cup \{w_{z_t}^{i_t}\}$, which strictly contains $P_{t-1}$ whenever $r_t \ne 1$.
- **Repaired formulation**: The exact reconstruction identity is
  $$P_{t-1} = (P_t \cup r_t) \setminus \{w_{z_t}^{i_t}\},$$
  formalized and used to prove injectivity in `Papers.arxiv_2108_13709.algARun_injective` and `Papers.arxiv_2108_13709.algBRun_injective`.
- **Lean counterexample**: `Papers.arxiv_2108_13709.erratum_reverse_reconstruction_counterexample` (`Examples.lean`) constructs the connected non-regular $P_3$-free equitable $2$-blow-up `pathGraph3BlowUp` of density $1/2$ and shows that on input $z = (0, 1)$, step $t = 2$ emits a fall record $r_2 \ne 1$ in both Algorithm (A) and Algorithm (B) for which $P_1 \ne P_2 \cup r_2$ while $P_1 = (P_2 \cup r_2) \setminus \{w_{z_2}^{i_2}\}$.

### 2. Boundary Indices in Closing Extensions of Lemma `full:lem` (`arxiv.tex`, lines 176 and 179)

- **Source location**: Section 3 (`gendyck:sec`), Proof of Lemma `full:lem` (`arxiv.tex` lines 176 and 179).
- **Discrepancy**:
  1. For $m \ge 2$ (`arxiv.tex` line 176), the proof sets $j = \lfloor h / (m - 1) \rfloor$ and appends $(\downarrow_m \uparrow)^j$ starting from level $h$. Whenever $(m - 1) \mid h$ (for instance, $m = 2, h = 2, l = 1$), the $j$-th $\downarrow_m$ step starts from level $m - 1$ and drops to $-1 < 0$, leaving the upper half-plane (violating the definition of a partial $m$-Dyck path).
  2. For $m = 1$ (`arxiv.tex` line 179), the proof appends $(\downarrow^2 \uparrow)^{h - 2} \downarrow^2$ from level $h$ under the hypotheses $h \ge m = 1$ and $d \ge 2$. When $h = 1$, $h - 2 = -1$ is negative, and appending $\downarrow^2$ from level $1$ drops to level $-1 < 0$.
- **Repaired formulation**:
  1. For $m \ge 2$, taking $j = \lfloor (h - 1) / (m - 1) \rfloor$ maintains level $\ge 0$ at every intermediate prefix and leaves remainder $1 \le l_0 \le m - 1$, which closes via $\uparrow^{m - l_0}\downarrow_m$.
  2. For $m = 1$ and $h = 1$, the path closes directly via a single $1$-fall $\downarrow$, while for $h \ge 2$ the formula $(\downarrow^2 \uparrow)^{h - 2}\downarrow^2$ applies. Both cases are proved in `Combinatorics.card_genDyckFinset_le_full` (`GenDyckDescent.lean`).
- **Lean counterexample**: `Papers.arxiv_2108_13709.erratum_full_lemma_extension_counterexamples` (`Examples.lean`) verifies both boundary failures at $(m, h, l) = (2, 2, 1)$ and $(m, h, s, d, l) = (1, 1, 1, 2, 1)$.

### 3. Characteristic Root Existence when $1 \le h < m$ in Lemma `bound2:lem` (`arxiv.tex`, line 198)

- **Source location**: Section 3 (`gendyck:sec`), Lemma `bound2:lem` (`arxiv.tex` line 198).
- **Discrepancy**: Lemma `bound2:lem` assumes only $h, m, t \ge 1$ and defines $\beta(m, h)$ as the reciprocal of the smallest root of
  $$P_{m, h+1}(x) = \sum_{i=0}^{\lfloor (h+1)/(m+1)\rfloor} (-x)^i \binom{h - mi + 1}{i}.$$
  When $1 \le h < m$, $\lfloor (h + 1)/(m + 1)\rfloor = 0$, so $P_{m, h+1}(x) = 1$ identically and admits no roots in $\mathbb{R}$ or $\mathbb{C}$.
- **Repaired formulation**: Adding $m \le h$ ensures $\lfloor (h + 1)/(m + 1) \rfloor \ge 1$ and yields a unique smallest positive root `smallestCharPolyRoot m h` (`lemmaBound2_height`); note that Theorem `main:thm` applies Lemma `bound2:lem` with $m = k - 1$ and $h' = |V(H)| - 1 \ge k - 1 = m$. In the degenerate range $1 \le h < m$, no closed $h$-height-bounded $m$-Dyck path with $t \ge 1$ falls exists (`lemmaBound2_height_empty_of_lt`), so the inequality holds trivially with $\beta(m, h) = 1$ and $c_b = 1$.
- **Lean counterexample**: `Papers.arxiv_2108_13709.erratum_bound2_no_root_of_lt` (`Examples.lean`) proves `genDyckCharPoly 2 (1 + 1) = 1` and verifies that its complex evaluation is nonzero everywhere on $\mathbb{C}$.
