# `$k$-Factorizations of the Full Cycle and Generalized Mahonian Statistics on $k$-Forests`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests*
- **Author(s)**: John Irving, Amarpreet Rattan
- **Copyright**: Copyright © 2023 John Irving, Amarpreet Rattan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13906 (`arXiv:2110.13906v2`, submitted 2021-10-26); DOI: https://doi.org/10.1016/j.aam.2023.102566; *Advances in Applied Mathematics* **149** (2023), 102566
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes in Lean 4 the results of `arXiv:2110.13906v2` (published in
*Advances in Applied Mathematics* **149** (2023), 102566). Subject to the minor local sign note
documented under `## Formalization Notes` below, every compiled definition, construction, lemma,
proposition, theorem, and corollary of the paper is formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

For integers $k, n \ge 1$, the paper studies minimal $k$-factorizations
$f = (\sigma_1, \dots, \sigma_n) \in \mathcal{F}_n^k$ of the full cycle $(0\;1\;\cdots\;kn)$ into
$n$ cycles of length $k + 1$, alongside rooted $k$-forests $F \in \mathcal{R}_n^k$ on $n$ labelled
vertices whose edges carry colors in $\{0, \dots, k - 1\}$. Both families have Fuss–Catalan /
Raney cardinality $(kn + 1)^{n - 1}$.

The central construction builds an explicit bijection
$$\phi = \mathrm{join} \circ \mathrm{cda} \circ \mathrm{lower} :
  \mathcal{F}_n^k \xrightarrow{\;\sim\;} \mathcal{R}_n^k$$
by decomposing each $(k + 1)$-cycle into $k$ transpositions sharing its least entry, mapping the
resulting minimal transposition factorization of $(0\;1\;\cdots\;kn)$ to a rooted forest via
arch diagrams, planar duality, and the Cayley correspondence ($\mathrm{cda}$), and contracting
monochromatic vertex blocks into edge-colored $k$-forests ($\mathrm{join}$). Checking that the
upper transposition decomposition induces the exact same bijection yields Theorem 1.2:
$\mathrm{area}_k(f) = k \cdot \mathrm{maj}_k(\phi(f))$,
$\mathrm{coarea}_k(f) = k \cdot \mathrm{comaj}_k(\phi(f))$,
$\mathrm{semiarea}_k(f) = k \cdot \mathrm{maj}(\phi(f))$,
$\mathrm{cosemiarea}_k(f) = k \cdot \mathrm{comaj}(\phi(f))$, and
$a_i^k - a_i^0 = k \cdot h(i)$ for every $i$. Composing $\phi$ with a color-preserving
root-isomorphism bijection (`SimpleGraph.decoratedRootedForestMajInvEquiv`) swapping
$(\mathrm{maj}, \mathrm{comaj}) \leftrightarrow (\mathrm{inv}, \mathrm{coinv})$ (filling the role
of the Grady–Poznanović map $\mathrm{gp}$ in Section 1.4) yields Corollary 1.3 ($\hat{\phi}$) and,
via the Stanley–Biane reduction to $k$-parking functions (Proposition 1.6), a bijective proof of
Yan's displacement–inversion equidistribution theorem (Theorem 1.5).

A minor local sign slip in the statement of Theorem 2.4 (`kparking.tex:914`, `h(i) = a_i - b_i`
where $a_i < b_i$ instead of $h(i) = b_i - a_i$ as written two lines later at `kparking.tex:922`)
is documented under `## Formalization Notes` below; both the intended positive formula (`thm_kone`)
and the formal refutation of the literal sign (`thm_kone_literal_sign_false`) are proved.

## Formalization Notes

- **Theorem 2.4 local hook-length sign (`kparking.tex:914`, echoed in Example 2.5 at `kparking.tex:940`, `arXiv:2110.13906v2`)**: Under the standing least-element-first transposition convention $a_i < b_i$ (`kparking.tex:234`), the statement of Theorem 2.4 (`kparking.tex:914`) prints $h(i) = a_i - b_i$ (and Example 2.5 at `kparking.tex:940` writes $h(d(\bar{4})) = 7 = a_4 - b_4$ for $(3, 10)$). Two lines below Theorem 2.4 (`kparking.tex:922`), the authors' own proof derives the intended positive difference $h(i) = b_i - a_i$, matching Lemma 2.2 (`kparking.tex:864`), Theorem 1.2 (`kparking.tex:477`), and Example 2.5's numerical values $h(d(\bar{4})) = 7$ alongside $\mathrm{area}(f) = 7 = \mathrm{maj}(F)$ and $\mathrm{coarea}(f) = 5 = \mathrm{comaj}(F)$ (`kparking.tex:940–944`).
  - **Lean formalization**: `Papers.arxiv_2110_13906.thm_kone` proves the intended positive formula `F.2.hookLength i = (rightEnd (f.1 i)).1 - (leftEnd (f.1 i)).1` (and its `ℤ`-cast form) alongside `area f = maj F` and `coarea f = comaj F`. Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `Papers.arxiv_2110_13906.thm_kone_literal_sign_false` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2110_13906.minFactorizations_two_nonempty`) proves that `(h(i) : ℤ) ≠ a_i - b_i` for every index `i` of every minimal transposition factorization ($n \ge 1$), since $h(i) \ge 1$ while $a_i - b_i < 0$. All downstream results use the intended positive formula and are formalized without omission.
- **Minor typographical slips in `kparking.tex` (`arXiv:2110.13906v2`)**:
  - `kparking.tex:345`: the canonical $k$-factorization witness prints $\tau_i = (0, in+1, in+2, \dots, in)$ for $1 \le k \le n$ (intended as $(0, (i-1)k+1, \dots, ik)$ for $1 \le i \le n$; formalized as `(0, jk + 1, ..., (j + 1)k)` in `Papers.arxiv_2110_13906.minKFactorizations_nonempty`).
  - `kparking.tex:987`: the final factor of $\bar{f}$ prints $(a_1^0\, a_n^k)$ instead of $(a_n^0\, a_n^k)$; `Papers.arxiv_2110_13906.lowerDecomp` uses $(a_j^0, a_j^r)$ uniformly across all blocks $j$.
  - `kparking.tex:1137`: Example 3.4 prints $a_8^k - a_0^k = 13 - 5 = 8$ instead of $a_8^k - a_8^0$.
  - `kparking.tex:1273`: the display for $\hat{\mathcal{R}}_{kn}$ prints $F \in \mathcal{R}_n^k$ instead of $F \in \mathcal{R}_{kn}$; `Papers.arxiv_2110_13906.RHat` uses `RootedForestN (k * n)`.

## Module Architecture

All paper-specific declarations live inside `namespace Papers.arxiv_2110_13906` and are
re-exported by the umbrella module `Papers/arxiv_2110_13906.lean` (see this `README.md` for
the full module summary and source-to-Lean correspondence):

- `Defs.lean`: Minimal $(k + 1)$-cycle factorizations `minKFactorizations k n`, least-element-first
  cycle entries `cycleEntry`, statistics `area`, `coarea`, `areaK`, `coareaK`, `semiareaK`,
  `cosemiareaK`, rooted $k$-forests `RootedKForest k n`, chromatic statistics `chrK`, `cochrK`,
  and generalized Mahonian indices `invK`, `coinvK`, `majK`, `comajK`.
- `EdgeTrees.lean`: Edge-labelled trees `EdgeLabelledTree n`, Cayley edge-push correspondence
  `cayleyEquiv`, and concrete rooted edge-tree embeddings.
- `ArchDiagrams.lean`: Counterclockwise neighbor order `ccwLt`, noncrossing arch diagrams
  `ArchDiagram n`, half-open spans `ArchDiagram.span`, covering relation `ArchDiagram.Covers`, and
  skeletal tree extraction `archToTree`.
- `ArchTreeLayout.lean` & `ArchTreeEquiv.lean`: Planar DFS vertex layout `dfsEquiv`, inverse map
  `archOfTree`, bijection `archToTreeEquiv : ArchDiagram n ≃ EdgeLabelledTree n`, and arch-diagram
  enumeration.
- `CycleSplit.lean` & `ArchFactEquiv.lean`: Interval cycle splitting, transposition swap
  invariance, explicit bijection `archFactEquiv : ArchDiagram n ≃ {f // f ∈ minFactorizations n}`,
  Moszkowski bijection `moszkowskiEquiv`, and Dénes–Hurwitz enumeration `card_minFactorizations`.
- `JoinMap.lean`: Block-lexicographic vertex order `blockVertex`, lower and upper block forest
  subfamilies `RStar k n` and `RHat k n`, quotient bijections `joinRStarEquiv` and `joinRHatEquiv`,
  and hook-length scaling ($h_F(j, k - 1) = k \cdot h_{\mathrm{join}(F)}(j)$).
- `DualDiagrams.lean`: Dual diagrams `DualDiagram n`, planar regions `regionBelow` and
  `regionAbove`, Hasse forest `hasseForest`, DFS–region identity `dfsEquiv_hasseEdgeTree`, and
  planar dual construction `dualOfArch`.
- `BaseBijection.lean`: Lemma 2.2 (`key_lemma_hookLength`, `key_lemma_leftHookLength`,
  `key_lemma_rightHookLength`), `dualEquiv`, Lemma 2.1 (`lemma_helpful_tfae`), base bijection
  `cdaEquiv`, Theorem 2.4 (`thm_kone` and `thm_kone_literal_sign_false`), and Theorem 1.1
  (`oldIrvRatEquiv`, `thm_oldirvrat`, `sum_minFactorizations_area_coarea`).
- `WeightedCollapse.lean`: Positive vertex-weighted $k$-forests `WeightedKForest`, edge collapsing
  `collapseEdge` and its weighted Mahonian/chromatic step identities (`wtMaj_collapseEdge`,
  `wtChrK_collapseEdge`, `wtMajK_collapseEdge`), and Lemma 3.5 (`lemma_majrel`,
  `lemma_majrel_hat`).
- `MainBijection.lean`: Lower and upper decompositions `lowerDecomp` and `upperDecomp`, composite
  bijection `jcdalEquiv`, Fuss–Catalan enumeration `card_minKFactorizations`, Proposition 3.3
  (`prop_mainA`), upper/lower pipeline compatibility `joinRHat_cda_upperDecomp_eq_jcdal`,
  Proposition 3.6 (`prop_mainB`), Theorem 1.2 (`thm_maintheorem`), and Corollary 1.3
  (`phiHatEquiv`, `cor_maincor`).
- `KParkingBijection.lean`: Inverse cycle-span rising-factorial identities
  (`sum_minFactorizations_prod_inv_diff`, `cor_hook_diff_sum_range`, `cor_hook_diff_sum`),
  Stanley–Biane bijection `stanleyBianeEquiv`, Proposition 1.6 (`factToParkEquiv`,
  `prop_factstopark`), and Yan's Theorem 1.5 (`kForestToKParkingEquiv`, `thm_kparkinv`,
  `sum_kParkingFunctions_disp_eq_sum_invK`).

Supporting general combinatorial infrastructure used by this formalization includes rooted forest
hook-length and Mahonian bijections (`PaperLib.Combinatorics.LabeledTree.ForestHook`,
`ForestHookFormula`, `ForestMahonian`) and Fuss–Catalan $k$-parking functions
(`PaperLib.Combinatorics.ParkingFunction.FussCatalan`).

## Source-to-Lean Correspondence

| Paper Item (`kparking.tex`) | Lean Declaration(s) (`Papers.arxiv_2110_13906`) |
| --- | --- |
| Theorem 1.1 | `oldIrvRatEquiv`, `thm_oldirvrat`, `sum_minFactorizations_area_coarea` |
| Theorem 1.2 | `jcdalEquiv`, `thm_maintheorem` |
| Corollary 1.3 | `phiHatEquiv`, `cor_maincor` |
| Display `k = 1` (`kparking.tex:529`) | `sum_minFactorizations_prod_inv_diff` |
| Corollary 1.4 (unlabelled, `kparking.tex:535–545`) | `cor_hook_diff_sum`, `cor_hook_diff_sum_range` |
| Theorem 1.5 | `kForestToKParkingEquiv`, `kParkingDisp_kForestToKParkingEquiv`, `thm_kparkinv`, `sum_kParkingFunctions_disp_eq_sum_invK` |
| Proposition 1.6 | `stanleyBianeEquiv`, `factToParkEquiv`, `prop_factstopark` |
| Section 2.1 `fact` / `arch` | `archFactEquiv`, `moszkowskiEquiv`, `card_minFactorizations` |
| Lemma 2.1 | `lemma_helpful_tfae`, `rightEnd_eq_iff_covers` |
| Lemma 2.2 | `key_lemma_hookLength`, `key_lemma_leftHookLength`, `key_lemma_rightHookLength`, `dualEquiv` |
| Theorem 2.4 | `cdaEquiv`, `thm_kone`, `thm_kone_literal_sign_false` |
| Proposition 3.3 | `prop_mainA`, `card_minKFactorizations` |
| Weighted collapse (Equations (14)–(16)) | `WeightedKForest`, `collapseEdge`, `wtMaj_collapseEdge`, `wtComaj_collapseEdge`, `wtChrK_collapseEdge`, `wtMajK_collapseEdge`, `exists_collapseEdge_witness_fin3` |
| Lemma 3.5 | `lemma_majrel`, `maj_joinRStar`, `comaj_joinRStar`, `lemma_majrel_hat` |
| Proposition 3.6 | `joinRHat_cda_upperDecomp_eq_jcdal`, `prop_mainB` |
