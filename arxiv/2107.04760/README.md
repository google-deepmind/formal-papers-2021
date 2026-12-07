# Leptin Densities in Amenable Groups (`arXiv:2107.04760`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Leptin densities in amenable groups* by Felix Pogorzelski, Christoph
Richard, and Nicolae Strungaru (`arXiv:2107.04760`, staged `arXiv:2107.04760v2` source in
`main.tex`).

## Formalization Notes

Source: Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru, *Leptin densities in amenable
groups*, `arXiv:2107.04760` (staged `arXiv:2107.04760v2` source in
`main.tex`, DOI: `10.1007/s00041-022-09978-8`).

During the Lean 4 formalization (verified under standard Lean axioms), three minor local statement
adjustments in auxiliary arguments and appendices were identified and resolved without affecting
any main theorem of the paper.

### 1. Positive Haar measure $0 < m(A)$ in Lemma 4.5 and Remark 4.6

- **Compiled location**: `main.tex`, Section 4.2, Lemma 4.5
  (lines 616–630), Remark 4.6 (lines 632–634), and proof Eq. (4.2) (lines 636–649).
- **Note**: Lemma 4.5 states that for compact subsets $A, B \subseteq G$ of a
  unimodular locally compact group $G$ with left Haar measure $m$, a locally finite measure $\nu$,
  and a constant $0 < C < \infty$, if $\nu(A b) \ge C \cdot m(A)$ for all $b \in B$, then there
  exists $a \in A$ with $\nu(a B) \ge C \cdot m(B)$ (and Remark 4.6 states the analogous claim
  with $\le$ in place of $\ge$). In the proof at line 640 (Eq. (4.2)), integrating the strict
  pointwise inequality $\nu(a B) < C \cdot m(B)$ over $a \in A$ yields the strict integral
  inequality $\int_A \nu(a B)\,\mathrm{d}m(a) < C \cdot m(A) \cdot m(B)$ only when $0 < m(A)$ (for
  $m(A) = 0$, both sides of Eq. (4.2) vanish).
- **Verified counterexamples**: On the unimodular locally compact group $G = \mathrm{Multiplicative}\,\mathbb{R}$
  with Lebesgue Haar measure $m$, compact singleton $A = \{1\} \in \mathcal{K}(G)$ ($m(A) = 0$),
  and compact interval $B = \exp([0, 1]) \in \mathcal{K}_p(m)$ ($m(B) = 1$):
  - `Papers.arxiv_2107_04760.not_exists_mem_measure_mul_ge_of_measure_zero_example`
    (`Papers/arxiv_2107_04760/BeurlingDensity.lean`) takes $\nu = 0$ and $C = 1$, satisfying
    $\nu(A b) = 0 \ge 1 \cdot 0 = C \cdot m(A)$ for all $b \in B$, whereas for $a = 1 \in A$ one
    has $\nu(a B) = 0 < 1 = C \cdot m(B)$.
  - `Papers.arxiv_2107_04760.not_exists_mem_measure_mul_le_of_measure_zero_example`
    (`Papers/arxiv_2107_04760/BeurlingDensity.lean`) takes the Delone measure $\nu = m$ and
    $C = 1/2$, satisfying $\nu(A b) = m(\{b\}) = 0 \le (1/2) \cdot 0 = C \cdot m(A)$ for all
    $b \in B$, whereas for $a = 1 \in A$ one has $\nu(a B) = m(B) = 1 > 1/2 = C \cdot m(B)$.
- **Resolution**: Adding $A \in \mathcal{K}_p(m)$ (compact with $0 < m(A)$) makes step Eq. (4.2)
  and both statements hold (`Papers.arxiv_2107_04760.exists_mem_measure_mul_ge` and
  `Papers.arxiv_2107_04760.exists_mem_measure_mul_le`). Every application of Lemma 4.5 and
  Remark 4.6 in the proof of Theorem 4.3 (lines 659 and 681) explicitly chooses
  $A \in \mathcal{K}_p(m)$, so Theorem 4.3 holds as stated.

### 2. Disjoint-interior union inclusion in Appendix B (line 1439)

- **Compiled location**: `main.tex`, Appendix B, box-decomposition
  proof of $B^-_{\mathcal{A}} \le L^-_\nu$ (lines 1436–1449, displayed chain at line 1439).
- **Note**: Given a topologically nested monotile strong Følner sequence
  $\mathcal{A} = (A_n)_{n \in \mathbb{N}}$, $B_n = \mathring{A}_n$, and an arbitrary
  $A \in \mathcal{K}_p(m)$, line 1439 writes
  $A \subseteq \dot{\bigcup}_{i \in I} B_n s_i \subseteq \bigcup_{i \in I} A_n s_i \subseteq K A$
  for a finite index set $I$. Because the translates $B_n s_i = \mathring{A}_n s_i$ are open and
  pairwise disjoint, a connected compact set $A \in \mathcal{K}_p(m)$ with $m(A) > m(B_n)$ cannot
  be covered by a finite pairwise disjoint union of translates of $B_n$ (as boundary points of the
  tiles in $A$ lie in $A_n s_i \setminus B_n s_i$).
- **Counterexample**:
  `Papers.arxiv_2107_04760.not_exists_pairwiseDisjoint_interior_cover_real`
  (`Papers/arxiv_2107_04760/BoxDecompositions.lean`) constructs on the $\sigma$-compact amenable
  unimodular group $G = \mathrm{Multiplicative}\,\mathbb{R}$ with Lebesgue Haar measure $m$ the
  topologically nested monotile strong Følner sequence $A_n = \exp([0, n + 1])$ and shows that for
  every $n \in \mathbb{N}$, the connected set $A = \exp([0, n + 2]) \in \mathcal{K}_p(m)$ admits
  no finite subset $I \subseteq G$ with pairwise disjoint open translates
  $(\mathring{A}_n s)_{s \in I}$ covering $A$.
- **Resolution**: `Papers.arxiv_2107_04760.IsRightMonotile.exists_finset_box_decomposition`
  (`Papers/arxiv_2107_04760/BoxDecompositions.lean`) establishes the covering and packing relations
  $A \subseteq \bigcup_{s \in I} A_n s$, pairwise disjointness of $(\mathring{A}_n s)_{s \in I}$,
  and $\dot{\bigcup}_{s \in I} B_n s \subseteq \bigcup_{s \in I} A_n s \subseteq K A$ for
  $K = A_n A_n^{-1}$. These relations suffice directly for the measure chain at lines 1446–1449:
  $\nu(K A) \ge \sum_{s \in I} \nu(B_n s) \ge |I| \cdot m(A_n) \cdot (B^-_{\mathcal{A}} - \varepsilon) \ge m(\bigcup_{s \in I} A_n s) \cdot (B^-_{\mathcal{A}} - \varepsilon) \ge m(A) \cdot (B^-_{\mathcal{A}} - \varepsilon)$,
  giving $B^-_{\mathcal{A}} \le L^-_\nu$ in
  `Papers.arxiv_2107_04760.IsTopologicallyNestedMonotileSeq.lowerNetBeurlingDensity_le_lowerLeptinDensity`.

### 3. Amenability / existence of $L_\Gamma$ in Appendix C, Proposition C.2

- **Compiled location**: `main.tex`, Appendix C, Proposition C.2.
- **Note**: Proposition C.2 relates the Gröchenig–Kutyniok–Seip densities $\mathcal{D}_\nu^\mp$
  relative to a uniform lattice $\Gamma$ to the Leptin densities $L_\nu^\mp$ via
  $L_\Gamma \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$. The covolume identity
  $\mathrm{covol}(\Gamma)^{-1} \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$ holds unconditionally on
  every unimodular locally compact group admitting a uniform lattice $\Gamma$. However, writing the
  prefactor as the Leptin density $L_\Gamma = \mathrm{covol}(\Gamma)^{-1}$ requires that $L_\Gamma$
  exist, which is equivalent to amenability of $G$
  (`Papers.arxiv_2107_04760.hasLeptinDensity_pointMeasure_iff_amenable`).
- **Non-amenable witness**: On the discrete unimodular non-amenable group `FreeGroup (Fin 2)` with
  uniform lattice $\Gamma = \top$ of covolume $1$, the Leptin density $L_\Gamma$ does not exist
  ($L_\Gamma^- = \infty$ while $L_\Gamma^+ = 0$), witnessing that amenability (equivalently,
  existence of $L_\Gamma$) is needed to identify $\mathrm{covol}(\Gamma)^{-1}$ with $L_\Gamma$.
- **Resolution**: In `Papers/arxiv_2107_04760/LatticeCounting.lean`, we prove the unconditional
  covolume identity $\mathrm{covol}(\Gamma)^{-1} \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$ on all
  unimodular locally compact groups and deduce $L_\Gamma \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$
  under amenability (equivalently, existence of $L_\Gamma$).

## Source & Attribution

- **Title**: *Leptin densities in amenable groups*
- **Author(s)**: Felix Pogorzelski, Christoph Richard, Nicolae Strungaru
- **Copyright**: Copyright © 2021 Felix Pogorzelski, Christoph Richard, Nicolae Strungaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.04760 (`arXiv:2107.04760`, corresponding to the revised preprint `arXiv:2107.04760v2`, `main.tex`); DOI: https://doi.org/10.1007/s00041-022-09978-8; *Journal of Fourier Analysis and Applications* (Springer Mathematics Journals)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, lemma, proposition, theorem, and corollary in Sections 2–8 and
Appendices A–C of `main.tex` (`arXiv:2107.04760` /
`arXiv:2107.04760v2`) is formalized in `Papers/arxiv_2107_04760/` inside
`namespace Papers.arxiv_2107_04760` and exported by `Papers/arxiv_2107_04760.lean`.

- **Version note**: `NOTICE` lists `arXiv:2107.04760` with initial
  publication date `2021-07-10`; the staged `main.tex` acknowledges an October 2021 NuHAG visit
  (line 203), matching the revised preprint `arXiv:2107.04760v2`.
- **Mathematical carriers & Radon regularity convention**: Locally compact groups are modeled
  universe-polymorphically as `[Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]` without assuming
  second-countability or $\sigma$-compactness unless stated in the source, reusing `Mathlib` Haar
  measures and modular characters, `TauCeti.Amenable`, `TauCeti.HeisenbergGroup`, and
  `PaperLib` `Subgroup.IsCocompact` / `Subgroup.IsUniformLattice`. Following standard harmonic
  analysis conventions on general (possibly non-second-countable) locally compact groups, the
  Tonelli slice-swap identity and its Beurling/Følner-net consequences assume outer regularity
  `[ν.OuterRegular]` alongside `[IsFiniteMeasureOnCompacts ν]`; Lean synthesizes
  `[ν.OuterRegular]` automatically under `[SecondCountableTopology G]`, and
  `IsLocallyFiniteSet.outerRegular_pointMeasure` establishes it unconditionally for every locally
  finite point counting measure `pointMeasure Λ`.

## Module Map

| Module | Source Coverage | Highlights |
|:--- |:--- |:--- |
| `FolnerBoundaries.lean` | Appendix A & Section 5.1 (Lemma 5.2) | Moore–Smith nets, subnets, cluster-point characterization, extended-real `netLiminf`/`netLimsup`, Følner ($\delta^K A$), van Hove ($\partial^K A$), and strong Følner ($\partial_K A$) boundaries, and the five boundary comparison inclusions |
| `DeloneMeasures.lean` | Section 2 (Def. 2.1, Rem. 2.2, Lemmas 2.3–2.5) | Compact families $\mathcal{K}, \mathcal{K}_p, \mathcal{K}_{s0}$, `pointMeasure` and its Radon regularity, upper/lower translation bounded and Delone measures, and Ornstein–Weiss unimodular packing estimates |
| `UniformLattices.lean` | Section 6 (Eq. (6.1), Feldman–Greenleaf, Lemma 6.2) | Strict left/right Borel fundamental domains, tile cardinality identities, Borel transversal existence without second-countability, ambient unimodularity of groups admitting a uniform lattice, product $\sigma$-algebra fundamental domains, and Siegel's subset lemma |
| `LeptinInvariant.lean` | Section 3.1 (Lemma 3.1, Theorem 3.2) & Section 5.1 (Prop. 5.4) | Leptin's invariant $I(G) \in \{1, \infty\}$, Haar-measure independence, Paterson's criterion `Amenable G ↔ leptinInvariant m = 1`, $L^\infty(G, m)$ invariant-mean bridge, and the eight-way boundary characterization of amenability |
| `LeptinDensity.lean` | Section 3 (Def. 3.3, Rem. 3.4, Lemmas 3.5–3.9) | Lower and upper Leptin densities $L_\nu^\mp$, left and unimodular right translation invariance, $L_\nu^- \le L_\nu^+$ on amenable groups, unimodular Delone bounds, and amenability characterizations via any Delone measure |
| `BeurlingDensity.lean` | Section 4 (Def. 4.1, Rem. 4.2, Theorem 4.3, Lemmas 4.4–4.5, Rem. 4.6) | Lower and upper Beurling densities $B_\nu^\mp$, non-amenable contrast on `FreeGroup α`, unimodular Tonelli swap without second-countability, existential compact-translate bounds (plus $m(A) = 0$ counterexamples), and $B_\nu^- \le L_\nu^- \le B_\nu^- I(G)$, $I(G)^{-1} B_\nu^+ \le L_\nu^+ \le B_\nu^+$ |
| `FolnerNets.lean` | Sections 5.2 & 5.3 (Defs. 5.5 & 5.11, Rems. 5.6, 5.8 & 5.12, Props. 5.7 & 5.9, Lemma 5.10) | Følner, strong Følner, and van Hove nets, strong Følner TFAE characterization, thickening $L A_i$, Følner net/sequence existence, upper translation bounded boundary limits, and net densities $D^\mp_{\mathcal{A}}, B^\mp_{\mathcal{A}}$ |
| `NetDensityComparison.lean` | Section 5.3 (Prop. 5.13 & Rem. 5.14) | Net-limit identities for $B^\mp_{\mathcal{A}}$, full chain $0 \le L^-_\nu = B^-_\nu = B^-_{\mathcal{A}} \le D^-_{\mathcal{A}} \le D^+_{\mathcal{A}} \le B^+_{\mathcal{A}} = B^+_\nu = L^+_\nu < \infty$, and independence of strong Følner net |
| `LatticeCounting.lean` | Section 6 (Prop. 6.1) & Appendix C (Def. C.1, Prop. C.2) | Uniform-lattice Leptin density $L_\Gamma = \mathrm{covol}(\Gamma)^{-1} = m(F)^{-1}$, amenability characterization via existence of $L_\Gamma$, and Gröchenig–Kutyniok–Seip densities $L_\Gamma \cdot \mathcal{D}_\nu^\mp = L_\nu^\mp$ |
| `ModelSets.lean` | Sections 7.1 & 7.2 (Lemma 7.1, Theorem 7.2) | Cut-and-project schemes $(G, H, \mathcal{L})$, weak, model, and regular model sets, aligned fundamental domains $\mathcal{F}_U \subseteq V \times U$, window Leptin density bounds, and $L_{\Lambda_W} = m_H(W) / \mathrm{covol}(\mathcal{L})$ for Riemann-measurable windows |
| `AlmostPeriodicity.lean` | Section 7.2 (Cor. 7.4) & Section 8 (Def. 8.1, Rem. 8.2, Theorem 8.3, Lemma 8.4) | Uniform Følner-net patch-counting bounds and convergence, right/left-uniform mean almost periodicity of regular model sets, left/right relative denseness of $P_\varepsilon(\Lambda_W)$, and a concrete aperiodic $\mathbb{Z}[\sqrt{2}]$ silver-mean regular model set witness |
| `BoxDecompositions.lean` | Appendix B (Def. B.1, Example B.2, box-decomposition proof) | Right/left monotiles, topologically nested monotile Følner sequences, parabolically scaled box monotiles on `TauCeti.HeisenbergGroup ℝ`, direct box-decomposition proof of $B^-_{\mathcal{A}} \le L^-_\nu$, and counterexample to the literal disjoint-interior cover inclusion |

See `## Formalization Notes` for three minor statement adjustments noted during formalization.
