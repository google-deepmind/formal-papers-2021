# Hyperspaces and Function Graphs in Digital Topology

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all compiled definitions, theorems, propositions, lemmas, corollaries,
remarks, and examples in **Laurence Boxer**, *"Hyperspaces and Function Graphs in Digital
Topology"*, `arXiv:2108.13310` (submitted 2021-08-30, updated 2023-02-06).

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled LaTeX source of
Laurence Boxer, *"Hyperspaces and Function Graphs in Digital Topology"*, `arXiv:2108.13310`
(submitted 2021-08-30, updated 2023-02-06), together with machine-checked counterexamples on
concrete digital images satisfying all standing assumptions of the paper and the corresponding
repaired Lean 4 theorems.

---

### 1. Codomain of the Connected-Hyperspace Functor $F'$ (Section 5.1, Theorem 5.5)

- **Source location**: `main.tex`, lines 542–550
  (`arXiv:2108.13310`, Section 5.1, Theorem 5.5).
- **Note**: Theorem 5.5 states that $F'(X, \kappa) = K(X, \kappa')$ is a covariant functor
  from the category of digital images and digitally continuous functions to *"the category of
  connected graphs and continuous functions."* However, a digital image $(X, \kappa)$ is required
  only to be a nonempty subset of $\mathbb{Z}^n$ (Section 2.1, lines 141–145) and need not be
  $\kappa$-connected. As shown in Section 6 (Proposition 6.2 and Theorem 6.5,
  `\label{XconnIFFK(X)conn}`), $K(X, \kappa')$ is $\kappa'$-connected if and only if $(X, \kappa)$
  is $\kappa$-connected; for any disconnected digital image, $K(X, \kappa')$ is disconnected.
- **Counterexample in Lean**: `Papers.arxiv_2108_13310.errata_connectedHyperspace_not_connected_disconnected_image`
  in [`MapsAndFunctionGraphs.lean`](Papers/arxiv_2108_13310/MapsAndFunctionGraphs.lean) constructs the two-point digital
  image $X = \{0, 2\} \subseteq \mathbb{Z}^1$ with $c_1$-adjacency (`cuDigitalImage 1 1`) and proves
  that $K(X, c_1')$ is not connected.
- **Amended statements**:
  - `Papers.arxiv_2108_13310.connectedHyperspaceGraphFunctor` (`MapsAndFunctionGraphs.lean`): $F'$
    is a covariant functor from the category of all digital images (`DigitalImageObj`) to the
    category of simple graphs and digitally continuous maps (`DigitalGraphObj`).
  - `Papers.arxiv_2108_13310.connectedHyperspaceConnFunctor` (`MapsAndFunctionGraphs.lean`):
    restricting the domain to connected digital images (`ConnectedDigitalImageObj`) yields a
    covariant functor into connected graphs and digitally continuous maps
    (`ConnectedDigitalGraphObj`).

---

### 2. Target Subspace in Deformation Retractions on $K(X, \kappa')$ (Section 5.2, Theorem 5.10)

- **Source location**: `main.tex`, lines 704–719,
  specifically line 718 (`arXiv:2108.13310`, Section 5.2, Theorem 5.10).
- **Note**: For a deformation retraction $H: (X, \kappa) \times [0, n]_{\mathbb{Z}} \to
  (X, \kappa)$ of $X$ onto a subset $Y \subseteq X$, Theorem 5.10 concludes that $H_*$ is a
  deformation retraction *"of $(2^X, \kappa')$ to $(2^Y, \kappa')$ (respectively, of
  $(K(X), \kappa')$ to $(K(X), \kappa')$)"* — writing $(K(X), \kappa')$ a second time on line 718
  in place of $(K(Y), \kappa')$. Whenever $Y$ is a proper nonempty subset of $X$, the terminal map
  $(H_*)_n = (H_n)_*$ maps every member of $K(X, \kappa')$ into subsets of $Y$, so its image is
  $K(Y, \kappa') \subsetneq K(X, \kappa')$ and it does not act as the identity on $K(X, \kappa')$.
- **Counterexample in Lean**: `Papers.arxiv_2108_13310.errata_deformRetraction_connectedHyperspace_not_onto_self`
  in [`MapsAndFunctionGraphs.lean`](Papers/arxiv_2108_13310/MapsAndFunctionGraphs.lean) takes $X = [0, 1]_{\mathbb{Z}}$
  with $c_1$-adjacency and $Y = \{0\}$, constructs the $1$-step strong fixed deformation retraction
  collapsing $1 \mapsto 0$, and proves $(H_*)_1(\{1\}) = \{0\} \ne \{1\}$.
- **Amended statements**: `Papers.arxiv_2108_13310.digitalImage_deformRetraction_connectedHyperspace`,
  `Papers.arxiv_2108_13310.digitalImage_strongHtpyDeformRetraction_connectedHyperspace`,
  `Papers.arxiv_2108_13310.digitalImage_fixedDeformRetraction_connectedHyperspace`, and
  `Papers.arxiv_2108_13310.digitalImage_strongFixedDeformRetraction_connectedHyperspace`
  (`MapsAndFunctionGraphs.lean`) establish all four deformation-retraction variants from
  $K(X, \kappa')$ onto the induced subspace $\{A \in K(X, \kappa') \mid A \subseteq Y\} \cong
  K(Y, \kappa')$.

---

### 3. Strong Digital Homotopy Equivalence on Endomorphism Function Graphs $(X^X, \Phi)$ (Section 5.3, Corollary 5.22)

- **Source location**: `main.tex`, lines 992–1023
  (`arXiv:2108.13310`, Section 5.3, Corollary 5.22, `\label{htpyTypeFunctGraph}`).
- **Note**: Corollary 5.22 asserts that if $(X, \kappa)$ and $(Y, \lambda)$ have the same
  (strong) (pointed) homotopy type, then $(X^X, \Phi(\kappa, \kappa))$ and
  $(Y^Y, \Phi(\lambda, \lambda))$ have the same (strong) (pointed) homotopy type. While the
  ordinary and pointed homotopy-equivalence assertions hold (and all four contractibility assertions
  of Corollary 5.23 hold), the **strong** and **pointed strong** assertions on $(X^X, \Phi)$ and
  $(Y^Y, \Phi)$ do not hold in general. In the proof (lines 1009–1022), Theorem 5.20
  (`\label{htpyPreserved}`) and Proposition 5.21 (`\label{compositionInduced}`) apply to
  postcomposition $f_* : X^W \to Y^W$ with a *fixed* exponent $W$, yielding $(g \circ f)_*
  \sim_{\mathrm{s}} \mathrm{id}_{X^W}$ on $(X^W, \Phi)$, which does not change the domain from $X$
  to $Y$. Under conjugation $\varphi \mapsto g \circ \varphi \circ f$, precomposition by a strong
  homotopy $F$ fails to preserve simultaneous $\Phi$-adjacency in space and time because
  $\varphi_0 \simeq_\Phi \varphi_1$ only relates $\varphi_0(z)$ and $\varphi_1(z)$ at identical
  inputs $z$, whereas $F(x_0, t_0)$ and $F(x_1, t_1)$ may be adjacent rather than equal. (Note
  also a minor domain typo in the prose of Proposition 5.21 on line 980, writing
  $g_* : X^W \to Y^W$ for $g_* : X^V \to Y^V$.)
- **Counterexample in Lean**: `Papers.arxiv_2108_13310.errata_not_strongHomotopyEquiv_endoPhi_digitalImage`
  in [`MapsAndFunctionGraphs.lean`](Papers/arxiv_2108_13310/MapsAndFunctionGraphs.lean) (from
  `SimpleGraph.not_isStrongDigitalHomotopyEquiv_endoPhi_witness` in
  `PaperLib/Combinatorics/DigitalTopology/FunctionGraph.lean`) constructs two finite connected
  $c_1$-digital images in $\mathbb{Z}^2$: the $4$-cycle
  $Y = \{(0, 0), (1, 0), (1, 1), (0, 1)\}$ and the $4$-cycle with a pendant leaf
  $X = Y \cup \{(-1, 0)\}$. Folding $(-1, 0) \mapsto (0, 0)$ gives a pointed strong digital
  homotopy equivalence between $(X, (0, 0))$ and $(Y, (0, 0))$. However, every endomorphism of
  $(X^X, \Phi)$ strongly homotopic to $\mathrm{id}_{X^X}$ fixes all maps $\iota \circ \beta$ with
  $\beta \in Y^X$, which would inject $Y^X$ into $Y^Y$ despite $2|Y^Y| \le |Y^X|$, proving that
  $(X^X, \Phi(c_1, c_1))$ and $(Y^Y, \Phi(c_1, c_1))$ are neither strongly nor pointed strongly
  digitally homotopy equivalent.
- **Amended statements** (`MapsAndFunctionGraphs.lean`):
  - Ordinary and pointed cases on $(X^X, \Phi)$ (true as stated):
    `Papers.arxiv_2108_13310.digitalImage_homotopyEquiv_endoPhi` and
    `Papers.arxiv_2108_13310.digitalImage_pointedHomotopyEquiv_endoPhi`.
  - Fixed-domain strong and pointed strong cases on $(X^W, \Phi)$ and $(Y^W, \Phi)$:
    `Papers.arxiv_2108_13310.digitalImage_strongHomotopyEquiv_postcompPhi` and
    `Papers.arxiv_2108_13310.digitalImage_pointedStrongHomotopyEquiv_postcompPhi`.
  - Endomorphism strong and pointed strong cases under Lupton–Oprea–Scoville $\Psi$-adjacency on
    $(X^X, \Psi)$ and $(Y^Y, \Psi)$: `Papers.arxiv_2108_13310.digitalImage_strongHomotopyEquiv_endoPsi`
    and `Papers.arxiv_2108_13310.digitalImage_pointedStrongHomotopyEquiv_endoPsi`.
  - Contractible strong and pointed strong cases on $(X^X, \Phi)$ (including all four cases of
    Corollary 5.23): `Papers.arxiv_2108_13310.digitalImage_strongHomotopyEquiv_endoPhi_of_contractible`,
    `Papers.arxiv_2108_13310.digitalImage_pointedStrongHomotopyEquiv_endoPhi_of_contractible`, and
    `Papers.arxiv_2108_13310.digitalImage_strongContractible_endoPhi` /
    `Papers.arxiv_2108_13310.digitalImage_pointedStrongContractible_endoPhi`.

---

### 4. Strict Diameter Upper Bound at Cardinality $n = 1$ (Section 10, Theorem 10.4)

- **Source location**: `main.tex`, lines 1571–1619
  (`arXiv:2108.13310`, Section 10, Theorem 10.4).
- **Note**: Theorem 10.4 states that for any finite connected digital image $(X, \kappa)$
  with radius $r$ and $\#X = n$, $\mathrm{diam}(K(X, \kappa')) < 2(n + r - 1)$. In the proof
  (lines 1613–1618), when $A_0 = X = A_1$, the path between $A_0$ and $A_1$ has length $0$, which
  is strictly less than $2(n + r - 1)$ when $n \ge 2$ (where $r \ge 1$ so $2(n + r - 1) \ge 4$),
  but equals $2(n + r - 1) = 0$ on a singleton digital image ($n = 1$, $r = 0$).
- **Counterexample in Lean**: `Papers.arxiv_2108_13310.errata_not_diam_connectedHyperspace_lt_singleton_digitalImage`
  in [`CyclesDominationDiameter.lean`](Papers/arxiv_2108_13310/CyclesDominationDiameter.lean) evaluates the singleton
  connected digital image $X = [0, 0]_{\mathbb{Z}} \subseteq \mathbb{Z}^1$ under $c_1$-adjacency
  ($n = 1$, $r = 0$), where $\mathrm{diam}(K(X, c_1')) = 0$ and $2(1 + 0 - 1) = 0$, so
  $0 < 0$ does not hold.
- **Amended statements** (`CyclesDominationDiameter.lean`):
  - Strict bound for $n \ge 2$ (`Nontrivial`):
    `Papers.arxiv_2108_13310.digitalImage_diam_connectedHyperspace_lt` and
    `Papers.arxiv_2108_13310.digitalImage_diam_connectedHyperspace_lt_ncard` prove
    $\mathrm{diam}(K(X, \kappa')) < 2(n + r - 1)$.
  - Non-strict bound for all $n \ge 1$:
    `Papers.arxiv_2108_13310.digitalImage_diam_connectedHyperspace_le` and
    `Papers.arxiv_2108_13310.digitalImage_diam_connectedHyperspace_le_ncard` prove
    $\mathrm{diam}(K(X, \kappa')) \le 2(n + r - 1)$.

## Source & Attribution

- **Title**: *Hyperspaces and Function Graphs in Digital Topology*
- **Author**: Laurence Boxer (Niagara University and State University of New York at Buffalo)
- **Copyright**: Copyright © 2021 Laurence Boxer, retained under the source paper license below.
- **Source**: https://arxiv.org/abs/2108.13310 (`arXiv:2108.13310v3`, submitted 2021-08-30, updated 2023-02-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed https://creativecommons.org/licenses/by/4.0/, legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind as
  set forth in Section 5 of Creative Commons Attribution 4.0 International
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2108_13310/*.lean`)
  together with `README.md` are an AI-generated formalization adapted from the source preprint
  `arXiv:2108.13310` (updated 2023-02-06), translating its definitions, statements, examples, and
  proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope

- **Complete compiled-source coverage**: Every mathematical definition, theorem, proposition,
  lemma, corollary, remark, and example in the compiled LaTeX source of `arXiv:2108.13310`
  (Sections 2–10; Section 1 is introductory prose and Sections 11–12 are concluding remarks and
  declarations) is formalized without omissions.
- **Statement discrepancies**: Four compiled statement discrepancies in `arXiv:2108.13310` are
  documented in `## Formalization Notes`, each accompanied by a machine-checked counterexample on
  concrete digital images satisfying all standing assumptions of the paper together with sharp
  amended theorems.

## Reusable Mathematical Foundations (`PaperLib.Combinatorics.DigitalTopology`)

General graph-theoretic and digital-topological theory developed for arbitrary simple graphs
`SimpleGraph V` and integer lattices $\mathbb{Z}^n$ (`Fin n → ℤ`):

- `PaperLib/Combinatorics/DigitalTopology/Basic.lean` — $c_u$-adjacencies (`cuAdj`,
  `cuAdjGraph`), integer intervals (`intInterval`, `intIntervalIsoPathGraph`), `DigitalImage`
  (`cuDigitalImage`, `intIntervalDigitalImage`), `IsDigitalContinuous`, Rosenfeld's reflexive
  adjacency theorem (`isDigitalContinuous_iff_adjOrEq`), bundled `DigitalMap`, `IsDigitalIso`,
  `DigitalPath` (concatenation, reversal, associativity, walk correspondence), and digital
  retractions (`IsDigitalRetraction`, `IsDigitalRetract`).
- `PaperLib/Combinatorics/DigitalTopology/Homotopy.lean` — `DigitalHomotopy` and
  `StrongDigitalHomotopy` (with strong-product characterization `G ⊠ pathGraph (m + 1)`), pointed
  variants (`IsPointed`), homotopy relations (`DigitalHomotopic`, `StrongDigitalHomotopic`,
  `PointedDigitalHomotopic`, `PointedStrongDigitalHomotopic`), homotopy equivalences,
  contractibility, and deformation retractions.
- `PaperLib/Combinatorics/DigitalTopology/Hyperspace.lean` — `NonemptyFinset V`,
  `card_nonemptyFinset` ($2^{|V|} - 1$), full digital hyperspaces (`hyperspaceGraph`) and connected
  digital hyperspaces (`connectedHyperspace`), induced maps, continuity and isomorphism
  characterizations, induced-subgraph identifications, and retraction preservation.
- `PaperLib/Combinatorics/DigitalTopology/HyperspaceConnectivity.lean` — amalgamation
  connectedness, component separation, singleton-to-subset walks, connectedness equivalence
  (`connected_connectedHyperspace_iff`) and component decomposition
  (`connectedComponent_supp_connectedHyperspace`) for finite and arbitrary graphs, and
  disconnecting sets.
- `PaperLib/Combinatorics/DigitalTopology/HyperspaceHomotopy.lean` — transfer of ordinary,
  strong, and pointed digital homotopies, homotopy equivalences, contractibility, and deformation
  retractions to `hyperspaceGraph` and `connectedHyperspace`.
- `PaperLib/Combinatorics/DigitalTopology/FunctionGraph.lean` — pointwise (`phiGraph`) and
  strong (`psiGraph`) function graphs on `DigitalMap G H`, one-step and path-component homotopy
  characterizations, induced retractions, hyperspace compatibility, postcomposition/precomposition
  functoriality, homotopy-equivalence and contractibility transfers, and separation/counterexample
  witnesses.
- `PaperLib/Combinatorics/DigitalTopology/CycleRotation.lean` — cycle rotations (`cycleRotate`)
  on `cycleGraph n`, Boxer–Staecker rotation rigidity for $n > 4$
  (`DigitalMap.exists_rotate_of_digitalHomotopic_id`), $\Psi$-isolation of distinct rotations, and
  sharpness at $n = 4$.
- `PaperLib/Combinatorics/DigitalTopology/HyperspaceInvariants.lean` — extended circumference
  (`ecircumference` in $\mathbb{N}_\infty$), $3$-cycle and $6$-cycle existence and
  girth/circumference bounds in `connectedHyperspace`, dominating-set equivalence on
  `hyperspaceGraph`, and eccentricity/radius/diameter bounds in `connectedHyperspace`.

## Paper Module Mapping (`Papers/arxiv_2108_13310/`)

| Paper section (`arXiv:2108.13310`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| §2 Preliminaries (`\label{prelimSec}`) | `Papers/arxiv_2108_13310/Preliminaries.lean` | Neighbor counts `2, 4, 8, 6, 18, 26` on $\mathbb{Z}^1, \mathbb{Z}^2, \mathbb{Z}^3$; $N(X, x, \kappa)$; digital continuity & Rosenfeld characterization; interval paths on $[0, m]_{\mathbb{Z}}$ & concatenation associativity; interval-indexed homotopies, strong homotopies, contractibility, homotopy equivalences, deformation retractions, and digital isomorphisms |
| §3 Hyperspaces (`\label{hyperspaceSec}`) & §4 Cardinality (`\label{cardSec}`) | `Papers/arxiv_2108_13310/Hyperspaces.lean` | `DigitalImage.hyperspace` $(2^X, \kappa')$ and `DigitalImage.connectedHyperspace` $K(X, \kappa')$; explicit $(c_1', c_2)$-isomorphism `connectedHyperspaceIntIntervalIso` between $K([a, b]_{\mathbb{Z}}, c_1')$ and $\{(x, y) \in \mathbb{Z}^2 \mid a \le x \le y \le b\}$; $\#2^X = 2^{\#X} - 1$ and $\#K([1, n]_{\mathbb{Z}}, c_1') = n(n + 1)/2$ |
| §5 Maps on digital hyperspaces (`\label{mapSec}`, `\label{functGraphSubsec}`) | `Papers/arxiv_2108_13310/MapsAndFunctionGraphs.lean` | Continuity & isomorphism equivalences for $f_*$; `CategoryTheory.Functor` constructions (`hyperspaceFunctor`, `connectedHyperspaceGraphFunctor`, `connectedHyperspaceConnFunctor`) + non-induced constant map on $[0, 1]_{\mathbb{Z}}$; hyperspace retractions, homotopies, contractibility & deformation retractions; $\Phi$- and $\Psi$-function graphs, $1$-step & component homotopy characterizations; rotation rigidity & $\Psi$-isolation instantiated on $S_5 \subseteq \mathbb{Z}^3$ ($c_3$) and $S_8 \subseteq \mathbb{Z}^2$ ($c_1$); function-graph retractions, homotopy preservation, homotopy equivalences & contractibility |
| §6 Connectedness (`\label{connectSec}`) & §7 Multivalued functions (`\label{multivaluedSec}`) | `Papers/arxiv_2108_13310/ConnectednessAndMultivalued.lean` | Amalgamation connectedness, component separation & correspondence, $X$ connected $\iff K(X, \kappa')$ connected, singleton-to-subset paths, disconnecting sets; strong, weak, connectivity-preserving, and Escribano–Giraldo–Sastre rational $1/r$-subdivision ($S(X, r) \subseteq \mathbb{Q}^n$) multivalued continuity, continuity of $F_*$, and the $[0, 1]_{\mathbb{Z}} \multimap [0, 2]_{\mathbb{Z}}$ counterexample |
| §8 Cycles and Girth (`\label{cycleSec}`), §9 Dominating set (`\label{dominateSec}`), §10 Diameter (`\label{diamSec}`) | `Papers/arxiv_2108_13310/CyclesDominationDiameter.lean` | $3$-cycles & girth $3$ in $K(X, \kappa')$ iff non-isolated point; $6$-cycles & circumference $\ge 6$; Hamiltonian $15$-cycle on $(2^{[1, 4]_{\mathbb{Z}}}, c_1')$; dominating sets in $(X, \kappa)$ vs $(2^X, \kappa')$; shortest-path metric $d_\ell$, eccentricity, center, radius, and $\mathrm{diam}(K(X, \kappa'))$ bounds |
