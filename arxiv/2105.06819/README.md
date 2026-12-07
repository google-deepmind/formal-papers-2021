# Equienergetic and Randić Equienergetic Graphs (`arXiv:2105.06819v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T K Jahfar and A V Chithra, *"Construction of equienergetic and Randić
equienergetic graphs"* (`arXiv:2105.06819v1`,
`subdivision_final.tex`, 2,561 compiled lines through
`\end{document}`).

All results in this formalization are proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero external axiomatized pillars.

## Source & Attribution

- **Title**: *Construction of equienergetic and Randic' equienergetic graphs*
- **Author(s)**: T K Jahfar, A V Chithra
- **Copyright**: Copyright © 2021 T K Jahfar, A V Chithra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06819 (`arXiv:2105.06819`, `arXiv:2105.06819v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Reusable Shared Modules (`PaperLib/`)

- `PaperLib.LinearAlgebra.Matrix.KroneckerProductSpectrum`: Kronecker product spectra,
  energies, and spectrum preservation for Hermitian matrices; bipartite block matrices
  `Matrix.bipartiteBlock`; constant matrices `Matrix.constMatrix`; and explicit spectral/energy
  scaling for `Matrix.bipartiteBlock (Matrix.constMatrix α β c₀ ⊗ₖ B)`.
- `PaperLib.Combinatorics.SpectralGraph.SubdivisionGraph`: edge-set incidence matrix
  `SimpleGraph.vertexEdgeIncMatrix` and its rank for bipartite vs non-bipartite connected graphs,
  connectedness, edge counts, adjacency characteristic polynomial, and energy of subdivision graphs
  `G.subdivisionGraph`.
- `PaperLib.Combinatorics.SpectralGraph.IteratedLineGraph`: adjacency spectrum and
  energy of regular line graphs `G.lineGraph` (`-2 ≤ λ` bound, Sachs characteristic polynomial
  factorization, cospectrality transfer) and iterated line graphs `G.iteratedLineGraph k`
  (`iteratedLineDegree`, regularity, non-cospectrality, non-isomorphism, and Ramane–Walikar energy
  equality).

### Paper Formalization (`Papers/arxiv_2105_06819/`)

- [`Papers/arxiv_2105_06819.lean`](Papers/arxiv_2105_06819/): Root module re-exporting all submodules
  for `arXiv:2105.06819v1`.
- [`Defs.lean`](Papers/arxiv_2105_06819/Defs.lean): Sections 1–2 definitions (`randicMatrix`, `randicSpectrumMultiset`,
  `randicEigenvalues`, `randicEnergy`, `IsRandicIntegral`, `IsNonsingular`, `HasPropR`,
  `HasPropSR`, `HasPropNegR`, `HasPropNegSR`, `AreEquienergetic`, `AreRandicEquienergetic`,
  `AreRandicCospectral`, `AreNonIsoCospectral`, `AreNonIsoRandicCospectral`, `shadowGraph`,
  `edgeCorona`) and preliminary results (Proposition 2.1, Theorem 2.1 Ramane–Walikar,
  Propositions 2.2–2.3, Randić spectrum and rank of `S(G)`).
- [`SubdivisionEdgeBlowup.lean`](Papers/arxiv_2105_06819/SubdivisionEdgeBlowup.lean): Section 3 Operation 3.1 (`S(G)_k`,
  `subdivisionEdgeBlowup`), Theorem 3.1, Corollaries 3.2–3.4, Example 3.1 (`S(K_{1,3})_{m²}`),
  Theorem 3.5, and Corollary 3.6.
- [`SubdivisionBipartiteBlowup.lean`](Papers/arxiv_2105_06819/SubdivisionBipartiteBlowup.lean): Section 3 Operation 3.2
  (`S(G)_t^n`, `subdivisionBipartiteBlowup`), Theorem 3.7, Corollary 3.8, Examples 3.2–3.3,
  Corollary 3.9, Example 3.4, and Theorem 3.10.
- [`SubdivisionComparisons.lean`](Papers/arxiv_2105_06819/SubdivisionComparisons.lean): Section 3 cross-family results —
  Remark 3.1, Proposition 3.1 (including sharp non-isomorphic repairs), Example 3.5 (`pawGraph`),
  Remark 3.2, Theorem 3.11 + Notes (1)–(2) with sharp degree-obstruction repair, Proposition 3.2,
  Example 3.6 (`P₃`), and Randić integrality of `S(K₂)_t^n`.
- [`ShadowTwistOne.lean`](Papers/arxiv_2105_06819/ShadowTwistOne.lean): Section 4 Operation 4.1 (`F_1^m(G)`,
  `shadowTwistOne`), Theorems 4.1–4.2, and nonsingularity characterization for all `2 ≤ m`.
- [`ShadowTwistTwo.lean`](Papers/arxiv_2105_06819/ShadowTwistTwo.lean): Section 4 Operation 4.2 (`F_2^m(G)`,
  `shadowTwistTwo`), Theorems 4.3–4.4, and nonsingularity characterization for all `2 ≤ m`.
- [`EquienergeticFamilies.lean`](Papers/arxiv_2105_06819/EquienergeticFamilies.lean): Section 4 Propositions 4.1–4.4
  (sharp characterizations of adjacency and Randić non-cospectrality for `F_1^m(G)` vs `F_2^m(G)`,
  Randić spectral symmetry of bipartite graphs, iterated line graph preservation, and direct tensor
  products with connected non-bipartite graphs) plus sharpness and non-vacuity witnesses.
- [`ReciprocalProperties.lean`](Papers/arxiv_2105_06819/ReciprocalProperties.lean): Section 5 Theorems 5.1–5.6 (exact
  characterizations of `(R)`, `(SR)`, `(-R)`, and `(-SR)` under `F_1^m` and `F_2^m`) and Examples
  5.1–5.4 (`fig6Graph`, `K₃ ∘ K₁`, `P₄`), together with `m = 3` sharpness witnesses.
- [`FigureNineExample.lean`](Papers/arxiv_2105_06819/FigureNineExample.lean): Exact 10-vertex graph `fig9Graph` from
  Figure 9 (`pict40.jpg`), its characteristic polynomial, verification of `(R)` and failure of
  `(SR)`, and Example 5.5 (`¬ HasPropR (shadowTwistTwo 3 fig9Graph)`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2105_06819/ErrataCounterexamples.lean): Concrete counterexamples under all
  standing assumptions for the statement discrepancies in Remark 3.1, Proposition 3.1, Theorem 3.11,
  Proposition 3.2, Propositions 4.1–4.4, and Theorems 5.1–5.2.

## Formalization Notes

- **Coverage**: Every compiled definition, graph operation, lemma, proposition, theorem, corollary,
  remark, note, and example in Sections 1–5 of `arXiv:2105.06819v1` is formalized and verified
  in `Papers.arxiv_2105_06819`. Section 6 is a short prose conclusion without numbered claims, and
  commented-out LaTeX fragments (as well as lines after `\end{document}`) are excluded as
  non-compiled source material.
- **Figures & numerical tables**: Figures 1–4 (`pict24.jpg`, `pict28.png`, `pict29.jpg`,
  `pict111.jpg`) illustrate the general graph operations `S(G)_k`, `S(G)_t^n`, `F_1^m(G)`, and
  `F_2^m(G)`, which are formalized for arbitrary finite simple graphs. All example graphs depicted
  in Figures 5–9 — Figure 5 (`Pic29.png`, the 4-vertex paw graph `SimpleGraph.pawGraph`), Figure 6
  (`pict8.jpg`, 8-vertex `fig6Graph`), Figure 7 (`pict1.jpg`, `K₃ ∘ K₁`), Figure 8 (`pict11.jpg`,
  `F_1^4(K₃ ∘ K₁)`), and Figure 9 (`pict40.jpg`, 10-vertex `fig9Graph`) — are formalized as
  explicit `SimpleGraph` definitions. Where Section 5 reports 4-digit decimal approximations
  computed with MATLAB (`subdivision_final.tex:2042`), the Lean formalization establishes exact
  characteristic polynomials over `ℝ` and algebraic proofs of the reciprocal properties `(R)`,
  `(SR)`, `(-R)`, and `(-SR)`.
- **Statement discrepancies and sharp repairs** (all line numbers refer to compiled
  `subdivision_final.tex` in `arXiv:2105.06819v1`; Section 1, `subdivision_final.tex:92, 104–106`,
  restricts to simple connected graphs and defines cospectral, equienergetic, and Randić
  equienergetic pairs to be non-isomorphic graphs of equal order; every counterexample below is a
  simple connected graph satisfying all standing assumptions):
  1. **Remark 3.1 (`subdivision_final.tex:1113–1121`)**: The remark states unconditionally that
     `S(G)_{(t+1)(n+1)}` and `S(G)_t^n` have different orders, whereas their orders coincide iff
     `n = 0` or `p = (t + 1) q`. Witnessed by `G = K₃`, `n = 1`, `t = 0` (order `9`) in
     `Papers.arxiv_2105_06819.erratum_remark_3_1_counterexample`, with the sharp characterization
     proved in `Papers.arxiv_2105_06819.remark_3_1_card_verts_ne_iff`.
  2. **Proposition 3.1 (`subdivision_final.tex:1134–1136`)**: Assuming `p = q` yields equal
     adjacency and Randić spectra (`prop_3_1_areCospectral`, `prop_3_1_areRandicCospectral`), but
     does not exclude isomorphism (`S(K₃)_2 ≃g S(K₃)_0^1`, order `9`), as shown in
     `Papers.arxiv_2105_06819.erratum_thm_3_11_counterexample_K3`. Sharp non-isomorphic repairs
     under `∃ v, 3 ≤ G.degree v` (matching Example 3.5's paw graph) are proved in
     `Papers.arxiv_2105_06819.prop_3_1_areNonIsoCospectral` and
     `Papers.arxiv_2105_06819.prop_3_1_areNonIsoRandicCospectral`.
  3. **Theorem 3.11, Notes (1)–(2), and Proposition 3.2 (`subdivision_final.tex:1411–1431`)**:
     Equal order alone does not exclude isomorphism under the non-isomorphic convention:
     `S(K₂)_4 ≃g S(K₂)_1^1` (`erratum_thm_3_11_counterexample_K2`) and `S(K₃)_2 ≃g S(K₃)_0^1`
     (`erratum_thm_3_11_counterexample_K3`). In addition, Note (2) (`L1419`) requires the Operation
     3.2 standing condition `t = n ∨ t + 1 = n` (without it, `P₃` with `n = 2, t = 0, k = 4` has
     equal order `11` while neither displayed formula equals `4`). Sharp non-isomorphic repairs
     using the degree obstruction `3 ≤ (t + 1) * max_v deg(v)` are proved in
     `Papers.arxiv_2105_06819.thm_3_11_areRandicEquienergetic` and
     `Papers.arxiv_2105_06819.prop_3_2_areNonIsoRandicCospectral`, and Notes (1)–(2) are
     formalized under exact hypotheses in `SubdivisionComparisons.lean`.
  4. **Propositions 4.1 and 4.2 (`subdivision_final.tex:1993–2004`)**: For `m ∈ {2, 3}`, or for any
     `m` when `G` is bipartite (symmetric adjacency and Randić spectra), `F_1^m(G)` and `F_2^m(G)`
     are both adjacency and Randić cospectral (`erratum_prop_4_1_4_2_counterexample` on connected
     `K₂` at `m = 4`). Exact characterizations (`m ≤ 3 ∨ G.IsBipartite`) and sharp repaired
     propositions under `4 ≤ m`, `G.Connected`, and `¬ G.IsBipartite` are proved in
     `Papers.arxiv_2105_06819.prop_4_1_areEquienergetic` and
     `Papers.arxiv_2105_06819.prop_4_2_areRandicEquienergetic`.
  5. **Proposition 4.3 (`subdivision_final.tex:2007–2013`)**: The statement omits the hypotheses
     `3 ≤ r₁` and `2 ≤ k` from Theorem 2.1 (Ramane–Walikar). At `k = 1`, the connected 3-regular
     10-vertex graphs `cubicStarTwoTriangles` and `petersenGraphFin10` are Randić equienergetic and
     non-cospectral (Randić energy `16 / 3`), yet `L(G₁)` and `L(G₂)` have Randić energies `13 / 2`
     and `7` (`Papers.arxiv_2105_06819.erratum_prop_4_3_counterexample`). The sharp theorem under
     `3 ≤ r₁` and `2 ≤ k` is proved in
     `Papers.arxiv_2105_06819.prop_4_3_iteratedLineGraph_randicEquienergetic`.
  6. **Proposition 4.4 (`subdivision_final.tex:2015–2020`)**: Taking a bipartite factor `H` (such
     as connected `K₂`) with `G₁ = F_1^4(K₃)` and `G₂ = F_2^4(K₃)` yields adjacency- and
     Randić-cospectral products `H × G₁` and `H × G₂`
     (`Papers.arxiv_2105_06819.erratum_prop_4_4_counterexample`). Sharp repaired versions under
     `H.Connected` and `¬ H.IsBipartite` are proved in
     `Papers.arxiv_2105_06819.prop_4_4_tensorProd_randicEquienergetic`.
  7. **Theorems 5.1 and 5.2 (`subdivision_final.tex:2029–2040, 2065–2070`)**: First, `m = 3` does
     not suffice for `(-R)` in Theorem 5.1 or `(R)` in Theorem 5.2
     (`not_hasPropNegR_shadowTwistOne_three_fig6Graph`,
     `not_hasPropR_shadowTwistOne_three_coronaK1_K3`), requiring `3 < m` (matching Operation 4.1,
     `L1531`). Second, when `G` has symmetric eigenvalue multiplicities (in particular, when `G` is
     bipartite), `F_1^m(G)` still satisfies `(-SR)` in Theorem 5.1 and `(SR)` in Theorem 5.2,
     refuting the unconditional negation even for `m = 5`: witnessed by connected `P₄`
     (`Papers.arxiv_2105_06819.erratum_thm_5_1_counterexample`) and connected `K₂`
     (`Papers.arxiv_2105_06819.erratum_thm_5_2_counterexample`). Exact characterizations
     (`thm_5_1_hasPropNegSR_iff`, `thm_5_2_hasPropSR_iff`) and sharp non-bipartite theorems
     (`thm_5_1_sharp`, `thm_5_2_sharp`) are proved in `ReciprocalProperties.lean`.
  8. **Displayed matrix misprints**: Minor formatting misprints in unnumbered intermediate block
     displays (`subdivision_final.tex:514, 930–960, 1174, 1215–1354, 1629, 1643, 1757, 1769`) do
     not affect the resulting formulas in Theorems 3.1–3.10 and 4.1–4.4, which are proved verbatim
     for the exact graph operations.
