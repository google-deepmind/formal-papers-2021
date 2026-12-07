# A note on the $K$-epigraph (`arXiv:2107.00117v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Armand Gissler and Tim Hoheisel, *"A note on the $K$-epigraph"* (`arXiv:2107.00117v1`).

All sound definitions, lemmas, propositions, theorems, corollaries, examples, and counterexamples in `main.tex`, together with sharp repairs and explicit counterexamples for source discrepancies, are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Two compiled claims in Section 4.2.1 (Proposition 36 and Corollary 37) admit counterexamples under their stated hypotheses (see [Formalization Notes](#formalization-notes)); their un-repaired universal statements are omitted and replaced by compiling counterexamples, non-vacuity witnesses, unconditional partial results, and sharp repaired versions.

## Source & Attribution

- **Title**: *A note on the $K$-epigraph*
- **Author(s)**: Armand Gissler, Tim Hoheisel
- **Copyright**: Copyright © 2021 Armand Gissler, Tim Hoheisel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00117 (`arXiv:2107.00117v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing-hypothesis non-vacuity and sharp repairs for Section 4.2.1**: `Papers.arxiv_2107_00117.nonvacuity_kEpigraph_eq_closedConvexHull` (`Errata.lean`) constructs a nontrivial pointed self-dual cone and proper convex/closed map satisfying all hypotheses and conclusions of Proposition 36 and Corollary 37. In `HorizonCharacterization.lean`, `Papers.arxiv_2107_00117.subset_horizonCone_closedConvexHull_rangeMap_of_kEpigraph_eq` ($K \subseteq [\overline{\mathrm{conv}}(\mathrm{rge}\, F)]^\infty$) and `Papers.arxiv_2107_00117.Ici_subset_horizonCone_scalarize_of_kEpigraph_eq` prove the unconditional partial inclusions, while `Papers.arxiv_2107_00117.subset_dualCone_hatKFCone_of_kEpigraph_eq`, `Papers.arxiv_2107_00117.subset_dualCone_self_of_kEpigraph_eq`, and `Papers.arxiv_2107_00117.subset_dualCone_self_of_rangeMap_subset_dualCone` prove the sharp repaired implications (used validly in Section 4.4.5, Proposition 53, where $\mathrm{rge}\,\lambda \subseteq -K_n^\circ$).
- **Mathematical errata and sharp repairs**: Additional formula and statement discrepancies at `main.tex:431` ($C + C^\infty \ne \mathrm{cl}\, C$), `main.tex:447` (Lemma 6 reversed dual inequality), and `main.tex:1767` (Proposition 53, part (a) missing minus sign on $K_n^\circ$) are disproved by public counterexamples in `Errata.lean` and repaired cleanly in `PolarityHorizon.lean` and `SpectralMapping.lean`; see [Formalization Notes](#formalization-notes).

## Formalization Notes

- **Tacit properness hypothesis in Theorem 32 (`main.tex:1126–1147`, Section 4.1)**: The displayed statement of Theorem 32 omits the hypothesis that $F : \mathbb{E}_1 \to \mathbb{E}_2^\bullet$ is proper, although the source proof invokes Proposition 31 (which assumes properness) and properness is necessary to exclude the improper map $F \equiv \top$ ($F \equiv +\infty_\bullet$), for which $K\text{-}\mathrm{epi}\, F = \overline{\mathrm{conv}}(\mathrm{gph}\, F) = \emptyset$ whereas $\{0\} \times K \not\subseteq [\overline{\mathrm{conv}}(\mathrm{gph}\, F)]^\infty$. Accordingly, `kEpigraph_eq_closedConvexHull_iff` (`HorizonCharacterization.lean`) adds the explicit `IsProperMap F` hypothesis.
- **Tacit positive dimension in Section 4.4.1 (Proposition 49, `main.tex:1591–1625`)**: The proof at `main.tex:1608` forms $X_i := [x_i, 0, \dots, 0] \in \mathbb{R}^{n \times m}$, implicitly taking $m \ge 1$. Accordingly, `kFCone_gmfMap`, `hatKFCone_gmfMap`, `psdCone_eq_convexHull_rangeMap_gmfMap`, and `closedConvexHull_graphMap_gmfMap` carry the explicit hypothesis `0 < m` (while `isKClosed_and_isKConvex_gmfMap` and `rangeMap_gmfMap_self` hold for all `n, m : ℕ`).
- **Minor notation and proof-detail clarifications**: `ExtendedConvex.lean` uses non-strict `≤` in `epigraph` (matching `main.tex:374, 380, 405–413` rather than `<` at `main.tex:352`) alongside `strictEpigraph`; `KConvexity.lean` types `K : Set E₂` in `IsKMinorant` (Definition 39, `main.tex:1284`); `SufficientConditions.lean` handles `H = F - G` via $\{0\}$-convexity (`main.tex:1542`); `InverseAndEntrywise.lean` proves the inverse-matrix identity in Proposition 51 via Loewner convexity (`main.tex:1687–1702`) and proves Proposition 52 (`main.tex:1723–1735`) part (c) directly via Theorems 32 and 38 (`main.tex:1746`); and `CompositeConvexity.lean` types `g : E₂ → EReal` (`main.tex:1968, 1973`).

This section records mathematical and typographical discrepancies found in the compiled source `main.tex` of Armand Gissler and Tim Hoheisel, *"A note on the $K$-epigraph"* (`arXiv:2107.00117v1`), together with compiling counterexamples (`Errata.lean`) and sharp repairs across the Lean 4 formalization.

### 1. Section 4.2.1: Proposition 36 and Corollary 37 (`main.tex:1202–1232`)

### 1.1 Proposition 36 (`main.tex:1202–1218`) and Corollary 37 (`main.tex:1225–1232`)

- **Compiled claims**: Two statements in Section 4.2.1 of `arXiv:2107.00117v1` (`main.tex`) are false under all standing and local hypotheses and are omitted in un-repaired universal form. Proposition 36 (`main.tex:1202–1218`) states that if $K \subset \mathbb{E}_2$ is a cone and $F : \mathbb{E}_1 \to \mathbb{E}_2^\bullet$ is proper with $K\text{-}\mathrm{epi}\, F = \overline{\mathrm{conv}}(\mathrm{gph}\, F)$, then $K \subset -\hat{K}_F^\circ$. Corollary 37 (`main.tex:1225–1232`) is the sole direct dependent of Proposition 36, deducing $K \subset -K^\circ$ from Proposition 36 and $K = \hat{K}_F$ under the same hypotheses.
- **Why the proof fails**: At `main.tex:1216`, after showing $\{0\} \times \mathbb{R}_+ \subset [\overline{\mathrm{conv}}(\mathrm{gph}\, \langle u, F \rangle)]^\infty$ for $u \in K \setminus \{0\}$, the proof invokes Theorem 32 to conclude $\mathrm{epi}\, \langle u, F \rangle = \overline{\mathrm{conv}}(\mathrm{gph}\, \langle u, F \rangle)$ and hence $\langle u, F \rangle \in \Gamma_0(\mathbb{E}_1)$. Theorem 32 requires $\langle u, F \rangle$ to be convex and closed already (which holds when $u \in -K^\circ$, the very conclusion being proved, and can fail otherwise).
- **Counterexample (`Errata.lean`)**: On $\mathbb{R}^2$, take the closed convex pointed obtuse cone $K = \{y \in \mathbb{R}^2 \mid y_1 \ge 0,\; y_0 + y_1 \ge 0\} = \mathrm{cone}\{(1, 0), (-1, 1)\}$ (`Papers.arxiv_2107_00117.erratum3Cone`) and $F(x_0, x_1) = (x_0^2 - x_1^2, x_1^2)$ (`Papers.arxiv_2107_00117.erratum3Map`). Then $F$ is proper, $K$-convex, and $K$-closed, $\hat{K}_F = K$, and $K\text{-}\mathrm{epi}\, F = \overline{\mathrm{conv}}(\mathrm{gph}\, F)$ (`kEpigraph_erratum3_eq_closedConvexHull`), yet $\langle (-1, 1), (1, 0) \rangle = -1 < 0$, so $K \not\subseteq -\hat{K}_F^\circ$ (`Papers.arxiv_2107_00117.erratum_prop_K_subset_dualCone_hatKF`) and $K \not\subseteq -K^\circ$ (`Papers.arxiv_2107_00117.erratum_cor_K_subset_dualCone_self`).
- **Disposition & repairs**: The un-repaired universal statements of Proposition 36 and Corollary 37 (the sole strictly dependent downstream result, `main.tex:1225–1232`) are omitted. `Errata.lean` provides `nonvacuity_kEpigraph_eq_closedConvexHull` confirming joint satisfiability of all hypotheses on a nontrivial self-dual cone. `HorizonCharacterization.lean` proves the unconditional partial inclusions (`subset_horizonCone_closedConvexHull_rangeMap_of_kEpigraph_eq` and `Ici_subset_horizonCone_scalarize_of_kEpigraph_eq`) and the sharp repairs assuming $[\overline{\mathrm{conv}}(\mathrm{rge}\, F)]^\infty \subseteq -\hat{K}_F^\circ$ (`subset_dualCone_hatKFCone_of_kEpigraph_eq`, `subset_dualCone_self_of_kEpigraph_eq`) or $\mathrm{rge}\, F \subseteq -K^\circ$ (`subset_dualCone_self_of_rangeMap_subset_dualCone`). In Section 4.4.5 (Proposition 53), the spectral map satisfies $\mathrm{rge}\,\lambda \subseteq -K_n^\circ$, so the application at `main.tex:1762, 1790` holds cleanly.

### 2. Other Statement and Formula Errata with Counterexamples

### 2.1 Horizon sum `C + C^\infty = cl C` (`main.tex:431`, Section 2)

- **Compiled claim**: Line 431 states that for a nonempty convex set $C \subset \mathbb{E}$, $C + C^\infty = \mathrm{cl}\, C$.
- **Counterexample (`Errata.lean`)**: For $C = (0, 1) \subset \mathbb{R}$, $C$ is nonempty and convex with $C^\infty = \{0\}$ (`horizonCone_Ioo_zero_one`), so $C + C^\infty = (0, 1) \ne [0, 1] = \mathrm{cl}\, C$ (`erratum_add_horizonCone_ne_closure`).
- **Repair (`PolarityHorizon.lean`)**: Proves $C + C^\infty \subseteq \mathrm{cl}\, C$ (`add_horizonCone_subset_closure`), $\mathrm{cl}\, C + C^\infty = \mathrm{cl}\, C$ (`closure_add_horizonCone_eq_closure`), and $C + C^\infty = C$ when $C$ is closed (`add_horizonCone_eq_self`).

### 2.2 Reversed inequality in Lemma 6 (`main.tex:443–455`, Section 2)

- **Compiled claim**: Line 447 states $y \ge_K x \iff \langle u, x \rangle \ge \langle u, y \rangle$ for all $u \in -K^\circ$, reversing the inequality relative to its proof at line 453 ($x \ge_K y \iff \langle u, x - y \rangle \ge 0$ for all $u \in -K^\circ$).
- **Counterexample (`Errata.lean`)**: On $K = \mathbb{R}_+ \subset \mathbb{R}$ with $x = 0$, $y = 1$, and $u = 1 \in -K^\circ$, $y \ge_K x$ holds while $\langle u, y \rangle \le \langle u, x \rangle$ fails (`erratum_lem_l1_reversed_ineq`, `erratum_lem_l1_not_equiv`).
- **Repair (`PolarityHorizon.lean`)**: `coneLE_iff_forall_dualCone` proves `coneLE K x y ↔ ∀ u ∈ dualCone K, inner ℝ u x ≤ inner ℝ u y`.

### 2.3 Missing minus sign in $K_n^\circ$ (`main.tex:1767`, Section 4.4.5, Proposition 53, part (a))

- **Compiled claim**: Line 1767 writes $K_n^\circ = \{w \in \mathbb{R}^n \mid w_1 \ge \dots \ge w_n\}$, omitting the minus sign for the dual cone $-K_n^\circ$ (compare part (c)(i) $K_n \subset -K_n^\circ$ at line 1771 and line 1790).
- **Counterexample (`Errata.lean`, `SpectralMapping.lean`)**: For $n = 2$, $v = (1, -1) \in K_2$ and $w = (2, 1)$ satisfies $w_1 \ge w_2$ and $\langle v, w \rangle = 1 > 0$, so $w \in -K_2^\circ$ and $w \notin K_2^\circ$ (`erratum_prop_spec_polar_sign`, `exists_antitone_not_mem_polarCone_majorizationCone`).
- **Repair (`SpectralMapping.lean`)**: Proves `dualCone_majorizationCone_eq` (`= {w | Antitone w.ofLp}`) and `polarCone_majorizationCone_eq` (`= {w | Monotone w.ofLp}`).

## Module Map

- [Papers/arxiv_2107_00117/Cones.lean](Papers/arxiv_2107_00117/Cones.lean) — Section 2 & Lemma 28: affine hull, parallel subspace, relative interior, affine cross-polytope ball, cones/pre-cones/pointed cones, conical hull, cone order `coneLE`.
- [Papers/arxiv_2107_00117/PolarityHorizon.lean](Papers/arxiv_2107_00117/PolarityHorizon.lean) — Section 2: polar/dual cones, bipolar theorem, repaired Lemma 6, horizon cone `horizonCone`, and repaired $C + C^\infty \subseteq \mathrm{cl}\, C$.
- [Papers/arxiv_2107_00117/ExtendedConvex.lean](Papers/arxiv_2107_00117/ExtendedConvex.lean) — Section 2 & Sections 4.1–4.3 preliminaries: extended-real proper/convex/closed functions, $\Gamma(E)$, $\Gamma_0(E)$, $\Gamma_0(D)$, affine majorants, Lemma 3, Remark 4, support-function duality.
- [Papers/arxiv_2107_00117/KConvexity.lean](Papers/arxiv_2107_00117/KConvexity.lean) — Section 3, Section 3.1, Definition 39: `kEpigraph`, `IsKConvex`, `IsKClosed`, $\{0\}$-convexity and affine maps, $K$-majorants/$K$-minorants.
- [Papers/arxiv_2107_00117/Scalarization.lean](Papers/arxiv_2107_00117/Scalarization.lean) — Section 3, 3.4, 3.5: scalarization $\langle u, F \rangle$, Proposition 13, Proposition 14, $K_F$ (Proposition 24), and $\hat{K}_F$ (Proposition 25).
- [Papers/arxiv_2107_00117/SpecialCones.lean](Papers/arxiv_2107_00117/SpecialCones.lean) — Sections 3.2–3.3: convexity with respect to linear subspaces, half-spaces, and polyhedral intersections.
- [Papers/arxiv_2107_00117/SmallestCones.lean](Papers/arxiv_2107_00117/SmallestCones.lean) — Section 3.5: non-existence witness $\delta_{(0,1]}$, Lemma 26, Proposition 27, Corollary 29, and Proposition 30 ($K_F = \hat{K}_F$).
- [Papers/arxiv_2107_00117/HorizonCharacterization.lean](Papers/arxiv_2107_00117/HorizonCharacterization.lean) — Sections 4.1–4.2: Proposition 31, Theorem 32, Remark 33, Corollary 34, Corollary 35 (`kUpperFCone`), unconditional/repaired forms of Proposition 36 & Corollary 37, Theorem 38 (scalar case), Proposition 40, and Proposition 41.
- [Papers/arxiv_2107_00117/SufficientConditions.lean](Papers/arxiv_2107_00117/SufficientConditions.lean) — Section 4.3: Lemma 42, Corollaries 43–44, Lemma 45, Proposition 46, Lemma 47, and Proposition 48.
- [Papers/arxiv_2107_00117/MatrixMappings.lean](Papers/arxiv_2107_00117/MatrixMappings.lean) — Sections 4.4.1–4.4.2: `SymMatrix`, $\mathbb{S}^n_+$, $\mathbb{S}^n_{++}$, Gram-matrix map (Proposition 49, $0 < m$), and squared symmetric matrix map (Proposition 50).
- [Papers/arxiv_2107_00117/InverseAndEntrywise.lean](Papers/arxiv_2107_00117/InverseAndEntrywise.lean) — Sections 4.4.3–4.4.4: inverse matrix map (Proposition 51) on $\mathbb{S}^n_{++}$ and entry-wise convex combinations $\sum_{i=1}^m f_i(x) b_i$ (Proposition 52).
- [Papers/arxiv_2107_00117/SpectralMapping.lean](Papers/arxiv_2107_00117/SpectralMapping.lean) — Section 4.4.5: spectral eigenvalue map $\lambda$ (Proposition 53), majorization cone $K_n$, repaired dual/polar cones, and $K_n\text{-}\mathrm{epi}\,\lambda = \overline{\mathrm{conv}}(\mathrm{gph}\,\lambda) \iff n \le 2$.
- [Papers/arxiv_2107_00117/CompositeConvexity.lean](Papers/arxiv_2107_00117/CompositeConvexity.lean) — Section 5: $K$-increasing functions (Definition 54), horizon function $g^\infty$, horizon level cone, Proposition 55, Example 56, Proposition 57 (4-way TFAE), Example 58, line-1955 decomposition, and Section 5.3 (Propositions 59–61).
- [Papers/arxiv_2107_00117/Errata.lean](Papers/arxiv_2107_00117/Errata.lean) — Compiling counterexamples for the false source claims and standing-hypothesis non-vacuity witnesses.
