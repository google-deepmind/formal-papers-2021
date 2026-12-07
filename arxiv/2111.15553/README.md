# Hutchinson's Theorem in Semimetric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zsolt Páles and Mátyás Kocsis, *"Hutchinson's Theorem in Semimetric Spaces"* (`arXiv:2111.15553v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record statement discrepancies in the compiled text of Zsolt Páles and Mátyás Kocsis, *"Hutchinson's Theorem in Semimetric Spaces"* (`arXiv:2111.15553v1`, `main.tex`), together with verified Lean counterexamples (`Papers/arxiv_2111_15553/Errata.lean`) and repaired formalized theorems.

---

### 1. Total boundedness vs. boundedness without a real-valued triangle function

- **Source location**: `main.tex`, Section 2, line 197.
- **Note**: After defining totally bounded sets in an arbitrary semimetric space $(X, d)$, the text states: *"It is clear that totally bounded sets are always bounded."* Without regularity or a finite real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, this implication does not hold for an arbitrary semimetric space.
- **Counterexample (`Papers.arxiv_2111_15553.not_forall_isSemimetricBounded_of_isSemimetricTotallyBounded` in `Errata.lean`)**: On $X = \mathbb{N}$ with
  $$d(m, n) = \begin{cases} 0 & m = n,\\ \frac{1}{\max(m, n) + 1} & m \ne n \text{ and } (m = 0 \text{ or } n = 0),\\ m + n + 1 & m \ne n \text{ and } m, n \ge 1, \end{cases}$$
  $d$ is a genuine semimetric (`Papers.arxiv_2111_15553.isSemimetric_hubUnboundedNat`), every $\varepsilon > 0$ has a finite $\varepsilon$-net $\{0, 1, \dots, K\}$ with $K > \varepsilon^{-1}$ covering $\mathbb{N}$ (`Papers.arxiv_2111_15553.isSemimetricTotallyBounded_univ_hubUnboundedNat`), yet $\mathrm{diam}(\mathbb{N}) = \infty$ (`Papers.arxiv_2111_15553.not_isSemimetricBounded_univ_hubUnboundedNat`).
- **Formalized statement**: `Papers.arxiv_2111_15553.IsSemimetricTotallyBounded.isSemimetricBounded` (`SemimetricSpace.lean`) proves that every totally bounded subset of a semimetric space admitting a real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$ is bounded.

---

### 2. General Picard error estimate index typo in Theorem 12

- **Source location**: `main.tex`, Section 4, Theorem 12, line 575.
- **Note**: The theorem statement prints
  $$d(x_k, x_0) \le \psi \circ \varphi^{k - \ell}(d(x_k, x_{k+1})), \qquad \ell \in \{1, \dots, k\},$$
  using $d(x_k, x_{k+1})$ on the right-hand side instead of the base-step distance $d(x_\ell, x_{\ell+1})$ used in the proof (line 587). In addition, the second inequality $d(x_k, x_0) \le \varphi(d(x_{k-1}, x_0))$ requires $k \ge 2$ when the sequence $(x_k)$ is $1$-indexed ($x_1 = x$).
- **Counterexample (`Papers.arxiv_2111_15553.counterexample_terror_literal` in `Errata.lean`)**: On $(\mathbb{R}, \mathrm{dist})$ with $T(x) = x / 2$, $\varphi(t) = t / 2$, $\Phi(u, v) = u + v$ (yielding $\psi(t) = 2t$), $x_1 = 1$ (so $x_k = 2^{1-k}$ and $x_0 = 0$), $k = 2$, and $\ell = 1$:
  $$d(x_2, x_0) = \frac{1}{2} > \frac{1}{4} = \psi\!\left(\varphi^{2 - 1}\bigl(d(x_2, x_3)\bigr)\right).$$
- **Amended statements**: `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_dist_fixedPoint_le` and `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le` (`FixedPoint.lean`) formalize the intended bound $\psi(\varphi^{k-\ell}(d(x_\ell, x_{\ell+1})))$, and `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le_step` proves the convergence-speed inequality for $k \ge 2$ (while `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_succ_dist_fixedPoint_le` states the $0$-indexed version for all $k \in \mathbb{N}$).

---

### 3. General fractal error estimate index typo in Theorem 15

- **Source location**: `main.tex`, Section 4, Theorem 15, line 634.
- **Note**: Inheriting the typographical index from Theorem 12, the first inequality prints
  $$D(H_k, H_0) \le \psi \circ \varphi^{k - \ell}(D(H_k, H_{k+1})), \qquad \ell \in \{1, \dots, k\},$$
  with $D(H_k, H_{k+1})$ rather than $D(H_\ell, H_{\ell+1})$, and the second inequality $D(H_k, H_0) \le \varphi(D(H_{k-1}, H_0))$ requires $k \ge 2$ under $1$-based indexing.
- **Counterexample (`Papers.arxiv_2111_15553.counterexample_tfestimates_literal` in `Errata.lean`)**: On $(\mathbb{R}, \mathrm{dist})$ with $n = 1$, $T_1(x) = x / 2$, $\varphi(t) = t / 2$, $\Phi(u, v) = u + v$, $H_1 = \{1\}$ (so $H_k = \{2^{1-k}\}$ and $H_0 = \{0\}$), $k = 2$, and $\ell = 1$:
  $$D(H_2, H_0) = \frac{1}{2} > \frac{1}{4} = \psi\!\left(\varphi^{2 - 1}\bigl(D(H_2, H_3)\bigr)\right).$$
- **Amended statements**: `Papers.arxiv_2111_15553.hutchinson_iterate_hausdorffPompeiuDist_le` and `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le` (`Hutchinson.lean`) formalize the intended estimate with $D(H_\ell, H_{\ell+1})$, and `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le_step` proves the convergence-speed estimate for $k \ge 2$ (with `Papers.arxiv_2111_15553.hutchinson_iterate_succ_hausdorffPompeiuDist_le` for all $k \in \mathbb{N}$ in $0$-based indexing).

## Source & Attribution

- **Title**: Hutchinson's Theorem in Semimetric Spaces
- **Authors**: Zsolt Páles and Mátyás Kocsis
- **Copyright**: Copyright © 2021 Zsolt Páles and Mátyás Kocsis (retained by the authors under the Creative Commons license)
- **Source**: `arXiv:2111.15553v1` (2021-11-30), https://arxiv.org/abs/2111.15553 (compiled TeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint and these derived formalizations are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modifications Notice**: This Lean 4 formalization (`Papers/arxiv_2111_15553.lean` and `Papers/arxiv_2111_15553/*`, including this `README.md`) is an AI-generated adapted formalization translating the mathematical definitions, theorems, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled results from Sections 1–4 of `main.tex` are formalized faithfully and without `sorry`:

- **Section 2 — Basic Semimetric Theory & Hausdorff's Theorem** (`Papers/arxiv_2111_15553/SemimetricSpace.lean`):
  - Extended-real and real-valued triangle functions (`Papers.arxiv_2111_15553.IsTriangleFunction`, `Papers.arxiv_2111_15553.IsRealTriangleFunction`, `Papers.arxiv_2111_15553.IsRegularTriangleFunction`), optimality of the basic triangle function `Metric.semimetricTriangleModulus` (Eq. (2)), regularity characterizations, and upper semicontinuity criterion.
  - Vanishing ball-diameter characterization of regularity (Lemma 1, Eq. (3)), limit uniqueness, Cauchy property of convergent sequences, sequential closedness, interior ball containment, and Hausdorffness of `Metric.semimetricTopology` (Lemma 2).
  - Continuity of Lipschitzian maps (Eq. (4), Lemma 3), total boundedness, $\mathscr{T}(X)$ (`Papers.arxiv_2111_15553.SemimetricTotallyBoundedSets`), $\mathscr{K}(X)$ (`Papers.arxiv_2111_15553.SemimetricCompacts`), and Hausdorff's compactness characterization (Theorem 4).
- **Section 3 — Hausdorff–Pompeiu Distance & Blaschke Theorems** (`Papers/arxiv_2111_15553/HausdorffPompeiu.lean`):
  - Extended-real and real Hausdorff–Pompeiu distance (`Papers.arxiv_2111_15553.hausdorffPompeiuEDist`, `Papers.arxiv_2111_15553.hausdorffPompeiuDist`), finite-union estimates (Lemma 5, Eq. (7)), and finite-union convergence (Lemma 6).
  - The space $\mathscr{F}(X)$ of nonempty closed bounded sets (`Papers.arxiv_2111_15553.SemimetricClosedBoundedSets`), induced semimetric and triangle-function structure on $\mathscr{F}(X)$ and $\mathscr{K}(X)$ (Theorem 7), and Blaschke's completeness theorems for $\mathscr{F}(X)$ and $\mathscr{K}(X)$ (Theorems 8 and 9).
- **Section 4 — Fixed-Point Theory & Stability** (`Papers/arxiv_2111_15553/FixedPoint.lean`):
  - Comparison-function contractions (`Papers.arxiv_2111_15553.IsSemimetricPhiContraction`), continuity, and a direct proof of the Bessenyei–Páles fixed-point theorem (Theorem 10) under standard Lean axioms.
  - The error bound function `Papers.arxiv_2111_15553.semimetricErrorFun` ($\psi$, Eq. (13)), the fixed-point error lemma (Lemma 11, Eq. (12)), repaired general and convergence-speed error estimates (Theorem 12), and fixed-point stability under pointwise convergence (Theorem 13).
- **Sections 1 & 4 — Hutchinson's Theorem, Fractal Error Estimates & Stability** (`Papers/arxiv_2111_15553/Hutchinson.lean`):
  - Fractals and invariance equation (`Papers.arxiv_2111_15553.IsFractal`, Eq. (1)), set-valued and compact Hutchinson operators (`Papers.arxiv_2111_15553.hutchinsonOp`, `Papers.arxiv_2111_15553.hutchinsonCompactOp`, Eq. (14)), Hutchinson's theorem (Theorem 14), repaired fractal error estimates (Theorem 15), and fractal stability (Theorem 16).
  - Concrete non-metric instantiation `Papers.arxiv_2111_15553.sqSemimetric_hutchinson_witness` on $(\mathbb{R}, (x - y)^2)$ with $\Phi(u, v) = 2(u + v)$, $\varphi(t) = t / 4$, $T_0(x) = x / 2$, $T_1(x) = (x + 1) / 2$, and unique attractor $[0, 1]$.
- **Source Discrepancies** (`Papers/arxiv_2111_15553/Errata.lean`, `## Formalization Notes`):
  - Counterexamples and adjusted formulations for three statement discrepancies in the compiled source text (`main.tex` line 197, Theorem 12 at line 575, and Theorem 15 at line 634).

## Section-to-Module Map

| Source section / results | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2)–(4), Lemmas 1–3, Theorem 4) | `SemimetricSpace.lean` | `Papers.arxiv_2111_15553.IsTriangleFunction`, `Papers.arxiv_2111_15553.IsRealTriangleFunction`, `Papers.arxiv_2111_15553.isRegularSemimetric_iff_tendsto_iSup_semimetricEDiam`, `Papers.arxiv_2111_15553.IsSemimetricLipschitz.continuous`, `Papers.arxiv_2111_15553.IsRegularSemimetric.isCompact_semimetricTopology_iff` |
| Section 3 (Eq. (7), Lemmas 5–6, Theorems 7–9) | `HausdorffPompeiu.lean` | `Papers.arxiv_2111_15553.hausdorffPompeiuDist`, `Papers.arxiv_2111_15553.hausdorffPompeiuDist_iUnion_le`, `Papers.arxiv_2111_15553.tendsto_hausdorffPompeiuDist_iUnion`, `Papers.arxiv_2111_15553.isSemimetric_hausdorffPompeiuDist_compacts`, `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_closedBounded`, `Papers.arxiv_2111_15553.isSemimetricComplete_hausdorffPompeiuDist_compacts` |
| Section 4, single-valued (Eqs. (12)–(13), Theorem 10, Lemma 11, Theorems 12–13) | `FixedPoint.lean` | `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.existsUnique_fixedPt`, `Papers.arxiv_2111_15553.semimetricErrorFun`, `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.dist_fixedPoint_le_errorFun`, `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le`, `Papers.arxiv_2111_15553.tendsto_fixedPoint_of_tendsto_pointwise`, `Papers.arxiv_2111_15553.fixedPoint_tendsto_fixedPoint_of_tendsto_pointwise` |
| Sections 1 & 4, fractals (Eqs. (1) & (14), Theorems 14–16) | `Hutchinson.lean` | `Papers.arxiv_2111_15553.IsFractal`, `Papers.arxiv_2111_15553.hutchinsonCompactOp`, `Papers.arxiv_2111_15553.existsUnique_isFractal_semimetricCompacts`, `Papers.arxiv_2111_15553.hutchinsonAttractor`, `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le`, `Papers.arxiv_2111_15553.tendsto_hutchinsonAttractor_of_tendsto_pointwise`, `Papers.arxiv_2111_15553.hutchinsonAttractor_tendsto_of_tendsto_pointwise`, `Papers.arxiv_2111_15553.sqSemimetric_hutchinson_witness` |
| Statement discrepancies (Section 2 line 197, Theorems 12 & 15) | `Errata.lean` | `Papers.arxiv_2111_15553.not_forall_isSemimetricBounded_of_isSemimetricTotallyBounded`, `Papers.arxiv_2111_15553.counterexample_terror_literal`, `Papers.arxiv_2111_15553.counterexample_tfestimates_literal` |
