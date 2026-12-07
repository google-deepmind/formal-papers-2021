# Completeness in Topological Vector Spaces and Filters on $\mathbb{N}$ (`arXiv:2106.15192v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Kadets and Dmytro Seliutin, *"Completeness in topological vector spaces and filters on $\mathbb{N}$"* (`arXiv:2106.15192v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Completeness in topological vector spaces and filters on $\mathbb{N}$*
- **Authors**: Vladimir Kadets, Dmytro Seliutin
- **Identifier**: `arXiv:2106.15192v1` (<https://arxiv.org/abs/2106.15192>)
- **Copyright**: Copyright © 2021 Vladimir Kadets and Dmytro Seliutin (the author(s)).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Public License.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`main.tex`), translating definitions, theorem statements, and proofs into formal Lean 4 code. No endorsement by the original authors is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2106_15192` and are re-exported by [`Papers/arxiv_2106_15192.lean`](Papers/arxiv_2106_15192/):

- [`FilterCompleteness.lean`](Papers/arxiv_2106_15192/FilterCompleteness.lean) (Sections 1–3): $f$-density, $f$-statistical convergence, Cauchyness, and completeness (`IsModulusStatLimit`, `IsModulusStatCauchy`, `IsModulusComplete`), the $f$-statistical filter (`statisticalFilter`, `modulusFilter`), stationary sets (`IsStationary`), topological vector space completeness over a filter (`IsCompleteOver`, `IsSeqCompleteTVS`), structural permanence properties (Theorem 3.3), and the metrizable/normed equivalence (Theorem 3.4).
- [`CountableCompleteness.lean`](Papers/arxiv_2106_15192/CountableCompleteness.lean) (Section 4.1): countable completeness (`IsCountablyComplete`, Lemma 4.2), asymptotically countable spaces (`IsAsymptoticallyCountable`, Theorem 4.4), sequentially complete non-countably-complete spaces via weak $\ell_2$ and weak-star $Y^*$ (Corollary 4.5), and the continuum-cardinality countably-supported subspace of $[0, 1] \to \mathbb{R}$ (Theorem 4.6).
- [`BoundedCompleteness.lean`](Papers/arxiv_2106_15192/BoundedCompleteness.lean) (Section 4.2): filter-bounded sequences (`IsPointwiseFilterBounded`, `IsFilterBounded`, `IsStationaryFilterBounded`), B-UBP filters (`IsBUBPFilter`, `IsStationaryBUBPFilter`), bounded completeness (`IsBoundedlyCompleteOver`, `IsBoundedlySeqComplete`, `IsBoundedlyCountablyComplete`), weak-star completeness (Theorems 4.8 and 4.9), Fast's Cesàro lemma (Lemma 4.10), and completeness of locally convex spaces over $f$-statistical filters (Theorem 4.11 and Corollary 4.12).
- [`UltrafilterCompleteness.lean`](Papers/arxiv_2106_15192/UltrafilterCompleteness.lean) (Section 4.3): ultrafilter characterizations of countable completeness (Remark 4.13), B-UBP property of selective (and $p$-point $+ q$-point) ultrafilters, Booth's pseudointersection lemma and selective ultrafilter existence under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), separation of completeness across free ultrafilters on $\mathbb{N}$ (Theorem 4.14), weak sequential completeness of $\ell_1$ via Schur's theorem vs. failure of bounded completeness over every free ultrafilter on $\mathbb{N}$ (Theorem 4.15), and the weak-star ultralimit functional in $\ell_\infty^* \setminus \ell_1$.
- [`BoundedFilterSpace.lean`](Papers/arxiv_2106_15192/BoundedFilterSpace.lean) (Section 5): the subspace $c(\mathfrak{F}) \subseteq \ell_\infty$ (`zeroAtInftySubmodule`, `boundedFilterConvSubmodule`), the weak pairing topology $(\ell_1, \sigma(\ell_1, E))$ (`lpOneSubspacePairing`), failure of $\mathfrak{F}$-completeness of $(\ell_1, \sigma(\ell_1, c(\mathfrak{F})))$ for every free filter $\mathfrak{F}$, and failure of sequential completeness of $(\ell_1, \sigma(\ell_1, c(\mathfrak{F}_{f\text{-st}})))$ for every unbounded modulus function $f$ (Theorem 5.4).

## Scope

- Every numbered definition, lemma, proposition, theorem, and corollary in Sections 1–5 of `arXiv:2106.15192v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 4.14 (`exists_ultrafilters_weakDual_isCompleteOver_and_not`, `exists_tvs_ultrafilters_isCompleteOver_and_not`) is proved unconditionally in Lean as an implication assuming Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), matching the set-theoretic hypothesis stated in the paper.
- Open questions posed in Section 5 (Problems 5.1, 5.2, 5.3, 5.5, and 5.6) are open mathematical questions in the source paper and are not asserted as theorems.

## Formalization Notes

During formalization, a few minor typographical and convention details in `arXiv:2106.15192v1` were clarified without altering the mathematical content of any result:

- **Proper-filter convention in Theorem 3.3(4)**: The paper defines filters on $\mathbb{N}$ to exclude $\emptyset$. Since Mathlib's `Filter` type includes the improper filter `⊥`, `IsCompleteOver.of_le` explicitly carries the guard `[F₂.NeBot]` matching the paper's convention.
- **Minor typos in Theorem 3.4**: Condition (iii) in the preprint reads *"There is a every free filter"* (for *"There is a free filter"*), and the proof's first sentence cites `(i) ⇒ (ii)` where `(iii) ⇒ (iv)` is meant. The formalization proves the intended four-way equivalence (`isTVSComplete_tfae_of_nhds_zero_isCountablyGenerated`, `isTVSComplete_tfae_of_firstCountable`).
- **Completed proof ending in Theorem 4.6**: In the preprint (`main.tex`, line 319), the proof of countable completeness for the countably-supported subspace of $\mathbb{R}^{[0,1]}$ ends immediately after taking the pointwise limit $f = \lim_{\mathfrak{F}} x_n$ in $\mathbb{R}^{[0,1]}$. The formalization completes the argument by showing that $\operatorname{supp}(f) \subseteq \bigcup_{n \in \mathbb{N}} \operatorname{supp}(x_n)$ is countable, hence $f$ belongs to the subspace (`isCountablyComplete_countableSupportUnitIntervalSubmodule`).
- **Proof details in Lemma 4.10**: The proof in the preprint divides by $8C$ for $C = \sup_n p(x_n)$ (handled cleanly in Lean by normalizing $C \ge 1$) and contains a minor sign typo on the final term inside the seminorm expansion prior to applying the triangle inequality; both are resolved in `isVonNBounded_and_cauchy_cesaroAvg` while preserving the exact theorem statement.
- **Duplicate source labels**: In the preprint's LaTeX source, two internal cross-reference labels are reused (`def-F-complete` for Definitions 3.2 and 4.7, and `thm-bcompl-Fcoml` for Theorems 4.9 and 4.14). Each numbered definition and theorem is formalized as a distinct Lean declaration.
