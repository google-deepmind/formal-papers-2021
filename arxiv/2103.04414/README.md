# Subshifts and Colorings on Ascending HNN-Extensions of Finitely Generated Abelian Groups (`arXiv:2103.04414v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Subshifts and colorings on ascending HNN-extensions of finitely generated abelian groups*
- **Author(s)**: EDUARDO SILVA
- **Copyright**: Copyright © 2021 EDUARDO SILVA (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04414 (`arXiv:2103.04414v3`, updated 2021-08-03); DOI: https://doi.org/10.1017/etds.2021.95; *Ergodic Theory and Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

Every compiled definition, construction, lemma, proposition, corollary, theorem, and diagram-backed counterexample in `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`) is formalized in `namespace Papers.arxiv_2103_04414` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (*Further questions and possible generalizations*) poses open research problems and contains no theorem statements.

---

## Shared Mathematical Carriers & Prerequisites

The formalization states all objects and theorems on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Ascending HNN-extensions & Baumslag–Solitar groups**: `Mathlib.GroupTheory.HNNExtension` (`HNNExtension`, `HNNExtension.NormalWord`), `PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar` (`BaumslagSolitar m n`), and `PaperLib.GroupTheory.BassSerre.AscendingHNN` (`HNNExtension.Ascending G ψ hψ`, `HNNExtension.Ascending.level`, `HNNExtension.Ascending.NormalForm`, `HNNExtension.Ascending.gSection`, `BaumslagSolitar.oneMulEquivAscendingHNN`).
- **Cayley graphs, isoperimetry & finitely frozen colorings**: `Mathlib.Combinatorics.SimpleGraph.Cayley` (`SimpleGraph.mulCayley`), `PaperLib.Probability.Percolation.Isoperimetry`, and `PaperLib.Combinatorics.SimpleGraph.FinitelyFrozen` (`SimpleGraph.Coloring.IsFinitelyFrozen`, `SimpleGraph.infEdgeIsoperimetricConst`, `SimpleGraph.not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric`, `SimpleGraph.exists_coloring_extend_of_degree_le`).
- **Group subshifts, Følner sequences & amenable topological entropy**: `PaperLib.Dynamics.SymbolicDynamics.Subshift` (`SymbolicDynamics.FullShift.MulSubshift`, `MulSubshift.IsOfFiniteType`), `PaperLib.Dynamics.SymbolicDynamics.SlidingBlock` (`admissibleBlocks`), `PaperLib.Dynamics.SymbolicDynamics.PeriodicSubshift` (`leftShift`, `shiftStabilizer`, `IsWeaklyPeriodic`, `IsStronglyPeriodic`), `PaperLib.Dynamics.SymbolicDynamics.StronglyIrreducible` (`MulSubshift.IsStronglyIrreducible`), `TauCeti.GroupTheory.Amenable.Foelner`, and `PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy` (`SymbolicDynamics.FullShift.IsRightFoelnerSeq`, `MulSubshift.topEntropy`).

---

## Module Map

- `Papers/arxiv_2103_04414.lean` — Top-level umbrella module re-exporting all modules below.
- `Papers/arxiv_2103_04414/Preliminaries.lean` — Britton normal form, ascending HNN normal forms, the right Cayley graph `bsCayley N` of $\mathrm{BS}(1, N)$, $\mathbb{Z}$-sections, sheets, and graph-coloring subshifts `gcsSubshift N n`.
- `Papers/arxiv_2103_04414/Rectangles.lean` — Rectangles $R_m = \{a^k b^i \mid 0 \le k < N^m,\ 0 \le i < m\}$ (`bsRectangle N m`), right Følner convergence, exact edge-boundary counts, and vanishing edge-isoperimetric constant of `bsCayley N`.
- `Papers/arxiv_2103_04414/PeriodicityRigidity.lean` — $H$-periodicity and equal same-level $G$-sections on $G *_\psi$, strong-periodicity corollary, compactness limit-point construction, and strongly periodic monochromatic configurations in shifts of finite type.
- `Papers/arxiv_2103_04414/PeriodicityBS.lean` — Specialization of weak periodicity rigidity to $\mathrm{BS}(1, N)$, non-strongly-periodic monochromatic counterexamples, and a concrete joint SFT witness on $\mathrm{BS}(1, 2)$.
- `Papers/arxiv_2103_04414/LocalExtensibility.lean` — Classification of `gcsSubshift N 2` by parity of $N$, global extensibility of locally admissible patterns for $n \ge 5$, and non-extensible locally admissible patterns for $n \in \{3, 4\}$ (including the connected $14$-vertex pattern in $\mathrm{BS}(1, 2)$).
- `Papers/arxiv_2103_04414/RectangleExtension.lean` — Global extensibility of locally admissible $n$-colorings ($n \ge 3$) on rectangles $R_m$, step-by-step extension $R_m \to R_{m+1}$, and nonemptiness of `gcsSubshift N n` for $n \ge 3$.
- `Papers/arxiv_2103_04414/MixingAndFrozen.lean` — Simultaneous extension and strong irreducibility for $n \ge 5$, frozen-coloring obstruction to strong irreducibility, constructive frozen $3$-colorings for all $N \ge 2$, nonexistence of frozen colorings for $n \ge 4$, and the exact equivalence `exists_isFrozenGCS_iff_eq_three`.
- `Papers/arxiv_2103_04414/EntropyBounds.lean` — Vanishing topological entropy for $n = 2$ and general two-sided bounds $\log(n - 2) \le h_{\mathrm{top}}(\mathcal{C}_n) \le \log(n - 1)$ for $n \ge 3$.
- `Papers/arxiv_2103_04414/TopologicalEntropy.lean` — Quantitative lower bounds and strict positivity of $h_{\mathrm{top}}(\mathcal{C}_3)$ for odd and even $N \ge 2$, and the summary entropy theorem.

---

## Main Theorem Correspondence

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 & Theorem 3.3 | `weak_periodicity_rigidity`, `exists_mem_all_gSectionPeriodic`, `exists_mem_hasEqualSameLevelGSections`, `exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType`, `weak_periodicity_bs` | `PeriodicityRigidity.lean`, `PeriodicityBS.lean` |
| Theorem 1.2 | `exists_isFrozenGCS_iff_eq_three` | `MixingAndFrozen.lean` |
| Theorem 1.3 | `summary_gcs_entropy` | `TopologicalEntropy.lean` |
| Proposition 2.1 | `hnn_britton_normal_form` | `Preliminaries.lean` |
| Lemma 2.2 | `ascending_t_pow_mul_of` | `Preliminaries.lean` |
| Proposition 2.3 | `ascending_exists_unique_normalForm` | `Preliminaries.lean` |
| Proposition 2.4 | `bsRectangle_isRightFoelnerSeq` | `Rectangles.lean` |
| Proposition 3.1 | `isGSectionPeriodic_of_level_ge`, `eq_of_shared_base_gSection_of_level_ge`, `eq_of_same_level_shared_base`, `eq_of_same_level_exists_common_base` | `PeriodicityRigidity.lean` |
| Corollary 3.2 | `isGSectionPeriodic_of_isStronglyPeriodic`, `hasEqualSameLevelGSections_of_isStronglyPeriodic` | `PeriodicityRigidity.lean` |
| Section 3, Remark 1 | `not_isStronglyPeriodic_ascendingMonochromaticNotStronglyPeriodic`, `not_isStronglyPeriodic_bsMonochromaticNotStronglyPeriodic` | `PeriodicityBS.lean` |
| Proposition 4.1 | `gcsSubshift_two_eq_bot_of_even`, `natCard_gcsSubshift_two_of_odd`, `nonempty_gcsSubshift_two_of_odd`, `nonempty_gcsSubshift_of_three_le` | `LocalExtensibility.lean`, `RectangleExtension.lean` |
| Proposition 4.2 | `globallyAdmissible_of_locallyAdmissible_five_le` | `LocalExtensibility.lean` |
| Section 4.1, Remark 2 | `exists_locallyAdmissible_not_globallyAdmissible_three`, `exists_locallyAdmissible_not_globallyAdmissible_four`, `exists_connected_locallyAdmissible_not_globallyAdmissible_four_bs_two` | `LocalExtensibility.lean` |
| Lemma 4.3 | `exists_extend_bsRectangle_succ` | `RectangleExtension.lean` |
| Proposition 4.4 | `globallyAdmissible_bsRectangle_of_three_le` | `RectangleExtension.lean` |
| Theorem 4.5 | `exists_mem_gcsSubshift_extend_disjoint`, `isStronglyIrreducible_gcsSubshift_of_five_le` | `MixingAndFrozen.lean` |
| Proposition 4.6 | `not_isStronglyIrreducible_of_exists_isFrozenGCS` | `MixingAndFrozen.lean` |
| Theorem 4.7 | `exists_isFrozenGCS_three`, `not_isStronglyIrreducible_gcsSubshift_three`, `not_mem_gcsSubshift_reduced_formula_mod_two_case` | `MixingAndFrozen.lean` |
| Proposition 4.8 | `not_isFinitelyFrozen_of_degree_isoperimetric` | `MixingAndFrozen.lean` |
| Theorem 4.9 | `infEdgeIsoperimetricConst_bsCayley_eq_zero`, `not_isFrozenGCS_of_four_le` | `Rectangles.lean`, `MixingAndFrozen.lean` |
| Theorem 4.10 | `topologicalEntropy_gcsSubshift_two`, `patternCard_bsRectangle_succ_le`, `pow_sub_two_le_patternCard_bsRectangle`, `gcs_entropy_estimates` | `EntropyBounds.lean` |
| Theorem 4.11 | `half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd`, `log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even`, `log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even`, `pos_topologicalEntropy_gcsSubshift_three` | `TopologicalEntropy.lean` |

---

## Formalization Notes

Below we record three mathematical clarifications and proof-formula repairs relative to `arXiv:2103.04414v3` (`Subshifts_and_colorings_on_ascending_HNN_extensions.tex`), all proved under standard Lean axioms on canonical `BaumslagSolitar 1 N` carriers.

### 1. Følner handedness in Proposition 2.4 (`Subshifts_and_colorings_on_ascending_HNN_extensions.tex:191, 281-286`)

- **Source statement**: Section 2.1 defines Følner sequences using left translates $\lim_{n \to \infty} |g F_n \triangle F_n| / |F_n| = 0$, and Proposition 2.4 states that the rectangles $R_m = \{a^k b^i \mid 0 \le k < N^m,\ 0 \le i < m\}$ form a Følner sequence in $\mathrm{BS}(1, N)$ ($N \ge 2$).
- **Clarification**: Under left multiplication by $b$, $b \cdot a^k b^i = a^{Nk} b^{i+1}$ has $a$-exponent divisible by $N$, so $b \cdot R_m$ misses all $m \cdot N^{m-1}$ elements of $R_m$ with $N \nmid k$ (and $|b R_m \triangle R_m| / |R_m| \not\to 0$). Instead, $\{R_m\}$ is a **right** Følner sequence ($\lim_{m \to \infty} |R_m g \triangle R_m| / |R_m| = 0$), which is the handedness that pairs with the left-shift topological entropy `MulSubshift.topEntropy` used in Theorems 4.10 and 4.11.
- **Formalization**: `Papers.arxiv_2103_04414.bsRectangle_isRightFoelnerSeq` (`Papers/arxiv_2103_04414/Rectangles.lean`).

### 2. Reduced normal-form formula in the $N \equiv 2 \pmod{3}$ case of Theorem 4.7 (`Subshifts_and_colorings_on_ascending_HNN_extensions.tex:672-688`)

- **Source step**: In the proof of Theorem 4.7 for $N \equiv 2 \pmod{3}$, a configuration $x \in \{0, 1, 2\}^{\mathrm{BS}(1, N)}$ is defined on the reduced normal form $g = b^{-j} a^k b^i$ from Proposition 2.3 by
  $$x_g \coloneqq i - j + k \pmod{3},$$
  and it is argued that $x_{gb} = x_g + 1 \pmod{3}$ for all $g \in \mathrm{BS}(1, N)$, so that $x \in \mathcal{C}_3$.
- **Discrepancy**: Right-multiplying $g = b^{-j} a^k b^i$ by $b$ does not preserve reducedness when $j \ge 1$, $i = 0$, and $N \mid k$. For $N = 2$, the element $g = b^{-1} a^2$ has reduced normal form $(j, k, i) = (1, 2, 0)$, whereas $gb = b^{-1} a^2 b = a$ reduces to $(0, 1, 0)$ rather than $(1, 2, 1)$. Evaluating $i - j + k \pmod{3}$ on the reduced normal forms gives $0 - 1 + 2 \equiv 1 \pmod{3}$ at $g$ and $0 - 0 + 1 \equiv 1 \pmod{3}$ at $gb$, so $x \notin \mathcal{C}_3$.
- **Counterexample**: `Papers.arxiv_2103_04414.not_mem_gcsSubshift_reduced_formula_mod_two_case` (`Papers/arxiv_2103_04414/MixingAndFrozen.lean`).
- **Repair**: For $N = 2$, defining the coloring via the affine action of $\mathrm{BS}(1, 2)$ on $\mathbb{Z}/3\mathbb{Z}$ (`a ↦ (+1)`, `b ↦ (2 · _)`) plus the exponent homomorphism—and for all $N \ge 3$ via the group homomorphism $\mathrm{BS}(1, N) \to \mathbb{Z}/(N - 1)\mathbb{Z}$ (`a ↦ 1`, `b ↦ 0`) composed with a proper $3$-coloring of the cycle $\mathbb{Z}/(N - 1)\mathbb{Z}$—gives a well-defined frozen $3$-coloring for every $N \ge 2$ in `Papers.arxiv_2103_04414.exists_isFrozenGCS_three` (`Papers/arxiv_2103_04414/MixingAndFrozen.lean`).

### 3. Odd-level pattern formula in the even-$N$ case of Theorem 4.11 (`Subshifts_and_colorings_on_ascending_HNN_extensions.tex:908-955`)

- **Source step**: For even $N \ge 2$ and $m \ge 1$, the proof of Theorem 4.11 defines a pattern $p$ on $R_{2m}$ with period $N^2 + 1$: even levels $2i$ repeat $(0(12)^{N^2/2})^\infty$, and on odd levels $2i + 1$ for $\ell \in \{0, \dots, N^2\}$ ($x = (N^2 + 1)k + \ell$), $p$ sets color $\alpha$ for $\ell = 0$, color $0$ for $\ell \in \{N, N^2 + 1 - N\}$, color $1$ for even $\ell \notin \{0, N, N^2 + 1 - N\}$, and color $2$ for odd $\ell \notin \{N, N^2 + 1 - N\}$.
- **Discrepancy**: For even $N \ge 4$, right-multiplication by $a$ on level $1$ ($i = 0$) shifts the base exponent by $N$, which is even, so horizontally adjacent vertices at even positions $\ell$ and $\ell + N$ can both receive color $1$. For example, at $N = 4$ ($N^2 + 1 = 17$, excluded positions $\{4, 13\}$), the adjacent vertices $a^8 b$ ($\ell = 8$) and $a^8 b \cdot a = a^{12} b$ ($\ell = 12$) in $R_2$ both receive color $1$.
- **Repair**: For $N = 2$, using $[0, 1, 2, 1, 2] \bmod 5$ on even levels and $[\alpha, 2, 0, 0, 1] \bmod 5$ ($\alpha \in \{1, 2\}$) on odd levels surrounds every vertex at $(5k, 2i + 1)$ exclusively by $0$-colored Cayley neighbors, yielding $h_{\mathrm{top}}(\mathcal{C}_3) \ge \frac{1}{10} \log 2 = \frac{1}{2(2^2 + 1)} \log 2$. For even $N \ge 4$, using $N \equiv -1 \pmod{N + 1}$ with period $N + 1$ surrounds every vertex at $((N + 1)k, 2i + 1)$ by $0$-colored neighbors and establishes the stronger lower bound $h_{\mathrm{top}}(\mathcal{C}_3) \ge \frac{1}{2(N + 1)} \log 2 \ge \frac{1}{2(N^2 + 1)} \log 2$. Both Theorem 4.11 and Theorem 1.3 hold as stated in `Papers.arxiv_2103_04414.log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even`, `Papers.arxiv_2103_04414.log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even`, `Papers.arxiv_2103_04414.pos_topologicalEntropy_gcsSubshift_three`, and `Papers.arxiv_2103_04414.summary_gcs_entropy` (`Papers/arxiv_2103_04414/TopologicalEntropy.lean`).
