# Smooth Torus Quotients of Richardson Varieties in the Grassmannian (`arXiv:2112.08036`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the
Grassmannian* (`arXiv:2112.08036`), proving necessary and sufficient geometric and combinatorial
criteria for the GIT quotient of a Richardson variety $X^v_w \subseteq \mathrm{Gr}_{k,n}$ by the
diagonal torus $T \subset \mathrm{SL}_n$ (with respect to the Plücker line bundle, for coprime
$0 < k < n$) to be smooth.

## Source & Attribution

- **Title**: *Smooth torus quotients of Richardson varieties in the Grassmannian*
- **Author(s)**: Sarjick Bakshi
- **Copyright**: Copyright © 2023 Sarjick Bakshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08036 (`arXiv:2112.08036v1`); DOI: https://doi.org/10.1142/s0219498825501245; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: All geometric theorems are established over an arbitrary infinite perfect field
  `K` (using `Proj` of the Plücker quotient ring, `AlgebraicGeometry.gitSemistableOpens`, and
  `AlgebraicGeometry.Smooth`), together with explicit specializations to `ℂ`.
- **Errata and sharp repairs**: Several minor inaccuracies in the preprint—most notably the
  opposite-Schubert inequality in condition `(3)` and the conjunction in condition `(2)` of
  Theorems 1.1 / 5.3, along with minor index typos in Section 3 and Examples 3.2, 6.2, and 6.3—are
  documented in [Formalization Notes](#formalization-notes), accompanied by formal counterexamples over `ℂ` and the
  sharp repaired Main Theorem.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2112_08036` and are re-exported by
[`Papers/arxiv_2112_08036.lean`](Papers/arxiv_2112_08036/).

| Module | Contents |
| :--- | :--- |
| [`Combinatorics.lean`](Papers/arxiv_2112_08036/Combinatorics.lean) | Bruhat order on $I(k,n)$, longest-element duality `dualIdx`, Young diagrams `boldSeq`, Lakshmibai–Weyman hook components `lwHookComponent` / `schubertSingSet` / `oppSchubertSingSet`, tangent-pair count formula, minimal semistable indices $w_{k,n}$ and $v_{k,n}$, balanced column-major chain, pigeonhole necessity, and combinatorial smoothness equivalences. |
| [`ChartMatrices.lean`](Papers/arxiv_2112_08036/ChartMatrices.lean) | Plücker chart matrices (`chartMat`, `colBlock`, `selectorMat`, `sectionMat`), parabolic and big-cell coordinate rings (`ParabolicRing`, `BigCellRing`), and Borel-invariance predicates (`IsUpperTriInvariant`, `IsLowerTriInvariant`). |
| [`RowEchelon.lean`](Papers/arxiv_2112_08036/RowEchelon.lean) | Explicit reduced row echelon form and pivot structure of matrices representing points in Grassmannian Plücker charts, used for Borel orbit transitivity. |
| [`TorusGrading.lean`](Papers/arxiv_2112_08036/TorusGrading.lean) | Multidegree torus-weight grading on the Plücker coordinate ring, $\mathrm{SL}_n$ diagonal torus `SLDiagTorus`, torus-invariant graded subalgebra, and identification of `Proj.domainOpen` with `AlgebraicGeometry.gitSemistableOpens`. |
| [`TorusAction.lean`](Papers/arxiv_2112_08036/TorusAction.lean) | Root lattice `RootLattice` and spanning-tree basis, Laurent trivialization, `RootLattice n`-grading on homogeneous localizations `Away`, and surjectivity of the torus GIT quotient map (`surjective_partialMap_torusQuotient`). |
| [`TorusSmoothness.lean`](Papers/arxiv_2112_08036/TorusSmoothness.lean) | GIT quotient morphism `torusQuotientToSpec` and local slice/descent for the free torus quotient on the semistable locus: smoothness of the torus GIT quotient iff the semistable locus lies in the regular locus. |
| [`Transversality.lean`](Papers/arxiv_2112_08036/Transversality.lean) | Explicit chart-level transversality (product decomposition) of the Schubert and opposite Schubert ideals on every Plücker chart $U_\sigma$ ($\sigma \in [v, w]$). |
| [`ChartIdeals.lean`](Papers/arxiv_2112_08036/ChartIdeals.lean) | Presentation of Schubert, opposite Schubert, and Richardson chart ideals and global-to-chart dehomogenization isomorphisms (`awayPluckerEquivChartQuot`) on standard affine charts $U_\sigma$. |
| [`RichardsonIdeals.lean`](Papers/arxiv_2112_08036/RichardsonIdeals.lean) | Homogeneous Plücker ideals `schubertIdeal`, `oppSchubertIdeal`, and `richardsonIdeal`, $T$-fixed points, `nonempty_proj_richardsonIdeal_iff`, `richardsonIdeal_le_richardsonIdeal_iff`, and longest-element duality isomorphism `oppSchubertProjIsoSchubert`. |
| [`SemistableLocus.lean`](Papers/arxiv_2112_08036/SemistableLocus.lean) | Exact non-emptiness criteria for the semistable loci of $X^v_w$, $X(w)$, and $X^v$ (Theorems 4.1 & 4.2, Remark 4.4), subvariety intersection criteria, and Lemma 5.1. |
| [`BilleyCoskun.lean`](Papers/arxiv_2112_08036/BilleyCoskun.lean) | Global Billey–Coskun theorem (Theorem 3.4): $(X^v_w)_{\mathrm{reg}} = X(w)_{\mathrm{reg}} \cap X^v_{\mathrm{reg}}$ on $X^v_w$ via chart-level transversality and regularity descent. |
| [`SchubertCotangent.lean`](Papers/arxiv_2112_08036/SchubertCotangent.lean) | Zariski cotangent space dimension at the $T$-fixed point $e_\tau \in X(w)$ equals `card (schubertTangentPairs τ w)`. |
| [`SchubertOrigin.lean`](Papers/arxiv_2112_08036/SchubertOrigin.lean) | Krull dimension of $\mathcal{O}_{X(w), e_\tau}$ equals `schubertDim w`, yielding regularity at $e_\tau$ iff $\tau$ lies below no Lakshmibai–Weyman component of $w$. |
| [`SchubertRegularity.lean`](Papers/arxiv_2112_08036/SchubertRegularity.lean) | Borel translation on charts and $B$-orbit reduction proving the full Lakshmibai–Weyman singular-locus theorem (Theorem 3.1), its opposite-Schubert dual via longest-element isomorphism, and the explicit Richardson singular locus decomposition. |
| [`MainTheorem.lean`](Papers/arxiv_2112_08036/MainTheorem.lean) | Theorem 5.2 (Bakshi–Kannan–Subrahmanyam), sharp repaired Main Theorem 1.1 / 5.3, smoothness of the minimal semistable quotients, 4 geometric counterexamples over `ℂ` to unedited source claims, and all Section 3, 4, and 6 examples in $\mathrm{Gr}_{4,9}$. |

## Paper-to-Lean Declaration Map

| Paper Result (`arXiv:2112.08036`) | Lean Declaration (`Papers.arxiv_2112_08036.*`) |
| :--- | :--- |
| Theorem 3.1 (Lakshmibai–Weyman) | `not_mem_schubert_regularLocus_iff`, `mem_schubert_regularLocus_iff` |
| Dual opposite-Schubert singular locus (§3) | `not_mem_oppSchubert_regularLocus_iff`, `mem_oppSchubert_regularLocus_iff` |
| Theorem 3.4 (Billey–Coskun) | `not_mem_richardson_regularLocus_iff`, `not_mem_richardson_regularLocus_iff_singSet` |
| Examples 3.2, 3.3, 3.5 ($\mathrm{Gr}_{4,9}$) | `example_3_2_schubertSingSet`, `example_3_3_oppSchubertSingSet`, `example_3_5_richardsonSingComponents` |
| Theorem 4.1 (minimal semistable Schubert $w_{k,n}$) | `nonempty_schubertSemistable_iff`, `nonempty_schubert_gitSemistableOpens_iff`, `idxVal_minSemistableUpper` |
| Theorem 4.2 & Remark 4.4 (minimal semistable Richardson $v_{k,n}, w_{k,n}$) | `nonempty_richardsonSemistable_iff`, `nonempty_richardson_gitSemistableOpens_iff`, `remark_4_4_examples_complex` |
| Example 4.3 ($\mathrm{Gr}_{4,9}$) | `example_4_3_minSemistable_gr49` |
| Lemma 5.1 (quotient smoothness $\Leftrightarrow X^{ss} \subseteq X_{\mathrm{sm}}$) | `smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus`, `smooth_richardsonTorusQuotient_iff_gitSemistableOpens_subset_regularLocus` |
| Theorem 5.2 (Bakshi–Kannan–Subrahmanyam) | `smooth_schubertTorusQuotient_tfae`, `smooth_schubertTorusQuotient_tfae_complex` |
| Theorems 1.1 & 5.3 (Main Theorem, sharp repair) | `smooth_richardsonTorusQuotient_tfae`, `smooth_richardsonTorusQuotient_tfae_complex` |
| Smoothness of minimal quotients (§1, Ex. 6.1) | `smooth_minimalRichardsonTorusQuotient`, `smooth_minimalSchubertTorusQuotient`, `example_6_1_smooth_complex` |
| Examples 6.2, 6.3, 6.4 ($\mathrm{Gr}_{4,9}$) | `example_6_2_smooth_complex`, `example_6_3_nonSmooth_complex`, `example_6_4_nonSmooth_complex` |

## Formalization Notes

This file records factual discrepancies found in the compiled LaTeX source
(`main.tex`) of Sarjick Bakshi, *Smooth torus quotients of
Richardson varieties in the Grassmannian* (`arXiv:2112.08036`), together with machine-checked
counterexamples (proved under standard Lean axioms) and the sharp repaired statements proved in
this formalization.

### 1. Opposite-Schubert Combinatorial Condition in Theorems 1.1 & 5.3 (`main.tex:121`, `main.tex:355`, `main.tex:365`)

- **Source statement**: With $v = (c_1, \dots, c_k) \le v_{k,n} = (1, a_1, \dots, a_{k-1})$ and
  $w = (b_1, \dots, b_k) \ge w_{k,n} = (a_1, \dots, a_k)$, condition `(3)` of Theorem 1.1
  (`main.tex:121`) and Theorem 5.3 (`main.tex:355`) states:
  > whenever $c_j \ge c_{j-1} + 2$, we have $a_{j-1} \le c_j + 1$.

  In the proof (`main.tex:365`), this arises from identifying the hook-modified opposite Schubert
  component $v'$ as satisfying $c'_j = c_j + 1$ and comparing with $a_{j-1}$ rather than
  comparing $c'_{j-1} = c_j$ with $(v_{k,n})_{j-1} = a_{j-2}$ (with $a_0 = 1$).
- **Discrepancy**: Both implications between smoothness of the torus GIT quotient `(1)` and the
  literal opposite-Schubert condition `paperUneditedOppCond` ($a_{j-1} \le c_j + 1$ whenever
  $c_j \ge c_{j-1} + 2$) fail over $\mathbb{C}$ under all standing hypotheses:
  1. **Failure of `(1) ⇒ unedited (3)`** (`Gr(3, 8)`): For $v = (1, 2, 4)$ and
     $w = w_{3,8} = (3, 6, 8)$ (with $v_{3,8} = (1, 3, 6)$), all standing hypotheses hold and the
     torus GIT quotient of $X^v_w$ over $\mathbb{C}$ is smooth, yet at $j = 3$ we have
     $c_3 = 4 \ge c_2 + 2$ while $a_2 = 6 \nleq 5 = c_3 + 1$.
     - Formal counterexamples: `Papers.arxiv_2112_08036.counterexample_unedited_cond3_fwd_complex`
       (`MainTheorem.lean`) and `Papers.arxiv_2112_08036.counterexample_paperUneditedOppCond_k3_n8`
       (`Combinatorics.lean`).
  2. **Failure of `unedited (3) ⇒ (1)`** (`Gr(7, 10)`): For $v = (1, 2, 3, 4, 5, 6, 8)$ and
     $w = w_{7,10} = (2, 3, 5, 6, 8, 9, 10)$ (with $v_{7,10} = (1, 2, 3, 5, 6, 8, 9)$), all standing
     hypotheses and both inequalities of the unedited condition `(3)` hold (at $j = 7$,
     $a_6 = 9 \le 9 = c_7 + 1$), yet the singular component $X^{(1,2,3,4,5,8,9)}_{w_{7,10}}$ admits
     semistable points and the torus GIT quotient over $\mathbb{C}$ is not smooth.
     - Formal counterexamples: `Papers.arxiv_2112_08036.counterexample_unedited_cond3_bwd_complex`
       (`MainTheorem.lean`) and
       `Papers.arxiv_2112_08036.counterexample_paperUneditedOppCond_k7_n10` (`Combinatorics.lean`).
- **Sharp repair**: Under the opposite-Schubert hook removal at a gap $c_j \ge c_{j-1} + 2$
  ($2 \le j \le k$), $v' \le v_{k,n}$ holds if and only if $c_j \le (v_{k,n})_{j-1}$. Thus the
  exact condition equivalent to `(1)` and `(2)` is `oppSchubertSmoothCombCond`:
  $$\text{whenever } c_j \ge c_{j-1} + 2 \text{ ($2 \le j \le k$), we have } (v_{k,n})_{j-1} + 1 \le c_j$$
  (i.e., $a_{j-2} + 1 \le c_j$, with $a_0 = 1$). Proved in
  `Papers.arxiv_2112_08036.smooth_richardsonTorusQuotient_tfae` and
  `Papers.arxiv_2112_08036.smooth_richardsonTorusQuotient_tfae_complex` (`MainTheorem.lean`).

### 2. Conjunction vs. Disjunction in Condition `(2)` and Singular-Locus Typo in Theorems 1.1 & 5.3 (`main.tex:117,120`, `main.tex:351,354`)

- **Source statement**: Theorems 1.1 (`main.tex:117,120`) and 5.3 (`main.tex:351,354`) refer to
  components $X^{v_1}_{w_1}, \dots, X^{v_r}_{w_r}$ "in the singular locus of $X(w)$" (meaning
  $X^v_w$) and state condition `(2)` as the conjunction:
  > We have $w_i \ngeqslant w_{k,n}$ **and** $v_i \nleqslant v_{k,n}$ for all $i$.
- **Discrepancy**: Every component of $(X^v_w)_{\mathrm{sing}}$ has the form either $X^v_{w'}$
  (where $v_i = v \le v_{k,n}$ automatically holds!) or $X^{v'}_w$ (where $w_i = w \ge w_{k,n}$
  automatically holds!). Consequently, the literal conjunction fails on every smooth Richardson
  quotient whose underlying Richardson variety has a nonempty singular locus—including Example 6.1,
  the minimal semistable Richardson variety $X^{(1,3,5,7)}_{(3,5,7,9)}$ in $\mathrm{Gr}_{4,9}$,
  whose nonempty singular component $X^{(1,3,5,7)}_{(3,4,5,9)}$ satisfies $v_i = v_{4,9} \le v_{4,9}$.
  - Formal counterexample:
    `Papers.arxiv_2112_08036.counterexample_unedited_cond2_conjunction_complex`
    (`MainTheorem.lean`).
- **Sharp repair**: A component $X^{v_i}_{w_i}$ avoids semistable points if and only if
  $\neg (v_i \le v_{k,n} \wedge w_{k,n} \le w_i)$, i.e., $w_i \ngeqslant w_{k,n}$ **or**
  $v_i \nleqslant v_{k,n}$ (equivalently, $w_{k,n} \nleq w'$ for every $w' \in \mathrm{Sing}(w)$
  and $v' \nleq v_{k,n}$ for every $v' \in \mathrm{Sing}^{\mathrm{opp}}(v)$). Proved in
  `Papers.arxiv_2112_08036.smooth_richardsonTorusQuotient_tfae` (`MainTheorem.lean`).

### 3. Longest-Element Dual Index Formula in Section 3 (`main.tex:166`)

- **Source statement**: `main.tex:166` writes $v'_i = n + 1 - v_{k-i}$ for $1 \le i \le k$.
- **Discrepancy**: At $i = k$ this evaluates to $v_0$, which is out of range for 1-indexed
  $v = (v_1, \dots, v_k)$.
- **Repair**: The standard longest-element dual index is $v'_i = n + 1 - v_{k + 1 - i}$
  (0-indexed: `(idxFin v j.rev).rev`), implemented in `Papers.arxiv_2112_08036.dualIdx`
  (`Combinatorics.lean`) and verified via the scheme isomorphism `oppSchubertProjIsoSchubert`
  (`RichardsonIdeals.lean`).

### 4. Index Typos in the $\mathrm{Gr}_{4,9}$ Examples (`main.tex:162`, `main.tex:402`, `main.tex:405`)

1. **Example 3.2 (`main.tex:162`)**: Lists $X((3, 4, 5, 7))$ as the second singular component of
   $X((3, 5, 7, 9))$ in $\mathrm{Gr}_{4,9}$, although its Young diagram $(5, 2, 2, 2)$ on the next
   line (`main.tex:163`) and Example 3.5 (`main.tex:213`) both correspond to $(3, 4, 5, 9)$.
   - Formally verified in `Papers.arxiv_2112_08036.example_3_2_schubertSingSet`
     (`MainTheorem.lean`), proving `schubertSingSet (3,5,7,9) = {(2,3,7,9), (3,4,5,9), (3,5,6,7)}`
     and `(3,4,5,7) ∉ schubertSingSet (3,5,7,9)`.
2. **Example 6.2 (`main.tex:402`)**: Lists $X^{(1, 3, 7, 9)}_{(3, 5, 7, 9)}$ in the singular locus
   of $X^{(1, 3, 4, 6)}_{(3, 5, 7, 9)}$ and concludes with $X^{(1, 3, 5, 7)}_{(3, 5, 7, 9)}$ instead
   of $X^{(1, 3, 4, 6)}_{(3, 5, 7, 9)}$. The actual opposite-Schubert singular components of
   $X^{(1, 3, 4, 6)}$ are $X^{(1, 3, 6, 7)}$ and $X^{(3, 4, 5, 6)}$ (and the torus quotient of
   $X^{(1, 3, 4, 6)}_{(3, 5, 7, 9)}$ is indeed smooth).
   - Formally verified in `Papers.arxiv_2112_08036.example_6_2_smooth_complex`
     (`MainTheorem.lean`), proving `oppSchubertSingSet (1,3,4,6) = {(1,3,6,7), (3,4,5,6)}`,
     `(1,3,7,9) ∉ oppSchubertSingSet (1,3,4,6)`, and smoothness over $\mathbb{C}$.
3. **Example 6.3 (`main.tex:405`)**: Begins with $X^{(1, 2, 3, 5)}_{(3, 5, 7, 9)}$ (whose torus
   quotient is indeed non-smooth, via the semistable singular component
   $X^{(1, 2, 5, 6)}_{(3, 5, 7, 9)}$), but the concluding sentence writes
   "$T \mathbin{/\mkern-6mu/} (X^{(1, 2, 4, 6)}_{(3, 5, 7, 9)})^{ss}_T(\mathcal{L})$ is not smooth."
   In fact, $X^{(1, 2, 4, 6)}_{(3, 5, 7, 9)}$ satisfies both repaired combinatorial conditions and
   has a **smooth** torus GIT quotient over $\mathbb{C}$.
   - Formally verified in `Papers.arxiv_2112_08036.example_6_3_nonSmooth_complex` (non-smoothness
     of $X^{(1, 2, 3, 5)}_{(3, 5, 7, 9)}$) and
     `Papers.arxiv_2112_08036.counterexample_example_6_3_typo_complex` (smoothness of
     $X^{(1, 2, 4, 6)}_{(3, 5, 7, 9)}$ over $\mathbb{C}$) in `MainTheorem.lean`.
