# A multi-linear geometric estimate (`arXiv:2112.00810v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Charlotte Aten and Alex Iosevich, *A multi-linear geometric estimate* (`arXiv:2112.00810v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All project declarations live inside `namespace Papers.arxiv_2112_00810`.

## Formalization Notes

Two propositions in Section 3 of `main.tex` (`arXiv:2112.00810v1`) require minor hypothesis refinements as stated. Neither proposition is invoked in Sections 4–6, and both counterexamples and sharp amended theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [RowSpace.lean](Papers/arxiv_2112_00810/RowSpace.lean).

### 1. Projection Surjectivity of Relation Forms (`prop:relation_form_surjection`, `main.tex:386-393`)

- **Compiled source statement**: For $\theta \subset [d]^n$, if $\theta_{\mathbb{F}}$ is $(A, B)$-non-degenerate in the $k^{\text{th}}$ coordinate and $B \supset \langle e_k \rangle$, then the $k^{\text{th}}$ coordinate projection $\pi_k : \theta \to [d]$ is surjective (`main.tex:388`). The accompanying proof (`main.tex:391-393`) picks $\alpha \in [d] \setminus \mathrm{Im}(\pi_k)$ and concludes $\langle e_k \rangle \in (\mathrm{Row}_{A, k}(\theta_{\mathbb{F}}))^\perp$ rather than $e_\alpha \in (\mathrm{Row}_{k, A}(\theta_{\mathbb{F}}))^\perp$.
- **Note**: Because $k \in [n]$ indexes the tensor coordinate while $\alpha \in [d]$ indexes the vector-space basis of $\mathbb{F}^d$, assuming only $e_k \in B$ does not place the missing-image vector $e_\alpha$ inside $B$.
- **Formal counterexample**: `Papers.arxiv_2112_00810.relationForm_surjection_counterexample` proves over every field $F$ with $d = 2$, $n = 2$, $k = 0$, $\theta = \{(0, 0)\}$, $A = \top$, and $B = F \cdot e_0$ that $\theta_F$ is $(A, B)$-non-degenerate in coordinate $0$ and $e_0 \in B$, yet $\pi_0 : \theta \to \mathrm{Fin}\,2$ omits $1$.
- **Formalized statement**: `Papers.arxiv_2112_00810.relationForm_surjective_of_isABNonDegenerateAt` replaces $e_k \in B$ by $\forall \alpha \in \mathrm{Fin}\,d,\, e_\alpha \in B$ (equivalently $B = \mathbb{F}^d$), under which $\pi_k$ is surjective.

### 2. Relation-Form Non-Degeneracy from Projection Bijectivity (`prop:relation_form_bijection`, `main.tex:399-414`)

- **Compiled source statement**: For $\theta \subset [d]^n$, if $\pi_k : \theta \to [d]$ is a bijection and $A \le (\mathbb{F}^d)^{\otimes(n-1)}$ contains $e_{i_1} \otimes \cdots \otimes e_{i_{k-1}} \otimes e_{i_{k+1}} \otimes \cdots \otimes e_{i_n}$ whenever $(i_1, \dots, i_{k-1}, \alpha, i_{k+1}, \dots, i_n) = \pi_k^{-1}(\alpha)$, then $\theta_{\mathbb{F}}$ is $(A, B)$-non-degenerate in the $k^{\text{th}}$ coordinate (`main.tex:399-406`). The proof (`main.tex:408-414`) asserts that evaluating on the complementary pure tensor yields $e_\alpha$.
- **Note**: Bijectivity of $\pi_k : \theta \to [d]$ still permits distinct tuples $\pi_k^{-1}(\alpha_1) \neq \pi_k^{-1}(\alpha_2)$ in $\theta$ to share the same complementary $(n - 1)$-tuple $(i_1, \dots, i_{k-1}, i_{k+1}, \dots, i_n)$. Evaluating $\theta_{\mathbb{F}}$ on that complementary basis tensor then yields a sum over all $\alpha'$ sharing those complementary indices rather than $e_\alpha$.
- **Formal counterexample**: `Papers.arxiv_2112_00810.relationForm_bijection_counterexample` proves over every field $F$ with $d = 2$, $n = 2$, $k = 0$, $\theta = \{(0, 0), (1, 0)\}$, $A = \top$, and $B = \top$ that $\pi_0 : \theta \to \mathrm{Fin}\,2$ is bijective and every complementary basis tensor lies in $A$, yet $\theta_F$ is $(A, B)$-degenerate in coordinate $0$ (witnessed by $y = (1, -1)$).
- **Formalized statement**: `Papers.arxiv_2112_00810.isABNonDegenerateAt_relationForm_of_bijective` adds injectivity of the complementary coordinate projection $\pi_{\neq k} : \theta \to (\mathrm{Fin}\,(n - 1) \to \mathrm{Fin}\,d)$ (`dropVec k`), under which $\mathrm{Row}_{k, A}(\theta_F) = \mathbb{F}^d$ and $\theta_F$ is $(A, B)$-non-degenerate in coordinate $k$ for every subspace $B$.

## Source & Attribution

- **Title**: *A multi-linear geometric estimate*
- **Author(s)**: Charlotte Aten, Alex Iosevich
- **Copyright**: Copyright © 2021 Charlotte Aten, Alex Iosevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00810 (`arXiv:2112.00810v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv-2112.00810.lean](Papers/arxiv_2112_00810/) — root export importing all six modules below.
- [Defs.lean](Papers/arxiv_2112_00810/Defs.lean) — Section 1 definitions (`Form`, `boxtimesSet`, `boxtimesFinset`, `insertVec`, `insertSlot`, `evalMap`, `evalForm`, `levelSet`, `levelCount`, `IsABNonDegenerateAt`, `IsABNonDegenerate`, `IsNonDegenerateAt`, `IsNonDegenerate`, `HasProjectiveIndex`, `ternaryDotForm`), the strict inclusion $W^{\boxtimes n} \subsetneq W^{\otimes n}$, projective-index remarks, and the ternary dot product example (`example:ternary_dot_product`).
- [TensorCounting.lean](Papers/arxiv_2112_00810/TensorCounting.lean) — pure-tensor vanishing and unit-scaling uniqueness over arbitrary fields (`tprod_eq_zero_iff`, `tprod_eq_tprod_iff_of_ne_zero`), convexity lemma (`convex_pow_two_point_ineq`), and the counting lower bound $|E^{\boxtimes(n-1)}| \ge |E|^{n-1}/q^{n-2}$ (`card_boxtimesFinset_ge`).
- [MainTheorem.lean](Papers/arxiv_2112_00810/MainTheorem.lean) — Section 2 proof and Theorem 1 (`thm:generalized_result`): coordinate symmetry reduction (`swapLastForm`), additive-character expansion via `AddChar.FiniteField.stdAddChar`, Cauchy–Schwarz and $U + V = C + D$ error bounds, and both `generalized_result` (arbitrary finite-dimensional vector spaces) and `thm_generalized_result` ($F^d$).
- [RowSpace.lean](Papers/arxiv_2112_00810/RowSpace.lean) — Section 3 generalized $(k, A)$-row spaces (`rowSpace`), coordinate $k$-rows (`kRow`), 4-way TFAE characterization of $(A, B)$-non-degeneracy (`isABNonDegenerateAt_tfae`) and its two corollaries, relation forms (`relationForm`), converse failure on $[d]^n$, and counterexamples plus adjusted formulations for `prop:relation_form_surjection` and `prop:relation_form_bijection`.
- [Applicability.lean](Papers/arxiv_2112_00810/Applicability.lean) — Section 4 applicability dichotomy (`applicability_dichotomy`: $\ell = 1$, $n = 2$, or $n = 3 \wedge \ell = 2$), the index-2 subgroup non-applicability example (`subgroupSquareSet`), planar ternary lower bounds (`planar_ternary_alpha_gt`, `planar_ternary_card_gt`), and Section 5 sharpness (`sharpRelation`, `powerSubgroup`, concrete non-covering witnesses over $\mathbb{F}_5$ and $\mathbb{F}_{13}$).
- [Omphalos.lean](Papers/arxiv_2112_00810/Omphalos.lean) — Section 6 $(q, k, \ell)$-omphaloi (`IsOmphalos`), cardinality and projective-index lemmas, `omphalos_bound` (`prop:omphalos_bound`), multiplicative-coset omphalos constructions (`cosetSet`, `cosetOmphalosSet`, `coset_omphalos_bound`), the concrete $q = 160001, s = 20, r = 16$ covering result for $A^3 + A^6$ (`exists_cosetReps_160001`, `coset_example_160001`), and the Section 7 threshold comparison (`minCoveringCosetReps_le_minPolyCosetReps`).

## Formalization Context

All compiled definitions, intermediate lemmas, propositions, theorems, corollaries, and concrete examples in Sections 1–6, together with the inequality $g(q, s) \le f(q, s)$ in Section 7, are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 7's open problems are informal questions and carry no additional theorem statements.

- **Statement discrepancies (see [Formalization Notes](#formalization-notes))**: Both `prop:relation_form_surjection` (`main.tex:386-393`) and `prop:relation_form_bijection` (`main.tex:399-414`) admit counterexamples as literally stated in Section 3 (proved under standard Lean axioms in `RowSpace.lean`); neither is used downstream in Sections 4–6, and sharp amended versions are formalized alongside the counterexamples.
- **Minor typographical adjustments**:
  - Slot-$k$ insertion in `main.tex:153` omits $x_k$ and inserts into an $(n-1)$-tuple (`insertVec` / `insertSlot`).
  - `main.tex:228` writes $\varpi(x)$ for $\varpi(z, w)$, and `main.tex:273` omits $\sum_{b \in \mathbb{F}_q^*}$ before $\chi(tb(1 - a)) = -1$.
  - `main.tex:336` writes an $n$-fold tensor instead of an $(n-1)$-fold tensor in $A^*$, and `main.tex:411` passes $\pi_k^{-1}(\alpha)$ in place of the complementary $(n-1)$-fold tensor.
  - `IsOmphalos` (`main.tex:490-496`) implicitly requires $H$ to be nonempty ($k \ge 1$) so that $\ell$ is constrained by $q - 1$.
  - `prop:omphalos_bound` (`main.tex:506`) prints $\varpi(E^2)$ for ternary $\varpi(E^3)$, and `ex:coset` (`main.tex:529`) prints $\Gamma$ for $E$.
