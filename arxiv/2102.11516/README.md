# Formalization of `arXiv:2102.11516`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ralf Fröberg, *Hilbert series of generic ideals in products of projective
spaces* (`arXiv:2102.11516`), proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *Hilbert series of generic ideals in products of projective spaces*
- **Author(s)**: Ralf Fröberg
- **Copyright**: Copyright © 2021 Ralf Fröberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.11516 (`arXiv:2102.11516v1`); DOI: https://doi.org/10.1080/10586458.2021.1925999; Experimental Mathematics (Rank #216)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, verified cases, counterexamples, and open-question formulations
in `main.tex` are formalized unconditionally under standard Lean
axioms across all infinite fields `k` of arbitrary characteristic (with universal algebraic lemmas
holding over every field `k`).

- **Conjecture 1** (Fröberg's 1985 singly-graded conjecture) and **Conjecture 6** (Fröberg's
  $\mathbb{P}^1 \times \mathbb{P}^1$ conjecture) remain open problems in general; they are
  formalized as explicit `Prop` predicates (`GradedAlgebra.FrobergConjecture` and
  `Papers.arxiv_2102_11516.P1P1FrobergConjecture`), with all proved special cases and conditional
  implications verified without axioms.
- **Open Questions 1–3** are stated formally together with their boundary equivalences, the
  $\mathbb{P}^2 \times \mathbb{P}^2$ counterexample, and the $r \le 2$ positive regime for
  Question 3.
- Two mathematical discrepancies in the source preprint — the non-monotone deduction of Theorem 5
  from Lemmas 3 and 4, and the $r = 3$ failure of the naive Fröberg formula for $(1, 1, 1)$-forms
  on $(\mathbb{P}^1)^3$ — are documented with machine-checked counterexamples and sharp repairs
  below under `## Formalization Notes`.

## Formalization Notes

The following two discrepancies in `main.tex` (`arXiv:2102.11516`)
were identified during formalization; each is accompanied by a machine-checked counterexample
under all standing assumptions of the paper and a sharp repaired theorem proved under standard
Lean axioms.

### 1. Deduction of Theorem 5 from Lemmas 3 and 4 (`main.tex:127-131`, `arXiv:2102.11516`)

- **Source statement**: After proving Lemma 3 (`(R / (f))(u, v) ≥ [(1 - u^i v^j) R(u, v)]_+`) and
  Lemma 4 (`[(1 - u^i v^j) [P]_+]_+ = [(1 - u^i v^j) P]_+`), the paper states: *"These two lemmas
  give the following. Theorem 5: Let $I = (f_1, \ldots, f_r) \subset k[x_0, x_1, y_0, y_1] = S$,
  $\deg f_i = (d_i, e_i)$. Then $S/I(u, v) \ge [\prod_{i=1}^r (1 - u^{d_i} v^{e_i}) / ((1 - u)^2
  (1 - v)^2)]_+$."*
- **Discrepancy**: The inductive deduction from Lemmas 3 and 4 does not hold termwise, because the
  operator $P \mapsto [(1 - u^i v^j) P]_+$ is not monotone with respect to the termwise partial
  order $\le_{\mathrm{term}}$ on formal power series (even among positive-prefix series satisfying
  $[Q]_+ = Q$). Knowing $R(u, v) \ge_{\mathrm{term}} Q(u, v)$ does not imply
  $[(1 - u^i v^j) R(u, v)]_+ \ge_{\mathrm{term}} [(1 - u^i v^j) Q(u, v)]_+$.
- **Machine-checked counterexamples** (`Papers/arxiv_2102_11516/MainTheorems.lean`):
  - `Papers.arxiv_2102_11516.erratum_theorem_five_powerSeries_counterexample`: for
    $Q(u, v) = 1 + 2u + 4u^2$ and $P(u, v) = 1 + 4u + 4u^2$, we have $[Q]_+ = Q \le_{\mathrm{term}} P$,
    yet the $(2, 0)$-coefficient of $[(1 - u) Q]_+$ is $2$, whereas that of $[(1 - u) P]_+$ is $0$.
  - `Papers.arxiv_2102_11516.erratum_theorem_five_bigraded_counterexample`: directly on the
    bigraded coordinate ring $S = k[x_0, x_1, y_0, y_1]$ over any field $k$ with $f = x_0 y_0 \in S_{1,1}$
    and $Q(a, b) = 2$ at $(1, 1)$ and $(a + 1)(b + 1)$ elsewhere, we have
    $[Q]_+ = Q \le_{\mathrm{term}} H_S$, yet $[(1 - uv) Q]_+$ has $(2, 2)$-coefficient $7$,
    strictly exceeding $\dim_k (S / (x_0 y_0))_{2, 2} = 5$.
- **Sharp repairs** (`Papers/arxiv_2102_11516/MainTheorems.lean`):
  - `Papers.arxiv_2102_11516.theorem_five_minDiscrepancy_repair`: Lemmas 3 and 4 unconditionally
    yield the minimal-discrepancy inequality $\preceq_{\min}$ for every field $k$ and every tuple
    $f$ — at any minimal bidegree $(a, b)$ where $H_{S/I}$ and the Fröberg series disagree, the
    Fröberg coefficient is strictly smaller.
  - `Papers.arxiv_2102_11516.theorem_five_of_generic_eq` and
    `Papers.arxiv_2102_11516.theorem_five_of_conjecture_six`: whenever the generic Hilbert series
    equals the Fröberg series (in particular, under Conjecture 6, and unconditionally in all proved
    cases 1–5), Theorem 2 yields the full termwise lower bound
    $H_{S/I} \ge_{\mathrm{term}} [\prod_{i=1}^r (1 - u^{d_i} v^{e_i}) / ((1 - u)^2 (1 - v)^2)]_+$.
    The single-example criterion (`Papers.arxiv_2102_11516.single_witness_criterion`) remains
    unconditionally valid via `theorem_five_minDiscrepancy_repair`.

### 2. Three `(1, 1, 1)`-forms on $\mathbb{P}^1 \times \mathbb{P}^1 \times \mathbb{P}^1$ (`main.tex:163-164`, `arXiv:2102.11516`)

- **Source statement**: *"We also checked that the corresponing conjecture is true for
  $\deg f_i = (1, 1, 1)$ for all $i$, any $r$, in $\mathbb{P}^1 \times \mathbb{P}^1 \times
  \mathbb{P}^1$."*
- **Discrepancy**: For $r = 3$, the corresponding Fröberg formula fails over every infinite field
  $k$. Writing each $(1, 1, 1)$-form in $S = k[x_0, x_1, y_0, y_1, z_0, z_1]$ as
  $f_\ell = x_0 A_\ell + x_1 B_\ell$ with $A_\ell, B_\ell \in S_{0, 1, 1}$ ($\ell = 0, 1, 2$), the
  $2 \times 2$ minors $A_i B_j - A_j B_i \in S_{0, 2, 2}$ (or an explicit fallback when all minors
  vanish) produce a nonzero syzygy $(g_0, g_1, g_2) \in (S_{0, 2, 2})^3$ with
  $\sum_{\ell=0}^2 g_\ell f_\ell = 0$. Consequently, the multiplication map
  $(S_{0, 2, 2})^3 \to S_{1, 3, 3}$ (from dimension $3 \cdot 9 = 27$ to dimension $2 \cdot 4 \cdot 4
  = 32$) has kernel of dimension at least $1$, forcing $\dim_k (S / (f_0, f_1, f_2))_{1, 3, 3} \ge 6$
  for every triple of $(1, 1, 1)$-forms. By contrast, the naive Fröberg series on $(\mathbb{P}^1)^3$
  for $(1, 1, 1)^3$ has $(1, 3, 3)$-coefficient $5$.
- **Machine-checked counterexample** (`Papers/arxiv_2102_11516/P1Cube.lean`):
  - `Papers.arxiv_2102_11516.coeff_p1CubeFrobergSeries_three_one_three_three`: the naive Fröberg
    series for $(1, 1, 1)^3$ on $(\mathbb{P}^1)^3$ has $(1, 3, 3)$-coefficient $5$.
  - `Papers.arxiv_2102_11516.erratum_p1Cube_three_one_one_one_forall_tuples`: over any field $k$
    and for every triple $f$ of $(1, 1, 1)$-forms, $\dim_k (S / I(f))_{1, 3, 3} \ge 6$.
  - `Papers.arxiv_2102_11516.erratum_p1Cube_three_one_one_one`: over any infinite field $k$, the
    generic Hilbert series for $(1, 1, 1)^3$ on $(\mathbb{P}^1)^3$ has $(1, 3, 3)$-coefficient at
    least $6$ and is not equal to the naive Fröberg series.
- **Sharp repair** (`Papers/arxiv_2102_11516/P1Cube.lean`):
  - `Papers.arxiv_2102_11516.p1Cube_one_one_one_ne_three`: for every $r \ne 3$ and every infinite
    field $k$, the generic ideal generated by $r$ forms of tridegree $(1, 1, 1)$ in
    $k[x_0, x_1, y_0, y_1, z_0, z_1]$ attains the exact naive Fröberg Hilbert series.

## Module Map

| File | Mathematical content |
| :--- | :--- |
| [`Papers/arxiv_2102_11516.lean`](Papers/arxiv_2102_11516/) | Top-level umbrella re-exporting all submodules. |
| [`Defs.lean`](Papers/arxiv_2102_11516/Defs.lean) | Multidegree constructors (`bideg`, `trideg`, `diagMultideg`), canonical coordinate-ring weights on $\mathbb{P}^1 \times \mathbb{P}^1$, $(\mathbb{P}^1)^m$, $\mathbb{P}^2 \times \mathbb{P}^2$, and $\prod \mathbb{P}^{n_i}$, `P1P1FrobergConjecture`, open-question types, permutation invariance, and integer/polynomial left-inverse rank certificates. |
| [`MatrixCert.lean`](Papers/arxiv_2102_11516/MatrixCert.lean) | Sparse integer left-inverse rank certificate engine for $\mathbb{P}^1 \times \mathbb{P}^1$. |
| [`CubeCert.lean`](Papers/arxiv_2102_11516/CubeCert.lean) | Sparse integer and univariate-polynomial (`PolyZ`) left-inverse certificate engines for $(\mathbb{P}^1)^3$. |
| [`MainTheorems.lean`](Papers/arxiv_2102_11516/MainTheorems.lean) | Section 1 background (`singlyGradedPosPrefix_coeff`, `conjecture_one_def`, `conjecture_one_of_le`), Theorem 2 (`theorem_two_finite`, `theorem_two_open_nonempty_min`), Lemmas 3–4 (`lemma_three_rank_ineq`, `lemma_three_vanishing_persist`, `lemma_three`, `lemma_four`), Theorem 5 counterexamples and repairs (`erratum_theorem_five_powerSeries_counterexample`, `erratum_theorem_five_bigraded_counterexample`, `theorem_five_minDiscrepancy_repair`, `theorem_five_of_generic_eq`, `theorem_five_of_conjecture_six`), `single_witness_criterion`, `conjecture_six_def`, and Question 3 (`question_three_powerLinearFormTuple_le_two`, `conjecture_six_of_le_two`). |
| [`CasesOneOneOneTwo.lean`](Papers/arxiv_2102_11516/CasesOneOneOneTwo.lean) | Cases 1–4 on $\mathbb{P}^1 \times \mathbb{P}^1$: complete intersections (`case_one_ci_le_two`, `case_one_ci_pure_le_four`, `case_one_ci_three_mixed`), non-CI obstructions for $r \ge 3$ (`not_isWeaklyRegular_of_all_left_pos`, `not_isWeaklyRegular_of_all_right_pos`), Case 2 (`case_two_one_one`), Case 3 (`case_three_one_one_one_two`, `case_three_mixed`), and Case 4 (`case_four_one_two`). |
| [`CaseTwoTwo.lean`](Papers/arxiv_2102_11516/CaseTwoTwo.lean) | Case 5 on $\mathbb{P}^1 \times \mathbb{P}^1$: `case_five_two_two` for $(2, 2)^r$ and every $r \in \mathbb{N}$ over any infinite field $k$. |
| [`P1Cube.lean`](Papers/arxiv_2102_11516/P1Cube.lean) | $(1, 1, 1)^r$ on $(\mathbb{P}^1)^3$: `erratum_p1Cube_three_one_one_one_forall_tuples` and `erratum_p1Cube_three_one_one_one` (disproof at $r = 3$, tridegree $(1, 3, 3)$), and `p1Cube_one_one_one_ne_three` (sharp repair for every $r \ne 3$). |
| [`HigherProducts.lean`](Papers/arxiv_2102_11516/HigherProducts.lean) | Four generic $(1, 1)$-forms on $\mathbb{P}^2 \times \mathbb{P}^2$: `p2p2_four_one_one_generic_diag` ($\dim_k R_{d,d} = 6$ for all $d \ge 2$) and `p2p2_four_one_one_generic_ne_froberg` via the Cohen–Macaulay Segre subalgebra, plus Open Questions 1 and 2 (`question_one_def`, `question_two_def`, `p1PowFrobergFormula_two_iff`, `prodProj_p2p2_four_one_one_generic_diag`, `prodProj_p2p2_four_one_one_generic_ne_froberg`). |

## Reusable Library Modules

General multigraded commutative algebra infrastructure developed alongside this formalization lives
in `PaperLib/RingTheory/GradedAlgebra/`:

- `PaperLib.RingTheory.GradedAlgebra.PositivePrefixSeries`
- `PaperLib.RingTheory.GradedAlgebra.MultigradedHilbertSeries`
- `PaperLib.RingTheory.GradedAlgebra.GenericGroebnerSpecialization`
- `PaperLib.RingTheory.GradedAlgebra.GenericHilbertSeries`

## Verification

Build and check under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_11516'
```
