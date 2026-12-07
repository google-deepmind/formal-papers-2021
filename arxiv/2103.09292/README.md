# Second Order Transfer Equations; and Generalizations to Arbitrary Orders (`arXiv:2103.09292v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of James David Nixon's preprint *Second Order
Transfer Equations; and Generalizations to Arbitrary Orders* (`arXiv:2103.09292v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem
axioms and zero conditional conjecture hypotheses.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing James
David Nixon's preprint *Second Order Transfer Equations; and Generalizations to Arbitrary Orders*
(`arXiv:2103.09292v1`, `main.tex`), together with the corresponding
compiling counterexamples and amended theorems in `namespace Papers.arxiv_2103_09292` (all
proved under standard Lean axioms).

### 1. Locally Uniform vs. Global Uniform Convergence in Theorem 1.1 (``)

- **Source location**: Section 1, Theorem 1.1 (``, `main.tex` lines 84–98),
  and final step of Section 2 (`main.tex` lines 201–205).
- **Source statement**: For domains $\mathcal{S}, \mathcal{G} \subseteq \mathbb{C}$, $A \in
  \mathcal{G}$, and holomorphic maps $H_j : \mathcal{S} \times \mathcal{G} \to \mathcal{G}$
  satisfying $\sum_{j=1}^\infty \|H_j(s, z) - A\|_{z \in \mathcal{N}, s \in \mathcal{S}} < \infty$
  for every compact $\mathcal{N} \subset \mathcal{G}$, the finite compositions
  $\Omega_{j=1}^n H_j(s, z) \bullet z$ converge uniformly for $s \in \mathcal{S}$ and
  $z \in \mathcal{N}$ as $n \to \infty$ to a holomorphic function $H(s)$.
- **Note**: When $\mathcal{G}$ is a proper open subset of $\mathbb{C}$, an
  early factor $H_2(s, z)$ can map $\mathcal{S} \times \{A\}$ arbitrarily close to $\partial
  \mathcal{G}$ as $s$ varies across $\mathcal{S}$, where $H_1(s, \cdot)$ need not be uniformly
  continuous even though each $H_j$ is bounded on $\mathcal{S} \times \mathcal{K}$ for every
  compact $\mathcal{K} \subset \mathcal{G}$. Specifically, on the open connected domains
  $\mathcal{S} = B(1, 1)$ and $\mathcal{G} = \mathbb{C} \setminus \{0\}$ with $A = 1 \in
  \mathcal{G}$, the sequence $H_1(s, z) = \exp(1 / z)$, $H_2(s, z) = s \exp(z - 1)$, and
  $H_j(s, z) = \exp(2^{-j} z)$ ($j \ge 3$) satisfies every hypothesis of Theorem 1.1, yet for
  $\mathcal{N} = \{1\}$ and $x \in (0, 1) \subset \mathcal{S}$ one has
  $\Omega_{j=1}^{m+2} H_j(x, 1) = \exp(\exp(1 - a_m) / x)$ with $a_m$ strictly increasing to
  $a_\infty$, so $|\Omega_{j=1}^{m+2} H_j(x, 1) - H(x)| \to \infty$ as $x \to 0^+$ and uniform
  convergence on $\mathcal{S} \times \{1\}$ fails.
- **Counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2103_09292.erratum_thmA_uniform_false_puncturedPlane` in
    `Errata.lean`.
  - Repairs in `InfiniteComposition.lean`: unconditional locally uniform convergence on
    $\mathcal{S} \times \mathcal{G}$ (`thmA_locallyUniform`, `thmA_locallyUniform_sSup`), and
    global uniform convergence on $\mathcal{S} \times \mathcal{N}$ when $\mathcal{G} = \mathbb{C}$
    (`thmA_uniform_univ`), under compact-image stability (`thmA_uniform_of_mapsTo_compact`), or
    under uniform tail smallness from $j = 1$ (`thmA_uniform_of_small`).

### 2. Membership $A \in \mathcal{G}$ in the Main Transfer Existence Theorem

- **Source location**: Section 4, Theorem 4.1 (*Existence Of Solutions For $k$'th Order
  Transfer Equations*, `main.tex` lines 349–361).
- **Source statement**: Theorem 4.1 states the decay series condition $\sum_{j=1}^\infty
  \|F(s - j, z_1, \dots, z_k) - A\|_{\mathcal{K}, \mathcal{N}^k} < \infty$ "for some $A \in
  \mathbb{C}$" (whereas Theorem 1.1 assumed $A \in \mathcal{G}$) and concludes the existence of a
  holomorphic solution $y : \mathcal{S} \to \mathcal{G}$.
- **Note**: If $A \in \mathbb{C} \setminus \mathcal{G}$ lies on $\partial
  \mathcal{G}$, no solution taking values in $\mathcal{G}$ need exist. On the horizontal strip
  $\mathcal{S} = \{s \in \mathbb{C} : |\mathrm{Im}(s)| < 1\}$ and punctured open unit disk
  $\mathcal{G} = \{z \in \mathbb{C} : 0 < |z| < 1\}$, the holomorphic kernel
  $F(s, z_1, \dots, z_k) = z_1 / (1 + e^{-s})$ ($k \ge 1$) maps $\mathcal{S} \times \mathcal{G}^k$
  into $\mathcal{G}$ and satisfies the compact-subset summability condition with $A = 0 \in
  \mathbb{C} \setminus \mathcal{G}$, yet any map $y : \mathcal{S} \to \mathcal{G}$ satisfying
  $y(s + k) = F(s, y(s), \dots, y(s + k - 1))$ obeys $|y(-n k)| \ge 2^n |y(0)|$ for all $n \in
  \mathbb{N}$, contradicting $|y(0)| > 0$ and $|y(-n k)| < 1$.
- **Counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2103_09292.erratum_mainTheorem_requires_A_mem_G` in
    `Errata.lean`.
  - Repairs in `TransferEquationCore.lean` and `TransferIteration.lean`: adding the hypothesis
    `hA : A ∈ G` yields `exists_holomorphic_transfer_solution`,
    `exists_holomorphic_transfer_solution_sSup`, `exists_holomorphic_secondOrder_transfer_solution`,
    and `exists_transfer_via_infiniteComposition`.

### 3. Unexcluded Poles $s = \pm i$ ($m = 0$) in the Rational Transfer Example

- **Source location**: Unnumbered section `Some Examples`, second example (`main.tex`
  lines 381–389).
- **Source statement**: For $F(s, z_1, \dots, z_k) = (z_1 + z_2^2 + \dots + z_k^k) / (1 + s^2)$,
  the text writes the domain of the constructed solution as
  $\mathbb{C} \setminus \{m \pm i : m \in \mathbb{N},\, m \ge 1\}$ with
  $y(s + k) = (y(s) + y(s + 1)^2 + \dots + y(s + k - 1)^k) / (1 + s^2)$.
- **Note**: Restricting to $m \ge 1$ leaves the $m = 0$ points $s = \pm i$
  inside the stated domain, where $1 + s^2 = 0$ and the kernel $F(s, z)$ has poles (so $F$ is not
  holomorphic on $(\mathbb{C} \setminus \{m \pm i : m \ge 1\}) \times \mathbb{C}^k$ for any
  $k \ge 1$). Moreover, Theorem 4.1 applies on horizontal strips avoiding $\pm i$ — namely the
  three maximal horizontal strips $\{|\mathrm{Im}(s)| < 1\}$, $\{\mathrm{Im}(s) > 1\}$, and
  $\{\mathrm{Im}(s) < -1\}$ — on each of which left-bounded uniqueness forces the constructed
  solution to vanish identically, extending holomorphically to
  $D_0 = \mathbb{C} \setminus \{m \pm i : m \in \mathbb{N}\}$ (including $m = 0$) where
  $1 + s^2 \ne 0$ everywhere.
- **Counterexample & amended theorems**:
  - Counterexamples: `Papers.arxiv_2103_09292.erratum_example2_pole_in_domain` and
    `Papers.arxiv_2103_09292.erratum_example2F_not_differentiableOn` in `Errata.lean`.
  - Repairs in `Examples.lean`: `exists_example2_strip_solutions`,
    `example2_eq_zero_of_leftBounded`, and `exists_example2_punctured_solution`.

### 4. Sign in the Gaussian Asymptotic of the Third Example

- **Source location**: Unnumbered section `Some Examples`, third example (`main.tex`
  lines 394–403).
- **Source statement**: For $F(s, z_1, \dots, z_k) = \exp(z_1 z_2 \cdots z_k - s^2)$, line 403
  states that $y$ is asymptotic to $e^{(s - k)^2}$ as $\mathrm{Re}(s) \to \pm \infty$ and belongs
  to the Schwartz space.
- **Note**: Because $y(s) = \exp(y(s - k)\cdots y(s - 1) - (s - k)^2)$ and
  $y \to 0$, the leading Gaussian factor has a negative exponent $e^{-(s - k)^2}$ rather than
  $e^{+(s - k)^2}$ (which diverges as $x \to \pm \infty$ and is incompatible with Schwartz decay).
  Along $\mathbb{R}$, $y(x) / e^{(x - k)^2} \to 0 \ne 1$ as $x \to \pm \infty$.
- **Counterexample & amended theorems**:
  - Disproof of positive-exponent asymptotic:
    `Papers.arxiv_2103_09292.example3_not_pos_exp_asymptotic` in `Example3Asymptotics.lean`.
  - Repairs in `Examples.lean`, `Example3Asymptotics.lean`, and `Example3Schwartz.lean`:
    `example3_left_asymptotic` ($\mathrm{Re}(s) \to -\infty$ on every horizontal strip for
    $k \ge 1$), `example3_twoSided_asymptotic` ($x \to \pm \infty$ on $\mathbb{R}$ for $k \ge 1$),
    `example3_strip_twoSided_asymptotic` ($\mathrm{Re}(s) \to \pm \infty$ on an open horizontal
    strip around $\mathbb{R}$ for $k \ge 1$), and `example3_schwartz` /
    `exists_example3_schwartz_solution` ($y|_{\mathbb{R}} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$).

## Source & Attribution

- **Title**: *Second Order Transfer Equations; and Generalizations to Arbitrary Orders*
- **Author(s)**: James David Nixon
- **Copyright**: Copyright © 2021 James David Nixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09292 (`arXiv:2103.09292v1`, `arXiv:2103.09292`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, constructions, intermediate contraction estimates, theorems,
and examples from `arXiv:2103.09292v1` (`main.tex`) are formalized
inside `namespace Papers.arxiv_2103_09292` under standard Lean axioms, subject to four statement
discrepancies documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`:

1. **Infinite compositions of holomorphic functions (`InfiniteComposition.lean`)**:
   Section 1's right-nested finite composition operator `compLen` ($\Omega_{j=n}^m H_j(s, z)
   \bullet z$) and Section 2's convergence theorem (``). Because global uniform
   convergence over all $s \in \mathcal{S}$ can fail when $\mathcal{G} \subsetneq \mathbb{C}$ has
   a finite boundary point (certified by `erratum_thmA_uniform_false_puncturedPlane`), we prove
   both unconditional locally uniform convergence on $\mathcal{S} \times \mathcal{G}$
   (`thmA_locallyUniform`, `thmA_locallyUniform_sSup`) and global uniform convergence on
   $\mathcal{S} \times \mathcal{N}$ when $\mathcal{G} = \mathbb{C}$ (`thmA_uniform_univ`), under
   compact-image preservation (`thmA_uniform_of_mapsTo_compact`), or under uniform tail smallness
   from $j = 1$ (`thmA_uniform_of_small`).
2. **Arbitrary-order and second-order holomorphic transfer equations
   (`TransferEquationCore.lean`)**:
   Unit shift operator `shiftOp` ($\mathcal{T} y(s) = y(s + 1)$), horizontal strips
   `IsHorizontalStrip`, Cauchy coordinate-Lipschitz estimates on polydiscs, sub-strip uniqueness
   for left-bounded solutions (`eqOn_transfer_substrip`), Picard contraction and rightward
   analytic continuation on sub-strips (`exists_holomorphic_transfer_substrip`), and gluing along
   strip exhaustions to obtain the repaired main existence theorems
   `exists_holomorphic_transfer_solution_leftBounded`, `exists_holomorphic_transfer_solution`,
   `exists_holomorphic_transfer_solution_sSup`, and
   `exists_holomorphic_secondOrder_transfer_solution` (requiring $A \in \mathcal{G}$, whose
   necessity is certified by `erratum_mainTheorem_requires_A_mem_G`).
3. **Direct infinite-composition sequence and contraction (`CompositionSequence.lean`,
   `TransferIteration.lean`)**:
   Section 3's infinite-composition initial function $y_0(s, w)$ (`iterInit`, `iterInit2`) and
   inductive sequence $y_n(s)$ (`iterStep`, `iterSeq`, `iterSeq2`) together with their holomorphy,
   leftward decay to $A$, and shifted functional equations; Section 4's coordinate-sum Cauchy
   Lipschitz inequality (`cauchy_coord_sum_lipschitz`), one-step and $N$-step recursive difference
   bounds (`iterSeq_oneStep_norm_le`, `iterSeq_nStep_norm_le`), geometric sup-norm contraction
   (`iterSeq_sup_contraction`), uniform convergence on $\mathcal{S}_J$
   (`iterSeq_tendstoUniformlyOn`), rightward extension across $\mathcal{S}$, independence of the
   auxiliary parameters $w_0 \in \mathcal{G}^{k-1}$ (`exists_transfer_via_infiniteComposition`,
   `exists_secondOrder_transfer_via_infiniteComposition`), and agreement with the sub-strip
   construction (`exists_transfer_via_infiniteComposition_eq_on`).
4. **Motivating Binet solution, concrete examples, two-sided Gaussian asymptotics, and Schwartz
   regularity (`Examples.lean`, `Example3Asymptotics.lean`, `Example3Schwartz.lean`)**:
   Section 1's Fibonacci / Binet complex solutions across logarithm branches
   (`binet_transfer_solution_branch`, `binet_transfer_solution`, `binet_transfer_solution_nat`),
   the exponential-sum example $y(s + k) = \sum_{j=0}^{k-1} e^{s + y(s + j)}$
   (`exists_example1_solution`), the rational example on the maximal horizontal strips avoiding
   $\pm i$ and on $\mathbb{C} \setminus \{m \pm i : m \in \mathbb{N}\}$
   (`exists_example2_strip_solutions`, `example2_eq_zero_of_leftBounded`,
   `exists_example2_punctured_solution`), and the Gaussian-factor example
   $y(s + k) = \exp(y(s)\cdots y(s + k - 1) - s^2)$ (`exists_example3_solution`,
   `example3_left_asymptotic`), including Schwarz-reflection real positivity (`example3_real_pos`),
   global real upper bounds (`example3_real_bounded`), repaired two-sided Gaussian asymptotics
   $y(s) \sim e^{-(s - k)^2}$ on $\mathbb{R}$ and on a horizontal strip around $\mathbb{R}$
   (`example3_twoSided_asymptotic`, `example3_strip_twoSided_asymptotic`), and membership of
   $y|_{\mathbb{R}}$ in `SchwartzMap ℝ ℂ` (`example3_schwartz`,
   `exists_example3_schwartz_solution`).
5. **Statement discrepancy counterexamples (`Errata.lean`)**:
   Compiling counterexamples on genuine nonempty preconnected open subsets of $\mathbb{C}$
   certifying the statement discrepancies recorded in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_09292.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2103_09292/InfiniteComposition.lean` | Finite inner composition `compLen` and Section 1–2 infinite composition convergence theorems |
| `Papers/arxiv_2103_09292/TransferEquationCore.lean` | Shift operator `shiftOp`, horizontal strips, sub-strip uniqueness, and repaired $k$-th / 2nd order existence theorems |
| `Papers/arxiv_2103_09292/CompositionSequence.lean` | Section 3 infinite-composition initial function `iterInit` and inductive sequence `iterSeq` |
| `Papers/arxiv_2103_09292/TransferIteration.lean` | Section 4 recursive contraction bounds, uniform convergence of `iterSeq`, and rightward continuation |
| `Papers/arxiv_2103_09292/Examples.lean` | Fibonacci / Binet solutions and Section 5 Examples 1, 2, and 3 (existence and left-strip asymptotic) |
| `Papers/arxiv_2103_09292/Example3Asymptotics.lean` | Schwarz reflection, real positivity, global real upper bound, and two-sided Gaussian asymptotics for Example 3 |
| `Papers/arxiv_2103_09292/Example3Schwartz.lean` | Iterated Cauchy derivative bounds, rapid decay of all derivatives, and `SchwartzMap ℝ ℂ` regularity for Example 3 |
| `Papers/arxiv_2103_09292/Errata.lean` | Compiling counterexamples for the statement discrepancies documented in `## Formalization Notes` |
