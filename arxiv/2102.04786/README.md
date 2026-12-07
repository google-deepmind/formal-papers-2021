# Formalization of *Prime and semiprime submodules of $R^n$ and a related Nullstellensatz for $M_n(R)$* (`arXiv:2102.04786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Target source: Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a related
Nullstellensatz for $M_n(R)$*, `arXiv:2102.04786v1` (`main.tex`,
published in *Journal of Algebra and Its Applications*, DOI `10.1142/s0219498822502176`).

All other compiled definitions, propositions, lemmas, theorems, corollaries, and remarks in
`main.tex` formalize directly under the paper's stated
assumptions. The two statement discrepancies documented below involve omitted side conditions
discovered during formalization; each is accompanied by a compiling counterexample on genuine
mathematical objects satisfying all standing assumptions and by the repaired formal statement.

### 1. Proposition 1(2) (``, `main.tex:181-183`)

- **Compiled statement**: For every commutative unital ring $R$, proper prime ideal $\mathfrak{p}$
  of $R$, and submodule $N$ of $R^n$, the smallest $\mathfrak{p}$-prime submodule containing $N$
  is equal to
  $$K(N, \mathfrak{p}) := \{\mathbf{r} \in R^n \mid \exists c \in R \setminus \mathfrak{p},\; c \mathbf{r} \in N + \mathfrak{p}^n\}.$$
- **Note**: When no $\mathfrak{p}$-prime submodule of $R^n$ contains $N$ (equivalently,
  the $\mathrm{Frac}(R/\mathfrak{p})$-linear span of the image of $N$ in
  $\mathrm{Frac}(R/\mathfrak{p})^n$ equals the entire space), $K(N, \mathfrak{p})$ equals the
  whole module $R^n$ (`⊤`). Because $\mathfrak{p}$-prime submodules are proper, $R^n$ is not
  $\mathfrak{p}$-prime, and the collection of $\mathfrak{p}$-prime submodules containing $N$ is
  empty and therefore has no least element.
- **Counterexample (`Papers.arxiv_2102_04786.thm1_part2_counterexample` in
  `FreeSubmodules.lean`)**: Over $R = \mathbb{Z}$, $n = 2$, and the proper prime ideal
  $\mathfrak{p} = (2)$, let $N = \mathrm{span}_{\mathbb{Z}}\{(3, 0), (0, 3)\} \le \mathbb{Z}^2$.
  Then $N$ is a proper submodule (`N ≠ ⊤`), every $\mathbf{r} \in \mathbb{Z}^2$ satisfies
  $1 \cdot \mathbf{r} = (-r_1, -r_2) \cdot 3 + (4r_1, 4r_2) \in N + (2)^2$, so
  $K(N, (2)) = \mathbb{Z}^2$, $K(N, (2))$ is not $(2)$-prime, and no least $(2)$-prime
  submodule containing $N$ exists.
- **Amended statements**:
  - `Papers.arxiv_2102_04786.pPrimeSaturation_eq_sInf`: unconditionally proves
    $K(N, \mathfrak{p}) = \bigcap \{P \le R^n \mid P \text{ is } \mathfrak{p}\text{-prime and } N \le P\}$
    (since `sInf ∅ = ⊤` in the submodule lattice).
  - `Papers.arxiv_2102_04786.isLeast_pPrimeSaturation`: adds the sharp hypothesis
    `pPrimeSaturation N p hp ≠ ⊤` (equivalently, at least one $\mathfrak{p}$-prime submodule
    contains $N$) to conclude `IsLeast {P | IsPPrime P p ∧ N ≤ P} (pPrimeSaturation N p hp)`.

### 2. Remark 3(1) (``, `main.tex:556-559`)

- **Compiled statement**: For a commutative ring $R$, a prime ideal $\mathfrak{p}$ of $R$, and a
  left ideal $I$ of $M_n(R)$, $\Phi(I)$ is a $\mathfrak{p}$-prime submodule of $R^n$ if and only
  if $\{x \in R \mid x M_n(R) \subseteq I\} = \mathfrak{p}$, if and only if
  $\{X \in M_n(R) \mid X M_n(R) \subseteq I\} = M_n(\mathfrak{p})$.
- **Note**: The compiled statement omits the hypothesis that $I$ is a *prime* left ideal
  of $M_n(R)$. Without primality of $I$, a proper non-prime left ideal $I$ can satisfy both
  colon-ideal equations while $\Phi(I)$ fails to be prime (and hence fails to be
  $\mathfrak{p}$-prime). In addition, in the degenerate case $n = 0$ (where $M_0(R)$ has only the
  improper left ideal $\top$, so no prime left ideal exists), the non-prime left ideal $I = \top$
  satisfies $\{X \in M_0(R) \mid X M_0(R) \subseteq I\} = M_0(\mathfrak{p})$ for every prime
  ideal $\mathfrak{p}$ while $\{x \in R \mid x M_0(R) \subseteq I\} = R \neq \mathfrak{p}$.
- **Counterexamples (`MatrixLeftIdeals.lean`)**:
  - `Papers.arxiv_2102_04786.rem5_counterexample`: over $R = \mathbb{Z}$, $n = 2$, and the
    prime ideal $\mathfrak{p} = (0)$, let $I = \Psi(\mathrm{span}_{\mathbb{Z}}\{(2, 0)\})$. Then
    $I$ is a proper left ideal (`I ≠ ⊤`), both $\{x \in \mathbb{Z} \mid x M_2(\mathbb{Z}) \subseteq I\} = (0)$
    and $\{X \in M_2(\mathbb{Z}) \mid X M_2(\mathbb{Z}) \subseteq I\} = M_2((0))$ hold, yet
    $\Phi(I) = 2\mathbb{Z} \times \{0\}$ is not prime (`2 • (1, 0) ∈ Φ(I)` while `(1, 0) ∉ Φ(I)`
    and `2 • (0, 1) ∉ Φ(I)`) and hence is not $(0)$-prime.
  - `Papers.arxiv_2102_04786.rem5_fin_zero_counterexample`: over $R = \mathbb{Z}$, $n = 0$, and
    $\mathfrak{p} = (0)$, taking $I = \top$ gives
    $\{X \in M_0(\mathbb{Z}) \mid X M_0(\mathbb{Z}) \subseteq I\} = M_0((0))$ while
    $\{x \in \mathbb{Z} \mid x M_0(\mathbb{Z}) \subseteq I\} = \mathbb{Z} \neq (0)$.
- **Formalized statement**:
  - `Papers.arxiv_2102_04786.leftIdealToRowSubmodule_isPPrime_tfae`: restores the hypothesis
    `hI : IsPrimeLeftIdeal I`, under which all three conditions are proved equivalent (`List.TFAE`)
    for every commutative ring $R$, every $n \in \mathbb{N}$, and every ideal $\mathfrak{p}$ of $R$.

## Source & Attribution

- **Title**: *Prime and semiprime submodules of $R^n$ and a related Nullstellensatz for $M_n(R)$*
- **Author(s)**: Jaka Cimprič
- **Copyright**: Copyright © 2021 Jaka Cimprič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04786 (`arXiv:2102.04786v1`); DOI: https://doi.org/10.1142/s0219498822502176; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `main.tex` (`arXiv:2102.04786v1`) entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Every compiled definition, lemma, proposition, theorem, corollary, and remark from Sections 1–4 of the paper is formalized on canonical shared carriers (`Submodule`, `Ideal`, `Matrix`, `FractionRing`, `MvPolynomial`, `IsJacobsonRing`, `PaperLib.RingTheory.Submodule.Prime`, and `PaperLib.RingTheory.Submodule.FreePrime`). Two compiled statements contain omitted side conditions—the properness guard `K(N, \mathfrak{p}) \neq R^n` for the least-element clause of Proposition 1(2) and the primality hypothesis on `I` for Remark 3(1)—which are formalized in amended form alongside compiling counterexamples in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2102_04786.lean`](Papers/arxiv_2102_04786/): Root module re-exporting all formalization submodules (`Papers.arxiv_2102_04786`).
- [`FreeSubmodules.lean`](Papers/arxiv_2102_04786/FreeSubmodules.lean): Section 2 results on $\mathfrak{p}$-prime submodules, maximal submodules, hyperplane submodules $C_{\mathfrak{a}, \mathbf{u}}$, prime saturation $K(N, \mathfrak{p})$, Jacobson rings, and affine polynomial / quotient-algebra Nullstellensätze (`Prop 1`–`Prop 2`, `Cor 1`–`Cor 2`, quotient remark, and `thm1_part2_counterexample`).
- [`SemiprimeSubmodules.lean`](Papers/arxiv_2102_04786/SemiprimeSubmodules.lean): Section 3 theory of semiprime vs. weakly semiprime submodules (`Lemma 1`–`Lemma 2`, including the $k[x, y]^2$ separation witness `quadraticMonomialSubmodule`), the prime-intersection radical $\sqrt{N}$ (`Theorem 1`), and the Hilbert Nullstellensatz for $k[x_1, \ldots, x_d]^n$ over algebraically closed fields (`Theorem 2`).
- [`MatrixLeftIdeals.lean`](Papers/arxiv_2102_04786/MatrixLeftIdeals.lean): Section 4 noncommutative correspondence $(\Phi, \Psi)$ between left ideals of $M_n(R)$ and left submodules of $R^n$, matrix hyperplane left ideals $D_{\mathfrak{a}, \mathbf{u}}$ and coatoms (`Remark 1`–`Remark 2`), prime and semiprime transfer (`Proposition 3`), colon-ideal equivalences and maximal $\mathfrak{p}$-prime left ideals (`Remark 3` with `rem5_counterexample` and `rem5_fin_zero_counterexample`), intersection theorems in $M_n(R)$ (`Theorem 3`), and the one-sided matrix polynomial Nullstellensatz (`Theorem 4`).
- `## Formalization Notes`: Detailed documentation of the Proposition 1(2) and Remark 3(1) statement discrepancies, counterexamples, and repairs.
