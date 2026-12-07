# On the Sum of the Values of a Polynomial at Natural Numbers Which Form a Decreasing Arithmetic Progression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bakir Farhi**, *"On the sum of the values of a polynomial at natural
numbers which form a decreasing arithmetic progression"*, `arXiv:2110.07400v1` (2021).

## Formalization Notes

1. **Denominator exponent in Theorem 2.10 (`main.tex`, lines 626–632).**
   In `arXiv:2110.07400v1`, Theorem 2.10 (`main.tex`, lines 626–632) states:
   > Let $d$ be a positive integer and $D$ be a real polynomial of degree $(d - 1)$ such that
   > $D(1) \neq 0$. Let $h \in \mathbb{R}[X]$ defined by the formal power series identity:
   > $$\frac{D(X)}{(1 - X)^{\alpha}} = \sum_{n = 0}^{+\infty} h(n) X^n .$$
   > Then, the family of polynomials $(h, h * 1, h * X, h * X^2, \dots)$ constitutes a basis for
   > the $\mathbb{R}$-vector space $\mathscr{E}_D$.

   The symbol $\alpha$ in the display is an unbound typographical carry-over from the preceding
   rational generating function theorem (Theorem 1, `main.tex`, line 577) in place of $\alpha = d$
   (as confirmed immediately afterward in Remark 2.11 at `main.tex` line 639, which specializes the
   identity to $D(X) = 1 + X + \dots + X^{d - 1}$ with denominator $(1 - X)^d$):
   - When $\alpha < d$, no such polynomial $h \in \mathbb{R}[X]$ exists because $\deg D = d - 1 \ge
     \alpha$ and $D(1) \neq 0$; for instance, at $d = 2$, $D(X) = 1 + X$, and $\alpha = 1$, no
     $h \in \mathbb{R}[X]$ satisfies $(1 - X)^1 \sum_{n \ge 0} h(n) X^n = 1 + X$
     (`Papers.arxiv_2110_07400.not_exists_evalNatPowerSeries_alpha_lt_d`).
   - When $\alpha > d$, the polynomial $h \in \mathbb{R}[X]$ exists and has degree $\alpha - 1 \ge d$,
     so every element of $(h, h * 1, h * X, \dots)$ has degree at least $\alpha - 1 \ge d$, whereas
     $\mathscr{E}_D$ contains nonzero polynomials of degree $d - 1$; for instance, at $d = 1$,
     $D(X) = 1$, and $\alpha = 2$, the polynomial $h(X) = X + 1$ satisfies
     $(1 - X)^2 \sum_{n \ge 0} h(n) X^n = 1$, yet $1 \in \mathscr{E}_1$ does not lie in the
     $\mathbb{R}$-linear span of $(h, h * 1, h * X, \dots)$
     (`Papers.arxiv_2110_07400.span_genBasisElem_ne_genProgSubspace_alpha_gt_d`).

   Setting $\alpha = d$ uniquely defines $h \in \mathbb{R}[X]$ (with $\deg h = d - 1$ and
   $A_h = D$) and yields the intended $\mathbb{R}$-basis $(h, h * 1, h * X, h * X^2, \dots)$ of
   $\mathscr{E}_D$ (`Papers.arxiv_2110_07400.genProgPolyBasis`).

## Source & Attribution

- **Title**: *On the sum of the values of a polynomial at natural numbers which form a decreasing arithmetic progression*
- **Author(s)**: Bakir Farhi
- **Copyright**: Copyright © 2021 Bakir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07400 (`arXiv:2110.07400v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, motivating identity, proposition, theorem, corollary, remark, and worked example
in `arXiv:2110.07400v1` (including the formal power series results on $\mathscr{E}_D$ stated
without proof in the final subsection) is formalized and proved in Lean 4 under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms or
unproved hypotheses. One typographical exponent in the display of Theorem 2.10 ($\alpha$ in place
of $d$) is documented with compiling counterexamples and repaired at $\alpha = d$ in
`## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2110_07400.lean`](Papers/arxiv_2110_07400/): top-level umbrella exporting all
  declarations in `namespace Papers.arxiv_2110_07400`.
- [`Defs.lean`](Papers/arxiv_2110_07400/Defs.lean): binomial polynomials $\binom{X}{d}$, shifted binomial difference
  operators, decreasing arithmetic progression sums $S_{P, d}(n)$ and tail sums, the subspace
  $\mathscr{E}_d \subseteq \mathbb{R}[X]$, bounded-degree complement and codimension bridges,
  $\mathscr{E}_1 = \mathbb{R}[X]$, classical power-sum formulas, Ibn al-Banna's step-$2$ identity,
  and Farhi's step-$3$ cubic and quadratic progression identities.
- [`StructureAndBasis.lean`](Papers/arxiv_2110_07400/StructureAndBasis.lean): characterization of $\mathscr{E}_d$ ($d \ge 1$)
  via $P(X) = \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ and telescopic tail evaluation
  $\binom{n}{d} f(n)$, the explicit $\mathbb{R}$-basis
  $\bigl(\binom{X + d}{d}(X + d)^k - \binom{X}{d} X^k\bigr)_{k \in \mathbb{N}}$ of $\mathscr{E}_d$,
  worked step-$2$ basis expansions, the direct-sum decomposition
  $\mathscr{E}_d \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ and codimension $d - 1$, and the
  generalizability of the Ibn al-Banna method ($d \ge 2$).
- [`StepTwoEulerGenocchi.lean`](Papers/arxiv_2110_07400/StepTwoEulerGenocchi.lean): standing Bernoulli, Euler, and Genocchi
  identities, existence and uniqueness of $(c_n)_{n \in \mathbb{N}}$ with $X^n - c_n \in
  \mathscr{E}_2$ and $c_{2n} = 0$ ($n \ge 1$), Euclidean-division proof of
  $c_n = E_n(0) = \frac{G_{n + 1}}{n + 1}$, the monomial-minus-constant basis
  $(X^k - E_k(0))_{k \ge 1}$ of $\mathscr{E}_2$, dyadic rationality $c_n = a / 2^e$ with
  $e \le v_2(n + 1)$, and exact values of $c_0, \dots, c_{15}$.
- [`PowerSeriesGeneralization.lean`](Papers/arxiv_2110_07400/PowerSeriesGeneralization.lean): sequence convolution,
  ordinary generating series, and $S_{P, d} = \boldsymbol{\delta}^{(d)} * P$, rational generating
  series characterization of polynomial sequences and the canonical numerator $A_P$, the
  characterization $P \in \mathscr{E}_d \iff (1 + X + \dots + X^{d - 1}) \mid A_P$, the generalized
  subspaces $\mathscr{E}_D$, polynomial sequence convolution $P * Q$ and the basis
  $(h, h * 1, h * X, \dots)$ of $\mathscr{E}_D$, derivation of the structure of $\mathscr{E}_d$ via
  the hyperplane $\{g \in \mathbb{R}[X] \mid g(-1) = 0\}$, and
  $\mathscr{E}_D \oplus \mathbb{R}_{d - 2}[X] = \mathbb{R}[X]$ of codimension $d - 1$.
- Supporting reusable modules added in `PaperLib/`:
  - `PaperLib.NumberTheory.BernoulliPolynomial.GenocchiIntegrality`: Genocchi's integrality
    theorem ($G_n \in \mathbb{Z}$), odd-part divisibility $\mathrm{odd}(n) \mid G_n$, and dyadic
    denominators of $G_{n + 1} / (n + 1)$.
  - `PaperLib.Combinatorics.Enumerative.PolynomialGenerating`: rational ordinary generating
    series characterization of polynomial sequences and canonical numerator polynomials $A_P(X)$.
