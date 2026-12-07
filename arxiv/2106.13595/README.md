# Lean 4 Formalization of `arXiv:2106.13595v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Juan Tolosa, *Two eigenvectors for the price of one*
(`arXiv:2106.13595v1`, `math.HO`), proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Mathematical Notes

- **Complete coverage**: Every mathematical claim, case classification, basis construction,
  Jordan-chain construction, and numerical example in Sections 1–5 of
  `main.tex` (lines 57–718) is formalized and proved under
  standard Lean axioms.
- **Field generality**: Where the source paper works over $\mathbb{R}$, all general theorems are
  formalized over an arbitrary field `K` (`[Field K]`), with the paper's numerical matrices and
  counterexamples instantiated over `ℚ`.
- **Formalization note repair**: Section 3, item 2 (`main.tex:336`) requires choosing
  $\mathbf{v}_1 \notin \ker(B^2)$ rather than merely $\mathbf{v}_1 \notin \ker(B)$ so that
  $\mathbf{v}_3 = B^2 \mathbf{v}_1$ is nonzero. Both the compiling counterexample and the sharp
  amended theorem are formalized in `Papers/arxiv_2106_13595/ThreeByThree.lean` and documented
  in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2106_13595.lean`](Papers/arxiv_2106_13595/) — root export module importing all
  four formalization files below.
- [`Papers/arxiv_2106_13595/Basic.lean`](Papers/arxiv_2106_13595/Basic.lean) — canonical definitions of eigenvectors
  (`isEigenvector`), generalized eigenvectors (`isGenEigenvector`), and length-2 / length-3
  Jordan chains (`isJordanChain2`, `isJordanChain3`), linear independence of Jordan chains,
  Cayley–Hamilton column-product extraction lemmas, rank–nullity identities, and eigenspace
  spanning criteria.
- [`Papers/arxiv_2106_13595/TwoByTwo.lean`](Papers/arxiv_2106_13595/TwoByTwo.lean) — Section 1 (`main.tex:57-155`) and
  Section 4 $2 \times 2$ summary (`main.tex:362-372`): Vieta and Cayley–Hamilton identities for
  $2 \times 2$ matrices, distinct-eigenvalue column eigenvectors and eigenspace spanning,
  double-eigenvalue subcases (`A = μ • 1` vs `A - μ • 1 ≠ 0` with length-2 Jordan chains),
  and both $2 \times 2$ worked examples.
- [`Papers/arxiv_2106_13595/ThreeByThree.lean`](Papers/arxiv_2106_13595/ThreeByThree.lean) — Section 2 (`main.tex:161-318`),
  Section 3 (`main.tex:324-348`), and Section 4 $3 \times 3$ summary (`main.tex:374-413`):
  three distinct eigenvalues (`B₂ B₃` nonzero columns), simple plus double eigenvalue
  ($\dim E_{\lambda_2} = 2$ vs $\dim E_{\lambda_2} = 1$, including length-2 Jordan chains from
  columns of $B_1$), triple eigenvalue Cases 1–3, the `main.tex:336` counterexample, and all
  $3 \times 3$ worked examples in Sections 2–3.
- [`Papers/arxiv_2106_13595/SpecialCase.lean`](Papers/arxiv_2106_13595/SpecialCase.lean) — Section 5 (`main.tex:417-673`):
  characterization of $3 \times 3$ matrices with triple eigenvalue $0$ and 2-dimensional
  eigenspace ($B \neq 0$ and $B^2 = 0$), the all-ones non-sufficiency example, Cases 1–3 with
  explicit 2-vector eigenspace bases and generalized eigenvectors, worked examples for Cases 1–2,
  and the unified three-case synthesis theorem.
- `## Formalization Notes` — detailed record of the Section 3 (`main.tex:336`)
  discrepancy, counterexample, and repair.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2106.13595v1`, Juan Tolosa, *Two eigenvectors
for the price of one*) together with their compiling counterexample and amended theorems in Lean 4.

### 1. Triple-eigenvalue generalized-eigenvector selection condition (Section 3, item 2, `main.tex:336`)

- **Source location**: `main.tex`, Section 3 (*A triple
  eigenvalue*), item 2, lines 332–338 (`arXiv:2106.13595v1`).
- **Statement in source**: For a $3 \times 3$ matrix $A$ with a triple eigenvalue $\lambda$ whose
  eigenspace has dimension $1$ (so $B = A - \lambda I$ satisfies $\dim \ker(B) = 1$,
  $\dim \ker(B^2) = 2$, $B^2 \neq 0$, and $B^3 = 0$), the text states:
  > Pick any nonzero vector $\mathbf{v}_1$ that is not in the kernel of $B$; compute
  > $\mathbf{v}_2 = B \mathbf{v}_1$, and $\mathbf{v}_3 = B \mathbf{v}_2$. Then $\mathbf{v}_3$ is an
  > eigenvector of $A$, with two generalized eigenvectors $\mathbf{v}_2$ and $\mathbf{v}_1$.
- **Note**: Because $\dim \ker(B) = 1 < 2 = \dim \ker(B^2)$, there exist nonzero vectors
  $\mathbf{v}_1 \in \ker(B^2) \setminus \ker(B)$. For any such vector, $\mathbf{v}_1 \notin \ker(B)$,
  yet $\mathbf{v}_3 = B \mathbf{v}_2 = B^2 \mathbf{v}_1 = \mathbf{0}$ is the zero vector and hence
  neither an eigenvector of $A$ nor part of a basis of $K^3$.
- **Counterexample in Lean**: `Papers.arxiv_2106_13595.tripleEigenvalue_case2_naive_condition_counterexample`
  in `Papers/arxiv_2106_13595/ThreeByThree.lean` instantiates the nilpotent Jordan block
  $$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix} \in M_3(\mathbb{Q})$$
  with triple eigenvalue $\lambda = 0$ and $\dim \ker(B) = 1$, and verifies that
  $\mathbf{v}_1 = (0, 1, 0)^T$ satisfies $\mathbf{v}_1 \neq \mathbf{0}$ and
  $B \mathbf{v}_1 = (1, 0, 0)^T \neq \mathbf{0}$ (so $\mathbf{v}_1 \notin \ker(B)$), while
  $B(B \mathbf{v}_1) = \mathbf{0}$.
- **Adjusted formulation in Lean**: `Papers.arxiv_2106_13595.triple_case2_jordanChain` in
  `Papers/arxiv_2106_13595/ThreeByThree.lean` replaces $\mathbf{v}_1 \notin \ker(B)$ with the
  exact condition $\mathbf{v}_1 \notin \ker(B^2)$ (equivalently $B^2 \mathbf{v}_1 \neq \mathbf{0}$),
  proving that $(\mathbf{v}_3, \mathbf{v}_2, \mathbf{v}_1)$ with $\mathbf{v}_2 = B \mathbf{v}_1$
  and $\mathbf{v}_3 = B \mathbf{v}_2$ is a linearly independent length-3 Jordan chain for $A$ at
  $\lambda$.

## Source & Attribution

- **Title**: *Two eigenvectors for the price of one*
- **Author(s)**: Juan Tolosa
- **Copyright**: Copyright © 2021 Juan Tolosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13595 (`arXiv:2106.13595v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
