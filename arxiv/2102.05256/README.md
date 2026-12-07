# Proximal Decoding for LDPC-coded Massive MIMO Channels (`arXiv:2102.05256v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical properties, variational
formulations, and MIMO channel reductions in Tadashi Wadayama and Satoshi Takabe, *Proximal
Decoding for LDPC-coded Massive MIMO Channels* (`arXiv:2102.05256v1`, 2021-02-09).

## Formalization Notes

Formalization notes for Tadashi Wadayama and Satoshi Takabe, *Proximal Decoding for LDPC-coded
Massive MIMO Channels* (`arXiv:2102.05256v1`, 2021-02-09), checked against
`arXiv.tex`.

### 1. Zero as a Stationary Point Requires No Weight-1 Parity Checks (Section II-C)

- **Source location**: `arXiv.tex`, lines 216–217.
- **Compiled statement**: *"Note that $h(\bm{x})$ can have non-codeword stationary points in
  general. For example, the zero vector $\bm{0} \in \mathbb{R}^n$ is an example of a non-codeword
  stationary point."*
- **Mathematical note**: At $\bm{x} = \bm{0}$, the $k$-th partial derivative of
  $$h(\bm{x}) = \sum_{j=1}^n (x_j^2 - 1)^2 + \sum_{i=1}^m \left(\prod_{j \in A(i)} x_j - 1\right)^2$$
  evaluates to
  $$\frac{\partial h}{\partial x_k}(\bm{0}) = -2 \sum_{\substack{i \in B(k) \\ A(i) = \{k\}}} 1.$$
  Thus $\nabla h(\bm{0}) = \bm{0}$ holds if and only if no parity-check row $i$ has Hamming weight
  $|A(i)| = 1$ (for instance, it holds for every parity-check matrix whose rows all have weight
  at least $2$, such as repetition codes of length $\ge 2$ or regular LDPC codes, whereas when
  $|A(i)| = 1$ the $i$-th check term $(x_k - 1)^2$ has nonzero derivative $-2$ at $x_k = 0$).
- **Counterexample & characterization in Lean**:
  - `Papers.arxiv_2102_05256.exists_weight_one_parity_gradient_zero_ne_zero` (with explicit
    coordinate evaluation `weight_one_parity_gradient_zero_apply`) exhibits the $1 \times 1$
    parity-check matrix $\bm{H} = [1]$, for which $\nabla h(\bm{0})_0 = -2 \ne 0$.
  - `Papers.arxiv_2102_05256.gradient_codeConstraintPoly_zero_iff` establishes the exact
    equivalence $\nabla h(\bm{0}) = \bm{0} \iff \forall i,\, |A(i)| \ne 1$, and
    `gradient_codeConstraintPoly_zero_eq_zero_of_two_le` establishes $\nabla h(\bm{0}) = \bm{0}$
    whenever every parity-check row has weight at least $2$.

### 2. Stationary-Point Count for the Length-2 Repetition Code (Section II-D)

- **Source location**: `arXiv.tex`, lines 237–241.
- **Compiled statement**: *"In the case of repetition code of length 2, there are three
  stationary points: $\{(1,1), (0,0), (-1, -1)\}$. The two codeword points $\{(1,1), (-1, -1)\}$
  are local minimums, and $(0,0)$ is the local maximum."*
- **Mathematical note**: Solving the gradient system from Eq. (5),
  $$4(x_1^2 - 1)x_1 + 2(x_1 x_2 - 1)x_2 = 0, \qquad 4(x_2^2 - 1)x_2 + 2(x_1 x_2 - 1)x_1 = 0,$$
  yields **five** real stationary points rather than three:
  $$\left\{(1, 1),\; (-1, -1),\; (0, 0),\; \left(\tfrac{1}{\sqrt{3}}, -\tfrac{1}{\sqrt{3}}\right),\; \left(-\tfrac{1}{\sqrt{3}}, \tfrac{1}{\sqrt{3}}\right)\right\}.$$
  Along the anti-diagonal $x_2 = -x_1$, the gradient equations reduce to
  $4(x_1^2 - 1)x_1 + 2(-x_1^2 - 1)(-x_1) = 2x_1(3x_1^2 - 1) = 0$, giving $x_1 = 0$ and
  $x_1 = \pm 1/\sqrt{3}$. The two additional stationary points
  $(\pm 1/\sqrt{3}, \mp 1/\sqrt{3})$ are strict saddle points (with Hessian
  $\begin{pmatrix} 2/3 & -10/3 \\ -10/3 & 2/3 \end{pmatrix}$, whose eigenvalues are
  $4 > 0$ along $(1, -1)$ and $-8/3 < 0$ along $(1, 1)$), while $(1, 1)$ and $(-1, -1)$ are
  strict local minima and $(0, 0)$ is a strict local maximum.
- **Counterexample & classification in Lean**:
  - `Papers.arxiv_2102_05256.rep2SaddlePos_is_stationary_and_distinct` proves that
    $(1/\sqrt{3}, -1/\sqrt{3})$ satisfies $\nabla h(x) = \bm{0}$ and is distinct from $(1, 1)$,
    $(-1, -1)$, and $(0, 0)$, and `isSaddle_rep2SaddlePos` proves that it is a strict saddle point.
  - `Papers.arxiv_2102_05256.gradient_rep2ParityCheck_eq_zero_iff` proves that $\nabla h(\bm{x}) = \bm{0}$
    holds if and only if $\bm{x}$ is one of the five points above.

### 3. Tanh Detector Gradient Step Uses Current Iterate (Section IV-B2, Eq. (21))

- **Source location**: `arXiv.tex`, line 517 (Eq. (21)).
- **Compiled statement**: $\bm{r}^{(k+1)} = \bm{s}^{(k)} - \omega \bm{A}^T (\bm{A} \bm{x} - \bm{y})$.
- **Mathematical note**: In Eq. (21), the residual inside the gradient step is printed as
  $\bm{A}\bm{x} - \bm{y}$ (referencing the unknown transmitted codeword $\bm{x}$) rather than
  $\bm{A}\bm{s}^{(k)} - \bm{y}$ (the current iterate, as in the MIMO proximal decoding recursion
  Eq. (19)).
- **Formalization in Lean**: `Papers.arxiv_2102_05256.tanhDetectorSeq` formalizes the intended
  iterative recursion $\bm{r}^{(k+1)} = \bm{s}^{(k)} - \omega \bm{A}^T (\bm{A}\bm{s}^{(k)} - \bm{y})$,
  $\bm{s}^{(k+1)} = \tanh(\alpha \bm{r}^{(k+1)})$, and
  `Papers.arxiv_2102_05256.tanhDetectorSeq_succ_mem_hypercubeBox` proves that all iterates
  $k \ge 1$ lie in $[-1, 1]^n$.

## Source & Attribution

- **Title**: *Proximal Decoding for LDPC-coded Massive MIMO Channels*
- **Author(s)**: Tadashi Wadayama, Satoshi Takabe
- **Copyright**: Copyright © 2021 Tadashi Wadayama, Satoshi Takabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05256 (`arXiv:2102.05256v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and existing `PaperLib`
carriers (`TauCeti.LinearCode`, `Matrix.checkedBy`, `TauCeti.repetitionCode`,
`TauCeti.binaryHammingCode`, `MeasureTheory.gibbsPartition`, `MeasureTheory.gibbsMeasure`,
`TauCeti.proximalMap`, `GameTheory.hilbertProjection`, `EuclideanSpace`, and `Matrix.PosDef`).
All analytical statements across Sections II–IV (code-constraint polynomial nonnegativity, exact
codeword zero-locus, Hadamard symmetry, Fréchet gradient, bipolar stationary-point
characterization, zero-vector stationarity criterion, length-2 repetition code stationary-point
classification, local quadratic growth and geometric pull-in convergence of gradient descent,
weak Gibbs concentration as $\gamma \to \infty$, proximal operator and box-projection bridges,
complex-to-real MIMO equivalence, Kronecker spatial correlation positive definiteness, global
optimality of the MMSE detector, and Tanh detector baseline) are formalized in full. Empirical
Monte Carlo simulation plots in Section IV (Figures 2–4) are numerical experiments rather than
mathematical theorems and are outside the scope of formal proof.

## Module Map

- [`Papers/arxiv_2102_05256.lean`](Papers/arxiv_2102_05256/): top-level umbrella module re-exporting
  all four submodules.
- [`Papers/arxiv_2102_05256/Defs.lean`](Papers/arxiv_2102_05256/Defs.lean): binary-to-bipolar embedding `bipolar` /
  `bipolarVec` / `bipolarCode`, row/column supports `rowSupport` / `colSupport`, check monomials
  `parityProd`, code-constraint polynomial `codeConstraintPoly` (nonnegativity, exact codeword
  zero-locus, and Hadamard symmetry), code-proximal operator `codeProxOp`, hypercube box
  projection `boxProj`, proximal decoding iterations, and length-2 repetition code bridge
  (`Sections II-A–II-D, III-B–III-C`).
- [`Papers/arxiv_2102_05256/GradientAndStationary.lean`](Papers/arxiv_2102_05256/GradientAndStationary.lean): Fréchet
  gradient `hasGradientAt_codeConstraintPoly` and partial-derivative formula (`Eqs. (2)–(3)`),
  codeword and non-codeword bipolar stationary-point theorems (`Section II-C`), exact criterion for
  `0` to be stationary, complete five-point stationary classification and local extremum/saddle
  analysis for the length-2 repetition code (`Section II-D`, `Eqs. (4)–(5)`), local quadratic lower
  bound around codewords, and geometric pull-in convergence `pull_in_gradient_descent`
  (`Sections II-D, IV-A`).
- [`Papers/arxiv_2102_05256/GibbsAndProximal.lean`](Papers/arxiv_2102_05256/GibbsAndProximal.lean): integrability and
  positivity of the Gibbs code-prior partition function, weak convergence of `gibbsMeasure` to
  the uniform discrete measure on `C(H)` as $\gamma \to \infty$ (`Section III-A`, `Eqs. (7)–(9)`),
  Moreau–Yosida variational characterization and global attainment of `TauCeti.proximalMap`
  (`Section III-B`, `Eq. (12)`), and Hilbert-projection identity and non-expansiveness of `boxProj`
  (`Section III-C`, `Eq. (16)`).
- [`Papers/arxiv_2102_05256/MassiveMIMO.lean`](Papers/arxiv_2102_05256/MassiveMIMO.lean): massive MIMO Gaussian negative
  log-likelihood gradient and proximal decoding sequences (`Section III-D`, `Eqs. (17)–(20)`),
  `(7, 4, 3)` binary Hamming code parameters (`Section IV-A`), isometric complex-to-real MIMO
  equivalence (`Section IV-B1`, unnumbered display), Cholesky factorization and positive
  definiteness of the exponential Kronecker spatial correlation matrix (`Section IV-B1`), normal
  equation and unique global optimality of the linear MMSE detector (`Section IV-B2`, `Eq. (23)`),
  and Tanh detector baseline (`Section IV-B2`, `Eqs. (21)–(22)`).
- `## Formalization Notes`: formalization notes and Lean counterexamples
  for two stationary-point statements in Sections II-C and II-D, and the Tanh detector recursion
  in Section IV-B2 (Eq. (21)).
