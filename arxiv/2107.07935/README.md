# Formalization of `arXiv:2107.07935`: Frank Hansen, *"A note on the parallel sum"*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frank Hansen's *"A note on the parallel sum"* (`arXiv:2107.07935`, revised
November 16, 2021 / `arXiv:2107.07935v3`; *Linear Algebra and its Applications* 636 (2022), 69–76),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All results in the compiled manuscript `main.tex` of Frank Hansen,
*"A note on the parallel sum"* (`arXiv:2107.07935`, revised November 16, 2021 /
`arXiv:2107.07935v3`) are formalized under standard Lean axioms. Two statements in Section 2 rely
on side conditions that are left unstated or need refinement at a boundary case; both are noted
below with compiling counterexamples on non-degenerate `2 × 2` operators and repaired Lean
statements.

---

### 1. Self-adjointness in the quadratic-form derivative (`main.tex`, lines 100–110)

- **Source location** (`arXiv:2107.07935`, `main.tex`, Section 2, lines 100–110):
  $$d_x(Ax \mid x)\xi = 2\,\mathrm{Re}(Ax \mid \xi).$$
- **Mathematical note**: For a general bounded linear operator `A` on an inner product space,
  expanding `(A(x + ε ξ) | x + ε ξ) - (A x | x)` yields first-order term
  `ε ((A x | ξ) + (A ξ | x)) = ε ((A x | ξ) + conj (A* x | ξ))`. Taking real parts gives
  `Re ((A x | ξ) + (A ξ | x)) = Re ((A x | ξ) + conj (A* x | ξ)) = Re ((A + A*) x | ξ)`, so the
  real directional derivative of `y ↦ Re ⟨A y, y⟩` at `x` along `ξ` equals `Re ⟨(A + A*) x, ξ⟩`.
  Passing to `2 Re ⟨A x, ξ⟩` uses `(A ξ | x) = conj (A x | ξ)`, which holds when `A` is
  self-adjoint (as is the case for the positive definite operators `A, B` introduced immediately
  afterward at line 112) but need not hold for arbitrary bounded operators: on
  `EuclideanSpace ℝ (Fin 2)`, the skew-adjoint planar rotation `A(x₀, x₁) = (-x₁, x₀)`
  (`ContinuousLinearMap.skewFinTwo`) satisfies `⟨A y, y⟩ = 0` identically so its Fréchet derivative
  vanishes, whereas `2 Re ⟨A x, ξ⟩ = 2 ≠ 0` at `x = (1, 0)` and `ξ = (0, 1)`.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2107_07935.skewFinTwo_fderiv_ne_two_re_inner`
  ([`Counterexamples.lean`](Papers/arxiv_2107_07935/Counterexamples.lean)).
- **Amended Lean theorems**:
  - Unrestricted operator derivative (`Re ⟨(A + A*) x, ξ⟩` with no self-adjointness hypothesis):
    `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self` ([`Defs.lean`](Papers/arxiv_2107_07935/Defs.lean)) and
    `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub`
    ([`Variational.lean`](Papers/arxiv_2107_07935/Variational.lean)).
  - Self-adjoint `2 * Re ⟨A x, ξ⟩` derivative under `IsSelfAdjoint A`:
    `Papers.arxiv_2107_07935.hasFDerivAt_re_inner_self_of_isSelfAdjoint`,
    `Papers.arxiv_2107_07935.hasDerivAt_re_inner_add_smul_of_isSelfAdjoint`
    ([`Defs.lean`](Papers/arxiv_2107_07935/Defs.lean)),
    `Papers.arxiv_2107_07935.tendsto_inv_mul_re_inner_add_smul_sub_of_isSelfAdjoint`,
    `Papers.arxiv_2107_07935.hasFDerivAt_variationalFunctional`, and
    `Papers.arxiv_2107_07935.hasDerivAt_variationalFunctional_line`
    ([`Variational.lean`](Papers/arxiv_2107_07935/Variational.lean)).

---

### 2. Boundary case `H = A : B` for the similarity square root (`main.tex`, lines 250 and 259)

- **Source location** (`arXiv:2107.07935`, `main.tex`, Section 2, lines 250 and 259):
  *"Note that the operator appearing inside the square root in the last formula line may not be
  self-adjoint. It is however similar to a positive semi-definite operator and therefore has a
  unique square root with positive spectrum."* paired with Theorem 2.2's solution formula
  $$C = (A+B)^{-1}B + \bigl((A+B)^{-1}(H - (A:B))\bigr)^{1/2}$$
  under the condition $H \ge A : B$.
- **Mathematical note**: At the boundary case $H = A : B$ (permitted by $H \ge A : B$ with
  positive definite $A = B = I_2$ and $H = \frac{1}{2} I_2$ on $\mathbb{R}^2$), the operator
  $(A + B)^{-1}(H - (A : B))$ equals $0$:
  1. Its canonical square root $0$ has $0 \in \sigma_{\mathbb{R}}(0)$, so its spectrum lies in
     $[0, \infty)$ rather than $(0, \infty)$.
  2. Reading "positive spectrum" as nonnegative spectrum $\sigma_{\mathbb{R}}(R) \subseteq [0, \infty)$
     alone does not isolate a unique square root when $0$ lies in the spectrum: the nonzero
     nilpotent matrix $R = \begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix}$ satisfies
     $R^2 = 0 = (A + B)^{-1}(H - (A : B))$ and $\sigma_{\mathbb{R}}(R) = \{0\} \subseteq [0, \infty)$,
     yet $R \ne 0$ and $F((A + B)^{-1} B + R) \ne H$.
  Uniqueness and the identity $F((A + B)^{-1} B + R_0) = H$ hold for all $H \ge A : B$ when $R_0$
  is characterized as the square root that is itself similar via $(A + B)^{1/2}$ to a positive
  semidefinite operator, i.e., $0 \le (A + B)^{1/2} R_0 (A + B)^{-1/2}$ (which also implies
  $\sigma_{\mathbb{R}}(R_0) \subseteq [0, \infty)$).
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2107_07935.Matrices.exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero` and
  `Papers.arxiv_2107_07935.exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero`
  ([`Counterexamples.lean`](Papers/arxiv_2107_07935/Counterexamples.lean)).
- **Amended Lean theorem**:
  `Papers.arxiv_2107_07935.exists_unique_posSimilarSqrt_and_parallelSumGen_eq`
  ([`Variational.lean`](Papers/arxiv_2107_07935/Variational.lean)), proving existence of
  `R₀ = (A + B)⁻¹/² ((A + B)¹/² ((A + B)⁻¹ (H - A : B)) (A + B)⁻¹/²)^(1/2) (A + B)¹/²`,
  `spectrum ℝ R₀ ⊆ Set.Ici 0`, uniqueness among square roots satisfying
  `0 ≤ CFC.sqrt (A + B) ∘L R ∘L invSqrt (A + B)`, and
  `parallelSumGen A B (Ring.inverse (A + B) ∘L B + R₀) = H`.

## Source & Attribution

- **Title**: *A note on the parallel sum*
- **Author(s)**: Frank Hansen
- **Copyright**: Copyright © 2022 Frank Hansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07935v3 (`arXiv:2107.07935v3`, revised November 16, 2021); DOI: https://doi.org/10.1016/j.laa.2021.11.013; *Linear Algebra and its Applications* 636 (2022), 69–76
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, examples, and counterexamples in `main.tex`
are formalized inside `namespace Papers.arxiv_2107_07935` across both arbitrary-dimensional real
and complex Hilbert-space operators (`E →L[𝕜] E` for any `[RCLike 𝕜] [NormedAddCommGroup E]
[InnerProductSpace 𝕜 E] [CompleteSpace E]`) and square matrices (`Matrix n n 𝕜`), exported through
[`Papers/arxiv_2107_07935.lean`](Papers/arxiv_2107_07935/):

- **Open conjectures**: Hansen's open harmonic-mean power conjecture in Eq. (6)
  ($H_2(A, B) \le H_2(A^p, B^p)^{1/p}$ for $1/2 \le p \le 1$, with conjectured $2 \times 2$ failure
  for $0 < p < 1/2$) is formalized as `Prop` predicates (`HarmonicMeanRpowConjectureAt`,
  `HarmonicMeanRpowUpperConjecture`, `HarmonicMeanRpowLowerNegConjecture`, and `Matrices`
  counterparts) in [`Means.lean`](Papers/arxiv_2107_07935/Means.lean), paired with:
  - proofs under standard Lean axioms at the endpoints `p = 1 / 2` and `p = 1`
    (`hansen_harmonicMean_rpow_at_half`, `hansen_harmonicMean_rpow_at_one`), and
  - an explicit machine-checked `2 × 2` refutation at `p = 1 / 4`
    (`Matrices.not_harmonicMeanRpowConjectureAt_quarter_finTwo`,
    `not_harmonicMeanRpowConjectureAt_quarter_finTwo`) in
    [`Counterexamples.lean`](Papers/arxiv_2107_07935/Counterexamples.lean).
- **Standing nontriviality conventions**: Strict operator inequalities such as `A : B < 2 (A : B)`
  and `A : B < M_p(A, B)` in Subsection 3.1 make the tacit nonzero-dimension standing hypothesis
  explicit via `[Nontrivial E]` on Hilbert spaces and `[Nonempty n]` on matrix index types. Two
  statement discrepancies in Section 2 are documented with compiling counterexamples and repaired
  theorems in `## Formalization Notes`.

## Supporting `PaperLib` Modules

- `PaperLib.Analysis.InnerProductSpace.ParallelSum`: Hilbert-space Anderson–Duffin parallel sum
  `ContinuousLinearMap.parallelSum A B = A ∘L Ring.inverse (A + B) ∘L B`, reciprocal representation
  `(A⁻¹ + B⁻¹)⁻¹`, strict positivity, Loewner monotonicity, variational characterization, joint
  superadditivity and concavity, harmonic–arithmetic bound, `Matrix.toEuclideanCLM_parallelSum`,
  and non-commuting `2 × 2` and `ℓ²(ℕ, ℂ)` witnesses.
- `PaperLib.Analysis.InnerProductSpace.PowerOrder`: operator convexity of `a ↦ a ^ p` for
  `p ∈ [1, 2]`, antitonicity and convexity for `p ∈ [-1, 0]`, realification/complexification
  transfer, similarity uniqueness of square roots, and `Matrix.toEuclideanCLM` transfer lemmas.

## Section-to-Module Mapping (`Papers/arxiv_2107_07935/`)

| Source Section (`main.tex`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 2–3.1 definitions & quadratic calculus (`main.tex:94-115, 162, 194, 374-377`) | [`Defs.lean`](Papers/arxiv_2107_07935/Defs.lean) | `parallelSumGen`, `harmonicMean`, `powerMean`, `variationalFunctional`, quadratic-form Fréchet derivatives (`hasFDerivAt_re_inner_self`, `hasFDerivAt_re_inner_self_of_isSelfAdjoint`), and `Matrices` / `Matrix.toEuclideanCLM` bridges |
| Sections 1–2 (`main.tex:79-261`), Theorems 2.1–2.2 | [`Variational.lean`](Papers/arxiv_2107_07935/Variational.lean) | Quadratic difference quotients, convex minimization & stationary point `(A + B)⁻¹ (B x)`, Anderson–Duffin variational principle, generator theorem `A : B ≤ F(C)`, `(A + B)⁻¹/²` completion of squares, range characterization `A : B ≤ H ↔ ∃ C, F(C) = H`, unique positive-similar square root, matrix theorems, and `2 × 2` / `ℓ²` joint witnesses |
| Section 3 (`main.tex:263-343`), Theorem 3.1(i)–(iii) | [`Inequalities.lean`](Papers/arxiv_2107_07935/Inequalities.lean) | Scalar-multiple & stationary generator identities (`F((A + B)⁻¹ B) = A : B`), Theorem 3.1(i)–(iii) orthogonal projection, inverse-sum conjugate, and arbitrary real-power bounds with self- and `p = 1` reductions, and `Matrices` counterparts |
| Section 3 & Subsection 3.1 (`main.tex:345-383`), Eqs. (3)–(7) | [`Means.lean`](Papers/arxiv_2107_07935/Means.lean) | Eqs. (3)–(5) harmonic-mean power inequalities on `[0, 1]` & reverses on `[-1, 0]` / `[1, 2]`, Eq. (6) open conjecture predicates + `p = 1/2, 1` endpoint theorems (`hansen_harmonicMean_rpow_at_half`, `hansen_harmonicMean_rpow_at_one`), Subsection 3.1 power-mean chain `A : B < 2(A : B) ≤ (A + B)/2 ≤ M_p(A, B)` for `1 ≤ p`, `Matrices` counterparts, and `2 × 2` / `ℓ²` joint witnesses |
| Section 3 Eq. (6) (`p = 1/4`), Example 3.2 (`main.tex:365-404`), and Section 2 counterexamples | [`Counterexamples.lean`](Papers/arxiv_2107_07935/Counterexamples.lean) | Rational-certified `2 × 2` counterexample at `p = 1 / 4` (`not_harmonicMeanRpowConjectureAt_quarter_finTwo`), Example 3.2 counterexample to `A : B ≤ M_{1/2}(A, B)`, zero-dimensional sharpness checks, and Section 2 counterexamples |
| Statement discrepancies (`main.tex:102`, `main.tex:250, 259`) | `## Formalization Notes` | Formalization notes, compiling counterexamples, and amended statements |
