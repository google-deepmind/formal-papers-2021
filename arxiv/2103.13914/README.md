# Formalization of `arXiv:2103.13914v1`: *Fixed Point Theorems in M-distance Spaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko, *Fixed Point Theorems in M-distance Spaces* (`arXiv:2103.13914v1`, `article.tex`, submitted 2021-03-25), together with their compiling Lean 4 counterexamples on canonical carriers and the corresponding sharp amended theorems.

---

### 1. Section 4.1 (`arXiv:2103.13914v1`, `article.tex`, lines 655–667): Entourage-Intersection Distance on Separating Uniform Spaces

#### Source Claim

For a set $X$ with a separating uniform structure $\Phi$, Section 4.1 defines the reflexive relation monoid $M = \{A \subseteq X \times X : \Delta(X) \subseteq A\}$ with $\theta_M = \Delta(X)$, composition $A + B = A \circ B$, and inclusion order $\subseteq$. Given an arbitrary symmetric base $\mathcal{E}$ of entourages of $\Phi$, lines 655–667 set

$$
d_{X,M}(x, y) = \bigcap \{\varepsilon \in \mathcal{E} : (x, y) \in \varepsilon\}
$$

and state:
1. (lines 659 and 665) $(X, d_{X,M})$ is an $M$-metric space, deducing $d_{X,M}(x, z) \subseteq d_{X,M}(x, y) \circ d_{X,M}(y, z)$ solely from $(x, z) \in d_{X,M}(x, y) \circ d_{X,M}(y, z)$;
2. (line 667) $\mathcal{E}$ satisfies all conditions of Definition 12, so $N_{\mathcal{E}}(M)$-convergence in $(X, d_{X,M})$ coincides with convergence in the uniform topology.

#### Note

1. **Failure of the triangle inequality in $M$**: Because $d_{X,M}(x, y) \circ d_{X,M}(y, z)$ is a general reflexive relation in $M$ rather than a member of $\mathcal{E}$ (and need not even be symmetric), membership $(x, z) \in d_{X,M}(x, y) \circ d_{X,M}(y, z)$ does not imply that the intersection $d_{X,M}(x, z) = \bigcap \{\varepsilon \in \mathcal{E} : (x, z) \in \varepsilon\}$ is contained in $d_{X,M}(x, y) \circ d_{X,M}(y, z)$. On $X = \mathbb{R}$ with the standard Euclidean metric uniformity (non-discrete, separating, connected, and complete):
   - Taking $\mathcal{E} = \{U \in \Phi : U^{-1} = U\}$ to be the full family of symmetric entourages yields $d_{\mathbb{R},M}(x, y) = \Delta(\mathbb{R}) \cup \{(x, y), (y, x)\}$, for which $(2, 0) \in d_{\mathbb{R},M}(0, 2)$ whereas $(2, 0) \notin d_{\mathbb{R},M}(0, 1) \circ d_{\mathbb{R},M}(1, 2)$.
   - Taking the monotone one-parameter symmetric base $\mathcal{E} = \{W_r : r > 0\}$ with $W_r = \{|u - v| < r\}$ for $0 < r \le \tfrac{1}{2}$ and $W_r = \{|u - v| < r\} \cup \{(0, 1), (1, 0), (1, 2), (2, 1)\}$ for $r > \tfrac{1}{2}$ satisfies all conditions of Definition 12, yet $(10, 12) \in d_{\mathbb{R},M}(0, 2)$ while $(10, 12) \notin d_{\mathbb{R},M}(0, 1) \circ d_{\mathbb{R},M}(1, 2)$.
2. **Discrete separating uniformities**: When $\Phi$ is the discrete uniformity on a set $X$ with $|X| \ge 2$ (e.g. `Fin 2`, where $\Phi$ is separating and $M_+ \neq \{\theta_M\}$), $\Delta(X) \in \Phi$, so every symmetric base $\mathcal{E}$ of $\Phi$ contains $\Delta(X) = \theta_M$. This violates the requirement $\mathcal{E} \subseteq M_+ \setminus \{\theta_M\}$ of Definition 12 and causes $N_{\mathcal{E}}(M)$ to be empty.

#### Lean Counterexamples and Amended Statements (`UniformSpaces.lean`)

- **Counterexamples**:
  - `Papers.arxiv_2103_13914.fullSymmetricEntourage_real_counterexample`
  - `Papers.arxiv_2103_13914.perturbedBall_counterexample`
  - `Papers.arxiv_2103_13914.not_metricBallEntourage_triangle_puncturedReal`
  - `Papers.arxiv_2103_13914.discreteFinTwo_not_validEpsilonSet`
- **Amended theorems**:
  - For **every** non-discrete separating uniform space (`SetRel.id ∉ 𝓤 X`, `[T0Space X]`, `[Nonempty X]`) and **every** symmetric entourage base $\mathcal{E}$, $\mathcal{E}$ satisfies Definition 12 (`validEpsilonSet_liftEntourageBase`), $(X, d_{X,M})$ is unconditionally an **$FM$-distance space** (`uniformEntourageMDistance_isFMSpace`, even when the triangle inequality fails), and $N_{\mathcal{E}}(M)$-convergence and Cauchyness coincide with the uniform structure (`uniformEntourageMDistance_convergesTo_iff`, `uniformEntourageMDistance_isCauchySeq_iff`, `uniformEntourageMDistance_isComplete`).
  - For metric spaces with approximate midpoints — in particular every nontrivial real normed space — the open-ball entourage base upgrades $d_{X,M}$ to a genuine $M$-metric (`metricBallEntourageMMetric_of_midpoint`, `normedBallEntourageMMetric`).
  - Every separating uniform space (discrete or non-discrete) admits a genuine $M$-metric whose convergence, Cauchy sequences, and completeness agree with the uniform structure via its family of uniformly continuous pseudometrics (`gaugeMMetric`, `gaugeMMetric_convergesTo_iff`, `gaugeMMetric_isCauchySeq_iff`, `gaugeMMetric_isComplete`), establishing the metrization remark in Section 1 (`article.tex`, line 86) in full generality.

---

### 2. Section 4.2 (`arXiv:2103.13914v1`, `article.tex`, lines 676–689): Omitted Null-Sequence Continuity of $\lambda$ in $x = \Lambda(z, x)$

#### Source Claim

Given an $FM$-distance space $(X, d_{X,M})$, a set $Y$, and an operator $\Lambda : Y \times X \to X$, Section 4.2 assumes that $\lambda : M_+ \to M_+$ is non-decreasing, $d_{X,M}(\Lambda(z, x), \Lambda(z, y)) \le \lambda(d_{X,M}(x, y))$ for all $z \in Y$ and $x, y \in X$, and $\sum_{n=1}^\infty \lambda^n(d_{X,M}(x, y))$ is a Cauchy series, concluding by Theorem 1 that $x = \Lambda(z, x)$ has a unique solution obtained as the limit of $x_n = \Lambda(z, x_{n-1})$.

#### Note

In addition to omitting completeness of $(X, d_{X,M})$, the stated assumptions on $\lambda$ include Conditions (1) and (3) of $\mathcal{L}(N(M))$ (Definition 14, lines 397–405) while omitting Condition (2) ($\{u_n\} \in N(M) \implies \{\lambda(u_n)\} \in N(M)$). Unlike on $M = \mathbb{R}$ (where monotonicity and convergence of $\sum_{n=1}^\infty \lambda^n(t)$ force $\lim_{t \to 0^+} \lambda(t) = 0$), in general partially ordered monoids Condition (2) does not follow from Conditions (1) and (3), even on a non-empty **complete** $FM$-distance space when $\sum_{n=1}^\infty \lambda^n(\alpha)$ converges for every $\alpha \in M_+$:

- Let $X = \mathrm{Option}\ \mathbb{N}$ ($\mathbb{N} \cup \{\infty\}$), $M = \mathbb{R}^\mathbb{N}$ with pointwise addition, pointwise order, and coordinatewise null sequences $N(M)$, and define $d(m, n) = 2^{-\min(m,n)} e_0$ for $m \neq n$ in $\mathbb{N}$ and $d(m, \infty) = e_{m+1}$. Then $(X, d)$ is a non-empty complete $FM$-distance space in which $m \to \infty$.
- Let $\Lambda(z, m) = m + 1$ for $m \in \mathbb{N}$ and $\Lambda(z, \infty) = 0$, and set
  $$
  \lambda(\alpha) = \Bigl(\tfrac{1}{2}\max(0, \alpha_0) + \sup_{k \ge 1} \min(1, \max(0, \alpha_k))\Bigr) e_0.
  $$
  Then $\lambda$ is non-decreasing on $M_+$, $d(\Lambda(z, x), \Lambda(z, y)) \le \lambda(d(x, y))$ for all $x, y \in X$, and $\sum_{n=1}^\infty \lambda^n(\alpha)$ converges in $N(M)$ for every $\alpha \in M_+$ (since $\lambda(\alpha)$ is supported on coordinate $0$ and halves at every subsequent step), yet $x = \Lambda(z, x)$ has no solution in $X$.

#### Lean Counterexample and Amended Statements (`ParametricEquations.lean`)

- **Counterexample**: `Papers.arxiv_2103_13914.exists_complete_fmSpace_parametric_no_solution` (built from `optionNatMDistance_isFMSpace`, `optionNatMDistance_isComplete`, `optionNatMDistance_optionNatShift_le`, `supTailOp_isCauchySeries`, and `optionNatShift_no_solution`).
- **Amended theorems**:
  - Restoring completeness of $(X, d_{X,M})$ (`[Nonempty X]`) and $\lambda \in \mathcal{L}(N(M))$ (`IsContractionOp N lam`) yields unique solvability and Picard convergence from every initial point (`parametric_equation_existsUnique`, `parametric_equation_uniform_existsUnique`).
  - Alternatively, keeping only monotonicity of $\lambda$ on $M_+$ and Cauchy convergence of $\sum_{n=1}^\infty \lambda^n(d_{X,M}(x, y))$ while assuming orbital fixed-point continuity of $x \mapsto \Lambda(z, x)$ (as in Theorem 2) also yields unique solvability and Picard convergence (`parametric_equation_existsUnique_of_orbital_dist`).

## Source & Attribution

- **Title**: *Fixed Point Theorems in M-distance Spaces*
- **Author(s)**: Vladyslav Babenko, Vira Babenko, Oleg Kovalenko
- **Copyright**: Copyright © 2021 Vladyslav Babenko, Vira Babenko, Oleg Kovalenko (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2103.13914 (`arXiv:2103.13914v1`, submitted 2021-03-25; arXiv `math.FA` (2021))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_13914/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, lemmas, fixed-point theorems, examples, and integral-equation applications in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2103.13914v1` (`article.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Section 2.1–2.3 & Appendix A (`MDistanceSpaces.lean`)**: (possibly non-commutative) partially ordered monoids (`IsPartiallyOrderedMonoid`), upper and lower Riesz properties (`HasUpperRiesz`, `HasLowerRiesz`), null-sequence families (`NullSeqFamily`), ordered finite sums (`orderedSum`), convergent and Cauchy series, right-cancellative commutative monoid differences (`HasMonoidDiff`, `monoidDiff`) and Lemma 1, $M$-distance spaces (`MDistance`), Fréchet-Wilson and strong Fréchet-Wilson ($FM$) spaces, Lemmas 2–3, Remark 2, threshold families $\mathcal{E} \subseteq M_+ \setminus \{\theta_M\}$ (`ValidEpsilonSet`), $\mathcal{E}$-convergence (`epsilonNullSeqFamily`), and Lemmas 4–7 (including the Appendix A proofs of Lemmas 5 and 6).
- **Vahrameev–Babenko $L$-Spaces & Lebesgue Integration (`LSpaceIntegral.lean`)**: semi-linear metric spaces (`IsLSpace`) instantiated on real normed spaces and on the non-vector-space compact-interval metric space `NonemptyInterval ℝ`, the Lebesgue integral (`lspaceIntegral`, `parametricLSpaceIntegral`) for continuous $L$-space-valued functions on compact metric spaces with finite Borel measures (agreeing with Mathlib's Bochner integral on real Banach spaces), and Fubini iteration identities for continuous integral operators (`kernelOp`, `iteratedKernel`).
- **Section 2.4 (`Examples.lean`)**: $M$-metric spaces (`MMetric`), $K$-normed and Huang–Zhang solid cone metric spaces (`KNorm`, `coneMMetric`), the non-metric complete $FM$-distance spaces `piecewiseQuadDist` on $\mathbb{R}$ and `contMapPiecewiseMDistance` on $C(T, X)$, the Fréchet-Wilson non-$FM$ space `sqMDistance` ($(x - y)^2$, separated via harmonic partial sums), and all three Cartesian-product $FM$-distance constructions (`prodSumMDistance`, `prodSupMDistance`, `prodCoordMDistance`).
- **Section 3.1–3.3 (`ContractionTheorems.lean`)**: contraction operators $\mathcal{L}(N(M))$ (`IsContractionOp`, `IsConeContractionOp`), Theorem 1 (`general_contraction`), orbital continuity and Theorem 2 (`exists_fixedPt_of_orbitalContraction`, `existsUnique_fixedPt_of_strongContraction_of_orbital`), upper/lower/full order regularity (`MDistance.IsUpperRegular`, `MDistance.IsLowerRegular`, `MDistance.IsRegular`), Theorem 3 (`monotone_contraction_exists_fixedPt`, `monotone_contraction_unique_comparable`, `monotone_contraction_existsUnique_of_upperRiesz`), Theorem 4 (`monotone_orbital_contraction_exists_fixedPt`), mixed product partial orders $\preccurlyeq_{X,P}$ (`mixedLe`, `MixedTuple`), $\overline{\sigma}$-multiple fixed points (`sigmaLift`, `IsSigmaMultipleFixedPoint`), Theorem 5 (`multipleFixedPoint_*`), and Remark 4 (`multipleFixedPoint_sum_*`, `multipleFixedPoint_sup_*`).
- **Section 4.1 (`UniformSpaces.lean`)**: reflexive relation monoid (`RelContainsId`), symmetric entourage intersection distance (`uniformEntourageMDistance`), counterexamples to the universal triangle inequality and discrete-uniformity `ValidEpsilonSet` claims (documented in `## Formalization Notes`), repaired $FM$-distance and topological-equivalence theorems for every symmetric entourage base of a non-discrete separating uniform space, midpoint/normed open-ball `MMetric` upgrade, and universal gauge `MMetric` metrization (`gaugeMMetric`) of every separating uniform space.
- **Section 4.2 (`ParametricEquations.lean`)**: parametric equations $x = \Lambda(z, x)$, counterexample to fixed-point existence on a complete $FM$-space when $\lambda$ omits null-sequence preservation (documented in `## Formalization Notes`), amended Theorem 1 and Theorem 2 solvability theorems, $2 \times 2$ non-negative matrix Perron root (`perronRoot2`) identified with `spectralRadius ℝ A` and `spectralRadius ℂ`, the Zabrejko inequalities $a_z < 1$, $d_z < 1$, $b_z c_z < (1 - a_z)(1 - d_z)$ (`perronRoot2_lt_one_iff_zabrejko`), and large off-diagonal contraction witnesses ($b_z = 100$).
- **Section 4.3 (`FredholmEquations.lean`)**: nonlinear and linear Fredholm integral equations in $C(T, X)$ over complete $L$-spaces (`fredholmOp`, `IsFredholmSolution`, `fredholm_existsUnique`, `linearFredholm_existsUnique`) under iterated-kernel series convergence, together with concrete interval-valued witnesses on $T = [0, 1]$ and $X = \mathrm{NonemptyInterval}\ \mathbb{R}$ including $Q(t, s) = 3 t (1 - s)$ ($\|Q\|_\infty = 3 > 1$) whose iterated-kernel series converges geometrically.

## Module Mapping

| Source Section (`article.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2.1–§2.3 & Appendix A | Partially ordered monoids, null sequences, series, monoid differences, $M$-distances, Fréchet-Wilson & $FM$-spaces, $\mathcal{E}$-convergence, Lemmas 1–7 | [`MDistanceSpaces.lean`](Papers/arxiv_2103_13914/MDistanceSpaces.lean) |
| §1 (line 97), §2.4 (lines 370–375) & §4.3 | Vahrameev–Babenko $L$-spaces, normed & `NonemptyInterval ℝ` instances, $L$-space Lebesgue integral, iterated Fredholm kernels | [`LSpaceIntegral.lean`](Papers/arxiv_2103_13914/LSpaceIntegral.lean) |
| §2.4 | $M$-metrics, $K$-normed & cone metrics, non-metric $FM$-spaces, $(x - y)^2$ separation, product $FM$-spaces $d^\Sigma, d^\vee, d^m$ | [`Examples.lean`](Papers/arxiv_2103_13914/Examples.lean) |
| §3.1–§3.3 | Contraction operators $\mathcal{L}(N(M))$, orbital continuity, ordered regularity, mixed orders $\preccurlyeq_{X,P}$, Theorems 1–5 & Remark 4 | [`ContractionTheorems.lean`](Papers/arxiv_2103_13914/ContractionTheorems.lean) |
| §1 (line 86) & §4.1 | Separating uniform spaces, relation monoid, entourage distance, Note 1 counterexamples & repaired $FM$/$M$-metric theorems | [`UniformSpaces.lean`](Papers/arxiv_2103_13914/UniformSpaces.lean) |
| §4.2 | Equations $x = \Lambda(z, x)$, Note 2 counterexample, repaired solvability, $2 \times 2$ Zabrejko spectral-radius criterion | [`ParametricEquations.lean`](Papers/arxiv_2103_13914/ParametricEquations.lean) |
| §4.3 | Nonlinear & linear Fredholm integral equations in $C(T, X)$ over complete $L$-spaces and $[0, 1]$ interval-valued witnesses | [`FredholmEquations.lean`](Papers/arxiv_2103_13914/FredholmEquations.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_13914
lake exe axioms --module Papers.arxiv_2103_13914
```
