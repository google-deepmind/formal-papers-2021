# Formalization of `arXiv:2103.14893`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled source `main.tex`
(`arXiv:2103.14893`, Biswas--Maity--Banerjee, *On transcendental meromorphic solutions of certain
types of differential equations*). Each discrepancy below has a compiling counterexample on
canonical carriers in `Papers/arxiv_2103_14893/ErrataCounterexamples.lean`.

### 1. Theorem 2.1 `(IB)` — Index-Rearrangement Equation and Quantifier on `\mathcal{A}_0`
- **Source location**: `main.tex`, Theorem 2.1 `(IB)` (line 138; proof lines 292--297).
- **Note**:
  1. The text states: *"if we rearrange $\{1,2,\ldots,k\}$ to $\{\tau_0,\tau_1,\ldots,\tau_{k-1}\}$
     such that $p_i(z)e^{\alpha_i(z)}=p_{\tau_{i-1}}(z)e^{\alpha_{\tau_{i-1}}(z)}$ for
     $i=1,2,\ldots,k$"*. Because the terms $p_i e^{\alpha_i}$ are linearly independent when
     $\deg(\alpha_i - \alpha_j) \ge 1$ ($i \neq j$), the condition
     $p_i e^{\alpha_i} = p_{\tau_{i-1}} e^{\alpha_{\tau_{i-1}}}$ forces $\tau_{i-1} = i$ for
     every $i$, preventing any nontrivial permutation of the right-hand side terms (the intended
     statement is that there exists a permutation $\tau$ of $\{1,\dots,k\}$ reordering the sum).
  2. The conclusion writes *"$\mathcal{A}_0$ is any constant"* instead of *"there exists a
     constant $\mathcal{A}_0 \in \mathbb{C}$"*.
- **Counterexample**: `Papers.arxiv_2103_14893.erratum_IB_counterexample` (`ErrataCounterexamples.lean`)
  swaps the two right-hand side exponential terms in `example_IB_k2_n4` (`k = 2, n = 4`,
  `f(z) = (z / (z + 1)) exp(z^2 + 2)`). All hypotheses of `(IB)` remain satisfied, yet the
  condition $p_i e^{\alpha_i} = p_{\tau_{i-1}} e^{\alpha_{\tau_{i-1}}}$ forces $\tau(0) = 0$ and
  fails (even with $\exists \mathcal{A}_0$).
- **Amended formalization**: `Papers.arxiv_2103_14893.theorem21_IB` (`CaseZero.lean`)
  quantifies existentially over `τ : Equiv.Perm (Fin k)` and `A₀ : ℂ`, matching `(n, σ)` to the
  permuted terms, and proves it directly for all `k ≥ 2`.

### 2. Theorem 2.1 `(IIB)(ii)` — Missing Swap of `p_1` and `p_2`
- **Source location**: `main.tex`, Theorem 2.1 `(IIB)(ii)` (line 150; proof line 324).
- **Note**: In branch `(ii)`, where $n P = \alpha_2 + \tilde{\mathcal{B}}_1$ and
  $(n - 1) P = \alpha_1 + \tilde{\mathcal{B}}_2$ (so $\alpha'_1 / \alpha'_2 = (n-1)/n$), the
  coefficient identities are written identically to branch `(i)` as
  $q^n = e^{-\tilde{\mathcal{B}}_1} p_1$ and $a q^{n-2}(q' + qP') = e^{-\tilde{\mathcal{B}}_2} p_2$,
  rather than swapping $p_1$ and $p_2$ to
  $q^n = e^{-\tilde{\mathcal{B}}_1} p_2$ and $a q^{n-2}(q' + qP') = e^{-\tilde{\mathcal{B}}_2} p_1$.
- **Counterexample**: `Papers.arxiv_2103_14893.erratum_IIB_counterexample`
  (`ErrataCounterexamples.lean`) takes `f(z) = z exp z` solving
  `f^6 + f^4 f' = z^4(z+1) e^{5z} + z^6 e^{6z}` (`k = 2, n = 6, a = 1, P_d = 0`), satisfying all
  hypotheses of `(IIB)`, yet falsifying both verbatim branches `(i)` and `(ii)`.
- **Amended formalization**: `Papers.arxiv_2103_14893.theorem21_IIB` (`CaseNonzero.lean`)
  properly swaps `p 0` and `p 1` in branch `(ii)`.

### 3. Theorem 2.1 `(IIC)` — Identity-Forcing Rearrangement Condition and Quantifier on `\mathcal{C}_\mu, \mathcal{C}_\nu`
- **Source location**: `main.tex`, Theorem 2.1 `(IIC)` (line 156; proof lines 354--359).
- **Note**: Analogously to `(IB)`, the statement requires
  $p_1 e^{\alpha_1} = p_\mu e^{\alpha_\mu}$, $p_2 e^{\alpha_2} = p_\nu e^{\alpha_\nu}$, and
  $p_i e^{\alpha_i} = p_{\kappa_{i-2}} e^{\alpha_{\kappa_{i-2}}}$ ($i \ge 3$), which forces
  $\mu = 1, \nu = 2, \kappa_{i-2} = i$ under $\deg(\alpha_i - \alpha_j) \ge 1$, and writes
  *"where $\mathcal{C}_\mu, \mathcal{C}_\nu$ are any constants"* instead of existential constants.
- **Counterexample**: `Papers.arxiv_2103_14893.erratum_IIC_counterexample`
  (`ErrataCounterexamples.lean`) cyclically permutes the three right-hand side terms in
  `example_IIC_k3_n7` (`k = 3, n = 7, a = 1, f(z) = exp(2z/7)`), satisfying all hypotheses of `(IIC)`
  while forcing $\mu = 1$ and yielding $2 = 2/7$.
- **Amended formalization**: `Papers.arxiv_2103_14893.theorem21_IIC` (`CaseNonzero.lean`)
  quantifies existentially over `τ : Equiv.Perm (Fin k)` and constants `Cμ Cν : ℂ`.

### 4. Lemma 3.3 (Quoted Borel Theorem) — Omitted Growth Hypothesis on Individual Exponents `g_j`
- **Source location**: `main.tex`, Lemma 3.3 (lines 194--195), citing Yang--Yi (2003).
- **Note**: The quoted statement assumes that $a_j$ have order $\le \rho$ and that pairwise
  differences $g_k - g_j$ ($k \neq j$) are transcendental or polynomials of degree $> \rho$, omitting
  the condition that each individual $g_j$ itself is also transcendental or a polynomial of degree
  $> \rho$ (equivalently adding the auxiliary exponent $g_0 = 0$).
- **Counterexample**: `Papers.arxiv_2103_14893.erratum_lemma33_counterexample`
  (`ErrataCounterexamples.lean`, backed by `ValueDistribution.not_borel_of_constant_exponent` in
  `PaperLib.Analysis.Nevanlinna.BorelTheorem`) exhibits `n = 2, ρ = 0` with
  `a₀ = 1`, `a = ![1, 0]`, `g = ![0, id]`: `1 * exp 0 + 0 * exp z = 1`, where `g 0 - g 1 = -z`
  has degree `1 > 0`, yet `a₀ ≠ 0`.
- **Amended formalization**: `ValueDistribution.borel_linear_combination_eq_zero_of_meromorphic` and
  `Complex.borel_linear_combination_eq_zero` (`PaperLib/Analysis/Nevanlinna/BorelTheorem.lean`)
  explicitly require the degree/transcendence condition for every individual `g j` as well as every
  difference `g j - g k` (`j ≠ k`).

### 5. Theorem D (Quoted Zhang 2018 Result) — Strict Bound `1 ≤ t < d` vs `1 ≤ t ≤ d`
- **Source location**: `main.tex`, Theorem D (`lines 92--95`) and
  proof of Theorem 2.1 `(IB)` (`line 211`, invoking Theorem D for `k = 2`).
- **Note**: Quoted Theorem D states $1 \le t < d$ (strict inequality) instead of $1 \le t \le d$.
  At `d = 1`, the interval $1 \le t < 1$ is empty, whereas Example 2.2 (`main.tex` lines 167--168,
  `example_IB_k2_n4`) has `k = 2, n = 4, d = 1` and $\alpha'_1 / \alpha'_2 = 4 = n / 1$ ($t = 1 = d$).
  Additionally, the proof line `line 211` defers the `k = 2` case of `(IB)` to Theorem D.
- **Counterexample**: `Papers.arxiv_2103_14893.erratum_theoremD_counterexample`
  (`ErrataCounterexamples.lean`) shows `example_IB_k2_n4` satisfies all hypotheses of Theorem D at
  `n = 4, d = 1`, yet neither $\alpha'_1 / \alpha'_2 = 1$ nor $1 \le t < 1$ holds.
- **Amended formalization**: `Papers.arxiv_2103_14893.theorem21_IB` (`CaseZero.lean`) proves
  `(IB)` directly and uniformly for all `k ≥ 2` (including `k = 2`) without invoking Theorem D, and
  explicitly records the sharp bound `1 ≤ σ i ≤ P.totalDegree`.

### 6. Lemma 3.1 (Clunie's Lemma) — Coefficient Growth Condition in the Finite-Order Clause
- **Source location**: `main.tex`, Lemma 3.1 (line 189).
- **Note**: The final sentence of Lemma 3.1 states that if $f$ has finite order, then
  $m(r, P(z, f)) = O(\log r)$ as $r \to \infty$ when the coefficients of $P(z, f)$ and $Q(z, f)$
  are small meromorphic functions of $f$. For arbitrary small-function coefficients (even of finite
  order), $m(r, P(z, f))$ need only be $o(T(r, f))$ outside an exceptional set of zero upper
  density (`IsSmallError`), and need not be $O(\log r)$; the $O(\log r)$ bound holds when the
  coefficients themselves satisfy $m(r, a) = O(\log r)$ (for instance, rational functions, matching
  all applications in Section 4).
- **Counterexample**: `ValueDistribution.clunie_sharpness_cexp_sq`
  (`PaperLib.Analysis.Nevanlinna.Clunie`) exhibits a finite-order solution $f(z) = e^{z^2}$ with
  small-function coefficients of finite order where $m(r, P(z, f)) \neq O(\log r)$.
- **Formalization**: `ValueDistribution.proximity_isSmallError_of_pow_mul_eq_diffPoly` handles
  general small-function coefficients, while
  `ValueDistribution.isBigO_proximity_log_of_pow_mul_eq_ratDiffPoly_finiteOrder` establishes the
  $O(\log r)$ proximity bound for finite-order solutions with rational (or $O(\log r)$-proximity)
  coefficients.

## Source & Attribution

- **Title**: *On transcendental meromorphic solutions of certain types of differential equations*
- **Author(s)**: Tania Biswas, Sayantan Maity, Abhijit Banerjee
- **Copyright**: Copyright © 2021 Tania Biswas, Sayantan Maity, Abhijit Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14893 (`arXiv:2103.14893v2`); Bulletin of the Korean Mathematical Society (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are AI-generated mathematical formalizations adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, structural reductions, main classification theorems,
corollary, and concrete examples in `main.tex` (`arXiv:2103.14893`)
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axiomatized pillars:

- **Equation (2.1) (`f^n + a f^{n-2} f' + P_d(z, f) = ∑_{i=1}^k p_i(z) e^{α_i(z)}`)**: formalized
  on canonical complex rational functions (`RatFunc ℂ`, `ValueDistribution.evalRatFunc`), differential
  polynomials (`MvPolynomial ℕ (RatFunc ℂ)`, `ValueDistribution.evalRatDiffPoly`), and Nevanlinna
  growth/counting API (`ValueDistribution.IsTranscendental`, `IsFiniteNevanlinnaOrder`).
- **Section 3 Prerequisites (proved unconditionally under standard Lean axioms)**:
  - `Lemma 3.1` (Clunie's lemma): `PaperLib.Analysis.Nevanlinna.Clunie`.
  - `Lemma 3.2` (Cramer's rule): `Matrix.mulVec_cramer` from `Mathlib`, combined with
    nonvanishing of the Wronskian matrix `wronskianRatMatrix`.
  - `Lemma 3.3` (Borel's linear independence theorem, with the individual-exponent hypothesis
    restored): `PaperLib.Analysis.Nevanlinna.BorelTheorem`.
  - `Lemma 3.4` (Hadamard factorization for finite-order meromorphic functions):
    `PaperLib.Analysis.Nevanlinna.MeromorphicHadamard`.
- **Main Results (Theorem 2.1 and Corollary)**:
  - Case `a = 0`: `theorem21_IA` (`k = 1, n ≥ 2`), repaired `theorem21_IB` (`k ≥ 2, n ≥ k + 2`),
    and `corollary_theoremF` (recovering Theorem F of Chen--Lian at `k = 3, n ≥ 5`, bypassing the
    strict-inequality typo in quoted Theorem D).
  - Case `a ≠ 0`: `theorem21_IIA` (`k = 1, n ≥ 5`, nonexistence), repaired `theorem21_IIB`
    (`k = 2, n ≥ 6`), and repaired `theorem21_IIC` (`k ≥ 3, n ≥ k + 4`).
- **Examples & Statement Notes**: all 8 concrete examples (including the refutation of Theorem E,
  positive witnesses for `(IB)`, `(IIB)`, `(IIC)`, and sharpness examples for `d ≤ n - k - 1`,
  `n ≥ k + 2`, and `d ≤ n - k - 3`) are verified in `Examples.lean`. Amended statement
  formulations in `Theorem 2.1 (IB)`, `(IIB)(ii)`, `(IIC)`, `Lemma 3.3`, and `Theorem D` are
  documented with compiling counterexamples in `## Formalization Notes` and
  `Papers/arxiv_2103_14893/ErrataCounterexamples.lean`. Background literature theorems `Theorem A`,
  `Theorem B`, `Theorem C` and Li's open question at `d = n - 1` (Section 2) are historical context
  not proved in the paper.

## Module Map

- `Papers/arxiv_2103_14893.lean`: root umbrella importing all modules below.
- `Papers/arxiv_2103_14893/Defs.lean`: `expRatSum`, `lhsTerm`, `leadingDiffPoly`, `satisfiesEq21`,
  `HasFinitePoles`, `HasNonConstDistinctExps`, `HasRationalDerivRatio`, and
  `ratFuncDeriv_add_mul_poly_deriv_ne_zero`.
- `Papers/arxiv_2103_14893/Elimination.lean`: `wCoeff`, `wronskianRatMatrix`, and
  `exists_cramer_ode_of_wronskian_ne_zero`.
- `Papers/arxiv_2103_14893/ZeroFiniteness.lean`: `powDerivFactor`,
  `isRationalFunction_of_finite_poles_proximity_isBigO_log`, and `finite_zeros_of_leading_ode`.
- `Papers/arxiv_2103_14893/Growth.lean`: `isRationalFunction_lhsTerm`,
  `isFiniteNevanlinnaOrder_of_satisfiesEq21`, and
  `exists_exp_poly_eq_of_eq_evalRatFunc_mul_cexp_poly`.
- `Papers/arxiv_2103_14893/Lemmas.lean`: `isTranscendental_of_satisfiesEq21`,
  `wronskianRatMatrix_det_ne_zero_of_nonConstDistinctExps`, `exists_cramer_ode_of_satisfiesEq21`,
  `finite_zeros_of_satisfiesEq21`, and `exists_evalRatFunc_mul_cexp_poly_of_satisfiesEq21`.
- `Papers/arxiv_2103_14893/CaseZero.lean`: `theorem21_IA`, `theorem21_IB`, and
  `corollary_theoremF`.
- `Papers/arxiv_2103_14893/CaseNonzero.lean`: `theorem21_IIA`, `theorem21_IIB`, and
  `theorem21_IIC`.
- `Papers/arxiv_2103_14893/Examples.lean`: all 8 paper examples and joint non-vacuity witnesses for
  `theorem21_IA` and `corollary_theoremF`.
- `Papers/arxiv_2103_14893/ErrataCounterexamples.lean`: compiling counterexamples for all 5
  statement discrepancies documented in `## Formalization Notes`.

Supporting reusable library modules added in `PaperLib/`:

- `PaperLib.Analysis.Nevanlinna.MeromorphicHadamard`
- `PaperLib.Analysis.Nevanlinna.Clunie`
- `PaperLib.Analysis.Nevanlinna.BorelTheorem`
