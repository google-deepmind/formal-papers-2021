# Formalization of `arXiv:2107.08340v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Cocommutative $q$-cycle coalgebra structures on the dual of the
truncated polynomial algebra"* by Jorge Guccione, Juan José Guccione, and Christian Valqui
(`arXiv:2107.08340v1`). All declarations live in `namespace Papers.arxiv_2107_08340` and are
verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2107.08340v1`) during formalization in
Lean 4. All counterexamples, disproofs, and adjusted formulations below are formally verified under
standard Lean axioms in `Papers/arxiv_2107_08340/`.

---

### 1. Proposition 4.5 — Upper Summation Bound Typo (`main.tex:1713–1756`)

- **Location**: `main.tex:1719` (`\eqref{formula de coeficientes dependiendo de p111}`) and its
  derivation at `main.tex:1756` in Proposition 4.5 (``,
  `arXiv:2107.08340v1`).
- **Source statement**: For $i, j > 1$, the first sum on the right-hand side of the recurrence
  for $(i + j - 1)\mathfrak{p}_{11}^1\mathfrak{p}_{ij}^1$ is printed with upper limit
  $1 \le h \le j$:
  $$\sum_{\substack{a+b=j \\ 1 \le h \le j \\ (a, h) \ne (j, 1)}} \mathfrak{p}_{ia}^h\,\mathfrak{p}_{1b}^1\,\mathfrak{p}_{h1}^1.$$
- **Note**: The coefficient $\mathfrak{p}_{ia}^h$ can be nonzero up to $h = i$ (since
  $\mathfrak{p}_{ia}^h = 0$ only for $h > i$). When $i > j$, truncating the sum at $h \le j$
  omits all terms with $j < h \le i$.
- **Formally verified counterexample**:
  `Papers.arxiv_2107_08340.not_prop_4_5_literal_bound` in
  `Papers/arxiv_2107_08340/DegreeOneClassification.lean` evaluates the standard cycle coalgebra
  $\mathrm{SCC}(1 + x + x^3)$ on `TruncPolyDual K 4` over any field $K$ of characteristic $0$
  (in particular any algebraically closed field of characteristic $0$) at $(i, j) = (3, 2)$,
  where the omitted $h = 3$ term contributes $-12 \ne 0$.
- **Formalization**: Replace the upper summation limit $1 \le h \le j$ by $1 \le h \le i$. This
  amended identity is proved in
  `Papers.arxiv_2107_08340.structCoeff_rec_of_one_one_ne_zero`, and all downstream results in
  Section 4 (including Corollary 4.6, `Papers.arxiv_2107_08340.existsUnique_scc_equiv_of_one_one_ne_zero`)
  hold unconditionally on finite `TruncPolyDual K n`.

---

### 2. Section 5 — Finite-Truncation Failure & Non-Uniqueness in Corollary 5.7 (`main.tex:1970–2139`)

- **Location**: Propositions 5.3 (`main.tex:1970`), 5.4 (`main.tex:2017`), 5.5 (`main.tex:2042`),
  Theorem 5.6 (`main.tex:2073`), and Corollary 5.7 (`main.tex:2119`, `arXiv:2107.08340v1`).
- **Context**: While Lemma 5.1 (`main.tex:1900`) and Proposition 5.2 (`main.tex:1928`) hold
  unconditionally on every finite truncated dual coalgebra $C_n = \mathrm{TruncPolyDual}\ K\ n$
  (proved in `Papers.arxiv_2107_08340.structCoeff_diag_eq_zero_of_lt_v0`,
  `Papers.arxiv_2107_08340.structCoeff_diag_v0`, and
  `Papers.arxiv_2107_08340.structCoeff_zero_eq_delta`), the proofs of Propositions 5.3, 5.4,
  and 5.5, Theorem 5.6, and Corollary 5.7 evaluate the braid equations at indices $v_0 + d$ that can
  exceed $n - 1$ when $v_0 > 1$. On finite $C_n$ (without extending the structure constants to
  $C_{n + v_0 - 1}$ or to the untruncated coalgebra $C_\infty$), those boundary equations are
  absent and literal finite-$n$ versions of Propositions 5.3, 5.4, 5.5, Theorem 5.6, and
  Corollary 5.7 fail. Moreover, even for standard cycle coalgebras of degree $v_0 > 1$, the scaling
  automorphisms $f_\zeta$ for $v_0$-th roots of unity $\zeta$ preserve $\mathfrak{p}_{1,v_0}^1 = 1$
  while transforming $\mathfrak{p}_{1j}^1 \mapsto \zeta^{-j}\mathfrak{p}_{1j}^1$, so the standard
  cycle coalgebra $\mathrm{SCC}(f)$ in Corollary 5.7 is unique only for a fixed choice of
  $v_0$-th root $\lambda$ of $\mathfrak{p}_{1,v_0}^1$, not globally unique.
- **Formally verified counterexamples** (in `Papers/arxiv_2107_08340/HigherDegreeCounterexamples.lean`,
  with standing-hypothesis non-vacuity verified in
  `Papers.arxiv_2107_08340.section5_standing_hypotheses_nonvacuous`):
  1. **Proposition 5.3 & Corollary 5.7 (finite $C_3$, $v_0 = 2$)**:
     `Papers.arxiv_2107_08340.counterexSec5A` ($\mathfrak{p}_{10}^1 = 1$, $\mathfrak{p}_{11}^1 = 0$,
     $\mathfrak{p}_{12}^1 = 1$, $\mathfrak{p}_{21}^1 = 2$, $\mathfrak{p}_{22}^1 = 0$) is a genuine
     involutive cycle coalgebra on `TruncPolyDual K 3` (`isCycleCoalgebra_counterexSec5A`) with
     $\mathfrak{p}_{j0}^k = \delta_{kj}$ for all $j, k < 3$, yet $\mathfrak{p}_{21}^1 = 2 \ne 0$.
     This refutes literal finite-$n$ Proposition 5.3 over every field $K$ of characteristic $0$
     (in particular any algebraically closed field of characteristic $0$,
     `Papers.arxiv_2107_08340.disproof_prop_5_3_finite`) and literal finite-$n$ Corollary 5.7
     over the algebraically closed characteristic-0 field `AlgebraicClosure ℚ`
     (`Papers.arxiv_2107_08340.disproof_cor_5_7_finite` for scaling equivalences $f_\lambda$,
     and `Papers.arxiv_2107_08340.disproof_cor_5_7_finite_qCycleIso` for arbitrary $q$-cycle
     coalgebra isomorphisms `QCycleIso`).
  2. **Proposition 5.4 (finite $C_9$, $v_0 = 6$)**:
     `Papers.arxiv_2107_08340.counterexSec5C` (generated by $\mathfrak{p}_{10}^1 = 1$,
     $\mathfrak{p}_{16}^1 = 1$, $\mathfrak{p}_{43}^1 = 2$, and all other $\mathfrak{p}_{ij}^1 = 0$)
     is a genuine involutive cycle coalgebra on `TruncPolyDual K 9`
     (`isCycleCoalgebra_counterexSec5C`) with $\mathfrak{p}_{j0}^k = \delta_{kj}$ for all $j, k < 9$,
     yet $\mathfrak{p}_{8,6}^2 = 4 \ne 0 = 2\,\mathfrak{p}_{7,6}^1$. This refutes literal finite-$n$
     Proposition 5.4 over every field $K$ of characteristic $0$
     (`Papers.arxiv_2107_08340.disproof_prop_5_4_finite`).
  3. **Proposition 5.5 & Theorem 5.6 (finite $C_3$, $v_0 = 2$)**:
     `Papers.arxiv_2107_08340.counterexSec5B c` ($\mathfrak{p}_{10}^1 = 1$, $\mathfrak{p}_{11}^1 = 0$,
     $\mathfrak{p}_{12}^1 = 1$, $\mathfrak{p}_{21}^1 = 0$, $\mathfrak{p}_{22}^1 = c$) is a genuine
     involutive cycle coalgebra on `TruncPolyDual K 3` for every $c \in K$ satisfying
     Propositions 5.2, 5.3, and 5.4 (`counterexSec5B_prop_5_2`, `counterexSec5B_prop_5_3`,
     `counterexSec5B_prop_5_4`). Over every field $K$ of characteristic $0$ (in particular any
     algebraically closed field of characteristic $0$), at $c = 1$ one has
     $g(x)f'(x) \ne f(x)(f(x)^2 - 1)$ at degree $3$
     (`Papers.arxiv_2107_08340.disproof_prop_5_5_finite`), and `counterexSec5B K 0` vs.
     `counterexSec5B K 1` share identical $\{\mathfrak{p}_{1j}^1\}_{j \ge 0}$ yet differ
     (`Papers.arxiv_2107_08340.disproof_thm_5_6_finite` and
     `Papers.arxiv_2107_08340.counterexSec5B_one_ne_sccCoalgHom`).
  4. **Corollary 5.7 uniqueness ($v_0 = 2$, $n = 4$)**:
     On `TruncPolyDual (AlgebraicClosure ℚ) 4`, $f_1(x) = 1 + x^2 + x^3$ and
     $f_2(x) = 1 + x^2 - x^3$ produce distinct standard cycle coalgebras
     $\mathrm{SCC}(f_1) \ne \mathrm{SCC}(f_2)$ that are equivalent via the scaling isomorphism
     $f_{-1}$ (`Papers.arxiv_2107_08340.disproof_cor_5_7_uniqueness` and
     `Papers.arxiv_2107_08340.scaleCoalgHom_sccCoalgHom_of_pow_eq_one`).
- **Adjusted formulations** (proved in `Papers/arxiv_2107_08340/HigherDegreeInvolutive.lean` and
  `Papers/arxiv_2107_08340/HigherDegreeClassification.lean`):
  1. **Sharp finite-$n$ bounds**: `structCoeff_eq_zero_of_lt_v0_of_add_lt` ($i - k + v_0 < n$),
     `structCoeff_v0_eq_mul_of_add_lt` ($i - k + v_0 < n$), `coeff_g_mul_deriv_f_eq_of_lt`
     (up to degree $< n$), `structCoeff_rec_v0_of_add_lt` ($i - 1 + v_0 < n$), and
     `structCoeff_succ_rec_v0`.
  2. **Finite-$n$ extension to $C_N$ ($N \ge n + v_0 - 1$)**: If the structure constants on $C_n$
     extend to a `CycleStructUpTo N` with $N \ge n + v_0 - 1$, then Theorem 5.6 and Corollary 5.7
     hold verbatim (`eq_sccCoalgHom_of_extends_finite` and
     `exists_scc_equiv_of_extends_finite`, with uniqueness of $f$ given a fixed $v_0$-th root
     $\lambda$ of $\mathfrak{p}_{1,v_0}^1$).
  3. **Untruncated $C_\infty$ (`IsUntruncatedCycleStruct`)**: The entire Section 5 classification
     (Lemma 5.1 through Theorem 5.6 and Corollary 5.7, with uniqueness of $f$ for each fixed
     $v_0$-th root $\lambda$) holds unconditionally for untruncated cycle structures
     (`untrunc_diag_eq_zero_of_lt_v0`, `untrunc_diag_v0`, `untrunc_zero_eq_delta`,
     `untrunc_eq_zero_of_lt_v0`, `untrunc_v0_eq_mul`, `untrunc_g_mul_deriv_f_eq`,
     `untrunc_rec_v0`, `untrunc_succ_rec`, `untrunc_eq_sccCoeff`,
     `untrunc_scale_eq_sccCoeff_of_root`, `untrunc_scale_eq_sccCoeff`,
     `eq_sccCoalgHom_of_extends_untruncated`, `exists_scc_equiv_of_extends_untruncated`).

---

### 3. Corollary 6.2 — Root-of-Unity Bound for Uniqueness (`main.tex:2201–2213` & `main.tex:224–228`)

- **Location**: Corollary 6.2 (``,
  `main.tex:2201–2213`) and the summary table in the introduction (`main.tex:224–228`,
  `arXiv:2107.08340v1`).
- **Source statement**: Assumes $\lambda_1^k \ne 1$ for all $1 \le k < n$ (i.e., $0 < k < n$) and
  concludes that there is a unique $q$-cycle coalgebra on $C_n$ with $\mathfrak{p}_{i0}^1 = \lambda_i$
  and $\mathfrak{d}_{10}^1 = \mu$, satisfying $\mathfrak{p}_{ij}^k = \mathfrak{d}_{ij}^k = 0$ for
  all $j > 0$.
- **Note**: Applying Theorem 6.1 (``, `main.tex:2145`)
  to all pairs $(i, j)$ with $i, j < n$ requires ruling out $\lambda_1^k = 1$ up to
  $k = i + j - 1 \le 2n - 3$, i.e., $0 < k < 2n - 2$ ($s = 2n - 2$). While $0 < k < n$ suffices
  for **existence** of the diagonal $q$-cycle coalgebra (`isQCycleCoalgebra_diag_nonRoot`), it is
  insufficient for **uniqueness** or for vanishing of $\mathfrak{p}_{ij}^k$ with $j > 0$.
- **Formally verified counterexample**:
  `Papers.arxiv_2107_08340.corollary_nonRoot_literal_uniqueness_false` (general field with a
  primitive cube root of unity $\omega$, $\omega^2 + \omega + 1 = 0$) and
  `Papers.arxiv_2107_08340.corollary_nonRoot_literal_uniqueness_false_complex` (over $\mathbb{C}$)
  in `Papers/arxiv_2107_08340/NonRootClassification.lean`: on `TruncPolyDual ℂ 3` ($n = 3$),
  $\lambda_1 = \omega$ satisfies $\omega^k \ne 1$ for all $0 < k < 3$, yet the involutive cycle
  coalgebra `cubeRootCounterexampleP ω` has $\mathfrak{p}_{22}^1 = 1 \ne 0$, yielding two distinct
  $q$-cycle coalgebras with the same $(\lambda_i, \mu)$.
- **Formalization**: Strengthen the hypothesis to $\forall k,\ 0 < k < 2n - 2 \to \lambda_1^k \ne 1$,
  under which existence, uniqueness, and vanishing for $j > 0$ are proved in
  `Papers.arxiv_2107_08340.existsUnique_qCycleCoalgebra_of_not_root` (and its dual right-hand
  counterpart `Papers.arxiv_2107_08340.existsUnique_qCycleCoalgebra_of_right_not_root` for
  Remark 6.4).

## Source & Attribution

- **Title**: *Cocommutative q-cycle coalgebra structures on the dual of the truncated polynomial algebra*
- **Author(s)**: Jorge Guccione, Juan José Guccione, Christian Valqui
- **Copyright**: Copyright © 2021 Jorge Guccione, Juan José Guccione, Christian Valqui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08340 (`arXiv:2107.08340v1`); arXiv math.QA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every section (Sections 1–7) of `arXiv:2107.08340v1` is formalized on canonical `Mathlib` and
`TauCeti` carriers: cocommutative coalgebras `Coalgebra K C` / `Coalgebra.IsCocomm K C`,
coalgebra homomorphisms `CoalgHom` (`→ₗc[K]`) and equivalences `CoalgEquiv` (`≃ₗc[K]`), the
truncated polynomial algebra `TruncPolyAlg K n := AdjoinRoot (X ^ n)`, its convolution dual
coalgebra `TruncPolyDual K n := TauCeti.ConvolutionDual K (TruncPolyAlg K n)`, and univariate /
bivariate formal power series `PowerSeries K` and `MvPowerSeries (Fin 2) K`.

Three genuine source-paper discrepancies in `arXiv:2107.08340v1` were discovered, refuted by
formally verified counterexamples under standard Lean axioms, and repaired with sharp statements
(see `## Formalization Notes` for full details and line citations):

1. **Proposition 4.5 (`main.tex:1719, 1756`)**: The printed summation upper bound $1 \le h \le j$
   is refuted on `TruncPolyDual K 4` over every characteristic-$0$ field $K$ (including every
   algebraically closed field of characteristic $0$) by
   `Papers.arxiv_2107_08340.not_prop_4_5_literal_bound`; the sharp bound $1 \le h \le i$ is
   proved in `Papers.arxiv_2107_08340.structCoeff_rec_of_one_one_ne_zero`, and all downstream
   Section 4 results hold unconditionally on finite `TruncPolyDual K n`.
2. **Section 5 finite truncation (`main.tex:1970–2139`) & Corollary 5.7 uniqueness**: While
   Lemma 5.1 and Proposition 5.2 hold unconditionally on finite `TruncPolyDual K n`, the literal
   finite-$n$ statements of Propositions 5.3, 5.4, and 5.5, Theorem 5.6, and Corollary 5.7 fail on
   finite `TruncPolyDual K n` over every characteristic-$0$ field $K$ (including
   `AlgebraicClosure ℚ`) — at $n = 3, v_0 = 2$ for Propositions 5.3 & 5.5, Theorem 5.6, and
   Corollary 5.7, and at $n = 9, v_0 = 6$ for Proposition 5.4 (refuted by
   `Papers.arxiv_2107_08340.disproof_prop_5_3_finite`,
   `Papers.arxiv_2107_08340.disproof_prop_5_4_finite`,
   `Papers.arxiv_2107_08340.disproof_prop_5_5_finite`,
   `Papers.arxiv_2107_08340.disproof_thm_5_6_finite`,
   `Papers.arxiv_2107_08340.disproof_cor_5_7_finite`, and
   `Papers.arxiv_2107_08340.disproof_cor_5_7_finite_qCycleIso`; standing-hypothesis non-vacuity
   in `Papers.arxiv_2107_08340.section5_standing_hypotheses_nonvacuous`). Moreover, for
   $v_0 > 1$, scaling by a $v_0$-th root of unity produces distinct equivalent standard cycle
   coalgebras (`Papers.arxiv_2107_08340.disproof_cor_5_7_uniqueness`). Both the sharp finite-$n$
   bounds / $C_{n + v_0 - 1}$-extension classification and the full untruncated ($C_\infty$)
   Section 5 classification (with uniqueness of $f$ for each fixed $v_0$-th root $\lambda$) are
   proved in `HigherDegreeInvolutive.lean` and `HigherDegreeClassification.lean`.
3. **Corollary 6.2 (`main.tex:2201–2213`)**: The hypothesis $\lambda_1^k \ne 1$ for $0 < k < n$
   suffices for existence (`isQCycleCoalgebra_diag_nonRoot`), but uniqueness and vanishing for
   $j > 0$ require $0 < k < 2n - 2$. Refuted on `TruncPolyDual ℂ 3` by
   `Papers.arxiv_2107_08340.corollary_nonRoot_literal_uniqueness_false_complex`; the sharp
   amended theorem is proved in
   `Papers.arxiv_2107_08340.existsUnique_qCycleCoalgebra_of_not_root`.

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `BivariateSeries.lean` | Preliminaries | Bivariate power series, `braidSumR`, `SatisfiesBraidPolyEq`, bivariate exponential |
| `QCycleCoalgebra.lean` | Section 1 | Magma, $q$-magma, regular $q$-magma, $q$-cycle, and involutive cycle coalgebras |
| `QCycleBraidEquiv.lean` | Section 1 | Theorem 1.5 (equivalence with braided coalgebras), Remark 1.7, `QCycleIso` |
| `TruncatedPolyDual.lean` | Section 1.1 | `TruncPolyAlg`, `TruncPolyDual`, structure constants, Lemma 1.10, Propositions 1.14–1.15 |
| `TruncatedPolySolutions.lean` | Section 2 | Propositions 2.1–2.3 (braid equations in coordinates), Remarks 2.4–2.5, scaling `scaleCoalgHom` |
| `StandardCycleGenerating.lean` | Section 3 | `IsStandardParamSeries`, generating series `sccSmallG`, `sccGSeq`, `sccBigG`, `sccCoeff`, Lemma 3.1, Remark 3.9 |
| `StandardCycleOperators.lean` | Section 3.1 | Differential operators $\partial_x, \partial_y$ and recursion identities |
| `StandardCycleTildeOperators.lean` | Section 3.1 | Tilde differential operators and polynomial sequence `sccPSeq` |
| `StandardCycleComposition.lean` | Section 3.2 | Bivariate power-series substitution and composition identities |
| `StandardCycleSeriesT.lean` | Section 3.2 | Auxiliary series $T(x, y)$ and PDE characterization |
| `StandardCycleTheorem.lean` | Section 3.2 | Proposition 3.30, Corollary 3.31, Theorem 3.2 (braid equations for `sccCoeff`) |
| `StandardCycleCoalgebra.lean` | Section 3 | Corollary 3.3, Definition 3.4 (`sccCoalgHom` = $\mathrm{SCC}(f)$), sharp truncation congruence |
| `DegreeOneClassification.lean` | Section 4 | Propositions 4.1–4.3, Theorem 4.4, Proposition 4.5 (adjusted formulation + counterexample), Corollary 4.6 |
| `DegreeOneExamples.lean` | Section 4 | Example 4.7 (all-ones parameters), Example 4.8 (vanishing parameters), Remark 4.9 |
| `HigherDegreeInvolutive.lean` | Section 5 | `CycleStructUpTo`, `IsUntruncatedCycleStruct`, Lemma 5.1, unconditional finite-$n$ Proposition 5.2, Propositions 5.3–5.5 |
| `HigherDegreeClassification.lean` | Section 5 | Theorem 5.6 and Corollary 5.7 (finite-$n$ $C_{n+v_0-1}$-extension and untruncated $C_\infty$ forms) |
| `HigherDegreeCounterexamples.lean` | Section 5 | Finite-$n$ disproofs of Propositions 5.3, 5.4 & 5.5, Theorem 5.6, Corollary 5.7, uniqueness disproof, and non-vacuity |
| `NonRootClassification.lean` | Section 6 | Theorem 6.1, Corollary 6.2 (adjusted formulation + `n = 3` cube-root counterexample), Remarks 6.3–6.4 |
| `SpecialExamples.lean` | Section 7 | Proposition 7.1, Examples 7.2–7.4, Remark 7.5 (independence of the three standard conditions) |
| `Papers/arxiv_2107_08340.lean` | Umbrella | Re-exports all 19 submodules |
