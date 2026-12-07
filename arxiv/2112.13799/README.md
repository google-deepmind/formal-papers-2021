# Minimal Fourier majorants in $L^p$ (`arXiv:2112.13799`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source version formalized: John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"*, `arXiv:2112.13799` (submitted 2021-12-27; manuscript date 2021-12-24; `main.tex`).

### 1. Rescaling Factor in the Proof of Lemma `\ref{th:norm}` (`main.tex` L1717–1756)

- **Location**: Section 2, proof of Lemma `\ref{th:norm}`, `main.tex` L1717–1756 (`arXiv:2112.13799`).
- **Note**: Assuming $0 < K_p(c) \neq 1$, the proof defines $c' = c / K_p(c)$ and $h' = K_p(c) h$, asserting $K_p(c') = 1$, $\|h'\|_{p'} = 1$, $F = K_p(c) J' = K_p(c)^{p'} J$, and $G = K_p(c)^{p/p'} h' = K_p(c)^p h$. However, for $r > 0$ a trigonometric polynomial $g$ belongs to $R(r c)$ if and only if $r g \in R(c)$ (since $\sum_n |r c(n)| \hat g(n) = \sum_n |c(n)| \widehat{r g}(n)$), so $\|g\|_{p'} = r^{-1} \|r g\|_{p'}$ and $K_p(r c) = r^{-1} K_p(c)$ (degree $-1$ homogeneity). Consequently:
  - $K_p(c / K_p(c)) = K_p(c)^2 \ne 1$ whenever $K_p(c) \neq 1$;
  - $h' = K_p(c) h$ satisfies $\sum_n |c'(n)| \widehat{h'}(n) = \sum_n |c(n)| \hat h(n)$ (and therefore belongs to $\overline{R(c')}^{L^{p'}}$ as an $L^{p'}$-norm minimizer, and to $R(c')$ when $h \in R(c)$), yet $\|h'\|_{p'} = K_p(c) \|h\|_{p'} = K_p(c)^2 = K_p(c') \ne 1$; instead, the unit-infimum rescaling is $c'' = K_p(c) \cdot c$, giving $K_p(c'') = 1$ with minimal-norm element $h'' = K_p(c)^{-1} h \in \overline{R(c'')}^{L^{p'}}$ (lying in $R(c'')$ when $h \in R(c)$) and $\|h''\|_{p'} = 1$;
  - starting from the normalized dual minimizer $J = |h|^{p'-1}\mathrm{sgn}(h)$ with $\|h\|_{p'} = K_p(c)$ (so $\|J\|_p = K_p(c)^{p'-1}$), the minimal partial majorant of $\check c$ in $L^p$ is $F = K_p(c)^{-p'} J$ (with $\|F\|_p = K_p(c)^{-1}$) and $G = K_p(c)^{-p} h$.
- **Lean Counterexample and Amended Statements**: See [`Errata.lean`](Papers/arxiv_2112_13799/Errata.lean):
  - `mem_rset_smul_iff`, `Kp_smul_pos`, and `norm_rescaling_repaired` prove the exact $-1$ homogeneity law $K_p(r c) = r^{-1} K_p(c)$ and unit-infimum rescaling $c'' = K_p(c) c$, $h'' = K_p(c)^{-1} h$.
  - `erratum_rescaling_counterexample` constructs an explicit constant-function witness on `AddCircle 1` with $j = 2$ ($p = 4/3$, $p' = 4$), $c(n) = 2\delta_{n,0}$, $K_p(c) = 1/2$, minimal $L^p$ partial majorant $F \equiv 2$, and minimizer $h \equiv 1/2 \in R(c)$, verifying $K_p(c') \neq 1$, $\|h'\|_{p'} \neq 1$, $K_p(c)^{p'} J \neq F$, and $K_p(c)^p h \neq G$.
  - `lemma_th_norm` in [`DualInfimum.lean`](Papers/arxiv_2112_13799/DualInfimum.lean) formalizes the lemma with the corrected exponent $K_p(c)^{-p'}$.

### 2. Norm Exponent in Section 5 Equality Display (`main.tex` L3673–3678)

- **Location**: Section 5, proof of the converse implication in the equality characterization of Theorem `\ref{th:Dual Norm Inequality}`, `main.tex` L3673–3678 (`arXiv:2112.13799`).
- **Note**: For $k \in L^{2j}$ ($j > 1$) and $f = \overline{k}^{j-1} k^j \in L^p$ ($p = 2j/(2j-1)$), the right-hand side of the display on L3677–3678 writes
  $$(\|f\|_{2j})^{2j} = \sum_n \hat f(n) \overline{\hat k(n)}.$$
  Because $f$ belongs to $L^p$ (and need not belong to $L^{2j}$ in general) while $\int f \overline{k} = \int |k|^{2j} = (\|k\|_{2j})^{2j} = (\|f\|_p)^p$, the left-hand norm power should be $(\|f\|_p)^p$ rather than $(\|f\|_{2j})^{2j}$. The stated equality fails even for trigonometric polynomials that are their own exact majorants.
- **Lean Counterexample and Amended Statement**: See [`Errata.lean`](Papers/arxiv_2112_13799/Errata.lean):
  - `eLpNorm_pow_conjPowFactor_eq` proves the amended identity $(\|f\|_p)^p = (\|k\|_{2j})^{2j} = \mathrm{Re}\sum_n \hat f(n)\overline{\hat k(n)}$.
  - `erratum_dualNormExponent_counterexample` verifies on `AddCircle 1` with $j = 2$ and $k(\theta) = 2 + e^{2\pi i \theta}$ (a trigonometric polynomial equal to its own exact majorant) that $f = \overline{k} k^2$ satisfies $\sum_n \hat f(n) \overline{\hat k(n)} = 33$ whereas $(\|f\|_4)^4 \neq 33$ (in fact $\|f\|_4 \ge 12$).
  - [`DualNormEquality.lean`](Papers/arxiv_2112_13799/DualNormEquality.lean) uses the corrected exponent $p = 2j/(2j-1)$ throughout.

## Source & Attribution

- **Title**: *Minimal Fourier majorants in $L^p$*
- **Author(s)**: John J. F. Fournier, Dean Vrecko
- **Copyright**: Copyright © 2021 John J. F. Fournier, Dean Vrecko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13799 (`arXiv:2112.13799v1`, submitted 2021-12-27; manuscript date 2021-12-24); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and numbered remarks in Sections 1–5 of `arXiv:2112.13799` (`main.tex`), formalized on `AddCircle T` (`0 < T`) with Haar probability measure `AddCircle.haarAddCircle` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no custom or external megatheorem axioms.

Two localized discrepancies in the source preprint (`main.tex` L1717–1756 and L3673–3678) are documented in `## Formalization Notes` and accompanied by compiling counterexamples and amended identities in [`Errata.lean`](Papers/arxiv_2112_13799/Errata.lean).

## Module Overview

All declarations live inside `namespace Papers.arxiv_2112_13799` and are re-exported from [`Papers/arxiv_2112_13799.lean`](Papers/arxiv_2112_13799/).

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2112_13799/Basic.lean) | Sec. 1, Sec. 2 | Special exponents $p = 2j/(2j-1)$, majorant predicates (`HasNonnegFourierCoeff`, `IsExactMajorant`, `IsTrigPoly`, `IsMinimalMajorant`), `powSign`, `LpPowDual`, `conjPowFactor`, `IsPConjugate`. |
| [`Projection.lean`](Papers/arxiv_2112_13799/Projection.lean) | Sec. 1, Sec. 2, Sec. 5 | Uniform-convex nearest-point projection, $L^p$ continuity of Fourier coefficients, existence and uniqueness of minimal Fourier majorants ($1 < p < \infty$), and complex Hölder equality. |
| [`IntroBounds.lean`](Papers/arxiv_2112_13799/IntroBounds.lean) | Sec. 1 | $L^2$, $L^{2j}$ ($j \ge 1$), $L^\infty$, and $L^1$ majorant bounds, $L^{2j}$ membership from Fourier majorization, and duality between lower and upper majorant properties. |
| [`VariationalDerivative.lean`](Papers/arxiv_2112_13799/VariationalDerivative.lean) | Sec. 2, Sec. 4 | Conjugate reflection `conjReflect` and the Hardy–Littlewood Gâteaux derivative of $\|h + r z_n\|_q^q$ at $r = 0$. |
| [`PartialMajorants.lean`](Papers/arxiv_2112_13799/PartialMajorants.lean) | Sec. 2, Sec. 4 | Partial majorants, dual infimum sets `RSet` and `Kp` (`\eqref{eq:Kp(c)}`), and the direct Section 4 variational proof of Corollary `\ref{th:classical}`. |
| [`DualInfimum.lean`](Papers/arxiv_2112_13799/DualInfimum.lean) | Sec. 2 | Lemma `\ref{th:norm}` (`lemma_th_norm`) and Corollary `\ref{th:classical}` (`corollary_th_classical`) via $K_p(c)$. |
| [`ConjPowContinuity.lean`](Papers/arxiv_2112_13799/ConjPowContinuity.lean) | Sec. 1, Sec. 3 | Frequency difference sums `sumCopiesDiff` (Remark L1050–1076) and quantitative $L^{2j} \to L^p$ Lipschitz continuity of `conjPowFactor j`. |
| [`ConjPowFourier.lean`](Papers/arxiv_2112_13799/ConjPowFourier.lean) | Sec. 3, Sec. 4 | Trigonometric-polynomial closure, Fourier support containment, preservation of `HasNonnegFourierCoeff`, positivity (`\eqref{eq:eFFhat}`), and slackness support deduction (`\eqref{eq:slack}`). |
| [`SpecialExponents.lean`](Papers/arxiv_2112_13799/SpecialExponents.lean) | Sec. 1, Sec. 3 | Remark `\ref{rm:VanishOnSupportOfG}`, Lemma `\ref{th:special}` (`lemma_th_special`), Theorem `\ref{th:trig-th}` (`theorem_trig_th`), and Corollary `\ref{th:supports}` (`corollary_th_supports`). |
| [`DGLPQAndSphere.lean`](Papers/arxiv_2112_13799/DGLPQAndSphere.lean) | Sec. 1, Sec. 4 | Relaxed DGLPQ dual problem `RSetTilde` / `KpTilde` (`KpTilde_eq_Kp`), generalized Parseval identity on $L^p \times L^{2j}$, and closed-sphere dual maximization (`sSup_sphere_eq_div_Kp`, Remark L1078–1100). |
| [`DualNormInequality.lean`](Papers/arxiv_2112_13799/DualNormInequality.lean) | Sec. 1, Sec. 5 | Theorem `\ref{th:Dual Norm Inequality}`, Corollaries `\ref{th:minimalconjugate}` and `\ref{th:ownmajorant}`, dual upper majorant bound (Remark L1102–1121), and $p$-conjugate characterizations. |
| [`SupportGrowthExamples.lean`](Papers/arxiv_2112_13799/SupportGrowthExamples.lean) | Sec. 5 | Strict Fourier support growth under `conjPowFactor`, non-minimality of 2- and 3-term trigonometric polynomials, and proper support containment of exact minorants. |
| [`DualNormEquality.lean`](Papers/arxiv_2112_13799/DualNormEquality.lean) | Sec. 1, Sec. 5 | Necessary and sufficient equality conditions in Theorem `\ref{th:Dual Norm Inequality}` (`theorem_dualNormInequality_eq_iff`, `theorem_dualNormInequality_eq_isPConjugate`). |
| [`HigherSidonCesaro.lean`](Papers/arxiv_2112_13799/HigherSidonCesaro.lean) | Sec. 5 | Multiplicity equivalence for $B_j$ sets (`isAddSidonOfOrder_iff_unique_coeff_mult`) and $L^2$ convergence of Cesàro means of $j$-th powers in $L^{2j}$. |
| [`HigherSidonNorms.lean`](Papers/arxiv_2112_13799/HigherSidonNorms.lean) | Sec. 5 | Characterization of equal $L^{2j}$ norm across all exact minorants via higher-order Sidon ($B_j$) sets (`forall_isExactMajorant_eLpNorm_eq_iff_isAddSidonOfOrder`), lacunary sufficient condition, and concrete exponential $B_j$ witnesses. |
| [`Errata.lean`](Papers/arxiv_2112_13799/Errata.lean) | Sec. 2, Sec. 5 | Scaling laws, amended identities, and explicit counterexamples on `AddCircle 1` for the two source discrepancies in `## Formalization Notes`. |
