# Formalization of `arXiv:2102.07609v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Pavel Shvartsman,
*On the Core of a Low Dimensional Set-Valued Mapping* (*Rev. Mat. Iberoam.*, 2022,
`arXiv:2102.07609v2`), from
`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`.

## Source & Attribution

- **Title**: *On the core of a low dimensional set-valued mapping*
- **Author(s)**: Pavel Shvartsman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.07609 (`arXiv:2102.07609v2`, compiled from `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`); DOI: https://doi.org/10.4171/rmi/1334; *Revista Matemática Iberoamericana* (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper declarations live strictly inside `namespace Papers.arxiv_2102_07609` and reuse the
shared `PaperLib` foundations in `PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection`
and `PaperLib.Analysis.LipschitzSelection.{Defs,Extension,Conjectures,SegmentSelector,FinitenessPrinciple}`:

- [`Papers/arxiv_2102_07609/Section1.lean`](Papers/arxiv_2102_07609/Section1.lean): transparent 1-to-1 recalls of Section 1 definitions (Eq. `(1.1)`, Definition 1.3, Eq. `(1.2)`, Definition 1.6), monotonicity and selection invariance (Eq. `(1.4)`), Conjectures 1.8 and 1.12, stabilization characterization (Eq. `(1.13)`), norm-equivalence invariance (Remark 1.11), background Finiteness Principle (Theorem 1.2) and Claim 1.4, and Lipschitz extension constants (Definition 3.1, Remark 3.2, including exact `= 1` evaluations for $\mathbb{R}$, $\ell_\infty^\iota$, and Kirszbraun subspaces).
- [`Papers/arxiv_2102_07609/Section2Squareness.lean`](Papers/arxiv_2102_07609/Section2Squareness.lean): modulus of squareness (Eqs. `(2.1)`–`(2.2)`), general Banach bound (Eqs. `(2.3)`–`(2.4)`), Hilbert upper bound and `2 ≤ rank X` equality (Eqs. `(2.5)` and `(2.21)`), and 1D Euclidean disproofs (`modulusOfSquareness_real_half_ne_hilbertSquarenessBound`, `not_forall_modulusOfSquareness_eq_hilbertSquarenessBound`).
- [`Papers/arxiv_2102_07609/Section2BallInter.lean`](Papers/arxiv_2102_07609/Section2BallInter.lean): Przesławski–Yost theorem (Theorem 2.1), ball-intersection Hausdorff bounds (Proposition 2.2), Minkowski inclusions (Theorem 2.3), tightened $L = 3$ Hilbert factor $5/2$, and $\ell_\infty^2$ sharpness counterexample (Remark 2.4).
- [`Papers/arxiv_2102_07609/Section2Helly.lean`](Papers/arxiv_2102_07609/Section2Helly.lean): two-dimensional Helly's theorem (Theorem 2.5) and two-dimensional three-set inclusions (Proposition 2.6).
- [`Papers/arxiv_2102_07609/Section3TreeOrbit.lean`](Papers/arxiv_2102_07609/Section3TreeOrbit.lean): Claim 3.3, Lemmas 3.4, 3.5, 3.6, 3.9, and Proposition 3.8.
- [`Papers/arxiv_2102_07609/Section3Main.lean`](Papers/arxiv_2102_07609/Section3Main.lean): Proposition 3.10, Theorem 1.9 (general Banach Eq. `(1.5)` and Hilbert Eq. `(1.9)` forms parameterized by $0 < \lambda_1$ and $e(\mathfrak{M}, X) \le \lambda_1$), and disproofs for `(1, 3, 25)` in Eq. `(1.9)` and $\lambda_1 = 0$ in Theorem 1.9.
- [`Papers/arxiv_2102_07609/Section3Specializations.lean`](Papers/arxiv_2102_07609/Section3Specializations.lean): concrete two-dimensional Banach `(4/3, 4, 100)` specialization (via Chalmers–Lewicki, proved under standard Lean axioms in `PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection`), $\mathcal{K}(X)$ wrapper (`isGammaCore_iteratedBalancedRefinement_two_banach_compactConvexFinDim`), two-dimensional Hilbert `(4/π, 12/π, 38)` core and stabilization (via Grünbaum–Rieffel), Kirszbraun `(1, 3, 25)` core, stabilization, and `50`-Lipschitz Finiteness Principle, stabilization (Eq. `(1.14)`), resolutions of Conjectures 1.8 and 1.12, and recovery of the 2D Finiteness Principle (Eq. `(1.12)`).
- [`Papers/arxiv_2102_07609/Section4Helly.lean`](Papers/arxiv_2102_07609/Section4Helly.lean): 1D Helly theorem (Theorem 4.1), Proposition 4.2, and Lemmas 4.4 and 4.5.
- [`Papers/arxiv_2102_07609/Section4Main.lean`](Papers/arxiv_2102_07609/Section4Main.lean): Lemma 4.6, Propositions 4.7 and 4.8, Theorem 1.10 for $\mathcal{K}_1(X)$ in arbitrary (possibly infinite-dimensional) real normed and inner product spaces (including `(1, 3, 15)` Banach and `(1, 3, 10)` Hilbert cores and stabilizations, conjecture resolutions for `1 < Module.rank ℝ X`, and 1D Finiteness Principles).
- [`Papers/arxiv_2102_07609/Section5Real.lean`](Papers/arxiv_2102_07609/Section5Real.lean): 1D real Helly theorem (Lemma 5.2), repaired Proposition 5.1 (both in $\mathbb{R}$ and in any 1-dimensional real normed space), stabilization, the $\gamma < \lambda_1$ disproofs, and unconditional global closure of Conjecture 1.8 (`balancedRefinementCoreConjecture_one`), Conjecture 1.12 (`balancedRefinementStabilizationConjecture_one`), and the 1D Finiteness Principle (`hasFinitenessPrinciple_one`) across all real normed/Banach spaces.
- [`Papers/arxiv_2102_07609/Section5RectHull.lean`](Papers/arxiv_2102_07609/Section5RectHull.lean): axis-aligned rectangular hulls (Definition 5.3, Eq. `(5.6)`) and Lemma 5.4.
- [`Papers/arxiv_2102_07609/Section5LInf.lean`](Papers/arxiv_2102_07609/Section5LInf.lean): Lemma 5.7, refined $\ell_\infty^2$ Theorem 5.5 (`(1, 3, 15)` core and stabilization), conjecture resolutions, and $60$-Lipschitz Finiteness Principle in $\ell_\infty^2$.
- [`Papers/arxiv_2102_07609/Witnesses.lean`](Papers/arxiv_2102_07609/Witnesses.lean): unconditional joint intended-domain non-vacuity witnesses for Theorem 1.10 (infinite-dimensional $\ell^2(\mathbb{N})$), Theorem 5.5 and 2D Banach Theorem 1.9 ($\ell_\infty^2$), 2D Euclidean/Kirszbraun Theorem 1.9 ($\mathbb{R}^2$), and Proposition 5.1 ($\mathbb{R}$).

## Conditional Hypotheses

- `Metric.BalancedRefinementCoreConjectureFor` / `Metric.BalancedRefinementCoreConjecture` (Conjecture 1.8) and `Metric.BalancedRefinementStabilizationConjectureFor` / `Metric.BalancedRefinementStabilizationConjecture` (Conjecture 1.12): open conjecture `Prop` predicates defined in `PaperLib.Analysis.LipschitzSelection.Conjectures`, recalled in `Section1.lean`, proved equivalent, and established unconditionally in all cases proved by the paper ($m = 0$; $m = 1$ globally across all real Banach spaces in `balancedRefinementCoreConjecture_one` and `balancedRefinementStabilizationConjecture_one`; and $m = 2$ on $\ell_\infty^2$, 2D Hilbert spaces, and arbitrary 2D Banach spaces).

## Formalization Notes

Four minor repairable statement-level divergences in `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex` (`arXiv:2102.07609v2`) were identified, disproved under standard Lean axioms, and sharply repaired with all downstream consequences proved:

1. **Algebraic evaluation of Eq. `(1.9)` at $(\lambda_1, \lambda_2, \gamma) = (1, 3, 25)$** (Theorem 1.9 and Section 3; `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex:1457,3885`, referencing Eq. `(1.9)` at `1442–1447`):
   Line `3885` states that $(1, 3, 25)$ satisfies inequality `(1.9)`, whereas evaluating the right-hand side gives $3(1 + 6/\sqrt{8})^2 = \frac{33}{2} + 9\sqrt{2} \approx 29.2279 > 25$.
   - Disproof: `Papers.arxiv_2102_07609.not_hilbertCoreBound_one_three_twentyFive` (`Section3Main.lean`).
   - Sharp repairs: `Papers.arxiv_2102_07609.hilbertCoreBound_one_three_thirty` shows $\gamma = 30$ satisfies Eq. `(1.9)` at $(1, 3)$; moreover, tightening the $L = 3$ Euclidean ball-intersection factor to $5/2$ (`Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert_three` in `Section2BallInter.lean` and `Papers.arxiv_2102_07609.inter_three_add_closedBall_subset_hilbert_three` in `Section2Helly.lean`) gives $3 \cdot (5/2)^2 = 75/4 \le 25$, proving the exact geometric `(1, 3, 25)` claim of line `1457` unconditionally in `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive` (with stabilization in `iteratedBalancedRefinement_two_euclidean_one_three_twentyFive_eq` and `50`-Lipschitz Finiteness Principle in `hasFinitenessPrinciple_two_euclidean_subtype`, `Section3Specializations.lean`).
2. **Exact equality $\xi_X(\beta) = (1 - \beta^2)^{-1/2}$ in one-dimensional Euclidean space** (Eqs. `(2.5)` and `(2.21)`; `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex:1735–1739,2140–2142`):
   Equations `(2.5)` and `(2.21)` state $\xi_X(\beta) = (1 - \beta^2)^{-1/2}$ for every Euclidean space $X$ and $\beta \in [0, 1)$, omitting $\dim_{\mathbb{R}} X \ge 2$. On $X = \mathbb{R}$, every segment $[y, x]$ with $|y| < 1 < |x|$ meets the unit sphere $\{\pm 1\}$ at $\operatorname{sgn}(x)$, so $\omega(x, y) = |x - \operatorname{sgn}(x)|/(|x| - 1) = 1$ and $\xi_{\mathbb{R}}(\beta) = 1$ identically; at $\beta = 1/2$, $\xi_{\mathbb{R}}(1/2) = 1 \ne 2/\sqrt{3}$.
   - Disproofs: `Papers.arxiv_2102_07609.modulusOfSquareness_real_eq_one`, `Papers.arxiv_2102_07609.modulusOfSquareness_real_half_ne_hilbertSquarenessBound`, and `Papers.arxiv_2102_07609.not_forall_modulusOfSquareness_eq_hilbertSquarenessBound` (`Section2Squareness.lean`).
   - Sharp repairs: `Papers.arxiv_2102_07609.modulusOfSquareness_le_hilbertSquarenessBound` proves $\xi_X(\beta) \le (1 - \beta^2)^{-1/2}$ for every real inner product space $X$ (including $\dim \le 1$), and `Papers.arxiv_2102_07609.modulusOfSquareness_eq_hilbertSquarenessBound` proves exact equality whenever $2 \le \operatorname{rank}_{\mathbb{R}} X$.
3. **Positivity hypothesis $0 < \lambda_1$ in Theorem 1.9** (Eqs. `(1.5)` and `(1.9)`; `THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex:1399–1404,1442–1447`):
   Extended pseudometric spaces with distances in $\{0, +\infty\}$ (explicitly allowed at line `985`) satisfy $e(\mathfrak{M}, X) = 0$ (`Metric.lipschitzExtConst_eq_zero_of_edist_eq_zero_or_top`). On $\mathcal{M} = \{0, 1\}$ with $\rho(0, 1) = +\infty$ and $X = \mathbb{R}^2$, $(\lambda_1, \lambda_2, \gamma) = (0, 1, 9)$ satisfies Eqs. `(1.5)` and `(1.9)` with $F(0) = \{0\}, F(1) = \{e_0\}$, yet under the standard convention $0 \cdot (+\infty) = 0$, $F^{[1]}(0) = \emptyset$ and hence $F^{[2]}(0) = \emptyset$. (Line `2596` of the proof assumes $\lambda_1, \lambda_2 > 0$.)
   - Disproofs: `Papers.arxiv_2102_07609.exists_counterexample_main_rt_lambda1_zero` and `Papers.arxiv_2102_07609.not_isGammaCore_main_rt_lambda1_zero` (`Section3Main.lean`).
   - Sharp repairs: `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_banach` and `Papers.arxiv_2102_07609.isGammaCore_iteratedBalancedRefinement_two_hilbert` (`Section3Main.lean`) include the sharp positivity hypothesis `0 < lam₁`.
4. **Missing constraint $\gamma \ge \lambda_1$ in Proposition 5.1** (`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex:4958–4985`, echoed at `1523`):
   Proposition 5.1 states that $F^{[1]}$ is a $\gamma$-core in $\mathbb{R}$ for every $\lambda_1 \ge 1$ and $\gamma \ge 1$. Whenever $1 \le \gamma < \lambda_1$, on $\mathcal{M} = \{0, 1\} \subset \mathbb{R}$ with $\rho(0, 1) = 1$, $F(0) = [0, \lambda_1]$ and $F(1) = \{0\}$, $g \equiv 0$ is a global $1$-Lipschitz selection, yet $d_{\mathrm{H}}(F^{[1]}(0), F^{[1]}(1)) = \lambda_1 > \gamma$. (In the proof at lines `5052`, `5102`, `5114`, $\lambda_1$ was silently replaced by $\gamma$.)
   - Disproofs: `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_gamma_lt_lambda1`, `Papers.arxiv_2102_07609.exists_counterexample_prop_x1dim_two_one` (for $(\lambda_1, \gamma) = (2, 1)$), and `Papers.arxiv_2102_07609.not_forall_prop_x1dim_without_gamma_ge_lambda1` (`Section5Real.lean`).
   - Sharp repairs: `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_real` and `Papers.arxiv_2102_07609.isGammaCore_balancedRefinement_of_finrank_eq_one` (`Section5Real.lean`) establish the $\gamma$-core property under the sharp condition `1 ≤ lam₁` and `lam₁ ≤ γ`.

*(Minor proof-text index misprint noted without statement change: on line `5682` in the proof of Theorem 5.5, the source writes $\mathcal{M}' = \{u, u', v\}$ instead of $\mathcal{M}' = \{u', u'', v\}$, since line `5692` immediately evaluates $f_{\mathcal{M}'}$ at $u', u'', v$; `Section5LInf.lean` uses $\{u', u'', v\}$.)*
