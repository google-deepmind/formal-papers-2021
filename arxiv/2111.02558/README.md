# Formalization of *On the geometry of the multiplier space of $\ell_A^p$* (`arXiv:2111.02558`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raymond Cheng and Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$* (`arXiv:2111.02558`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Axioms**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms or external axiom pillars are introduced.
- **Scope**: All sound definitions, intermediate lemmas, propositions, corollaries, theorems, and examples in the compiled source `GeomMultEllp.tex` (which contains zero figures) are formally proved, with **Theorem 7.2 (`ExtremMultMonom`)** (`GeomMultEllp.tex:652-654`) formally disproved in Lean for $1 < p < 2$ and four local statement discrepancies repaired/documented with counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the geometry of the multiplier space of $\ell_A^p$*
- **Author(s)**: Raymond Cheng, Christopher Felder
- **Copyright**: Copyright © 2021 Raymond Cheng, Christopher Felder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02558v1 (`arXiv:2111.02558v1`); DOI: https://doi.org/10.1515/conop-2022-0126; *Concr. Oper.* 2022; 9:41–52
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2111_02558`)

| Module | Sections (`GeomMultEllp.tex`) | Main declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2111.02558.lean`](Papers/arxiv_2111_02558/) | Overview | Root re-export umbrella for all paper modules |
| [`Defs.lean`](Papers/arxiv_2111_02558/Defs.lean) | §§2–4, §6 | `ellpA`, `conjPow`, `pairing`, `funcConjPow`, `IsPInner`, `IsMultiplier`, `MultiplierSpace` ($\mathscr{M}_p$, closed-graph norm, Banach space, `ofEllOne`, `monomial`, shifts, `diffQuotMultiplier`, repaired `norm_diffQuotMultiplier_le`), `FunctionalSeq` ($\mathscr{S}_p$) |
| [`OrthogonalityAndMultipliers.lean`](Papers/arxiv_2111_02558/OrthogonalityAndMultipliers.lean) | §§2–4 | `elemresellp`, `funcConjPowHolder`, `birkhoffOrthogonal_iff_conjPow_tsum` (`BJp`), `birkhoffOrthogonal_iff_pairing`, `isPInner_iff_pairing`, `isPInner_monomial`, `MultiplierSpace.dualIso`, `boundedHolomorphic_and_ellpA_of_multiplier`, `sum_norm_coeff_le`, `norm_eq_ellOne_of_nonneg_coeff` (`elempropmult`), `exists_multiplier_not_mem_ellOne` (Rudin–Shapiro), `not_diffQuotMultiplier_bound_without_norm`, `norm_add_smul_monomial` (`linmultell1`), `not_strictConvexSpace_multiplierSpace` |
| [`Geometry.lean`](Papers/arxiv_2111_02558/Geometry.lean) | §§5–6 | `cheng_ross_lpyth`, `cheng_ross_upyth`, `not_isLowerWeakParallelogram_multiplierSpace`, `not_isUpperWeakParallelogram_multiplierSpace`, `not_upyth_multiplierSpace`, `not_lpyth_multiplierSpace`, `FunctionalSeq.norm_chain_bounds`, repaired `FunctionalSeq.norm_toAnalytic_apply_le` & counterexample `FunctionalSeq.not_norm_toAnalytic_apply_le_ellp_bound`, `FunctionalSeq.diffQuot` & `FunctionalSeq.norm_diffQuot_le`, `FunctionalSeq.one_lt_norm_oneAddMonomial`, `exists_birkhoffOrthogonal_strongDual`, dual LWP/UWP/Pythagorean/smoothness/strict-convexity failures, `not_isSmoothNorm_multiplierSpace` |
| [`ExtremalMultipliers.lean`](Papers/arxiv_2111_02558/ExtremalMultipliers.lean) | §7 | `IsExtremalMultiplier`, `isExtremal_ofFuncConjPow_of_isExtremal`, `isExtremalMultiplier_smul_monomial`, `isExtremalMultiplier_iff_monomial_of_two_lt` ($2 < p < \infty$), $1 < p < 2$ refutation (`not_isExtremalMultiplier_iff_monomial_of_one_lt_lt_two`, `not_extremMultMonom`, `extremMultMonom_standingHypotheses_nonempty`), `pInnerRational`, `isPInner_pInnerRational`, `norm_pInnerRational_toEllpA_rpow`, `norm_pInnerRational_testFunc_rpow`, `norm_toEllpA_lt_norm_pInnerRational_four`, `not_isExtremal_pInnerRational_four` |

### Supporting Library Modules (`PaperLib/`)

Reused canonical library foundations developed in `PaperLib/`:

- [`PaperLib/Analysis/Normed/UpperWeakParallelogram.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Normed/UpperWeakParallelogram.lean) — upper weak parallelogram spaces (`BanachSpace.IsUpperWeakParallelogram`), smoothness of UWP spaces, strict convexity of LWP spaces, and Cheng–Ross Pythagorean inequalities for Birkhoff–James orthogonal vectors.
- [`PaperLib/Analysis/SequenceSpace/LpOrthogonality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SequenceSpace/LpOrthogonality.lean) — signed conjugate powers `RCLike.conjPow`, nonlinear duality map `lp.conjPowMap`, James's Birkhoff–James orthogonality criterion in $\ell^p$, and strict exponent norm-decay characterization.
- [`PaperLib/Analysis/Complex/AnalyticSequenceSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/AnalyticSequenceSpace.lean) — canonical analytic sequence space `Complex.AnalyticEllpSpace` ($\ell^p_A$ on the open unit disc), Banach-space structure, monomial density, dual identification, strict exponent inclusion, and Birkhoff–James orthogonality.
- [`PaperLib/Analysis/Complex/AnalyticSequenceOperators.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/AnalyticSequenceOperators.lean) — shift operators, circle rotations, difference quotient operators `diffQuotCLM`, and Cauchy-product multiplication by $\ell^1_A$ on `Complex.AnalyticEllpSpace`.

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2111_02558'
```

## Formalization Notes

Compiled source checked: `GeomMultEllp.tex` (*On the geometry of the multiplier space of $\ell_A^p$*, Raymond Cheng and Christopher Felder, `arXiv:2111.02558`, *Concr. Oper.* 2022; 9:41–52, `DOI: 10.1515/conop-2022-0126`). All counterexamples and disproofs below are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Monomial Characterization of Extremal Multipliers for $1 < p < 2$ (Theorem 7.2, `ExtremMultMonom`, `GeomMultEllp.tex:652-654`, `arXiv:2111.02558`)

- **Compiled statement**: For $p \in (1, \infty) \setminus \{2\}$, a multiplier $\varphi \in \mathscr{M}_p$ satisfies $\|\varphi\|_{\mathscr{M}_p} = \|\varphi\|_p$ if and only if $\varphi$ is a monomial $\gamma z^k$.
- **What holds**:
  - The converse implication holds for all $1 \le p \le \infty$ (`Papers.arxiv_2111_02558.isExtremalMultiplier_smul_monomial`).
  - The full biconditional holds for $2 < p < \infty$ (`Papers.arxiv_2111_02558.isExtremalMultiplier_iff_monomial_of_two_lt`).
- **Statement discrepancy for $1 < p < 2$**: For every $1 < p < 2$, the forward implication fails. In the source proof (`GeomMultEllp.tex:685`), the chain uses $\|\varphi\|_{p'} \ge \|\varphi\|_{\mathscr{M}_{p'}^*}$, whereas the valid dual estimate (`GeomMultEllp.tex:527-531`) is $\|\varphi\|_p \ge \|\varphi\|_{\mathscr{M}_{p'}^*}$. Since $p < p'$ when $1 < p < 2$, $\|\varphi\|_p \ge \|\varphi\|_{p'}$ holds in the opposite direction, leaving $\|\varphi\|_{p'} \ge \|\varphi\|_{\mathscr{M}_{p'}^*}$ unjustified.
- **Formal disproof and non-vacuity witness (`Papers/arxiv_2111_02558/ExtremalMultipliers.lean`)**:
  - `Papers.arxiv_2111_02558.not_isExtremalMultiplier_iff_monomial_of_one_lt_lt_two`: for every $1 < p < 2$, choosing $r = 2^{-1/p} \in (0, 1)$ gives the $\ell^1_A$-multiplier $\varphi(z) = (1 + 2rz)/(1 + rz) = 1 + \sum_{k=1}^\infty (-1)^{k-1} r^k z^k \in \mathscr{M}_p$, which is not a scalar multiple of a monomial and satisfies $\|\varphi\|_p^p = \sum_{k=0}^\infty 2^{-k} = 2$ and (via Clarkson's inequality for $1 < p < 2$) $\|\varphi\|_{\mathscr{M}_p} = 2^{1/p} = \|\varphi\|_p$.
  - `Papers.arxiv_2111_02558.not_extremMultMonom`: literal negation of the universal statement at $p = 3/2$.
  - `Papers.arxiv_2111_02558.extremMultMonom_standingHypotheses_nonempty`: joint non-vacuity witness showing all standing and local hypotheses of `ExtremMultMonom` are inhabited by `MultiplierSpace 3`.
- **Downstream impact**: None — no subsequent result in `GeomMultEllp.tex` depends on the $1 < p < 2$ forward implication; the Section 7 rational $p$-inner example (`GeomMultEllp.tex:709-757`) is evaluated directly at $p = 4$ and formalized in full (`Papers.arxiv_2111_02558.norm_toEllpA_lt_norm_pInnerRational_four`, `Papers.arxiv_2111_02558.not_isExtremal_pInnerRational_four`).

### Repaired Statement Discrepancies

### 2. Missing Modulus in Difference-Quotient Norm Estimate (`GeomMultEllp.tex:327-330`, `arXiv:2111.02558`)

- **Compiled statement**: $\|Q_w \varphi\|_{\mathscr{M}_p} \le \frac{1}{1 - |w|}(\|\varphi\|_{\mathscr{M}_p} + \varphi(w))$ for $\varphi \in \mathscr{M}_p$ and $w \in \mathbb{D}$.
- **Discrepancy**: $\varphi(w)$ lacks absolute-value bars; for negative real $\varphi(w)$ the bound fails.
- **Counterexample (`Papers/arxiv_2111_02558/OrthogonalityAndMultipliers.lean`)**: `Papers.arxiv_2111_02558.MultiplierSpace.exists_diffQuotMultiplier_norm_gt_re` and `Papers.arxiv_2111_02558.MultiplierSpace.not_diffQuotMultiplier_bound_without_norm` verify that for every $1 < p < \infty$, $\varphi(z) = -1 + z + z^2$ at $w = 0$ satisfies $\varphi(0) = -1 \in \mathbb{R}$, $\|\varphi\|_{\mathscr{M}_p} < 3$, and $\|Q_0 \varphi\|_{\mathscr{M}_p} = \|1 + z\|_{\mathscr{M}_p} = 2 > \|\varphi\|_{\mathscr{M}_p} + (-1)$.
- **Repair (`Papers/arxiv_2111_02558/Defs.lean`)**: `Papers.arxiv_2111_02558.MultiplierSpace.norm_diffQuotMultiplier_le` proves $\|Q_w \varphi\|_{\mathscr{M}_p} \le (1 - |w|)^{-1}(\|\varphi\|_{\mathscr{M}_p} + |\varphi(w)|)$ for all $1 \le p \le \infty$.

### 3. Denominator Exponent in $\mathscr{S}_p$ Point-Evaluation Growth Bound (`GeomMultEllp.tex:547-552`, `arXiv:2111.02558`)

- **Compiled statement**: For $1 < p < \infty$, $\lambda \in \mathscr{S}_p$, and $w \in \mathbb{D}$, $|\lambda(w)| \le \|\lambda\|_{\mathscr{M}_p^*} / (1 - |w|^p)^{1/p}$.
- **Discrepancy**: The point-evaluation multiplier $k_w(z) = (1 - wz)^{-1}$ has $\ell^p_A$ norm $(1 - |w|^p)^{-1/p}$ and $\ell^1_A$ norm $(1 - |w|)^{-1}$; since $\|k_w\|_p \le \|k_w\|_{\mathscr{M}_p} \le \|k_w\|_1$, bounding $|\lambda(k_w)|$ by $\|\lambda\|_{\mathscr{M}_p^*} \|k_w\|_{\mathscr{M}_p}$ requires the upper bound $(1 - |w|)^{-1}$ rather than $(1 - |w|^p)^{-1/p}$.
- **Counterexample (`Papers/arxiv_2111_02558/Geometry.lean`)**: `Papers.arxiv_2111_02558.FunctionalSeq.exists_norm_toAnalytic_apply_gt_ellp_bound` and `Papers.arxiv_2111_02558.FunctionalSeq.not_norm_toAnalytic_apply_le_ellp_bound` construct, for every $1 < p < \infty$, the point-evaluation functional $L_r(\varphi) = \varphi(r)$ ($\|L_r\|_{\mathscr{M}_p^*} \le 1$) at $w = r \in (0, 1)$ near $1$, giving $|L_r(r)| = (1 - r^2)^{-1} > (1 - r^p)^{-1/p} \ge \|L_r\|_{\mathscr{M}_p^*} / (1 - r^p)^{1/p}$.
- **Repair (`Papers/arxiv_2111_02558/Geometry.lean`)**: `Papers.arxiv_2111_02558.FunctionalSeq.norm_toAnalytic_apply_le` establishes the sharp bound $|\lambda(w)| \le \|\lambda\|_{\mathscr{M}_p^*} / (1 - |w|)$ for all $1 \le p \le \infty$.

### 4. Dual Norm of $1 + z$ in Section 6 Non-Smoothness Remark (`GeomMultEllp.tex:597`, `arXiv:2111.02558`)

- **Compiled remark**: "Furthermore we see that $\mathscr{M}_p$ fails to be smooth. For example, the multiplier $1$ is normed by both $1$ and $1 + z$ in $\mathscr{M}_p^*$."
- **Discrepancy**: While $\mathscr{M}_p$ indeed fails to have a smooth norm for all $1 \le p \le \infty$ (proved unconditionally in `Papers.arxiv_2111_02558.not_isSmoothNorm_multiplierSpace` via Hahn–Banach tangent jumps), the sequence $1 + z$ (`FunctionalSeq.oneAddMonomial p`, $\varphi \mapsto \varphi_0 + \varphi_1$) satisfies $(1+z)(1) = 1$ yet has $\|1+z\|_{\mathscr{M}_p^*} > 1$ for every $1 < p < \infty$, so it does not norm $1$.
- **Counterexample (`Papers/arxiv_2111_02558/Geometry.lean`)**: `Papers.arxiv_2111_02558.FunctionalSeq.five_fourths_le_norm_oneAddMonomial_two` (`\|1 + z\|_{\mathscr{M}_2^*} \ge 5/4$ via the Blaschke factor $b_{1/2}$), `Papers.arxiv_2111_02558.FunctionalSeq.one_lt_norm_oneAddMonomial`, and `Papers.arxiv_2111_02558.FunctionalSeq.not_norm_oneAddMonomial_eq_one` (using $\varphi_\varepsilon(z) = 1 + (1+\varepsilon)z - \varepsilon z^2$ and $\mathscr{M}_p \simeq \mathscr{M}_{p'}$ for all $1 < p < \infty$).

### 5. Test-Function Norm Exponent in Section 7 Rational $p$-Inner Example (`GeomMultEllp.tex:728`, `arXiv:2111.02558`)

- **Compiled display (`GeomMultEllp.tex:728`)**: For $f(z) = 1 - w^{\langle p'-1 \rangle} z$ ($1 < p < \infty$, $0 < |w| < 1$), writes $\|f\|_p^p = 1 + 1/|w|^p$.
- **Discrepancy & verification**: In fact $\|f\|_p^p = 1 + |w^{\langle p'-1 \rangle}|^p = 1 + |w|^{p'}$, while $\|Bf\|_p^p = \|1 - z/w\|_p^p = 1 + 1/|w|^p$. Subsequent lines `GeomMultEllp.tex:744, 751-752` use the correct ratio $(1 + 1/|w|^4)/(1 + |w|^{4/3})$. `Papers.arxiv_2111_02558.norm_pInnerRational_testFunc_rpow` proves $\|f\|_p^p = 1 + |w|^{p'}$, $\|f\|_p^p \ne 1 + 1/|w|^p$, and $\|Bf\|_p^p = 1 + 1/|w|^p$, and `Papers.arxiv_2111_02558.not_isExtremal_pInnerRational_four` establishes non-extremality at $p = 4$.
