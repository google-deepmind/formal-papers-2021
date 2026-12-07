# Analysis of Bell Based Euler Polynomials and Their Application (`arXiv:2104.09129v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nabiullah Khan and Saddam Husain, *Analysis of Bell Based Euler polynomial and their Application* (`main.tex`, `arXiv:2104.09129v1`, submitted 2021-04-19; arXiv metadata title: *Analysis of Bell based Euler polynomials and thier application*).

## Formalization Notes

**Source**: Nabiullah Khan and Saddam Husain, *Analysis of Bell Based Euler polynomial and their Application* (`arXiv:2104.09129v1`, submitted 2021-04-19; source file `main.tex`).

All discrepancies below appear in the compiled text of `main.tex` prior to `\end{document}` under the paper's own standing assumptions. Each formal statement discrepancy has both a compiling Lean 4 counterexample on genuine carriers in `Papers/arxiv_2104_09129/Errata.lean` and a repaired formalization in the main modules.

---

### Verified Statement Discrepancies

#### 1. Analytic disk of convergence $|t| < 2\pi$ vs. $|t| < \pi$

- **Source location**: `main.tex`, Eqs. (2.4) (line 91), (3.1) (line 115), (3.2) (line 120), (6.18) (line 528), and (6.26) (line 616) (with Eq. (2.5), line 96, omitting any disk bound).
- **Note**: Each generating series carries the factor $\left(\frac{2}{e^t + 1}\right)^\alpha$ (resp. order $\mu$), whose denominator vanishes at $e^t = -1$, i.e., $t = \pm \pi i$, where $|t| = \pi < 2\pi$. Outside $-\alpha \in \mathbb{N}_0$, the exponential generating series around $t = 0$ therefore has radius of convergence $\pi$ rather than $2\pi$, and fails to converge at $t = \pi i \in \mathbb{C}$ as well as at real points $|t| > \pi$ such as $t = 4$.
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_disk_two_pi_complex_singularity`: at $\alpha = 1, x = 0, y = 0, t = \pi i \in \mathbb{C}$, proves $\|t\| < 2\pi$, $e^t + 1 = 0$, and non-summability of the Bell-based Euler EGF.
  - `erratum_disk_two_pi_real_diverges`: at $\alpha = 1, x = 0, y = 0, t = 4 \in \mathbb{R}$, proves $|4| < 2\pi$ and non-summability of the real Bell-based Euler EGF.
  - `erratum_disk_two_pi_higherOrderEuler_real_diverges`: at $\alpha = 1, x = 0, t = 4 \in \mathbb{R}$, proves $|4| < 2\pi$ and non-summability of the higher-order Euler EGF.
- **Repaired formalization** (`Papers/arxiv_2104_09129/Analytic.lean`): `analyticOnNhd_bellBasedEulerKernel`, `hasSum_bellBasedEuler_complex`, `hasSum_bellBasedEulerNumber_complex`, `hasSum_higherOrderEuler_complex`, and their real counterparts on `‖t‖ < Real.pi` (resp. `|t| < Real.pi`), plus entire convergence when $\alpha = 0$ or formal power-series identities in `Defs.lean`.

#### 2. Omitted order exponent $\alpha$ in Eq. (6.18)

- **Source location**: `main.tex`, Eq. (6.18) (line 528).
- **Note**: The left-hand side writes ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$ with arbitrary order $\alpha$, while the right-hand side prints $\left(\frac{2}{e^t + 1}\right) e^{xt + y(e^t - 1)}$ without the exponent $\alpha$. The subsequent umbral statements in Eqs. (6.19)–(6.25) then specialize to $\alpha = 1$.
- **Lean counterexample** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_6_18_missing_exponent`: at $\alpha = 0, x = 0, y = 0, t = 1 \in \mathbb{R}$ (inside $|t| < \pi$), proves the convergent series and `bellBasedEulerKernel 0 0 0 1` equal $1$, whereas $\frac{2}{e + 1} e^0 \ne 1$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/Defs.lean`, `Analytic.lean`, `UmbralApplications.lean`): `bellBasedEuler_egf`, `hasSum_bellBasedEuler_complex`, `hasSum_bellBasedEuler_real` (with exponent $\alpha$), and the $\alpha = 1$ specializations `isAppellFor_bellBasedEulerPoly_one` / `bellBasedEulerShefferG_one`.

#### 3. Second-kind Stirling generating factor $\left(\frac{e^t - 1}{k!}\right)^k$ vs. $\frac{(e^t - 1)^k}{k!}$

- **Source location**: `main.tex`, Eqs. (2.6) (line 101) and (2.7) (line 106).
- **Note**: Both generating relations write $\left(\frac{e^t - 1}{k!}\right)^k$ instead of $\frac{(e^t - 1)^k}{k!}$, dividing by $(k!)^k$ rather than $k!$.
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_stirling_egf_power_formal`: over $\mathbb{Q}\llbracket X \rrbracket$ at $k = 2, n = 2$, $2!\,[t^2]\left(\frac{e^t - 1}{2!}\right)^2 = 1/2 \ne 1 = \mathcal{S}_2(2, 2; 0) = \mathcal{S}_2(2, 2)$.
  - `erratum_stirling_egf_power_real`: over $\mathbb{R}$ at $k = 2, t = 1$, proves $\left(\frac{e - 1}{2!}\right)^2 \ne \frac{(e - 1)^2}{2!}$ and inequality with the convergent Stirling EGF sum.
- **Repaired formalization** (`Papers/arxiv_2104_09129/Defs.lean`, `Analytic.lean`): `stirlingSecondPolyEval_egf`, `hasSum_stirlingSecondPoly_complex`/`_real`, and `hasSum_stirlingSecond_complex`/`_real` using `(e^t - 1)^k / k!`.

#### 4. Omitted $\mathcal{B}$ subscript on the right-hand side of Theorem 3.3 / Eq. (3.5)

- **Source location**: `main.tex`, Theorem 3.3, Eq. (3.5) (lines 190–194).
- **Note**: The theorem prints ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_k^{(\alpha)}(y)\, x^{n-k}$, omitting the subscript $\mathcal{B}$ on ${}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(y) = {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(0; y)$ (whereas the derivation in lines 201–208 includes ${}_{\mathcal{B}}$).
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_3_5_missing_subscript`: over $\mathbb{Q}$ at $\alpha = 1, n = 2, x = 0, y = 1$, proves ${}_{\mathcal{B}}\mathcal{E}_2^{(1)}(0; 1) = 1 \ne 0 = \sum_{k=0}^2 \binom{2}{k} \mathcal{E}_k^{(1)}(1)\, 0^{2-k}$.
  - `erratum_eq_3_5_missing_subscript_complex`: complex counterpart over $\mathbb{C}$ at the same parameters.
- **Repaired formalization** (`Papers/arxiv_2104_09129/Defs.lean`): `bellBasedEuler_eq_sum_bellBasedEuler_zero`.

#### 5. Constant index $n$ instead of $n - j$ in Theorem 4.4 / Eq. (4.7)

- **Source location**: `main.tex`, Theorem 4.4, Eq. (4.7) (lines 315–319); also line 328 in the proof.
- **Note**: Inside the sum over $j \in \{0, \dots, n\}$, Eq. (4.7) prints ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(y)$ instead of ${}_{\mathcal{B}}\mathcal{E}_{n-j}^{(\alpha)}(y)$ (and line 328 prints $(x; y)$ rather than $(0; y)$).
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_4_7_unshifted_index`: over $\mathbb{Q}$ at $\alpha = 1, n = 1, x = 1, y = 0$, proves ${}_{\mathcal{B}}\mathcal{E}_1^{(1)}(1; 0) = 1/2 \ne -1$, where $-1$ is the value of the printed unshifted finite sum.
  - `erratum_eq_4_7_unshifted_index_complex`: complex infinite-sum counterpart over $\mathbb{C}$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/Identities.lean`): `bellBasedEuler_eq_sum_descPochhammer_stirlingSecond`, `bellBasedEuler_eq_sum_descPochhammer_stirlingSecond_zero`, and `bellBasedEuler_eq_tsum_descPochhammer_stirlingSecond`.

#### 6. Constant basis index $n$ and omitted degree bound $\deg \mathfrak{q} \le n$ in Theorem 6.1 / Eqs. (6.21)–(6.22)

- **Source location**: `main.tex`, Theorem 6.1, Eqs. (6.21) and (6.22) (lines 547–571, and proof lines 564–565).
- **Note**: First, the hypothesis states only $\mathfrak{q}(x) \in \mathcal{P}$ without the bound $\deg \mathfrak{q} \le n$, even though $n$ is fixed on the right-hand side. Second, Eq. (6.21) (and its proof) prints ${}_{\mathcal{B}}\mathcal{E}_n(x; y)$ with constant index $n$ inside $\sum_{k=0}^n b_k\, {}_{\mathcal{B}}\mathcal{E}_n(x; y)$ instead of the summation index ${}_{\mathcal{B}}\mathcal{E}_k(x; y)$.
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_6_21_constant_index` and `erratum_eq_6_21_constant_index_complex`: over $\mathbb{Q}[X]$ and $\mathbb{C}[X]$ at $n = 1, y = 0$, the constant polynomial $1$ cannot be represented as $\sum_{k=0}^1 b_k \cdot {}_{\mathcal{B}}\mathcal{E}_1^{(1)}(X; 0)$.
  - `erratum_eq_6_21_missing_degree_bound`: over $\mathbb{Q}[X]$ at $n = 1, y = 0$, even with the basis index corrected to $k$, $X^2$ cannot lie in $\mathrm{span}\{{}_{\mathcal{B}}\mathcal{E}_k^{(1)}(X; 0) : k \le 1\}$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/UmbralApplications.lean`): `polynomial_eq_sum_bellBasedEulerPoly`, `polynomial_eq_sum_bellBasedEulerPoly_one`, and `eq_of_eq_sum_bellBasedEulerPoly` under explicit `q.natDegree ≤ n`.

#### 7. Constant $x = 0$ evaluation inside the umbral pairing in Corollary 6.1 / Eq. (6.24)

- **Source location**: `main.tex`, Corollary 6.1, Eq. (6.24) (lines 593–613, and proof lines 606–607).
- **Note**: Eq. (6.24) applies the umbral functional $\left\langle \frac{e^{zt}-1}{t} \,\middle|\, \cdot \right\rangle$ to the constant ${}_{\mathcal{B}}\mathcal{E}_n(y) = {}_{\mathcal{B}}\mathcal{E}_n(0; y)$ rather than to the polynomial ${}_{\mathcal{B}}\mathcal{E}_n(x; y)$ in $x$ (which leaves only $z \cdot {}_{\mathcal{B}}\mathcal{E}_n(0; y)$).
- **Lean counterexample** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_6_24_constant_poly`: over $\mathbb{R}$ at $n = 1, y = 1, z = 1$, proves $\int_0^1 {}_{\mathcal{B}}\mathcal{E}_1(v; 1)\,dv = 1$ whereas $\langle (e^t - 1)/t \mid C({}_{\mathcal{B}}\mathcal{E}_1(0; 1)) \rangle = 1/2$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/UmbralApplications.lean`): `intervalIntegral_zero_bellBasedEuler_eq_umbralFunctional`, `intervalIntegral_zero_bellBasedEuler_one_eq_umbralFunctional`, and `umbralFunctional_expSubOneDivX_bellBasedEulerPoly` applied to `bellBasedEulerPoly`.

#### 8. Zero-order $\mu = 0$ boundary in Theorem 6.3 / Eq. (6.27)

- **Source location**: `main.tex`, Theorem 6.3, Eq. (6.27) (lines 614 and 643–663, and proof Eq. (6.29) at lines 657–658).
- **Note**: Line 614 introduces $\mu \in \mathbb{N} \cup \{0\}$, but Eq. (6.27) writes ${}_{\mathcal{B}}\mathcal{E}_{i_\mu}(y) \prod_{j=1}^{\mu-1} \mathcal{E}_{i_j}$, which requires $1 \le \mu$ because at $\mu = 0$ there is no index $i_\mu$ and no Euler factor $\frac{2}{e^t + 1}$ in the generating series. Additionally, Eq. (6.29) drops $e^{zt}$ on the right-hand side and prints order superscript $(\mu)$ instead of order $1$ on ${}_{\mathcal{B}}\mathcal{E}_{i_\mu}(y)$.
- **Lean counterexample** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_6_27_zero_order`: over $\mathbb{Q}$ at $\mu = 0, n = 1, y = 1$, proves ${}_{\mathcal{B}}\mathcal{E}_1^{(0)}(1) = 1$, whereas `Finset.Nat.antidiagonalTuple 0 1 = ∅` so any multinomial sum over $0$-tuples summing to $1$ is $0$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/UmbralApplications.lean`): `umbralFunctional_bellBasedEulerSeries_natCast_X_pow_eq_sum_multinomial`, `bellBasedEulerZero_natCast_eq_sum_multinomial`, and `bellBasedEuler_natCast_zero_left_eq_sum_multinomial` with `1 ≤ μ`.

#### 9. Constant basis index $n$ in Theorem 6.4 / Eqs. (6.30)–(6.32)

- **Source location**: `main.tex`, Theorem 6.4, Eqs. (6.30)–(6.32) (lines 665–695, unnumbered display at line 668, Eq. (6.31) at line 678, and proof Eq. (6.32) at lines 684–685).
- **Note**: While line 666 explicitly includes $\mathfrak{q}(x) \in \mathcal{P}_n$, the displays at lines 668 and 678 again print ${}_{\mathcal{B}}\mathcal{E}_n^{(\mu)}(x; y)$ with constant index $n$ instead of the summation index ${}_{\mathcal{B}}\mathcal{E}_k^{(\mu)}(x; y)$ (and Eq. (6.32) writes ${}_{\mathcal{B}}\mathcal{E}_n^{\mu}$ on line 684 and omits $(\mu)$ on line 685).
- **Lean counterexamples** (`Papers/arxiv_2104_09129/Errata.lean`):
  - `erratum_eq_6_31_constant_index` and `erratum_eq_6_31_constant_index_complex`: over $\mathbb{Q}[X]$ and $\mathbb{C}[X]$ at $n = 1, \mu = 1, y = 0$, the degree-$\le 1$ polynomial $1$ cannot be written as $\sum_{k=0}^1 b_k \cdot {}_{\mathcal{B}}\mathcal{E}_1^{(1)}(X; 0)$.
- **Repaired formalization** (`Papers/arxiv_2104_09129/UmbralApplications.lean`): `polynomial_eq_sum_bellBasedEulerPoly_natCast` and `eq_of_eq_sum_bellBasedEulerPoly_natCast`.

---

### Minor Typographical and Notational Notes

In addition to the nine items above, the compiled LaTeX contains routine typographical slips that are disambiguated silently in the corresponding Lean theorems:

- **Eq. (4.3) (line 260)**: prints a stray parameter `; y` inside $\mathcal{E}_k(x; y)$ for the classical Euler polynomial identity $\mathcal{E}_n(x + 1) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_k(x)$ (`aeval_euler_add_one` in `Identities.lean`).
- **Multinomial umbral product (line 449)**: separates power-series factors $\mathfrak{g}_1(t), \dots, \mathfrak{g}_m(t)$ with commas rather than multiplication (`umbralFunctional_prod_X_pow` in `UmbralCalculus.lean`).
- **Eqs. (6.9)–(6.10) (lines 470, 475)**: Eq. (6.9) prints $t^k$ rather than $x^k$ at the end of the polynomial expansion, and Eq. (6.10) binds $\sum_{k \ge 0}$ with free inner index $l$ (`l ≥ k`) while denoting $D^k \mathfrak{q}(x)$ as $\mathfrak{q}^k(x)$ (`polynomial_eq_sum_umbralFunctional_X_pow`, `iterate_derivative_eq_sum_umbralFunctional_X_pow` in `UmbralCalculus.lean`).
- **Constant-term limits at $t \to 0$ (lines 531, 619)**: refer to ${}_{\mathcal{B}}\mathcal{E}_n(x; y) = 1$ (resp. ${}_{\mathcal{B}}\mathcal{E}_n^{(\mu)}(x; y) = 1$) as $t \to 0$, meaning the $n = 0$ constant term of the formal generating series (`constantCoeff_bellBasedEulerSeries`, `isUnit_bellBasedEulerSeries`, `order_bellBasedEulerSeries` in `Defs.lean` and `UmbralApplications.lean`).
- **Proof-step typos**: in the proof of Eq. (4.1) (lines 229, 233, 237, 245), $+ y_i(e^t - 1)$ sits outside the braces of $e^{x_i t}$ and `y_1 + y_y` appears for `y_1 + y_2`; in the proof of Eq. (4.5) (line 297), $\frac{t^k}{k!}$ is omitted inside the sum; in the proof of Eq. (6.23) (line 583), $n + l - k$ appears instead of $n + 1 - k$.

## Source & Attribution

- **Title**: *Analysis of Bell based Euler polynomials and thier application*
- **Author(s)**: Nabiullah Khan, Saddam Husain
- **Copyright**: Copyright © 2021 Nabiullah Khan, Saddam Husain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09129 (`arXiv:2104.09129v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete mathematical coverage**: Formalizes all mathematical definitions, generating series, analytic convergence theorems, implicit summation formulas, derivative formulas, the Roman–Rota umbral calculus framework, and Bell-based Euler umbral applications across Sections 2–6 of `main.tex`. (Sections 1 and 7 are introductory and concluding prose with zero formal theorems.)
- **Generality**: Algebraic identities and umbral calculus are proved over arbitrary commutative $\mathbb{Q}$-algebras $R$ (and commutative rings where division by factorials is unnecessary); analytic generating-function convergence and definite-integral identities are proved over $\mathbb{C}$ and $\mathbb{R}$; analytic partial-derivative identities hold over arbitrary nontrivially normed $\mathbb{Q}$-algebra fields.
- **Compiled-source discrepancies**: Nine compiled-source statement discrepancies are formalized in sharp amended form and accompanied by Lean 4 counterexamples on genuine carriers in `Papers/arxiv_2104_09129/Errata.lean` and documented in `## Formalization Notes`.

## Module-to-Section Map

| Module | Paper Section(s) | Main Contents & Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_09129.lean` | Sections 2–6 | Public umbrella exporting all six submodules (`Papers.arxiv_2104_09129`). |
| `Papers/arxiv_2104_09129/Defs.lean` | Sections 2–3 (Eqs. (2.1)–(2.7), Eqs. (3.1)–(3.5)) | Formal EGFs and definitions: `bivariateBellPoly`, `bivariateBell`, `eulerBaseSeries`, `higherOrderEuler`, `higherOrderEulerNumber`, `stirlingSecondPoly`, `stirlingSecondPolyEval`, `bellBasedEulerSeries`, `bellBasedEulerZero`, `bellBasedEulerPoly`, `bellBasedEuler`, `bellBasedEulerNumber`; special cases (`x = 0`, `y = 0`, `y = 0 ∧ α = 1`); correlation formulas (`bellBasedEuler_eq_sum_higherOrderEuler_touchard`, `bellBasedEuler_eq_sum_higherOrderEulerNumber_bivariateBell`, repaired `bellBasedEuler_eq_sum_bellBasedEuler_zero`). |
| `Papers/arxiv_2104_09129/Analytic.lean` | Sections 2–3 (Eqs. (2.1)–(2.7), Eqs. (3.1)–(3.2)) | Complex kernel `bellBasedEulerKernel`, slit-plane condition `two_div_exp_add_one_mem_slitPlane`, holomorphicity `analyticOnNhd_bellBasedEulerKernel` on `‖t‖ < Real.pi`, Taylor-series identification `taylorSeries_bellBasedEulerKernel_zero`, convergent `HasSum`/`tsum`/`Summable` EGFs (`hasSum_bellBasedEuler_complex`/`_real`, `hasSum_higherOrderEuler_complex`/`_real`, etc.) on the sharp open disk `‖t‖ < π` (`|t| < π`), entire `HasSum` theorems for bivariate Bell, Touchard, Bell, and Stirling series, and explicit witnesses. |
| `Papers/arxiv_2104_09129/Identities.lean` | Sections 4–5 (Eqs. (4.1)–(4.7), Eqs. (5.1)–(5.4)) | Addition theorem `bellBasedEuler_add`, unit shift `bellBasedEuler_add_one`, classical Euler specialization `aeval_euler_add_one`, forward difference `bellBasedEuler_add_one_sub`, half-sum identities `bivariateBell_eq_half_add_bellBasedEuler` and `pow_eq_half_add_euler`, repaired falling-factorial/Stirling expansion `bellBasedEuler_eq_sum_descPochhammer_stirlingSecond` (and `tsum` variant), algebraic and analytic derivatives in $x$ (`derivative_bellBasedEulerPoly`, `hasDerivAt_bellBasedEuler_left`) and $y$ (`bellBasedEulerPolyInY`, `derivative_bellBasedEulerPolyInY`, `hasDerivAt_bellBasedEuler_right`), and kernel derivatives. |
| `Papers/arxiv_2104_09129/UmbralCalculus.lean` | Section 6 (Eqs. (6.1)–(6.17)) | Umbral linear functionals `umbralFunctional`, `R`-linear isomorphism `umbralEquiv`, `IsDeltaSeries`, multinomial product `umbralFunctional_prod_X_pow`, umbral operator algebra homomorphism `umbralOp`, adjoint rule `umbralFunctional_mul`, polynomial Taylor/umbral expansion `polynomial_eq_sum_umbralFunctional_X_pow`, Sheffer sequences `IsShefferFor`, canonical construction `shefferSeq`, uniqueness/degree/EGF/expansion theorems (`isShefferFor_shefferSeq`, `eq_of_isShefferFor`, `eq_subst_egf_of_isShefferFor`, `polynomial_eq_sum_sheffer`, `isShefferFor_iff_egf`), and Appell sequences `IsAppellFor` (`isAppellFor_iff_umbralOp_inv`, `isAppellFor_derivative`). |
| `Papers/arxiv_2104_09129/UmbralApplications.lean` | Section 6 (Eqs. (6.18)–(6.33)) | Appell companion series `bellBasedEulerShefferG`, invertibility/order (`isUnit_bellBasedEulerSeries`, `order_bellBasedEulerSeries`), Appell/Sheffer membership (`isAppellFor_bellBasedEulerPoly`, `_one`, `_natCast`), derivative action `umbralOp_X_bellBasedEulerPoly`, operator realization `bellBasedEulerPoly_eq_umbralOp_bellBasedEulerSeries`, repaired basis expansions (`polynomial_eq_sum_bellBasedEulerPoly`, `_one`, `_natCast`, and coefficient uniqueness), formal integration series `expSubOneDivX`, `umbralOp_expSubOneDivX_bellBasedEulerPoly`, real/complex FTC integrals (`intervalIntegral_bellBasedEuler_eq_eval_umbralOp`, `_complex_eq_eval_umbralOp`), repaired definite-integral umbral pairing `intervalIntegral_zero_bellBasedEuler_eq_umbralFunctional`, repaired order-$\mu$ multinomial expansion (`bellBasedEulerZero_natCast_eq_sum_multinomial`, `1 ≤ μ`), and non-vacuity witnesses over $\mathbb{Q}[X]$, $\mathbb{Q}$, and $\mathbb{R}$. |
| `Papers/arxiv_2104_09129/Errata.lean` | Compiled-source discrepancies | Compiling Lean 4 counterexamples on $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$, $\mathbb{Q}[X]$, $\mathbb{C}[X]$, and $\mathbb{Q}\llbracket X \rrbracket$ for all nine discrepancies catalogued in `## Formalization Notes`. |

## Verification

Build and inspect the formalization from the repository root with:

```bash
lake build
lake exe axioms --module Papers.arxiv_2104_09129
```
