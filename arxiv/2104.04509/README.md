# Formalization of `arXiv:2104.04509v1`: *Bohr-Rogosinski and Improved Bohr Type Inequalities for Certain Fully Starlike Harmonic Mappings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `Ahamed-Allu-P3-06-04-2021.tex` (`arXiv:2104.04509v1`, submitted `2021-04-09`). Each formal statement discrepancy is paired with a compiling counterexample on `IsClassPH0` and `extremalHarmonic` in [`Papers/arxiv_2104_04509/Errata.lean`](Papers/arxiv_2104_04509/Errata.lean).

### 1. Omitted $r^2$ Term in the Published Second Bohr Equation (Eq. (2.4))

- **Source location**: Theorem 2.3 (Eq. (2.4), `Ahamed-Allu-P3-06-04-2021.tex` lines 420–425).
- **Note**: Eq. (2.4) omits the leading $r^2$ term coming from $S_r / \pi = r^2 + 4M^2 \sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$, writing
  $$r + 4M\big(r + (1-r)\log(1-r)\big) + 4M^2\big(r^2\mathrm{Li}_2(r^2) - r^2 - (1-r^2)\log(1-r^2)\big) - 1 - 2M(1 - 2\log 2) = 0,$$
  whereas the proof in Eqs. (3.14)–(3.16) (lines 576–595) correctly includes $r^2 + r$. Because $r^2 > 0$ for $r \in (0, 1)$, the root of Eq. (2.4) is strictly larger than the true Bohr radius `bohrRadius₂ M` of `H2 M`, so the inequality of Theorem 2.3 fails inside the disk of Eq. (2.4).
- **Counterexample (`Errata.lean`)**: Defining `H2Paper` matching Eq. (2.4), at $M = 1/10 \le 1/\log 4$ and $z = 3/5$:
  - `H2Paper_one_tenth_three_fifths_neg` and `exists_root_H2Paper_one_tenth_gt_three_fifths` prove `H2Paper (1 / 10) (3 / 5) < 0`, so the unique root $r_0 \in (0, 1)$ of Eq. (2.4) satisfies $3/5 < r_0$.
  - `extremalHarmonic_one_tenth_refutes_H2Paper` (and `extremalHarmonic_one_tenth_refutes_H2Paper_harmonicSubdiskArea`) prove that `extremalHarmonic (1 / 10) ∈ IsClassPH0 (1 / 10)` strictly violates the Theorem 2.3 inequality at $z = (3/5 : \mathbb{C})$.
- **Resolution**: Formalized using the corrected equation `H2 M` (with $r^2 + r$) and unique root `bohrRadius₂ M` in [`Papers/arxiv_2104_04509/BohrRadii.lean`](Papers/arxiv_2104_04509/BohrRadii.lean) and [`Papers/arxiv_2104_04509/MainTheorems.lean`](Papers/arxiv_2104_04509/MainTheorems.lean).

### 2. Closed Form of the Fourth Bohr Equation (Eq. (2.8)) and Missing $M$ Factor (Eq. (3.23))

- **Source location**: Theorem 2.7 (Eq. (2.8), `Ahamed-Allu-P3-06-04-2021.tex` lines 464–469) and Section 3 proof lines 658–666 (Eq. (3.23)).
- **Note**: Eq. (2.8) replaces the dilogarithm series term $\frac{4M^2 r}{1-r}\sum_{n=2}^\infty \frac{r^{2n}}{n^2(n-1)^2}$ (which contains a factor $M^2$) by $-2Mr\log(1-r)$ (linear in $M$), yielding a strictly smaller root than the true series equation when $M$ is small. Independently, the proof lines 658, 662, 666, and line 5 of the final display omit the factor $M$ in the constant term, writing $1 + 2(1 - 2\log 2)$ instead of $1 + 2M(1 - 2\log 2)$.
- **Counterexample (`Errata.lean`)**: Defining `H4Paper` matching Eq. (2.8), at $M = 1/10 \le 1/\log 4$ and $r = 3/4$:
  - `H4Paper_one_tenth_three_fourths_pos` and `existsUnique_root_H4Paper_one_tenth_lt_three_fourths` prove that Eq. (2.8) has a unique root $r_0 \in (0, 1)$ with $r_0 < 3/4$.
  - `H4_one_tenth_three_fourths_neg` and `refined_bohr_ineq_holds_beyond_H4Paper` prove that for every $f \in \mathcal{P}_{\mathcal{H}}^0(1/10)$ and every $|z| \le 3/4$, the refined Bohr sum is strictly less than `distTarget (1 / 10)` and strictly less than $d(f(0), \partial f(\mathbb{D}))$, so the root of Eq. (2.8) is not best possible.
- **Resolution**: Formalized using the series-derived equation `H4 M` (with `refinedSeries` and `distTarget M`) and unique root `bohrRadius₄ M` in [`Papers/arxiv_2104_04509/BohrRadii.lean`](Papers/arxiv_2104_04509/BohrRadii.lean) and [`Papers/arxiv_2104_04509/MainTheorems.lean`](Papers/arxiv_2104_04509/MainTheorems.lean).

### 3. Spurious $+ r$ Term in the Jacobian Bohr Equation (Eq. (2.6)) Prevents Sharpness

- **Source location**: Theorem 2.5 (Eq. (2.6), `Ahamed-Allu-P3-06-04-2021.tex` lines 442–448) and Section 3 proof lines 608–636 (Eq. (3.18)).
- **Note**: In Eq. (3.18) (line 609) and in the extremal calculation (line 635), the proof adds an extra leading $+ r$ to the bound for $\sum_{n=2}^\infty (|a_n| + |b_n|)|z|^n$ (since $a_1 = 1$, $b_1 = 0$, the sum starts at $n = 2$ and satisfies $\le 2M\phi(r)$ without $+ r$). This carries into Eq. (2.6) (`H3 M r` with leading $2r$ instead of $r$). Because $r > 0$, `bohrRadius₃ M` is strictly smaller than the root of the sharp equation $r + 2M\phi(r) - 2Mr\log(1-r) = 1 + 2M(1 - 2\log 2)$ (`H3Sharp M r = 0`) for every $M \in (0, 1/(2(\log 4 - 1)))$, so `bohrRadius₃ M` is not best possible even in the subcritical range $0 < M \le 1/\log 4$.
- **Counterexample (`Errata.lean` and `MainTheorems.lean`)**:
  - At $M = 1/10 \le 1/\log 4$, `bohrRadius₃_one_tenth_lt_half` proves `bohrRadius₃ (1 / 10) < 1 / 2`, while `jacobian_bohr_ineq_holds_at_half` proves that every $f \in \mathcal{P}_{\mathcal{H}}^0(1/10)$ satisfies the Jacobian-Bohr inequality strictly for all $|z| \le 1/2$.
  - More generally, `bohrRadius₃_lt_bohrRadius₃Sharp` and `bohrRadius₃_not_sharp_extremalHarmonic` show that `extremalHarmonic M` still satisfies the inequality on `(bohrRadius₃ M, bohrRadius₃Sharp M]`.
- **Resolution**: [`Papers/arxiv_2104_04509/MainTheorems.lean`](Papers/arxiv_2104_04509/MainTheorems.lean) proves the Theorem 2.5 inequality both at `bohrRadius₃ M` and at the sharp radius `bohrRadius₃Sharp M` (`IsClassPH0.tsum_add_sqrt_jacobian_mul_le_infDist_sharp`), with extremal sharpness on $0 < M \le 1/\log 4$ proved in `bohrRadius₃Sharp_sharp_extremalHarmonic`.

### 4. Supercritical Breakdown of Eq. (3.2), Eq. (3.8), and Radius Sharpness for $1/\log 4 < M < 1/(2(\log 4 - 1))$

- **Source location**: Eq. (3.2) (line 488), Eq. (3.8) (line 534), and the "best possible" claims in Theorems 2.1, 2.3, 2.5, and 2.7 (`Ahamed-Allu-P3-06-04-2021.tex` lines 403, 425, 447, 469, 540–544, 596–600, 633–637, 668–672).
- **Note**: For $M > 1/\log 4 \approx 0.721348$, the function `extremalHarmonic M` fails to remain univalent on the full unit disk $\mathbb{D}$ (its derivative $1 - 2M\log(1 - z)$ vanishes at $z = 1 - e^{1/(2M)} \in (-1, 0)$), and the radial lower growth bound $\varphi_M(s) = s + 2M(s - (1+s)\log(1+s))$ is strictly concave ($\varphi_M''(s) = -2M/(1+s) < 0$), so its strict maximum on $[0, 1]$ occurs inside $(0, 1)$ at the critical univalence radius $s = e^{1/(2M)} - 1$ rather than at $s \to 1^-$. Consequently, $d(f_M(0), \partial f_M(\mathbb{D})) \ge \varphi_M(e^{1/(2M)} - 1) > \varphi_M(1) = \mathrm{distTarget}(M) = 1 + 2M(1 - 2\log 2)$, while $\liminf_{|z|\to 1}|f_M(z) - f_M(0)|$ falls strictly below $d(f_M(0), \partial f_M(\mathbb{D}))$. This yields counterexamples to Eq. (3.2) and Eq. (3.8) for `extremalHarmonic M` and prevents `extremalHarmonic M` from witnessing equality at `bohrRadius₁ M`, `bohrRadius₂ M`, `bohrRadius₃ M`, or `bohrRadius₄ M`.
- **Counterexample (`Errata.lean`)**: At $M = 1 \in (1/\log 4, 1/(2(\log 4 - 1)))$:
  - `infDist_ge_0295_at_M_one` proves via the univalence ball at $s = 3/5 < e^{1/2} - 1$ that $295/1000 \le d(f(0), \partial f(\mathbb{D}))$ for every $f \in \mathcal{P}_{\mathcal{H}}^0(1)$ (whereas `distTarget 1 < 2275 / 10000`).
  - `tendsto_norm_extremalHarmonic_one_neg_left` proves $\lim_{r \to 1^-} |f_1(-r)| = \mathrm{distTarget}(1) < d(f_1(0), \partial f_1(\mathbb{D}))$, giving a counterexample to Eq. (3.2) for `extremalHarmonic 1`.
  - `infDist_extremalHarmonic_one_ne_distTarget` refutes Eq. (3.8) at $M = 1$.
  - `bohrRogosinski_holds_beyond_bohrRadius₁_one`, `area_bohr_holds_beyond_bohrRadius₂_one`, `jacobian_bohr_holds_beyond_bohrRadius₃_one`, and `refined_bohr_holds_beyond_bohrRadius₄_one` prove that all four Bohr inequalities hold strictly for every $f \in \mathcal{P}_{\mathcal{H}}^0(1)$ on disks strictly larger than the respective claimed Bohr radii (`12/100`, `17/100`, `12/100`, and `30/100`).

### 5. Additional Source Calculation Notes

- **Left limit of $H_1$ at $r = 1^-$** (proof of Theorem 2.1, line 520; formalized in `Errata.lean`): The proof asserts $\lim_{r \to 1} H_1(r) = +\infty$, whereas $\lim_{r \to 1^-} \big(r + (1-r)\log(1-r)\big) = 1$, so `H1 M` extends continuously to $r = 1$ with finite limit $2 + 4M - (1 + 2M(1 - 2\log 2)) > 0$ (`tendsto_H1_one_left`, `not_tendsto_atTop_H1_one_left`). Root existence holds identically using the finite positive endpoint value $H_1(M, 1) > 0$ (or `exists_mem_Ioo_H1_pos`).
- **Large-$M$ lower-bound sharpness of Lemma 1.9** (line 354; formalized in `MainTheorems.lean` and `Errata.lean`): While Lemma 1.9 states the lower bound $|f(z)| \ge |z| + 2M(|z| - (1+|z|)\log(1+|z|))$ for all $M > 0$ and attains equality at $z = -|z|$ whenever the right-hand side is nonnegative (in particular across the entire Bohr parameter range $0 < M \le 1/(2(\log 4 - 1))$, proved in `norm_extremalHarmonic_neg_ofReal`), for larger $M > 1/(2(\log 4 - 1))$ the right-hand side becomes negative near $|z| = 1$. At $M = 2$ and $|z| = 9/10$, `lower_growth_extremalHarmonic_two_nine_tenths_strict_lt` proves that the lower bound is strictly negative and therefore strictly less than $|f_2(z)|$ for all $|z| = 9/10$.
- **Numerical remarks** (lines 428 and 478; outside the formal theorem scope): Remark 2.2 (after Theorem 2.3) has a typographic double decimal `0.0.347564` for $M = 0.5$, and both Remark 2.2 (`0.0371406`) and Remark 2.4 (after Theorem 2.7, `0.125838`) at $M = 1.25$ correspond to $M = 1.24$ (the actual roots of `H2` and `H4` at $M = 1.25$ are approximately `0.030895` and `0.114302`).
- **Derivative of `H2` typo** (line 591): The final term in $\frac{d}{dr} H_2(r)$ prints $8M^2 \sum_{n=2}^\infty \frac{r^{2n}}{(n-1)^2}$ instead of $8M^2 \sum_{n=2}^\infty \frac{r^{2n-1}}{(n-1)^2}$.
- **Cross-reference, background theorem, and subscript typos** (lines 305, 542, 563, 594, 598, 631, 635): Line 563 cites Eq. (3.12) where Eq. (3.13) is intended in deriving Eq. (3.14); Theorem 1.3 (line 305, an unproved background theorem about analytic functions) prints $|f(z)|^2 + \sum_{n=N}^\infty (|a_n| + |b_n|)|z|^n$ with extraneous $b_n$; line 542 prints $2r$ in place of $2r_{_M}$; and lines 594, 598, 631, and 635 omit the subscript $M$ in single occurrences of $\log(1 - r)$ (and line 635 line 3 omits $_M$ in a trailing factor $r$).
- **Pointwise Jacobian bound in Eq. (3.17)** (line 605): Writing $J_f(z) \le |h'(z)|^2$ without absolute values requires $J_f(z) \ge 0$, which holds inside `critRadius M` and holds unconditionally with $|J_f(z)| = \big||h'(z)|^2 - |g'(z)|^2\big| \le (|h'(z)| + |g'(z)|)^2$ (`IsClassPH0.complexJacobian_le`).

## Source & Attribution

- **Title**: *Bohr-Rogosinski and improved Bohr type inequalities for certain fully starlike harmonic mappings*
- **Author(s)**: Molla Basir Ahamed, Vasudevarao Allu
- **Copyright**: Copyright © 2021 Molla Basir Ahamed, Vasudevarao Allu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.04509v1 (`arXiv:2104.04509v1`, submitted 2021-04-09; `Ahamed-Allu-P3-06-04-2021.tex`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_04509/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its harmonic mapping classes, series identities, coefficient/growth/area estimates, and Bohr-type theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This repository formalizes `arXiv:2104.04509v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - The planar harmonic mapping classes $\mathcal{H}$, $\mathcal{H}_0$, and $\mathcal{P}_{\mathcal{H}}^0(M)$ (`IsClassH`, `IsClassH0`, `IsClassPH0`) on the open unit disk `Metric.ball (0 : ℂ) 1`, together with canonical decompositions `holPart` and `antiHolPart` ($g(0) = 0$), Maclaurin coefficients `holCoeff` and `antiHolCoeff`, real series closed forms (Eqs. (3.5), (3.15), (3.19), (3.22)), the extremal mapping $f_M$ (`extremalHarmonic`), and the non-holomorphic polynomial witness `polyWitness`.
  - The coefficient inequalities (Lemma 1.8) and extremal sharpness (`norm_holCoeff_extremalHarmonic`), radial derivative and growth estimates (Lemma 1.9) with upper-bound sharpness (`norm_extremalHarmonic_ofReal_nonneg`) and lower-bound sharpness for $0 < M \le 1 / (2(\log 4 - 1))$ (`norm_extremalHarmonic_neg_ofReal`), explicit univalence and sense-preserving disk $\min(1, e^{1/(2M)} - 1)$ (`critRadius`), boundary distance lower bound (Eq. (3.3)), subcritical extremal equality (Eq. (3.8) for $0 < M \le 1 / \log 4$), geometric Lebesgue area identification (`harmonicSubdiskArea`), subdisk-area upper bound (Eqs. (3.10)–(3.13)), and pointwise Jacobian estimate (Eq. (3.17)).
  - Existence and uniqueness of the four Bohr radii $r_M, r^*_M, r^{**}_M, r'_M \in (0, 1)$ (`bohrRadius₁`, `bohrRadius₂`, `bohrRadius₃`, `bohrRadius₄`) across the full parameter range $0 < M < 1 / (2(\log 4 - 1))$, the univalence comparison $r^*_M < e^{1/(2M)} - 1$, and all four main inequalities (Theorems 2.1, 2.3, 2.5, and 2.7), together with extremal sharpness for $0 < M \le 1 / \log 4$ and non-holomorphic instantiations on `polyWitness (1 / 2)`.
- **Repairs, regime restrictions, and unformalized computational remarks**:
  - Theorems 2.3 and 2.7 are formalized using the corrected Bohr equations `H2` and `H4` derived from their defining power series (Eq. (3.16) and the $M$-corrected form of Eq. (3.23) rather than Eqs. (2.4) and (2.8)), and Theorem 2.5 is proved both at the literal Eq. (2.6) root `bohrRadius₃` and at the corrected sharp root `bohrRadius₃Sharp` of `H3Sharp` (without the spurious $+ r$ term in Eqs. (3.18)/(2.6)).
  - Sharpness via `extremalHarmonic M` is proved on $0 < M \le 1 / \log 4$; in the supercritical subrange $1 / \log 4 < M < 1 / (2(\log 4 - 1))$, Eq. (3.2), Eq. (3.8), and sharpness fail at $M = 1$, and for $M > 1 / (2(\log 4 - 1))$ the lower growth bound in Lemma 1.9 becomes negative near $|z| = 1$ (refuted at $M = 2, |z| = 9/10$), as formalized in [`Papers/arxiv_2104_04509/Errata.lean`](Papers/arxiv_2104_04509/Errata.lean) and documented in `## Formalization Notes`.
  - Numerical decimal tables and illustrative root plots in Section 2 Remarks are informal illustrations outside the formal theorem scope.

## Module Mapping

| Source Section (`Ahamed-Allu-P3-06-04-2021.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1 (Eq. (1.7)), §3 (Eqs. (3.5), (3.7), (3.15), (3.22)) | Classes $\mathcal{H}, \mathcal{H}_0, \mathcal{P}_{\mathcal{H}}^0(M)$, canonical decomposition $h + \bar{g}$, Maclaurin coefficients, series closed forms, `extremalHarmonic`, `polyWitness` | [`Papers/arxiv_2104_04509/Defs.lean`](Papers/arxiv_2104_04509/Defs.lean) |
| §2 (Eqs. (2.2), (2.6)), §3 (Eqs. (3.3), (3.16), (3.19), (3.23)) | Series functionals, `distTarget`, Bohr equations `H1`–`H4`, unique roots `bohrRadius₁`–`bohrRadius₄`, bound $r^*_M < e^{1/(2M)} - 1$, $M = 1$ estimates | [`Papers/arxiv_2104_04509/BohrRadii.lean`](Papers/arxiv_2104_04509/BohrRadii.lean) |
| §1 (Lemmas 1.8–1.9), §3 (Eqs. (3.3), (3.8), (3.10)–(3.13), (3.17)) | Sharp coefficient bounds, derivative & radial growth bounds, univalence radius `critRadius`, boundary distance estimates, `harmonicSubdiskArea` & Lebesgue volume identity, Jacobian bound | [`Papers/arxiv_2104_04509/CoefficientGrowth.lean`](Papers/arxiv_2104_04509/CoefficientGrowth.lean) |
| §1 (Lemmas 1.8–1.9 sharpness), §2 (Theorems 2.1, 2.3, 2.5, 2.7) | Coefficient & lower-growth sharpness, main Bohr-Rogosinski, subdisk-area, Jacobian (including `H3Sharp` / `bohrRadius₃Sharp`), and refined Bohr theorems, sharpness for $0 < M \le 1 / \log 4$, and `polyWitness (1 / 2)` witnesses | [`Papers/arxiv_2104_04509/MainTheorems.lean`](Papers/arxiv_2104_04509/MainTheorems.lean) |
| §1–3 (Lemma 1.9, Eqs. (2.4), (2.6), (2.8), (3.2), (3.8), (3.23), $H_1(1^-)$) | Compiling genuine-carrier counterexamples on `extremalHarmonic` and `IsClassPH0` for compiled-source discrepancies | [`Papers/arxiv_2104_04509/Errata.lean`](Papers/arxiv_2104_04509/Errata.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2104_04509
lake exe module-system Papers.arxiv_2104_04509
```
