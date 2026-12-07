# Formalization of `arXiv:2103.07816v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization and mathematical verification in Lean 4 of Mengkun Zhu, Chuanzhong Li, and Yang Chen, *Painlevé V for a Jacobi unitary ensemble with random singularities* (`arXiv:2103.07816v1`), developed in `namespace Papers.arxiv_2103_07816` under **standard Lean axioms**. All sound definitions and upstream identities are proved, while the main claim (`Theorem 2.1`, `main.tex:171-185`), stated weight domain (`main.tex:88, 118`), and 14 intermediate Section 3 equations are formally refuted under standard Lean axioms (see [Formalization Notes](#formalization-notes)), with strictly dependent downstream equations omitted.

## Scope

This repository formalizes every compiled definition, existence and regularity property, symmetry and recurrence identity, ladder-operator formula, compatibility condition, and sound parameter-derivative identity of `arXiv:2103.07816v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `RH`/`GRH` conjecture axioms, and zero custom pillars.

Because the source preprint's main claim (`Theorem 2.1`, `main.tex:171-185`), stated weight domain (`main.tex:88, 118`), and 14 intermediate Section 3 equations fail under all standing assumptions of the paper, this formalization **proves all sound definitions and upstream/independent identities** and commits **formal disproofs under standard Lean axioms** for every refuted equation and for Theorem 2.1, while omitting strictly dependent downstream equations without conditional wrappers.

## Formalization Notes

The notes below record verified mathematical discrepancies in Mengkun Zhu, Chuanzhong Li, and Yang Chen, *Painlevé V for a Jacobi unitary ensemble with random singularities* (`arXiv:2103.07816v1`), together with their formal counterexamples and disproofs in `namespace Papers.arxiv_2103_07816` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Stated Weight and Parameter Domain (`main.tex:88, 118, 183`, Eq. (1.1))

- **Source statement**: The abstract and Section 1 define
  $w(z) = (1 - z^2)^{\alpha} \exp(-t / (z^2 - k^2))$ for $z, k \in [-1, 1]$ and $\alpha, t > 0$ (`main.tex:88, 118`, Eq. (1.1)), and Theorem 2.1 sets $\varepsilon = -\alpha / k^2$ and $\eta = -1 / (2 k^4)$ (`main.tex:183`).
- **Note**:
  1. When $k \in [-1, 1] \setminus \{0\}$ and $\alpha, t > 0$, we have $z^2 - k^2 < 0$ for $|z| < |k|$, so $-t / (z^2 - k^2) \to +\infty$ as $|z| \to |k|^-$. Hence $Q(z)^2 w(z)$ fails to be integrable on $[-1, 1]$ (`lintegral = ⊤`) for every nonzero polynomial $Q$, and no monic orthogonal polynomial system exists.
  2. When $k = 0$, $z^2 - k^2 = z^2 \ge 0$ makes $w$ integrable and orthogonal polynomials exist (`Papers.arxiv_2103_07816.isMonicOrthogonalOn_singularJacobi_zero`), but the parameter denominators $k^2$ and $k^4$ in $\varepsilon$ and $\eta$ vanish, making the stated domain $k \in [-1, 1]$ jointly impossible.
- **Formalization**:
  - `Papers.arxiv_2103_07816.not_integrableOn_polySq_mul_singularJacobiWeight`, `Papers.arxiv_2103_07816.not_integrableOn_singularJacobiWeight`, `Papers.arxiv_2103_07816.lintegral_singularJacobiWeight_eq_top`, `Papers.arxiv_2103_07816.not_exists_isMonicOrthogonalOn_singularJacobi_nonzero`, and `Papers.arxiv_2103_07816.theorem_2_1_stated_domain_impossible` (`DomainAnalysis.lean`).
  - To analyze the remaining algebraic and differential derivations faithfully on a well-posed domain, all Section 2–3 constructions are established on the extended regular domain $1 < |k|, \alpha > 0$ (`Papers.arxiv_2103_07816.isMonicOrthogonalOn_singularJacobi`, `hasLadderIBP_singularJacobi`, `hasWeightParamDeriv_singularJacobi`).

### 2. Specialization Step Eq. (3.3) and Compiled Eq. (3.4) (`main.tex:235, 241`)

- **Source statement**: Starting from the sound `(S_2)` compatibility relation `(k^2 - 1)(b_{n+1} - b_n) = β_n(R_{n-1} + 2n + 2α - 1) - β_{n+1}(R_{n+1} + 2n + 2α + 3) + k^2` (`main.tex:231`), the paper sets $k \to 0$ to write Eq. (3.3) (`main.tex:235`), and then compares Eq. (3.3) with the general-`k` identity Eq. (3.2a) (`main.tex:217`) to deduce compiled Eq. (3.4) (source label `yanjin-4`, `main.tex:241`; distinct from compiled Eq. (3.24), which carries source label `3.4`): `a_n = R_n + 2n + 2α + 1`.
- **Note**: Omitting the $(k^2 - 1)$ factor and $+k^2$ term means Eq. (3.3) does not hold when $k \ne 0$ (in particular, on $1 < |k|, \alpha > 0$ at $n = 0$ whenever $2t < (2\alpha + 3)(k^2 - 1)$). Furthermore, for all $1 < |k|$, $\alpha > 0$, $t > 0$, and $n \ge 0$, we have $a_n > 2n + 2\alpha + 1$ (`auxA_gt`) while $R_n < 0$ (`auxR_neg`), so `a_n - (R_n + 2n + 2α + 1) > 2t / k^2 > 0` everywhere on the regular domain.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2103_07816.eq_yanjin_3_false_of_lt`, `Papers.arxiv_2103_07816.eq_yanjin_3_false` (`Refutation.lean`).
  - `Papers.arxiv_2103_07816.eq_3_4_discrepancy`, `Papers.arxiv_2103_07816.eq_3_4_strict_lt`, `Papers.arxiv_2103_07816.eq_3_4_false` (`Refutation.lean`).

### 3. Partial-Fraction Extraction from `(S_2')` (`main.tex:265-269, 275-293`)

- **Source statement**: Substituting Eqs. (3.1a)–(3.1b) into `(S_2')` yields two systems, Eqs. (3.6)–(3.12) (`main.tex:263-269`) and Eqs. (3.13)–(3.19) (`main.tex:273-279`), followed by Eq. (3.20) (`main.tex:282-286`) and Eq. (3.21) (`main.tex:290-293`).
- **Note**:
  - Only Eq. (3.6) / Eq. (3.13) (`s2prime_b_sq`) and Eq. (3.7) / Eq. (3.14) (`s2prime_r_sq`) are valid.
  - Because partial-fraction decomposition over $z^2$ of `(S_2')` has a common quadratic denominator `(1 - z^2)(z^2 - k^2)^2`, expanding `z^2` around `1` vs `k^2` yields the true pole-3 relation `Papers.arxiv_2103_07816.s2prime_k_pole_three` (`r_n^2 - 2t r_n + 2k^2 (b_n - n)(r_n - t) = β_n k^2 (R_n (a_{n-1} - 2(n-1) - 2α - 1) + R_{n-1} (a_n - 2n - 2α - 1))`) rather than Eq. (3.12) / Eq. (3.19), and the remaining equations (Eqs. (3.8)–(3.12), Eqs. (3.15)–(3.19), Eq. (3.20), Eq. (3.21)) misattribute mixed cross-terms and signs.
- **Lean 4 counterexamples and amended statements** (`LadderIdentities.lean`, `Refutation.lean`):
  - Sound identities and repair: `s2prime_b_sq`, `s2prime_r_sq`, `Papers.arxiv_2103_07816.s2prime_k_pole_three`.
  - Universal `(S_2')` residue disproofs (`1 < |k|, α > 0, t > 0` at `n = 1`) for Eq. (3.8), Eq. (3.15), Eq. (3.18), and Eq. (3.12)/Eq. (3.19) (`main.tex:265, 269, 275, 278, 279`): `Papers.arxiv_2103_07816.eq_s3_3_false`, `Papers.arxiv_2103_07816.eq_s3_prime_3_false`, `Papers.arxiv_2103_07816.eq_s3_prime_6_false`, `Papers.arxiv_2103_07816.eq_s3_7_false`.
  - Universal small-`t` disproof for Eq. (3.10) (`main.tex:267`) at `n = 1` whenever `2 k^2 t < (k^2 - 1)^4`: `Papers.arxiv_2103_07816.eq_s3_5_false_of_lt`, `Papers.arxiv_2103_07816.eq_s3_5_false`.
  - Concrete small-`t` disproofs (`k = 2, α = 1, n = 1, 0 < t ≤ 1/100`) for Eq. (3.9), Eq. (3.16), Eq. (3.11), Eq. (3.17) (`main.tex:266, 268, 276, 277`), and Eq. (3.20)–(3.21) (`main.tex:282-293`): `Papers.arxiv_2103_07816.eq_s3_4_false`, `Papers.arxiv_2103_07816.eq_s3_prime_4_false`, `Papers.arxiv_2103_07816.eq_s3_6_false`, `Papers.arxiv_2103_07816.eq_s3_prime_5_false`, `Papers.arxiv_2103_07816.eq_zhu2_32_false`, and `Papers.arxiv_2103_07816.eq_2_33_false`.

### 4. Main Result (`Theorem 2.1`, `main.tex:171-185`) and Strictly Dependent Riccati/ODE Steps (`main.tex:350-385`)

- **Source statement**: Theorem 2.1 (`main.tex:171-185`) asserts that $\Phi_n(t) = (R_n(t) + 2n + 2\alpha + 1)/(2n + 2\alpha + 1)$ satisfies the Painlevé V equation with $(\gamma, \delta, \varepsilon, \eta) = ((2n + 2\alpha + 1)^2 / 8, -1/8, -\alpha/k^2, -1/(2k^4))$.
- **Note**:
  1. On the stated domain $k \in [-1, 1]$, orthogonal polynomials fail to exist ($k \ne 0$) or the ODE parameters $\varepsilon, \eta$ have zero denominators ($k = 0$).
  2. On the regular domain $1 < |k|, \alpha > 0$, the desingularized ratio $Q_n(t) = R_n(t)/t$ extends as a $C^1$ function through $t = 0$ with $-(2 / (k^2 - 1)) \le Q_n(0) \le -(2 / k^2) < 0$ (`auxRRatio_bounds`, `auxRRatio_differentiable_and_continuous_deriv`), so $\Phi_n'(t)$ is continuous on $[0, \infty)$ while $t \Phi_n''(t) \to -\alpha/k^2 - (2n + 2\alpha + 1)/(k^4 Q_n(0))$ as $t \to 0^+$ if the ODE held. Whenever $(2n + 1) k^2 > 2n + 2\alpha + 1$, this limit is strictly positive, forcing $\Phi_n'(t) \to -\infty$ as $t \to 0^+$, a contradiction on any neighborhood $(0, \delta)$.
  3. Downstream results not formalized (depend on the refuted Eq. (3.8), Eq. (3.15), Eq. (3.21), and Theorem 2.1): coupled Riccati equation Eq. (3.26) (`main.tex:350-355`), factored algebraic-differential product (`main.tex:365-367`), coupled Riccati equation Eq. (3.27) (`main.tex:370-375`), second-order ODE for `R_n(t)` (`main.tex:379-383`), and the concluding affine reduction step (`main.tex:385`).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2103_07816.theorem_2_1_false_of_sq_gt`, `Papers.arxiv_2103_07816.theorem_2_1_false_regular_domain`, `Papers.arxiv_2103_07816.theorem_2_1_false_forall` (`Refutation.lean`).
  - Joint regular-domain non-vacuity witness: `Papers.arxiv_2103_07816.singularJacobi_regular_joint_nonvacuity` (`Refutation.lean`).

## Source & Attribution

- **Title**: *Painlevé V for a Jacobi unitary ensemble with random singularities*
- **Author(s)**: Mengkun Zhu, Chuanzhong Li, Yang Chen
- **Copyright**: Copyright © 2021 Mengkun Zhu, Chuanzhong Li, Yang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07816 (`arXiv:2103.07816v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [Papers/arxiv_2103_07816.lean](Papers/arxiv_2103_07816/) — Root export module importing the six paper submodules.
- [Defs.lean](Papers/arxiv_2103_07816/Defs.lean) — Weight `singularJacobiWeight`, external potential derivative `singularJacobiPotDeriv`, difference-quotient kernel `singularJacobiKernel`, subleading coefficient `subCoeffTwo`, Section 3 integrals `auxR`/`auxA`/`auxLittleR`/`auxB`, affine transform `phiTransform`, Painlevé V coefficients and predicate `PainleveVOdeEq`/`SatisfiesPainleveVAt`, and non-vacuity witness `satisfiesPainleveVAt_const_neg_one`.
- [DomainAnalysis.lean](Papers/arxiv_2103_07816/DomainAnalysis.lean) — Stated-domain (`k ∈ [-1, 1]`) non-integrability and denominator impossibility, `k = 0` orthogonal polynomial existence, and regular-domain (`1 < |k|, 0 < α`) continuity, moment integrability, Gram--Schmidt existence `isMonicOrthogonalOn_singularJacobi`, ladder IBP `hasLadderIBP_singularJacobi`, and parameter differentiability `hasWeightParamDeriv_singularJacobi`.
- [LadderOperators.lean](Papers/arxiv_2103_07816/LadderOperators.lean) — Parity symmetry (`poly_comp_neg_eq`, `monicRecAlpha_eq_zero`), three-term recurrence Eq. (2.1) (`three_term_recurrence_even`), Eq. (2.2) (`monicRecBeta_eq_subCoeffTwo_sub`), telescoping sum (`sum_monicRecBeta_eq_neg_subCoeffTwo`), and explicit Chen--Ismail expansions Eq. (3.1a) (`chenIsmailA_eq`) and Eq. (3.1b) (`chenIsmailB_eq`).
- [LadderIdentities.lean](Papers/arxiv_2103_07816/LadderIdentities.lean) — Sound `(S_1)` (`s1_b_add`, `s1_r_add`), `(S_2)` (`s2_b_sub`, `s2_r_sub`, `s2_compat`, `s2_compat_aux`), telescoped Eq. (3.5) (`zhu_2_23`), sound `(S_2')` relations (`s2prime_b_sq`, `s2prime_r_sq`, and corrected pole-3 identity `s2prime_k_pole_three`), and sound `t`-derivative equations (`hasDerivAt_normSq_singularJacobi`, `hasDerivAt_log_normSq_singularJacobi`, Eq. (3.22) `tderiv_monicRecBeta_eq`, Eq. (3.23) `hasDerivAt_subCoeffTwo`, compiled Eq. (3.24) [source label `3.4`, distinct from compiled Eq. (3.4)] `recurrence_div_normSq_eq`, Eq. (3.25) `tderiv_subCoeffTwo_eq`).
- [RegularAsymptotics.lean](Papers/arxiv_2103_07816/RegularAsymptotics.lean) — Desingularized ratio `auxRRatio`, uniform two-sided bounds on `R_n, a_n, r_1, b_1, β_1`, `C^1` regularity (`auxRRatio_differentiable_and_continuous_deriv`, `aux_differentiableAt`), sound differentiated identities (`tderiv_zhu_2_23_eq`, `tderiv_zhu_2_23_elim_eq`, `tderiv_monicRecBeta_elim_eq`), and explicit `(k = 2, α = 1, n = 1)` small-`t` estimates (`concrete_k2_alpha1_bounds`).
- [Refutation.lean](Papers/arxiv_2103_07816/Refutation.lean) — Regular-domain lowering/raising operator equations (`lowering_operator_eq`, `raising_operator_eq`), all universal and concrete Section 3 disproofs, the formal refutations of Theorem 2.1 (`theorem_2_1_false_of_sq_gt`, `theorem_2_1_false_regular_domain`, `theorem_2_1_false_forall`), and joint non-vacuity witness `singularJacobi_regular_joint_nonvacuity`.

## Verification

Verified on frozen `HEAD` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2103_07816`
- `lake exe axioms --module Papers.arxiv_2103_07816`
