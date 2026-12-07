# Formalization of *q-Heun equation and initial-value space of q-Painlevé equation* (`arXiv:2110.13860v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, blow-up and parameter-restriction reductions,
gauge transformations, and degeneration limits in Shoko Sasaki, Shun Takagi, and Kouichi Takemura,
*q-Heun equation and initial-value space of q-Painlevé equation* (`arXiv:2110.13860v1`), verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorem axioms and zero unproven conjecture hypotheses.

## Formalization Notes

The notes below record five typographical discrepancies encountered while formalizing the compiled
LaTeX source `main.tex` of Shoko Sasaki, Shun Takagi, and Kouichi
Takemura, *q-Heun equation and initial-value space of q-Painlevé equation* (`arXiv:2110.13860v1`).
Each item arises directly from the preceding operator algebra in the same subsection and is paired
with a machine-checked counterexample over `ℚ` on an eight-distinct-parameter tuple satisfying all
standing hypotheses of the paper ($\kappa_1, \kappa_2, \nu_1, \dots, \nu_8 \neq 0$ with
$\kappa_1^2 \kappa_2^2 = q \nu_1 \cdots \nu_8$, or $h_1, h_2, u_1, \dots, u_8 \neq 0$ with
$h_1^2 h_2^2 = q u_1 \cdots u_8$).

---

### 1. Section 1 & Section 2.1.1 (`main.tex` lines 136, 206, 211; `arXiv:2110.13860v1`): $q$-$P(D_5^{(1)})$ Blow-Up at $P_5$ ($h_3$ Ratio)

- **Printed formula (`arXiv:2110.13860v1`, `main.tex` lines 136, 206, 211)**: After setting $f_1 = 0$
  in the blow-up $(f, g) = (f_1, f_1 g_1 + \nu_5 / \kappa_2)$, Eq. (2.2) on line 200
  obtains the constant term
  $$\frac{q^2 \nu_1 \nu_2 \nu_3 \nu_4 \nu_5}{\kappa_2} + \frac{\kappa_1^2 \kappa_2}{\nu_5 \nu_7 \nu_8}.$$
  Dividing by $\nu_1 \nu_2$ and applying $\kappa_1^2 \kappa_2^2 = q \nu_1 \cdots \nu_8$ gives
  $$\frac{q^2 \nu_3 \nu_4 \nu_5}{\kappa_2} + \frac{q \nu_3 \nu_4 \nu_6}{\kappa_2}.$$
  Lines 136, 206, and 211 write the parameter correspondence as $h_3 = q \nu_6 / \nu_5$, for which
  $$(l_1 l_2 l_3 l_4 h_1 h_2)^{1/2} (h_3^{1/2} + h_3^{-1/2})
    = \frac{q^{3/2} \nu_3 \nu_4 \nu_5^{1/2} \nu_6^{1/2}}{\kappa_2}
      \left(\frac{q^{1/2} \nu_6^{1/2}}{\nu_5^{1/2}} + \frac{\nu_5^{1/2}}{q^{1/2} \nu_6^{1/2}}\right)
    = \frac{q^2 \nu_3 \nu_4 \nu_6}{\kappa_2} + \frac{q \nu_3 \nu_4 \nu_5}{\kappa_2},$$
  swapping the $q^2$ and $q$ weights on $\nu_5$ and $\nu_6$.
- **Amended correspondence**: $h_3 = q \nu_5 / \nu_6$ (`h₃Half ^ 2 = qHalf ^ 2 * ν₅ / ν₆` in
  `Papers.arxiv_2110_13860.D5.d5_P5_eq_qHeun`; note that Section 2.2.1 line 408 of the same
  preprint uses $h_4 = q \nu_5 / \nu_6$).
- **Counterexample**: `Papers.arxiv_2110_13860.D5.erratum_d5_P5_h3_counterexample` over
  `ℚ` (`ν = (4, 9, 25, 49, 121, 169, 289, 361)`, `qHalf = 2 / 3`, `κ₁ = 20`, `κ₂ = 323323`,
  `g₁ = 43`, `z = 29`, `y = 1`).

---

### 2. Section 2.1.5 (`main.tex` line 326; `arXiv:2110.13860v1`): $q$-$P(D_5^{(1)})$ Restriction $f = \nu_3$ (Accessory Parameter $E$)

- **Printed formula (`arXiv:2110.13860v1`, `main.tex` line 326)**: Substituting $f = \nu_3$ into
  $\frac{q}{\nu_1 \nu_2} (z - \nu_3) L_1 y(z) = 0$, line 326 writes the linear $z$-term inside the
  negated bracket as
  $$-\left(\frac{(\nu_3 \nu_7 - \kappa_1)(\nu_4 \nu_7 - \kappa_1)}{\nu_1 \nu_2 \nu_3 \nu_7 \nu_7}\frac{1}{g}
    + \frac{\nu_3}{\nu_1} + \frac{\nu_3}{\nu_2}
    + \frac{q \nu_4 \nu_5}{\kappa_2} + \frac{q \nu_4 \nu_6}{\kappa_2}\right) z,$$
  with $(\nu_4 \nu_7 - \kappa_1)$ and $\nu_7 \nu_7$ in the $(1 / g)$-coefficient and a $+$ sign
  inside the inner parenthesis.
- **Amended formula**: Expanding $\frac{q}{\nu_1 \nu_2}(z - \nu_3) \cdot
  \frac{(z - \kappa_1 / \nu_7)(z - \kappa_1 / \nu_8)}{q(\nu_3 - z)} \frac{1}{g}$ at $z$-degree $1$
  yields
  $$-\left(-\frac{(\nu_3 \nu_7 - \kappa_1)(\nu_3 \nu_8 - \kappa_1)}{\nu_1 \nu_2 \nu_3 \nu_7 \nu_8}\frac{1}{g}
    + \frac{\nu_3}{\nu_1} + \frac{\nu_3}{\nu_2}
    + \frac{q \nu_4 \nu_5}{\kappa_2} + \frac{q \nu_4 \nu_6}{\kappa_2}\right) z,$$
  formalized in `Papers.arxiv_2110_13860.D5.d5Restr3E` and `d5_restr3_eq_qHeun`.
- **Counterexample**: `Papers.arxiv_2110_13860.D5.erratum_d5_restr3_E_counterexample`
  over `ℚ` on the same eight distinct square parameters at `g = 43`, `z = 29`, `y = 1`.

---

### 3. Section 2.2.2 (`main.tex` line 445; `arXiv:2110.13860v1`): $q$-$P(E_6^{(1)})$ Blow-Up at $P_7$ ($h_1$ Parameter)

- **Printed formula (`arXiv:2110.13860v1`, `main.tex` line 445)**: After transforming the $P_7$
  blow-up limit equation, lines 437–440 obtain the degree-three $q$-Heun equation
  $$(z - q \nu_2)(z - q \nu_3)(z - q \nu_4) u(z / q)
    + (z - \nu_1)\left(z - \frac{\kappa_1}{\nu_7 q}\right)\left(z - \frac{\kappa_1}{\nu_8}\right) u(q z)
    + \left[-(q^{1/2} + q^{-1/2}) z^3 + q^{1/2}\left(\nu_1 + \nu_2 + \nu_3 + \nu_4
      + \frac{\kappa_1}{\nu_7 q} + \frac{\kappa_1}{\nu_8}\right) z^2 - E z + \cdots\right] u(z) = 0.$$
  Comparing with Eq. (2.3), line 445 prints $h_1 = q^{1/2} \nu_1$ alongside
  $l_1 = q^{1/2} \nu_1$, omitting $\nu_2$ from both the backward-shift roots $(z - h_i q^{1/2})$ and
  the $z^2$-sum $h_1 + h_2 + h_3 + l_1 + l_2 + l_3$.
- **Amended correspondence**: $h_1 = q^{1/2} \nu_2$, $h_2 = q^{1/2} \nu_3$, $h_3 = q^{1/2} \nu_4$,
  $l_1 = q^{1/2} \nu_1$, $l_2 = \kappa_1 / (q^{1/2} \nu_7)$, $l_3 = q^{1/2} \kappa_1 / \nu_8$,
  formalized in `Papers.arxiv_2110_13860.E6.e6_P7_eq_qHeun`.
- **Counterexample**: `Papers.arxiv_2110_13860.E6.erratum_e6_P7_h1_counterexample` over
  `ℚ` (`ν = (4, 9, 25, 49, 121, 169, 289, 361)`, `qHalf = 2 / 3`, `κ₁ = 20`, `κ₂ = 323323`,
  `f₁ = 41`, `z = 29`, `u = 1`).

---

### 4. Section 2.3.3 (`main.tex` line 644; `arXiv:2110.13860v1`): $q$-$P(E_7^{(1)})$ Restriction $f = \kappa_1 / \nu_5$ (Numerator Indices)

- **Printed formula (`arXiv:2110.13860v1`, `main.tex` line 644)**: Under the restriction
  $f = \kappa_1 / \nu_5$ and gauge transformation $u(z) = z^\lambda y(z)$ ($q^\lambda = q^{1/2} \kappa_2 / \kappa_1$),
  line 644 writes the $z^2$-coefficient of the degree-four $q$-Heun equation as
  $$-q^{3/2}\left(\frac{(\kappa_1 - \kappa_2)(\kappa_1 - \nu_1 \nu_5)(\kappa_1 - \nu_1 \nu_6)
    (\kappa_1 - \nu_1 \nu_7)(\kappa_1 - \nu_1 \nu_8)}{\kappa_1^2 \kappa_2 \nu_5 (\nu_5 - \kappa_1 g)}
    + K_2\right) z^2,$$
  where $K_2$ does not depend on $z$ or $g$.
- **Amended formula**: In $L_1$, the $g$-pole at $f g = 1$ (i.e., $g = \nu_5 / \kappa_1$) comes
  solely from the second term of $L_1$ on line 521, which contains
  $(g \nu_1 - 1)(g \nu_2 - 1)(g \nu_3 - 1)(g \nu_4 - 1)$. Evaluating its residue at
  $f = \kappa_1 / \nu_5$ replaces the repeated $\nu_1 \nu_5, \nu_1 \nu_6, \nu_1 \nu_7, \nu_1 \nu_8$
  products by $\nu_1 \nu_5, \nu_2 \nu_5, \nu_3 \nu_5, \nu_4 \nu_5$:
  $$-q^{3/2}\left(\frac{(\kappa_1 - \kappa_2)(\kappa_1 - \nu_1 \nu_5)(\kappa_1 - \nu_2 \nu_5)
    (\kappa_1 - \nu_3 \nu_5)(\kappa_1 - \nu_4 \nu_5)}{\kappa_1^2 \kappa_2 \nu_5 (\nu_5 - \kappa_1 g)}
    + K_2\right) z^2,$$
  formalized in `Papers.arxiv_2110_13860.E7.e7Restr5E` (with explicit closed-form `e7Restr5K2`)
  and `e7_restr5_eq_qHeun`, while retaining the unedited expression as `e7Restr5EPaper`.
- **Counterexample**: `Papers.arxiv_2110_13860.E7.erratum_e7_restr5_no_const_K2` proves
  over `ℚ` on the eight distinct positive parameters `ν = (4, 9, 25, 49, 121, 169, 289, 361)` with
  `qHalf = 2 / 3`, `κ₁ = 20`, `κ₂ = 323323`, `z = 29`, and `u = 1` that no $g$-independent constant
  $K_2 \in \mathbb{Q}$ makes `e7Restr5EPaper` agree with the rescaled $L_1$ operator at both
  $g = 43$ and $g = 47$.

---

### 5. Section 3, Theorem 3.1 (`main.tex` line 731; `arXiv:2110.13860v1`): $q$-$P(E_8^{(1)})$ Degenerated Coefficient $B^0(z)$ (Exponent of $h_1$)

- **Printed formula (`arXiv:2110.13860v1`, `main.tex` line 731)**: In Theorem 3.1, the second
  fractional term of $B^0(z)$ is printed as
  $$+\frac{q z (h_1^{1/2} + q u_1)}{2 h_1^{1/2} (z + h_1^{1/2})(z + q h_1^{1/2})}
    \prod_{j=2}^8 (h_1^{1/2} + u_j),$$
  whereas the first fractional term on line 730 has denominator
  $2 h_1^{7/2} (z - h_1^{1/2})(z - q h_1^{1/2})$.
- **Amended formula**: In the proof of Theorem 3.1, Eq. (3.8) on lines 820–821 has
  $2 h_1^{5/2}$ in both fractional terms of $H(z)$; multiplying Eq. (3.7) by
  $-q / h_1$ yields $2 h_1^{7/2}$ in both fractional terms of $B^0(z)$, which is also required to
  obtain $\tilde{B}^0(x)$ in Eq. (3.9) on line 838 under $u_j = h_1^{1/2} v_j$
  ($j \ge 2$), $u_1 = q^{-1} h_1^{1/2} v_1$, and $z = (q h_1)^{1/2} x$. Formalized as
  `Papers.arxiv_2110_13860.E8.coeffBZero` (retaining the printed formula as `coeffBZeroPaper`).
- **Counterexample**: `Papers.arxiv_2110_13860.E8.erratum_thm31_BZeroPaper_not_const_diff`
  and `Papers.arxiv_2110_13860.E8.erratum_thm31_BZeroPaper_no_const_C0'` over `ℚ`
  (`u = (1, -1, 3, -3, 4, -4, 6, -6)`, `q = 1 / 4`, `h₁ = 4`, `h₂ = 9`, `c₁ = 1`, `c₂ = 0`,
  `z ∈ {5, 7}`) prove that no $z$-independent constant $C_0'$ makes `coeffBZeroPaper` match the
  $\varepsilon \to 0$ limit of the rescaled $L_1$ operator at both $z = 5$ and $z = 7$.

## Source & Attribution

- **Title**: *q-Heun equation and initial-value space of q-Painlevé equation*
- **Author(s)**: Shoko Sasaki, Shun Takagi, Kouichi Takemura
- **Copyright**: Copyright © 2021 Shoko Sasaki, Shun Takagi, Kouichi Takemura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13860 (`arXiv:2110.13860v1`); arXiv `math.CA` (submitted 2021-10-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2110.13860v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All declarations reside in `namespace Papers.arxiv_2110_13860` (and sub-namespaces `.D5`, `.E6`,
`.E7`, `.E8`, `.RvD`) and are stated on canonical upstream carriers:

- **Infinite $q$-Pochhammer symbols & complex powers**: `TauCeti.qPochhammerInf` over complete
  normed fields with `‖q‖ < 1`, together with `Complex.cpow` and `Complex.exp` on `ℂ` for complex
  power gauge multipliers $z^\lambda$ and trigonometric/exponential Ruijsenaars–van Diejen shifts.
- **Algebraic polynomials & topological limits**: Mathlib's `Polynomial K` for the degree-8 and
  degree-7 parameter polynomials $U(z), U_7(z)$, Chebyshev-type basis $S_m$, and Yamada's quartic
  polynomials $P_n, P_d$, and `Filter.Tendsto` along the punctured neighborhood filter
  `𝓝[≠] (0 : 𝕜)` over any `[NormedField 𝕜]` for the $\varepsilon \to 0$ degeneration limit in
  Section 3.
- **Dual field-level and complex-analytic reductions**: Every $q$-Heun gauge reduction in Sections
  2.2 ($E_6^{(1)}$) and 2.3 ($E_7^{(1)}$) is proved both algebraically over an arbitrary `[Field K]`
  (for any shift-character/Pochhammer factors satisfying the functional equations) and concretely
  on `ℂ` using `w ^ lam` and `TauCeti.qPochhammerInf` for `0 < qHalf < 1` (or `0 < qHalf` when no
  infinite $q$-Pochhammer factor is needed).
- **Explicit accessory constants**: Where the preprint leaves $(z, g)$-independent or
  $(z, c_1, c_2)$-independent additive constants implicit ($K_2$ in Section 2.3.3 and $C, C_0'$ in
  Section 3), this formalization supplies explicit closed-form rational expressions
  (`E7.e7Restr1K2`, `E7.e7Restr5K2`, `E8.constC`) and proves exact operator identities.

Five typographical discrepancies in printed formulas of `arXiv:2110.13860v1` are documented with
machine-checked rational counterexamples in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source section (`main.tex`) | Principal contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2110_13860/Defs.lean` | §1 (Eq. (1.1)), §2 (Prop. 2.1, Eqs. (2.1), (2.3), (2.6)) | Second-order $q$-difference operator `qDiffEval`; power, integer-power, `Complex.cpow`, and `TauCeti.qPochhammerInf` gauge transformations (Proposition 2.1); canonical $q$-Heun operators `qHeunD5Eval`, `qHeunE6Eval`, `qHeunE7Eval`; complex non-vacuity witness `prop_GT_complex_witness`. |
| `Papers/arxiv_2110_13860/D5.lean` | §1 (Eq. (1.2)), §2.1 (§2.1.1, Eq. (2.2), lines 95–333) | $q$-$P(D_5^{(1)})$ evolution relations `qPainleveD5FRel`, `qPainleveD5GRel` and blow-up resolution `fTimeEvol_blowup_P5_eq`; Lax pair `l1Eval`, `l2Eval`; blow-up reductions at $P_1, \dots, P_8$ (`d5_P1_eq_qHeun`–`d5_P8_eq_qHeun`) and parameter restrictions $f = \kappa_1/\nu_{7,8}$, $f = \nu_{3,4}$ (`d5_restr7_eq_qHeun`, `d5_restr8_eq_qHeun`, `d5_restr3_eq_qHeun`, `d5_restr4_eq_qHeun`); rational non-vacuity witness and formalization notes counterexamples. |
| `Papers/arxiv_2110_13860/E6.lean` | §2.2 (Eqs. (2.4), (2.5), lines 334–505) | $q$-$P(E_6^{(1)})$ evolution relations and Lax pair `l1Eval`, `l2Eval`; blow-up reductions at $P_5, P_6$, $P_7, P_8$, and $P_1, \dots, P_4$ plus parameter restrictions $f = \kappa_1/\nu_{7,8}$ and $f = \nu_{1,\dots,4}$ to `qHeunE6Eval` (`_eq_qHeun`, `_eq_qHeun_cpow`, `_eq_qHeun_complex`); complex non-vacuity witness and $P_7$ formalization note counterexample. |
| `Papers/arxiv_2110_13860/E7Blowups.lean` | §2.3, §2.3.1, §2.3.2 (lines 506–619) | $q$-$P(E_7^{(1)})$ evolution relations; literal 4-term `l1RawEval` and `qDiffEval`-decomposed `l1Eval` (`l1RawEval_eq_l1Eval`) plus `l2Eval`; blow-up reductions at $P_1, \dots, P_4$ (`e7_P1_eq_qHeun`, `e7_Pi_eq_qHeun_cpow`) and $P_5, \dots, P_8$ (`e7_P5_eq_qHeun`, `e7_P5i_eq_qHeun_cpow`) to `qHeunE7Eval`. |
| `Papers/arxiv_2110_13860/E7.lean` | §2.3.3 (lines 620–651) | Parameter restrictions $f = \nu_{1,\dots,4}$ (`e7Restr1K2`, `e7_restr1_eq_qHeun`, `e7_restri_eq_qHeun_cpow`) and $f = \kappa_1/\nu_{5,\dots,8}$ (`e7Restr5K2`, `e7_restr5_eq_qHeun`, `e7_restr5i_eq_qHeun_cpow`); rational counterexample `erratum_e7_restr5_no_const_K2`; joint complex non-vacuity witness `e7_complex_nonvacuity_witness`. |
| `Papers/arxiv_2110_13860/E8Lax.lean` | §3 (Eqs. (3.1), (3.2), (3.8), lines 653–825) | Yamada's $q$-$P(E_8^{(1)})$ polynomials `polyU`, `polyU7`, `chebS`, `chebSZ`, quartics `polyPn`, `polyPd` (`polyPn_spec`, `polyPd_spec`); Lax pair `l1Eval`, `l2Eval`; limit coefficients `coeffBMinus`, `coeffBPlus`, `coeffBZero`, `coeffC0`, `coeffH`, `coeffHRhs`, `constC`; exact partial-fraction identity `coeffH_eq_rhs_add_constC`. |
| `Papers/arxiv_2110_13860/E8.lean` | §3 (Theorem 3.1, Eq. (3.9), Theorem 3.2, lines 693–862) | Pointwise $\varepsilon \to 0$ degeneration limit `tendsto_l1E8_rescaled_eq_degenerated_rvd` (Theorem 3.1); parameter/spectral rescaling `rescaledU` identifying Eq. (3.9) with `RvD.rvdAlgOp` (`degenerated_e8_eq_rvdAlgOp`), complex eigenvalue equivalence `degenerated_e8_eigen_iff_rvdOp_eigen`, and end-to-end limit `tendsto_l1E8_eq_rvdOp`; rational non-vacuity witness and $B^0(z)$ formalization note counterexamples. |
| `Papers/arxiv_2110_13860/RvD.lean` | §3 (Eq. (3.9), Theorem 3.2, lines 829–862) | Algebraic (`rvdAlgOp`) and analytic (`rvdOp`) firstly degenerated Ruijsenaars–van Diejen operators; exponential change of variables `rvdOp_eq_rvdAlgOp` and eigenvalue equivalence `rvdOp_eigen_iff_rvdAlgOp_eigen` (Theorem 3.2); denominator non-vanishing witness `rvd_sample_denominators_ne_zero`. |
| `Papers/arxiv_2110_13860.lean` | Umbrella export | Re-exports all eight modules above under standard Lean axioms. |
