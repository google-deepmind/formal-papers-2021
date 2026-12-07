# Biquaternion Z Transform (`arXiv:2108.02975v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou, *"Biquaternion Z Transform"* (`arXiv:2108.02975v1`, source file `elsarticle-Z-0130.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

All modules reside in `namespace Papers.arxiv_2108_02975`:

- [Papers/arxiv_2108_02975/Preliminaries.lean](Papers/arxiv_2108_02975/Preliminaries.lean): Section 2 (Eqs. (1)–(25)): complexified Hamilton quaternions `ℍ[ℂ]`, basis units `biquatI`/`biquatJ`/`biquatK`, scalar/vector decomposition, Hamilton's product formula, complex `2 × 2` matrix isomorphism (`biquatEquivMatrix`) and induced unital Banach-algebra norm, Gürlebeck modulus (`gurlebeckModulus`), two-sided inverse (`biquatInv`), unilateral biquaternion Z transform (`biquatZTransform`, `BiquatZConvergesAt`), and basic geometric Z transforms.
- [Papers/arxiv_2108_02975/Properties.lean](Papers/arxiv_2108_02975/Properties.lean): Section 3, Theorems 3.1 and 3.2 and Table 1 (Eqs. (26)–(41)): left and commuting right linearity, exponential scaling, time advance and causal delay, complex differentiation, and discrete convolution.
- [Papers/arxiv_2108_02975/SpecialFunctions.lean](Papers/arxiv_2108_02975/SpecialFunctions.lean): Section 3, Examples 3.1 and 3.3 and Table 2 rows 1–5 and 8–10 (Eq. (42), Eqs. (50)–(59)): Banach-algebra exponential `biquatExp`, Z transforms of `1`, `n`, `n²`, `pⁿ`, `n pⁿ`, `C(n + m, m) qⁿ`, `C(n, m) qⁿ`, and `qⁿ / n!`.
- [Papers/arxiv_2108_02975/TrigExponential.lean](Papers/arxiv_2108_02975/TrigExponential.lean): Section 3, Example 3.2 and Table 2 rows 6–7 (Eqs. (43)–(49)): Banach-algebra trigonometric functions `biquatCos` and `biquatSin`, Euler formulas, non-isotropic (`|q̲| ≠ 0`) and isotropic (`|q̲| = 0`) decompositions of `exp(q)`, `cos(q n)`, and `sin(q n)`, and Z transforms of `cos(q n)` and `sin(q n)` in the non-isotropic and classical (`q̲ = 0`) cases.
- [Papers/arxiv_2108_02975/NullVectorTrig.lean](Papers/arxiv_2108_02975/NullVectorTrig.lean): Section 3, Example 3.2 and Table 2 rows 6–7 (Eqs. (46)–(47)) in the null-vector regime (`q₁² + q₂² + q₃² = 0`), together with counterexamples documenting the Example 3.2 formalization notes.
- [Papers/arxiv_2108_02975/Examples.lean](Papers/arxiv_2108_02975/Examples.lean): Section 4 (Eqs. (60)–(94), Remarks 4.1–4.2, and Examples 4.1–4.5): general order-`M` right-coefficient linear biquaternion recurrence equations (Eq. (60)), exterior Z-domain uniqueness, and closed-form solutions and Z transforms for all five worked recurrence examples.

## Scope

- Every compiled definition, lemma, theorem, table entry, and worked example in Sections 2–4 of `arXiv:2108.02975v1` (`elsarticle-Z-0130.tex`) is formalized faithfully inside `namespace Papers.arxiv_2108_02975`.
- All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalization notes identified in `arXiv:2108.02975v1` are documented with verified counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Formalization Notes

The following mathematical discrepancies and formalization adjustments arise when formalizing Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou, *"Biquaternion Z Transform"* (`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`). Each item below is accompanied by verified counterexamples and/or amended statements in `namespace Papers.arxiv_2108_02975`.

### 1. Gürlebeck Pseudomodulus `‖x‖ = |‖x‖_ℂ²|^{1/2}` as a Norm and One-Sided ROC Conditions (Section 2.1–2.3, Eq. (4) line 162, line 202, Proposition 2.1 lines 222–234, Lemma 2.1 lines 279–321, Remark 2.1 lines 344–367)

- **Source statement**: Equation (4) (line 162) defines $\|\mathbf{x}\| = |\|\mathbf{x}\|_{\mathbb{C}}^2|^{1/2}$ (`gurlebeckModulus`), and Sections 2.2–2.3 treat it as a norm satisfying the triangle inequality (lines 222–234, 279–321), Hausdorff limit uniqueness (line 202), coordinatewise series convergence equivalence (Proposition 2.1, lines 222–234), Neumann invertibility of $1 - \mathbf{y}$ and convergence of $\sum_{n=0}^\infty \mathbf{y}^n$ for $\|\mathbf{y}\| < 1$ (Lemma 2.1, lines 279–321), and unilateral Z-transform convergence of $\mathbf{1}$ for $\|\mathbf{x}\| > 1$ (Remark 2.1(i), line 346) and $\mathbf{p}^n$ for $\|\mathbf{x}\| > \|\mathbf{p}\|$ (Remark 2.1(iii), line 364).
- **Details**: Because $\mathbb{H}[\mathbb{C}]$ contains nonzero zero divisors ($\|\mathbf{x}\|_{\mathbb{C}}^2 = 0$ with $\mathbf{x} \neq 0$), `gurlebeckModulus` vanishes on nonzero null biquaternions such as $1 + I\mathbf{k}$, violates the triangle inequality, fails Hausdorff limit uniqueness and coordinatewise series equivalence, and fails both invertibility of $1 - \mathbf{y}$ and geometric series convergence under `gurlebeckModulus y < 1`. Moreover, under the genuine unital Banach-algebra norm $\|\cdot\|$ induced by $\mathbb{H}[\mathbb{C}] \simeq_{\mathbb{C}} M_2(\mathbb{C})$, there exist non-invertible elements $\mathbf{x}$ with $\|\mathbf{x}\| > 1$ for which $\mathcal{X}[\mathbf{1}](\mathbf{x})$ diverges, as well as unit elements $\mathbf{x}$ with $\|\mathbf{x}\| > 1$ for which $\|\mathbf{x}^{-1}\| > 1$.
- **Formal verification & repair** ([Preliminaries.lean](Papers/arxiv_2108_02975/Preliminaries.lean)):
  - Counterexamples: `gurlebeckModulus_null_ne_zero`, `gurlebeckModulus_triangle_counterexample`, `gurlebeckModulus_limit_nonunique`, `gurlebeckModulus_lt_one_not_isUnit_one_sub`, `gurlebeckModulus_lt_one_not_summable_pow`, `const_one_roc_counterexample`, and `exists_norm_gt_one_not_biquatZConvergesAt_const_one`.
  - Amended statements: equipping $\mathbb{H}[\mathbb{C}]$ with the unital $C^*$/Banach-algebra operator norm via `biquatEquivMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` restores Hausdorff limit uniqueness (`tendsto_biquat_unique`), coordinatewise series equivalence (`hasSum_biquat_iff`, `summable_biquat_iff`), Neumann geometric series convergence for $\|\mathbf{y}\| < 1$ (`isUnit_one_sub_of_norm_lt_one`, `hasSum_geometric_biquat`), and exterior geometric Z transforms (`biquatZTransform_const_one`, `biquatZTransform_geom_complex`, `biquatZTransform_complex_geom`, `biquatZTransform_classical_geom`).

### 2. Unqualified Right-Scalar Linearity (Section 3, Theorem 3.1(I) Eqs. (27)–(28) lines 400–411, and Table 1 Rows 2–3 lines 534–537)

- **Source statement**: Equations (27)–(28) and Table 1 rows 2–3 state $\mathcal{X}[\mathbf{f}\mathbf{c}_1](\mathbf{x}) = \mathcal{X}[\mathbf{f}](\mathbf{x})\mathbf{c}_1$ and $\mathcal{X}[\mathbf{f}\mathbf{c}_1 + \mathbf{g}\mathbf{c}_2](\mathbf{x}) = \mathcal{X}[\mathbf{f}](\mathbf{x})\mathbf{c}_1 + \mathcal{X}[\mathbf{g}](\mathbf{x})\mathbf{c}_2$ for arbitrary biquaternions $\mathbf{c}_1, \mathbf{c}_2 \in \mathbb{H}[\mathbb{C}]$ without requiring $\mathbf{c}_1, \mathbf{c}_2$ to commute with $\mathbf{x}$.
- **Details**: In the unilateral Z transform $\sum_{n=0}^\infty (\mathbf{f}_n\mathbf{c}_1)\mathbf{x}^{-n}$, factoring $\mathbf{c}_1$ to the right of $\mathbf{x}^{-n}$ requires $\mathbf{c}_1\mathbf{x} = \mathbf{x}\mathbf{c}_1$. For $\mathbf{f}_1 = 1$ (and $\mathbf{f}_n = 0$ for $n \neq 1$), $\mathbf{c}_1 = \mathbf{i}$, and $\mathbf{x} = 2\mathbf{j}$, both series converge on $(\mathbb{H}[\mathbb{C}])^\times$, yet $\mathcal{X}[\mathbf{f}\mathbf{c}_1](\mathbf{x}) = -\frac{1}{2}\mathbf{k} \neq \frac{1}{2}\mathbf{k} = \mathcal{X}[\mathbf{f}](\mathbf{x})\mathbf{c}_1$.
- **Formal verification & repair** ([Properties.lean](Papers/arxiv_2108_02975/Properties.lean)):
  - Counterexamples: `right_linear_counterexample` and `exists_right_linear_counterexample`.
  - Amended statements: `biquatZTransform_right_linear` and `biquatZTransform_two_sided_linear` (requiring `Commute c₁ x` and `Commute c₂ x`), together with unconditional complex-evaluation specializations `biquatZTransform_right_linear_complex` and `biquatZTransform_two_sided_linear_complex`.

### 3. Invertibility and Commutativity Hypotheses in $\mathbf{q}^n$-Scaling (Section 3, Theorem 3.1(II) Eq. (29) lines 412–415, and Table 1 Row 4 line 538)

- **Source statement**: Theorem 3.1(II) (Eq. (29)) states that for any nonzero biquaternion $\mathbf{q}$ with $\mathbf{q}\mathbf{x} = \mathbf{x}\mathbf{q}$, $\mathcal{X}[\mathbf{f}_n\mathbf{q}^n](\mathbf{x}) = \mathcal{X}[\mathbf{f}](\mathbf{q}^{-1}\mathbf{x})$ for $\|\mathbf{x}\| > \sigma_f\|\mathbf{q}\|$; Table 1 row 4 omits the commutativity assumption $\mathbf{q}\mathbf{x} = \mathbf{x}\mathbf{q}$.
- **Details**: Because $\mathbb{H}[\mathbb{C}]$ has nonzero zero divisors, $\mathbf{q} \neq 0$ does not guarantee that $\mathbf{q}^{-1}$ exists, and rewriting $\mathbf{q}^n\mathbf{x}^{-n} = (\mathbf{q}^{-1}\mathbf{x})^{-n}$ requires both invertibility of $\mathbf{q}$ (`IsUnit q`) and commutativity (`Commute q x`).
- **Formal verification & repair** ([Properties.lean](Papers/arxiv_2108_02975/Properties.lean)):
  - Amended statements: `biquatZTransform_pow_scale` (requiring `IsUnit q`, `IsUnit x`, and `Commute q x`), together with complex and real-quaternion specializations `biquatZTransform_pow_scale_complex` and `biquatZTransform_pow_scale_toComplex`.

### 4. Missing Factor $\mathbf{x}^{-1}$ and Square in $\mathcal{X}[n\mathbf{p}^n](\mathbf{x})$ (Section 3, Example 3.1 Eq. (42) line 559, and Table 2 Row 5 line 743)

- **Source statement**: Equation (42) (line 559) and Table 2 row 5 (line 743) print $\mathcal{X}[n\mathbf{p}^n](\mathbf{x}) = \mathbf{p}(1 - \mathbf{p}\mathbf{x}^{-1})^{-1}$ for $\|\mathbf{x}\| > \|\mathbf{p}\|$.
- **Details**: Differentiating $\sum_{n=0}^\infty \mathbf{p}^n\mathbf{x}^{-n} = (1 - \mathbf{p}\mathbf{x}^{-1})^{-1}$ yields $\sum_{n=0}^\infty n\mathbf{p}^n\mathbf{x}^{-n} = \mathbf{p}\mathbf{x}^{-1}(1 - \mathbf{p}\mathbf{x}^{-1})^{-2}$, so both the factor $\mathbf{x}^{-1}$ and the square on $(1 - \mathbf{p}\mathbf{x}^{-1})^{-2}$ are omitted. At $\mathbf{p} = 1$ and $\mathbf{x} = 3 \in \mathbb{C}$ ($|\mathbf{x}| = 3 > 1 = \|\mathbf{p}\|$), $\mathcal{X}[n\mathbf{p}^n](3) = \frac{3}{4} \neq \frac{3}{2} = \mathbf{p}(1 - \mathbf{p}\mathbf{x}^{-1})^{-1}$.
- **Formal verification & repair** ([SpecialFunctions.lean](Papers/arxiv_2108_02975/SpecialFunctions.lean)):
  - Counterexample: `example3_1_nat_mul_pow_counterexample`.
  - Amended formula: `example3_1_nat_mul_pow_complex` ($\mathcal{X}[n\mathbf{p}^n](x) = \mathbf{p}x^{-1}(1 - \mathbf{p}x^{-1})^{-2}$ for $x \in \mathbb{C}$ with $\|\mathbf{p}\| < \|x\|$).

### 5. Two-Sided ROC and Nonzero Null-Vector Terms for $\cos(\mathbf{q}n)$ and $\sin(\mathbf{q}n)$ (Section 3, Example 3.2 Eqs. (43)–(44), (46)–(47) lines 599, 611, lines 617, 635, and Table 2 Rows 6–7 lines 744–748)

- **Source statement (ROC, line 635)**: The proof of Eq. (46) states only the one-sided condition $\|\mathbf{x}\| > \|\mathbf{p}\|$ with $\mathbf{p} = \exp((\underline{\mathbf{q}}/|\underline{\mathbf{q}}|)\mathbf{q})$, omitting the companion bound $\|\mathbf{x}\| > \|\exp(-(\underline{\mathbf{q}}/|\underline{\mathbf{q}}|)\mathbf{q})\|$.
  - **Details**: For $\mathbf{q} = \mathbf{i}$ ($\omega = 1$, $\mathbf{u} = \mathbf{i}$) and $\mathbf{x} = 1 \in \mathbb{C}$, $\|\exp(\mathbf{i}\cdot\mathbf{i})\| = e^{-1} < 1 = \|\mathbf{x}\|$, yet $\|\exp(-\mathbf{i}\cdot\mathbf{i})\| = e > 1$ and $\cos(\mathbf{i}n) = \cosh n$ diverges at $\mathbf{x} = 1$.
  - **Formal verification & repair**: `example3_2_roc_counterexample` ([NullVectorTrig.lean](Papers/arxiv_2108_02975/NullVectorTrig.lean)) and two-sided ROC theorems `example3_2_cos_zTransform_of_vecSq_eq`, `example3_2_sin_zTransform_of_vecSq_eq`, `example3_2_cos_zTransform_complex`, and `example3_2_sin_zTransform_complex` ([TrigExponential.lean](Papers/arxiv_2108_02975/TrigExponential.lean)).
- **Source statement (Null-vector reduction, line 617 and Eqs. (46)–(47) lines 599, 611)**: Line 617 states that when $|\underline{\mathbf{q}}| = 0$, $\mathcal{X}[\cos(\mathbf{q}n)](\mathbf{x})$ reduces to the classical complex Z transform, omitting the linear-in-$n$ terms $-\underline{\mathbf{q}}n\sin(q_0 n)$ and $+\underline{\mathbf{q}}n\cos(q_0 n)$ from Eqs. (43)–(44).
  - **Details**: $q_1^2 + q_2^2 + q_3^2 = 0$ holds for nonzero isotropic vectors $\underline{\mathbf{q}} \neq \mathbf{0}$ such as $\mathbf{q} = \mathbf{i} + I\mathbf{j}$ ($q_0 = 0$), for which $\sin(\mathbf{q}n) = n\mathbf{q}$ is non-scalar with Z transform $2\mathbf{q}$ at $\mathbf{x} = 2$ rather than $\sin(0) = 0$. (The rational expressions in Eqs. (46)–(47) nevertheless remain valid over the dual-number subring $\mathbb{C}[\underline{\mathbf{q}}]/(\underline{\mathbf{q}}^2 = 0)$.)
  - **Formal verification & repair**: `example3_2_null_vector_non_classical`, `example3_2_cos_zTransform_of_vecSq_eq_zero`, and `example3_2_sin_zTransform_of_vecSq_eq_zero` ([NullVectorTrig.lean](Papers/arxiv_2108_02975/NullVectorTrig.lean)), together with the scalar specialization $\underline{\mathbf{q}} = \mathbf{0}$ in `example3_2_cos_zTransform_coe_complex` and `example3_2_sin_zTransform_coe_complex` ([TrigExponential.lean](Papers/arxiv_2108_02975/TrigExponential.lean)).

### 6. Commutativity and Invertibility Hypotheses in Example 3.3 (Section 3, Example 3.3 Eqs. (50)–(59), and Table 2 Rows 8–10)

- **Source statement**: Example 3.3(I)–(III) (Eq. (50), proof Eqs. (51)–(59), and Table 2 rows 8–10) gives closed-form Z transforms for $C_{n+m}^m\mathbf{q}^n$, $C_n^m\mathbf{q}^n$, $1/n!$, and $\mathbf{q}^n/n!$ under $\|\mathbf{x}\| > \|\mathbf{q}\|$ (and $\|\mathbf{x}\| > 0$ in Eq. (58)) without explicitly stating commutativity between $\mathbf{q}$ and $\mathbf{x}$ or unit hypotheses for $\mathbf{q}$ and $\mathbf{x}$.
- **Details**: In $\mathbb{H}[\mathbb{C}]$, the telescoping steps for $C_{n+m}^m\mathbf{q}^n$ and $C_n^m\mathbf{q}^n$ require `Commute q x` (together with `IsUnit x` and $\|\mathbf{q}\mathbf{x}^{-1}\| < 1$), and writing $(\mathbf{x}\mathbf{q}^{-1} - 1)^{-m}(1 - \mathbf{q}\mathbf{x}^{-1})^{-1}$ in Eq. (57) / Table 2 row 9 additionally requires `IsUnit q`. Similarly, for $\mathcal{X}[1/n!](\mathbf{x}) = e^{\mathbf{x}^{-1}}$ (Eq. (58)) and $\mathcal{X}[\mathbf{q}^n/n!](\mathbf{x}) = e^{\mathbf{q}\mathbf{x}^{-1}}$ (Eq. (59) / Table 2 row 10), $\|\mathbf{x}\| > 0$ does not guarantee invertibility in $\mathbb{H}[\mathbb{C}]$, so `IsUnit x` (and `Commute q x` for $\mathbf{q}^n/n!$) is required.
- **Formal verification & repair** ([SpecialFunctions.lean](Papers/arxiv_2108_02975/SpecialFunctions.lean)):
  - Amended statements: `example3_3_choose_add` and `example3_3_choose_add_complex` for part (I); inverse-free `example3_3_choose_general` alongside `example3_3_choose` and `example3_3_choose_complex` (requiring `IsUnit q`) for part (II); and `example3_3_inv_factorial` (requiring `IsUnit x`), `example3_3_pow_div_factorial`, and `example3_3_pow_div_factorial_complex` for part (III).

### 7. Sign Discrepancy in Example 4.2 Closed-Form Solution (Section 4, Example 4.2 Eqs. (69)–(73), lines 838–865)

- **Source statement**: Example 4.2 poses $\mathbf{f}_{n+2} = 2\mathbf{f}_n + \mathbf{f}_{n+1}(I\mathbf{j})$ (Eq. (69), line 841) with $\mathbf{f}_0 = 1$, $\mathbf{f}_1 = I\mathbf{j}$ and states the solution $\mathbf{f}_n = (I\mathbf{j})^n$ (Eq. (73), line 864).
- **Details**: Since $(I\mathbf{j})^2 = I^2\mathbf{j}^2 = (-1)(-1) = 1$, the sequence $\mathbf{g}_n = (I\mathbf{j})^n$ satisfies $\mathbf{g}_2 = 1$, whereas the printed recurrence with $\mathbf{f}_0 = 1$, $\mathbf{f}_1 = I\mathbf{j}$ yields $\mathbf{f}_2 = 2\mathbf{f}_0 + \mathbf{f}_1(I\mathbf{j}) = 2 + (I\mathbf{j})^2 = 3 \neq 1$.
- **Formal verification & repair** ([Examples.lean](Papers/arxiv_2108_02975/Examples.lean)):
  - Counterexample: `example4_2_paper_formula_disproof`.
  - Exact solution of the printed initial-value problem: `example4_2Sol`, `example4_2_printed_solution_iff`, and `example4_2_printed_zTransform`.
  - Exact solution $(I\mathbf{j})^n$ of the sign-repaired recurrence $\mathbf{f}_{n+2} = 2\mathbf{f}_n - \mathbf{f}_{n+1}(I\mathbf{j})$: `example4_2_repaired_solution_iff` and `example4_2_repaired_zTransform`.

### 8. Non-Causal $t = 0$ Evaluation in Example 4.5 (Section 4, Example 4.5 Eqs. (91)–(94), lines 1023–1045)

- **Source statement**: From the convolution equation Eq. (91) and its Z-domain identities Eqs. (92)–(93), Equation (94) (line 1043) inverts $\mathcal{X}[\mathbf{f}](\mathbf{x}) = (1 - 3\mathbf{j}\mathbf{x}^{-1})(1 - 2\mathbf{i}\mathbf{x}^{-1})^{-1}$ as $\mathbf{f}(t) = (2\mathbf{i})^t - 3\mathbf{j}(2\mathbf{i})^{t-1}$ for all $t \ge 0$.
- **Details**: Applying the causal backward-shift rule of Theorem 3.1(IV) to $-3\mathbf{j}\mathbf{x}^{-1}(1 - 2\mathbf{i}\mathbf{x}^{-1})^{-1}$ yields $0$ at $t = 0$ rather than $-3\mathbf{j}(2\mathbf{i})^{-1}$; evaluating $(2\mathbf{i})^t - 3\mathbf{j}(2\mathbf{i})^{t-1}$ at $t = 0$ via the biquaternion inverse $(2\mathbf{i})^{-1}$ produces $1 - \frac{3}{2}\mathbf{k} \neq 1 = \mathbf{f}(0)$.
- **Formal verification & repair** ([Examples.lean](Papers/arxiv_2108_02975/Examples.lean)):
  - Counterexample: `example4_5_noncausal_zero_disproof`.
  - Repaired causal formula using `causalShift 1`: `example4_5Sol`, `example4_5_solution_iff`, `example4_5_conv_solution_iff`, `example4_5_zTransform`, and `example4_5_conv_zTransform`.

## Source & Attribution

- **Title**: Biquaternion Z Transform
- **Authors**: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou
- **Source**: `arXiv:2108.02975v1` (<https://arxiv.org/abs/2108.02975>), LaTeX file `elsarticle-Z-0130.tex`
- **Public Domain Dedication / License**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>). The original authors have dedicated the work to the public domain under CC0 1.0; no warranties are provided (see CC0 1.0 §4).
- **Adaptation Notice**: This formalization is an AI-generated Lean 4 adaptation of the definitions, theorems, proofs, tables, and examples from `arXiv:2108.02975v1`. No endorsement by the original authors is implied.
