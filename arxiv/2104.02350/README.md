# On Reversing Operator Choi-Davis-Jensen inequality (`arXiv:2104.02350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Reversing Operator Choi-Davis-Jensen inequality*
- **Author(s)**: Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, Mohsen Shah Hosseini
- **Copyright**: Copyright © 2021 Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, Mohsen Shah Hosseini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02350 (`arXiv:2104.02350v1`); arXiv `math.FA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, theorems, corollaries, remarks, and numerical examples in `main.tex` (`arXiv:2104.02350v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on complex Hilbert space operator algebras `H →L[ℂ] H` and unital positive linear maps `(H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)`:

- **Scalar Hermite–Hadamard & Power-Chord Refinements**: automatic Lebesgue interval integrability of scalar convex functions on arbitrary subsets of $\mathbb{R}$, the classical Hermite–Hadamard double inequality, the power-chord refinement of the upper Hermite–Hadamard inequality (with the missing $\frac{1}{b - a}$ normalization factor restored), and the symmetric Mercer-type two-chord inequality.
- **Reverse Operator Choi–Davis–Jensen Inequalities**: continuous functional calculus representation of operator power-chords $\bigl(c_1(M\mathbf{1}_{\mathcal{H}} - A) + c_2(A - m\mathbf{1}_{\mathcal{H}})\bigr)^p$, the general $\alpha$-parametrized reverse Choi–Davis–Jensen inequality, its additive ($\alpha = 1$) and multiplicative ($\beta = 0$) specializations (with the secant denominator $M - m$ restored), and generalized Kantorovich multiplicative ($K(m, M, r)$) and additive ($C(m, M, r)$) power bounds.
- **Integrated Operator Kantorovich Refinements & $2 \times 2$ Benchmark**: Bochner interval integrability on $[0, 1]$ of the Kantorovich operator power-chord integrand for arbitrary complex Hilbert spaces, pointwise and integrated refinements of $\Phi(A^{-1}) \le \frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$, and verification of the strict Loewner bounds on the $2 \times 2$ self-adjoint matrix $A = \begin{bmatrix} 2 & -1 \\ -1 & 3 \end{bmatrix}$ under the normalized trace map.
- **Two-Operator Furuta Refinements**: unit-vector Mond–Pečarić operator Jensen inequality, the two-operator power-chord secant inequality under $A \le B$, non-commuting $2 \times 2$ witness inhabitation, and both multiplicative ($K(m, M, r)$) and additive ($C(m, M, r)$) power-chord refinements of Furuta's operator power inequality $A^r \le K(m, M, r) B^r$.

Five statement discrepancies in the source preprint (missing normalization $\frac{1}{b - a}$ in Theorem 2.1, $M + m$ vs. $M - m$ secant denominators and $f \ge 0$ vs. $f > 0$ in Theorem C and Corollaries 2.4–2.5, missing $\|x\| = 1$ in Lemma 2.10, and missing $A \le B$ in Theorem 2.11) plus minor formalization notes on Eq. `(1.4)` (which previews Remark 2.7 and inherits $0 < m < M$ and unitality $\Phi(\mathbf{1}_{\mathcal{H}}) = \mathbf{1}_{\mathcal{K}}$), Corollary 2.8, and Eq. `(2.11)` are documented in [Formalization Notes](#formalization-notes), accompanied by explicit compiling counterexamples and proved repaired statements.

## Module Structure

All paper-specific declarations reside in namespace `Papers.arxiv_2104_02350` and build on the general operator-convexity and Kantorovich-constant library in `PaperLib.Analysis.OperatorConvex.{Basic,Kantorovich,ChoiDavisJensen}`:

| Module | Paper Section & Items | Key Declarations (`Papers.arxiv_2104_02350.*`) |
| :--- | :--- | :--- |
| [`Papers/arxiv_2104_02350.lean`](Papers/arxiv_2104_02350/) | Root export module | Re-exports all four paper modules |
| [`Preliminaries.lean`](Papers/arxiv_2104_02350/Preliminaries.lean) | Section 1: Loewner sandwich, Defs. 1.1–1.2, Thms. B–C | `scalar_le_and_le_scalar_iff_re_inner`, `IsOperatorConvexOn`, `mkOfMapNonneg`, `davis_choi_jensen_le`, `exists_not_cfc_apply_le_of_convexOn`, `inv_sSup_smul_apply_cfc_le_and_le_sSup_smul`, `not_theorem_C_printed_denom`, `not_exists_pos_const_reverse_cdj_of_nonneg` |
| [`HermiteHadamard.lean`](Papers/arxiv_2104_02350/HermiteHadamard.lean) | Section 1 Thm. A; Section 2 Thm. 2.1, Rem. 2.2 | `convexOn_intervalIntegrable_of_mem`, `hermite_hadamard_bounds`, `intervalIntegrable_rpow_chord`, `hermite_hadamard_rpow_refinement`, `hermite_hadamard_rpow_refinement_of_single`, `not_hermite_hadamard_rpow_unnormalized`, `mercer_rpow_refinement` |
| [`ReverseChoiDavisJensen.lean`](Papers/arxiv_2104_02350/ReverseChoiDavisJensen.lean) | Section 1 Eq. `(1.4)`; Section 2 Thm. 2.3, Cors. 2.4–2.6, Rem. 2.7 | `rpow_chord_eq_cfc`, `apply_cfc_le_rpow_chord_le_sSup_add_smul`, `apply_cfc_le_rpow_chord_le_sSup_sub_add`, `not_corollary_2_4_printed_denom`, `apply_cfc_le_rpow_chord_le_sSup_div_smul`, `not_corollary_2_5_printed_denom`, `apply_rpow_le_rpow_chord_le_kantorovich_smul`, `apply_rpow_le_sq_chord_le_kantorovich_smul`, `apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg`, `apply_rpow_le_sq_chord_le_kantorovich_smul_of_neg`, `apply_inverse_le_rpow_chord_le_kantorovich`, `intervalIntegrable_kantorovich_rpow_chord`, `apply_inverse_le_integral_apply_le_kantorovich`, `apply_inverse_le_apply_integral_le_kantorovich`, `apply_inverse_le_apply_integral_le_kantorovich_of_le`, `not_eq_1_4_without_unital` |
| [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean) | Section 2 Cor. 2.8, Eq. `(2.10)`, Ex. 2.9, Eq. `(2.11)`, Lem. 2.10, Thm. 2.11, Cor. 2.12 | `apply_rpow_le_rpow_chord_le_kantorovichDiff_add`, `apply_rpow_le_sq_chord_le_kantorovichDiff_add`, `apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg`, `apply_rpow_le_sq_chord_le_kantorovichDiff_add_of_neg`, `exampleTwoByTwoOp`, `normalizedTraceFin2`, `normalizedTraceFin2_exampleTwoByTwoOp_strict_bounds`, `rpow_le_kantorovich_smul_rpow_of_le`, `rpow_one_le_rpow_one_of_le`, `mond_pecaric_jensen_le`, `not_lemma_2_10_without_unit_norm`, `cfc_le_rpow_chord_le_sSup_add_smul_of_le`, `not_theorem_2_11_without_le`, `exists_noncommuting_furuta_pair`, `rpow_le_rpow_chord_le_kantorovich_smul_of_le`, `rpow_le_rpow_chord_le_kantorovichDiff_add_of_le`, `rpow_le_rpow_chord_le_kantorovich_and_diff_of_le` |

## Formalization Notes

All line and label references below refer to the compiled LaTeX source `main.tex` of Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, *On Reversing Operator Choi-Davis-Jensen inequality* (`arXiv:2104.02350v1`).

### Statement Discrepancies (with Compiling Counterexamples)

### 1. Section 1, Theorem C (``, lines 118–125): Secant Denominator $M + m$ vs. $M - m$ and Strict Positivity $f > 0$

- **Source statement**: For a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$ with $\mathrm{Sp}(A) \subseteq [m, M]$ ($m < M$), a unital positive linear map $\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$, and a "non-negative convex function" $f$, Theorem C writes
  $$\frac{1}{\alpha}\Phi(f(A)) \le f(\Phi(A)) \le \alpha\Phi(f(A)), \qquad \alpha = \max_{m \le t \le M}\left\{\frac{1}{f(t)}\left(\frac{M - t}{M + m}f(m) + \frac{t - m}{M + m}f(M)\right)\right\}.$$
- **Discrepancy**:
  1. The affine secant chord joining $(m, f(m))$ to $(M, f(M))$ on $[m, M]$ has denominator $M - m$, not $M + m$ (cf. Mićić, Pečarić, Seo, and Tominaga, *Math. Inequal. Appl.* (2000), Remark 4.14). With denominator $M + m$, choosing $\mathcal{H} = \mathcal{K} = \mathbb{C}^2$, $m = 2$, $M = 3$, $f = \exp$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$, and $\Phi = \mathrm{id}$ satisfies all hypotheses while yielding $\alpha_{\mathrm{printed}} \le \frac{4}{5} < 1$ and violating $f(\Phi(A)) \le \alpha_{\mathrm{printed}}\Phi(f(A))$.
  2. Dividing by $f(t)$ across $t \in [m, M]$ requires strict positivity $f(t) > 0$ on $[m, M]$ (together with continuity on $[m, M]$ for the continuous functional calculus). When $f$ is merely non-negative ($f \ge 0$), no positive constant $\alpha > 0$ can satisfy $\frac{1}{\alpha}\Phi(f(A)) \le f(\Phi(A))$: for $m = 0$, $M = 2$, $f(t) = (t - 1)^2$, $A = \mathrm{diag}(0, 2)$ on $\mathbb{C}^2$, and the normalized trace $\Phi \colon \mathcal{B}(\mathbb{C}^2) \to \mathcal{B}(\mathbb{C})$, one has $\Phi(f(A)) = \mathbf{1}_{\mathbb{C}}$ while $f(\Phi(A)) = 0$.
- **Lean formalization**:
  - Counterexamples: `Papers.arxiv_2104_02350.not_theorem_C_printed_denom` and `Papers.arxiv_2104_02350.not_exists_pos_const_reverse_cdj_of_nonneg` in [`Preliminaries.lean`](Papers/arxiv_2104_02350/Preliminaries.lean).
  - Repaired theorem: `Papers.arxiv_2104_02350.inv_sSup_smul_apply_cfc_le_and_le_sSup_smul` in [`Preliminaries.lean`](Papers/arxiv_2104_02350/Preliminaries.lean).

### 2. Section 2, Theorem 2.1 (``, lines 142–148): Missing Normalization Factor $\frac{1}{b - a}$ and Ordering $a < b$

- **Source statement**: For $f \colon J \to (0, \infty)$ continuous on an interval $J$ with $f^t$ convex for all $0 < t < 1$ and any $a, b \in J$, Theorem 2.1 displays
  $$f\left(\frac{a + b}{2}\right) \le \frac{1}{b - a}\int_a^b f(z)\,dz \le \int_a^b \left(\frac{z - a}{b - a} f^t(a) + \frac{b - z}{b - a} f^t(b)\right)^{\frac{1}{t}} dz \le \frac{f(a) + f(b)}{2}.$$
- **Discrepancy**: In the proof at line 197, integrating the pointwise inequality `(2.5)` over $z \in [a, b]$ (implicitly assuming $a < b$, as in Theorem A at line 85) produces $\int_a^b f(z)\,dz \le \int_a^b \bigl(\frac{z - a}{b - a} f^t(a) + \frac{b - z}{b - a} f^t(b)\bigr)^{1/t} dz \le (b - a)\frac{f(a) + f(b)}{2}$; dividing by $b - a > 0$ places a factor $\frac{1}{b - a}$ in front of the middle-right integral as well. Without $\frac{1}{b - a}$, the right-hand inequality fails on $J = [0, 3]$, $f = \exp$, $a = 0$, $b = 3$, and $t = 1/2$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2104_02350.not_hermite_hadamard_rpow_unnormalized` in [`HermiteHadamard.lean`](Papers/arxiv_2104_02350/HermiteHadamard.lean).
  - Repaired theorems: `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement` and single-exponent `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single` in [`HermiteHadamard.lean`](Papers/arxiv_2104_02350/HermiteHadamard.lean).

### 3. Section 2, Corollary 2.4 (``, line 272) and Corollary 2.5 (``, line 282): Secant Denominator $M + m$ vs. $M - m$

- **Source statement**: When specializing Theorem 2.3 to $\alpha = 1$ (Corollary 2.4) and $\beta = 0$ (Corollary 2.5), the displayed definitions of $\beta$ and $\alpha$ write
  $$\beta = \max_{m \le s \le M}\left\{\frac{M - s}{M + m} f(m) + \frac{s - m}{M + m} f(M) - f(s)\right\}, \qquad \alpha = \max_{m \le s \le M}\left\{\frac{1}{f(s)}\left(\frac{M - s}{M + m} f(m) + \frac{s - m}{M + m} f(M)\right)\right\}.$$
- **Discrepancy**: Expanding the affine secant chord $a_f s + b_f = \frac{M - s}{M - m} f(m) + \frac{s - m}{M - m} f(M)$ from Theorem 2.3 (lines 212 and 227–230) requires denominator $M - m$ rather than $M + m$. For $\mathcal{H} = \mathcal{K} = \mathbb{C}^2$, $m = 2$, $M = 3$, $f = \exp$, $t = 1/2$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$, and $\Phi = \mathrm{id}$, the printed $M + m$ formulas yield $\beta_{\mathrm{printed}} \le -\frac{1}{5}e^2 < 0$ and $\alpha_{\mathrm{printed}} \le \frac{4}{5} < 1$ and violate the upper operator inequalities.
- **Lean formalization**:
  - Counterexamples: `Papers.arxiv_2104_02350.not_corollary_2_4_printed_denom` and `Papers.arxiv_2104_02350.not_corollary_2_5_printed_denom` in [`ReverseChoiDavisJensen.lean`](Papers/arxiv_2104_02350/ReverseChoiDavisJensen.lean).
  - Repaired corollaries: `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_sub_add` and `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_div_smul` in [`ReverseChoiDavisJensen.lean`](Papers/arxiv_2104_02350/ReverseChoiDavisJensen.lean).

### 4. Section 2, Lemma 2.10 (lines 360–363): Missing Unit-Norm Hypothesis $\|x\| = 1$

- **Source statement**: Lemma 2.10 states that if $f \colon J \to \mathbb{R}$ is a convex function on an interval $J$, $A \in \mathcal{B}(\mathcal{H})$ is self-adjoint with $\mathrm{Sp}(A) \subseteq J$, and $x \in \mathcal{H}$, then $f(\langle A x, x \rangle) \le \langle f(A) x, x \rangle$.
- **Discrepancy**: The Mond–Pečarić operator Jensen inequality requires $\|x\| = 1$ (supplied in the proof of Theorem 2.11 at line 380, alongside continuity of $f$ on $J$ for the continuous functional calculus). Without $\|x\| = 1$, taking $\mathcal{H} = \mathbb{C}^2$, $J = [1, 4]$, $f(s) = s^2$, $A = \mathrm{diag}(1, 2)$, and $x = (2, 0)$ gives $\langle A x, x \rangle = 4 \in J$, whereas $f(\langle A x, x \rangle) = 16 > 4 = \langle f(A) x, x \rangle$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2104_02350.not_lemma_2_10_without_unit_norm` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).
  - Repaired lemmas: `Papers.arxiv_2104_02350.mond_pecaric_jensen_le` and `Papers.arxiv_2104_02350.ofReal_mond_pecaric_jensen_le` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).

### 5. Section 2, Theorem 2.11 (``, lines 365–372): Missing Loewner Order Hypothesis $A \le B$

- **Source statement**: Theorem 2.11 states that for self-adjoint operators $A, B \in \mathcal{B}(\mathcal{H})$ with $\mathrm{Sp}(A), \mathrm{Sp}(B) \subseteq [m, M]$ ($m < M$), a unital positive linear map $\Phi$, an increasing continuous function $f$ on $[m, M]$ with $f^t$ convex on $[m, M]$ for $t \in (0, 1)$, and $\alpha > 0$, one has $f(A) \le \bigl(\frac{M\mathbf{1}_{\mathcal{H}} - A}{M - m} f^t(m) + \frac{A - m\mathbf{1}_{\mathcal{H}}}{M - m} f^t(M)\bigr)^{1/t} \le \beta\mathbf{1}_{\mathcal{H}} + \alpha f(B)$.
- **Discrepancy**: The displayed statement omits the Loewner order hypothesis $A \le B$, which is used explicitly in the proof at lines 391 and 394 ("since $A \le B$ and $f$ is increasing and convex") and stated in Corollary 2.12 (line 407); it also retains an unused $\Phi$ binder from Theorem 2.3. Without $A \le B$, taking $\mathcal{H} = \mathbb{C}^2$, $[m, M] = [0, 1]$, $A = \mathrm{diag}(1/2, 1)$, $B = \mathrm{diag}(0, 1/2)$, $f = \exp$, $\alpha = 1$, and $t = 1/2$ satisfies every printed hypothesis while violating $f(A) \le \beta\mathbf{1}_{\mathcal{H}} + \alpha f(B)$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2104_02350.not_theorem_2_11_without_le` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).
  - Repaired theorem: `Papers.arxiv_2104_02350.cfc_le_rpow_chord_le_sSup_add_smul_of_le` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).

### Minor Formalization Notes

- **Section 1, Equation `(1.4)` (lines 134–137)**: The introductory display states $m\mathbf{1}_{\mathcal{H}} \le A \le M\mathbf{1}_{\mathcal{H}}$ and that $\Phi$ is a positive linear map, previewing Remark 2.7 (``) and inheriting $0 < m < M$ and unitality $\Phi(\mathbf{1}_{\mathcal{H}}) = \mathbf{1}_{\mathcal{K}}$ from Corollary 2.6 and Remark 2.7. Without unitality, $\Phi = 2\,\mathrm{id}$ on $\mathcal{B}(\mathbb{C})$ with $m = 1$, $M = 2$, and $A = \mathbf{1}_{\mathbb{C}}$ satisfies $0 < m < M$ and $m\mathbf{1} \le A \le M\mathbf{1}$ yet violates the upper bound, as proved in `Papers.arxiv_2104_02350.not_eq_1_4_without_unital` alongside the full unital theorem `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich_of_le` in [`ReverseChoiDavisJensen.lean`](Papers/arxiv_2104_02350/ReverseChoiDavisJensen.lean).
- **Section 2, Corollary 2.8 (lines 320–338)**: Corollary 2.8 writes "Let the hypothesis of Corollary 2.5 be satisfied" while forming real powers $A^r$ and $m^{tr}, M^{tr}$, thereby inheriting $0 < m < M$ and $1 < 1/t \le r$ (or $r < 0$ at line 337) from the preceding paragraph (line 285) and Corollary 2.6; structurally it specializes Corollary 2.4 ($\alpha = 1$, additive constant $C(m, M, r)$). Formalized in `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovichDiff_add`, `apply_rpow_le_sq_chord_le_kantorovichDiff_add`, `apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg`, and `apply_rpow_le_sq_chord_le_kantorovichDiff_add_of_neg` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).
- **Section 2, Furuta inequality `(2.11)` (``, line 357)**: Line 357 prints $A^p \le K(m, M, r) B^r$ where the left exponent is $r$ ($A^r \le K(m, M, r) B^r$), and formula `(2.7)` (``) for $K(m, M, r)$ has a removable $0/0$ singularity at $r = 1$ ($\lim_{r \to 1} K(m, M, r) = 1$). Formalized for $1 < r$ in `Papers.arxiv_2104_02350.rpow_le_kantorovich_smul_rpow_of_le` and for $r = 1$ in `Papers.arxiv_2104_02350.rpow_one_le_rpow_one_of_le` in [`FurutaRefinement.lean`](Papers/arxiv_2104_02350/FurutaRefinement.lean).
