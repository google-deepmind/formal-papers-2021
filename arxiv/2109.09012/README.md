# Reverse Inequalities for the Berezin Number of Operators (`arXiv:2109.09012v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mubariz Garayev, Hocine Guediri, and Najla Altwaijry, *Reverse inequalities for the Berezin number of operators* (`arXiv:2109.09012v1`, 2021-09-18).

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, corollaries, remarks, and concrete Hardy-space examples in Sections 1–3 of `arXiv:2109.09012v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General Berezin calculus on scalar reproducing kernel Hilbert spaces** (`PaperLib.Analysis.ReproducingKernel.Berezin`): scalar kernel vectors $k_\lambda$, normalized reproducing kernels $\widehat{k}_\lambda$, nonvanishing and analytic RKHS classes, the Berezin symbol $\widetilde{A}(\lambda)$, Berezin set $\mathrm{Ber}(A)$, Berezin number $\mathrm{ber}(A)$, Berezin norm $\|A\|_{\mathrm{ber}}$, Section 1 norm/radius properties (Eqs. (1.2)–(1.6)), injectivity of the Berezin symbol on connected analytic complex RKHS (Lemma 1.1), and the reproducing kernel realization of `TauCeti.HardySpace` over the open unit disk $\mathbb{D}$.
- **Reverse inequalities for invertible operators** (`Papers/arxiv_2109_09012/InvertibleInequalities.lean`): Proposition 2.1, Corollary 2.1(i)–(ii), Proposition 2.2, Proposition 2.3, Eq. (2.17), Proposition 2.4, Remark 2.1(a)–(b), Theorem 2.1, repaired Eq. (2.29), Eq. (2.30), Theorem 2.2, repaired Eq. (2.35), repaired Eq. (2.36), and an intended-domain inhabitation witness on `TauCeti.HardySpace`.
- **Normal and hyponormal operator inequalities** (`Papers/arxiv_2109_09012/SpecialOperators.lean`): hyponormality via the self-commutator $[T^*, T] = T^* T - T T^*$, the unilateral shift $S$ on `TauCeti.HardySpace` as a nonunitary hyponormal non-normal isometry, amended Proposition 3.1 (Eqs. (3.2)–(3.6), Eq. (3.18)), Example 3.1 for $A = S(I - SS^*)S^*$ on `TauCeti.HardySpace` ($\mathrm{ber}(A) = \|A\|_{\mathrm{ber}}^2 = 1/4$), hyponormal bounds $\|T^*\|_{\mathrm{ber}} \le \|T\|_{\mathrm{ber}}$ and $\mathrm{ber}([T^*, T]) \le \|T\|_{\mathrm{ber}}^2$ (Eqs. (3.10)–(3.11)), Theorem 3.1 (Eqs. (3.12)–(3.15)), Corollary 3.1, and an explicit alternating-shift witness on `TauCeti.HardySpace`.
- **Source formula discrepancies and counterexamples** (`Papers/arxiv_2109_09012/Errata.lean` and `## Formalization Notes`): machine-checked counterexamples on `TauCeti.HardySpace` for the four compiled formula discrepancies (Eq. (3.18), Eq. (2.29), Eq. (2.35), Eq. (2.36)) and the boundary condition $\|A\| = r / |\mu|$ in Remark 2.1(b) (Eq. (2.21)).

Section 1's historical background citations to Engliš (1999) and Nazarov (Miao–Zheng 2004) regarding non-equivalence of Berezin and operator norms on Bergman space (Eqs. (1.7)–(1.8)) and Section 3's concluding mention of Engliš's open question (Eq. (3.17)) are expository remarks rather than results proved in the paper.

## Module Structure

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.2)–(1.6), Lemma 1.1) | `PaperLib/Analysis/ReproducingKernel/Berezin.lean` | `RKHS.scalarKer`, `RKHS.normKerFun`, `RKHS.berezinSymbol`, `RKHS.berezinSet`, `RKHS.berezinNumber`, `RKHS.berezinNorm`, `RKHS.berezinSymbol_eq_zero_iff_ball`, `TauCeti.HardySpace.instRKHS` |
| Section 2 (Proposition 2.1–Theorem 2.2) | `Papers/arxiv_2109_09012/InvertibleInequalities.lean` | `berezinNorm_le_inv_mul_berezinNumber_add_half_sq`, `berezinNorm_le_of_berezinSymbol_modulus_sq_ge`, `berezinNorm_mul_opNorm_le`, `berezinNorm_le_inv_sqrt_sub_sq`, `berezinNorm_sq_le_of_inv_opNorm_mem_Ico`, `berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq`, `hardySpace_invertible_inequalities_witness` |
| Section 3 (Proposition 3.1–Corollary 3.1) | `Papers/arxiv_2109_09012/SpecialOperators.lean` | `selfCommutator`, `isHyponormal_iff_isPositive_selfCommutator`, `berezinNumber_pow_le_of_isStarNormal`, `hardyExampleOp`, `berezinNumber_hardyExampleOp`, `berezinNorm_hardyExampleOp_sq`, `berezinNorm_adjoint_le_of_isHyponormal`, `berezinNumber_selfCommutator_le_of_isHyponormal`, `berezinNumber_le_sqrt_berezinNorm_sq_sub_sInf`, `berezinNumber_lt_berezinNorm_of_sInf_pos`, `hardySpace_strict_berezinNumber_lt_berezinNorm_witness` |
| Formalization Notes Counterexamples | `Papers/arxiv_2109_09012/Errata.lean` | `counterexample_prop_3_1_eq_3_18`, `counterexample_eq_2_29`, `counterexample_eq_2_35`, `counterexample_eq_2_36`, `counterexample_remark_2_1_b_boundary` |

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source `main.tex` (`arXiv:2109.09012v1`, 2021-09-18) of Mubariz Garayev, Hocine Guediri, and Najla Altwaijry, *Reverse inequalities for the Berezin number of operators*. Each item has a machine-checked counterexample on the Hardy Hilbert space `TauCeti.HardySpace` over the open unit disk `Metric.ball (0 : ℂ) 1` in `Papers/arxiv_2109_09012/Errata.lean` and a proved repair in `Papers/arxiv_2109_09012/InvertibleInequalities.lean` or `Papers/arxiv_2109_09012/SpecialOperators.lean`.

---

### 1. Proposition 3.1, Eq. (3.18) — Omitted Square on the Berezin Norm

- **Source location**: `main.tex` (`arXiv:2109.09012v1`), Section 3, Proposition 3.1, Eq. (3.18) (lines 537–544).
- **Compiled statement**: For a normal operator $N \in \mathcal{B}(\mathscr{H}(\Omega))$ and an integer $n \ge 1$,
  $$\mathrm{ber}(N^n) \le \begin{cases} \|N^{n/2}\|_{\mathrm{ber}} & \text{if } n \text{ is even}, \\ \|N\| \|N^{(n-1)/2}\|_{\mathrm{ber}} & \text{if } n \text{ is odd}. \end{cases}$$
- **Note**: The exponent $2$ on the Berezin norm factor was omitted in Eq. (3.18). Both intermediate bounds derived in the proof of Proposition 3.1 — Eq. (3.3), $\mathrm{ber}(N^{2k}) \le \|N^k\|_{\mathrm{ber}}^2$, and Eq. (3.6), $\mathrm{ber}(N^{2k+1}) \le \|N\| \|N^k\|_{\mathrm{ber}}^2$ — retain the square.
- **Counterexample (`Papers.arxiv_2109_09012.counterexample_prop_3_1_eq_3_18`)**: Take $N = 2I$ on `TauCeti.HardySpace` ($N$ is normal). For $n = 2$, $\mathrm{ber}(N^2) = \mathrm{ber}(4I) = 4 > 2 = \|N\|_{\mathrm{ber}}$; for $n = 3$, $\mathrm{ber}(N^3) = \mathrm{ber}(8I) = 8 > 4 = \|N\| \|N\|_{\mathrm{ber}}$.
- **Amended statement (`Papers.arxiv_2109_09012.berezinNumber_pow_le_of_isStarNormal`)**:
  $$\mathrm{ber}(N^n) \le \begin{cases} \|N^{n/2}\|_{\mathrm{ber}}^2 & \text{if } n \text{ is even}, \\ \|N\| \|N^{(n-1)/2}\|_{\mathrm{ber}}^2 & \text{if } n \text{ is odd}. \end{cases}$$

---

### 2. Section 2, Eq. (2.29) — $\mathrm{ber}(A^2)$ in Place of $\mathrm{ber}^2(A)$

- **Source location**: `main.tex` (`arXiv:2109.09012v1`), Section 2, Eq. (2.29) (lines 430–436).
- **Compiled statement**: For $\mu \in \mathbb{C}$ with $0 < r \le |\mu| \le \sqrt{r^2 + 1}$ and $\|A - \mu I\| \le r$,
  $$\|A\|_{\mathrm{ber}}^2 \le |\mu|^2 \mathrm{ber}(A^2) + 2|\mu|\left(1 - \sqrt{|\mu|^2 - r^2}\right)\mathrm{ber}(A).$$
- **Note**: Substituting $B = \mu I$ into Theorem 2.1 (Eq. (2.23)) gives $\mathrm{ber}^2(B^* A) = \mathrm{ber}^2(\overline{\mu} A) = |\mu|^2 \mathrm{ber}^2(A)$, whereas Eq. (2.29) replaces $\mathrm{ber}^2(A)$ by $\mathrm{ber}(A^2)$.
- **Counterexample (`Papers.arxiv_2109_09012.counterexample_eq_2_29`)**: On `TauCeti.HardySpace`, let $r = 1$, $\mu = \sqrt{2}$, and let $A$ act as $\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ on $\mathrm{span}\{e_0, e_{10}\}$ and as $(\sqrt{2} - 1)I$ on $\{e_0, e_{10}\}^\perp$. Then $0 < r \le |\mu| \le \sqrt{r^2 + 1}$, $\|A - \mu I\| \le 1 = r$, and $1 - \sqrt{|\mu|^2 - r^2} = 0$. Evaluating at $\lambda = 0$ gives $\|A\|_{\mathrm{ber}}^2 \ge \|A e_0\|^2 = 1$, whereas $\mathrm{ber}(A^2) \le 11/30$, so the right-hand side is at most $11/15 < 1$.
- **Amended statement (`Papers.arxiv_2109_09012.berezinNorm_sq_le_sq_mul_berezinNumber_sq`)**:
  $$\|A\|_{\mathrm{ber}}^2 \le |\mu|^2 \mathrm{ber}^2(A) + 2|\mu|\left(1 - \sqrt{|\mu|^2 - r^2}\right)\mathrm{ber}(A).$$

---

### 3. Section 2, Eq. (2.35) — $\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}(A^2)$ in Place of $\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}^2(A)$

- **Source location**: `main.tex` (`arXiv:2109.09012v1`), Section 2, Eq. (2.35) (lines 499–506).
- **Compiled statement**: For $B = \mu I$ with $|\mu| \ge r > 0$ and $\|A - \mu I\| \le r$,
  $$0 \le \|A\|_{\mathrm{ber}}^2 - \mathrm{ber}(A^2) \le 2|\mu| \mathrm{ber}(A)\left(1 - \sqrt{1 - \left(\frac{r}{|\mu|}\right)^2}\right).$$
- **Note**: Substituting $B = \mu I$ into Theorem 2.2 (Eq. (2.31)) yields $\|A\|_{\mathrm{ber}}^2 |\mu|^2 - \mathrm{ber}^2(\overline{\mu} A) = |\mu|^2 (\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}^2(A))$, so dividing by $|\mu|^2$ gives $\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}^2(A)$ rather than $\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}(A^2)$.
- **Counterexample (`Papers.arxiv_2109_09012.counterexample_eq_2_35`)**: On `TauCeti.HardySpace`, let $J = e_4 \otimes e_0^* - e_0 \otimes e_4^*$, let $P_0, P_4$ be the rank-one orthogonal projections onto $\mathbb{C} e_0, \mathbb{C} e_4$, and set $\mu = 1$, $r = 1/3$, and $A = \frac{2}{3}I + \frac{1}{3}(P_0 + P_4) + \frac{1}{3}J$. Then $\|A - \mu I\| \le 1/3 = r$, $\|A\|_{\mathrm{ber}}^2 \ge \|A e_0\|^2 = 10/9$, and $\mathrm{ber}(A^2) \le 26/27$, so $\|A\|_{\mathrm{ber}}^2 - \mathrm{ber}(A^2) \ge 4/27$, whereas $\mathrm{ber}(A) \le 7/6$ and $2|\mu|\mathrm{ber}(A)(1 - \sqrt{1 - (r/|\mu|)^2}) \le 7/51 < 4/27$.
- **Amended statement (`Papers.arxiv_2109_09012.berezinNorm_sq_sub_berezinNumber_sq_of_sub_smul_id`)**:
  $$0 \le \|A\|_{\mathrm{ber}}^2 - \mathrm{ber}^2(A) \le 2|\mu| \mathrm{ber}(A)\left(1 - \sqrt{1 - \left(\frac{r}{|\mu|}\right)^2}\right).$$

---

### 4. Section 2, Eq. (2.36) — $\|A\|_{\mathrm{ber}}^4$ in Place of $\|A\|_{\mathrm{ber}}^2 \|A\|^2$

- **Source location**: `main.tex` (`arXiv:2109.09012v1`), Section 2, Eq. (2.36) (lines 507–515).
- **Compiled statement**: For invertible $A$ with $\|A - \mu A^*\| \le r$ and $\|A^{-1}\| \le |\mu|/r$ ($r > 0$, $\mu \ne 0$),
  $$0 \le \|A\|_{\mathrm{ber}}^4 - \mathrm{ber}^2(A^2) \le 2|\mu| \mathrm{ber}(A^2) \frac{\|A\|}{\|A^{-1}\|}\left(\|A\| \|A^{-1}\| - \sqrt{1 - \frac{r^2}{|\mu|^2}\|A^{-1}\|^2}\right).$$
- **Note**: Setting $B = \mu A^*$ in Theorem 2.2 (Eq. (2.31)) produces $\|A\|_{\mathrm{ber}}^2 \|B\|^2 - \mathrm{ber}^2(B^* A) = |\mu|^2 (\|A\|_{\mathrm{ber}}^2 \|A\|^2 - \mathrm{ber}^2(A^2))$; dividing by $|\mu|^2$ gives $\|A\|_{\mathrm{ber}}^2 \|A\|^2 - \mathrm{ber}^2(A^2)$, whereas Eq. (2.36) replaces $\|A\|^2$ by $\|A\|_{\mathrm{ber}}^2$, which can violate even the nonnegativity lower bound $0 \le \cdots$.
- **Counterexample (`Papers.arxiv_2109_09012.counterexample_eq_2_36`)**: On `TauCeti.HardySpace`, let $A$ act as $\begin{pmatrix} 0 & 6 \\ 3 & 0 \end{pmatrix}$ on $\mathrm{span}\{e_0, e_1\}$ and as $3I$ on $\{e_0, e_1\}^\perp$, with $\mu = 1$ and $r = 3$. Then $A$ is invertible with $\|A^{-1}\| \le 1/3 = |\mu|/r$, $\|A - \mu A^*\| \le 3 = r$, and $A^2$ acts as $18I$ on $\mathrm{span}\{e_0, e_1\}$, giving $\mathrm{ber}^2(A^2) \ge |\widetilde{A^2}(0)|^2 = 324$, while $\|A\|_{\mathrm{ber}}^2 \le 63/4$ implies $\|A\|_{\mathrm{ber}}^4 - \mathrm{ber}^2(A^2) \le (63/4)^2 - 324 < 0$.
- **Amended statement (`Papers.arxiv_2109_09012.berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq_of_sub_adjoint`)**:
  $$0 \le \|A\|_{\mathrm{ber}}^2 \|A\|^2 - \mathrm{ber}^2(A^2) \le 2|\mu| \mathrm{ber}(A^2) \frac{\|A\|}{\|A^{-1}\|}\left(\|A\| \|A^{-1}\| - \sqrt{1 - \frac{r^2}{|\mu|^2}\|A^{-1}\|^2}\right).$$

---

### 5. Section 2, Remark 2.1(b), Eq. (2.21) — Non-Strict Boundary $\|A\| \ge r / |\mu|$

- **Source location**: `main.tex` (`arXiv:2109.09012v1`), Section 2, Remark 2.1(b), Eq. (2.21) (lines 361–370).
- **Compiled statement**: Remark 2.1(b) specializes Proposition 2.4 (which requires $\|A - B\|_{\mathrm{ber}} \le r < \|B\|$) to $B = \mu A^*$ ($\mu \ne 0$) under the non-strict condition $\|A\| \ge r / |\mu|$.
- **Note**: At the boundary equality $\|A\| = r / |\mu|$ (witnessed on `TauCeti.HardySpace` by $A = I$, $\mu = 1$, $r = 1$ in `Papers.arxiv_2109_09012.counterexample_remark_2_1_b_boundary`), the denominator $\sqrt{\|A\|^2 - (r / |\mu|)^2}$ in Eq. (2.21) vanishes. Requiring the strict inequality $\|A\| > r / |\mu|$ (matching $r < \|B\| = |\mu| \|A\|$ in Proposition 2.4) guarantees a strictly positive denominator (`Papers.arxiv_2109_09012.berezinNorm_le_inv_sqrt_sub_div_sq`).

## Source & Attribution

- **Title**: *Reverse inequalities for the Berezin number of operators*
- **Author(s)**: Mubariz Garayev, Hocine Guediri, Najla Altwaijry
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.09012 (`arXiv:2109.09012v1`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
