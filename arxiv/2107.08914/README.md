# Semigroup Property of Fractional Differential Operators and Its Applications (`arXiv:2107.08914`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of N. D. Cong, *"Semigroup property of fractional differential operators and its applications"* (`arXiv:2107.08914v1`, 2021-07-19) in Lean 4, strictly inside `namespace Papers.arxiv_2107_08914` and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All compiled definitions, theorems, propositions, corollaries, mathematical remarks, and Section 5 illustrative examples in `main.tex` are formalized on canonical `Mathlib` and `PaperLib` fractional-calculus, Mittag-Leffler, and Matignon-stability carriers. Several compiled source statements contain repairable typos or missing domain hypotheses (in Definition 2, Proposition 11(iii), Theorem 13 / Eq. (11), Theorem 15 / Eq. (14), Theorem 17 / Eqs. (16)–(17), Example 18 / Eqs. (18)–(20), and Example 19 / Eqs. (21)–(22)); every such discrepancy is proved false by an explicit counterexample and proved in repaired form as documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Semigroup property of fractional differential operators and its applications*
- **Author(s)**: N. D. Cong
- **Copyright**: Copyright © 2021 N. D. Cong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08914 (`arXiv:2107.08914v1`, 2021-07-19); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2107_08914.lean`](Papers/arxiv_2107_08914/) | Root export barrel re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2107_08914/Defs.lean) | Fractional integrals `rlIntegral`, RL and Caputo derivatives (`rlDerivWithin`, `caputoDerivWithin`), regularity predicates (`IsContRLDiffOn`, `IsRLDiffOn`, `IsContCaputoDiffOn`, `IsCaputoDiffOn`), Taylor–RL remainder, Miller–Ross commutation, Diethelm Lemmas 2.12 & 3.11 |
| [`RiemannLiouvilleSemigroup.lean`](Papers/arxiv_2107_08914/RiemannLiouvilleSemigroup.lean) | Subsection 3.1: Theorem 3 (Parts I & II), Theorem 4 (Parts (i) & (ii)), Proposition 5 (Parts (i) & (ii)), Remark 6(i) |
| [`VolterraExistence.lean`](Papers/arxiv_2107_08914/VolterraExistence.lean) | Volterra integral equivalence for order `(0, 1]` and multi-order systems, plus Diethelm–Siegmund–Tuan Theorem 2.3 via Bielecki weighted contraction |
| [`CaputoSemigroup.lean`](Papers/arxiv_2107_08914/CaputoSemigroup.lean) | Subsection 3.2: Proposition 7, Theorem 8, Theorem 9 (Parts I & II), Theorem 10, Proposition 11 (Parts (i), (ii), (iii) counterexample & repair), Remark 12(i), Definition 2 counterexample |
| [`MultiTermReduction.lean`](Papers/arxiv_2107_08914/MultiTermReduction.lean) | Section 4: `IsMultiTermCaputoSol`, rational single-term reduction (Theorem 13 + counterexample), Corollary 14, multi-order reduction (Theorem 15 + counterexample), infinite-interval & commensurate remarks (Remark 16(i)–(ii)), general Lipschitz existence–uniqueness (Theorem 17) |
| [`Examples.lean`](Papers/arxiv_2107_08914/Examples.lean) | Section 5: Example 18 (fundamental solutions, derivative regularity, reduction to `ex1_A`, Formalization Notes repairs) and Example 19 (`ex2_A` / `ex2_AStar`, characteristic polynomial, Matignon stability, asymptotic decay, non-$C^1$ regularity) |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| $J_a^\alpha$ (Section 2, Diethelm Def 2.1, Thm 2.2) | `rlIntegral`, `rlIntegral_rlIntegral`, `continuousOn_rlIntegral` |
| Definition 1 (`\label{def.RL}`) | `rlDerivWithin`, `IsRLDiffOn`, `IsContRLDiffOn` |
| Definition 2 (`\label{def.Cap}`; see [Formalization Notes](#formalization-notes) Item 1) | `taylorPolyWithin`, `caputoDerivWithin`, `IsCaputoDiffOn`, `IsContCaputoDiffOn`, `defCap_rlDiff_counterexample` |
| Miller–Ross Thm 2(b) & Diethelm Lem 2.12, 3.11 | `derivWithin_rlIntegral_eq_rlIntegral_derivWithin`, `isContRLDiffOn_of_contDiffOn_one_at_left`, `isContCaputoDiffOn_of_contDiffOn_ceil` |
| Theorem 3 (`\label{thm.RL1}`) Part I (i)–(ii), (iii), Part II | `thm_RL1_part1`, `thm_RL1_part1_iii`, `thm_RL1_part2` |
| Theorem 4 (`\label{thm.RL2}`) (i), (ii) | `thm_RL2_part1`, `thm_RL2_part2` |
| Proposition 5 (`\label{prp.RL3}`) (i), (ii) | `prp_RL3_i`, `prp_RL3_ii` |
| Remark 6(i) (`\label{rem.RL}`) | `rem_RL_left_eq_zero` |
| Proposition 7 (`\label{prp.Cap1}`) | `prp_Cap1` |
| Theorem 8 (`\label{thm.Cap2}`) | `thm_Cap2` |
| Theorem 9 (`\label{thm.Cap3}`) Part I, Part II | `thm_Cap3_part1`, `thm_Cap3_part2` |
| Theorem 10 (`\label{thm.Cap4}`) | `thm_Cap4` |
| Proposition 11 (`\label{prp.Cap5}`) (i), (ii), (iii) (see [Formalization Notes](#formalization-notes) Item 2) | `prp_Cap5_i`, `prp_Cap5_ii`, `prp_Cap5_iii_semigroup_of_one_half_two_thirds`, `prp_Cap5_iii_counterexample`, `prp_Cap5_iii_rpow_not_contDiffOn`, `prp_Cap5_iii_sharp` |
| Remark 12(i) (`\label{rem.Cap}`) | `rem_Cap_left_ne_zero` |
| Volterra equivalence (Section 4) | `isContCaputoDiffOn_eq_volterra_iff`, `IsMultiOrderCaputoSol`, `isMultiOrderCaputoSol_iff_volterra` |
| Diethelm–Siegmund–Tuan (2017) Thm 2.3 | `existsUnique_isMultiOrderCaputoSol`, `existsUnique_singleOrderCaputoSol` |
| Theorem 13 (`\label{thm.reduce}`; see [Formalization Notes](#formalization-notes) Item 3) | `singleTermRHS`, `singleTermInit`, `exists_common_denom_of_rat`, `thm_reduce_forward`, `thm_reduce_backward`, `thm_reduce_counterexample` |
| Corollary 14 (`\label{cor.1}`) | `cor_1`, `cor_1_of_rat` |
| Theorem 15 (`\label{thm.reduce1}`; see [Formalization Notes](#formalization-notes) Item 4) | `multiOrderSteps`, `multiOrderRHS`, `multiOrderInit`, `thm_reduce1_forward`, `thm_reduce1_backward`, `thm_reduce1_counterexample` |
| Remark 16 (`\label{rem.reduce}`) (i)–(ii) | `caputoDerivIci`, `rem_reduce_Ici`, `rem_reduce1_Ici`, `commensurateRHS`, `commensurateInit`, `rem_reduce_commensurate` |
| Theorem 17 (`\label{thm.reduce2}`; see [Formalization Notes](#formalization-notes) Item 5) | `thm_reduce2` |
| Example 18 (Eqs. (18)–(20); see [Formalization Notes](#formalization-notes) Item 6) | `ex1_x0`, `ex1_x0_eq_mittagLeffler`, `ex1_x1`, `ex1_x1_deriv`, `ex1_x1_deriv_counterexample`, `ex1_x1_iteratedDeriv_two`, `ex1_x1_iteratedDeriv_two_counterexample`, `mittagLefflerOne_sub_linear`, `ex1_x1_mittagLeffler_identity`, `ex1_y_hat_2_counterexample`, `ex1_A`, `ex1_charpoly`, `ex1_yhat1`, `ex1_yhat2`, `ex1_reduction`, `ex1_yhat1_solves`, `ex1_yhat2_solves`, `ex1_x0_solves`, `ex1_x1_solves` |
| Example 19 (Eqs. (21)–(22); see [Formalization Notes](#formalization-notes) Item 7) | `ex2_A`, `ex2_AStar`, `ex2_charpoly`, `ex2_reduction`, `ex2_isMatignonStable`, `ex2_asymptotic_decay`, `ex2_sol_not_contDiffOn_one` |

All external textbook citations in the paper (Miller–Ross Theorem 2(b), Diethelm Lemmas 2.12 and 3.11, Diethelm–Siegmund–Tuan Theorem 2.3, and Matignon stability) are proved unconditionally from `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without introducing any additional axioms or hypothesis binders.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_08914
lake exe axioms --module Papers.arxiv_2107_08914
```

## Formalization Notes

Source: N. D. Cong, *"Semigroup property of fractional differential operators and its applications"*, `arXiv:2107.08914v1` (`main.tex`, 2021-07-19). All items below are repairable discrepancies in the compiled preprint; every item has a formal counterexample and/or repair verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2107_08914`.

---

### 1. Definition 2 (`main.tex:168-174`, `arXiv:2107.08914`)

- **Compiled statement**: Before defining ${}^C D_a^\alpha f := {}^{RL}D_a^\alpha(f - T_{m-1}[f; a])$, the preamble (`main.tex:169-170`) states: *"assume that $f \in C^{m-1}[a, b]$ is such that ${}^{RL}D_a^\alpha f$ exists and belongs to $L_1[a, b]$."* Meanwhile, `main.tex:187` notes that every $f \in C^m[a, b]$ has a continuous Caputo derivative ${}^C D_a^\alpha f$.
- **Discrepancy and counterexample**: When $\alpha > 1$ ($m = \lceil \alpha \rceil \ge 2$), ${}^{RL}D_a^\alpha f$ generally fails to belong to $L_1[a, b]$ even for smooth constant functions $f \in C^m[a, b]$ because the Taylor polynomial $T_{m-1}[f; a]$ is not subtracted before applying ${}^{RL}D_a^\alpha$. On $[0, 1]$ with $\alpha = 3/2$, `Papers.arxiv_2107_08914.defCap_rlDiff_counterexample` proves that $f(t) \equiv 1$ satisfies $f \in C^2([0, 1])$ and `IsContCaputoDiffOn (3 / 2) 0 1 f`, yet `¬ IsRLDiffOn (3 / 2) 0 1 f` (since ${}^{RL}D_0^{3/2} 1 = c\, t^{-3/2} \notin L_1(0, 1)$). Similarly, for $0 < \alpha < 1$, continuous Riemann–Liouville $\alpha$-differentiability forces $f(a) = 0$ (`Papers.arxiv_2107_08914.rem_RL_left_eq_zero`), whereas continuous Caputo $\alpha$-differentiability allows $f(a) \neq 0$ (`Papers.arxiv_2107_08914.rem_Cap_left_ne_zero`).
- **Repair**: The existence and integrability (or continuity) condition applies to the Taylor-subtracted remainder ${}^{RL}D_a^\alpha(f - T_{m-1}[f; a])$, as formalized in `Papers.arxiv_2107_08914.IsCaputoDiffOn` and `Papers.arxiv_2107_08914.IsContCaputoDiffOn`.

---

### 2. Proposition 11(iii) (`main.tex:604-605, 626-632`, `arXiv:2107.08914`)

- **Compiled statement**: Asserts that for *every* $\beta, \gamma > 0$ with $\beta, \gamma \notin \mathbb{N}$, there exists $h \in C^{\lceil \beta \rceil - 1}[a, b]$ that is continuously Caputo $\beta$-differentiable with ${}^C D_a^\beta h$ continuously Caputo $\gamma$-differentiable, yet ${}^C D_a^\gamma({}^C D_a^\beta h) \neq {}^C D_a^{\beta + \gamma} h$, taking $h(t) = (t - a)^\beta$ (`main.tex:626`).
- **Discrepancy and counterexample**: When ${}^C D_a^{\beta+\gamma} h$ is required to lie in its Definition 2 domain $C^{\lceil \beta + \gamma \rceil - 1}[a, b]$, the universal statement over all non-integer $\beta, \gamma > 0$ is false (and Cong's witness $h(t) = (t - a)^\beta$ fails to lie in $C^{\lceil \beta + \gamma \rceil - 1}[a, b]$ whenever $\beta + \gamma > \lceil \beta \rceil$). Specifically, for $\beta = 1/2$ and $\gamma = 2/3$ on $[0, 1]$, `Papers.arxiv_2107_08914.prp_Cap5_iii_semigroup_of_one_half_two_thirds` proves that any $h \in C^1([0, 1])$ whose Caputo $(1/2)$-derivative is continuously Caputo $(2/3)$-differentiable is automatically continuously Caputo $(7/6)$-differentiable and satisfies ${}^C D_0^{2/3}({}^C D_0^{1/2} h) = {}^C D_0^{7/6} h$ everywhere on $[0, 1]$ (disproved literally in `Papers.arxiv_2107_08914.prp_Cap5_iii_counterexample`). Moreover, the paper's witness $h(t) = t^{1/2}$ does not lie in $C^1([0, 1])$ (`Papers.arxiv_2107_08914.prp_Cap5_iii_rpow_not_contDiffOn`).
- **Repair and regime clarification**: Under $\beta + \gamma \le \lceil \beta \rceil$ (which is sharp for Cong's witness $h(t) = (t - a)^\beta$ and for $0 < \gamma < 1$, where $\lceil \beta + \gamma \rceil = \lceil \beta \rceil$ and Theorem 9 fails only because $({}^C D_a^\beta h)(a) = \Gamma(\beta + 1) \neq 0$), `Papers.arxiv_2107_08914.prp_Cap5_iii_sharp` proves that $h(t) = (t - a)^\beta$ lies in $C^{\lceil \beta + \gamma \rceil - 1}([a, b])$, satisfies continuous Caputo $\beta$-differentiability of $h$ and continuous Caputo $\gamma$-differentiability of ${}^C D_a^\beta h$, is ($L_1$-)Caputo $(\beta + \gamma)$-differentiable, and satisfies ${}^C D_a^\gamma({}^C D_a^\beta h)(t) \neq {}^C D_a^{\beta + \gamma} h(t)$ for all $t \in (a, b)$. Note that $\beta + \gamma \le \lceil \beta \rceil$ is not necessary when $\gamma > 1$: for $\gamma > 1$ with $\{\beta\} + \{\gamma\} \le 1$ (e.g., $\beta = 1/2$, $\gamma = 5/4$, where $\beta + \gamma = 7/4 > 1 = \lceil \beta \rceil$ and $\lceil \beta + \gamma \rceil = 2$), higher-power witnesses $h(t) = (t - a)^{\beta + \lceil \gamma \rceil - 1}$ (such as $h(t) = t^{3/2} \in C^1([0, 1])$) still satisfy all hypotheses and violate the Caputo semigroup identity.

---

### 3. Theorem 13 / Eq. (11) (`main.tex:679-680`, `arXiv:2107.08914`)

- **Compiled statement**: The last equation of Eq. (11) (`main.tex:678-680`) writes
  $${}^C D_a^\gamma x_{N-1}(t) = f\big(t, x_0(t), {}^C D_a^{\alpha_1} x_{\alpha_1/\gamma}(t), \dots, {}^C D_a^{\alpha_{k-1}} x_{\alpha_{k-1}/\gamma}(t)\big).$$
- **Discrepancy and counterexample**: The variable $x_{\alpha_j/\gamma}$ already stands for ${}^C D_a^{\alpha_j} x$, so applying ${}^C D_a^{\alpha_j}$ a second time differentiates it spuriously. Using the literal right-hand side (`Papers.arxiv_2107_08914.singleTermRHSLiteral`), `Papers.arxiv_2107_08914.thm_reduce_counterexample` refutes item 1 of Theorem 13 on $\alpha = (1, 2)$, $M = 1$, $N = 2$, $f(t, y_0, y_1) = y_1$, $x_0 \equiv 0$, $[a, b] = [0, 1]$, and $X(t) = (t^2 / 2, t)^T$.
- **Repair**: Omitting the spurious ${}^C D_a^{\alpha_j}$ operators (`Papers.arxiv_2107_08914.singleTermRHS`) restores both directions of equivalence in `Papers.arxiv_2107_08914.thm_reduce_forward` and `Papers.arxiv_2107_08914.thm_reduce_backward`.

---

### 4. Theorem 15 / Eq. (14) (`main.tex:738-744`, `arXiv:2107.08914`)

- **Compiled statement**: The piecewise initial condition Eq. (14) (`main.tex:738-744`) sets $x_j(a) = x_a^{(l)}$ when $j = l \in \mathbb{N}$ (`main.tex:741`).
- **Discrepancy and counterexample**: Because $j$ is always a natural-number index, the literal condition $j = l \in \mathbb{N}$ fires for every $j \ge 2$ even when $\alpha_{j-1} \notin \mathbb{N}$, violating $({}^C D_a^{\alpha_{j-1}} x)(a) = 0$ for non-integer $\alpha_{j-1}$ and mismatching the derivative order $l = \alpha_{j-1}$ when $\alpha_{j-1} \in \mathbb{N}$. `Papers.arxiv_2107_08914.thm_reduce1_counterexample` refutes both $1$-based (`multiOrderInitLiteralOne`) and $0$-based (`multiOrderInitLiteralZero`) literal interpretations on $\alpha = (1/2, 1, 3/2)$, $f \equiv 0$, $x(t) = t$ on $[0, 1]$.
- **Repair**: Conditioning on $\alpha_{j-1} = l \in \mathbb{N}$ (`Papers.arxiv_2107_08914.multiOrderInit`) gives the true equivalence in `Papers.arxiv_2107_08914.thm_reduce1_forward` and `Papers.arxiv_2107_08914.thm_reduce1_backward`.

---

### 5. Theorem 17 (`main.tex:796`, `arXiv:2107.08914`)

- **Compiled statement**: In the conclusion of Theorem 17 (`main.tex:796`), the text writes *"for any $x_0 \in \mathbb{R}^k$ there exists unique continuous solution $x : [a, b] \to \mathbb{R}^k$ to the equation (16) that satisfies the initial conditions (17)"*.
- **Discrepancy and repair**: Eq. (16) (`main.tex:784-785`) is a scalar multi-term equation for $x : [a, b] \to \mathbb{R}$ with $m = \lceil \alpha_k \rceil$ classical initial derivatives $(D^j x)(a) = x_a^{(j)}$ ($0 \le j < \lceil \alpha_k \rceil$) in Eq. (17) (`main.tex:789-790`), rather than an $\mathbb{R}^k$-valued function with initial datum in $\mathbb{R}^k$ (whereas the reduced multi-order system Eq. (13) takes values in $\mathbb{R}^k$ with $k$ components). `Papers.arxiv_2107_08914.thm_reduce2` proves existence and uniqueness of the scalar solution $x : \mathbb{R} \to \mathbb{R}$ (`Papers.arxiv_2107_08914.IsMultiTermCaputoSol`).

---

### 6. Example 18 (`main.tex:825-830, 862, 878-891`, `arXiv:2107.08914`)

- **Compiled statements**:
  1. `main.tex:825`: States $D x_1 = E_\gamma(t^\gamma) + E_{\gamma, \gamma}(t^\gamma) t^\gamma$ on $[0, 2]$, and `main.tex:827-830` states $D^2 x_1 = E_{\gamma, \gamma}(t^\gamma) t^\gamma + (D E_{\gamma, \gamma}(t^\gamma)) t^\gamma + E_{\gamma, \gamma}(t^\gamma) \gamma t^{\gamma - 1}$ for $0 < t \le 2$ (with $\gamma = 1/2$).
     - **Counterexample**: `Papers.arxiv_2107_08914.ex1_x1_deriv_counterexample` proves $D x_1(1) \neq E_{1/2}(1) + E_{1/2, 1/2}(1)$, and `Papers.arxiv_2107_08914.ex1_x1_iteratedDeriv_two_counterexample` proves $D^2 x_1(1) \neq E_{1/2, 1/2}(1) \cdot 1^{1/2} + (D E_{1/2, 1/2}(s^{1/2}))(1) \cdot 1^{1/2} + E_{1/2, 1/2}(1) \cdot \frac{1}{2} \cdot 1^{-1/2}$.
     - **Repair**: Since $x_1(t) = t E_{1/2, 2}(t^{1/2})$, termwise differentiation gives $D x_1(t) = E_{1/2}(t^{1/2})$ on $[0, 2]$ (`Papers.arxiv_2107_08914.ex1_x1_deriv`) and $x_1 \in C^2((0, 2])$ with $D^2 x_1(t) = t^{-1/2} E_{1/2, 1/2}(t^{1/2})$ on $(0, 2]$ and $x_1 \notin C^2([0, 2])$ (`Papers.arxiv_2107_08914.ex1_x1_iteratedDeriv_two`).
  2. `main.tex:862`: Displays `\det({\rm diag}(\lambda I - A) = \lambda^3 - \lambda^2` (extra `\mathrm{diag}` and missing right parenthesis) in Eq. (20). Exact characteristic polynomial verified in `Papers.arxiv_2107_08914.ex1_charpoly`.
  3. `main.tex:878-885, 891`: Writes $\hat{y}_2(t) = \big(-1 - t^\gamma + \Gamma(1+\gamma) E_\gamma(t^\gamma),\; -\Gamma(1+\gamma) + \Gamma(1+\gamma) E_\gamma(t^\gamma),\; \Gamma(1+\gamma) E_\gamma(t^\gamma)\big)^T$ from $(a_1 = 0, a_2 = -1/\Gamma(1+\gamma))$, and states $-1 - t^\gamma + \Gamma(1+\gamma) E_\gamma(t^\gamma) = t E_{\gamma, 2}(t^\gamma)$.
     - **Counterexample**: `Papers.arxiv_2107_08914.ex1_y_hat_2_counterexample` proves $-1 - 0^{1/2} + \Gamma(3/2) E_{1/2}(0) \neq 0 \cdot E_{1/2, 2}(0)$ at $t = 0$.
     - **Repair**: Using $(a_1 = -1, a_2 = -1/\Gamma(1+\gamma))$ in the general solution `main.tex:872-876` divides $t^\gamma$ by $\Gamma(1+\gamma)$ and removes the stray $\Gamma(1+\gamma)$ factor from the $E_\gamma(t^\gamma)$ and second/third terms, yielding the true identity $-1 - t^{1/2}/\Gamma(3/2) + E_{1/2}(t^{1/2}) = t E_{1/2, 2}(t^{1/2})$ (`Papers.arxiv_2107_08914.ex1_x1_mittagLeffler_identity`, `Papers.arxiv_2107_08914.mittagLefflerOne_sub_linear`) and the true fundamental vector `Papers.arxiv_2107_08914.ex1_yhat2` (`Papers.arxiv_2107_08914.ex1_yhat2_solves`).

---

### 7. Example 19 (`main.tex:921`, `arXiv:2107.08914`)

- **Compiled statement**: Lists the eigenvalues of $A^*$ as `-0.1.03917` and $0.101958 \pm 0.10385 i$.
- **Discrepancy and repair**: `-0.1.03917` contains a stray decimal point (typo for `-0.103917`). Rather than relying on numerical root approximations, `Papers.arxiv_2107_08914.ex2_charpoly` computes the exact characteristic polynomial of $A^*$ and `Papers.arxiv_2107_08914.ex2_isMatignonStable` proves algebraically that every complex root $z$ satisfies $|\arg z| > \pi / 4 > \pi / 8$, yielding Matignon stability of order $1/4$ and convergence to $0$ (`Papers.arxiv_2107_08914.ex2_asymptotic_decay`).
