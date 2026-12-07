# The Elephant Random Walk with Gradually Increasing Memory (`arXiv:2110.13497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Allan Gut and Ulrich Stadtmüller, *The Elephant random walk with gradually increasing memory* (`arXiv:2110.13497v1`, `115.tex`).

## Formalization Notes

Source: Allan Gut and Ulrich Stadtmüller, *The Elephant random walk with gradually increasing memory* (`arXiv:2110.13497v1`, `115.tex`).

Every discrepancy listed below does not hold as stated under all standing and local assumptions of `115.tex` when $0 < r < 1$ (or $3/4 < p < 1$ in Section 6). For each item, the formalization provides both a formal counterexample on a constructed `IsDelayedERWWithMemory` / `IsERWWithMemory` triangular array (`Papers/arxiv_2110_13497/Errata.lean`) and a sharp amended theorem proved under standard Lean axioms.

---

### 1. Delayed ERW Second Moment & Regime Boundary (Section 4.1 and Section 5)

In the proof of Proposition 4.1 (`115.tex:273–277`), the conditional second moment of steps $k > m$ is evaluated using $E(X_k^2 \mid \mathcal{F}_m) = p + q$. Under the delayed ERW transition law (`115.tex:223`), however, a past step $X_K = 0$ produces $X_k = 0$ regardless of whether the elephant chooses to copy or negate it, so
$$E(X_k^2 \mid \mathcal{F}_m) = (p + q) \frac{1}{m} \sum_{j=1}^m X_j^2 = (1 - r) \frac{N_m^*}{m}.$$
Because $N_m^* / m^{1-r} \to Y / \Gamma(2 - r)$ almost surely and in $L^2$ (as in Section 4.2), $N_m^* / m = O(m^{-r}) \to 0$ whenever $r > 0$. Consequently, the true phase transition for the full-memory delayed ERW occurs at $2(p - q) = p + q$, i.e., $p = 3q$ (not $p - q = 1/2$, which coincides with $p = 3q$ only when $r = 0$), and the subcritical/critical fluctuations scale with $m^{(1+r)/2}/n$ (respectively $m^{(1+r)/2}/(n\sqrt{\log m})$, or $m^{r/2}/\sqrt{n}$ when $p = q$), yielding normal scale mixtures driven by $\sqrt{Y / \Gamma(2 - r)}$ rather than two-component mixtures $(p + q)\mathcal{N}_{0,\sigma^2} + r\delta_0$.

This affects the following statements when $0 < r < 1$:

1. **Proposition 4.1(a), variance (`115.tex:232–233`)**:
   - *Printed statement*: For $p - q < 1/2$, $\operatorname{Var}(S_n \sqrt{m} / n) = \frac{(p^2 - q^2)^2}{1 - 2(p - q)} + o(1)$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_proposition_4_1_a_var` ($p = 1/2, q = 1/4, r = 1/4$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $\operatorname{Var}(S_n \sqrt{m_n} / n) \to 0 \neq 9/128$ (in fact `proposition_4_1_a_var_unrepaired_zero` shows the limit is $0$ for all $0 < r < 1$ and $p - q < 1/2$).
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.proposition_4_1_a_var_repaired` (for $p < 3q$, $q < 1$, $r < 1$, $\operatorname{Var}(S_n m^{(1+r)/2}/n) \to \frac{(p - q)^2(p + q)}{(3q - p)\Gamma(p + q)}$).

2. **Proposition 4.1(b), variance (`115.tex:238–239`)**:
   - *Printed statement*: For $p - q = 1/2$, $\operatorname{Var}(S_n \sqrt{m / \log m} / n) = \frac{1}{4}(p + q)^2 + o(1)$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_proposition_4_1_b_var` ($p = 5/8, q = 1/8, r = 1/4$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): since $p > 3q$, $\operatorname{Var}(S_n \sqrt{m_n / \log m_n} / n) \to 0 \neq 9/64$.
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.proposition_4_1_b_var_repaired` (at $p = 3q$, $r < 1$, $\operatorname{Var}(S_n m^{(1+r)/2} / (n\sqrt{\log m})) \to \frac{(p - q)^2(1 - r)}{\Gamma(1 - r)}$).

3. **Proposition 4.1(c), limiting variance formula (`115.tex:244, 247`)**:
   - *Printed statement*: For $p - q > 1/2$, $\operatorname{Var}(L) = \frac{(p + q)^2}{(2(p - q) - 1)\Gamma(2(p - q))} - \frac{(p - q)^2}{\Gamma^2(1 + p - q)}$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_proposition_4_1_c_var` ($p = 3/4, q = 1/8, r = 1/8$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): the true first-term coefficient is $(p + q)/(p - 3q) = 7/3$, not $(p + q)^2/(2(p - q) - 1) = 49/16$.
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.proposition_4_1_c_var_repaired` (for all $3q < p$, $r < 1$, $\operatorname{Var}(S_n m^{1+q-p}/n) \to (p - q)^2\big(\frac{p + q}{(p - 3q)\Gamma(2(p - q))} - \frac{(p - q)^2}{\Gamma^2(1 + p - q)}\big)$).

4. **Remark 4.1 (`115.tex:249–250`)**:
   - *Printed statement*: If $p = q$ then $\operatorname{Var}(S_n / \sqrt{n}) \to 1$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_remark_4_1` ($p = q = 1/4, r = 1/2$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $\operatorname{Var}(S_n / \sqrt{n}) \to 0 \neq 1$ (`remark_4_1_unrepaired_zero` shows the limit is $0$ for all $p = q$ and $0 < r < 1$).
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.remark_4_1_repaired` (for $p = q$, $r < 1$, $\operatorname{Var}(S_n m^{r/2}/\sqrt{n}) \to \frac{1 - r}{\Gamma(1 - r)}$).

5. **Theorem 4.1(a) (`115.tex:252–253`)**:
   - *Printed statement*: If $p - q < 1/2$, then $S_n \sqrt{m} / n \xrightarrow{d} (p + q)\mathcal{N}_{0,\frac{(p-q)^2(p+q)}{1-2(p-q)}} + r\delta_0$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_theorem_4_1_a` ($p = 1/2, q = 1/4, r = 1/4$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $S_n \sqrt{m_n} / n \to 0$ in $L^2$ (hence in distribution to $\delta_0$), giving a counterexample to convergence to the printed mixture via characteristic functions.
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.theorem_4_1_a_repaired` (for $0 < p < 3q$, $r < 1$, $S_n m^{(1+r)/2}/n \xrightarrow{d} (p - q)\sqrt{Y/\Gamma(2 - r)}\,Z$ with independent $Z \sim \mathcal{N}(0, (p + q)/(3q - p))$).

6. **Theorem 4.1(b) (`115.tex:254–255`)**:
   - *Printed statement*: If $p - q = 1/2$, then $S_n \sqrt{m / \log m} / n \xrightarrow{d} (p + q)\mathcal{N}_{0, \frac{1}{4}(p + q)} + r\delta_0$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_theorem_4_1_b` ($p = 5/8, q = 1/8, r = 1/4$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $S_n \sqrt{m_n / \log m_n} / n \to 0$ in $L^2$.
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.theorem_4_1_b_repaired` (for $p = 3q$, $r < 1$, $S_n m^{(1+r)/2}/(n\sqrt{\log m}) \xrightarrow{d} (p - q)\sqrt{(1 - r)Y/\Gamma(2 - r)}\,Z$ with independent $Z \sim \mathcal{N}(0, 1)$).

7. **Remark 4.2 (`115.tex:260–262`)**:
   - *Printed statement*: If $p = q$, then $S_n / \sqrt{n} \xrightarrow{d} 2p\,\mathcal{N}_{0, 1} + (1 - 2p)\delta_0$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_remark_4_2` ($p = q = 1/4, r = 1/2$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $S_n / \sqrt{n} \to 0$ in $L^2$.
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.remark_4_2_repaired` (for $p = q$, $r < 1$, $S_n m^{r/2}/\sqrt{n} \xrightarrow{d} \sqrt{(1 - r)Y/\Gamma(2 - r)}\,Z$ with independent $Z \sim \mathcal{N}(0, 1)$).

8. **Theorem 5.2(a)–(b) (`115.tex:384–385`)**:
   - *Printed statement*: Asserts that the conclusions of Theorem 4.1 remain true for $\mathfrak{M}_n = \{1, 2, \dots, m_n, n\}$ (`initLastMem (m n)`). Parts (a) and (b) inherit the same scaling and limit-law discrepancies as Theorem 4.1(a)–(b), while part (c) holds verbatim (and for all $3q < p$).
   - *Counterexamples*: `Papers.arxiv_2110_13497.disproof_theorem_5_2_a` ($p = 1/2, q = 1/4, r = 1/4$) and `Papers.arxiv_2110_13497.disproof_theorem_5_2_b` ($p = 5/8, q = 1/8, r = 1/4$).
   - *Adjusted formulations*: `Papers.arxiv_2110_13497.theorem_5_2_a_repaired` and `Papers.arxiv_2110_13497.theorem_5_2_b_repaired` (with `theorem_5_2_c` covering part (c)).

---

### 2. Nonzero-Count Second-Moment Rate and Statement Typo (Section 4.2)

9. **Proposition 4.2, second-moment remainder (`115.tex:317`)**:
   - *Printed statement*: For $0 < r < 1$, $E((N_n^* m^r / n)^2) = (1 - r)^2 d_r + \mathcal{O}(m/n)$, where $d_r = 1/\Gamma(2(1 - r))$.
   - *Issue*: While $E((N_n^* m^r / n)^2) - (1 - r)^2 E((N_m^* / m^{1-r})^2) = \mathcal{O}(m/n)$ holds, the full-memory second moment itself satisfies $E((N_m^* / m^{1-r})^2) - d_r = \Theta(m^{r-1})$ (for $r = 1/2$, $E((N_m^*)^2)/m = 1 - \Gamma(m + 1/2)/(\Gamma(1/2)\Gamma(m + 1))$). Whenever $m/n = o(m^{r-1})$, the difference from $(1 - r)^2 d_r$ is not $\mathcal{O}(m/n)$.
   - *Counterexample*: `Papers.arxiv_2110_13497.disproof_proposition_4_2_second_moment_rate` ($p = q = 1/4, r = 1/2$, $m_n = \lfloor n^{1/4}\rfloor + 1$).
   - *Adjusted formulation*: `Papers.arxiv_2110_13497.proposition_4_2_second_moment` establishes the exact $\mathcal{O}(m/n)$ comparison to $(1 - r)^2 E((N_m^*/m^{1-r})^2)$, the quantitative $\mathcal{O}(m/n + m^{r-1})$ rate to $(1 - r)^2/\Gamma(2(1 - r))$, and the convergence to $(1 - r)^2/\Gamma(2(1 - r))$.

10. **Theorem 4.2, `S_n` versus `N_n^*` statement typo (`115.tex:344`)**:
    - *Printed statement*: Writes $S_n m^r / n \xrightarrow{d} Y / \Gamma(1 - r)$, whereas the surrounding subsection and proof (`115.tex:348–360`) treat the nonzero-step count $N_n^*$.
    - *Counterexample*: `Papers.arxiv_2110_13497.disproof_theorem_4_2_literal_Sn` ($p = q = 1/4, r = 1/2$, $m_n = \lfloor\sqrt{n}\rfloor + 1$): $S_n m_n^{1/2} / n \xrightarrow{d} \delta_0$, whereas $E[Y/\Gamma(1/2)] = \frac{1/2}{\Gamma(1/2)} > 0$.
    - *Adjusted formulation*: `Papers.arxiv_2110_13497.theorem_4_2` proves $N_n^* m^r / n \xrightarrow{d} Y / \Gamma(1 - r)$ for $r < 1$.

---

### 3. Proportional Memory Supercritical Mean (Section 6)

11. **Proposition 6.1(c), mean limit (`115.tex:407–408`)**:
    - *Printed statement*: For $3/4 < p < 1$ and $m/n \to \alpha \in (0, 1]$, writes
      $$E\Big(\frac{S_n m^{2(1-p)}}{n}\Big) = E\Big(\frac{S_m}{m^{2(1-p)}}\Big)\cdot\big((2p - 1) + 2\alpha(1 - p) + o(1)\big) \to 0.$$
    - *Issue*: The right-hand denominator is $m^{2p - 1}$ (not $m^{2(1 - p)}$), and since $E(S_m / m^{2p - 1}) \to E(L) = \frac{2p - 1}{\Gamma(2p)} > 0$ and $(2p - 1) + 2\alpha(1 - p) > 0$, the limit is strictly positive rather than $0$.
    - *Counterexample*: `Papers.arxiv_2110_13497.disproof_proposition_6_1_c_mean` ($p = 7/8$, $\alpha = 1/2$, $m_n = \lfloor n / 2 \rfloor + 1$).
    - *Adjusted formulation*: `Papers.arxiv_2110_13497.proposition_6_1_c` proves convergence to $\frac{2p - 1}{\Gamma(2p)}((2p - 1) + 2\alpha(1 - p)) > 0$ along with the exact variance limit.

## Source & Attribution

- **Title**: *The Elephant random walk with gradually increasing memory*
- **Author(s)**: Allan Gut, Ulrich Stadtmüller
- **Copyright**: Copyright © 2021 Allan Gut, Ulrich Stadtmüller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13497v1 (`arXiv:2110.13497v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete formalization**: Every compiled definition, proposition, theorem, and mathematical remark in `115.tex` (Sections 2–6) is formalized in `namespace Papers.arxiv_2110_13497` and exported via `Papers/arxiv_2110_13497.lean`. (Section 7 consists of summary commentary and open conjectures.)
- **Source discrepancies**: Eleven mathematical discrepancies in the preprint (Sections 4.1, 4.2, 5, and 6) are documented in [Formalization Notes](#formalization-notes). For every discrepancy, `Papers/arxiv_2110_13497/Errata.lean` proves a formal counterexample on a constructed `IsDelayedERWWithMemory` / `IsERWWithMemory` process, and the main modules prove the sharp amended theorem.

## Module Overview

All declarations live in `namespace Papers.arxiv_2110_13497`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2110_13497.lean` | Top-level export umbrella for all 15 modules. |
| `GammaAsymptotics.lean` | Rising-factorial / Gamma ratio identities, Stirling asymptotics, quantitative `O(1/m)` Gamma remainder, and weighted Cesàro lemmas. |
| `Defs.lean` | Memory profiles (`fullMem`, `initMem`, `initLastMem`), walk functionals (`partialSum`, `nonZeroCount`, `zeroCount`), `IsDelayedERWWithMemory`, `IsERWWithMemory`, and exact conditional moment formulas. |
| `Construction.lean` | Canonical construction (`exists_isDelayedERWWithMemory`, `exists_isERWWithMemory`) on genuine probability spaces and uniqueness of finite-dimensional laws on agreeing memory profiles. |
| `ClassicalMoments.lean` | Exact first and second moments and asymptotics for full-memory ordinary and delayed ERWs across all three regimes, plus exact closed forms for `E[(N_m^*)^2]`. |
| `MartingaleLimits.lean` | `L²`-bounded martingale convergence, construction of `superdiffusiveLimit` (`L`) and `nonZeroLimit` (`Y`), and their exact means and variances. |
| `LastStepCore.lean` | Exact Markov-chain `L²` remainder bounds comparing `initLastMem m` to `initMem m` for ordinary and delayed ERWs. |
| `DelayedCoupling.lean` | Independent sign-zero coupling `S_m =_d tilde_S (N_m^*)` and random-index scale-mixture characteristic-function CLT. |
| `ClassicalCLT.lean` | Full-memory undelayed ERW central limit theorems (subcritical `0 < p < 3/4` and critical `p = 3/4`) via martingale difference arrays. |
| `IncreasingMemory.lean` | **Section 3**: Proposition 3.1 (`proposition_3_1_a/b/c`), Remark 3.1 (`remark_3_1`), Theorem 3.1 (`theorem_3_1_a/b/c`), Remark 3.2 (`remark_3_2_clt`, `remark_3_2_prob_zero`). |
| `DelayedMomentsAndZeros.lean` | **Section 4.1 & 4.2**: Proposition 4.1 means and repaired/vanishing variances, Remark 4.1, Theorem 4.1(c), Proposition 4.2 (`proposition_4_2_mean`, `proposition_4_2_second_moment`), Theorem 4.2 (`theorem_4_2`). |
| `DelayedFullMemCLT.lean` | Full-memory delayed ERW scale-mixture CLTs (`tendstoInDistribution_delayed_fullMem_subcrit`, `tendstoInDistribution_delayed_fullMem_crit`) and memory-transfer lemmas. |
| `DelayedCLT.lean` | **Section 4.1 & 5 (repaired delayed CLTs)**: `theorem_4_1_a_repaired`, `theorem_4_1_b_repaired`, `remark_4_2_repaired`, `theorem_5_2_a_repaired`, `theorem_5_2_b_repaired`. |
| `LastStepMemory.lean` | **Section 5**: Theorem 5.1 (`theorem_5_1_a/b/c`), Remark 5.1 (`remark_5_1_a/b/c`), and Theorem 5.2(c) (`theorem_5_2_c`). |
| `ProportionalMemory.lean` | **Section 6**: Proposition 6.1 (`proposition_6_1_a`, `proposition_6_1_a_half`, `proposition_6_1_b`, `proposition_6_1_c`, `prop_6_1_coeff_sq`). |
| `Errata.lean` | Twelve formal counterexample theorems on constructed processes disproving every inaccurate literal claim logged in `## Formalization Notes`. |

## Paper-to-Lean Correspondence

| Paper Item (`115.tex`) | Lean Declaration(s) in `Papers.arxiv_2110_13497` | Status |
|---|---|---|
| Section 2 setup & eqs. `(2.2)`–`(2.3)` | `IsDelayedERWWithMemory`, `IsERWWithMemory`, `exists_isDelayedERWWithMemory`, `exists_isERWWithMemory` | Exact |
| Proposition 3.1(a)–(c) (`115.tex:100–120`) | `proposition_3_1_a`, `proposition_3_1_b`, `proposition_3_1_c` | Exact |
| Remark 3.1 (`115.tex:121–123`) | `remark_3_1` | Exact |
| Theorem 3.1(a)–(c) (`115.tex:126–134`) | `theorem_3_1_a`, `theorem_3_1_b`, `theorem_3_1_c` | Exact |
| Remark 3.2 (`115.tex:135–137`) | `remark_3_2_clt`, `remark_3_2_prob_zero` | Exact |
| Proposition 4.1(a)–(c) (`115.tex:227–248`) | `proposition_4_1_a/b/c_mean`, `proposition_4_1_a/b/c_var_repaired`, `disproof_proposition_4_1_a/b/c_var` | Means exact; variances disproved & repaired (`## Formalization Notes` §1) |
| Remark 4.1 (`115.tex:249–250`) | `remark_4_1_repaired`, `remark_4_1_unrepaired_zero`, `disproof_remark_4_1` | Disproved & repaired (`## Formalization Notes` §1) |
| Theorem 4.1(a)–(c) (`115.tex:252–259`) | `theorem_4_1_a_repaired`, `theorem_4_1_b_repaired`, `theorem_4_1_c`, `disproof_theorem_4_1_a/b` | (c) exact & generalized; (a)–(b) disproved & repaired (`## Formalization Notes` §1) |
| Remark 4.2 (`115.tex:260–262`) | `remark_4_2_repaired`, `disproof_remark_4_2` | Disproved & repaired (`## Formalization Notes` §1) |
| Proposition 4.2 (`115.tex:312–320`) | `proposition_4_2_mean`, `proposition_4_2_second_moment`, `disproof_proposition_4_2_second_moment_rate` | Mean exact; second-moment rate disproved & repaired (`## Formalization Notes` §2) |
| Theorem 4.2 (`115.tex:342–346`) | `theorem_4_2`, `disproof_theorem_4_2_literal_Sn` | Statement `S_n → N_n^*` typo disproved & repaired (`## Formalization Notes` §2) |
| Theorem 5.1 (`115.tex:373–374`) | `theorem_5_1_a`, `theorem_5_1_b`, `theorem_5_1_c` | Exact |
| Remark 5.1 (`115.tex:376`) | `remark_5_1_a`, `remark_5_1_b`, `remark_5_1_c` | Exact |
| Theorem 5.2 (`115.tex:384–385`) | `theorem_5_2_a_repaired`, `theorem_5_2_b_repaired`, `theorem_5_2_c`, `disproof_theorem_5_2_a/b` | (c) exact & generalized; (a)–(b) disproved & repaired (`## Formalization Notes` §1) |
| Proposition 6.1(a)–(c) (`115.tex:391–413`) | `proposition_6_1_a`, `proposition_6_1_a_half`, `proposition_6_1_b`, `proposition_6_1_c`, `disproof_proposition_6_1_c_mean` | (a)–(b) & (c) variance exact; (c) mean disproved & repaired (`## Formalization Notes` §3) |
