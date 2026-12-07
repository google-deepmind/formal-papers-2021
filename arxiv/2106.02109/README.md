# Factorials and powers, a minimality result, revisited (`arXiv:2106.02109`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of David E. Radford's *Factorials and powers, a minimality result,
revisited*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`main.tex` of David E. Radford, *Factorials and powers, a
minimality result, revisited* (`arXiv:2106.02109`), together with machine-checked counterexamples
and amended theorems proved under standard Lean axioms in `Papers.arxiv_2106_02109`.

### Note

#### 1. Definition of $\mathcal{R}(x)$ (Section 1, `main.tex:90`)

- **Source text**: Line 90 defines ${\mathcal L}(x) = L(x)P(2x)$ and ${\mathcal R}(x) = L(x)P(2x)$.
- **Note**: The second formula repeats $L(x)$ instead of $R(x)$, whereas equations `(5)`
  (``), `(7)` (``), `(8)` (``), and Lemma 1 all use
  ${\mathcal R}(x) = R(x)P(2x)$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.radfordL_mul_radfordP_ne_radfordR`
  (`BasicSeq.lean`) proves `radfordL 1 * radfordP 2 ≠ radfordR 1 * radfordP 2`.
- **Amended formalization**: `Papers.arxiv_2106_02109.calR` defines
  $\mathcal{R}(x) = R(x)P(2x)$, under which all downstream inequalities hold.

#### 2. Lower domain bound for $a_p(x) > 0$ in Lemma 1(a) (Section 1, ``, `main.tex:110–112, 120`)

- **Source text**: Under the hypothesis $x > 0$, Lemma 1(a) asserts
  $a_{\mathcal R}(x) > a_{\mathcal L}(x) > a_p(x) > 0$, with the proof on line 120 citing
  $p(x) = P(2x) > 1$.
- **Note**: While $a_{\mathcal R}(x) > a_{\mathcal L}(x) > a_p(x)$ holds for every $x > 0$
  (`aOf_radfordP2_lt_aOf_calL`, `aOf_calL_lt_aOf_calR`), the inequality $p(x) = (2x)^{1/(2x)} > 1$
  and hence $a_p(x) > 0$ hold on $(0, \infty)$ if and only if $x > 1/2$
  (`aOf_radfordP2_pos_iff`). For $0 < x \le 1/2$, one has $a_p(x) \le 0$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.aOf_radfordP2_one_fourth` and
  `Papers.arxiv_2106_02109.not_pos_aOf_radfordP2_one_fourth` (`BasicSeq.lean`) prove that at
  $x = 1/4 > 0$, $a_p(1/4) = -3/16 < 0$.
- **Amended formalization**: `Papers.arxiv_2106_02109.lemma_sigma_x_estimates_a` establishes the
  full chain $0 < a_p(x) < a_{\mathcal L}(x) < a_{\mathcal R}(x)$ on the sharp domain $x > 1/2$,
  while `aOf_radfordP2_lt_aOf_calL` and `aOf_calL_lt_aOf_calR` retain $x > 0$.

#### 3. Increment bound `(\ref{EqFFFF})` for $a_{\mathcal L}(n_{i+1}) - a_{\mathcal L}(n_i)$ (Section 1, `main.tex:128–133`)

- **Source text**: From $a_{\mathcal L}(n_i) + 1 < c < a_{\mathcal R}(n_i) + 2$ and
  $a_{\mathcal L}(n_{i+1}) < c < a_{\mathcal R}(n_{i+1}) + 1$ (line 128), lines 130–133 deduce
  $|a_{\mathcal L}(n_{i+1}) - (a_{\mathcal L}(n_i) + 1)| < d(i)$, equivalently
  $1 - d(i) < a_{\mathcal L}(n_{i+1}) - a_{\mathcal L}(n_i) < 1 + d(i)$, where
  $d(i) = \max\{\delta(n_{i+1}), \delta(n_i)\}$ and $\delta(x) = a_{\mathcal R}(x) - a_{\mathcal L}(x)$.
- **Note**: The two enclosing intervals on line 128 have lengths $\delta(n_i) + 1$ and
  $\delta(n_{i+1}) + 1$ rather than $\delta(n_i)$ and $\delta(n_{i+1})$, yielding directly only
  $|a_{\mathcal L}(n_{i+1}) - (a_{\mathcal L}(n_i) + 1)| < d(i) + 1$
  (`abs_aOf_calL_jumpPos_sub_lt_jumpD_add_one`). Moreover, the stated bound with $d(i)$ does not
  hold for $i = 1$ ($n_1 = 3$, $n_2 = 54$), where $a_{\mathcal L}(54) - a_{\mathcal L}(3) > 1.03$
  whereas $1 + d(1) < 1.01$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.one_add_jumpD_one_lt_aOf_calL_sub` and
  `Papers.arxiv_2106_02109.not_abs_aOf_calL_jumpPos_sub_lt_jumpD_one` (`JumpSequence.lean`) prove
  $1 + d(1) < a_{\mathcal L}(n_2) - a_{\mathcal L}(n_1)$ and
  $\neg (|a_{\mathcal L}(n_2) - (a_{\mathcal L}(n_1) + 1)| < d(1))$.
- **Amended formalization**: Using the unit-step bound $S_{n_i} - 1 < 1 / (2 n_i)$ across each
  jump transition $\sigma_{n_i} = i + 1 \to \sigma_{n_i + 1} = i + 2$,
  `Papers.arxiv_2106_02109.aOf_calL_jumpPos_sub_bounds` and
  `Papers.arxiv_2106_02109.abs_aOf_calL_jumpPos_sub_lt` prove the valid vanishing bound
  $|a_{\mathcal L}(n_{i+1}) - (a_{\mathcal L}(n_i) + 1)| < d(i) + 1 / (2 n_i)$ for every $i \ge 1$,
  from which the claimed limits `tendsto_aOf_calL_jumpPos_sub_atTop` (``) and
  `tendsto_aOf_calL_jumpPos_div_atTop` (``) follow unconditionally.

#### 4. Numerical lower bound on $1 - \alpha$ and $D(x) + 1$ (Section 1, `main.tex:207`)

- **Source text**: Line 207 states: "as $0.57236 < 1 - \alpha < 0.57237$, it follows that
  $1.57236 < D(x) + 1 < 2$ for all $x \geq 3.92466$."
- **Note**: Here $\alpha = (\log \pi) / 2 \approx 0.5723649$ itself satisfies
  $0.57236 < \alpha < 0.57237$ (`radfordAlpha_bounds`), whereas
  $1 - \alpha \approx 0.4276351$ satisfies $0.42763 < 1 - \alpha < 0.42764$
  (`one_sub_radfordAlpha_bounds`). Since $\lim_{x \to \infty} (D(x) + 1) = 2 - \alpha < 1.42764$,
  the lower bound $1.57236 < D(x) + 1$ fails for large $x \ge 3.92466$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.radfordD_100_add_one_lt` and
  `Papers.arxiv_2106_02109.not_forall_radfordD_add_one_gt_157236` (`LogEnvelopes.lean`) prove
  $D(100) + 1 < 1.57236$ at $x = 100 \ge 3.92466$.
- **Amended formalization**: `Papers.arxiv_2106_02109.two_sub_radfordAlpha_lt_radfordD_add_one`,
  `Papers.arxiv_2106_02109.radfordD_add_one_gt_142763`, and
  `Papers.arxiv_2106_02109.radfordD_add_one_lt_two` establish
  $1.42763 < 2 - \alpha < D(x) + 1 < 2$ for all $x \ge 3.92466$.

#### 5. Numerical comparison $2.6784 > e^r / 2$ for $r = 1.67845$ (Section 1, `main.tex:245`)

- **Source text**: Line 245 brackets the critical point $y_0 \ge 0$ of $GN$ as
  $1.67834 < y_0 < 1.67845 = r$, writes $QN(r) > 0$, and states "Note that $2.6784 > e^r / 2$."
- **Note**: The unique positive root of $GN'(y) = e^y - 2y - 2$ satisfies
  $1.67834 < y_0 < 1.67835$ (`existsUnique_radfordGN_critical_point`), for which
  $e^{1.67835} / 2 < 2.6784$ (`exp_167835_div_two_lt`). With the printed value $r = 1.67845$
  (likely a digit slip for $1.67835$), however, $e^{1.67845} / 2 \approx 2.67861 > 2.6784$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.lt_exp_167845_div_two` and
  `Papers.arxiv_2106_02109.not_exp_167845_div_two_lt_26784` (`GrowthFunctions.lean`) prove
  $2.6784 < e^{1.67845} / 2$.
- **Amended formalization**: `Papers.arxiv_2106_02109.radfordGN_pos` proves $GN(y) > 0$ on all
  of $[0, \infty)$, so `Papers.arxiv_2106_02109.strictMonoOn_radfordF` yields strict monotonicity
  of $F$ on $[1/2, \infty)$, and in particular on $[e^{1.67845}/2, \infty)$, $[2.6784, \infty)$,
  and $[2.7684, \infty)$ (`strictMonoOn_radfordF_Ici_exp_167845_div_two`,
  `strictMonoOn_radfordF_Ici_26784`, `strictMonoOn_radfordF_Ici_27684`).

#### 6. Derivative formula for $H(y)$ (Section 1, `main.tex:257`)

- **Source text**: For $H(y) = \alpha (1 + y / e^y) + y / 2$ with $\alpha = (\log \pi) / 2$,
  line 257 writes $H'(y) = \frac{1}{2}\left(\frac{e^y - y + 1}{e^y}\right)$.
- **Note**: Differentiating $H(y)$ yields
  $H'(y) = \frac{1}{2}\left(\frac{e^y + (\log \pi)(1 - y)}{e^y}\right)$; the printed formula omits
  the factor $\log \pi$ multiplying $1 - y$, and disagrees with $H'(y)$ for every $y \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2106_02109.deriv_radfordH_ne_of_ne_one` and
  `Papers.arxiv_2106_02109.deriv_radfordH_zero_ne` (`GrowthFunctions.lean`) prove
  `deriv radfordH y ≠ 1 / 2 * ((Real.exp y - y + 1) / Real.exp y)` for all $y \ne 1$, and
  specifically at $y = 0$.
- **Amended formalization**: `Papers.arxiv_2106_02109.hasDerivAt_radfordH` proves the exact
  derivative formula and `Papers.arxiv_2106_02109.deriv_radfordH_pos_of_nonneg` shows it is
  strictly positive on $[0, \infty)$, confirming strict monotonicity of $H$ on $[0, \infty)$
  (`strictMonoOn_radfordH`).

### Minor Typographical Notes

In addition to the mathematical discrepancies above, the compiled LaTeX source contains a few
harmless notational slips that are silently normalized in the formalization: line 124 writes
$\sigma_1 = \cdots = \sigma_1$ for $\sigma_1 = \cdots = \sigma_{n_1}$; line 171 writes
"$\ln(2x)QR(x)$ and $\ln(2x)QR(x)$" for $\ln(2x)QR(x)$ and $\ln(2x)QL(x)$; line 213 repeats
$\sigma_{n_{i+1} + 1} = \sigma_{n_{i+1} + 1}$; line 245 writes $QN(r)$ for $GN(r)$; line 304
writes $[2.7684, \infty)$ where line 245 had $2.6784$; line 306 ends with a trailing
"Observe that"; and line 329 writes $\lim_{n \to \infty} n_{i+1} / n_i$ with index $n$ instead of
$i$.

## Source & Attribution

- **Title**: *Factorials and powers, a minimality result, revisited*
- **Author(s)**: David E. Radford
- **Copyright**: Copyright © 2021 David E. Radford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02109 (`arXiv:2106.02109v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Highlights

All compiled definitions, intermediate estimates, lemmas, propositions, corollaries, explicit
numerical evaluations, and remarks in `main.tex` are formalized
inside `namespace Papers.arxiv_2106_02109` and re-exported by `Papers/arxiv_2106_02109.lean`
under standard Lean axioms:

- **Self-contained prerequisites**: In addition to the new arguments of `arXiv:2106.02109`, the
  cited external results from Robbins (1955) and Radford's companion preprints (`[RadFact]` and
  `[RadGamma]`) used in the paper — including $1 < S_n < 1 + \frac{1}{2n}$ for all $n \ge 1$,
  $\lim_{n \to \infty} (S_n - 1)n = 1/2$, unit-step monotonicity of $\sigma_n$, and the
  three-value minimality formula $n_a = n - \sigma_n + r$ ($r \in \{1, 2, 3\}$) — are proved
  unconditionally from first principles and Mathlib/PaperLib Stirling–Robbins bounds.
- **Unconditional resolution of Conjecture 1**: Using sharp Robbins envelope inversion
  ($e^{2(i+1)} / (2\pi) - (i+1)^2 - 2 < n_i < e^{2(i+1)} / (2\pi) - (i+1)^2$ for all $i \ge 3$),
  `Papers.arxiv_2106_02109.jumpRatio_strictAnti_and_tendsto` proves Radford's Conjecture 1
  unconditionally: the quotient sequence $(n_{i+1} / n_i)_{i \ge 1}$ is strictly decreasing and
  converges to $e^2$.
- **Formalization notes**: Six statement discrepancies in `arXiv:2106.02109` (with machine-checked
  counterexamples and amended theorems) are documented in
  `## Formalization Notes`.

## Module Structure

| Module | Contents | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_02109.lean` | Umbrella module re-exporting all six leaf modules | Whole paper |
| `Papers/arxiv_2106_02109/BasicSeq.lean` | $L, R, P, T, a_F$; $T_n, S_n, a(n)$; Robbins bounds; $\sigma_n$ monotonicity and sandwich bounds; Lemma 1 | Section 0 (line 49), Section 1 (lines 57–122, 314; `EqA`–`EqDD`, `EqEEE`–`EqDDD`, `LemmaSigmaXEstimates`) |
| `Papers/arxiv_2106_02109/LogEnvelopes.lean` | $\alpha, QL, QR, D$; Proposition 1; Corollary 1 ($D(x) < 1$ on $[3.92466, \infty)$ and two-value narrowing of $\sigma_n$ for $n \ge 4$); interval-length bounds; divergence of $\sigma_n$ | Section 1 (lines 143–209; `EqFFYF`, `EqFFYZ`, `EqGG`, `EqHH`, `PropDXResults`, `CorollaryDXResults`) |
| `Papers/arxiv_2106_02109/GrowthFunctions.lean` | $F, G, GN, H, B, C, B_0, C_0$; derivatives, monotonicity, asymptotic differences, and $a = \log 3$ threshold bounds at $y = 6.06521$ and $x = 215.30655$ | Section 1 (lines 228–300; `EqZP`, `EqZQ`, `EqZW`, `EqZXZX`, `EqZXZXX`, `EqZXZXXX`, `EqZXZXXXZ`) |
| `Papers/arxiv_2106_02109/ExplicitValues.lean` | Exact plateau evaluations $\sigma_1, \dots, \sigma_{191352}$ and $\sigma_{10^{12}} = 15$; global strict monotonicity of $a_{\mathcal L}, a_{\mathcal R}$ on $[1, \infty)$; Robbins inversion bounds for $m \ge 4$ | Section 0 (line 51), Section 1 (lines 306, 320–330) |
| `Papers/arxiv_2106_02109/Minimality.lean` | Existence of $a^n < n!$ and $a^\ell \le \ell!$ for $a > 1$; minimal exponent $n_a$; unique $n \ge 2$ with $n/e < a \le (n+1)/e$; $n_a = n - \sigma_n + r$ ($r \in \{1, 2, 3\}$) and sharpness witnesses for $r = 1, 2, 3$ | Abstract (line 40), Section 0 (line 49) |
| `Papers/arxiv_2106_02109/JumpSequence.lean` | Jump positions $n_i$, jump lengths $n(i)$, gap sequence $d(i)$, $a_{\mathcal L}(n_i)$ asymptotics, $n_1, \dots, n_6$ and ratio brackets, Corollary 2 ($3 n_i \le n_{i+1}$), forward-difference bound $e^{2 - 1/n_i} < n_{i+1}/n_i$, and unconditional proof of Conjecture 1 | Section 1 (lines 124–142, 211–227, 300–330; `EqFFFF`, `EqF1FF`, `EqFXFF`, `EqZ`, `EqZZ`, `EqZXZXXXWS`, `CorollaryNI`, `EqSIG`, Conjecture 1) |

## Verification

Build and check all modules under Lean 4:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2106_02109'
lake exe axioms --module 'Papers.arxiv_2106_02109'
```
