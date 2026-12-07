# Zeros of Quasi-Orthogonal $q$-Laguerre Polynomials (`arxiv-2108.07517`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pinaki Prasad Kar and Priyabrat Gochhayat,
*Zeros of quasi-orthogonal $q$-Laguerre polynomials* (`arXiv:2108.07517`,
DOI `10.1016/j.jmaa.2021.125605`, *Journal of Mathematical Analysis and Applications*, 2022).

## Scope

Every compiled definition, lemma, theorem, remark, example, and tabulated parameter check in
`main.tex` is formalized inside `namespace Papers.arxiv_2108_07517`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms or `sorry`s. All results are stated on canonical `Mathlib` and `PaperLib`
carriers (`Polynomial ℝ`, `QCalculus.qLaguerre`, `QCalculus.qLaguerreWeight`,
`QCalculus.qPochhammer`, `QCalculus.qPochhammerInf`, `QCalculus.basicHypergeom11`,
`Polynomial.genLaguerre`, and `HasInterlacingRoots`).

## Scope Notes

In Theorem 5 (``), both literal branches are proved (`monicQLaguerre_s3t2`), together with the structural fact (`exists_mem_Ioo_paramC_of_lt`) that under $z_{2, n} < c_n$ the parameter $c_n$ necessarily lies in some open interval $(x_{j, n}, x_{j + 1, n})$, yielding the interlacing conclusion directly (`monicQLaguerre_s3t2_interlace`).

## Module Map

| Module | Contents | Paper Reference |
|---|---|---|
| `Papers/arxiv_2108_07517.lean` | Umbrella re-exporting all 11 modules | All sections |
| `Papers/arxiv_2108_07517/Defs.lean` | `StrictInterlaces`, `StrictInterlacesOn`, `StieltjesInterlaces`, `IsQuasiOrthogonalPolyOn`, `IsQuasiOrthogonalSeqOn`, general root-counting bounds | Section 1, Definition 1 (``), `\eqref{s1e1}` |
| `Papers/arxiv_2108_07517/Polynomials.lean` | `monicQLaguerre`, recurrence `\eqref{s1e3}`, equivalence with `QCalculus.qLaguerre` and `_1φ_1`, and all mixed $q$-contiguous relations | Section 1–4, `\eqref{s1e3}`, `\eqref{s1e4}`, `\eqref{s2t3e1}`, `\eqref{s3t1e1}`, `\eqref{s3t3e1}`, `\eqref{s3t4e1}`, `\eqref{s4e1}`, `\eqref{s4e2}` |
| `Papers/arxiv_2108_07517/QuasiOrthogonality.lean` | Positivity and integrability of `QCalculus.qLaguerreWeight`, orthogonality for $\alpha > -1$, order-$k$ quasi-orthogonality for $\delta \in (-k - 1, -k)$, and $\ge n - k$ positive zeros | Section 1 (`main.tex:102, 114-119`), Section 2 (`main.tex:240-242`) |
| `Papers/arxiv_2108_07517/Zeros.lean` | Ascending zero enumeration `monicQLaguerreZero`, orthogonal-regime real-rootedness and interlacing, Lemma 1 (``), Remark 1 (``) | Section 1, Lemma 1 (`\eqref{s1e5}`), Remark 1 (`\eqref{s1e6}`), `\eqref{s3t1e3}` |
| `Papers/arxiv_2108_07517/Interlacing.lean` | Theorem 1 (``): full zero ordering of $\tilde{L}_n^{(\delta)}$ and $\tilde{L}_{n+1}^{(\delta)}$, interlacing on $(0, \infty)$, interlacing with $z \tilde{L}_n^{(\delta)}$, non-interlacing on $\mathbb{R}$, and adjacent-degree shift-1 interlacing | Section 2, Theorem 1 (``), `main.tex:235-237` |
| `Papers/arxiv_2108_07517/InterlacingShiftOne.lean` | Theorem 2 (``, interlacing with $z(z - a_n)\tilde{L}_{n-2}^{(\delta)}$ and failure of Stieltjes interlacing) and Theorem 3 (``, interlacing with $(z - b_n)\tilde{L}_{n-2}^{(\delta+1)}$ on $(0, \infty)$) | Section 2, Theorems 2–3 (``, ``) |
| `Papers/arxiv_2108_07517/InterlacingShiftTwo.lean` | Theorem 4 (``, iff criterion $z_{2, n} > c_n$) and Theorem 5 (``, complementary $z_{2, n} < c_n$ interlacing) | Section 2, Theorems 4–5 (``, ``) |
| `Papers/arxiv_2108_07517/InterlacingShiftTwoLower.lean` | Theorem 6 (``), Remark 2 (`` counterexample, disproof, and corrected coprimality), and Theorem 7 (``) | Section 2, Theorem 6, Remark 2, Theorem 7 |
| `Papers/arxiv_2108_07517/CommonZeros.lean` | Theorem 8 (``, common zero $a_n$ and interlacing of non-common zeros) and Theorem 9 (``, common zero $c_n$ and interlacing of non-common zeros) | Section 3, Theorems 8–9 (``, ``) |
| `Papers/arxiv_2108_07517/CommonZeroExamples.lean` | Fixed-point interval evaluator `Ivl` with Taylor bounds for `Real.log`/`Real.exp`, non-vacuity witnesses for Theorems 8–9, and Examples 1–2 (``, ``) | Section 3, Examples 1–2 (`main.tex:575-587`) |
| `Papers/arxiv_2108_07517/Bounds.lean` | Parity-aware $z \to -\infty$ asymptotics (disproving `\eqref{s4t1e3}`), Theorem 10 (``), Remark 3 (`` $q \to 1^-$ recovery of Driver–Muldoon bounds and `Polynomial.genLaguerre`), and Table 1 | Section 4, Theorem 10, Remark 3, Table 1 (`main.tex:589-697`) |

## Main Results Correspondence

- **Definition 1** (``, `main.tex:63-74`): `IsQuasiOrthogonalPolyOn`, `IsQuasiOrthogonalSeqOn`, `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn`.
- **Lemma 1** (``, `main.tex:127-133`): `monicQLaguerre_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e5`.
- **Remark 1** (``, `main.tex:134-139`): `monicQLaguerre_succ_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e6`.
- **Theorem 1** (``, `main.tex:153-189`): `monicQLaguerreZero_s2t1`, `monicQLaguerre_strictInterlacesOn_Ioi_succ`, `X_mul_monicQLaguerre_strictInterlaces_succ`, `not_strictInterlaces_monicQLaguerre_succ`.
- **Theorem 2** (``, `main.tex:194-232`): `monicQLaguerre_s2t2`, `monicQLaguerre_s2t2_Ioi`, `not_stieltjesInterlaces_monicQLaguerre_sub_two`.
- **Theorem 3** (``, `main.tex:243-296`): `monicQLaguerre_s2t3`.
- **Theorem 4** (``, `main.tex:304-353`): `monicQLaguerre_s3t1`.
- **Theorem 5** (``, `main.tex:356-402`): `monicQLaguerre_s3t2`, `monicQLaguerre_s3t2_interlace`, `exists_mem_Ioo_paramC_of_lt`.
- **Theorem 6** (``, `main.tex:406-435`): `monicQLaguerre_s3t3`, `monicQLaguerreZero_s3t3`.
- **Remark 2** (``, `main.tex:436-440`): `not_forall_not_isCoprime_s2r1`, `isCoprime_monicQLaguerre_two_one_shift_two_witness`, `isCoprime_monicQLaguerre_sub_one_shift_two`.
- **Theorem 7** (``, `main.tex:443-500`): `monicQLaguerre_s3t4`, `monicQLaguerre_s3t4_Ioi`, `monicQLaguerreZero_s3t4`.
- **Theorem 8** (``, `main.tex:506-536`): `monicQLaguerre_nst1`, `monicQLaguerre_nst1_witness`.
- **Theorem 9** (``, `main.tex:538-573`): `monicQLaguerre_nst2`, `monicQLaguerre_nst2_witness`.
- **Examples 1–2** (``, ``, `main.tex:575-587`): `monicQLaguerre_ex1_approx_neg`, `monicQLaguerre_ex1`, `monicQLaguerre_ex2`.
- **Theorem 10** (``, `main.tex:611-657`): `monicQLaguerre_s4t1`, `not_tendsto_eval_monicQLaguerre_atBot_atTop_odd`, `not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime`, `tendsto_eval_monicQLaguerre_atBot_of_even`, `tendsto_eval_monicQLaguerre_atBot_of_odd`.
- **Remark 3 & Table 1** (``, ``, `main.tex:658-697`): `monicQLaguerre_s4r1_rescaled`, `tendsto_neg_paramC_div_one_sub`, `tendsto_boundB_div_one_sub`, `tendsto_boundA_div_one_sub`, `driverMuldoon_bounds_lt`, `tendsto_eval_monicQLaguerre_div_one_sub_pow`, `exists_root_genLaguerre_mem_Icc_driverMuldoon`, `monicQLaguerre_s4t1_table1`, `monicQLaguerre_table1`.

## Source & Attribution

- **Title**: *Zeros of quasi-orthogonal q-Laguerre polynomials*
- **Author(s)**: Pinaki Prasad Kar, Priyabrat Gochhayat
- **Copyright**: Copyright © 2022 Pinaki Prasad Kar, Priyabrat Gochhayat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07517 (`arXiv:2108.07517v1`); DOI: https://doi.org/10.1016/j.jmaa.2021.125605; *Journal of Mathematical Analysis and Applications* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Pinaki Prasad Kar and Priyabrat Gochhayat, *Zeros of quasi-orthogonal $q$-Laguerre
polynomials*, `arXiv:2108.07517` (`main.tex`).

All items below are minor/local discrepancies whose downstream theorems remain completely valid and
are proved in full under standard Lean axioms.

### 1. Remark 2 (``, `main.tex:436-440`) — inverted coprimality polarity

- **Compiled statement**: Remark 2 (`main.tex:436-440`) asserts that because
  $\tilde{L}_{n}^{(\delta)}(z; q)$ and $\tilde{L}_{n}^{(\delta + 1)}(z; q)$ are coprime,
  $\tilde{L}_{n}^{(\delta)}(z; q)$ and $\tilde{L}_{n - 1}^{(\delta + 2)}(z; q)$ *"cannot be
  co-prime. Otherwise, any common zero of these polynomials is also a zero of
  $\tilde{L}_{n}^{(\delta + 1)}(z; q)$."*
- **Discrepancy**: The conclusion is inverted. By the mixed $q$-contiguous relation
  `\eqref{s3t3e1}` (`main.tex:414-415`) and the fact that $0$ is never a zero of
  $\tilde{L}_{n}^{(\delta)}(z; q)$, any common zero of $\tilde{L}_{n}^{(\delta)}(z; q)$ and
  $\tilde{L}_{n - 1}^{(\delta + 2)}(z; q)$ would also be a zero of
  $\tilde{L}_{n}^{(\delta + 1)}(z; q)$, contradicting their coprimality from `\eqref{s1e5}`.
  Therefore $\tilde{L}_{n}^{(\delta)}(z; q)$ and $\tilde{L}_{n - 1}^{(\delta + 2)}(z; q)$ are
  **always coprime** (never share a common zero) for every $n \ge 1$, $\delta \in (-2, -1)$, and
  $0 < q < 1$.
- **Formalized counterexample, disproof, and repair**
  (`Papers/arxiv_2108_07517/InterlacingShiftTwoLower.lean`):
  - Standing-hypothesis and coprimality witness at $n = 2$, $\delta = -3/2$, $q = 1/2$:
    `Papers.arxiv_2108_07517.isCoprime_monicQLaguerre_two_one_shift_two_witness`.
  - Disproof of the literal claim: `Papers.arxiv_2108_07517.not_forall_not_isCoprime_s2r1`.
  - Sharp corrected theorem (all $n \ge 1$, $\delta \in (-2, -1)$, $0 < q < 1$):
    `Papers.arxiv_2108_07517.isCoprime_monicQLaguerre_sub_one_shift_two`.

### 2. Proof of Theorem 10, display `\eqref{s4t1e3}` (`main.tex:627-630`) — $z \to -\infty$ limit parity

- **Compiled statement**: Inside the proof of Theorem 10 (``), display
  `\eqref{s4t1e3}` (`main.tex:627-630`) claims that for all $n$ and $\delta$,
  $\lim_{z \to -\infty} \tilde{L}_{n}^{(\delta)}(z; q) = \infty$.
- **Discrepancy**: Since $\tilde{L}_{n}^{(\delta)}(z; q)$ is monic of degree $n$, its limit as
  $z \to -\infty$ is $+\infty$ when $n > 0$ is even, $-\infty$ when $n$ is odd, and $1$ when
  $n = 0$.
- **Formalized disproofs and sharp repair** (`Papers/arxiv_2108_07517/Bounds.lean`):
  - Disproofs (unrestricted at $n = 1$, and within the standing regime $n \ge 2$,
    $\delta \in (-2, -1)$, $0 < q < 1$ at $n = 3$, $\delta = -3/2$, $q = 1/2$):
    `Papers.arxiv_2108_07517.not_tendsto_eval_monicQLaguerre_atBot_atTop_odd` and
    `Papers.arxiv_2108_07517.not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime`.
  - Parity-sensitive asymptotics:
    `Papers.arxiv_2108_07517.tendsto_eval_monicQLaguerre_atBot_of_even` and
    `Papers.arxiv_2108_07517.tendsto_eval_monicQLaguerre_atBot_of_odd`.
  - Downstream impact: Theorem 10 (`Papers.arxiv_2108_07517.monicQLaguerre_s4t1`) remains
    completely valid for every $n \ge 2$, since $\tilde{L}_{n - 2}^{(\delta + 4)}(z_{1, n}; q)$,
    $\tilde{L}_{n - 2}^{(\delta + 3)}(z_{1, n}; q)$, and $\tilde{L}_{n - 1}^{(\delta)}(z_{1, n}; q)$
    all share the sign $(-1)^{n - 2}$, which cancels on both sides of `\eqref{s4t1e2a}` and
    `\eqref{s4t1e4a}`.

### 3. Rounded decimal parameters in Examples 1 and 2 (``, ``, `main.tex:575-587`)

- **Compiled statement**: Example 1 (`main.tex:575-581`) states that for $q = 0.997$, $n = 26$,
  and $\delta = -1.121695$, $a_{26} = 0.167473$ is a common zero of $\tilde{L}_{24}^{(\delta)}$
  and $\tilde{L}_{26}^{(\delta)}$; Example 2 (`main.tex:582-587`) states that for $q = 0.94$,
  $n = 26$, and $\delta = -1.92598$, $c_{26} = 0.278236$ is a common zero of
  $\tilde{L}_{26}^{(\delta)}$ and $\tilde{L}_{26}^{(\delta + 2)}$.
- **Discrepancy**: The printed 5–6 decimal digits are *Mathematica* rounded approximations rather
  than exact roots. In Example 1, exact evaluation at the rounded rational $\delta = -1.121695$ is
  strictly negative rather than zero.
- **Formalized disproof and certified existence**
  (`Papers/arxiv_2108_07517/CommonZeroExamples.lean`):
  - Strict negativity at the rounded parameter of Example 1:
    `Papers.arxiv_2108_07517.monicQLaguerre_ex1_approx_neg`.
  - Certified exact common-zero parameter $\delta \in (-1.12175, -1.121695)$ with
    $|a_{26} - 0.167473| < 10^{-5}$ satisfying all conclusions of Theorem 8:
    `Papers.arxiv_2108_07517.monicQLaguerre_ex1`.
  - Certified exact common-zero parameter $\delta \in (-1.92599, -1.92598)$ with
    $|c_{26} - 0.278236| < 10^{-5}$ satisfying all conclusions of Theorem 9:
    `Papers.arxiv_2108_07517.monicQLaguerre_ex2`.
