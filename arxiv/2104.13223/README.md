# An Elementary Proof of Ramanujan's Identity for Odd Zeta Values

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarth Chavan's article *An elementary proof of Ramanujan's identity for odd zeta values* (`arXiv:2104.13223v4`, `2021-04-26`). All declarations live in `namespace Papers.arxiv_2104_13223`.

## Formalization Notes

Three minor statement or intermediate-display discrepancies in `arXiv:2104.13223v4` (`2021-04-26`)—the imaginary-integer poles $i(\mathbb{Z} \setminus \{0\})$ omitted from the domain of Proposition 2.2 (``), a cancelling missing factor of $2$ on the boundary term $-B_{4m}/(4m)!$ in intermediate displays `` and `` of Section 3, and a squared coefficient $\alpha^2 m^2$ in place of $\alpha m^2$ in the unnumbered index-swap display preceding `` in Section 4—are documented with formal counterexamples and amended statements in `## Formalization Notes`. None of these affect Proposition 1.2 (``) or Theorem 1.1 (``), both of which hold verbatim as stated.

All citations below refer to compiled `main.tex` corresponding to **Sarth Chavan, *An elementary proof of Ramanujan's identity for odd zeta values*, `arXiv:2104.13223v1` (`2021-04-26`)**. Later revisions of `arXiv:2104.13223`, if any, may adjust equation numbering or address these typographical details. Neither of the main results—Theorem 1.1 (``, Eq. ``) and Proposition 1.2 (``, Eq. ``)—is affected; both hold verbatim as stated in the paper.

---

### 1. Domain of the Complex Mittag-Leffler Expansion for $\coth(\pi x)$

- **Compiled source location (`arXiv:2104.13223v4`, `2021-04-26`)**: Section 2, Proposition 2.2 (``, Eq. ``), `main.tex`, lines 248–255.
- **Note**: Proposition 2.2 states that for $x \in \mathbb{C} \setminus \{0\}$,
  $$\coth(\pi x) = \frac{1}{\pi x} + \frac{2x}{\pi}\sum_{k=1}^\infty \frac{1}{x^2 + k^2}.$$
  At every nonzero imaginary integer $x = n i$ ($n \in \mathbb{Z} \setminus \{0\}$), however, $\sinh(\pi n i) = i \sin(\pi n) = 0$ while $\cosh(\pi n i) = \cos(\pi n) = (-1)^n \ne 0$, so $\coth(\pi x)$ has a simple pole and the $k = \lvert n \rvert$ summand has vanishing denominator $x^2 + k^2 = -n^2 + n^2 = 0$ (matching Gradshteyn–Ryzhik 1.421.4, which excludes $\pi x \in i\pi\mathbb{Z}$, i.e., $x \in i\mathbb{Z}$).
- **Lean counterexamples (`Papers/arxiv_2104_13223/Preliminaries.lean`)**:
  - `Papers.arxiv_2104_13223.coth_pi_mul_pole_at_I` verifies at $x = i \in \mathbb{C} \setminus \{0\}$ that $i \ne 0$, $\sinh(\pi i) = 0$, $\cosh(\pi i) = -1$, $i^2 + 1^2 = 0$, and $\lVert \coth(\pi z) \rVert \to +\infty$ along the punctured neighborhood filter $z \to i$ in $\mathbb{C} \setminus \{i\}$.
  - `Papers.arxiv_2104_13223.coth_pi_mul_ne_mittagLeffler_at_I` shows that even under totalized division by zero, the two sides evaluate to distinct complex numbers at $x = i$ ($0$ vs. $\frac{i}{2\pi} \ne 0$).
- **Sharp amended statements (`Papers/arxiv_2104_13223/Preliminaries.lean`)**:
  - `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_complex` and `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_complex` prove Eq. `` on its exact meromorphic domain $x \in \mathbb{C} \setminus i\mathbb{Z}$ (`∀ n : ℤ, x ≠ (n : ℂ) * Complex.I`).
  - `Papers.arxiv_2104_13223.hasSum_coth_pi_mul_mittagLeffler_real` and `Papers.arxiv_2104_13223.coth_pi_mul_eq_one_div_add_tsum_real` prove Eq. `` for all $x \in \mathbb{R} \setminus \{0\}$, which covers all specializations used in Sections 3 and 4 ($x = n \in \mathbb{Z}_{\ge 1}$ and $x = \alpha k / \pi \in \mathbb{R}_{> 0}$).

---

### 2. Boundary Term Factor of $2$ in Intermediate Section 3 Displays `` and ``

- **Compiled source location (`arXiv:2104.13223v4`, `2021-04-26`)**: Section 3, Eq. (3.4) (``, lines 304–306) and Eq. (3.5) (``, line 308), `main.tex`.
- **Note**: Both intermediate displays write $-\frac{B_{4m}}{(4m)!}$ for the boundary term where the true coefficient is $-\frac{2 B_{4m}}{(4m)!}$:
  - In Eq. ``, Euler's formula gives $\zeta(4m) = (2\pi)^{4m}\frac{(-1)^{2m-1} B_{4m}}{2(4m)!} = 2^{4m-1}\pi^{4m}\bigl(-\frac{B_{4m}}{(4m)!}\bigr) = 2^{4m-2}\pi^{4m}\bigl(-\frac{2 B_{4m}}{(4m)!}\bigr)$.
  - In Eq. ``, splitting $\sum_{k=0}^{2m} \frac{(-1)^{k-1} B_{2k} B_{4m-2k}}{(2k)!(4m-2k)!}$ for $m \ge 1$ into the two endpoints $k \in \{0, 2m\}$, the midpoint $k = m$, and the pairs $\{k, 2m - k\}$ ($1 \le k \le m - 1$) contributes $-\frac{B_{4m}}{(4m)!}$ from $k = 0$ and another $-\frac{B_{4m}}{(4m)!}$ from $k = 2m$, summing to $-\frac{2 B_{4m}}{(4m)!}$.
  Because $B_{4m} \ne 0$ for every integer $m \ge 1$ (`Papers.arxiv_2104_13223.bernoulli_two_mul_ne_zero`), the printed right-hand sides of `` and `` differ from their left-hand sides for all $m \ge 1$. Since the same factor of $2$ is omitted from both intermediate displays, the two slips cancel when equating them to deduce Eq. `` (line 300).
- **Lean counterexamples (`Papers/arxiv_2104_13223/BernoulliConvolution.lean`)**:
  - `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2` and `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq` establish the inequality for every integer $m \ge 1$.
  - `Papers.arxiv_2104_13223.folded_even_zeta_ne_printed_berno2_one` ($\frac{7\pi^4}{180} \ne \frac{\pi^4}{30}$) and `Papers.arxiv_2104_13223.bernoulli_even_conv_ne_printed_rfreq_one` ($\frac{7}{720} \ne \frac{1}{120}$) evaluate both sides explicitly at $m = 1$.
- **Sharp amended statements (`Papers/arxiv_2104_13223/BernoulliConvolution.lean` and `LerchIdentity.lean`)**:
  - `Papers.arxiv_2104_13223.folded_even_zeta_repaired_berno2` and `Papers.arxiv_2104_13223.bernoulli_even_conv_repaired_rfreq` prove the repaired displays with $-\frac{2 B_{4m}}{(4m)!}$ for all $m \ge 1$, from which `Papers.arxiv_2104_13223.folded_even_zeta_eq_bernoulli_conv` (Eq. ``) and `Papers.arxiv_2104_13223.tsum_coth_pi_mul_div_pow_four_mul_add_three` (Proposition ``) follow verbatim.

---

### 3. Exponent on $\alpha$ in the Unnumbered Index-Swap Display Preceding ``

- **Compiled source location (`arXiv:2104.13223v4`, `2021-04-26`)**: Section 4, unnumbered display immediately preceding Eq. (4.8) (``), `main.tex`, line 363.
- **Note**: Using $\alpha\beta = \pi^2$ and then relabeling $k \leftrightarrow m$, line 363 writes
  $$\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{m^{2n}(\alpha^2 k^2 + m^2 \pi^2)} = \frac{1}{\alpha}\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{m^{2n}(\alpha k^2 + \beta m^2)} = \frac{1}{\alpha}\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{k^{2n}(\alpha^2 m^2 + \beta k^2)},$$
  where the final denominator prints $\alpha^2 m^2 + \beta k^2$ instead of $\alpha m^2 + \beta k^2$. Whenever $\alpha \ne 1$ (with $\alpha, \beta > 0$, $\alpha\beta = \pi^2$, $n \ge 1$), every summand with $\alpha^2 m^2 + \beta k^2$ is strictly smaller (for $\alpha > 1$) or strictly larger (for $0 < \alpha < 1$) than the corresponding summand with $\alpha m^2 + \beta k^2$.
- **Lean counterexamples (`Papers/arxiv_2104_13223/RamanujanDerivation.lean`)**:
  - `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap` proves the strict inequality (hence disequality) for all $\alpha, \beta > 0$ with $\alpha\beta = \pi^2$, $\alpha \ne 1$, and $n \ge 1$.
  - `Papers.arxiv_2104_13223.double_tsum_alpha_pi_ne_printed_index_swap_pi` specializes this witness to the symmetric pair $\alpha = \beta = \pi$ at $n = 1$.
- **Sharp amended statements (`Papers/arxiv_2104_13223/RamanujanDerivation.lean`)**:
  - `Papers.arxiv_2104_13223.double_tsum_alpha_pi_index_swap_repaired` proves both steps of line 363 with the repaired denominator $k^{2n}(\alpha m^2 + \beta k^2)$, and `Papers.arxiv_2104_13223.double_tsum_alpha_pi_symm_beta` proves the immediately following numbered identity `` (line 368) verbatim as stated.

## Source & Attribution

- **Title**: *An elementary proof of Ramanujan's identity for odd zeta values*
- **Author**: Sarth Chavan (Euler Circle, Palo Alto, California 94306)
- **Copyright**: Copyright © 2021 Sarth Chavan (retained under the Creative Commons Attribution 4.0 International license; no separate copyright notice line appears in the compiled TeX source)
- **Source**: https://arxiv.org/abs/2104.13223 — formalized from `arXiv:2104.13223v4` (submitted `2021-04-26`, primary classification `math.NT`, MSC 2020 `11M06`;main.tex`). Note that the staged source corresponds to version `v1` (`2021-04-26`); later arXiv revisions, if any, may revise equation numbering or typographical details.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed on an "as-is" basis without warranties or conditions of any kind, as set out in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files `Papers/arxiv_2104_13223.lean` and `Papers/arxiv_2104_13223/*.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2104.13223v1`, translating its definitions, propositions, theorems, and proofs into Lean 4 and recording formalization notes on minor display slips in `## Formalization Notes`. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every definition, proposition, theorem, and proof step in compiled `main.tex` is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external `megatheorem` pillars, or unproven open-conjecture hypotheses are used. (The opening historical remarks in Section 1 mentioning the Riemann Hypothesis, irrationality theorems of Apéry, Ball–Rivoal, Rivoal–Zudilin, and Haynes–Zudilin, and Grothendieck's period conjecture are introductory survey prose rather than formal statements proved or assumed in the paper.)

Specifically, the formalization establishes:

1. **Ramanujan's Formula for $\zeta(2m+1)$** (Section 1, Theorem 1.1, ``, Eq. ``): for any positive real numbers $\alpha, \beta > 0$ satisfying $\alpha\beta = \pi^2$ and any positive integer $m \ge 1$,
   $$\alpha^{-m}\left\{\frac{1}{2}\zeta(2m+1) + \sum_{n=1}^\infty \frac{n^{-2m-1}}{e^{2\alpha n}-1}\right\} - (-\beta)^{-m}\left\{\frac{1}{2}\zeta(2m+1) + \sum_{n=1}^\infty \frac{n^{-2m-1}}{e^{2\beta n}-1}\right\} = 2^{2m}\sum_{k=0}^{m+1}\frac{(-1)^{k-1} B_{2k} B_{2m+2-2k}}{(2k)!(2m+2-2k)!}\alpha^{m+1-k}\beta^k,$$
   where $B_m$ is the $m$-th Bernoulli number with exponential generating function $\sum_{m=0}^\infty B_m \frac{z^m}{m!} = \frac{z}{e^z - 1}$ (`0 < ‖z‖ < 2π`). Both real ($\mathbb{Z}$-power and $\mathbb{N}$-power) and $\mathbb{C}$-valued formulations are provided, alongside non-degenerate asymmetric evaluations at $(\alpha, \beta) = (2\pi, \pi/2)$ for $m = 1$ ($\frac{37}{720}\pi^2$) and $m = 2$ ($-\frac{1}{144}\pi^3$).
2. **Berndt–Straub Hyperbolic Cotangent Reformulation & Lerch's Identity** (Section 1, Eq. (1.2) and Proposition 1.2, ``, Eq. ``): bidirectional equivalence between Ramanujan's Bose–Einstein formula and its hyperbolic cotangent counterpart, together with both the direct Section 3 proof and the Section 1 specialization ($\alpha = \beta = \pi$, $m \mapsto 2m+1$) of Lerch's identity
   $$\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^{4m+3}} = 2^{4m+2}\pi^{4m+3}\sum_{k=0}^{2m+2}\frac{(-1)^{k+1} B_{2k} B_{4m+4-2k}}{(2k)!(4m+4-2k)!}$$
   for all $m \in \mathbb{N}$ (evaluating at $m = 0$ to $\sum_{n=1}^\infty \frac{\coth(\pi n)}{n^3} = \frac{7\pi^3}{180}$ and $\frac{1}{2}\zeta(3) + \sum_{n=1}^\infty \frac{1}{n^3(e^{2\pi n}-1)} = \frac{7\pi^3}{360}$).
3. **Preliminaries** (Section 2, Propositions 2.1 and 2.2, ``, ``): Euler's even-zeta identity $\zeta(2m) = (2\pi)^{2m}\frac{(-1)^{m-1} B_{2m}}{2(2m)!}$ for $m \ge 1$ (over $\mathbb{C}$ and $\mathbb{R}$), nonvanishing of $B_{2m}$, and the Mittag-Leffler partial-fraction expansion $\coth(\pi x) = \frac{1}{\pi x} + \frac{2x}{\pi}\sum_{k=1}^\infty \frac{1}{x^2 + k^2}$ on its sharp domain $x \in \mathbb{C} \setminus i\mathbb{Z}$ and on $\mathbb{R} \setminus \{0\}$.
4. **Iterated Partial-Fraction & Quasisymmetric-Zeta Derivations** (Sections 3 and 4): absolute summability and Fubini interchange for positive double partial-fraction series, even-index Bernoulli convolution folding and Euler substitution, the quasisymmetric zeta function $\zeta_x(n) = \sum_{k=1}^\infty x_k^{-n}$ over any normed field, the $n$-step partial-fraction recursion for $\sum_{k=1}^\infty \sum_{m=1}^\infty \frac{1}{x_k^n(x_k + z_m)}$ under iterated convergence, specialization to $x_k = \alpha^2 k^2$ and $z_m = \pi^2 m^2$, and $\alpha \leftrightarrow \beta$ double-series symmetry.

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Module | Principal Declarations (`Papers.arxiv_2104_13223.*`) |
|:--- |:--- |:--- |
| Root re-export | `Papers/arxiv_2104_13223.lean` | Exports `Preliminaries`, `BernoulliConvolution`, `LerchIdentity`, `QuasisymmetricZeta`, `RamanujanDerivation`, and `RamanujanIdentity` |
| §1 (Bernoulli EGF & `coth`/Bose–Einstein series bridge), §2 (``, ``) | `Papers/arxiv_2104_13223/Preliminaries.lean` | `hasSum_bernoulli_mul_pow_div_factorial`, `riemannZeta_two_mul`, `riemannZeta_two_mul_re`, `coth_pi_mul_eq_one_div_add_tsum_complex`, `coth_pi_mul_eq_one_div_add_tsum_real`, `tsum_coth_mul_div_pnat_pow_eq` |
| §3 (Eqs. ``, ``, ``) | `Papers/arxiv_2104_13223/BernoulliConvolution.lean` | `bernoulli_even_conv_repaired_rfreq`, `bernoulli_even_conv_ne_printed_rfreq`, `folded_even_zeta_repaired_berno2`, `folded_even_zeta_ne_printed_berno2`, `folded_even_zeta_eq_bernoulli_conv`, `folded_even_zeta_succ_eq_bernoulli_conv` |
| §1 (``) & §3 (Eq. ``, lines 256–292) | `Papers/arxiv_2104_13223/LerchIdentity.lean` | `double_tsum_even_zeta_alternating`, `tsum_pi_mul_coth_eq_folded_even_zeta`, `hasSum_coth_pi_mul_div_pow_four_mul_add_three`, `tsum_coth_pi_mul_div_pow_four_mul_add_three`, `tsum_coth_pi_mul_div_cube` |
| §4 (Eqs. ``, ``–``) | `Papers/arxiv_2104_13223/QuasisymmetricZeta.lean` | `one_div_exp_two_mul_sub_one_eq_tsum`, `boseEinstein_zeta_eq_zeta_add_double_tsum`, `quasisymmetricZeta`, `double_tsum_inv_pow_mul_add_step`, `double_tsum_inv_pow_mul_add_quasisymmetricZeta` |
| §4 (Eqs. ``–``, line 363 index swap, reindexed identity) | `Papers/arxiv_2104_13223/RamanujanDerivation.lean` | `double_tsum_alpha_pi_eq_zeta_sum_add`, `double_tsum_alpha_pi_eq_bernoulli_sum_add`, `boseEinstein_zeta_sub_double_tsum_eq_bernoulli_sum`, `double_tsum_alpha_pi_index_swap_repaired`, `double_tsum_alpha_pi_ne_printed_index_swap`, `double_tsum_alpha_pi_symm_beta`, `ramanujan_odd_zeta_identity_reindexed` |
| §1 (``, Berndt–Straub `coth` equivalence) & §4 (line 396) | `Papers/arxiv_2104_13223/RamanujanIdentity.lean` | `ramanujan_odd_zeta_identity`, `ramanujan_odd_zeta_identity_nat_pow`, `ramanujan_odd_zeta_identity_complex`, `ramanujan_odd_zeta_eq_iff_coth_eq`, `ramanujan_coth_odd_zeta_identity`, `lerch_special_case_of_ramanujan_coth`, `ramanujan_odd_zeta_two_pi_half_pi_one`, `ramanujan_odd_zeta_two_pi_half_pi_two` |
