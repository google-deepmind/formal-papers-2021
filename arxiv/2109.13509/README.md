# Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevič Functions (`arXiv:2109.13509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five statement discrepancies identified during formalization of Om Ahuja, Asena Çetinkaya, and Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevič functions*, `arXiv:2109.13509v1` (`main.tex`). Each entry cites the exact compiled location in `arXiv:2109.13509v1`, summarizes the discrepancy and mathematical repair, and points to a compiling Lean 4 counterexample.

### 1. Imaginary-Axis Convergence and $\Gamma$-Pole Condition for Eq. (1.4)

- **Source location**: Section 1, Eq. (1.4) (`main.tex`, lines 98–101).
- **Note**: Line 101 writes "$\operatorname{Re}(\alpha) > 0$, $\operatorname{Re}(\beta) > 0$, and when $\operatorname{Re}(\alpha) = 0$, then $\beta \neq 0$." For nonzero purely imaginary $\alpha$ ($\operatorname{Re}(\alpha) = 0$, $\alpha \neq 0$), $|\Gamma(\alpha(n - 1) + \beta)|$ decays exponentially in $n$, causing the defining power series Eq. (1.4) to diverge on $\mathbb{D}$ even for $\beta = 1$ and $f \in \mathcal{A}$. Moreover, whenever $\alpha n + \beta \in -\mathbb{N}$ for some $n \in \mathbb{N}$ (which can occur with $\operatorname{Re}(\alpha) = 0$, $\beta \neq 0$, e.g. $\alpha = 0$ and $\beta \in \mathbb{Z}_{\le 0}$), the denominator $\Gamma(\alpha n + \beta)$ has a pole.
- **Counterexample (`Operators.lean`)**: `Papers.arxiv_2109_13509.not_summable_mittagLeffler_series_imag_axis` proves that for $\alpha = i$ ($\operatorname{Re}\alpha = 0$), $\beta = 1 \neq 0$, $m = 0$, $\lambda = 1$, and $f(z) = z / (1 - z) \in \mathcal{A}$ (`isNormalizedAnalytic_div_one_sub`), the series terms at $z = 1 / 2 \in \mathbb{D}$ are bounded below in norm by $1/8$, so the series diverges.
- **Formalization**: Require $\operatorname{Re}(\alpha) > 0 \lor \alpha = 0$ together with the explicit pole-freeness hypothesis `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)` (satisfied automatically whenever $\operatorname{Re}(\beta) > 0$ under `0 < α.re ∨ α = 0`, proved in `gamma_arg_ne_neg_nat_of_re_pos`), across `hasSum_mittagLefflerOp`, `differentiableOn_mittagLefflerOp`, `isNormalizedAnalytic_mittagLefflerOp`, `dslope_mittagLefflerOp_succ`, `mittagLefflerBazilevicExpr_eq_dslope_recurrence`, `theorem_2_1`, `theorem_2_3`, `theorem_3_1_sharp`, `theorem_3_1`, `mittagLefflerOp_bernardiOp_eqOn`, `theorem_4_1`, and `theorem_4_1_real`.

### 2. Missing $\pi$ Factor in the Padmanabhan–Parvatham Integral (Lemma 1.1)

- **Source location**: Section 1, Lemma 1.1 (`main.tex`, lines 131–138).
- **Note**: The Stieltjes integral representation states
  $$p(z) = \frac{1}{2} \int_0^{2\pi} \frac{1 + (1 - 2\rho) z e^{-i\theta}}{1 - z e^{-i\theta}} \, d\mu(\theta)$$
  together with $\int_0^{2\pi} d\mu(\theta) = 2\pi$ and $\int_0^{2\pi} |d\mu(\theta)| \le k\pi$. With $\frac{1}{2}$ in front of the integral, evaluating at $z = 0$ yields $\frac{1}{2} \cdot 2\pi = \pi \neq 1 = p(0)$, so no Stieltjes pair $(\mu_1, \mu_2)$ of net mass $2\pi$ can satisfy the stated equation for any $p \in \mathcal{P}_k(\rho)$.
- **Counterexamples (`Classes.lean`)**: `Papers.arxiv_2109_13509.errata_2_padmanabhan_prefactor_counterexample` universally disproves the existence of any pair $(\mu_1, \mu_2)$ of net mass $2\pi$ satisfying the $\frac{1}{2}$-prefactor representation for *every* $p \in \mathcal{P}_k(\rho)$ by evaluating at $z = 0$ to obtain $\pi = 1$, and `Papers.arxiv_2109_13509.errata_2_padmanabhan_prefactor_witness` instantiates both the repaired representation and this universal disproof on `Complex.cayleyCaratheodoryKernel ∈ PinchukPadmanabhan 2 0`.
- **Formalization**: Replace the prefactor $\frac{1}{2}$ by $\frac{1}{2\pi}$, proved in `Papers.arxiv_2109_13509.padmanabhan_parvatham_lemma_1_1` via `Complex.exists_stieltjes_rep_of_isPinchukPadmanabhan`.

### 3. Denominator $(1 - r)^2$ vs $1 - r^2$ and Non-Sharp Radius in Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 (`main.tex`, lines 283–334, specifically lines 313–333).
- **Note**: On line 314, $1 - \frac{2\lambda\gamma r}{\vartheta(1 - r^2)}$ is rewritten with denominator $\vartheta(1 - r)^2$ and numerator $\vartheta(1 - r)^2 - 2\lambda\gamma r$, leading to the radius $r_1 = (\lambda\gamma + \vartheta - \sqrt{\lambda^2\gamma^2 + 2\lambda\gamma\vartheta}) / \vartheta$ (Eq. (3.2)). Because $1 - r^2 \neq (1 - r)^2$ on $(0, 1)$, the true positive root of $\vartheta(1 - r^2) - 2\lambda\gamma r = 0$ is strictly larger whenever $\lambda\gamma > 0$:
  $$r_* = \frac{\sqrt{\lambda^2\gamma^2 + \vartheta^2} - \lambda\gamma}{\vartheta} > r_1.$$
  Moreover, the claimed sharpness function Eq. (3.6) on lines 328–333 satisfies $p(z) + \frac{\lambda\gamma}{\vartheta} z p'(z) \in \mathcal{P}_k(\rho)$ on the entire unit disc $\mathbb{D}$ rather than failing at $|z| = r_1$ (also note line 320 writes $p_i(z) = \frac{1+(1-2\rho)z}{1-z}$ for $i=1,2$, whereas line 331 uses $\frac{1-(1-2\rho)z}{1+z}$ for $p_2$).
- **Counterexamples (`RadiusProblem.lean`)**: `Papers.arxiv_2109_13509.errata_3_one_sub_sq_ne` proves $1 - r^2 \neq (1 - r)^2$ for all $r \in (0, 1)$, `paperRadius_lt_sharpRadius` proves $r_1 < r_*$ when $\lambda\gamma > 0$, and `errata_3_paperRadius_not_sharp` shows at $m = 0, \lambda = 1, \alpha = 0, \beta = 1, k = 2, \vartheta = 1, \gamma = 1, \rho = 0$ that $r_1 = 2 - \sqrt{3} < 1/3 < r_* = \sqrt{2} - 1$, that Theorem 3.1 still holds strictly beyond $r_1$ at radius $1/3$, and that Eq. (3.6) belongs to $\mathcal{M}^{0,1}_{1,0,1}(2,1,0)$ globally on $\mathbb{D}$.
- **Formalization**: Theorem 3.1 is proved both at the sharp radius $r_*$ (`theorem_3_1_sharp`) and at the smaller paper radius $r_1$ (`theorem_3_1`), with radial sharpness of $r_*$ established at $k = 2$ in `theorem_3_1_sharpness_k_two` via $f(z) = z \cdot p_\rho(z)$.

### 4. Hidden Poles in Noor's Logarithmic-Derivative Class for $k > 2$ (Example 1.4 & Corollary 3.2)

- **Source location**: Section 1, Example 1.4 (`main.tex`, lines 160–163); Section 2, Remark 2.4 (lines 276–278); Section 3, Corollary 3.2 (lines 335–338).
- **Note**: Example 1.4 identifies $\mathcal{M}^{0,\gamma}_{1,0,1}(k,\vartheta,\rho)$ (whose product-form differential expression uses $\mathcal{E}^1_{1,0,1} f(z) / z = f'(z)$ multiplied by $(f(z)/z)^{\vartheta-1}$) with Noor's class $\mathcal{M}^\gamma(k,\vartheta,\rho)$ defined via $(1 - \gamma)(f(z)/z)^\vartheta + \gamma \frac{zf'(z)}{f(z)}\big(\frac{f(z)}{z}\big)^\vartheta \in \mathcal{P}_k(\rho)$ for arbitrary $k \ge 2$ and $0 \le \rho < 1$, and Corollary 3.2 asserts that $(f(z)/z)^\vartheta \in \mathcal{P}_k(\rho)$ implies $f \in \mathcal{M}^\gamma(k,\vartheta,\rho)$ on $|z| < r_2$. For $k > 2$, functions satisfying the product-form condition or $(f(z)/z)^\vartheta \in \mathcal{P}_k(\rho)$ need not remain nonzero on $\mathbb{D} \setminus \{0\}$, so $\frac{zf'(z)}{f(z)}\big(\frac{f(z)}{z}\big)^\vartheta$ can have poles inside $\mathbb{D}$ (even inside $|z| < r_2$).
- **Counterexamples (`Classes.lean`, `RadiusProblem.lean`)**:
  - `Papers.arxiv_2109_13509.errata_4_example_1_4_counterexample` (`Classes.lean`): at $k = 4$, $\gamma = 1$, $\vartheta = 1$, $\rho = 0$, $f(z) = -z - 3\log(1-z) - \log(1+z) \in \mathcal{A}$ satisfies $f'(z) = \mathrm{pinchukExtremalFour}(z) \in \mathcal{P}_4(0)$ and `InMittagLefflerBazilevic 0 1 0 1 1 4 1 0 f`, yet has a simple zero $x_0 \in [-3/4, -1/2] \subset \mathbb{D} \setminus \{0\}$ with $f'(x_0) \neq 0$, giving a counterexample to `noorClass 1 4 1 0 f` and making the raw logarithmic-derivative formula discontinuous at $x_0$.
  - `Papers.arxiv_2109_13509.errata_4_corollary_3_2_counterexample` (`RadiusProblem.lean`): at $k = 6$, $\gamma = 1$, $\vartheta = 1$, $\rho = 0$, $f(z) = z\big(2\frac{1+z}{1-z} - \frac{1-z}{1+z}\big) \in \mathcal{A}$ satisfies $f(z)/z \in \mathcal{P}_6(0)$ and hence its rescaling $f_R(w) = R^{-1} f(Rw)$ at the Corollary 3.2 radius $R = r_2 = 2 - \sqrt{3}$ lies in `InMittagLefflerBazilevic 0 1 0 1 1 6 1 0 f_R`, yet $f$ vanishes simply at some $x_0 \in [-1/5, -1/6]$ inside $|z| < R$, giving $w_0 = x_0 / R \in \mathbb{D} \setminus \{0\}$ with $f_R(w_0) = 0$, $f_R'(w_0) \neq 0$, `¬ noorClass 1 6 1 0 f_R`, and discontinuity of the raw logarithmic-derivative formula at $w_0$.
- **Formalization**: Include the nonvanishing condition $f(z)/z \neq 0$ on $\mathbb{D}$ in `noorClass` (`example_1_4`, `corollary_2_2_noor`, `remark_2_4`) and on $|z| < r_2$ in `corollary_3_2_noor`, while proving nonvanishing automatically for $k = 2$ and $\operatorname{Re}(\gamma) \ge 0$ (`example_1_4_two`) and keeping Corollary 3.2 unconditional in the product-form class `InMittagLefflerBazilevic` (`corollary_3_2`).

### 5. Nonnegativity $\rho \ge 0$ Required for $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$ (Section 1)

- **Source location**: Section 1 (`main.tex`, lines 117–122).
- **Note**: Line 117 defines $\mathcal{B}_2(\vartheta, \rho)$ for $\vartheta > 0$ and $\rho < 1$ without requiring $\rho \ge 0$, and line 122 states $\mathcal{B}_4(\rho) := \mathcal{B}_2(1, \rho) = \{f \in \mathcal{A} : \operatorname{Re}(f'(z)) > \rho\} = \mathcal{P}'(\rho)$. Because $\mathcal{B}_2(1, \rho)$ forms $\frac{zf'(z)}{f(z)} \cdot \frac{f(z)}{z}$, a function $f \in \mathcal{P}'(\rho)$ with $\rho < 0$ can vanish at points of $\mathbb{D} \setminus \{0\}$ where $f'(z) \neq 0$, so $\frac{zf'(z)}{f(z)}$ is singular there and $f \notin \mathcal{B}_2(1, \rho)$.
- **Counterexample (`BazilevicSpecializations.lean`)**: `Papers.arxiv_2109_13509.errata_5_singh_b4_neg_order_counterexample` constructs $f(z) = -3z + 4\log(1 + z) \in \mathcal{A}$ at $\rho = -1 < 0$, proving $\operatorname{Re}(f'(z)) > -1$ on $\mathbb{D}$, yet exhibiting a simple zero $x_0 \in [1/2, 4/5] \subset \mathbb{D} \setminus \{0\}$ with $f'(x_0) \neq 0$, giving a counterexample to `Complex.IsBazilevicTypeTwo 1 (-1) f` and making $(z f'(z) / f(z))(f(z)/z)$ discontinuous at $x_0$.
- **Formalization**: Restrict the identification $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$ to $0 \le \rho < 1$ (`singh_b4_eq_noshiro_of_nonneg` via `Complex.isBazilevicTypeTwo_one_iff_of_nonneg`, where Noshiro–Warschawski univalence ensures $f(z)/z \neq 0$ on $\mathbb{D}$, alongside `singh_b4_zero_eq_noshiro` at $\rho = 0$).

## Source & Attribution

- **Title**: *Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevič functions*
- **Author(s)**: Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain
- **Copyright**: Copyright © 2021 Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.13509 (`arXiv:2109.13509v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a formalization in Lean 4 of the entire compiled mathematical content of `main.tex` (`arXiv:2109.13509v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axiomatic assumptions.

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and remarks are carried out directly on analytic functions `f : ℂ → ℂ` on the open unit disc `Metric.ball (0 : ℂ) 1` using canonical shared univalent-function, Mittag-Leffler, Pinchuk–Padmanabhan, differential-subordination, and Bazilevič carriers (`Complex.IsNormalizedAnalytic`, `Complex.mittagLeffler`, `Complex.IsPinchukPadmanabhan`, `Complex.IsBazilevicWith`, `Complex.IsBazilevicTypeOne`, `Complex.IsBazilevicTypeTwo`, `Complex.bernardiOp`), including the full Loewner–Pommerenke ODE proof of Bazilevič's univalence theorem ($\mathcal{B} \subseteq \mathcal{S}$) and principal-power monodromy dichotomy.

Five statement discrepancies identified during formalization in `arXiv:2109.13509v1`—the $\operatorname{Re}(\alpha) = 0$ convergence and $\Gamma$-pole conditions of Eq. (1.4), the $\frac{1}{2}$ vs $\frac{1}{2\pi}$ prefactor in Lemma 1.1, the $1 - r^2$ vs $(1 - r)^2$ radius calculation and Eq. (3.6) sharpness claim in Theorem 3.1, hidden poles in Noor's logarithmic-derivative class for $k > 2$ (Example 1.4 and Corollary 3.2), and the $\rho \ge 0$ requirement for $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$—are documented with amended theorems and compiling Lean 4 counterexamples in `## Formalization Notes`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2109_13509`)

- [`../arxiv_2109_13509.lean`](Papers/arxiv_2109_13509/): public root barrel importing all six paper modules.
- [`Operators.lean`](Papers/arxiv_2109_13509/Operators.lean): normalized power series, $E_\alpha$ and $E_{\alpha,\beta}$ series bridges, the Elhaddad et al. Mittag-Leffler linear operator $\mathcal{E}^m_{\lambda,\alpha,\beta}$, pole-freeness and disc convergence, recurrences Eq. (1.5), Al-Oboudi / Sălăgean / Hadamard specializations, and the $\alpha = i$ divergence counterexample.
- [`Classes.lean`](Papers/arxiv_2109_13509/Classes.lean): Definition 1.2 ($\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$), Example 1.4 (Noor's class $\mathcal{M}^\gamma(k,\vartheta,\rho)$ with $k = 4$ zero-crossing counterexample), Example 1.6 (Chen's class $\mathcal{M}(\rho)$), Lemma 1.1 (Padmanabhan–Parvatham Stieltjes representation + universal $\frac{1}{2}$-prefactor disproof), Lemma 1.7 (Miller), Lemma 1.8 (Ponnusamy), and joint non-vacuity.
- [`BazilevicSpecializations.lean`](Papers/arxiv_2109_13509/BazilevicSpecializations.lean): Bazilevič integral representation Eq. (1.6), univalence chain $\mathcal{K} \subseteq \mathcal{S}^* \subseteq \mathcal{C} \subseteq \mathcal{B} \subseteq \mathcal{S}$, Singh subclasses $\mathcal{B}_1$–$\mathcal{B}_4$ (including the $\rho = -1$ counterexample for $\mathcal{B}_4(\rho) = \mathcal{P}'(\rho)$), Pinchuk–Padmanabhan decomposition Eq. (1.8), Remark 1.3, and Example 1.5 ($\mathcal{B}_2(\vartheta,\rho)$).
- [`InclusionProperties.lean`](Papers/arxiv_2109_13509/InclusionProperties.lean): Section 2 inclusion theory (`inclusionOrder`, `theorem_2_1`, `corollary_2_2`, `corollary_2_2_noor`, `theorem_2_3`, `theorem_2_3_strict`, `remark_2_4`, and joint non-vacuity).
- [`RadiusProblem.lean`](Papers/arxiv_2109_13509/RadiusProblem.lean): Section 3 radius problem (`paperRadius` $r_1$, `sharpRadius` $r_*$, `theorem_3_1_sharp`, `theorem_3_1`, `corollary_3_2`, `corollary_3_2_noor` with $k = 6$ zero-crossing counterexample, `remark_3_3`, `remark_3_3_approx`, $k = 2$ sharpness, and radius counterexamples).
- [`BernardiApplication.lean`](Papers/arxiv_2109_13509/BernardiApplication.lean): Section 4 generalized Bernardi–Libera–Livingston operator application (`mittagLefflerOp_bernardiOp_eqOn`, `bernardiOrder`, `theorem_4_1`, `theorem_4_1_real`, `corollary_4_2`, `corollary_4_2_real`, `corollary_4_2_sharp`, and joint non-vacuity).

### Reusable `PaperLib` Modules

- `PaperLib/Analysis/UnivalentFunctions/PinchukPadmanabhan.lean`: Carathéodory functions of order $\rho$, Pinchuk–Padmanabhan bounded boundary rotation classes $\mathcal{P}_k(\rho)$, decomposition, and Lebesgue–Stieltjes representation.
- `PaperLib/Analysis/UnivalentFunctions/DifferentialSubordinationExt.lean`: Miller's differential inequality, Euler–Briot–Bouquet differential inverse, Ponnusamy's subordination sharp bound and extremal limit, and the generalized Bernardi–Libera–Livingston operator $\mathcal{L}_\sigma$.
- `PaperLib/Analysis/UnivalentFunctions/PrincipalPower.lean`: holomorphic disc logarithm, Marx–Strohhäcker slit-plane mapping for starlike functions, and principal complex power monodromy dichotomy.
- `PaperLib/Analysis/UnivalentFunctions/Bazilevic.lean`: Bazilevič integral kernel, `IsBazilevicWith` / `IsBazilevic`, differential characterization, and principal-power contour formula.
- `PaperLib/Analysis/UnivalentFunctions/BazilevicUnivalence.lean`: Loewner–Pommerenke ODE proof that $\mathcal{B} \subseteq \mathcal{S}$ and $\mathcal{K} \subseteq \mathcal{S}^* \subseteq \mathcal{C} \subseteq \mathcal{B}$.
- `PaperLib/Analysis/UnivalentFunctions/SinghBazilevic.lean`: Singh's subclasses $\mathcal{B}_1(\vartheta,\rho)$ and $\mathcal{B}_2(\vartheta,\rho)$, inclusions into $\mathcal{B} \subseteq \mathcal{S}$, and $\mathcal{B}_3 / \mathcal{B}_4$ identifications.
