# Bohr Type Inequality for Cesáro and Bernardi Integral Operator on Simply Connected Domain

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Vasudevarao Allu and Nirupam Ghosh, *Bohr type inequality for Cesáro and Bernardi integral operator on simply connected domain* (`arXiv:2106.10735`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bohr type inequality for {C}es\'{a}ro and {B}ernardi integral operator on simply connected domain*
- **Author(s)**: Vasudevarao Allu, Nirupam Ghosh
- **Copyright**: Copyright © 2021 Vasudevarao Allu, Nirupam Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10735 (`arXiv:2106.10735v2`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For $\gamma \in [0, 1)$, let
$$\Omega_{\gamma} = \left\{z \in \mathbb{C} : \left|z + \frac{\gamma}{1 - \gamma}\right| < \frac{1}{1 - \gamma}\right\}$$
be the shifted open disc containing the unit disc $\mathbb{D}$, and let $\mathcal{B}(\Omega_{\gamma})$ denote the class of holomorphic functions $f \colon \Omega_{\gamma} \to \overline{\mathbb{D}}$ with Taylor expansion $f(z) = \sum_{n=0}^{\infty} a_n z^n$ in $\mathbb{D}$. All compiled results in `arXiv:2106.10735` (2021-06-20) are formalized under standard Lean axioms (with one minor introductory prefactor sign repair documented under `## Formalization Notes` below):

1. **Introductory Background & Lemma 1.1 (`Section 1`)**:
   - Classical Bohr--Riesz--Schur--Wiener theorem on $\mathcal{B}(\mathbb{D})$ with sharp Bohr radius $R_{\mathbb{D}} = 1/3$ (`Theorem A`).
   - Hardy--Littlewood analytic Cesàro operator $\mathcal{C} f(z) = \sum_{n=0}^{\infty} \frac{1}{n+1}(\sum_{k=0}^n a_k) z^n = \int_0^1 \frac{f(tz)}{1 - tz}\,dt$, radial bound $|\mathcal{C}f(z)| \le \frac{1}{r}\ln\frac{1}{1-r}$, and the Kayumov--Khammatova--Ponnusamy sharp Cesàro--Bohr theorem on $\mathcal{B}(\mathbb{D})$ (`Theorem B`).
   - Bernardi integral operator $\mathcal{L}_{\beta} f(z) = (1 + \beta)\sum_{n=m}^{\infty} \frac{a_n}{\beta + n} z^n = (1 + \beta)\int_0^1 f(tz) t^{\beta - 1}\,dt$, sharp radial modulus estimates (with the minor prefactor sign repair $|1 + \beta|$ when $-m < \beta < -1$ noted under `## Formalization Notes` below), and the Kumar--Sahoo sharp Bernardi--Bohr theorem on $\mathcal{B}(\mathbb{D})$ (`Theorem C`).
   - Evdoridis--Ponnusamy--Rasila coefficient estimate $|a_n| \le \frac{1 - |a_0|^2}{1 + \gamma}$ ($n \ge 1$) for $f \in \mathcal{B}(\Omega_{\gamma})$ (`Lemma 1.1`).
2. **Sharp Cesàro--Bohr Inequality on $\mathcal{B}(\Omega_{\gamma})$ (`Section 2`, Theorem 2.1 & Remark 2.1)**:
   - For $\gamma \in [0, 1)$ and $f \in \mathcal{B}(\Omega_{\gamma})$, $\mathcal{C}_f(r) = \sum_{n=0}^{\infty} \frac{1}{n+1}(\sum_{k=0}^n |a_k|) r^n \le \frac{1}{r}\ln\frac{1}{1-r}$ for all $0 < r \le R_{\gamma}$, where $R_{\gamma} \in (0, 1)$ is the unique positive root of $(3 + \gamma)(1 - x)\ln\frac{1}{1 - x} = 2 x$, with equality if and only if $f$ is a unimodular constant.
   - Sharpness of $R_{\gamma}$ via $f_{\gamma, a}(z) = \psi_a((1 - \gamma) z + \gamma)$ as $a \to 1^-$, and specialization to Theorem B at $\gamma = 0$.
3. **Sharp Bernardi--Bohr Inequality on $\mathcal{B}(\Omega_{\gamma})$ (`Section 2`, second theorem)**:
   - For $\gamma \in [0, 1)$, $\beta > 0$, and $f \in \mathcal{B}(\Omega_{\gamma})$, $\sum_{n=0}^{\infty} \frac{|a_n|}{n + \beta} r^n \le \frac{1}{\beta}$ for all $0 \le r \le R_{\gamma, \beta}$, where $R_{\gamma, \beta} \in (0, 1)$ is the unique positive root of $\frac{1}{\beta} = \frac{2}{1 + \gamma}\sum_{n=1}^{\infty} \frac{r^n}{n + \beta}$, with equality on $(0, R_{\gamma, \beta}]$ if and only if $f$ is a unimodular constant.
   - Sharpness of $R_{\gamma, \beta}$ via $f_{\gamma, a}$ as $a \to 1^-$ across all $\beta > 0$.

## Module Map

| Source Section / Label | Lean Module | Key Declarations (`Papers.arxiv_2106_10735.*`) |
| :--- | :--- | :--- |
| §1 Theorem A, eq. `(1.1)`, Lemma 1.1; §2 root $R_{\gamma}$ (`niru-vasu-P8-theorem001`, `niru-vasu-P8-eq000a`, `niru-vasu-P8-lem001`) | `Papers/arxiv_2106_10735/CesaroRadius.lean` | `majorantSeries_unitDisc_le_one_and_bohrRadius`, `norm_cesaroOp_le_cesaroMajorant`, `cesaroOp_integral_and_norm_le_inv_mul_log`, `IsBoundedAnalyticOn.norm_coeff_le_div_one_add_of_hasSum`, `cesaroShiftedBohrFn`, `existsUnique_cesaroShiftedBohrRadius`, `cesaroShiftedBohrRadius`, `cesaroShiftedBohrRadius_strictMonoOn` |
| §1 Theorem B; §2 Theorem 2.1, Remark 2.1 (`niru-vasu-P8-theorem002`, `niru-vasu-P8-theorem005`, `niru-vasu-P8-eq000`) | `Papers/arxiv_2106_10735/CesaroBohr.lean` | `IsBoundedAnalyticOn.cesaroMajorant_le_tsum_of_shiftedDisc`, `IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc`, `cesaroMajorant_hasSum_le_inv_mul_log_of_shiftedDisc`, `IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit_of_shiftedDisc`, `exists_isBoundedAnalyticOn_shiftedDisc_inv_mul_log_lt_cesaroMajorant`, `sSup_cesaroMajorant_shiftedDisc_eq`, `cesaroMajorant_le_inv_mul_log_unitDisc_of_gamma_zero`, `cesaroMajorant_unitDisc_le_inv_mul_log_and_sSup`, `exists_nonconst_witness_cesaroShifted` |
| §1 Bernardi integral operator & radial modulus bounds (`main.tex:302–314`) | `Papers/arxiv_2106_10735/BernardiOp.lean` | `bernardiSeries`, `bernardiOp`, `bernardiMajorant`, `bernardiSeries_eq_integral`, `bernardiOp_eq_integral`, `norm_bernardiSeries_le`, `norm_bernardiOp_le`, `norm_bernardiOp_le_of_neg_one_le`, `not_norm_bernardiOp_le_without_abs` |
| §1 Theorem C (`niru-vasu-P8-theorem003`) | `Papers/arxiv_2106_10735/BernardiUnit.lean` | `bernardiUnitBohrFn`, `existsUnique_bernardiUnitBohrRadius`, `bernardiUnitBohrRadius`, `bernardiMajorant_le_of_unitDisc`, `bernardiMajorant_hasSum_le_of_unitDisc`, `exists_isBoundedAnalyticOn_unitDisc_lt_bernardiMajorant`, `sSup_bernardiMajorant_unitDisc_eq` |
| §2 Bernardi--Bohr theorem on $\mathcal{B}(\Omega_{\gamma})$ (`main.tex:452–521`) | `Papers/arxiv_2106_10735/BernardiBohr.lean` | `bernardiShiftedBohrFn`, `existsUnique_bernardiShiftedBohrRadius`, `bernardiShiftedBohrRadius`, `shiftedDiscBohrRadius_lt_bernardiShiftedBohrRadius`, `bernardiMajorant_zero_le_of_shiftedDisc`, `bernardiMajorant_hasSum_le_of_shiftedDisc`, `bernardiMajorant_zero_eq_iff_const_unit_of_shiftedDisc`, `exists_isBoundedAnalyticOn_shiftedDisc_inv_lt_bernardiMajorant`, `sSup_bernardiMajorant_shiftedDisc_eq`, `exists_nonconst_witness_bernardiShifted` |
| Entry point | `Papers/arxiv_2106_10735.lean` | Re-exports `CesaroRadius`, `CesaroBohr`, `BernardiOp`, `BernardiUnit`, and `BernardiBohr` |

## Formalization Notes

1. **Section 1, radial modulus bound for the Bernardi operator (`main.tex:309`, `arXiv:2106.10735`)**:
   - Under the standing hypotheses $\beta > -m$ and integer $m \ge 0$ (`main.tex:306`), for $f(z) = \sum_{n=m}^{\infty} a_n z^n \in \mathcal{B}(\mathbb{D})$ and $|z| = r \in [0, 1)$, the display at `main.tex:309` writes
     $$\left|\mathcal{L}_{\beta} f(z)\right| = \left|(1 + \beta)\sum_{n=0}^{\infty}\frac{a_n}{\beta + n} z^n\right| \le (1 + \beta)\frac{r^m}{m + \beta}.$$
   - Whenever $m \ge 2$ and $-m < \beta < -1$, the prefactor $1 + \beta$ is strictly negative, so the right-hand side is strictly negative for $r > 0$ whereas $|\mathcal{L}_{\beta} f(z)| \ge 0$ (and the middle sum starts at $n = 0$ rather than $n = m$). Taking $m = 2$, $\beta = -3/2$, $f(z) = z^2 \in \mathcal{B}(\mathbb{D})$, and $z = 1/2$ gives $|\mathcal{L}_{-3/2} f(1/2)| = 1/4 > -1/4 = (1 + \beta)\frac{r^m}{m + \beta}$. This counterexample is formalized under standard Lean axioms in `Papers.arxiv_2106_10735.not_norm_bernardiOp_le_without_abs` (`Papers/arxiv_2106_10735/BernardiOp.lean`).
   - **Sharp repair**: Replacing $(1 + \beta)$ with $|1 + \beta|$ on the right-hand side holds for all $\beta > -m$ (`Papers.arxiv_2106_10735.norm_bernardiOp_le`), and restricting to $\beta \ge -1$ recovers the literal right-hand side (`Papers.arxiv_2106_10735.norm_bernardiOp_le_of_neg_one_le`). The subsequent equivalent unnormalized bound $|\sum_{n=m}^{\infty} \frac{a_n}{\beta + n} z^n| \le \frac{r^m}{m + \beta}$ (`main.tex:313`, `Papers.arxiv_2106_10735.norm_bernardiSeries_le`), Theorem C, and all main results in Section 2 hold without modification.
