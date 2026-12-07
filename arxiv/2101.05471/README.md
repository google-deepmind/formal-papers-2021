# Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch Acceleration

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Congliang Chen, Li Shen, Fangyu Zou, and Wei Liu, *Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch Acceleration* (`arXiv:2101.05471v2`, *Journal of Machine Learning Research* 23 (2022), `sample.tex`).

## Source & Attribution

- **Title**: *Towards Practical Adam: Non-Convexity, Convergence Theory, and Mini-Batch Acceleration*
- **Author(s)**: Congliang Chen, Li Shen, Fangyu Zou, Wei Liu
- **Copyright**: Copyright © 2022 Congliang Chen, Li Shen, Fangyu Zou, Wei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05471 (2022 revision, updated 2022-08-08); *Journal of Machine Learning Research* 23 (2022) (http://jmlr.org/papers/v23/20-1438.html)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled definition, algorithm, assumption, parameter restriction, lemma, proposition, theorem, and corollary in Sections 2–4 and Appendices A–F of `sample.tex` (the 2022 JMLR 23 revision of `arXiv:2101.05471`) is formalized in `Papers.arxiv_2101_05471` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Section 5 (`Experimental Results`) consists of empirical benchmarks and plots rather than formal mathematical claims.
- **Statement Clarifications & Sharp Repairs**: Three locally repairable statement discrepancies in the compiled source text are documented under `## Formalization Notes` below, each paired with a formal counterexample under standard Lean axioms in `Papers/arxiv_2101_05471/Counterexamples.lean` and sharp repairs covering all downstream convergence and complexity results (preserving the paper's $\mathcal{O}(T^{-1/4} s^{-1/4} d^{1/2})$ leading mini-batch rate and $\Omega(\varepsilon^{-4} s^{-1})$ linear speedup).

## Formalization Notes

All notes below concern compiled text in `sample.tex` (the 2022 JMLR 23 revision of `arXiv:2101.05471`, using `jmlr2e.sty`'s shared theorem counter). Every item listed here is locally repairable (with all downstream results proved under the sharp repairs in `Papers.arxiv_2101_05471`), and each literal statement is witnessed by an explicit counterexample theorem under standard Lean axioms in `Papers/arxiv_2101_05471/Counterexamples.lean`.

### 1. Assumption (A4): Unconditional $G$ vs. Conditional $G^2$

- **Compiled source**: `sample.tex:239` (Section 3) states Assumption (A4) as $\mathbb{E}\|\bm{g}_t\|^2 \le G$.
- **Proof usage**: The proofs of Lemma 31 (`sample.tex:1253`: $\mathbb{E}_t[\bm{g}_t^2] \le G^2$), Lemma 34 (`sample.tex:1622`), and Lemma 36 (`sample.tex:1724`) all apply the conditional second-moment bound $\mathbb{E}[\|\bm{g}_t\|^2 \mid \mathcal{F}_{t-1}] \le G^2$ (with $G^2$ rather than $G$, and conditioned on $\mathcal{F}_{t-1}$).
- **Counterexample**: `Papers.arxiv_2101_05471.counterexample_literal_A4_lem1_007` constructs a 1D smooth lower-bounded Geman–McClure objective satisfying `(A1)`–`(A3)`, `(R1)`–`(R3)`, and even $\mathbb{E}[\|\bm{g}_t\|^2 \mid \mathcal{F}_{t-1}] \le G$ (hence $\mathbb{E}\|\bm{g}_t\|^2 \le G$), for which Eq. (55) of Lemma 34 (`sample.tex:1561`) fails strictly ($40/49 > \log(11/10) + \log(10/9)$).
- **Sharp repair**: `Papers.arxiv_2101_05471.AdamAssumptions.second_moment_le` and `Papers.arxiv_2101_05471.MiniBatchAssumptions.sample_second_moment_le` (`Papers/arxiv_2101_05471/Defs.lean`) enforce $\mathbb{E}[\|\bm{g}_t\|^2 \mid \mathcal{F}_{t-1}] \le G^2$ a.e., under which Lemma 31, Lemma 34, Lemma 36, and all downstream theorems hold verbatim.

### 2. Constant $C_5$ in Corollary 13

- **Compiled source**: `sample.tex:516` (Corollary 13) and `sample.tex:1867` (Appendix D restatement of Corollary 13) write the third bracket term of $C_5$ as $4 C_6 d \alpha / \sqrt{\theta}$ (`Papers.arxiv_2101_05471.constC5Literal`).
- **Mathematical discrepancy**: Substituting $\alpha_t = \alpha/\sqrt{T}$ and $\theta_t = 1 - \theta/T \ge 1/4$ into Theorem 2 (`sample.tex:264-271`) yields $\sum_{t=1}^T \alpha_t \sqrt{1 - \theta_t} = \alpha \sqrt{\theta}$ and $\theta_1^{-1} \le 4$, so the third bracket term is $4 C_6 d \alpha \sqrt{\theta}$ (`Papers.arxiv_2101_05471.constC5Repaired`), matching $4 C_7 d \theta$ in the corresponding mini-batch constant $C_{10}$ when scaled by $\chi_1 = \alpha/\sqrt{\theta}$.
- **Related parameter condition**: `sample.tex:507, 1858` writes $\gamma = \beta / (1 - \theta/T) < 1$ (and `sample.tex:2095` writes $\gamma = \beta_t/\theta_t < 1$), whereas Section 3 (`sample.tex:253`) and Theorem 17 (`sample.tex:574`) define $\gamma = \beta^2 / \theta_t < 1$. Because $0 \le \beta < 1$, $\beta / (1 - \theta/T) < 1$ is strictly stronger than $\beta^2 / (1 - \theta/T) < 1$; the repaired theorems use the weaker $\gamma = \beta^2 / (1 - \theta/T) < 1$, while the counterexample below uses $\beta = 0$ so both conditions hold.
- **Counterexample**: `Papers.arxiv_2101_05471.counterexample_literal_practical_adam` exhibits $f(x) = 1 - \cos(x_0)$ with $T = 1000$, $\theta = 500$, $\beta = 0$, $\theta_t = 1/2 \ge 1/4$, and $\varepsilon_{\text{target}} = 1/2$, satisfying all hypotheses of Corollary 13 while strictly violating both $\mathbb{E}[\|\nabla f(x_\tau)\|] \le \sqrt{C_5/\sqrt{T}}$ and $\mathbb{E}[\|\nabla f(x_\tau)\|] \le \varepsilon_{\text{target}}$ under `Papers.arxiv_2101_05471.constC5Literal`.
- **Sharp repair**: `Papers.arxiv_2101_05471.practical_adam_repaired` and `Papers.arxiv_2101_05471.practical_adam_repaired_eps_stationary` (`Papers/arxiv_2101_05471/GenericAdam.lean`) hold for all $\theta > 0$ with $1 - \theta/T \ge 1/4$ using `Papers.arxiv_2101_05471.constC5Repaired`; `Papers.arxiv_2101_05471.practical_adam_literal` and `Papers.arxiv_2101_05471.practical_adam_literal_eps_stationary` prove the literal `constC5Literal` bound remains valid whenever $0 < \theta \le 1$.

### 3. Lemma 38 and Theorem 17

- **Compiled source**: `sample.tex:1904, 1963, 1972` (Lemma 38) and `sample.tex:572-605, 2094-2119` (Theorem 17 and its Appendix F restatement).
- **Mathematical discrepancies**:
  1. At `sample.tex:1963`, $\log W_T = T \log\bigl(\frac{T}{T-\theta}\bigr) \le T\bigl(\frac{T}{T-\theta} - 1\bigr) = \frac{\theta}{1 - \theta/T}$ is upper-bounded by $4\theta$ (using $\theta_t = 1 - \theta/T \ge 1/4$), not $\theta$.
  2. At `sample.tex:1972` and `sample.tex:1904`, the $2d$ prefactor from $2d \log(\sqrt{a}+\sqrt{b}) \le 2d(\sqrt{a}+\sqrt{b})$ is omitted on the third term $\sqrt{\sqrt{\frac{2\theta}{d\epsilon T}}\mathbb{E}\bigl[\sqrt{\sum_{t=1}^T \|\nabla f(x_t)\|^2}\bigr]}$.
  3. In Theorem 17, `sample.tex:599` writes $C_4$ in place of $C_7$ inside $C_{11}$ (and omits the restored $2d$ factor); `sample.tex:2107-2108` swaps the labels of $C_{10}$ and $C_{11}$ (also writing $C_4$ in place of $C_7$). In the asymptotic expansion at $\epsilon = \frac{1}{sd}$ (`sample.tex:587, 2116`), the non-leading terms $(4C_9 C_{11})^2/\sqrt{T}$ and $(4C_8 C_{11})^{2/3}/\sqrt{T}$ omit the $d$ powers coming from $C_{11}$ (and `sample.tex:587` writes $T^{-1}s^{1/2}d^{1/2}$ and $T^{-1/3}s^{-1/4}$ instead of $T^{-1}s^{1/2}d^2$ and $T^{-1/3}s^{-1/6}d^{2/3}$).
- **Counterexample**: `Papers.arxiv_2101_05471.counterexample_literal_sumgv` constructs a smooth lower-bounded sum-of-sigmoids objective in dimension $d = \lceil \exp(25) \rceil + 1$ satisfying `(A1)`–`(A5)`, `(R1)`–`(R3)`, and $\theta_t = 9/10 \ge 1/4$ where the literal inequality of Lemma 38 (`sample.tex:1904`) fails strictly ($5d$ vs. $< 3d + \exp(25)$).
- **Sharp repair**:
  - `Papers.arxiv_2101_05471.expected_sum_normalizedGrad_sq_le_miniBatch_repaired` (`Papers/arxiv_2101_05471/MiniBatchLemmas.lean`) proves the sharp bound with $4 d \theta$ and the $2d$ prefactor on the third term.
  - `Papers.arxiv_2101_05471.minibatchtheorem_repaired` and `Papers.arxiv_2101_05471.minibatchtheorem_eps_stationary` (`Papers/arxiv_2101_05471/MiniBatchAdam.lean`) establish Theorem 17 on `constC10Repaired` and `constC11Repaired`, and `Papers.arxiv_2101_05471.minibatchtheorem_asymptotic` proves the exact scaling
    $$F_T = \mathcal{O}\bigl(T^{-1} s^{1/2} d^2 + T^{-1/2} d + T^{-1/3} s^{-1/6} d^{2/3} + T^{-1/4} s^{-1/4} d^{1/2}\bigr)$$
    for $\epsilon = \frac{1}{sd}$, preserving the paper's leading $\mathcal{O}(T^{-1/4} s^{-1/4} d^{1/2})$ convergence rate and $\Omega(\varepsilon^{-4} s^{-1})$ linear speedup.

## Canonical Carriers Reused

- Parameter and gradient space: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Smoothness: `Optimization.IsLipschitzGrad` and `Optimization.gemanMcClure1D` (`PaperLib.Optimization.FirstOrder.AverageSmoothness`)
- Filtered probability space and conditional expectation: `MeasureTheory.Measure`, `IsProbabilityMeasure`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`, `Measure.uniformOfFinset`, `ProbabilityTheory.CondIndepFun` (`Mathlib.MeasureTheory.*`, `Mathlib.Probability.*`)

## Module Map

| Module | Contents | Source Sections / Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2101_05471.Defs` | Generic/Vanilla/Mini-Batch/Distributed Adam (`adamX`, `vanillaAdamX`, `miniBatchGrad`, `distributedAdamX`), `(A1)`–`(A5)`, `(R1)`–`(R3)`, `IsEpsStationary`, explicit constants | §2–§4, Alg. 1–3, Remark 1, Definition 12 |
| `Papers.arxiv_2101_05471.DeterministicLemmas` | Harmonic-log, Abel summation, schedule comparisons, exponential product bounds, `m_t^2/v_t` domination, algebraic decomposition, displacement sum, quartic-root inequality, trajectory bounds & integrability | §4.2, App. A & E (Lemmas 21, 24–27, 29–30, 32, 41) |
| `Papers.arxiv_2101_05471.MomentBounds` | Jensen (`log`, `sqrt`), weighted Cauchy–Schwarz, descent telescope `descent_sum_bound`, conditional/`ℓ₁` moment bounds | §3.1, App. A (Lemma 4) |
| `Papers.arxiv_2101_05471.PotentialRecurrence` | Recursive (`MVal_recurrence_le`) and step-1 (`MVal_one_le_sharp`, `MVal_one_le`) potential bounds | App. A (Lemma 31, Eqs. (22)–(23)) |
| `Papers.arxiv_2101_05471.StochasticLemmas` | Cumulative potential and normalized gradient sum bounds, expected uniform gradient norm bound | §3.1, App. A (Lemmas 5–6, 33–36) |
| `Papers.arxiv_2101_05471.GenericAdam` | Uniform index `τ` product measure bridge, `convergence_in_expectation`, `boundT_*`, `sufficient_condition_convergence`, `poly_setting_convergence` (AdaEMA, AdamNC, RMSProp), `practical_adam_repaired`, `practical_adam_literal` | §3–§4, App. B–D (Theorem 2, Corollaries 7, 9, 10, 13, Remark 11) |
| `Papers.arxiv_2101_05471.MiniBatchLemmas` | `MiniBatchAssumptions.of_condIndepFun`, `toAdamAssumptions`, variance reduction (`σ² / s`), repaired normalized gradient sum bound | §4.1, App. E (Lemma 37, repaired Lemma 38) |
| `Papers.arxiv_2101_05471.MiniBatchAdam` | Mini-batch potential and root-sum gradient bounds, `minibatchtheorem_repaired`, `minibatchtheorem_eps_stationary`, `minibatchtheorem_asymptotic`, Algorithm 3 equivalence (`distributedAdamX_eq_miniBatchAdam`, `distributedAdam_minibatchtheorem`), 2D `CondIndepFun` witness | §4.1–§4.3, App. E–F (Theorem 17, Lemmas 19–20, 39–40, Proposition 22) |
| `Papers.arxiv_2101_05471.NonVacuity` | Unconditional 2D stochastic non-vacuity witness `genericAdam_poly_nonvacuity` for polynomial and sufficient-condition schedules | §3 (Theorem 2, Corollaries 9–10) |
| `Papers.arxiv_2101_05471.Counterexamples` | Explicit counterexamples to literal (A4) in Lemma 34, literal Lemma 38, and literal `constC5Literal` in Corollary 13 (`θ > 1`) | See `## Formalization Notes` |
