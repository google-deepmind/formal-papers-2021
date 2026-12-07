# Keyless Authentication for AWGN Channels (`arXiv:2111.06386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric Graves, Allison Beemer, Jörg Kliewer, Oliver Kosut, and Paul Yu,
*"Keyless Authentication for AWGN Channels"* (`main.tex`,
`arXiv:2111.06386`).

## Scope

Every mathematical definition, construction, lemma, theorem, corollary, channel model (`fig:chan`),
and repaired code-modification guarantee in the paper—including the random-coding Shannon AWGN
achievability and weak converse needed for the capacity theorem `thm:cap`—is formalized and
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axioms and zero `sorry`s.

Nine statement and proof discrepancies in the source text were identified, verified via concrete
counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_06386/ErrataCounterexamples.lean) (also under standard
Lean axioms), and repaired cleanly in the formalization so that all asymptotic and capacity
theorems hold unconditionally under standard Lean axioms; see [Formalization Notes](#formalization-notes). Sections
`sec:futures` (*Discussion & Future Directions*) and `sec:con` (*Conclusion*) of `main.tex`
contain informal commentary and open problems without formal claims.

## Source & Attribution

- **Title**: *Keyless Authentication for AWGN Channels*
- **Author(s)**: Eric Graves, Allison Beemer, Jörg Kliewer, Oliver Kosut, Paul Yu
- **Copyright**: Copyright © 2023 Eric Graves, Allison Beemer, Jörg Kliewer, Oliver Kosut, Paul Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06386 (`arXiv:2111.06386v1`); DOI: https://doi.org/10.1109/tit.2022.3205886; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations lie in `namespace Papers.arxiv_2111_06386` across the modules in
[`Papers/arxiv_2111_06386/`](Papers/arxiv_2111_06386/):

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2111_06386/Defs.lean) | `sec:notation`, `sec:model` (`fig:chan`), `sec:opparam` (`def:rate`–`def:cap`), `def:overlay`, `code:addnoise`, `code:decimate` | `binaryMutualInfo` (via `InformationTheory.binaryKLDiv`), `StochasticCode`, `DeterministicCode`, `codeRate`, `codePower`, `codeErrorProb`, `targetedFalseAuthProb`, `falseAuthProb`, `IsAchievableAuthRate`, `authenticatedCapacity`, `IsOverlayCode`, `IsUniformOverlayCode`, `addNoiseCode`, `decimateCode` |
| [`GaussianLemmas.lean`](Papers/arxiv_2111_06386/GaussianLemmas.lean) | `app:1stcode` (`lem:hoeffck`, `calc:gauss`, `lem:replace25`, `lem:iwish`), `app:2ndcode` (`lem:onade`, `lem:hoeffwo`, `cor:dcutting`) | `stdNormalCDF_neg_le`, `chiSq_upper_tail`, `chiSq_lower_tail`, `gaussian_posterior_integral`, `gaussian_shifted_ball_le`, `heteroGaussian_lower_tail` (repaired), `gaussian_grid_approx` (repaired), `hoeffding_without_replacement`, `hoeffding_without_replacement_bounded` |
| [`GaussianPosterior.lean`](Papers/arxiv_2111_06386/GaussianPosterior.lean) | `app:1stcode` (`main.tex:2063-2124`), `app:2ndcode` (`main.tex:2231-2242`) | `heteroGaussian_conv_heteroGaussian`, `heteroGaussian_posterior_integral_nonneg`, `heteroGaussian_prod_posterior_le_sup`, `residualAdvVar_mono`, `overlayNextLevel_mem_and_gt` |
| [`OverlayCodes.lean`](Papers/arxiv_2111_06386/OverlayCodes.lean) | `sec:results` (`thm:codevid19`, `cor:wedontwantthemtogetofftheshipbecausethatmaydoubleournumbers`), `app:codevid19` (`cc:overlay`, `app:ex`, `lem:tec_codevid19`) | `binaryMutualInfo_eq_entropy` (via `Real.binEntropy`), `hypergeometric_neg_log_bound`, `overlayCodeConstruction`, `exampleOverlayCode_isOverlayCode`, `exists_overlayCode`, `exists_overlayCode_eventually` |
| [`AddNoiseTargeted.lean`](Papers/arxiv_2111_06386/AddNoiseTargeted.lean) | `app:1stcode` (`main.tex:1898-2124`) | `addNoiseCode_rate`, `addNoiseDecoder_heteroGaussian_shift_prob_le`, `addNoiseCode_targetedFalseAuthProb_le`, `codewordPower_addNoiseCode`, `addNoiseEncoder_conv_iidGaussian` |
| [`AddNoiseConcentration.lean`](Papers/arxiv_2111_06386/AddNoiseConcentration.lean) | `app:1stcode` (`main.tex:1900-2040`) | `addNoiseModification_badQuad_le`, `addNoiseModification_badCross_le`, `addNoiseModification_badErr_le`, `addNoiseCode_errorProb_le` |
| [`AddNoiseModification.lean`](Papers/arxiv_2111_06386/AddNoiseModification.lean) | `app:gen` (`thm:1stcode`), `app:1stcode` | `addNoiseCode_power_le`, `addNoiseModification_nonasymptotic` |
| [`AddNoiseAsymptotic.lean`](Papers/arxiv_2111_06386/AddNoiseAsymptotic.lean) | `sec:results` (`cor:1stcode`) | `card_uniformOverlayLevels`, `uniformOverlayLevels_subset_Ico`, `addNoiseModification_asymptotic` (repaired), `addNoiseModification_asymptotic_exists` |
| [`DecimationDetector.lean`](Papers/arxiv_2111_06386/DecimationDetector.lean) | `code:addnoise`, `code:decimate` (`main.tex:1233-1269`), `app:2ndcode` (`main.tex:2313-2401`) | `addNoiseDetectorFull`, `addNoiseDecoderFull`, `addNoiseCodeFull`, `decimateCodeFull`, `addNoisePowerBound`, `decimationGridBoundRepaired`, `encoder_add_shift_abs_le`, `addNoiseShiftMeasure_good_set_ge` |
| [`DecimationModification.lean`](Papers/arxiv_2111_06386/DecimationModification.lean) | `app:gen` (`thm:2ndcode`), `app:2ndcode` (`main.tex:2223-2505`) | `decimationModification_good_subsets_ge`, `decimationModification_nonasymptotic` (repaired), `exists_decimateCodeFull` |
| [`DecimationAsymptotic.lean`](Papers/arxiv_2111_06386/DecimationAsymptotic.lean) | `sec:results` (`main.tex:608`, `code:decimate_alt`, `cor:2ndcode`) | `overlayCode_embed`, `overlayCode_restrict`, `targetedAuthExponentParam_le_div_add`, `decimationModification_asymptotic_eventually` (repaired), `decimationModification_asymptotic_exists` |
| [`AwgnPairwiseBound.lean`](Papers/arxiv_2111_06386/AwgnPairwiseBound.lean) | `sec:opparam` (`main.tex:552-557`), `app:cap` (`main.tex:2514-2522`) | `awgnChannelCapacity`, `concaveOn_awgnChannelCapacity`, `pairwise_error_prob_le`, `randomCodebookMeasure`, `awgnDecode`, `expected_codeword_score_le` |
| [`AwgnAchievability.lean`](Papers/arxiv_2111_06386/AwgnAchievability.lean) | `app:cap` (`main.tex:2514-2522`) | `awgn_shannon_achievability_uniform_noise`, `awgn_shannon_achievability_bounded_rate`, `awgn_shannon_achievability` |
| [`AwgnConverse.lean`](Papers/arxiv_2111_06386/AwgnConverse.lean) | `sec:opparam` (`main.tex:552-557`), `app:cap` (`main.tex:2553`) | `awgnKernel_comp_eq_conv` (using `InformationTheory.awgnKernel`), `channelMutualInfo_awgnKernel_le`, `nonasymp_fano_awgn_bound`, `awgn_shannon_converse` |
| [`AuthenticatedCapacity.lean`](Papers/arxiv_2111_06386/AuthenticatedCapacity.lean) | `sec:opparam` (`main.tex:468-478`, `remark:iwonderifthiswill work`), `remark:alwayson`, `sec:results` (`thm:cap`), `app:cap` (`main.tex:2507-2569`) | `adversaryFalseAuthEventProb_eq_sum`, `targetedFalseAuthProb_le_falseAuthProb`, `impersonation_eq_adversaryFalseAuthEventProb`, `impersonation_le_falseAuthProb`, `isAchievableAuthRate_le_awgnChannelCapacity`, `isAchievableAuthRate_of_lt_awgnChannelCapacity`, `falseAuthProb_ge_one_sub_codeErrorProb_of_rhoAdv_zero`, `not_isAchievableAuthRate_of_pos_of_rhoAdv_zero`, `authenticatedCapacity_eq`, `authenticatedCapacity_eq_log` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2111_06386/ErrataCounterexamples.lean) | Discrepancies in `main.tex:601`, `738`, `808`, `931`, `1258`, `1293`, `1840`, `2139`, `2341`, `2371`, `2386` | `counterexample_lem_iwish_direction`, `counterexample_cor_1stcode_trivial_rate`, `counterexample_decimate_theta_and_rate_subscript`, `counterexample_thm_2ndcode_error_exponent`, `counterexample_decimate_shift_exceeds_power_bound`, `counterexample_cor_2ndcode_slow_rate`, `counterexample_cor_2ndcode_log_schedule`, `counterexample_addnoise_omits_unit_level`, `counterexample_lem_onade_small_c`, `counterexample_uniformOverlay_card_mismatch` |

## Verification

On a clean build, all modules compile and pass linter, module-system, and axiom checks:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2111_06386'
```

## Formalization Notes

This document records the statement and proof discrepancies identified while formalizing
Eric Graves, Allison Beemer, Jörg Kliewer, Oliver Kosut, and Paul Yu, *"Keyless
Authentication for AWGN Channels"* (`main.tex`,
`arXiv:2111.06386`; DOI `https://doi.org/10.1109/tit.2022.3205886`).

Every item below has a concrete counterexample verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2111_06386/ErrataCounterexamples.lean`](Papers/arxiv_2111_06386/ErrataCounterexamples.lean), together with
the exact repaired definitions and theorems used to complete the formalization.

In addition, [`Defs.lean`](Papers/arxiv_2111_06386/Defs.lean) includes standard Lean/Mathlib
measure-theoretic domain guards: adversary policies `Z` in `targetedFalseAuthProb` and
`falseAuthProb` are restricted to Borel-measurable maps (`Measurable Z`), and
`IsAchievableAuthRate` (`def:cap`) requires finite nonempty discrete message alphabets
(`Fintype`, `Nonempty`, `MeasurableSingletonClass`), eventual coordinatewise second-moment
integrability (`Integrable`), and upper-boundedness of `codePower` (`Filter.IsBoundedUnder`) so
Bochner integrals and `ℝ`-valued `Filter.limsup` match their textbook meanings without
totalization artifacts.

---

### 1. Inverted variance-count inequality in Lemma `lem:iwish` (`main.tex:1838-1844`)

- **Source text**: Lemma `lem:iwish` (`main.tex`, line 1840)
  assumes $\tau_i \ge \alpha > 0$, $\beta \ge \alpha$, positive $b, c, \gamma$, and
  $$\gamma \le \frac{1}{n} \left|\{i \in \{1,\dots,n\} \mid \tau_i < \beta\}\right|,$$
  and claims
  $$\Pr\!\left(\sum_{i=1}^n G_{\boldsymbol{\tau},i}^2 \le n(1+c)b\right) \le e^{-\frac{1}{8} n\gamma \lambda^2} + e^{-\frac{1}{8} n(1-\gamma)\lambda^2}, \qquad \lambda = \max\!\left(0, 1 - \frac{(1+c)b}{\gamma\alpha + (1-\gamma)\beta}\right).$$
- **Discrepancy**: The inequality direction is inverted. The proof (`main.tex:1846-1848`, `1869`)
  selects $\mathcal{B} \subseteq \{i \mid \tau_i < \beta\}$ of size $n\gamma$ and needs
  $\beta \le \tau_i$ on $\overline{\mathcal{B}}$, which instead requires
  $|\{i \mid \tau_i < \beta\}| \le n\gamma$ (and hence $|\{i \mid \tau_i \ge \beta\}| \ge n(1-\gamma)$).
  Allowing all coordinates to satisfy $\tau_i < \beta$ satisfies the printed condition for every
  $\gamma \in (0, 1)$ while falsifying the bound.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_lem_iwish_direction` (witness
  $n = 100$, $\alpha = 1$, $\beta = 100$, $\tau_i = 1$, $\gamma = 1/2$, $b = c = 1$, where
  $\lambda = 97/101$ and the printed exponential sum is strictly less than $1/2$, while Markov's
  inequality gives $\Pr(\sum G_i^2 \le 200) \ge 1/2$).
- **Repair**: `Papers.arxiv_2111_06386.heteroGaussian_lower_tail`
  (`Papers/arxiv_2111_06386/GaussianLemmas.lean`) assumes
  $|\{i \mid \tau_i < \beta\}| \le \gamma n$ (matching the usage in `thm:1stcode`, where
  $|\mathcal{I}_k(m') \cap \mathcal{I}_k(m)| \le \gamma \ell$).

---

### 2. Missing positive rate lower bound and $n\rho_\Delta^2 \to \infty$ in Corollary `cor:1stcode` (`main.tex:789-817`)

- **Source text**: Corollary `cor:1stcode` (`main.tex`, lines
  789–817) quantifies over deterministic and uniform overlay codes $\mathcal{H} = (\mathbf{x}: \mathcal{M} \to \mathbb{R}^n, \hat m)$
  and asserts on lines 808 and 813 that
  $$\varepsilon_{\mathcal{J}}(\rho_{\mathrm{Dec}}) \le \varepsilon_{\mathcal{H}}(\rho_{\mathrm{Dec}} + \rho_\Delta) + e^{-O(n\delta^2)}, \qquad \alpha^*_{\mathcal{J}}(\rho_{\mathrm{Dec}}, \rho_{\mathrm{Adv}}) \le e^{-O(n\rho_\Delta^2)}.$$
- **Discrepancy**:
  1. Theorem `thm:1stcode` (`main.tex:1204`) contributes the term
     $\sqrt{\frac{n}{2} e^{-n r_{\mathcal{H}}}}$ to $\varepsilon_{\mathcal{J}}(\rho_{\mathrm{Dec}})$.
     Merely requiring $0 < r_{\mathcal{H}}$ (`def:overlay`) is insufficient: the genuine positive-rate
     uniform overlay family $|\mathcal{M}| = 2$, $n = 2(k+1)$, $L = 1$, $\gamma = 3/4$ has
     $r_{\mathcal{H}} = \frac{\log 2}{n} > 0$, yet $\sqrt{\frac{n}{2} e^{-n r_{\mathcal{H}}}} = \sqrt{(k+1)/2} \to \infty$
     as $n \to \infty$. A uniform positive rate lower bound $0 < r_0 \le r_{\mathcal{H}_n}$ (eventually,
     together with bounded envelopes $r_{\mathcal{H}_n} \le \bar{r}$, $\omega_{\mathcal{H}_n} \le \bar{\omega}$,
     and $1 \le L$) is required.
  2. Absorbing the factor $2$ in $2 e^{-c_3 n\rho_\Delta^2}$ from `thm:1stcode` into
     $e^{-O(n\rho_\Delta^2)}$ requires $n\rho_\Delta^2 \to \infty$; for $\rho_\Delta(n) = (n+1)^{-1}$,
     $2 e^{-c_3 n \rho_\Delta^2} \to 2 > e^{-c n \rho_\Delta^2}$ for all $c, c_3 > 0$.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_cor_1stcode_trivial_rate`.
- **Repair**: `Papers.arxiv_2111_06386.addNoiseModification_asymptotic`
  (`Papers/arxiv_2111_06386/AddNoiseAsymptotic.lean`) includes the eventual uniform positive rate
  lower bound $0 < r_0 \le r_{\mathcal{H}_n}$ (together with $r_{\mathcal{H}_n} \le \bar{r}$,
  $\omega_{\mathcal{H}_n} \le \bar{\omega}$, $1 \le L$, and $n \rho_{\Delta,n}^2 \to \infty$),
  proving both the explicit $1 - (2 + \sqrt{2/\pi}) e^{-n}$ high-probability bound over
  `addNoiseShiftMeasure` and convergence to $1$ (`addNoiseModification_asymptotic_exists` extracts
  an existential realization $t$).

---

### 3. Omission of the unit-level set $\mathcal{I}_1$ in `code:addnoise` (`main.tex:738`, `2371`)

- **Source text**: Code Modification `code:addnoise` (`main.tex`,
  line 738) defines the modified decoder $\hat m'(\mathbf{y})$ by checking
  $$\sum_{i \in \mathcal{I}_k} \frac{[y_i - t_i(\hat m(\mathbf{y})) - x_i(\hat m(\mathbf{y}))]^2}{k^2\rho_\Delta + \rho_{\mathrm{Dec}}} \le \ell(1+\delta) \qquad \forall k \in \mathcal{K},$$
  where $\mathcal{K} \subset [0, 1)$, omitting the remainder level $k = 1$ ($\mathcal{I}_1 = \{i \mid f_i(\hat m(\mathbf{y})) = 1\}$).
  In the proof of Theorem `thm:2ndcode`, Equation `eq:2ndcode:pac` (`main.tex:2371`) asserts that
  $\hat m'(\mathbf{G}_{\boldsymbol{\tau}(m)} + \boldsymbol{\mu}) = c$ implies
  $|G_{\boldsymbol{\tau}(m),i} + \mu_i - x_i(c) - t_i(c)| \le \sqrt{\ell(1+\delta)(f_i^2(c)\rho_\Delta + \rho_{\mathrm{Dec}})}$
  for every coordinate $i \in \{1,\dots,n\}$, including coordinates with $f_i(c) = 1$.
- **Discrepancy**: For coordinates with $f_i(c) = 1$, the printed detector imposes no constraint,
  so $\hat m'(\mathbf{y}) = c$ can occur while violating `eq:2ndcode:pac` by an arbitrary amount.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_addnoise_omits_unit_level`
  constructs a deterministic code and valid $(r, \{0\}, 3/4)$-overlay code where
  $f_0(1) = 1$, the printed `addNoiseDecoder` accepts a shifted vector violating `eq:2ndcode:pac`,
  and the repaired `addNoiseDecoderFull` rejects it.
- **Repair**: `Papers.arxiv_2111_06386.addNoiseDetectorFull`, `addNoiseDecoderFull`,
  `addNoiseCodeFull`, and `decimateCodeFull` (`Papers/arxiv_2111_06386/DecimationDetector.lean`)
  additionally check $\mathcal{I}_1(\hat m(\mathbf{y}))$ with threshold
  $|\mathcal{I}_1(\hat m(\mathbf{y}))|(1+\delta)$ (accounting for $|\mathcal{I}_1| = n - |\mathcal{K}|\ell$,
  which may exceed $\ell$ when $|\tilde{\mathcal{K}}| \nmid n$). Checking all $|\tilde{\mathcal{K}}| = |\mathcal{K}| + 1$
  levels yields the factor `(overlayExtendedLevels K).card` ($|\mathcal{K}| + 1$) in the union
  bound for `codeErrorProb` in `thm:2ndcode` (`decimationModification_nonasymptotic`,
  `exists_decimateCodeFull`).

---

### 4. Subscript mismatch for $\theta$ and $r$ in `code:decimate` (`main.tex:1258`, `2285`, `2333`)

- **Source text**: Code Modification `code:decimate` (`main.tex`,
  line 1258) prints
  $$\theta = \max\!\left(1, \sqrt{3n\left[\omega_{\mathcal{K}} + (\rho_\Delta + \rho_{\mathrm{Dec}})(1 + \delta + 2\lambda^2 + 2 r_{\mathcal{J}})\right]}\right),$$
  and Appendix `app:2ndcode` (`main.tex:2285`) writes $\omega_{\mathcal{K}}$ and $r_{\mathcal{H}}$,
  while lines 2333 and 2336 write $\varepsilon_{\mathcal{K}}$ in place of the Code Modification 1
  error $\varepsilon_{\mathcal{L}}$.
- **Discrepancy**: No code $\mathcal{K}$ or $\mathcal{J}$ exists when computing $\theta$ in
  `code:decimate` (where $\mathcal{K} \subset [0, 1)$ is the overlay level set and $\mathcal{J}$ is
  the output decimated code whose rate $r_{\mathcal{J}}$ is not yet defined and differs from $r_{\mathcal{H}}$
  and $r^\ddagger$). Using $r^\ddagger$ instead of $r_{\mathcal{H}}$ in $\theta$ strictly decreases
  $\theta$ and increases $e^{-nr}$.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_decimate_theta_and_rate_subscript`
  (witnessed on a genuinely feasible `(n, M, H, f)` satisfying `IsOverlayCode` and `hr_hyp`).
- **Repair**: `Papers.arxiv_2111_06386.decimationGridBoundRepaired`
  (`Papers/arxiv_2111_06386/DecimationDetector.lean`) evaluates $\theta$ using the input rate
  $r_{\mathcal{H}}$ and the Code Modification 1 power bound `addNoisePowerBound`.

---

### 5. Unbounded shift term $t_i(c)$ in `eq:2ndcode:mu1` (`main.tex:2386`)

- **Source text**: In Appendix `app:2ndcode` (`main.tex`, line 2386,
  Equation `eq:2ndcode:mu1`), the proof bounds
  $$x_i(c) + t_i(c) + \sqrt{\ell(1+\delta)(f_i^2(c)\rho_\Delta + \rho_{\mathrm{Dec}})} - \mu_i \le \sqrt{n\omega_{\mathcal{K}}} + \sqrt{\ell(1+\delta)(\rho_\Delta + \rho_{\mathrm{Dec}})} - \theta,$$
  justifying $x_i(c) + t_i(c) \le \sqrt{n\omega_{\mathcal{K}}}$ "due to the power constraint."
- **Discrepancy**: Even reading $\omega_{\mathcal{H}}$ (or $\omega_{\mathcal{L}}$) for
  $\omega_{\mathcal{K}}$, the shift vector $t_i(c)$ is drawn from
  $\mathcal{N}(0, (1 - f_i^2(c))\rho_\Delta)$ and is not bounded by the unperturbed code power
  $\omega_{\mathcal{H}}$; on a zero-power deterministic code `(n, M, H, f)` satisfying both
  `IsOverlayCode` and `thm:2ndcode`'s `hr_hyp`, $\omega_{\mathcal{H}} = 0$ and
  $x_i(c) + t_i(c) > \sqrt{n\omega_{\mathcal{H}}} = 0$ holds with probability at least $1/2$.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_decimate_shift_exceeds_power_bound`.
- **Repair**: Under Code Modification 1 (`thm:1stcode`), every coordinate satisfies
  $|x_i(c) + t_i(c)| \le \sqrt{n \cdot \mathrm{addNoisePowerBound}}$
  (`Papers.arxiv_2111_06386.encoder_add_shift_abs_le` in
  [`DecimationDetector.lean`](Papers/arxiv_2111_06386/DecimationDetector.lean)), because
  $\frac{1}{n}\sum_i ((x_i(c)+t_i(c))^2 + f_i^2(c)\rho_\Delta) = \mathbb{E}[\frac{1}{n}\sum_i X_i'(c)^2] \le \mathrm{addNoisePowerBound}$.
  Replacing $\omega_{\mathcal{K}}$ by `addNoisePowerBound` in `decimationGridBoundRepaired`
  makes the truncation argument valid.

---

### 6. Error-term rate exponent in Theorem `thm:2ndcode` (`main.tex:1293` vs. `line 2341`)

- **Source text**: Theorem `thm:2ndcode` (`main.tex`, line 1293)
  states
  $$\varepsilon_{\mathcal{J}}(\rho_{\mathrm{Dec}}) \le \varepsilon_{\mathcal{H}}(\rho_{\mathrm{Dec}} + \rho_\Delta) + \sqrt{2n e^{-n r_{\mathcal{H}}}} + |\mathcal{K}| e^{-\frac{1}{8}\ell\delta^2}.$$
- **Discrepancy**: In the proof (`main.tex:2339-2341`), the without-replacement Hoeffding
  concentration term from Lemma `lem:hoeffwo` for sampling $|\mathcal{M}^\ddagger| = \lfloor e^{n r^\ddagger}\rfloor$
  messages contributes $\sqrt{\frac{n}{2} e^{-n r^\ddagger}}$, giving
  $\sqrt{\frac{n}{2} e^{-n r_{\mathcal{H}}}} + \sqrt{\frac{n}{2} e^{-n r^\ddagger}} \le \sqrt{2n e^{-n r^\ddagger}}$
  (as printed on line 2341), rather than $\sqrt{2n e^{-n r_{\mathcal{H}}}}$. Because
  $r^\ddagger < r_{\mathcal{H}}$, the printed $\sqrt{2n e^{-n r_{\mathcal{H}}}}$ is strictly smaller
  than both $\sqrt{\frac{n}{2} e^{-n r_{\mathcal{H}}}} + \sqrt{\frac{n}{2} e^{-n r^\ddagger}}$
  and $\sqrt{2n e^{-n r^\ddagger}}$.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_thm_2ndcode_error_exponent`
  (witnessed on the same genuinely feasible `(n, M, H, f)` satisfying `IsOverlayCode` and `hr_hyp`).
- **Repair**: `Papers.arxiv_2111_06386.decimationModification_nonasymptotic` and
  `exists_decimateCodeFull` (`Papers/arxiv_2111_06386/DecimationModification.lean`) state the
  proved bound with $\sqrt{2n e^{-n r^\ddagger}}$ (and `(overlayExtendedLevels K).card * exp (-1/8 * ℓ * δ²)`).

---

### 7. Rate lower bound and blocklength–noise scaling in Corollary `cor:2ndcode` (`main.tex:928-948`)

- **Source text**: Corollary `cor:2ndcode` (`main.tex`, lines 928–948)
  assumes $r_{\mathcal{H}} = \Omega(n^{-1}\log n)$, $\rho_\Delta = o(1)$, and $\delta = o(\rho_\Delta)$,
  and claims $\varepsilon_{\mathcal{J}}(\rho_{\mathrm{Dec}}) \le \varepsilon_{\mathcal{H}}(\rho_{\mathrm{Dec}} + \rho_\Delta) + e^{-O(n\delta^2)}$
  and $\alpha_{\mathcal{J}}(\rho_{\mathrm{Dec}}, \rho_{\mathrm{Adv}}) \le e^{-O(n\rho_\Delta^2)}$.
- **Discrepancy**:
  1. The assumption $r_{\mathcal{H}} = \Omega(n^{-1}\log n)$ allows a genuine uniform overlay
     code family of size $\lfloor\sqrt{n}\rfloor$ with rate
     $r_{\mathcal{H}}(n) = \frac{\log\lfloor\sqrt{n}\rfloor}{n} \ge \frac{\log n}{4n}$,
     for which $\sqrt{2n e^{-n r_{\mathcal{H}}(n)}} \ge \sqrt{2\sqrt{n}} \to \infty$ as $n \to \infty$,
     and even with a larger constant $c_0 \frac{\log n}{n}$, the excess error decays only
     polynomially in $n$ rather than as $e^{-O(n\delta^2)}$ whenever $n\delta^2 \gg \log n$
     (as in `thm:cap`, `main.tex:1005-1006`).
  2. Absorbing the $2n$ prefactor in $(2n + \frac{1}{2\sqrt{n\rho_{\mathrm{Dec}}}}) e^{-\frac{1-\gamma}{8}\ell\lambda^2}$
     into $e^{-O(n\rho_\Delta^2)}$ requires $\log n = o(n\rho_\Delta^2)$ (which holds for the
     capacity proof's choice $\rho_\Delta = n^{-1/4}\log n$ on `main.tex:1006`, though not for
     arbitrary $\rho_\Delta = o(1)$ such as $\rho_\Delta(n) = (n+1)^{-1/2}$).
- **Counterexamples**: `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_slow_rate`
  (genuine `IsUniformOverlayCode` sequence with $\lfloor\sqrt{n}\rfloor$ messages) and
  `Papers.arxiv_2111_06386.counterexample_cor_2ndcode_log_schedule`
  ($\rho_\Delta(n) = (n+1)^{-1/2}$ violating $\log n = o(n\rho_\Delta^2)$).
- **Repair**: `Papers.arxiv_2111_06386.decimationModification_asymptotic_eventually`
  (`Papers/arxiv_2111_06386/DecimationAsymptotic.lean`) includes eventual
  $0 < r_0 \le r_{\mathcal{H}_n} \le \bar{r}$, $\omega_{\mathcal{H}_n} \le \bar{\omega}$, $1 \le L$,
  and $\log n / (n \rho_{\Delta,n}^2) \to 0$, proving the full two-stage high-probability bound
  ($1 - (2 + \sqrt{2/\pi}) e^{-n} \to 1$ over `addNoiseShiftMeasure` that at least a
  $1 - e^{-n} - e^{-n/2}$ fraction of $\beta_n$-element subsets $\mathcal{M}^\ddagger$ satisfy all
  asymptotic bounds). The existential companion `decimationModification_asymptotic_exists`
  supplies `(t, MDagger)` for the capacity achievability proof in Theorem `thm:cap`
  (`AuthenticatedCapacity.lean`).

---

### 8. Missing grid-existence condition $1 \le (b - a)c$ in Lemma `lem:onade` (`main.tex:2136-2149`)

- **Source text**: Lemma `lem:onade` (`main.tex`, line 2139)
  assumes $a < b$, $c > 0$, and $\rho_i > 0$ for all $i \in \{1,\dots,n\}$, and claims the
  existence of a finite grid $\mathcal{X}^\dagger$ of cardinality $\lfloor (b - a) c \rfloor^n$
  approximating every $\mathbf{x}^* \in [a, b]^n$ in total variation to within
  $c^{-1}\sqrt{\sum_i \frac{1}{2\rho_i}}$.
- **Discrepancy**: Whenever $(b - a)c < 1$, we have $\lfloor (b - a) c \rfloor^n = 0$, so
  $\mathcal{X}^\dagger = \emptyset$ and no grid point $\mathbf{x}^\dagger \in \mathcal{X}^\dagger$
  exists.
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_lem_onade_small_c`
  ($n = 1$, $a = 0$, $b = 1$, $c = 1/2$, $\rho \equiv 1$).
- **Repair**: `Papers.arxiv_2111_06386.gaussian_grid_approx`
  (`Papers/arxiv_2111_06386/GaussianLemmas.lean`) adds the hypothesis `1 ≤ (b - a) * c`
  (which holds for the large-$c$ regime used in `app:2ndcode`).

---

### 9. Uniform overlay endpoint mismatch in Definition `def:overlay` (`main.tex:601`)

- **Source text**: Definition `def:overlay` (`main.tex`, line 601)
  defines an $L$-level uniform overlay set via
  $$\mathcal{K} = \left\{0, |\tilde{\mathcal{K}}|^{-1}, 2|\tilde{\mathcal{K}}|^{-1}, \dots, 1 - |\tilde{\mathcal{K}}|^{-1}\right\}$$
  with $|\tilde{\mathcal{K}}| = L + 1$.
- **Discrepancy**: Since $|\tilde{\mathcal{K}}| = L + 1$, the printed upper endpoint is
  $1 - |\tilde{\mathcal{K}}|^{-1} = \frac{L}{L+1}$, so the grid
  $\{j / (L + 1) \mid 0 \le j \le L\}$ contains $L + 1$ points in $[0, 1)$ (making
  $|\tilde{\mathcal{K}}| = |\mathcal{K} \cup \{1\}| = L + 2 \neq L + 1$; e.g. at $L = 1$,
  $\{0, 1 - 2^{-1}\} = \{0, 1/2\}$ has cardinality $2$ rather than $1$). The intended upper
  endpoint of the $L$-element set is $\frac{L - 1}{L + 1} = 1 - 2|\tilde{\mathcal{K}}|^{-1}$
  (for $L \ge 1$).
- **Counterexample**: `Papers.arxiv_2111_06386.counterexample_uniformOverlay_card_mismatch`.
- **Repair**: `Papers.arxiv_2111_06386.uniformOverlayLevels`
  (`Papers/arxiv_2111_06386/Defs.lean`) defines
  `(Finset.range L).image fun j ↦ (j : ℝ) / (L + 1)`, i.e.
  $\{0, (L+1)^{-1}, \dots, (L-1)(L+1)^{-1}\}$ of exact cardinality $L$ (`card_uniformOverlayLevels`)
  and $|\tilde{\mathcal{K}}| = L + 1$.
