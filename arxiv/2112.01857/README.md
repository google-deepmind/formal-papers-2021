# `Papers/arxiv_2112_01857`: Synchrosqueezed Chirplet Transforms (`arXiv:2112.01857v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes the mathematical definitions, harmonic-analysis estimates, reassignment identities, repaired higher-order window bounds, single-component (`K = 1`) convergence theorem, and a constructive standard-Lean-axioms disproof (`Papers.arxiv_2112_01857.maintheorem_disproof`) of the literal multi-component (`K ≥ 2`) convergence claim of Theorem 1 (`arxiv.tex:568-581`) from Chen and Wu's paper on synchrosqueezed chirplet transforms (SCT), with all formal discrepancies documented in `## Formalization Notes`.

All declarations live strictly in `namespace Papers.arxiv_2112_01857` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

---

## Formalization Notes

The notes below record mathematical discrepancies identified in `arxiv.tex` (`arXiv:2112.01857v2`: Ziyu Chen and Hau-Tieng Wu, *Disentangling modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from theory to application*) during Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Multi-Component Asymptotic Claims (Omitting Strictly Dependent Results)

#### 1. Theorem 1 (`arxiv.tex:568-581`) and Multi-Component (`K ≥ 2`) Asymptotic Claims of Lemmas 7–8 (Appendix A.2, `arxiv.tex:1271-1275, 1411-1462`)

- **Statement in source**: Theorem 1 (`arxiv.tex:568-581`) asserts that for any $f \in \mathcal{A}_{\epsilon,\Delta}$ with $\sqrt{\Delta} = \epsilon^{-1}$ and any Schwartz window $g$ satisfying $\abs{\widecheck{(x^n g)}(\xi,\lambda)} \le G_n / \sqrt{\abs{\xi} + \abs{\lambda}}$ ($n=0,1,2$), provided $\epsilon$ is sufficiently small, $\abs{T_f^{(g)}(t,\xi,\lambda)} \le \epsilon^{1/6}$ outside $\bigcup_{k=1}^K Z_k$, and $\abs{\omega_f^{(g)} - \phi_k'(t)}, \abs{\mu_f^{(g)} - \phi_k''(t)} \le \epsilon^{1/6}$ inside $Z_k$ above the amplitude/log-derivative thresholds. In Appendix A.2 (`arxiv.tex:1271-1275, 1436-1441, 1461`), the proofs require $\epsilon \le (\sum_{k=1}^K E_{k,0}(t))^{-6/5}$ and $\epsilon \le (B_{k,1}(t)\abs{\partial_t T_f^{(g)}} + B_{k,2}(t)\abs{T_f^{(g)}})^{-3}$.
- **Why the literal claim fails for `K ≥ 2`**:
  1. For any $K \ge 2$, the well-separation inequality $\abs{\phi_k'(t) - \phi_l'(t)} + \abs{\phi_k''(t) - \phi_l''(t)} \ge 2\Delta$ forces $\max_k \norm{\phi_k'}_{L^\infty} \ge 2\Delta = 2\epsilon^{-2}$ (proved in `Papers.arxiv_2112_01857.max_supNorm_deriv_phi_ge_of_wellSeparated`): otherwise, keeping $\abs{\phi_k'(t) - \phi_l'(t)} \le M < 2\Delta$ forces $\abs{\phi_k''(t) - \phi_l''(t)} \ge 2\Delta - M > 0$ uniformly on $\mathbb{R}$, so integrating $\phi_k'' - \phi_l''$ over a long interval violates $\abs{\phi_k' - \phi_l'} \le M$.
  2. Consequently, $E_{k,0}(t) \ge \norm{\phi_k'}_{L^\infty} I_1 \ge 2 I_1 \epsilon^{-2}$, so $\epsilon (\sum_k E_{k,0}(t))^{6/5} \gtrsim \epsilon^{-7/5} \to +\infty$ as $\epsilon \to 0^+$: no signal in $\mathcal{A}_{\epsilon,\Delta}$ with $K \ge 2$ and $\sqrt{\Delta} = \epsilon^{-1}$ can satisfy `arxiv.tex:1273` for small $\epsilon$ (proved in `Papers.arxiv_2112_01857.not_exists_small_eps_of_two_comp`), and $\epsilon B_{k,1}(t), \epsilon B_{k,2}(t)$ similarly blow up as $\epsilon \to 0^+$.
  3. Worse, the off-zone bound itself fails: choosing $K=2$, $g_0(x) = e^{-\pi x^2}$, $\Delta = \epsilon^{-2}$, $M = 300\epsilon^{-5}$, $\phi_{0,1}(x) = M x \pm \Delta \sin x$ (with crossover instantaneous frequency at $t_0 = \pi/2$), $A_0(x) = 2 + \cos(2\pi\Delta \sin x) \in [1, 3]$, and $A_1(x) = 1/100$ produces a genuine well-separated superposition in $\mathcal{A}_{\epsilon,\Delta}$ for arbitrarily small $\epsilon > 0$ whose chirplet transform at $(t, \xi, \lambda) = (\pi, M, 0) \notin Z_0 \cup Z_1$ has $\abs{T_f^{(g_0)}(\pi, M, 0)} > 1/3 > \epsilon^{1/6}$.
- **Formalization**:
  - Standing-hypothesis non-vacuity with crossover instantaneous frequencies: `Papers.arxiv_2112_01857.exists_crossover_wellSeparatedICTSuperposition_and_window` (`Papers/arxiv_2112_01857/SctConvergence.lean`).
  - Constructive disproof of literal Theorem 1: `Papers.arxiv_2112_01857.maintheorem_disproof` (`Papers/arxiv_2112_01857/SctConvergence.lean`).
  - Structural obstructions: `Papers.arxiv_2112_01857.max_supNorm_deriv_phi_ge_of_wellSeparated` and `Papers.arxiv_2112_01857.not_exists_small_eps_of_two_comp`.
  - Sound single-component theorem (`K = 1`): `Papers.arxiv_2112_01857.maintheorem_single_component` with non-vacuity witness `Papers.arxiv_2112_01857.exists_single_component_ict_nonvacuous`.
  - Unconditional intermediate bounds of Lemmas 7–8 (Appendix A.2): `Papers.arxiv_2112_01857.norm_chirpRateReassign_sub_iteratedDeriv_two_le` and `Papers.arxiv_2112_01857.norm_freqReassign_sub_deriv_le`.
- **Downstream results not formalized (depend on `Theorem 1` / `Lemma 7`)**: the multi-component (`K ≥ 2`) $\epsilon \to 0^+$ asymptotic conclusions of Lemma 7 (Appendix A.2, `arxiv.tex:1411-1442`), Lemma 8 (Appendix A.2, `arxiv.tex:1444-1462`), and Theorem 1 (`arxiv.tex:568-581`) in the coupled regime $\sqrt{\Delta} = \epsilon^{-1}$.

---

### Repaired Discrepancies

#### 2. Definitions 5–6 and Proof of Lemma 3 (Appendix A.2, `arxiv.tex:536, 542, 555`, `arxiv.tex:1224-1225, 1343`)

- **Discrepancies**:
  1. Definition 5 (`arxiv.tex:536`) prints $A \in C^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$, whereas `arxiv.tex:542` explicitly requires $\abs{A''(x)} \le \epsilon \phi'(x)$ and `arxiv.tex:1343` differentiates $A$ twice to compute $A''(x)$.
  2. The separation condition for $\mathcal{A}_{\epsilon,\Delta}$ (`arxiv.tex:555`) and the first line of the proof of Lemma 3 (`arxiv.tex:1224-1225`) print $|\phi_k'(t) - \phi_l'(t)| + |\phi_k''(t) - \phi_k''(t)| \ge 2\Delta$, repeating the index $k$ in the second difference instead of $l$.
- **Repair & formalization**: `IsEpsICT` uses `ContDiff ℝ 2 A`, and `IsWellSeparatedICTSuperposition` / `resonantZone_disjoint` in `Papers/arxiv_2112_01857/IntrinsicChirpType.lean` use the intended cross-component separation $|\phi_k'(t) - \phi_l'(t)| + |\phi_k''(t) - \phi_l''(t)| \ge 2\Delta$ ($k \ne l$).

#### 3. Remark 2: Second Moment Formula of the Standard Gaussian Window (`arxiv.tex:601-602`)

- **Note**: In `arxiv.tex:601`, differentiating $\frac{1}{\sqrt{1+i\lambda}} e^{-\frac{\pi\xi^2}{1+i\lambda}}$ twice with respect to $\xi$ prints
  $$\widecheck{(x^2 g_0)}(\xi,\lambda) = \frac{-1}{4\pi^2} \frac{1}{\sqrt{1+i\lambda}}\left[\frac{4\pi^2\xi^2}{(1+i\lambda)^2} - \frac{2\pi\xi}{1+i\lambda}\right] e^{-\frac{\pi\xi^2}{1+i\lambda}},$$
  carrying an extraneous factor of $\xi$ in the second term $-\frac{2\pi\xi}{1+i\lambda}$ (propagating an extraneous $\abs{\xi}$ factor into `arxiv.tex:602`). The true second derivative has $-\frac{2\pi}{1+i\lambda}$, giving a nonzero value $\frac{1}{2\pi (1+i\lambda)^{3/2}}$ at $\xi = 0$, which still decays like $(1+\lambda^2)^{-3/4} \le C / \sqrt{\abs{\xi} + \abs{\lambda}}$ when $\xi = 0$ and $(0, \lambda) \ne (0, 0)$.
- **Repair & formalization**: `Papers.arxiv_2112_01857.ictWindowChirpTransform_gaussian_two`, `norm_ictWindowChirpTransform_gaussian_two_le`, and `exists_hasWindowDecay_gaussianWindow` in `Papers/arxiv_2112_01857/SctConvergence.lean` establish the exact formula and prove that `gaussianWindow one_pos` satisfies `HasWindowDecay`.

#### 4. Corollary 2: Missing Derivative Decay at Infinity (`arxiv.tex:611-617`)

- **Note**: Corollary 2 (`arxiv.tex:611-617`) assumes only $f \in C^{2n}(\mathbb{R}) \cap \mathcal{S}'(\mathbb{R})$ and $f \in L^1(\mathbb{R})$ with $g(x) = x^{2n} e^{-\pi \alpha x^2}$ ($n \ge 1$) and claims $\abs{T_f^{(g)}(t,\xi,\lambda)} \le C \lambda^{-(2n+1)/3}$. Because Proposition 5 (`arxiv.tex:360`) requires $f \in C_0^{2n}(\mathbb{R})$ (derivatives up to order $2n$ vanish as $\abs{x} \to \infty$), an $L^1 \cap C^{2n}$ signal whose derivatives spike along an infinite sequence of disjoint narrow bumps violates the decay rate.
- **Counterexample and formalization**:
  - `Papers.arxiv_2112_01857.corollary2_counterexample` (`Papers/arxiv_2112_01857/HigherOrderWindowDecay.lean`) constructs an explicit signal $f \in C^2(\mathbb{R}) \cap L^1(\mathbb{R})$ (hence in $\mathcal{S}'(\mathbb{R})$) with $g(x) = x^2 e^{-\pi x^2}$ violating $\abs{T_f^{(g)}(0, 0, \lambda)} \le C \lambda^{-1}$ for every $C > 0$.
  - `Papers.arxiv_2112_01857.norm_chirpletTransform_evenPowGaussian_le` (`Papers/arxiv_2112_01857/HigherOrderWindowDecay.lean`) proves the sharp $O(\lambda^{-(2n+1)/3})$ decay for all $t, \xi \in \mathbb{R}$ under the amended hypothesis $f \in C_0^{2n}(\mathbb{R}) \cap L^1(\mathbb{R})$ (`InC02n n f`).

#### 5. Proposition 6: Unbounded Crossover Deviation Without Separation Margin and Order-Growth Constant (`arxiv.tex:624-633`, `arxiv.tex:731`)

- **Note**:
  1. Proposition 6 (`arxiv.tex:624-633`) assumes only $\abs{\lambda - \lambda_1} < \abs{\lambda - \lambda_2}$ and asserts $\abs{\mu_f^{(g)}(t_0, \bar{\xi}, \lambda) - \lambda_1} \le c_\alpha r^{(n+1+(n\bmod 2))/4}$ with $c_\alpha$ depending only on $\alpha$ (where $r = (\alpha^2 + (\lambda - \lambda_1)^2) / (\alpha^2 + (\lambda - \lambda_2)^2)$). At $(t_0, \bar{\xi}, \lambda)$, the reassignment deviation equals $\Re((\lambda_2 - \lambda_1)\frac{w}{1+w})$, where $\abs{w} \to 1$ and $w \to -1$ when $\lambda \to (\lambda_1 + \lambda_2)/2$ at suitable $\alpha$, causing $1 + w \to 0$ and the left-hand side to blow up to $+\infty$ while the right-hand side stays bounded by $c_\alpha$.
  2. In the proof at `arxiv.tex:731`, the complex ratio $w$ carries a linear factor in the window order $m$ whenever $\lambda_1 = 0 \ne \lambda_2$ (specifically, at $\alpha = 1, \lambda_1 = 0, \lambda_2 = 1, \lambda = 0$, $\norm{w} = 2^{-(2m+3)/4}\sqrt{1 + 4m^2}$), so the prefactor is not bounded uniformly in $n = 2m$ without absorbing $O(m)$ into either an $(1+m)$ factor or a slightly smaller exponent.
- **Counterexample and formalization**:
  - Even (`n = 0`) and odd (`n = 1`) counterexamples at $\alpha = 1/\sqrt{3}, \lambda_1 = 0, \lambda_2 = 2, \lambda \to 1^-$: `Papers.arxiv_2112_01857.vanishorder_counterexample` and `Papers.arxiv_2112_01857.vanishorder_odd_counterexample` (`Papers/arxiv_2112_01857/WindowConcentrationOdd.lean`).
  - Exact $O(m)$ factor in `crossoverWeight` at $\lambda_1 = 0$: `Papers.arxiv_2112_01857.norm_crossoverWeight_at_zero_chirpRate` (`Papers/arxiv_2112_01857/WindowConcentrationOdd.lean`).
  - Amended bounds under strict margin $r \le \eta < 1$ and nonvanishing denominator `sctDenomM2 ≠ 0`: `Papers.arxiv_2112_01857.vanishorder_even_repaired`, `Papers.arxiv_2112_01857.vanishorder_even_uniform_repaired` (`Papers/arxiv_2112_01857/WindowConcentration.lean`), and `Papers.arxiv_2112_01857.vanishorder_odd_repaired`, `Papers.arxiv_2112_01857.vanishorder_odd_uniform_repaired` (`Papers/arxiv_2112_01857/WindowConcentrationOdd.lean`).

#### 6. Lemma 6 (Appendix A.2): Missing Absolute Values in $B_{k,2}(t)$ and Missing $\norm{\phi_k'}_{L^\infty}$ in $\Omega_2$ (`arxiv.tex:1329-1333`)

- **Note**: In `arxiv.tex:1329-1330`, $B_{k,2}(t)$ omits absolute values around $\phi_l''(t)$ and $\phi_k''(t)$ multiplying $F_{l,1}(t)$, and in `arxiv.tex:1333`, the last term of $\Omega_2$ writes $\pi(\norm{A_k'}_{L^\infty} + 2\pi \norm{\phi_k'}_{L^\infty}\norm{A_k}_{L^\infty})I_2$ instead of multiplying by $\norm{\phi_k'}_{L^\infty}$ from $\norm{\phi_k'''}_{L^\infty} \le \epsilon \norm{\phi_k'}_{L^\infty}$ (`arxiv.tex:1368-1369`, where $\norm{A_k' + 2\pi i \phi_k' A_k}_{L^\infty}$ is independent of the factor $\norm{\phi_k'''}_{L^\infty}$).
- **Repair & formalization**: `ictBoundB2`, `ictOmega2`, and `norm_iteratedDeriv_two_chirpletTransform_approx` in `Papers/arxiv_2112_01857/IntrinsicChirpTypeSecondDeriv.lean` include the absolute values around $\phi_l''(t), \phi_k''(t)$ and the $\norm{\phi_k'}_{L^\infty}$ factor in $\Omega_2$.

## Source & Attribution

- **Title**: *Disentangling modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from theory to application*
- **Author(s)**: Ziyu Chen, Hau-Tieng Wu
- **Copyright**: Copyright © 2021 Ziyu Chen, Hau-Tieng Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01857 (`arXiv:2112.01857v2`); DOI: https://doi.org/10.1016/j.acha.2022.08.004; Applied and Computational Harmonic Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Architecture

Root export module: [../arxiv-2112.01857.lean](Papers/arxiv_2112_01857/)

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [ChirpletTransform.lean](Papers/arxiv_2112_01857/ChirpletTransform.lean) | Sec. 2.1 (Defs 1–2, Eq. 1, Lemma 1 / App. A.1) | `chirpletAtom`, `chirpletTransform`, `tfcRepresentation`, `tfRepresentationCT`, `chirpletTransform_linearChirp_gaussian`, `slow_decay_chirpletTransform_linearChirp` |
| [ChirpTransform.lean](Papers/arxiv_2112_01857/ChirpTransform.lean) | Sec. 2.2 (Def 3, Lemma 2, Props 1–4, Cor 1) | `chirpTransform`, `improperChirpIic`, `InW011`, `norm_chirpTransform_le_of_inW011`, `uniformContinuous_chirpTransform`, `hasDerivAt_chirpTransform`, `not_isWeakType_chirpTransform`, `not_isWeakType_two_two_chirpTransform` |
| [HigherOrderDecay.lean](Papers/arxiv_2112_01857/HigherOrderDecay.lean) | Sec. 2.2 (Prop 5) | `InC02n`, `exists_bound_and_tendsto_of_inC02n`, `norm_chirpTransform_le_of_vanish_origin` |
| [HigherOrderWindowDecay.lean](Papers/arxiv_2112_01857/HigherOrderWindowDecay.lean) | Sec. 3.3 (Cor 2 + counterexample) | `evenPowGaussianWindow`, `norm_chirpletTransform_evenPowGaussian_le`, `corollary2_counterexample` |
| [SctAlgorithm.lean](Papers/arxiv_2112_01857/SctAlgorithm.lean) | Sec. 3 (Eqs. 2–5, Def 4, M₁/M₂ formulas) | `mulXSchwartz`, `hasDerivAt_chirpletTransform_xi`, `hasDerivAt_chirpletTransform_t`, `chirpRateReassign`, `freqReassign`, `chirpRateReassign_eq_derivativeFree`, `freqReassign_eq_derivativeFree`, `sctTransform`, `tfRepresentationSCT` |
| [SctReconstruction.lean](Papers/arxiv_2112_01857/SctReconstruction.lean) | Sec. 3 Rmk 1, Sec. 3.3, Sec. 3.4, Sec. 4 | `stftTransform_integrable_eq_gabor_stftFun`, `sst1Transform`, `sst2Transform`, `chirpletMixingMatrix`, `sctModeReconstruct`, `gaussianAffinityMatrix`, `discreteSct`, `inverseSctSet` |
| [IntrinsicChirpType.lean](Papers/arxiv_2112_01857/IntrinsicChirpType.lean) | Sec. 3.1 (Defs 5–6, Eq. 7) & App. A.2 (Lemmas 3–4) | `IsEpsICT`, `IsWellSeparatedICTSuperposition`, `HasWindowDecay`, `resonantZone_disjoint`, `ictErrorE`, `norm_chirpletTransform_ictComponent_off_zone`, `norm_chirpletTransform_ictSuperposition_sub_component` |
| [IntrinsicChirpTypeFirstDeriv.lean](Papers/arxiv_2112_01857/IntrinsicChirpTypeFirstDeriv.lean) | App. A.2 (Lemma 5) | `hasDerivAt_chirpletTransform_ictComponent_t`, `ictBoundB1`, `norm_deriv_t_chirpletTransform_approx` |
| [IntrinsicChirpTypeSecondDeriv.lean](Papers/arxiv_2112_01857/IntrinsicChirpTypeSecondDeriv.lean) | App. A.2 (Lemma 6 + uniform bounds) | `ictBoundF`, `ictOmega2`, `ictBoundB2`, `norm_iteratedDeriv_two_chirpletTransform_approx`, `norm_chirpletTransform_ictSuperposition_bdd`, `norm_deriv_t_chirpletTransform_ictSuperposition_bdd` |
| [WindowConcentration.lean](Papers/arxiv_2112_01857/WindowConcentration.lean) | Sec. 3.3 (Prop 6, even orders) | `powGaussianWindow`, `chirpletTransform_linearChirp_powGaussian_closed`, `crossoverWeight`, `crossover_chirpRateReassign_evenPowGaussian`, `vanishorder_even_repaired`, `vanishorder_even_uniform_repaired` |
| [WindowConcentrationOdd.lean](Papers/arxiv_2112_01857/WindowConcentrationOdd.lean) | Sec. 3.3 (Prop 6, odd orders + counterexamples) | `oddCrossoverWeight`, `crossover_chirpRateReassign_oddPowGaussian`, `vanishorder_odd_repaired`, `vanishorder_odd_uniform_repaired`, `vanishorder_counterexample`, `vanishorder_odd_counterexample`, `norm_crossoverWeight_at_zero_chirpRate` |
| [SctConvergence.lean](Papers/arxiv_2112_01857/SctConvergence.lean) | Sec. 3.1 (Rmk 2, Thm 1) & App. A.2 (Lemmas 7–8) | `exists_hasWindowDecay_gaussianWindow`, `norm_chirpRateReassign_sub_iteratedDeriv_two_le`, `norm_freqReassign_sub_deriv_le`, `maintheorem_single_component`, `exists_single_component_ict_nonvacuous`, `exists_crossover_wellSeparatedICTSuperposition_and_window`, `maintheorem_disproof` |

Section 5 of `arxiv.tex` (`arxiv.tex:855-1208`) consists of numerical experiments, grayscale TFC plots, and MATLAB implementation experiments using the discrete SCT and inverse SCT neighborhood set `Q_{ε₁, ε₂}` (formalized in [SctReconstruction.lean](Papers/arxiv_2112_01857/SctReconstruction.lean) as `discreteSct` and `inverseSctSet`).
