# Near-Field Wideband Beamforming for Extremely Large Antenna Arrays

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mingyao Cui and Linglong Dai**, *"Near-Field Wideband Beamforming for
Extremely Large Antenna Arrays"*, `arXiv:2109.10054v4`.

## Formalization Notes

This document records minor typographical, statement, and domain-guard discrepancies identified
in the compiled source of Mingyao Cui and Linglong Dai, *"Near-Field Wideband Beamforming for
Extremely Large Antenna Arrays"*, `arXiv:2109.10054v4` (`THz_NF_BF_maintext_double.tex`). Every
discrepancy below is backed by a public counterexample theorem or exact witness proved under
standard Lean axioms inside `namespace Papers.arxiv_2109_10054` together with the corresponding
amended statement.

---

### 1. Lemma 3: Threshold Equation for $\beta_\Delta$ ($G(\beta_\Delta) = 1 - \Delta$ vs. $G(\beta_\Delta) = \Delta$)

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section IV (*Effective Rayleigh Distance*),
  Lemma 3 (lines 1667–1680) and the illustrative paragraph at lines 1770–1775
  (`arXiv:2109.10054v4`).
- **Source statement vs. proof**:
  In Section IV, the beamforming gain loss is defined as $1 - \mu(r, \theta)$ and the effective
  Rayleigh distance $R_{\mathrm{eff}}$ is defined as the boundary where
  $1 - \mu(R_{\mathrm{eff}}, \theta) = \Delta$ for a given gain-loss threshold $\Delta$. In the
  proof of Lemma 3 (lines 1740–1748), the authors write $\mu(r, \theta) = G(\beta)$ where
  $$G(\beta) = \frac{1}{\beta}\left|\int_0^{\beta} e^{-j\frac{1}{2}\pi t^2}\,\mathrm{d}t\right|,
  \qquad \beta = \sqrt{\frac{D^2 \cos^2\theta}{2 \lambda_c r}},$$
  and explicitly state at line 1747:
  > *"Therefore, to make the beamforming gain loss $1 - \mu(r, \theta) = 1 - G(\beta)$ larger than
  > the threshold $\Delta$, we need $\beta \ge \beta_\Delta$, where $G(\beta_\Delta) = 1 - \Delta$."*

  However, in the displayed statement of Lemma 3 (line 1679) and in the numerical example text
  (line 1773), the term $1 -$ is omitted and the equation for $\beta_\Delta$ is printed as
  $$\frac{1}{\beta_\Delta}\left|\int_0^{\beta_\Delta} e^{-j\frac{1}{2}\pi t^2}\,\mathrm{d}t\right| = \Delta$$
  (and $= 0.05$ for $\Delta = 5\%$ at line 1773, where the reported numerical root
  $\beta_\Delta = 0.8257$ and coefficient $C_\Delta = \frac{1}{4\beta_\Delta^2} \approx 0.367$ are in
  fact the root and coefficient for $G(\beta_\Delta) = 1 - \Delta = 0.95$).
- **Counterexamples in Lean 4** (`Papers/arxiv_2109_10054/EffectiveRayleighDistance.lean`):
  1. `Papers.arxiv_2109_10054.errata_lemma3_literal_boundary_loss` proves that if $\beta_\Delta > 0$
     satisfies the literal printed equation `fresnelGain β_Δ = Δ`, then at
     $r = R_{\mathrm{eff}} = C_\Delta \cos^2\theta \frac{2 D^2}{\lambda_c}$ the beamforming gain
     loss evaluates to $1 - G(\beta(R_{\mathrm{eff}}, \theta)) = 1 - \Delta$, which differs from
     $\Delta$ whenever $\Delta \ne \frac{1}{2}$ and satisfies
     $1 - G(\beta(R_{\mathrm{eff}}, \theta)) < \Delta$ whenever $\Delta > \frac{1}{2}$.
  2. `Papers.arxiv_2109_10054.errata_lemma3_benchmark_beta_ne_delta` proves on the Fresnel
     integral carrier `fresnelGain` that at the paper's benchmark value
     $\beta_\Delta = 0.8257 = \frac{8257}{10000}$ for $\Delta = 5\% = \frac{5}{100}$,
     $\mathrm{fresnelGain}(0.8257) \ge \frac{1}{2} > \frac{5}{100}$, so
     $\mathrm{fresnelGain}(0.8257) \ne 0.05$.
- **Amended statements in Lean 4**:
  `Papers.arxiv_2109_10054.lemma3_effectiveRayleighDistance` (`EffectiveRayleighDistance.lean`)
  and `Papers.arxiv_2109_10054.lemma3_effectiveRayleighDistance_exists` (`FresnelBounds.lean`)
  use the proof's threshold equation $G(\beta_\Delta) = 1 - \Delta$.

---

### 2. Lemma 3: Cornu-Spiral Non-Monotonicity of $G(\beta)$ and Choice of Root $\beta_\Delta$

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section IV, Lemma 3 (lines 1667–1680) and
  its proof (lines 1740–1756, referencing Fig. 7) (`arXiv:2109.10054v4`).
- **Note**:
  In the proof of Lemma 3 (lines 1740–1747), the authors note that $G(\beta)$ exhibits a downward
  trend and infer that $1 - G(\beta) \ge \Delta$ holds for all $\beta \ge \beta_\Delta$ whenever
  $\beta_\Delta$ solves $G(\beta_\Delta) = 1 - \Delta$. Because the Fresnel integral traces the
  Cornu spiral, $G(\beta)$ is not globally antitone on $(0, \infty)$: it oscillates as it decays
  to $0$ (in particular $G(2) \approx 0.2985 < 0.3611 \approx G(\sqrt{5})$). Consequently, for
  thresholds $\Delta$ where $G(\beta) = 1 - \Delta$ has multiple roots, choosing an arbitrary root
  $\beta_\Delta$ without the tail-dominance property
  $\forall \beta \ge \beta_\Delta,\, G(\beta) \le G(\beta_\Delta)$ (satisfied automatically by
  the largest root $\beta_\Delta = \sup\{\beta \ge 0 \mid G(\beta) \ge 1 - \Delta\}$) does not
  guarantee $1 - G(\beta(r, \theta)) \ge \Delta$ for all $0 < r \le R_{\mathrm{eff}}$.
- **Counterexamples in Lean 4** (`Papers/arxiv_2109_10054/FresnelBounds.lean`):
  1. `Papers.arxiv_2109_10054.errata_lemma3_fresnelGain_not_antitone` proves
     `fresnelGain 2 < fresnelGain (Real.sqrt 5)`.
  2. `Papers.arxiv_2109_10054.errata_lemma3_root_without_hmono_fails` proves that at
     $\beta_\Delta = 2$ and $\Delta = 1 - G(2) \in (0, 1)$, for every $D > 0$, $\cos\theta > 0$,
     and $\lambda_c > 0$, there exists $0 < r < R_{\mathrm{eff}}$ (namely at $\beta = \sqrt{5}$)
     with $1 - G(\beta(r, \theta)) < \Delta$.
- **Amended statements and non-vacuity in Lean 4** (`Papers/arxiv_2109_10054/FresnelBounds.lean`):
  1. `Papers.arxiv_2109_10054.exists_effectiveRayleighRoot` proves via continuity on $[0, \infty)$
     (`continuousOn_fresnelGain`) and the $O(1/\beta)$ integration-by-parts bound
     (`fresnelGain_le_of_one_le`, `tendsto_fresnelGain_atTop`) that for *every* $\Delta \in (0, 1)$,
     the largest root $\beta_\Delta > 0$ exists and satisfies both $G(\beta_\Delta) = 1 - \Delta$
     and $\forall \beta \ge \beta_\Delta,\, G(\beta) \le G(\beta_\Delta)$.
  2. `Papers.arxiv_2109_10054.lemma3_effectiveRayleighDistance_exists` gives the unconditional
     (zero-monotonicity-binder) Lemma 3 guarantee for all $\Delta \in (0, 1)$, and
     `Papers.arxiv_2109_10054.lemma3_table1_joint_nonvacuity` verifies joint non-vacuity of all
     hypotheses of `lemma3_effectiveRayleighDistance` on the paper's Table I system ($\Delta = 5\%$,
     $D = 0.384\text{ m}$, $\lambda_c = 3\text{ mm}$, $\theta = 0$).

---

### 3. Section III-B: Missing Factor of $2$ in Displayed Expression for $\epsilon_m$

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section III-B, line 1041
  (`arXiv:2109.10054v4`).
- **Note**:
  Section II (line 475) defines $f_m = f_c + \frac{B}{2}\left(\frac{2}{M-1} m - 1\right)$ and
  Section III-A (line 863) defines $\eta_m = \frac{f_m}{f_c}$, which implies
  $$\epsilon_m = \eta_m - 1 = \frac{B}{2 f_c}\left(\frac{2}{M-1} m - 1\right),$$
  matching Lemma 2 (line 1151: $|\epsilon_m| \le \epsilon_{M-1} = \frac{B}{2 f_c}$) and Corollary 1
  (line 1254: $\frac{\epsilon_m^2}{(B / (2 f_c))^2} = (\frac{2}{M-1} m - 1)^2$). At line 1041, the
  factor $\frac{1}{2}$ is inadvertently omitted and printed as
  $\epsilon_m = \frac{B}{f_c}\left(\frac{2}{M-1} m - 1\right)$.
- **Counterexample & repair in Lean 4**:
  `Papers.arxiv_2109_10054.errata_relFreqOffset_factor_two` (`FresnelBounds.lean`) proves that for
  any $1 < M$, $B \ne 0$, and $f_c \ne 0$, at $m = M - 1$ the true offset equals $\frac{B}{2 f_c}$
  and differs from the line-1041 expression $\frac{B}{f_c}$. The amended identity is proved in
  `Papers.arxiv_2109_10054.relFreqOffset_eq` (`NearFieldChannel.lean`).

---

### 4. Section IV-C: Spurious $\lambda_c^2$ and $\cos^2\theta_h$ Factors in Sub-Array Effective Rayleigh Distance Bound

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section IV-C, lines 1862–1875 and line 1908
  (`arXiv:2109.10054v4`).
- **Note**:
  Lines 1865, 1872, and 1875 print the sub-array effective Rayleigh distance upper bound with two
  typographical errors: a spurious exponent $2$ on $\lambda_c$ (writing $\lambda_c^2$ in place of
  $\lambda_c$) and an erroneous $\cos^2\theta_h$ factor in the upper bound (carried also into the
  resulting sub-array size requirement at line 1908). Because the sector $[-\theta_h, \theta_h]$
  includes broadside $\theta = 0$ where $\cos^2 0 = 1 \ge \cos^2\theta_h$, the valid uniform upper
  bound on $\cos^2\theta$ over $[-\theta_h, \theta_h]$ is $1$ rather than $\cos^2\theta_h$, giving
  $$C_\Delta \cos^2\theta \frac{2 (P d)^2}{\lambda_c}
  = \frac{1}{2} C_\Delta \cos^2\theta P^2 \lambda_c
  \le \frac{1}{2} C_\Delta P^2 \lambda_c,$$
  and yielding $P \le \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}$.
- **Counterexample & repair in Lean 4**:
  `Papers.arxiv_2109_10054.errata_subarray_rayleigh_lambda_sq` (`FresnelBounds.lean`) proves that
  for any $P > 0$, $\beta_\Delta > 0$, and sub-meter wavelength $0 < \lambda_c < 1$ (including
  Table I's $\lambda_c = 3\text{ mm}$), at $\theta = 0$ the sub-array effective Rayleigh distance
  strictly exceeds $\frac{1}{2} C_\Delta P^2 \lambda_c^2$. The amended bound using
  $\frac{1}{2} C_\Delta P^2 \lambda_c$ (without $\lambda_c^2$ or $\cos^2\theta_h$) is proved in
  `Papers.arxiv_2109_10054.subarray_req2_far_field` (`EffectiveRayleighDistance.lean`).

---

### 5. Section IV-C: Reversed Monotonicity Wording for $\xi(r, \theta, D)$

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section IV-C, lines 1889–1891
  (`arXiv:2109.10054v4`).
- **Note**:
  When explaining why $\max_{r, \theta} \xi(r, \theta, D) = \max_r \xi(r, \theta_h, D)$ for
  $|\theta| \le \theta_h$, lines 1889–1891 state in prose *"given that $\xi(r, \theta, D)$ is a
  decreasing function w.r.t $\theta$"*. This reverses Section III-C (lines 1289–1291), which
  correctly states that $\xi(r, \theta, D)$ monotonically *increases* with $|\theta|$ when
  $r > \frac{1}{2} D$ (which is indeed why the maximum over $[-\theta_h, \theta_h]$ is achieved at
  the boundary $\pm \theta_h$).
- **Counterexample & repair in Lean 4**:
  `Papers.arxiv_2109_10054.errata_geometryLoss_strictly_increasing_on_nonneg` (`FresnelBounds.lean`)
  proves that whenever $0 < D < 2 r$ and $0 \le \theta_1 < \theta_2 \le \frac{\pi}{2}$,
  $\xi(r, \theta_1, D) < \xi(r, \theta_2, D)$. The repaired monotonicity theorem is proved in
  `Papers.arxiv_2109_10054.geometryLoss_le_of_abs_theta_le` (`PhaseDelayFocusing.lean`).

---

### 6. Section III-C, Corollary 1: Removable-Singularity Guard at $2r = D$

- **Source location**: `THz_NF_BF_maintext_double.tex`, Section III-C, Corollary 1
  (`arXiv:2109.10054v4`).
- **Note**:
  Corollary 1 writes $\xi(r, \theta, D) = 1 - \frac{r\cos\theta}{D}\left(\pi \mathbb{I}_{2r \le D} + \arctan\frac{D r \cos\theta}{r^2 - \frac{1}{4} D^2}\right)$
  using the inclusive condition $2r \le D$ ($r \le \frac{1}{2} D$). At the boundary $2r = D$
  ($r = \frac{1}{2} D$), the denominator $r^2 - \frac{1}{4} D^2$ vanishes, so the displayed formula
  divides by zero; in addition, the proof's arctangent addition identity requires $\cos\theta > 0$
  so that $r\cos\theta > 0$. In Lean 4, `Papers.arxiv_2109_10054.spatial_sin_sq_integral_eq_geometryLoss`
  and `Papers.arxiv_2109_10054.corollary1_analytical_gain_eq` (`Papers/arxiv_2109_10054/PhaseDelayFocusing.lean`)
  therefore include the local removable-singularity guard `2 * r ≠ K * P_d` (i.e. $2r \ne D$) and
  `0 < Real.cos θ`. At the excluded boundary $2r = D$ (with $\cos\theta > 0$), the continuous spatial
  integral evaluates cleanly to $K(1 - \frac{\pi}{4})$ (normalized value $1 - \frac{\pi}{4}$),
  whereas Lean's totalized `geometryLoss` (with $\arctan 0 = 0$ and $\mathbb{I}_{2r \le D} = 1$)
  evaluates to $1 - \frac{\pi}{2}$.

## Source & Attribution

- **Title**: *Near-Field Wideband Beamforming for Extremely Large Antenna Arrays*
- **Author(s)**: Mingyao Cui, Linglong Dai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.10054 (`arXiv:2109.10054v4`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

All definitions, lemmas, corollaries, and analytical identities from the compiled preprint
`arXiv:2109.10054v4` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2109_10054`. No external axiomatized megatheorems
or unproven open-conjecture hypotheses are used. Six minor typographical, statement, and
domain-guard discrepancies in the compiled TeX source (including the threshold equation and
root-selection condition in Lemma 3, the removable-singularity guard in Corollary 1, and the
Section IV-C sub-array bound) are documented with formal counterexamples and repaired proofs in
`## Formalization Notes`. In Section V, `achievableRate` and `idealRate` formalize the single-user
($U = 1$) multi-carrier average achievable rate, while `arXiv:2109.10054v4` generalized Section V-B
to multi-user spectral efficiency; pure simulation plots in Section V and prose-only conclusions in
Section VI carry no additional theorem obligations beyond the analytical rate formula and Table I
parameter verification.

In addition to all numbered results (Lemma 1, Lemma 2, Corollary 1, and Lemma 3), the formalization
includes exact proofs of the intermediate derivations and structural claims across Sections I–V:
- The closed-form evaluation of the centered phased-array exponential sum in terms of the Dirichlet
  sinc kernel $\Xi_P(x) = \frac{\sin(\frac{P}{2}\pi x)}{P\sin(\frac{1}{2}\pi x)}$ and its main-lobe
  positivity and monotonicity properties.
- Exact spherical-wave geometry of an $N$-element uniform linear array (ULA) partitioned into $K$
  sub-arrays of $P$ antennas ($N = K P$), together with the piecewise-far-field approximation and
  its exact recovery of the near-field channel at $P = 1$ and the far-field channel at $K = 1$.
- Global optimality of the phase-delay focusing (PDF) time-delay design $r_k' = L - r_k$ across all
  $M$ OFDM sub-carriers (**Lemma 1**).
- The five-point bivariate quadratic interpolation of $\Xi_P(a b)$ and the factored average
  beamforming gain expression (**Lemma 2**).
- The exact closed-form subcarrier frequency sum $\sum_{m=0}^{M-1} \left(\frac{2}{M-1}m - 1\right)^2
  = \frac{M(M+1)}{3(M-1)}$ and its large-$M$ limit $\frac{1}{3}$, together with the Fundamental
  Theorem of Calculus and two-branch arctangent addition evaluation of the continuous spatial
  integral for $\xi(r, \theta, D)$ across both $2r > D$ and $2r < D$ (**Corollary 1**), angular
  monotonicity on $[-\pi/2, \pi/2]$, and the far-field limit $\lim_{r \to +\infty} \xi(r, \theta, D)
  = \sin^2\theta$.
- The phase-error derivation of the classical Rayleigh distance $R = \frac{2 D^2}{\lambda_c}$, the
  Fresnel integral representation $G(\beta) = \frac{1}{\beta}\left|\int_0^\beta e^{-j\frac{1}{2}\pi t^2}\,\mathrm{d}t\right|$
  of the near-field/far-field channel coherence, continuity and $O(1/\beta)$ asymptotic decay of
  $G(\beta)$, unconditional existence of the largest threshold root $\beta_\Delta$ for all
  $\Delta \in (0, 1)$, and the effective Rayleigh distance
  $R_{\mathrm{eff}} = C_\Delta \cos^2\theta \frac{2 D^2}{\lambda_c}$ (**Lemma 3**).
- The sub-array antenna count design constraint
  $P \le \min\left\{\frac{4 f_c}{B}, \sqrt{\frac{2 \rho_l}{C_\Delta \lambda_c}}, P_\delta\right\}$,
  the single-user ($U = 1$) multi-carrier average achievable rate upper bound, and concrete joint
  non-vacuity theorems instantiating the paper's Table I THz ELAA system ($N = 256, K = 8, P = 32,
  M = 256, f_c = 100\text{ GHz}, B = 5\text{ GHz}, \Delta = 5\%$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2109.10054v4`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I-C (Notation: Dirichlet sinc $\Xi_N$) | `Papers/arxiv_2109_10054/NearFieldChannel.lean` | `delta`, `dirichletSinc`, `sum_cexp_delta_eq_dirichletSinc`, `dirichletSinc_pos_of_abs_lt`, `dirichletSinc_nonneg_of_abs_le`, `dirichletSinc_le_one_of_abs_le` |
| Section II (Near-Field Beam Split) | `Papers/arxiv_2109_10054/NearFieldChannel.lean` | `antennaSpacing`, `centerFreq`, `arrayAperture`, `approxAperture`, `subcarrierFreq`, `wavenumber`, `freqRatio`, `relFreqOffset`, `abs_relFreqOffset_le`, `antennaDist`, `farFieldDist`, `nearFieldResponse`, `nearFieldChannel`, `narrowbandBeamformer`, `farFieldBeamformer`, `rayleighDistance`, `nearFieldGain`, `nearFieldGain_eq`, `nearFieldGain_le_one`, `nearFieldGain_self` |
| Section III-A (Piecewise-Far-Field Channel Model) | `Papers/arxiv_2109_10054/NearFieldChannel.lean` | `delta_subarray_decomp`, `subarrayDist`, `subarraySinTheta`, `abs_subarraySinTheta_le_one`, `subarrayAntennaDist`, `subarrayAntennaDist_eq_antennaDist`, `piecewiseLinearDist`, `piecewiseFarFieldSubchannel`, `piecewiseFarFieldSubchannel_eq_eta`, `piecewiseFarFieldChannel`, `piecewiseLinearDist_one_right`, `piecewiseLinearDist_one_left` |
| Section III-B (Phase-Delay Focusing Method & Lemma 1) | `Papers/arxiv_2109_10054/PhaseDelayFocusing.lean` | `pdfSubBeamformer`, `pdfBeamformer`, `pdfSubInner`, `pdfSubInner_eq_dirichletSinc`, `pdfGain`, `norm_sum_pdfSubInner_eq_pdfGain`, `pdfPhaseDesign`, `pdfGainAligned`, `pdfDelayDesign`, `pdfDelayDesign_nonneg`, `pdfGainAligned_pdfDelayDesign`, `pdfGainAligned_le`, `pdfAverageObjective`, `lemma1_optimal_delay` |
| Section III-C (Beamforming Gain Performance: Lemma 2 & Corollary 1) | `Papers/arxiv_2109_10054/PhaseDelayFocusing.lean` | `dirichletSincQuadFit`, `dirichletSincQuadFit_interp`, `lemma2ApproxGain`, `lemma2_average_gain_approx_eq`, `widebandLoss`, `geometryLoss`, `analyticalAverageGain`, `sum_subcarrier_offset_sq`, `sum_relFreqOffset_sq_div`, `tendsto_avg_subcarrier_offset_sq`, `spatial_sin_sq_integral_eq_arctan`, `arctan_add_arctan_of_add_pos`, `spatial_sin_sq_integral_eq_geometryLoss`, `corollary1_analytical_gain_eq`, `geometryLoss_le_of_abs_theta_le`, `tendsto_geometryLoss_atTop`, `dirichletSinc_le_of_le`, `widebandLoss_le_of_le` |
| Section IV (Effective Rayleigh Distance & Lemma 3) | `Papers/arxiv_2109_10054/EffectiveRayleighDistance.lean` | `farFieldChannel`, `antennaPhaseError`, `taylorAntennaDist`, `approxPhaseError`, `maxPhaseError`, `approxPhaseError_le_maxPhaseError`, `maxPhaseError_le_pi_div_eight_iff`, `channelCoherence`, `coherenceZeta`, `approxCoherence`, `integralCoherence`, `fresnelGain`, `fresnelBeta`, `integralCoherence_eq_fresnelGain`, `effectiveRayleighCoeff`, `effectiveRayleighDistance`, `fresnelBeta_effectiveRayleighDistance`, `le_fresnelBeta_iff_le_effectiveRayleighDistance`, `lemma3_effectiveRayleighDistance`, `errata_lemma3_literal_boundary_loss`, `errata_lemma3_benchmark_beta_ne_delta` |
| Section IV (Fresnel Analysis, Unconditional Lemma 3 & Formalization Notes) | `Papers/arxiv_2109_10054/FresnelBounds.lean` | `continuousOn_fresnelGain`, `fresnelGain_le_of_one_le`, `tendsto_fresnelGain_atTop`, `exists_effectiveRayleighRoot`, `lemma3_effectiveRayleighDistance_exists`, `lemma3_table1_joint_nonvacuity`, `errata_lemma3_fresnelGain_not_antitone`, `errata_lemma3_root_without_hmono_fails`, `errata_relFreqOffset_factor_two`, `errata_subarray_rayleigh_lambda_sq`, `errata_geometryLoss_strictly_increasing_on_nonneg` |
| Section IV-C (Number of Antennas of a Sub-Array) | `Papers/arxiv_2109_10054/EffectiveRayleighDistance.lean` | `subarray_req1_main_lobe`, `subarray_req2_far_field`, `subarray_req3_gain_threshold_iff`, `subarray_req3_gain_threshold`, `subarray_size_design_bound` |
| Section V (Table I Configuration & Single-User ($U = 1$) Average Rate) | `Papers/arxiv_2109_10054/EffectiveRayleighDistance.lean` | `achievableRate`, `idealRate`, `achievableRate_eq_channel`, `achievableRate_le_idealRate`, `achievableRate_eq_idealRate`, `table1_thz_elaa_nonvacuity` |
