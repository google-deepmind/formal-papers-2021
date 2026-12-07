# Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, and appendix derivations in
Saeed Bagherinejad and S. Mohammad Razavizadeh, *Direction-Based Jamming Detection and Suppression
in mmWave Massive MIMO Systems* (`arXiv:2104.01856v1`).

## Formalization Notes

The notes below record mathematical discrepancies between intermediate steps or expressions in
Saeed Bagherinejad and S. Mohammad Razavizadeh, *Direction-Based Jamming Detection and Suppression
in mmWave Massive MIMO Systems* (`arXiv:2104.01856v1`, `main.tex`),
and the verified formal statements in `Papers/arxiv_2104_01856/`.

### 1. Non-Independence of Pairwise Overlap Events in Appendix A (Eq. (38))

- **Source location**: `main.tex`, Section III-B Remark 1 (Eq. (20)) and Appendix A (Eq. (38)).
- **Note**: The final bound $P_g^K \le \bar{P}_g^K = \min\left(1, \binom{K}{g}\left(1 - \left(\frac{\pi - 2\Delta}{\pi - \Delta}\right)^2\right)^{g-1}\right)$ in Remark 1 (Eq. (20)) holds for all $K \ge g \ge 2$ and $\Delta \in (0, \pi/2]$ (and the interval endpoint order in Remark 1 is written $(\frac{\pi}{2}-\frac{\Delta}{2}, -\frac{\pi}{2}+\frac{\Delta}{2})$ rather than $[-\frac{\pi}{2}+\frac{\Delta}{2}, \frac{\pi}{2}-\frac{\Delta}{2}]$ as in Section II-A). However, the intermediate step in Appendix A (Eq. (38)) asserts that the pairwise overlap events $E_{i,j} = \{|\bar{\theta}_i - \bar{\theta}_j| \le \Delta\}$ and $E_{i,k} = \{|\bar{\theta}_i - \bar{\theta}_k| \le \Delta\}$ ($j \neq k$) are independent and hence $\mathbb{P}(\bigcap_{j=2}^g E_{1,j}) = \left(1 - \left(\frac{\pi - 2\Delta}{\pi - \Delta}\right)^2\right)^{g-1}$. Because $E_{1,2}$ and $E_{1,3}$ share $\bar{\theta}_1$, they are positively correlated rather than independent.
- **Formal counterexample**: `Papers.arxiv_2104_01856.errata_appendixA_pair_events_not_indep`
  (`Papers/arxiv_2104_01856/Remark1Bound.lean`) instantiates $g = 3$ and $\Delta = \pi / 3$ with
  i.i.d. uniform incident angles on $[-\pi/3, \pi/3]$, proving
  $$\mathbb{P}(E_{1,2} \cap E_{1,3}) = \frac{7}{12} \neq \frac{9}{16} = \mathbb{P}(E_{1,2})\,\mathbb{P}(E_{1,3}).$$
- **Formal resolution**: `Papers.arxiv_2104_01856.prob_all_pairwise_angle_dist_le` and
  `Papers.arxiv_2104_01856.remark1_common_active_rp_prob_bound` prove Remark 1 unconditionally by
  computing the exact simultaneous range probability
  $$\mathbb{P}\!\left(\bigcap_{1 \le i < j \le g} E_{i,j}\right) = r^{g-1}\bigl(1 + (g-1)(1-r)\bigr), \qquad r = \frac{\Delta}{\pi - \Delta},$$
  and applying Bernoulli's inequality $1 + (g-1)(1-r) \le (2-r)^{g-1}$ to recover the exact
  upper bound $\left(1 - \left(\frac{\pi - 2\Delta}{\pi - \Delta}\right)^2\right)^{g-1}$.

### 2. Signal-Gain Uncertainty Variance in Section IV-B (Eqs. (29), (33)) and Appendix B (Eq. (44))

- **Source location**: `main.tex`, Section IV-B (Eqs. (29) and (33))
  and Appendix B (Eq. (44)).
- **Note**: In decomposing $(\hat{\mathbf{h}}_k^n)^H \mathbf{h}_k^n = \mu_k \sum_{i \in \hat{\Omega}_k} |\hat{\tilde{g}}_{k,i}^n|^2 - \mu_k \sum_{i \in \hat{\Omega}_k} (\hat{\tilde{g}}_{k,i}^n)^* e_{k,i}^n$, Appendix B omits the estimation-error sum $-\mu_k \sum_{i \in \hat{\Omega}_k} (\hat{\tilde{g}}_{k,i}^n)^* e_{k,i}^n$ when evaluating the variance, reporting $\mathrm{var}\{(\hat{\mathbf{h}}_k^n)^H \mathbf{h}_k^n\} = \mu_k^2 C_{k/w} \xi_k^2$ (Section IV-B Eq. (29), Appendix B Eq. (44)) and therefore a self-interference denominator term $p_{d,k} \mu_k C_{k/w} \xi_k$ in the MRC SINR expression (Section IV-B Eq. (33)). Including the uncorrelated orthogonal error term adds $\mu_k^2 C_{k/w} \xi_k (1 - \xi_k)$, yielding the exact variance $\mu_k^2 C_{k/w} \xi_k$ and self-interference denominator term $p_{d,k} \mu_k C_{k/w}$.
- **Formal comparison**: `Papers.arxiv_2104_01856.mrc_signal_gain_variance` proves the exact
  variance $\mu_k^2 C_{k/w} \xi_k$, and `Papers.arxiv_2104_01856.errata_app2_variance_discrepancy`
  proves that whenever $C_{k/w} \ge 1$, $\tau \ge 1$, $p_{t,k} > 0$, $\mu_k > 0$, and
  $\sigma_z^2 > 0$,
  $$\mu_k^2 C_{k/w} \xi_k - \mu_k^2 C_{k/w} \xi_k^2 = \mu_k^2 C_{k/w} \xi_k (1 - \xi_k) > 0.$$
  Both the exact closed-form MRC SINR (`mrc_effectiveSINRExact_eq`) and the algebraic identity
  arising from the paper's variance expression (`mrc_effectiveSINRPaper_eq`) are formalized.

### 3. Overlap Index Set Notation in Section IV-B (Eq. (30)) and Appendix B (Eq. (47))

- **Source location**: `main.tex`, Section IV-B (Eq. (30)) vs.
  Appendix B (Eq. (47)).
- **Note**: Section IV-B (following Eq. (30)) defines $C_{k,l} = C_{l,k} = \mathrm{card}\{\hat{\Omega}_k \cap \hat{\Omega}_l\}$ using estimated RP sets for both users $k$ and $l$, whereas the multi-user interference derivation $\mathbb{E}\{|(\hat{\mathbf{h}}_k^n)^H \mathbf{h}_l^n|^2\}$ in Appendix B (Eq. (47)) takes the inner product of $\hat{\mathbf{h}}_k^n$ (supported on $\hat{\Omega}_k$) with the true channel $\mathbf{h}_l^n$ (supported on $\Omega_l$), which yields $|\hat{\Omega}_k \cap \Omega_l|\,\xi_k \mu_k \mu_l$. `Papers.arxiv_2104_01856.mrc_multiuser_interference` uses $|\hat{\Omega}_k \cap \Omega_l|$.

## Source & Attribution

- **Title**: *Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO Networks*
- **Author(s)**: Saeed Bagherinejad, S. Mohammad Razavizadeh
- **Copyright**: Copyright © 2021 Saeed Bagherinejad, S. Mohammad Razavizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01856 (`arXiv:2104.01856v1`); DOI: https://doi.org/10.1049/cmu2.12190; arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2104_01856`:

- **Section II (System Model)**: Half-wavelength uniform linear array (ULA) steering vectors,
  orthonormality of sampled directional steering vectors, unitarity of the spatial Fourier basis
  matrix $\mathbf{U}$, equivalence between matrix and active-path sum forms of the virtual
  channel representation (VCR), and orthogonal pilot de-spreading.
- **Section III & Appendix A (Jamming Detection)**: Angular-domain signal projection,
  Gamma/Erlang distribution $\mathrm{Gamma}(N_d, \sigma_z^{-2})$ of the multi-subcarrier
  resolvable-path energy statistic under the noise-only hypothesis $\mathcal{H}_{0,i}^{\mathrm{RP}}$,
  and the probabilistic upper bound $P_g^K \le \bar{P}_g^K$ of Remark 1 on common active
  resolvable paths among $g$ out of $K$ users.
- **Section IV & Appendix B (Jamming Suppression)**: Spatial filtering via exclusion of detected
  jammer resolvable paths, exact orthogonality $(\hat{\mathbf{h}}_k^n)^H \mathbf{h}_w^n = 0$ when
  $\hat{\Omega}_k \cap \Omega_w = \emptyset$, LMMSE gain second-moment and orthogonality-principle
  identities, and closed-form second-moment / variance terms for the maximum ratio combining (MRC)
  effective SINR.
- **Scope Boundary**: Numerical Monte Carlo simulation plots in Section V (Figures 3–6) are
  empirical performance curves rather than formal mathematical propositions and are not
  formalized; a concrete intended-domain parameter witness matching Section V (`M = 200`,
  `K = 10`, `τ = 10`, `T = 200`, `g = 6`, `N_d = 20`, `Δ = π / 18`) is verified in
  `exists_intended_domain_system_witness`.
- **Formalization Notes**: Intermediate proof discrepancies in Appendices A and B are documented
  with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2104_01856.lean`: Root export module importing all submodules.
- `Papers/arxiv_2104_01856/Defs.lean`: Core signal-processing, channel-model, detection, LMMSE
  estimation, and MRC SINR definitions.
- `Papers/arxiv_2104_01856/SystemAndDetection.lean`: Steering-vector orthonormality, unitary
  basis properties, VCR equivalence, pilot de-spreading, angular-domain projection, and the
  Gamma/Erlang null-hypothesis energy distribution.
- `Papers/arxiv_2104_01856/Remark1Bound.lean`: Proof of Remark 1 ($P_g^K \le \bar{P}_g^K$) via 1D
  interval intersection, order-statistics range integration, and Bernoulli's inequality, plus the
  Appendix A pairwise independence counterexample.
- `Papers/arxiv_2104_01856/JammingSuppression.lean`: Jammer subspace cancellation, LMMSE gain
  moments, MRC SINR component derivations, closed-form SINR identities, Appendix B variance
  discrepancy analysis, and intended-domain parameter witness.
- `## Formalization Notes`: Formalization notes on intermediate proof discrepancies in
  `arXiv:2104.01856v1`.
