# IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two analytical statement discrepancies identified in Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2` (`you_WCL.tex`), together with constructive Lean 4 counterexamples and the amended statements formalized in `Papers.arxiv_2105_08495`.

### 1. Conjugated Inner-Product Phase in Cooperative Beamforming (Section IV.A, eq. `(18)` and eq. `(20)`)

- **Source statement (`arXiv:2105.08495v2`, Section IV.A, lines 530–557)**:
  With inter-IRS factorization $\boldsymbol{G}_{\mathrm{I_1, I_2}} = \boldsymbol{t}_1 \boldsymbol{t}_2^H$ (eq. `(15)`), the source defines the diagonal passive beamforming matrices for $\mathrm{I}_1$ and $\mathrm{I}_2$ as
  $$[\hat{\boldsymbol{\Phi}}_1]_{m_1, m_1} \triangleq e^{\jmath\bigl(\arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}}) - \arg([\boldsymbol{t}_2^H]_{m_1}) - \arg([\boldsymbol{g}_{\mathrm{S, I_1}}]_{m_1})\bigr)}, \tag{17}$$
  $$[\hat{\boldsymbol{\Phi}}_2]_{m_2, m_2} \triangleq e^{\jmath\bigl(\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}}) - \arg([\boldsymbol{g}_{\mathrm{I_2, R}}^H]_{m_2}) - \arg([\boldsymbol{t}_1]_{m_2})\bigr)}, \tag{18}$$
  and asserts in eq. `(16)` and step `(d)` of eq. `(20)` that $(\hat{\boldsymbol{\Phi}}_1, \hat{\boldsymbol{\Phi}}_2)$ simultaneously maximizes $|h_{\mathrm{dr}}|$ and phase-aligns $h_{\mathrm{sr, I_1}}$ and $h_{\mathrm{sr, I_2}}$ with $h_{\mathrm{dr}}$, yielding
  $$|h_{\mathrm{S, R}}^{\mathrm{(M)}}| \ge \frac{M_1 M_2 \beta_0^{3/2}}{(H_1 H_2 D_{\mathrm{I_1, I_2}})^{\alpha/2}} - \frac{\beta_0^{1/2}}{L^{\alpha/2}}. \tag{20}$$

- **Note**:
  In eq. `(18)`, the scalar offset uses $\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}})$ rather than $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2) = -\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}})$ (when $\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}} \notin (-\infty, 0]$). Because
  $$h_{\mathrm{dr}} = \bigl(\boldsymbol{g}_{\mathrm{I_2, R}}^H \hat{\boldsymbol{\Phi}}_2 \boldsymbol{t}_1\bigr)\bigl(\boldsymbol{t}_2^H \hat{\boldsymbol{\Phi}}_1 \boldsymbol{g}_{\mathrm{S, I_1}}\bigr)$$
  accumulates the phase of $\hat{\boldsymbol{\Phi}}_1$ plus $\hat{\boldsymbol{\Phi}}_2$, whereas
  $$h_{\mathrm{sr, I_1}} = \boldsymbol{g}_{\mathrm{I_1, R}}^H \hat{\boldsymbol{\Phi}}_1 \boldsymbol{g}_{\mathrm{S, I_1}} = e^{\jmath \arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}})} \sum_{m_1=1}^{M_1} [\boldsymbol{g}_{\mathrm{I_1, R}}^H]_{m_1} e^{-\jmath(\arg([\boldsymbol{t}_2^H]_{m_1}) + \arg([\boldsymbol{g}_{\mathrm{S, I_1}}]_{m_1}))} [\boldsymbol{g}_{\mathrm{S, I_1}}]_{m_1} = e^{\jmath \arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}})} \frac{|[\boldsymbol{g}_{\mathrm{S, I_1}}]|}{|[\boldsymbol{t}_2]|} (\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$$
  (using $e^{-\jmath \arg([\boldsymbol{t}_2^H]_{m_1})} = e^{\jmath \arg([\boldsymbol{t}_2]_{m_1})} = [\boldsymbol{t}_2]_{m_1} / |[\boldsymbol{t}_2]_{m_1}|$ and constant link element moduli) depends only on $\hat{\boldsymbol{\Phi}}_1$ and has phase $\arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}}) + \arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$, whereas substituting $\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}})$ into eq. `(18)` gives $h_{\mathrm{dr}}$ phase $\arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}}) + \arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}}) = \arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}}) - \arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$ (when $\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}} \notin (-\infty, 0]$). Thus the two phases differ by $2\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$. Whenever $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2) \notin \{0, \pi\}$, $h_{\mathrm{sr, I_1}}$ and $h_{\mathrm{dr}}$ are misaligned; in particular, when $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2) = \pi / 2$, $h_{\mathrm{sr, I_1}}$ is exactly opposite in sign to $h_{\mathrm{dr}}$, violating step `(d)` and the final lower bound of eq. `(20)` for moderate $(M_1, M_2)$.

- **Lean counterexample & amended statement (`Papers/arxiv_2105_08495/MultiIrsBeamforming.lean`)**:
  On the valid 3D geometry `pythagoreanGeometry` ($L = 60$, $H_1 = 91$, $H_2 = 11$, so $D_{\mathrm{I_1, I_2}} = 100$) with physical parameters `erratum1ChannelParams` ($\lambda = 4$, $d_{\mathrm{I}} = 1$, $\beta_0 = 1$, $\alpha = 2$) and broadside link angles:
  - `erratum1_eq18_eq20_phase_and_superposition_counterexample` proves for $M_1 = M_2 = 1$ that the literal source matrices `(paperCoopPhase₁, paperCoopPhase₂)` produce $\arg(h_{\mathrm{dr}}) \neq \arg(h_{\mathrm{sr, I_1}})$ and strictly sub-additive superposition $\|h_{\mathrm{dr}} + h_{\mathrm{sr, I_1}} + h_{\mathrm{sr, I_2}}\| < \|h_{\mathrm{dr}}\| + \|h_{\mathrm{sr, I_1}}\| + \|h_{\mathrm{sr, I_2}}\|$.
  - `erratum1_eq20_lower_bound_counterexample` proves for $M_1 = 200, M_2 = 100$ ($\rho = 2/5 \in (0, 1/2)$) that $\|h^{\mathrm{(M)}}_{\mathrm{S, R}}(\hat{\boldsymbol{\Phi}}_1^{\mathrm{lit}}, \hat{\boldsymbol{\Phi}}_2^{\mathrm{lit}})\| < h^{\mathrm{(M)}}_{\mathrm{S, R, low}}$.
  - Replacing $\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}})$ with $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$ in `coopPhase₂` (and analogously for $R \to D$ in `coopPhaseRD₂`, `coopPhaseRD₃`) restores exact phase alignment (`norm_multiIrsSuperposition_coop_eq`), the channel lower bound (`norm_multiIrsChannelSR_coop_ge`, `norm_multiIrsChannelRD_coop_ge`), and Lemma 1 (`lemma1_multiIrs_capacity_ge_low`).

### 2. Swapped $(H_1, H_2)$ Altitudes in the Single-Reflection Upper-Bound Sum (Section IV.B, Lemma 2, eqs. `(23)`–`(24)`)

- **Source statement (`arXiv:2105.08495v2`, Section IV.B, lines 573–593)**:
  In Lemma 2 and step `(f)` of eq. `(24)`, the source writes the upper bound on $|h^{\mathrm{(M)}}_{\mathrm{S, R}}|$ as
  $$|h^{\mathrm{(M)}}_{\mathrm{S, R, upp}}| = \frac{\beta_0^{\frac{1}{2}}}{L^{\frac{\alpha}{2}}} + \frac{M_1 M_2 \beta_0^{\frac{3}{2}}}{(H_1 H_2 D_{\mathrm{I_1, I_2}})^{\frac{\alpha}{2}}} + \sum_{k=1}^{2} \frac{M_k \beta_0}{H_k^{\frac{\alpha}{2}} (L^2 + H_k^2)^{\frac{\alpha}{4}}}. \tag{24}$$

- **Note**:
  As established in Section II (`you_WCL.tex`, line 362), $\mathrm{I}_1$ (with $M_1$ elements, near $\mathrm{S}$) sits at altitude $H_2$, whereas $\mathrm{I}_2$ (with $M_2$ elements, near $\mathrm{R}$) sits at altitude $H_1$, with $0 < H_2 < H_1$. Consequently, the $\mathrm{S} \to \mathrm{I}_1 \to \mathrm{R}$ single-reflection path has link distances $D_{\mathrm{S, I_1}} = H_2$ and $D_{\mathrm{I_1, R}} = \sqrt{L^2 + H_2^2}$, contributing
  $$\|\boldsymbol{g}_{\mathrm{I_1, R}}^H\|_2 \|\boldsymbol{g}_{\mathrm{S, I_1}}\|_2 = \frac{M_1 \beta_0}{H_2^{\frac{\alpha}{2}} (L^2 + H_2^2)^{\frac{\alpha}{4}}},$$
  while the $\mathrm{S} \to \mathrm{I}_2 \to \mathrm{R}$ single-reflection path has link distances $D_{\mathrm{S, I_2}} = \sqrt{L^2 + H_1^2}$ and $D_{\mathrm{I_2, R}} = H_1$, contributing
  $$\|\boldsymbol{g}_{\mathrm{I_2, R}}^H\|_2 \|\boldsymbol{g}_{\mathrm{S, I_2}}\|_2 = \frac{M_2 \beta_0}{H_1^{\frac{\alpha}{2}} (L^2 + H_1^2)^{\frac{\alpha}{4}}}.$$
  Because $0 < H_2 < H_1$ and $\alpha > 0$, we have $H_2^{\alpha/2}(L^2 + H_2^2)^{\alpha/4} < H_1^{\alpha/2}(L^2 + H_1^2)^{\alpha/4}$, so the literal formula in eq. `(24)` (`paperMultiIrsUppChannelGain`) strictly underestimates the true achievable channel gain whenever $M_2 < M_1$ (i.e., $\rho \in (1/3, 1/2)$) and the favorable channel conditions of Definition 1 hold.

- **Lean counterexample & amended statement (`Papers/arxiv_2105_08495/MultiIrsBounds.lean`)**:
  - `paperMultiIrsCapacityUpp_lt_of_lt` proves that `paperMultiIrsCapacityUpp g p M₁ M₂ < multiIrsCapacityUpp g p M₁ M₂` for every `RelayGeometry`, every `ChannelParams`, and every `M₂ < M₁`.
  - `erratum2_lemma2_counterexample` exhibits a concrete valid instance on `pythagoreanGeometry` ($L = 60, H_1 = 91, H_2 = 11$) with `section5ChannelParams`, broadside link angles, and $M_1 = M_3 = 2$, $M_2 = 1$ ($\rho = 2/5 \in (0, 1/2)$) where both favorable channel conditions (`pythagorean_isFavorableChannel` and `pythagorean_isFavorableChannelRD`) hold, so the exact multi-IRS capacity `multiIrsCapacity` attains `multiIrsCapacityUpp` (`pythagorean_lemma2_attainment`) and strictly exceeds the literal source bound `paperMultiIrsCapacityUpp`.
  - `multiIrsUppChannelGain`, `multiIrsCapacityUpp`, `lemma2_multiIrs_capacity_le_upp`, and `lemma2_multiIrs_capacity_eq_upp_of_favorable` formalize the corrected upper bound and its exact attainment under Definition 1.

## Source & Attribution

- **Title**: *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling*
- **Author(s)**: Zhenyu Kang, Changsheng You, Rui Zhang
- **Copyright**: Copyright © 2021 Zhenyu Kang, Changsheng You, Rui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.08495 (`arXiv:2105.08495v2`); DOI: https://doi.org/10.1109/LWC.2021.3123075; arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 (`v4.36.0`, `module` system, verified under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) the analytical system model, optimal passive beamforming designs, non-asymptotic capacity bounds, asymptotic capacity scaling orders, optimal element allocation, and deployment comparisons from Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling* (`arXiv:2105.08495v2`, `you_WCL.tex`).

- **Analytical scope**: Formalizes all analytical results in Sections II, III, and IV of `arXiv:2105.08495v2` (Propositions 1–3, Corollary 1, Definition 1, and Lemmas 1 and 2), together with Footnote 2 (`you_WCL.tex:350`, generalizing unequal transmit powers $P_{\mathrm{S}} \neq P_{\mathrm{R}}$ and rate-balancing intermediate relay coordinates $x_{\mathrm{R}} \in (0, 2L)$ with scaling orders `1`, `0`, and `2`), Footnote 6 (`you_WCL.tex:483`, boundary reductions and order-1 scaling at $\rho \in \{0, 0.5\}$), the Section V deterministic LoS benchmark (`section5_multiIrs_gt_singleIrs`), and a concrete asymmetric unequal-power benchmark (`footnote2_unequalPower_benchmark`). Prose remarks (Footnotes 1, 3, 4, 5, and 7) and Monte Carlo Rician-fading simulations (Fig. 2(b) and the accompanying simulation prose in Section V) are non-analytical remarks / empirical numerical plots and are not formalized.
- **Statement discrepancies**: Two literal formulas in `arXiv:2105.08495v2`—the conjugated inner-product phase in eq. `(18)` and the swapped $(H_1, H_2)$ altitudes in Lemma 2 / eq. `(24)`—are refuted by constructive Lean counterexamples and repaired in the formalization; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Sections II & III.A | Symmetric 3D node geometry, Euclidean distances, LoS MIMO channels (`g_ij`), UPA array responses, benchmarks | [SystemModel.lean](Papers/arxiv_2105_08495/SystemModel.lean) |
| Section III (Props. 1–2, Cor. 1) | Single-IRS deployment near `R`, `S`, and `D`, optimal phase alignment, closed-form capacities $C^{\mathrm{(R)}}, C^{\mathrm{(S)}}, C^{\mathrm{(D)}}$, scaling orders `1 > 0 = 0`, and strict dominance $C^{\mathrm{(S)}} = C^{\mathrm{(D)}} < C^{\mathrm{(R)}}$ | [SingleIrs.lean](Papers/arxiv_2105_08495/SingleIrs.lean) |
| Section IV intro & IV.A | Multi-IRS channel model (`hsrc`), DF relay capacity (`C_c`), mirror symmetry across `x = L`, rank-1 inter-IRS factorization, cooperative beamforming (`coopPhase₁`, `coopPhase₂`), constructive superposition, and eq. `(18)` counterexamples | [MultiIrsBeamforming.lean](Papers/arxiv_2105_08495/MultiIrsBeamforming.lean) |
| Sections IV.A–IV.B (Def. 1, Lemmas 1–2) | Capacity lower bound $C^{\mathrm{(M)}}_{\mathrm{low}}$ (Lemma 1), favorable channel conditions (Definition 1), capacity upper bound $C^{\mathrm{(M)}}_{\mathrm{upp}}$ and attainment (Lemma 2), joint favorable-channel satisfiability, and eq. `(24)` counterexample | [MultiIrsBounds.lean](Papers/arxiv_2105_08495/MultiIrsBounds.lean) |
| Section IV.C, Footnote 6 & Section V (Prop. 3) | Quadratic scaling order $\lim_{M \to \infty} C^{\mathrm{(M)}} / \log_2 M = 2$ (Proposition 3), optimal allocation $\rho = 1/4$ ($M_1 = M_3 = M/4, M_2 = M/2$), Footnote 6 (`you_WCL.tex:483`) boundary reductions and order-1 scaling at $\rho \in \{0, 1/2\}$, and asymptotic/concrete Section V superiority | [MultiIrsScaling.lean](Papers/arxiv_2105_08495/MultiIrsScaling.lean) |
| Section II & Footnote 2 (`you_WCL.tex:350`) | Unequal powers $(P_{\mathrm{S}}, P_{\mathrm{R}})$ and intermediate relay coordinates $x_{\mathrm{R}} \in (0, 2L)$, direct-SNR and single-IRS rate-balancing existence/uniqueness, and single-IRS scaling orders `1`, `0`, `0` | [GeneralRelayModel.lean](Papers/arxiv_2105_08495/GeneralRelayModel.lean) |
| Footnote 2 (`you_WCL.tex:350`) & Lemmas 1–2 | Generalized multi-IRS channels, hop rates, DF capacity, and non-asymptotic capacity bounds (`C_low^(M) ≤ C^(M) ≤ C_upp^(M)`) | [GeneralMultiIrsBounds.lean](Papers/arxiv_2105_08495/GeneralMultiIrsBounds.lean) |
| Footnote 2 (`you_WCL.tex:350`) placement | Direct-link sign-cancellation lower bounds and intermediate-value existence of rate-balancing `x_R ∈ (0, 2L)` for generalized multi-IRS relaying | [GeneralMultiIrsPlacement.lean](Papers/arxiv_2105_08495/GeneralMultiIrsPlacement.lean) |
| Footnote 2 (`you_WCL.tex:350`) scaling & comparison | Arbitrary- and balanced-placement quadratic scaling order `2`, asymptotic superiority over generalized single-IRS deployments, and concrete unequal-power benchmark (`P_S = 9`, `P_R = 1`, `x_R = 750`) | [GeneralMultiIrs.lean](Papers/arxiv_2105_08495/GeneralMultiIrs.lean) |

All paper-specific declarations live inside `namespace Papers.arxiv_2105_08495`, built on reusable array-channel and asymptotic scaling foundations in `PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.{Defs, Cooperative, Scaling}`.
