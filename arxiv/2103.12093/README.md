# Formalization of *Contraction criteria for Brownian filtrations samplings* (`arXiv:2103.12093`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Contraction criteria for Brownian filtrations samplings*
- **Author(s)**: Rémi Lassalle
- **Copyright**: Copyright © 2021 Rémi Lassalle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12093 (`arXiv:2103.12093v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every definition, proposition, lemma,
theorem, corollary, and example in Rémi Lassalle, *"Contraction criteria for Brownian filtrations
samplings"* (`arXiv:2103.12093`, `main.tex`).

- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2103_12093`)

- `Papers/arxiv_2103_12093.lean`: Top-level re-export umbrella for the paper.
- `Papers/arxiv_2103_12093/Defs.lean`: Unit time scales $\{0, 1\} \subseteq \mathbb{T} \subseteq [0, 1]$,
  Hilger classification (Definition 2.1), canonical path space $C_{\mathbb{T}}$, restriction $J$,
  sampled Wiener measure $\mu_{\mathbb{T}}$ and finite-dimensional uniqueness, sampled
  Cameron–Martin space $H_{\mathbb{T}}$, natural and completed filtrations
  $\mathcal{F}_t, \mathcal{F}_t^\nu, \mathcal{G}_t^X$, adapted Hilbert subspace
  $L^2_a(\mu_{\mathbb{T}}, H_{\mathbb{T}})$ (Definition 2.2, Proposition 2.3), bounded adapted
  shifts $L^\infty_a(\mu_{\mathbb{T}}, H_{\mathbb{T}})$, and sampled / generating sampled Brownian
  motions.
- `Papers/arxiv_2103_12093/AnalyticWiener.lean`: Restriction $J|_{H^1}$ and its isometric adjoint
  $J|_{H^1}^\star$ (Proposition 3.1), abstract Wiener space structure of
  $(H_{\mathbb{T}}, C_{\mathbb{T}}, \mu_{\mathbb{T}})$ (Proposition 3.2), Paley–Wiener integral
  on interval indicators (Proposition 3.3), and the $H_{\mathbb{T}}$-Cameron–Martin–Segal theorem
  (Theorem 4.1).
- `Papers/arxiv_2103_12093/KailathZakai.lean`: Shift transport maps $\tau_u$, lifting adapted shifts
  from $L^2_a(\mu_{\mathbb{T}}, H_{\mathbb{T}})$ to $L^2_a(\mu_W, H^1)$, and the Kailath–Zakai
  absolute continuity and equivalence lemma on time scales (Lemma 4.2).
- `Papers/arxiv_2103_12093/ContractionCriterion.lean`: Adapted shift pullback, the operator
  $\kappa_X$, and Clarke's directional contraction criterion for generating sampled Brownian
  motions and filtration coincidence $\mathcal{G}_t^X = \mathcal{F}_t^\nu$ (Theorem 5.1).
- `Papers/arxiv_2103_12093/SampledSDE.lean`: Path truncation and drift operators, strong solutions
  to non-Markovian sampled SDEs via Fortet's reciprocal method (Corollary 6.1), the jump-sine SDE
  (Corollary 6.2), countable, continuous, and Cantor-set time-scale examples (Examples 6.3–6.4),
  and a non-vacuity witness on the Cantor set $K_3$.

### Reusable Mathematical Infrastructure (`PaperLib/`)

- `PaperLib.Topology.FixedPoint.ClarkeDirectional`: Clarke's (1976) directional contraction
  fixed-point theorem proved from Ekeland's variational principle.
- `PaperLib.Analysis.TimeScales.GuseinovMeasure`: Pushforward characterization of the Guseinov
  measure $\lambda_\Delta = \bar\rho_\star \lambda$, subtype delta measure, and Lebesgue
  decomposition on time scales.
- `PaperLib.Probability.Gaussian.AbstractWiener`: General abstract Wiener spaces $(H, E, \mu)$,
  Paley–Wiener linear isometry, Cameron–Martin quasi-invariance density, and Cameron–Martin–Segal
  singularity dichotomy.
- `PaperLib.Probability.Gaussian.ZeroPath`: Vanishing continuous path spaces $C_0(T, \mathbb{R})$
  and the standard Wiener measure on $C_0([0, 1], \mathbb{R})$.
- `PaperLib.Probability.Gaussian.CameronMartinSpace`: Classical Cameron–Martin space $H^1$ on
  $[0, 1]$ and abstract Wiener space structure of the standard Wiener measure.
- `PaperLib.Probability.StochasticCalculus.KailathZakai`: Kailath–Zakai Theorem 1 on Wiener
  space ($L^2_a \Rightarrow \ll$ and $L^\infty_a \Rightarrow \sim$), proved from predictable
  difference-quotient approximation, Novikov's criterion, and Girsanov's theorem.

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2103_12093.*`) |
|---|---|
| Section 2.1, Eqs. `(inversima)`, `(guseinovvalues)`, `(Hilgerdecomp)` | `IsUnitTimeScale`, `IsUnitTimeScale.inv_rho_Icc`, `IsUnitTimeScale.deltaMeasure_singleton_eq_mu`, `IsUnitTimeScale.deltaMeasure_Icc_eq_sigma_sub`, `IsUnitTimeScale.lebesgue_decomp_lintegral` |
| Definition 2.1 (`Hilgerclasse`, L174) | `IsUnitTimeScale.isRightScattered_iff_mu_pos`, `isRightDense_iff_mu_eq_zero`, `isLeftScattered_iff_rho_lt`, `isLeftDense_iff_rho_eq` |
| Section 2.2 ($C_{\mathbb{T}}, \mu_{\mathbb{T}}$ uniqueness) | `ZeroPathSpace`, `restrictMap`, `sampledWienerMeasure`, `sampledWienerMeasure_eq_of_fidi` |
| Section 2.3 ($H_{\mathbb{T}}, \mathcal{F}_t, \mathcal{F}_t^\nu$) | `SampledCameronMartin`, `SampledCameronMartin.toZeroPath`, `naturalFiltration`, `completedFiltration`, `processFiltration` |
| Definition 2.2 ($L^2_a(\mu_{\mathbb{T}}, H_{\mathbb{T}})$, L212) | `adaptedL2Submodule`, `AdaptedL2Shift`, `IsBoundedAdaptedShift` |
| Proposition 2.3 (closedness of $L^2_a$, L221) | `isClosed_adaptedL2Submodule` |
| Proposition 3.1 (`JDEF`, L241) | `restrictCM`, `restrictCMAdjoint`, `restrictCM_surjective`, `restrictCMAdjoint_eq_adjoint`, `isometry_restrictCMAdjoint`, `restrictCM_comp_restrictCMAdjoint` |
| Proposition 3.2 (`abstractWiener`, L248) | `isAbstractWienerSpace_sampledWienerMeasure`, `charFunDual_sampledWienerMeasure` |
| Section 3.2 (sampled Brownian motion, L261) | `IsSampledBrownianMotion`, `isSampledBrownianMotion_of_map_eq`, `map_eq_sampledWienerMeasure_of_isSampledBrownianMotion` |
| Proposition 3.3 (Paley–Wiener indicator, L273) | `paleyWienerIso`, `indicatorCM`, `paleyWienerIso_indicatorCM_ae`, `paleyWienerIso_indicatorCM_ae_add_mu` |
| Theorem 4.1 (`HCMtheorem`, L289) | `cameronMartinSegal_absolutelyContinuous_iff`, `cameronMartinSegal_mutuallySingular_iff`, `cameronMartinSegal_withDensity`, `cameronMartinSegal_equivalent` |
| Lemma 4.2 (`Lemmabs`, L301) | `shiftTransport`, `map_shiftTransport_absolutelyContinuous`, `map_shiftTransport_equivalent` |
| Section 5 ($\kappa_X$, generating sampled BM, L329) | `IsGeneratingSampledBrownianMotion`, `kappaMap`, `toZeroPath_kappaMap_ae` |
| Theorem 5.1 (`theorem2`, L332) | `theorem2`, `exists_fixedPoint_transport_of_contraction` |
| Corollary 6.1 (`sdecorollary`, L361) | `sdecorollary` |
| Corollary 6.2 (`Corollaire2`, L389) | `sinJumpDrift`, `corollaire2` |
| Example 6.3 (countable & continuous time scales, L399) | `countableTimeScale`, `example_countable_timeScale`, `unitIntervalTimeScale`, `example_unitInterval_timeScale` |
| Example 6.4 (Cantor set $K_3$ sampling, L410) | `cantorTimeScale`, `isUnitTimeScale_cantorTimeScale`, `example_cantor_sde`, `cantor_sde_nonvacuity_witness` |
