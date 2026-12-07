# Formalization of `arXiv:2105.07478`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing compiled Sections 2–4 of Arnaud Ducrot, Hao Kang, and Pierre Magal, *"A short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model"* (`arXiv:2105.07478`, DOI `10.1090/proc/15892`, source snapshot `main.tex` dated 2023-04-28), together with the formal adjustments applied in Lean and verified counterexamples on genuine canonical carriers satisfying all standing paper hypotheses.

---

### 1. Sign in the Resolvent Formula for `B_ν` (`main.tex:419, 473`, Lemma 3.6)

- **Source text**: In the unnumbered second lemma of Section 3 (`main.tex:393-421`, lines `419` and `473`), the boundary parameter in $(\lambda I - B_\nu)^{-1}\binom{\alpha}{\psi} = \binom{0}{\varphi}$ is written as
  $$\alpha_1 := \Delta(\nu, \lambda)^{-1}\left[\alpha - \partial_w f(\nu, \overline{w}_\nu)\int_0^\infty b(a)\int_0^a e^{-(\lambda+m)(a-s)}\psi(s)\,ds\,da\right].$$
- **Note**: In the forward identity at `main.tex:449`,
  $$\widehat{\alpha} = \alpha - \partial_w f(\nu, \overline{w}_\nu)\int_0^\infty b(a)\left[e^{-(\lambda+m)a}\alpha + \int_0^a e^{-(\lambda+m)(a-s)}\varphi(s)\,ds\right]da = \Delta(\nu,\lambda)\alpha - c_\varphi.$$
  Solving for $\alpha$ in terms of $\widehat{\alpha}$ and $\varphi = \widehat{\varphi}$ adds $c_{\widehat{\varphi}}$ to $\widehat{\alpha}$, giving a **`+`** sign rather than `-`:
  $$\alpha_1 = \Delta(\nu, \lambda)^{-1}\left[\alpha + \partial_w f(\nu, \overline{w}_\nu)\int_0^\infty b(a)\int_0^a e^{-(\lambda+m)(a-s)}\psi(s)\,ds\,da\right].$$
- **Lean repair & counterexample**:
  - Amended in [`Spectrum.lean`](Papers/arxiv_2105_07478/Spectrum.lean) (`linearizedResolventAlpha1`, `resolvent_complexLinearizedOperator_eq`, `resolvent_complexLinearizedOperator_density_ae`).
  - Verified counterexample in [`Examples.lean`](Papers/arxiv_2105_07478/Examples.lean) for $m = 1$, $b \equiv 1$, $f(\nu, w) = \tfrac{1}{2}w$, $\overline{w} \equiv 0$, $\lambda = 0 \in \Omega$, $\alpha = 0$, $\psi(s) = e^{-s}$: `erratum1_alpha_values` shows $\alpha_1^{\text{printed}} = -1$ whereas $\alpha_1^{\text{repaired}} = +1$, `erratum1_printed_alpha_fails` proves $(0 I - B_0)(0, \varphi_{\text{printed}}) \neq (0, \psi)$, and `erratum1_repaired_alpha_solves` confirms $(0 I - B_0)(0, \varphi_{\text{repaired}}) = (0, \psi)$.

---

### 2. Regularity Domain and Chain-Rule Factor in Lemma 4.2 (`main.tex:580-589, 624`)

- **Source text**: Lemma 4.2 (`main.tex:580-589`) states that $G : \mathbb{R} \times C_{2\pi}(\mathbb{R}) \to C_{2\pi}(\mathbb{R})$, $G(\omega, x)(t) = \int_0^\infty \chi(l) x(t - \omega l)\,dl$, is continuously differentiable with respect to $\omega \in \mathbb{R}$ with partial derivative
  $$\partial_\omega G(\omega, x)(t) = \int_0^\infty x(t - \omega l)\,\mu_\tau(dl) = L_\omega(x)(t),$$
  obtained at `main.tex:624` via integration by parts of $-\int_0^\infty x'(t - \omega l) l \chi(l)\,dl$ against $d\mu_\tau(l)$.
- **Note**:
  1. **Chain-rule factor at $\omega \neq 0$**: Since $\frac{d}{dl}[x(t - \omega l)] = -\omega x'(t - \omega l)$, integrating $-\int_0^\infty x'(t - \omega l)\tau(l)\,dl$ by parts yields
     $$\partial_\omega G(\omega, x) = -\omega^{-1} L_\omega(x) \qquad (\omega \neq 0),$$
     introducing the missing factor $-\omega^{-1}$. Consequently, at `(4.7)` (`main.tex:689`) and in `main.tex:760, 824, 844, 867, 872`, $\partial_\omega \partial_x F(\omega, \nu, \overline{w}_\nu)(x) = +\omega^{-1}\partial_w f(\nu, \overline{w}_\nu) L_\omega(x)$ for $\omega \neq 0$ (which reverses the sign of the $\tilde{\omega}$-column of the $2 \times 2$ harmonic linear system in Lemma 4.4 without changing invertibility or the determinant condition `(4.11)`).
  2. **Non-differentiability at $\omega = 0$**: For non-smooth $x \in C_{2\pi}(\mathbb{R})$, $\omega \mapsto G(\omega, x)$ need not be differentiable at $\omega = 0$.
- **Lean repair & counterexamples**:
  - Repaired on $\omega \neq 0$ in [`BoundedVariation.lean`](Papers/arxiv_2105_07478/BoundedVariation.lean) (`hasDerivAt_delayAvgMap_fst`, `hasFDerivAt_delayAvgMap`, `contDiffAt_delayAvgMap`) and [`LinearizedInvertibility.lean`](Papers/arxiv_2105_07478/LinearizedInvertibility.lean) (`hasDerivAt_periodicLinearizedX_omega`, `desingularizedLinearizedCLM`). Note that the Hopf bifurcation curve stays near $\omega_0 = 1 > 0$.
  - Formal disproofs in [`Examples.lean`](Papers/arxiv_2105_07478/Examples.lean) under $m = 1$, $b \equiv 1$ (satisfying Assumption 3.2 via `isFertilityRegular_expUnit`):
    - `not_differentiableAt_delayAvgMap_zero_absSin` proves $\omega \mapsto G(\omega, |\sin|)$ is not differentiable at $\omega = 0$ ($G(\omega, |\sin|)(0)$ is even in $\omega$ yet bounded below by $c_0 \omega$ with $c_0 > 0$ for $\omega \in (0, 1)$).
    - `erratum2_delayAvg_deriv_ne_stieltjesDelay` (from `deriv_delayAvgMap_expUnit_cosMode_at_two` and `stieltjesDelayCLM_expUnit_cosMode_at_two`) proves $\partial_\omega G(2, \cos)(0) = -4/25 \neq 8/25 = L_2(\cos)(0)$.

---

### 3. Endpoint Convention in Folland's Integration-by-Parts Formula `(3.1)` (`main.tex:273-276, 851`)

- **Source text**: Equation `(3.1)` (`main.tex:274-276`, citing Folland Theorem 3.36) prints
  $$\int_a^b G(s)\,\mu_F(ds) = [G(b)F(b-) - G(a)F(a+)] - \int_a^b G'(s)F(s)\,ds$$
  for $C^1$ functions $G$ and right-continuous BV functions $F$, while `main.tex:851` evaluates $\int_0^M \cos l\,\mu_\tau(dl)$ as $[\cos M\,\tau(M) - \cos 0\,\tau(0)] + \int_0^M \tau(l)\sin l\,dl$ using the right-limit value $\tau(M) = \tau(M+)$.
- **Note**: In Folland Theorem 3.36, the boundary term $G(b)F(b-) - G(a)F(a+)$ corresponds to the **open** interval $(a, b)$, whereas integration over the **half-open** interval $(a, b]$ includes any jump atom at $b$ and yields $G(b)F(b) - G(a)F(a)$ when $F$ is right-continuous.
- **Lean repair & counterexample**:
  - [`BoundedVariation.lean`](Papers/arxiv_2105_07478/BoundedVariation.lean) proves both exact identities: `integral_Ioo_halfLineStieltjesMeasure_ibp` on $(a, b)$ and `integral_Ioc_halfLineStieltjesMeasure_ibp` on $(a, b]$ (the form used at `main.tex:851` to obtain `integral_cos_stieltjesMeasure_ageWeightedKernel` and `integral_sin_stieltjesMeasure_ageWeightedKernel`).
  - `erratum1_folland_endpoint_discrepancy` in [`Examples.lean`](Papers/arxiv_2105_07478/Examples.lean) checks $(a, b] = (0, 1]$ with $F = \mathbf{1}_{[1, \infty)}$ and $G \equiv 1$, where $\int_{(0,1]} 1\,d\mu_F = 1 \neq 0$.

## Source & Attribution

- **Title**: *A short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model*
- **Author(s)**: Arnaud Ducrot, Hao Kang, Pierre Magal
- **Copyright**: Copyright © 2023 Arnaud Ducrot, Hao Kang, Pierre Magal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07478 (`arXiv:2105.07478v1`); DOI: https://doi.org/10.1090/proc/15892; Proceedings of the American Mathematical Society (source snapshot updated 2023-04-28 in the source archive)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source coverage**: All compiled definitions, assumptions, lemmas, remarks, and Theorem 4.1 from Sections 1–4 of `main.tex` (stopping cleanly before the commented draft at line 1061) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with concrete biological Ricker + Gamma-3 witnesses and formal counterexamples documenting the statement notes in `## Formalization Notes`.

## Canonical Mathematical Carriers

- **Age Sobolev space** $W^{1,1}((0, \infty), \mathbb{R})$: `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 1` (`AgeSobolev`, with trace representative `ageEval` and FTC constructor `ageSobolevOfFTC`).
- **State space** $X = \mathbb{R} \times L^1((0, \infty), \mathbb{R})$ with $\ell^1$ product norm $|\alpha| + \|\psi\|_{L^1}$: `WithLp 1 (ℝ × Lp ℝ 1 halfLineMeasure)` (`StateSpace`) and closed subspace `X₀ = {0} × L¹` (`stateSpaceZeroSubmodule`, `StateSpaceZero`).
- **$C_0$-semigroup & generator**: `TauCeti.Semigroups.StronglyContinuousSemigroup` (`ageSemigroup`, `(ageSemigroup m).generator = ageOperatorPart m`).
- **Unbounded operators, complexification & resolvent**: `LinearPMap`, `LinearPMap.complexify`, `LinearPMap.IsResolventAt`, `LinearPMap.resolvent` (`ageOperator`, `linearizedOperator`, `complexAgeOperator`, `complexLinearizedOperator`).
- **Bounded variation & Borel Stieltjes measure**: `BoundedVariationOn`, `eVariationOn`, `BoundedVariationOn.vectorMeasure`, `MeasureTheory.SignedMeasure` (`pointwiseVariation`, `IsBoundedVariationHalfLine`, `halfLineStieltjesMeasure`).
- **Periodic continuous functions** $C_{2\pi}(\mathbb{R})$: `C(AddCircle (2 * Real.pi), ℝ)` (`PeriodicCont`), Fourier orthogonality, and topological complementation `Submodule.IsTopCompl harmonicSubspace harmonicComplement`.
- **Compactness & Fredholm/Weyl theory**: `IsCompactOperator`, `ContinuousLinearMap.IsWeyl`, `ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective`.
- **Banach Implicit Function Theorem**: `ContDiffAt.implicitFunction` (used both for the eigenvalue branch $\lambda(\nu)$ and for Crandall–Rabinowitz bifurcation of $h$).

## Modules & Source Correspondence

| Module | Source reference (`main.tex`) | Principal Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2105_07478/Defs.lean) | Sec. 1–3 (`155–509`, Assumption 3.2, Assumption 3.4, Assumption 3.7) | `AgeSobolev`, `ageEval`, `ageSobolevOfFTC`, `StateSpace`, `ageOperator`, `birthMap`, `IsClassicalPeriodicSolution`, `IsAbstractCauchySolution`, `pointwiseVariation`, `halfLineStieltjesMeasure`, `IsFertilityRegular`, `IsEquilibriumBranch`, `charFun`, `IsHopfBifurcationPoint` |
| [`WellPosedness.lean`](Papers/arxiv_2105_07478/WellPosedness.lean) | Sec. 2 (`180–252`), Equilibria (`295–351`) | `topologicalClosure_ageOperatorDomain_eq`, `ageOperatorPart`, `ageSemigroup`, `ageSemigroup_generator_eq`, `ageIntegratedSemigroup`, `ageOperator_integral_ageIntegratedSemigroup`, `contDiff_birthMap`, `lipschitzOnWith_birthMap_closedBall`, `isEquilibrium_iff_exists_const`, `hasFDerivAt_birthMap_equilibrium` |
| [`BoundedVariation.lean`](Papers/arxiv_2105_07478/BoundedVariation.lean) | Folland Thms 3.29 & 3.36 `(3.1)` (`255–294`), Lemma 4.2 (`580–679`), `848–861` | `pointwiseVariation_eq_eVariationOn_Icc`, `halfLineStieltjesMeasure_Ioc`, `eq_halfLineStieltjesMeasure_of_Ioc`, `integral_Ioc_halfLineStieltjesMeasure_ibp`, `integral_Ioo_halfLineStieltjesMeasure_ibp`, `integrableOn_pow_mul_fertilityKernel`, `tendsto_ageWeightedKernel_atTop_zero`, `integral_cos_stieltjesMeasure_ageWeightedKernel`, `integral_sin_stieltjesMeasure_ageWeightedKernel`, `hasDerivAt_delayAvgMap_fst`, `contDiffAt_delayAvgMap`, `continuousOn_delayAvgCLM` |
| [`Spectrum.lean`](Papers/arxiv_2105_07478/Spectrum.lean) | Sec. 3 (`359–525`), Lemma 3.5, Lemma 3.6, `(3.2)` | `ageResolventCLM`, `isResolventAt_complexAgeOperator`, `analyticOnNhd_resolvent_complexAgeOperator`, `mem_resolventSet_complexLinearizedOperator_iff`, `resolvent_complexLinearizedOperator_eq`, `analyticOnNhd_charFun`, `spectrum_linearizedOperator_isolated_eigenvalue_pole`, `isResolventPoleOfOrder_one_at_hopf`, `exists_eigenvalue_branch` |
| [`PeriodicSpace.lean`](Papers/arxiv_2105_07478/PeriodicSpace.lean) | Sec. 4 (`566–741`), Lemma 4.3 (`700–728`) | `PeriodicCont`, `cosMode`, `sinMode`, `harmonicSubspace`, `harmonicComplement`, `harmonicProjCLM`, `complementProjCLM`, `isTopCompl_harmonicSubspace_harmonicComplement`, `delayAvgCLM`, `stieltjesDelayCLM`, `periodicNonlinearMap`, `periodicLinearizedX`, `desingularizedMap` |
| [`LinearizedInvertibility.lean`](Papers/arxiv_2105_07478/LinearizedInvertibility.lean) | `(4.5)`–`(4.8)` (`680–762`), Lemma 4.4 (`764–935`) | `hasFDerivAt_periodicNonlinearMap_equilibrium`, `hasDerivAt_periodicLinearizedX_nu`, `hasDerivAt_periodicLinearizedX_omega`, `harmonicSubspace_le_ker_periodicLinearizedX`, `contDiffOn_desingularizedMap`, `hasFDerivAt_desingularizedMap_snd`, `isCompactOperator_delayAvgCLM`, `isInvertible_id_sub_compactDelayOnComplement`, `desingularizedLinearizedCLE`, `isInvertible_desingularizedLinearizedCLM` |
| [`HopfBifurcation.lean`](Papers/arxiv_2105_07478/HopfBifurcation.lean) | Renewal reduction & Theorem 4.1 (`529–578, 937–948`) | `classicalPeriodicSolution_characteristic_eq`, `periodicNonlinearMap_eq_zero_of_classicalPeriodicSolution`, `isClassicalPeriodicSolution_renewalDensity`, `isAbstractCauchySolution_renewalStateCurve`, `hopf_bifurcation_normalized`, `isHopfBifurcationPoint_rescaled`, `hopf_bifurcation_gurtin_maccamy`, `hopf_bifurcation_gurtin_maccamy_pos` |
| [`Examples.lean`](Papers/arxiv_2105_07478/Examples.lean) | Ricker witness (`155–535`) & `## Formalization Notes` disproofs | `isFertilityRegular_ricker`, `isEquilibriumBranch_ricker`, `charFun_ricker`, `isHopfBifurcationPoint_ricker`, `exists_ricker_hopf_periodic_family`, `erratum1_folland_endpoint_discrepancy`, `erratum1_printed_alpha_fails`, `not_differentiableAt_delayAvgMap_zero_absSin`, `erratum2_delayAvg_deriv_ne_stieltjesDelay` |
