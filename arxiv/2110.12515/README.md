# Perturbation Theory and Linear Partial Differential Equations with Delay (`arXiv:2110.12515`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ismail T. Huseynov and Nazim I. Mahmudov, *Perturbation theory and linear
partial differential equations with delay* (`arXiv:2110.12515`, 2021).

## Scope & Verification Summary

All results of `main.tex` are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or
megatheorems, on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `TauCeti.Semigroups.StronglyContinuousSemigroup` and `StronglyContinuousGroup` for $C_0$-semigroups,
  $C_0$-groups, infinitesimal generators, domains, growth bounds, and complex resolvents;
- `LinearPMap`, `LinearPMap.IsResolventAt`, and `LinearPMap.resolvent` for unbounded closed operators
  and resolvent perturbation;
- `NormedSpace.exp` for bounded operator exponentials;
- `MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi))` and `HilbertBasis`
  (building on `PaperLib.Analysis.PorousMedium.SineBasis1D`) for the 1D Dirichlet heat equation.

Four local Case-1 discrepancies in the preprint's statements (jump/corner regularity in Theorem 5,
insufficiency of $C([-\tau, 0], X)$ initial data for classical solutions in Theorems 12 and 15, the
$(k, l) = (0, 0)$ base case of Theorem 21(i), and the universal quantifier in the Section 4
semigroup-failure counterexample) are formally disproved on genuine carriers and paired with sharp
repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2110_12515.Defs` | Step indicators, positive part, scalar/operator pure delayed exponentials, delayed Dyson–Phillips iterates `dysonTerm` and series `dysonSeries`, solution predicates (`IsFundamentalSolution`, `IsMildNonHomSolution`, `IsClassicalNonHomSolution`, `IsMildHomSolution`, `IsClassicalHomSolution`), and the non-commutative kernel `qOp` ($\mathcal{Q}_k(l\tau)$). |
| `Papers.arxiv_2110_12515.ResolventAndConvolution` | Resolvent perturbation (Lemma 3, Remark 4), semigroup convolution and Leibniz rule (Lemma 14), and resolvent-power Laplace identities. |
| `Papers.arxiv_2110_12515.FundamentalSolution` | Delayed Dyson–Phillips growth bounds, compact uniform convergence, left/right Volterra equations (Remark 6, Corollary 7), sharp Theorem 5 (existence, regularity, DDE, uniqueness), and Remark 2. |
| `Papers.arxiv_2110_12515.FundamentalSolutionLaplace` | Complex Laplace transform of the delayed Dyson–Phillips series (Eqs. (14)–(16), Theorem 5 Part 2), commuting $C_0$-semigroup and $C_0$-group formulas (Theorem 8, Corollaries 9–10), and Erratum 1 counterexamples on $\mathbb{C}$. |
| `Papers.arxiv_2110_12515.HomogeneousSolutions` | Homogeneous Cauchy representation formulas (Theorems 11 and 12, mild and sharp classical repairs), uniqueness, integration-by-parts identity, and the Erratum 2 $\ell^2(\mathbb{N}, \mathbb{C})$ counterexample. |
| `Papers.arxiv_2110_12515.NonHomogeneousSolutions` | Superposition principle, particular solution iterates and series, norm and derivative bounds (Theorem 15), Remark 16, Corollary 17, and the variation-of-constants integral identity Eq. (53). |
| `Papers.arxiv_2110_12515.BoundedOperators` | Section 4 bounded-operator case: $\mathcal{Q}_k(l\tau)$ algebra (Theorem 21, Remark 22), delayed binomial theorem (Lemma 25, Corollary 26), non-permutable and permutable exponential representations (Definitions 18, 24, 28; Theorems 19, 31; Remark 30; Corollary 35), uniform continuity at $0^+$, and the $\mathbb{R}^2$ semigroup-failure counterexample (Errata 3 and 4). |
| `Papers.arxiv_2110_12515.SineBasisHeat` | Dirichlet sine `HilbertBasis` on $L^2([0, \pi], \mathbb{R})$, 1D Dirichlet heat $C_0$-semigroup `heatSemigroup1D`, and spectral/$C^2$ generator characterization. |
| `Papers.arxiv_2110_12515.DelayedHeatEquation` | Section 5 delayed 1D Dirichlet heat equation spectral formulas (Eqs. (77)–(79)), Remarks 37–38, and concrete non-vacuity witness `delayedHeat_nonvacuity`. |
| `Papers.arxiv_2110_12515.VariationOfConstants` | End-to-end combined Theorems 11, 12, and 15 (`IsMildHomSolution`, `IsClassicalHomSolution`, `theorem15_nonHom_mild_closed_form`, `theorem15_nonHom_classical_closed_form`) and Section 5 mild/classical spectral solution theorems (`delayedHeat_mild_solution_hasSum`, `delayedHeat_classical_solution_hasSum`). |

## Paper-to-Lean Correspondence

- **Definition 1 (`main.tex:321–334`)**: `IsFundamentalSolution` (`Defs.lean`)
- **Remark 2 (`main.tex:336–351`)**: `remark2_right_dde` (`FundamentalSolution.lean`)
- **Lemma 3 & Remark 4 (`main.tex:382–416`)**: `lemma3_resolvent_perturbation`, `lemma3_resolvent_perturbation_tsum`, `remark4_resolvent_perturbation_symm`, `remark4_resolvent_perturbation_symm_tsum` (`ResolventAndConvolution.lean`)
- **Theorem 5 & Eqs. (14)–(16) (`main.tex:366–378, 419–599`)**: `norm_dysonSeries_le_pureDelayedExp`, `norm_dysonSeries_le_exp`, `tendstoUniformlyOn_dysonSeries_compact`, `dysonSeries_volterra`, `theorem5_isFundamentalSolution`, `theorem5_isFundamentalSolution_unique` (`FundamentalSolution.lean`), `dysonSeries_laplace_eq_resolvent`, `erratum_theorem5_not_continuous_at_zero`, `erratum_theorem5_not_differentiable_at_tau` (`FundamentalSolutionLaplace.lean`)
- **Remark 6 & Corollary 7 (`main.tex:601–626`)**: `remark6_dysonTerm_right_integral`, `dysonSeries_volterra_right`, `corollary7_piecewise_fundamental_solution` (`FundamentalSolution.lean`)
- **Theorem 8, Corollaries 9 & 10 (`main.tex:631–684`)**: `dysonTerm_of_commute`, `corollary9_commuting_semigroup`, `theorem8_commuting_group`, `corollary10_commuting_group_piecewise` (`FundamentalSolutionLaplace.lean`)
- **Theorem 11 (`main.tex:688–742`)**: `theorem11_cauchy_formula_eq_formula2`, `theorem11_classical_representation` (`HomogeneousSolutions.lean`), `theorem11_hom_classical_representation` (`VariationOfConstants.lean`)
- **Theorem 12 (`main.tex:746–762`)**: `theorem12_mild_solution`, `theorem12_classical_solution`, `erratum_theorem12_15_no_classical_solution` (`HomogeneousSolutions.lean`), `theorem12_hom_mild_solution`, `theorem12_hom_classical_solution` (`VariationOfConstants.lean`)
- **Superposition Principle (`main.tex:780–781`)**: `superposition_mild`, `superposition_classical` (`NonHomogeneousSolutions.lean`)
- **Lemma 14 (`main.tex:784–812`)**: `continuousOn_semigroupConv`, `lemma14_semigroupConv_deriv_leibniz`, `lemma14_semigroupConv_deriv_Icc` (`ResolventAndConvolution.lean`)
- **Theorem 15 (`main.tex:814–865`)**: `norm_particularTerm_le`, `norm_particularTerm_deriv_le`, `particularSeries_volterra`, `theorem15_particular_mild`, `theorem15_particular_classical`, `theorem15_nonHom_classical` (`NonHomogeneousSolutions.lean`), `theorem15_nonHom_mild_closed_form`, `theorem15_nonHom_classical_closed_form` (`VariationOfConstants.lean`)
- **Remark 16, Corollary 17 & Eq. (53) (`main.tex:867–916`)**: `particularTerm_succ_eq_reverse`, `corollary17_piecewise_particular_solution`, `particularTerm_eq_dysonTerm_conv`, `particularSeries_eq_dysonSeries_conv` (`NonHomogeneousSolutions.lean`)
- **Section 4 — Definitions 18, 24, 28; Theorems 19, 21, 31; Remarks 22, 30; Lemma 25; Corollaries 26, 35; Uniform Continuity & Counterexample (`main.tex:941–1443`)**: `theorem19_nonpermutable_fundamental_solution`, `theorem21_i_qOp_recurrence_zero`, `theorem21_i_qOp_recurrence`, `erratum_theorem21_i_zero_zero`, `theorem21_ii_qOp_commute`, `remark22_operator_pascal`, `lemma25_delayed_binomial_noncomm`, `corollary26_delayed_binomial_comm`, `definition28_shift_series`, `remark30_tau_zero`, `theorem31_permutable_bounded`, `corollary35_pure_delay`, `corollary35_delay_free`, `tendsto_dysonSeries_ofBounded_zero`, `counterexample_semigroup_failure`, `erratum_counterexample_equality_half` (`BoundedOperators.lean`)
- **Section 5 — Delayed 1D Heat Equation, Eqs. (77)–(79), Remarks 37–38 (`main.tex:1445–1562`)**: `heatSemigroup1D`, `heatSemigroup1D_generator_hasSum`, `heatSemigroup1D_generator_eq_second_deriv` (`SineBasisHeat.lean`), `heatFundamental_hasSum`, `heatSolution_formula2_hasSum`, `heatSolution_formula1_hasSum`, `remark37_unit_params_formula2`, `remark37_unit_params_formula1`, `remark37_pureDelayedExp_eq_tsum`, `remark38_fourier_coeff_eq`, `remark38_fourier_series_formula2`, `remark38_fourier_series_formula1`, `delayedHeat_nonvacuity` (`DelayedHeatEquation.lean`), `delayedHeat_mild_solution_hasSum`, `delayedHeat_classical_solution_hasSum` (`VariationOfConstants.lean`)

## Source & Attribution

- **Title**: *Perturbation theory and linear partial differential equations with delay*
- **Author(s)**: Ismail T. Huseynov, Nazim I. Mahmudov
- **Copyright**: Copyright © 2021 Ismail T. Huseynov, Nazim I. Mahmudov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12515 (`arXiv:2110.12515v2`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Reference source: Ismail T. Huseynov and Nazim I. Mahmudov, *Perturbation theory and linear partial
differential equations with delay*, `arXiv:2110.12515` (`main.tex`).

All four discrepancies below are local, repairable issues (Case 1). Each literal statement is
formally refuted under standard Lean axioms on a genuine carrier satisfying the paper's standing
hypotheses, and every downstream result of the paper is proved under the sharp repaired hypotheses.

### 1. Theorem 5 — Jump at $t = 0$, Corner at $t = \tau$, and Domain Requirement (`main.tex:419–434`, `534`)

- **Source statement**: Theorem 5 (``, `main.tex:419–434`) states that the delayed
  Dyson–Phillips fundamental solution $\mathcal{S}(\cdot; \tau)$ is strongly continuous on
  $[-\tau, \infty)$ and strongly continuously differentiable on $[0, \infty)$ satisfying the delay
  differential equation for all $t \ge 0$. In addition, the termwise differentiation step in
  `main.tex:534` omits the $n = 1$ boundary term $\mathcal{T}(t - \tau) A_1$ when differentiating
  $S_1(t, \tau) = \int_\tau^t \mathcal{T}(t - s) A_1 \mathcal{T}(s - \tau)\,\mathrm{d}s$.
- **Counterexamples**: On the complex Banach space $X = \mathbb{C}$ (matching the Section 2
  standing convention at `main.tex:132`) with the complex-linear trivial $C_0$-semigroup generated
  by $A_0 = 0$ ($\mathcal{T}(t) = I$), $A_1 = I$, and $\tau = 1$, $\mathcal{S}(t; 1)(1) = 0$ on
  $[-1, 0)$, $\mathcal{S}(t; 1)(1) = 1$ on $[0, 1]$, and $\mathcal{S}(t; 1)(1) = t$ on $[1, 2]$.
  Thus $t \mapsto \mathcal{S}(t; 1)(1)$ is discontinuous at $t = 0$ and fails to be two-sided
  differentiable at $t = 1$ (left derivative $0 \neq 1 =$ right derivative). Moreover, for
  unbounded $A_0$, differentiability of $t \mapsto \mathcal{S}(t; \tau) x$ requires
  $x \in \mathcal{D}(A_0)$.
  - Formalized disproofs (standard Lean axioms):
    - `Papers.arxiv_2110_12515.erratum_theorem5_not_continuous_at_zero`
    - `Papers.arxiv_2110_12515.erratum_theorem5_not_differentiable_at_tau`
- **Sharp repair**: $\mathcal{S}(\cdot; \tau)$ vanishes on $[-\tau, 0)$, satisfies
  $\mathcal{S}(0; \tau) = I$, is strongly continuous on $[0, \infty)$, preserves $\mathcal{D}(A_0)$
  for all $t \ge 0$, and for every $x \in \mathcal{D}(A_0)$ is right-differentiable on $[0, \infty)$
  and two-sided differentiable on $(0, \tau) \cup (\tau, \infty)$ satisfying the DDE. Proved in
  `Papers.arxiv_2110_12515.theorem5_isFundamentalSolution` and
  `Papers.arxiv_2110_12515.theorem5_isFundamentalSolution_unique`.

### 2. Theorems 12 and 15 — Continuity of $\varphi$ Does Not Imply a Classical Solution (`main.tex:746–752`, `814–825`)

- **Source statements**: Theorem 12 (`main.tex:746–752`) and Theorem 15 (`main.tex:814–825`) claim
  that for an arbitrary continuous initial history $\varphi \in C([-\tau, 0], X)$ with
  $\varphi(0) \in \mathcal{D}(A_0)$ (and $g \in C^1([0, \infty), X)$ in Theorem 15), there exists a
  unique classical (strong) solution $u \in C([-\tau, \infty), X) \cap C^1([0, \infty), X)$ with
  $u(t) \in \mathcal{D}(A_0)$ for all $t \ge 0$.
- **Counterexample**: On the complex Banach space $X = \ell^2(\mathbb{N}, \mathbb{C})$ with the
  complex-linear unitary $C_0$-semigroup $(\mathcal{T}(t) x)_n = e^{i(n+1)t} x_n$, $A_1 = I$,
  $\tau = 1$, $g = 0$, and $\varphi(s)_n = \frac{-s}{n+1} e^{i(n+1)s}$ for $s \in [-1, 0]$, we have
  $\varphi \in C([-1, 0], X)$ and $\varphi(0) = 0 \in \mathcal{D}(A_0)$. Yet every mild (hence every
  classical) solution satisfies $(u(1))_n = \frac{1}{2(n+1)}$, so $(n+1)|(u(1))_n| = 1/2 \not\to 0$
  and $u(1) \notin \mathcal{D}(A_0)$; hence no classical solution exists.
  - Formalized disproof (standard Lean axioms):
    - `Papers.arxiv_2110_12515.erratum_theorem12_15_no_classical_solution`
- **Sharp repair**: Assuming $\varphi \in C([-\tau, 0], X)$ (and $g \in C([0, \infty), X)$) yields
  the unique mild solution (`theorem12_mild_solution`, `theorem15_nonHom_mild_closed_form`). Assuming
  $\varphi \in C^1([-\tau, 0], X)$ with $\varphi(0) \in \mathcal{D}(A_0)$ (and
  $g \in C^1([0, \infty), X)$) yields the unique classical solution (`theorem12_classical_solution`,
  `theorem15_nonHom_classical_closed_form`).

### 3. Theorem 21(i) — Base Case $(k, l) = (0, 0)$ (`main.tex:1084–1091`)

- **Source statement**: Theorem 21(i) (`main.tex:1084–1091`) states
  $\mathcal{Q}_{k+1}(l\tau) = A_0 \mathcal{Q}_k(l\tau) + A_1 \mathcal{Q}_k((l-1)\tau)$ for all
  $k, l \in \mathbb{N}_0$.
- **Counterexample**: At $k = 0, l = 0$, the left-hand side is $\mathcal{Q}_1(0) = I$ while the
  right-hand side is $A_0 \mathcal{Q}_0(0) + A_1 \mathcal{Q}_0(-\tau) = 0$, which fails on every
  nontrivial Banach space $X$.
  - Formalized disproof (standard Lean axioms):
    - `Papers.arxiv_2110_12515.erratum_theorem21_i_zero_zero`
- **Sharp repair**: The base case $\mathcal{Q}_1(0) = I$ is `qOp_succ_zero A₀ A₁ 0` (`Defs.lean`);
  for $k_{\mathrm{orig}} \ge 1, l = 0$ the boundary recurrence
  $\mathcal{Q}_{k+2}(0) = A_0 \mathcal{Q}_{k+1}(0)$ is proved in
  `theorem21_i_qOp_recurrence_zero`; for $k_{\mathrm{orig}} \ge 1, l_{\mathrm{orig}} \ge 1$ the full
  recurrence $\mathcal{Q}_{k+2}((l+1)\tau) = A_0 \mathcal{Q}_{k+1}((l+1)\tau) +
  A_1 \mathcal{Q}_{k+1}(l\tau)$ is proved in `theorem21_i_qOp_recurrence`; and the remaining
  $k_{\mathrm{orig}} = 0, l_{\mathrm{orig}} \ge 1$ case reduces to $0 = 0$ via `qOp_succ_of_lt`.

### 4. Section 4 Counterexample — Quantifier Scope and Sign Slip (`main.tex:1415–1443`)

- **Source statement**: After exhibiting $X = \mathbb{R}^2$, $\tau = 1$, $A_0 = I$, $A_1 = -I$, the
  text concludes (`main.tex:1440–1442`) that $\mathcal{S}(t; \tau)\mathcal{S}(s; \tau) \neq
  \mathcal{S}(t + s; \tau)$ "for any $t, s \in [0, 2]$" (and "for any $t, s \ge 0$"). Additionally,
  `main.tex:1429–1431` expands $(t - 1)(s - 1)$ as $ts - t - s - 1$ rather than $ts - t - s + 1$.
- **Counterexample**: For this same system at $t = s = 1/2 \in [0, 2]$, since $t, s, t + s \in [0, 1]$,
  $\mathcal{S}(t; 1) = e^t I$ and hence $\mathcal{S}(1/2; 1)\mathcal{S}(1/2; 1) = \mathcal{S}(1; 1)$.
  - Formalized disproof (standard Lean axioms):
    - `Papers.arxiv_2110_12515.erratum_counterexample_equality_half`
- **Sharp repair**: The semigroup property fails existentially (e.g., at $t = s = 1$, where
  $\mathcal{S}(1; 1)\mathcal{S}(1; 1) = e^2 I \neq (e^2 - e) I = \mathcal{S}(2; 1)$), proved in
  `Papers.arxiv_2110_12515.counterexample_semigroup_failure`.
