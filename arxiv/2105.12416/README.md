# A Small-Time Approximation for the Solution to the Zakai Equation (`arXiv:2105.12416`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alberto Lanconelli and Ramiro Scorolli, *"A small time approximation for the solution to the Zakai Equation"*, *Potential Analysis* (2021), [`arXiv:2105.12416v1`](https://arxiv.org/abs/2105.12416v1) (DOI: [`10.1007/s11118-021-09950-z`](https://doi.org/10.1007/s11118-021-09950-z)).

## Formalization Notes

### Statement Discrepancies, Clarified Hypotheses, and Formalization Repairs (`arXiv:2105.12416v1`)

This note records statement discrepancies and clarified standing/carrier hypotheses in `main.tex` (`arXiv:2105.12416v1`), together with their standard-Lean-axiom counterexamples under `Assumption1` and the repairs formalized in `Papers.arxiv_2105_12416`:

1. **Missing growth factor $M$ in Mao's increment bound (`main.tex:384`), Eq. (1.9) (`main.tex:186`), and unsquared $|b^\star(x)|$ in Eq. (1.6) (`main.tex:154`)**:
   - In Section 1 (`main.tex:154`), Eq. (1.6) defines the growth constant $M > 0$ via $\max\{|a(x)|^2, |b^\star(x)|\} \le M(1 + |x|^2)$, and in Section 2 (`main.tex:383-385`) the proof of Theorem 1.3 invokes X. Mao, *Stochastic Differential Equations and Applications*, 2nd ed. (Horwood, 2008, Chapter 2, Theorem 4.3) to write
     $$\hat{\mathbb{E}}[|\hat{\xi}_{T-s}^x - \hat{\xi}_r^x|^2] \le 2(1 + |x|^2)(1 + T)\exp(2(\sqrt{M} + M/2)T)|T - s - r|,$$
     propagating into the displayed constant $\mathcal{C}$ in Theorem 1.3 (Eq. (1.9), `main.tex:186`) without a leading factor $M$ (respectively $\sqrt{M}$).
   - Mao's Theorem 4.3 requires quadratic linear growth $|b^\star(x)|^2 \le M(1 + |x|^2)$ and $\|\sigma(x)\|_{\mathrm{HS}}^2 = \operatorname{tr} a(x) \le M(1 + |x|^2)$ and carries an explicit multiplicative factor $M$ in front of $2(1 + |x|^2)(1 + T)\exp(\cdots)|t - s|$.
   - **Standard-Lean-axiom counterexamples under `Assumption1`**:
     - `Papers.arxiv_2105_12416.exists_assumption1_sde_not_mao_bound_without_M` (`FilteringSetup.lean`) constructs a $d = 1$ system satisfying `Assumption1`, `IsObservationLipschitzConst h 1`, and `IsAdjointGrowthConst b σ 160000` (with $b \equiv 0$, $\sigma \equiv 20$, standard Gaussian density $u_0$, $h(x) = \sin x$, $L = 1$, $M = 160000$, $T = 10^{-10}$, $x = 0$, $s = 0$, $r = 0$) for which $\hat{\mathbb{E}}[|h(\hat{\xi}_{T-s}^0) - h(\hat{\xi}_r^0)|^2] > 2.01 \cdot L^2 T > L^2 \cdot 2(1 + |0|^2)(1 + T)\exp(2(\sqrt{M} + M/2)T)|T - s - r|$, refuting the factor-$M$-free bound in `main.tex:384` (standing-hypothesis non-vacuity: `Papers.arxiv_2105_12416.exists_assumption1_witness`).
     - `Papers.arxiv_2105_12416.exists_adjoint_growth_bound_mismatch` (`FilteringSetup.lean`) exhibits a $d = 2$ system satisfying `Assumption1` and $\max\{|a(x)|^2, |b^\star(x)|\} \le 4(1 + |x|^2)$ for which $|b^\star(0)|^2 = 16 > 4(1 + |0|^2)$.
   - **Sharp repair**: `IsAdjointGrowthConst` (`Operators.lean`) incorporates $\|b^\star(x)\|^2 \le M(1 + \|x\|^2)$ and $\sum_{i,k}\sigma_{ik}(x)^2 \le M(1 + \|x\|^2)$ (proved to exist for every `Assumption1` system in `exists_growth_const`), `approxConstant` includes the sharp factor $\sqrt{M}$ (`approxConstant = √M * paperApproxConstant`), Theorem 1.3 is proved in full with `approxConstant` (`zakai_smallTime_kolmogorov_approx_pointwise`, `zakai_smallTime_kolmogorov_approx`), and `zakai_smallTime_kolmogorov_approx_paperConst_of_le_one` recovers the exact displayed constant `paperApproxConstant` whenever $M \le 1$.

2. **Summation and differentiation index in the zeroth-order formal-adjoint potential $c(x)$ (`main.tex:244`)**:
   - In Section 2 (`main.tex:236-244`), the formal adjoint $\mathcal{L}_x^\star$ of $\mathcal{L}_x f(x) = \frac{1}{2}\sum_{i,j=1}^d a_{ij}(x)\partial^2_{x_i x_j} f(x) + \sum_{i=1}^d b_i(x)\partial_{x_i} f(x)$ writes the zeroth-order potential as
     $$c(x) := \sum_{i=1}^d \left(\frac{1}{2}\sum_{j,k=1}^d \partial^2_{x_j x_k} a_{ij}(x) - \partial_{x_k} b_i(x)\right),$$
     summing $a_{ij}$ over three indices $(i,j,k)$ and writing $\partial_{x_k} b_i(x)$ in place of $\partial_{x_i} b_i(x)$.
   - **Standard-Lean-axiom counterexamples**:
     - `Papers.arxiv_2105_12416.exists_assumption1_adjointPotential_index_mismatch` (`ConditionalProjection.lean`) constructs a $d = 2$ system satisfying `Assumption1` with divergence-free shear drift $b(x_1, x_2) = (\sin x_2, 0)$ (in Lean's 0-indexed `Fin 2` coordinates $(x_0, x_1)$, $b(x_0, x_1) = (\sin x_1, 0)$) and $\sigma(x) = I_2$, for which $\nabla \cdot b \equiv 0$ so `adjointPotential b σ 0 = 0` and $\mathcal{L}_x^\star(1)(0) = 0$, whereas both the unbound $k = 2$ (0-indexed $k = 1$) literal formula and the summed-$k$ formula evaluate at $x = 0$ to $-1 \ne 0$ (and `Papers.arxiv_2105_12416.not_formalAdjoint_with_zero_potential_2d` in `Operators.lean` gives a linear-drift benchmark).
   - **Sharp repair**: `adjointPotential` (`Operators.lean`) implements $c(x) = \frac{1}{2}\sum_{i,j=1}^d \partial^2_{x_i x_j} a_{ij}(x) - \sum_{i=1}^d \partial_{x_i} b_i(x)$ as uniquely determined by integration by parts, and all downstream Feynman–Kac and Theorem 1.3 proofs use this repaired operator `formalAdjoint`.

3. **Clarified standing and carrier hypotheses (`main.tex:131-145, 264-266`)**:
   - `Assumption1.σ_lipschitz` (`Operators.lean`): explicit global Lipschitz continuity of the dispersion entries $\sigma_{ik}$, tacit in `main.tex:131-145` when invoking Benth–Deck–Potthoff–Våge (1998) and Mao (2008) since $C^3_b$ regularity of $a = \sigma\sigma^{\mathsf{T}}$ alone does not prevent non-Lipschitz orthogonal factorizations of $\sigma$.
   - `IsKolmogorovCauchySolution.quad_growth` (`Operators.lean`): uniform quadratic spatial growth $|v(t,x,y)| \le C_v(1 + \|x\|^2 + y^2)$ on $[0, T] \times \mathbb{R}^d \times \mathbb{R}$, tacit in Freidlin (1985, Chapter II, Theorem 1.1) cited at `main.tex:266` to guarantee uniqueness and the Feynman–Kac representation against Tychonoff non-uniqueness.
   - `FilteringSystem.X₀_memLp` and `hX : IsMultiItoSDESolution` (`FilteringSetup.lean`): finite second moment $X_0 \in L^2(\mathbb{P})$ (equivalently $\int_{\mathbb{R}^d} \|x\|^2 u_0(x)\,\mathrm{d}x < \infty$ in `canonicalFilteringSystem`), inherited from the shared `PaperLib` carrier `ProbabilityTheory.IsMultiItoSDESolution`; this scopes Assumption 1.1(2) (`main.tex:142`) from general bounded probability densities $u_0$ to those with finite second moment, while the Theorem 1.3 error bound itself depends only on $|u_0|_\infty$.

## Source & Attribution

- **Title**: *A small time approximation for the solution to the Zakai Equation*
- **Author(s)**: Alberto Lanconelli, Ramiro Scorolli
- **Copyright**: Copyright © 2021 Alberto Lanconelli, Ramiro Scorolli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12416v1 (`arXiv:2105.12416v1`); DOI: https://doi.org/10.1007/s11118-021-09950-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

In `Assumption1`, component functions $b_i, a_{ij} : \mathbb{R}^d \to \mathbb{R}$ are typed with scalar codomain $\mathbb{R}$ matching Eq. (1.4) and Section 2; see [Formalization Notes](#formalization-notes) for the repaired growth factor $\sqrt{M}$ in Eq. (1.9), the formal-adjoint potential $c(x)$, and the clarified hypotheses $\sigma_{\text{lipschitz}}$, `quad_growth`, and `X₀_memLp`.

- [`Papers/arxiv_2105_12416/Operators.lean`](Papers/arxiv_2105_12416/Operators.lean):
  - Instantaneous diffusion matrix $a_{ij}(x) = \sum_{k=1}^d \sigma_{ik}(x)\sigma_{jk}(x)$ (`diffusionMatrix`, Eq. (1.4)) and uniform ellipticity (`IsUniformlyElliptic`).
  - Standing regularity and ellipticity hypotheses (`Assumption1`, Assumption 1.1), observation Lipschitz constant $L > 0$ (`IsObservationLipschitzConst`, `exists_lipschitz_const`, Eq. (1.5)), and quadratic-growth constant $M > 0$ (`IsAdjointGrowthConst`, `exists_growth_const`, Eq. (1.6), Remark 1.2).
  - Signal generator $\mathcal{L}_x$ (`signalGenerator`), formal adjoint drift $b^\star$ (`adjointDrift`), zeroth-order adjoint potential $c$ (`adjointPotential`), principal adjoint $\mathtt{L}_x^\star$ (`principalAdjoint`), full adjoint $\mathcal{L}_x^\star$ (`formalAdjoint`), and the degenerate Kolmogorov-type Cauchy problem (`IsKolmogorovCauchySolution`, Eq. (1.7), Eq. (2.1)).
  - Gaussian $L^{q_2}$ moment constant $\kappa(q_2)$ (`gaussianLpMomentConst`), repaired and literal small-time error constants (`approxConstant`, `paperApproxConstant`, Eq. (1.9)), non-degenerate `Assumption1` witness (`exists_assumption1_witness`), and 2D formal-adjoint benchmark (`not_formalAdjoint_with_zero_potential_2d`).
- [`Papers/arxiv_2105_12416/WienerExponentialEstimate.lean`](Papers/arxiv_2105_12416/WienerExponentialEstimate.lean):
  - **Lemma 2.1** (`wienerIntegral_sub_exp_eLpNorm_le`): $L^q(\mathbb{P}_1)$ stability estimate for Doléans–Dade exponentials of bounded deterministic Wiener integrals $\int_0^T f(s)\,dY_s$.
  - Constant-averaging Wiener integral identities (`wienerIntegral_const_avg_eq`, `norm_sq_const_avg_eq`), orthogonal Gaussian conditional expectation identity (`condExp_exp_wienerIntegral_orthogonal`, Remark 1.4), exact double-integral evaluation $T / \sqrt{3}$ (`double_integral_abs_sub_eq`), and explicit constant assembly (`explicit_smallTime_constant_assembly`).
- [`Papers/arxiv_2105_12416/FilteringSetup.lean`](Papers/arxiv_2105_12416/FilteringSetup.lean):
  - Coupled signal–observation system (`FilteringSystem`, Eq. (1.2), Eq. (1.3)), Girsanov decoupling measure $\mathbb{Q}$ / $\mathbb{P}_1$ (`FilteringSystem.girsanov_decoupling`), and canonical Wiener-space filtering witness (`canonicalFilteringSystem`, `exists_filteringSystem_witness`).
  - Counterexamples under `Assumption1` for Mao's increment bound without the leading factor $M$ (`exists_assumption1_sde_not_mao_bound_without_M`) and the unsquared drift norm in Eq. (1.6) (`exists_adjoint_growth_bound_mismatch`).
- [`Papers/arxiv_2105_12416/ConditionalProjection.lean`](Papers/arxiv_2105_12416/ConditionalProjection.lean):
  - Regular Zakai data verification (`Assumption1.isRegularZakaiData`), existence of the Zakai SPDE solution (`FilteringSystem.exists_zakai_solution`, Eq. (1.1)), well-posedness and Mao increment bound for the adjoint SDE family (`exists_adjoint_sde_family`, Eq. (2.2)), and Feynman–Kac formula for the time-rescaled Kolmogorov PDE (`kolmogorov_rescaled_feynmanKac_eq`, Eq. (2.3)).
  - **Remark 1.4** (`zakai_condExp_given_obsIncrement`): exact identity $\mathbb{E}^{\mathbb{Q}}[u(T, x) \mid Y_T - y_0] = \exp((Y_T - y_0)^2 / (2T))\,v(T, x, Y_T - y_0)$ almost surely under $\mathbb{P}_1$, plus the `Assumption1`-inhabited formal-adjoint potential counterexample (`exists_assumption1_adjointPotential_index_mismatch`).
- [`Papers/arxiv_2105_12416/MainTheorem.lean`](Papers/arxiv_2105_12416/MainTheorem.lean):
  - **Theorem 1.3** (`zakai_smallTime_kolmogorov_approx_pointwise` and uniform supremum version `zakai_smallTime_kolmogorov_approx`, Eq. (1.8), Eq. (1.9)): for all $0 < T < 1$, $K > 0$, and exponents $q, q_1, q_2 \ge 1$ with $q_1^{-1} + q_2^{-1} = q^{-1}$,
    $$\sup_{\|x\| \le K}\|u(T, x) - \exp((Y_T - y_0)^2 / (2T))\,v(T, x, Y_T - y_0)\|_{L^q(\Omega, \mathbb{P}_1)} \le \mathcal{C}\,T.$$
  - Specialization when $M \le 1$ (`zakai_smallTime_kolmogorov_approx_paperConst_of_le_one`) recovering the exact displayed constant `paperApproxConstant` in Eq. (1.9), closed-form smooth Gaussian-transport Kolmogorov solution (`gaussianTransportKolmogorov`, `isKolmogorovCauchySolution_gaussianTransport`), and end-to-end non-vacuity witness in every dimension $d \ge 1$ (`exists_main_theorem_witness`).
