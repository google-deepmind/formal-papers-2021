# `arxiv-2104.08468`: A Dissipative Logarithmic-Laplacian Type of Plate Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and decay rates*
- **Author(s)**: Ruy Coimbra Charao, Alessandra Piske, Ryo Ikehata
- **Copyright**: Copyright © 2022 Ruy Coimbra Charao, Alessandra Piske, Ryo Ikehata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08468 (`arXiv:2104.08468v1`); DOI: https://doi.org/10.3934/dcds.2021189; Discrete and Continuous Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

Lean 4 formalization of the Cauchy problem for the dissipative logarithmic-Laplacian plate equation
$$u_{tt} + L u + (I + L)^{-1} u_t = 0, \qquad u(0, x) = u_0(x), \quad u_t(0, x) = u_1(x)$$
on $\mathbb{R}^n$, where $L = \log(I - \Delta)$ is defined via its Fourier symbol $\log(1 + |\xi|^2)$.

All compiled definitions, remarks, lemmas, propositions, and theorems from `main.tex` (lines 1–1922, up to `\end{document}`) are formalized in `Papers/arxiv_2104_08468/` under `namespace Papers.arxiv_2104_08468` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Canonical Shared Carriers

- **Spatial and $L^2$ carriers**: `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume` and `Lp ℂ 2 volume`.
- **Unit-sphere surface area**: `MvPolynomial.sphereSurfaceArea` (`PaperLib.Analysis.MvPolynomial.SphericalZonal`) and `TauCeti.euclideanHausdorffMeasure_sphere_zero_one` (`TauCeti.Geometry.Euclidean.Volume.Sphere`).
- **Sobolev spaces & tempered distributions**: `H^{s}(EuclideanSpace ℝ (Fin n))` (`BesselPotentialSpace` in Mathlib) with `BesselPotentialSpace.inclusion` (`TauCeti.Analysis.Sobolev.BesselPotential.Inclusion`) and `Lp.fourier_toTemperedDistribution_eq` (`TauCeti.Analysis.Distribution.TemperedDistribution.Lp`).
- **Fourier transform and Plancherel**: `MeasureTheory.Lp.bochnerPlancherelEquivEuclideanSpace` and `MeasureTheory.bochnerFourier` from `PaperLib.Analysis.Fourier.BochnerPlancherel`, scaled by $(2\pi)^{n/2}$ in `paperFourier` and `paperFourierLp` to match the unnormalized Fourier transform in `main.tex:98`.
- **Variational solvability**: `IsCoercive.existsUnique_forall_eq` from `TauCeti.Analysis.InnerProductSpace.LaxMilgram`.
- **Semigroups and abstract Cauchy problems**: `TauCeti.Analysis.Semigroups.{Dissipative,Generation.{LumerPhillips,BoundedPerturbation},CauchyProblem}`.

## Module Map

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| [`Papers/arxiv_2104_08468.lean`](Papers/arxiv_2104_08468/) | Public umbrella re-exporting all 14 submodules | Complete paper |
| [`BasicEstimates.lean`](Papers/arxiv_2104_08468/BasicEstimates.lean) | Radial integrals (Lemmas 2.1–2.5), exponential-power bounds, polar coordinates via `MvPolynomial.sphereSurfaceArea` | Sec. 2 (pp. 7–11), notation |
| [`FunctionSpaces.lean`](Papers/arxiv_2104_08468/FunctionSpaces.lean) | Logarithmic weights, `paperFourier` / `paperFourierLp`, bounded multipliers, `L^{1,\kappa}`, Lemma 2.6 | Sec. 1 (p. 2), Sec. 2 (p. 11) |
| [`LogSobolevSpaces.lean`](Papers/arxiv_2104_08468/LogSobolevSpaces.lean) | Hilbert spaces $Y^\delta$ (`YSpace`), Remark 1.1 (`H^\delta \hookrightarrow Y^\delta \hookrightarrow L^2`), $H^s \hookrightarrow Y^1 \hookrightarrow L^2$, norm $I_{0,l}$, operators $L, L^{1/2}, L^{3/2}, (I+L)^{-1}$ | Sec. 1 (pp. 2–5) |
| [`CharacteristicRoots.lean`](Papers/arxiv_2104_08468/CharacteristicRoots.lean) | Discriminant $D(\xi)$, cutoffs $\delta, \eta$, roots $\lambda_\pm$, coefficients $a, b, c$, Lemma 4.1 | Sec. 4 (pp. 19–22) |
| [`FourierSolution.lean`](Papers/arxiv_2104_08468/FourierSolution.lean) | Multipliers $M_0, M_1$, Fourier ODE, pointwise energy `\eqref{Eq8}`, `plateSolution`, `\eqref{energy}` | Sec. 1, Sec. 3, Sec. 4 |
| [`OperatorA.lean`](Papers/arxiv_2104_08468/OperatorA.lean) | Graph space `Y2Graph`, energy space $X = Y^2 \times Y^1$, variational operator $A$, Lemmas 2.7–2.9, $I+L$, $L^{1/2}: Y^2 \to Y^1$ | Sec. 2.1 (pp. 11–14) |
| [`Existence.lean`](Papers/arxiv_2104_08468/Existence.lean) | Skew-adjoint $B$, Lumer–Phillips, bounded perturbation $J$, strong/weak solutions (Theorem 2.1), `\eqref{eq2}` equivalence | Sec. 2.1 (pp. 11, 14–16) |
| [`TotalEnergy.lean`](Papers/arxiv_2104_08468/TotalEnergy.lean) | Higher-order total energy $E(t)$, dissipation identity $\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}t}E(t) + \|u_t\|^2 = 0$, monotonicity | Sec. 2.1 (`main.tex:399–403`) |
| [`MultiplierDecay.lean`](Papers/arxiv_2104_08468/MultiplierDecay.lean) | Cutoff $\delta_0$ (Lemma 3.1), multiplier $\rho$, modified energy (Lemmas 3.2–3.3), Propositions 3.1–3.2 | Sec. 3 (pp. 16–19) |
| [`LowMidFrequency.lean`](Papers/arxiv_2104_08468/LowMidFrequency.lean) | Profile $\varphi_1$, Proposition 4.1, repaired Lemma 4.2 and `(4.14)`, exponential tail of $\varphi_1$ | Sec. 4.1–4.3 |
| [`HighFrequency.lean`](Papers/arxiv_2104_08468/HighFrequency.lean) | Profile $\varphi_2$, remainder decomposition $G_1\dots G_6$, Proposition 4.2 (fixed & uniform `l`), repaired `\eqref{varphi_2baixafrequencia}` | Sec. 4.2(ii)–4.3 |
| [`AsymptoticProfile.lean`](Papers/arxiv_2104_08468/AsymptoticProfile.lean) | Combined profile $\varphi = \varphi_1 + \varphi_2$, Lemmas 4.3–4.5, repaired Theorems 1.1–1.3 | Sec. 4.3–4.4 |
| [`OptimalDecay.lean`](Papers/arxiv_2104_08468/OptimalDecay.lean) | Subcritical and supercritical optimal decay rates (Theorem 1.4 uniform & fixed-`l`, Theorems 1.5–1.6) | Sec. 4.5 (Theorems 1.4–1.6) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2104_08468/ErrataCounterexamples.lean) | Concrete Gaussian intended-domain witness and compiling disproofs of un-repaired claims | Sec. 1, Sec. 4.1–4.3 |

## Source Correspondence Summary

- **Well-posedness & energy identities**:
  - Sobolev embedding chain $H^s \hookrightarrow D(L^{1/2}) = Y^1 \hookrightarrow L^2$ (`main.tex:110–112`): `besselPotentialToYSpaceOne`, `sobolev_ySpaceOne_l2_embeddings`.
  - Remark 1.1 (`main.tex:194`, $H^\delta \hookrightarrow Y^\delta \hookrightarrow L^2$): `besselPotentialToYSpace`, `sobolevInclusion_memY`.
  - Global energy inequality `\eqref{energy}` (`main.tex:120–127`): `plateEnergy_le_initial` (`plateEnergy_antitone`).
  - Equivalence with `\eqref{eq2}` (`main.tex:391–398`): `eq2_pointwise_iff`, `IsEq2PlateSolution`, `theorem_existence_eq2`, `isEq2PlateSolution_iff_isStrongPlateSolution`.
  - Higher-order total energy $E(t)$ (`main.tex:399–403`): `totalEnergyOf`, `hasDerivWithinAt_totalEnergyOf`, `antitoneOn_totalEnergyOf`, `hasDerivWithinAt_totalEnergyOf_eq2`, `antitoneOn_totalEnergyOf_eq2`, `totalEnergy`, `totalEnergy_antitone`.
  - Lemmas 2.7–2.9 (`main.tex:476–575`): `opA_unique`, `coeFn_paperFourierLp_opA`, `domA_subset_memY_three`, `norm_opA_equiv_yNorm_three`, `exists_norm_opA_le`, `memY_three_subset_domA`.
  - Theorem 2.1 (``, `main.tex:645–650`): `theorem_existence_strong`, `theorem_existence_weak` (identifying the unique weak solution on $Y^2 \times Y^1$ with `plateSolution`), and `theorem_existence`.
- **Multiplier energy method (`n ≥ 3`)**:
  - Lemma 3.1 (``): `existsUnique_deltaZero`, `lemma_deltaZero_bounds`.
  - Lemma 3.2 (``): `lemma_modEnergy_equiv`.
  - Lemma 3.3 (``): `lemma_modEnergy_diff_ineq`, `modEnergy_decay`.
  - Proposition 3.1 (``): `proposition_pointwise_energy_decay`, `proposition_pointwise_sol_decay`.
  - Proposition 3.2 (`main.tex:793–844`): `proposition_multiplier_l2_decay`.
- **Asymptotic profiles & optimal decay rates**:
  - Lemma 4.1 (``): `lemma_charRoot_equivalences`.
  - Proposition 4.1 (``): `proposition_lowFrequency`, `proposition_lowFrequency_le`.
  - Repaired Lemma 4.2 (``) and repaired `(4.14)`: `lemma_lowMidFrequency_decay`, `highMidFrequency_decay`.
  - Proposition 4.2 (``): `proposition_highFrequency`, `proposition_highFrequency_uniform`.
  - Repaired `\eqref{varphi_2baixafrequencia}` and `\eqref{estimatevarphi_2low}`: `profilePhi2_lowFreq_decay_fourier`, `profilePhi2_lowFreq_decay`.
  - Lemmas 4.3, 4.4, 4.5: `lemma_profile_phi_approx`, `lemma_profilePhi1_decay`, `lemma_profilePhi2_decay`.
  - Repaired Theorem 1.1 (``): `theorem_diffusive_profile_high_reg`, `theorem_diffusive_profile_low_reg`, `theorem_diffusive_profile` (stated for `plateSolution` for all `0 ≤ l`, agreeing with the unique weak solution `theorem_existence_weak` whenever `l ≥ 1`).
  - Repaired Theorem 1.2 (``): `theorem_wavelike_profile_high_reg`, `theorem_wavelike_profile_low_reg`, `theorem_wavelike_profile`.
  - Repaired Theorem 1.3 (``): `theorem_critical_profile`.
  - Theorem 1.4 (``): `theorem_subcritical_decay_uniform` (with constant `C` and threshold `T₀` depending only on `n`) and `theorem_subcritical_decay`.
  - Theorem 1.5 (``): `theorem_optimal_decay_low_dim`.
  - Theorem 1.6 (``): `theorem_optimal_decay_high_dim`.
- **Non-vacuity**: `exists_intended_domain_initial_data` constructs explicit Euclidean Gaussian initial data $(g_n, g_n)$ in `ErrataCounterexamples.lean` satisfying `MemL1Weighted 1`, `MemY δ` for all `δ ≥ 0`, `fourierMass + fourierMass ≠ 0`, and `0 < initialDataNorm l` simultaneously.

## Formalization Notes

- **Scope note**: Theorems 1.1–1.4 and intermediate estimates are proved in Lean directly for `plateSolution` under the broader hypothesis `0 ≤ l` (which coincides with the unique `IsWeakPlateSolution` trajectory of `theorem_existence_weak` whenever `l ≥ 1`). Remark 1.4 (`main.tex:249`) records that a matching lower bound in the subcritical regime `1 ≤ l ≤ n / 2 - 1` remains open and is not asserted.

The three items below document literal mathematical statement discrepancies in `main.tex` (`arXiv:2104.08468`, DOI `10.3934/dcds.2021189`, compiled lines 1–1922 up to `\end{document}`) that are false under its standing assumptions, together with compiling standard-Lean-axioms genuine-carrier disproofs in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_08468/ErrataCounterexamples.lean) and sharp repaired formalizations.

### 1. Quadratic $I_{0,l}^2$ instead of linear $I_{0,l}$ in Theorems 1.1, 1.2, and 1.3

- **Compiled location**: `main.tex`, Theorems 1.1, 1.2, and 1.3 (``, ``, ``, lines 203–235; proof notes at lines 1651, 1661, 1665).
- **Literal source statement**: Theorems 1.1, 1.2, and 1.3 write
  $$\|u(t, \cdot) - \mathcal{F}_{\xi \to x}^{-1}(\varphi_*(t, \xi))(\cdot)\|_2 \le C I_{0,l}^2 t^{-\gamma}$$
  with the squared initial-data factor $I_{0,l}^2$ on the right-hand side.
- **Mathematical issue**: In Section 4.4 (`main.tex:1605–1665`), the authors obtain squared $L^2$ bounds proportional to $I_{0,l}^2 t^{-2\gamma}$ in Fourier space (`\eqref{28}`–`\eqref{30}`) and then take square roots to apply Plancherel's theorem; taking the square root reduces $I_{0,l}^2$ to $I_{0,l}$ (just as in Theorems 1.4–1.6 at `main.tex:245, 253, 262`), whereas keeping $I_{0,l}^2$ violates linear $1$-homogeneity in $(u_0, u_1)$. Scaling any nonzero pair $(\alpha g_n, \alpha g_n)$ with nonzero approximation error as $\alpha \to 0^+$ makes the left-hand side $O(\alpha)$ while the right-hand side is $O(\alpha^2)$, falsifying the inequality for every $C > 0$ and every $T_0$.
- **Lean disproof**: Proved on genuine Euclidean Gaussian data `gaussianInitLp n` in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_08468/ErrataCounterexamples.lean):
  - Master scaling disproofs: `Papers.arxiv_2104_08468.counterexample_profilePhi1_sq_initialDataNorm`, `Papers.arxiv_2104_08468.counterexample_profilePhi2_sq_initialDataNorm`, `Papers.arxiv_2104_08468.counterexample_profilePhi_sq_initialDataNorm`.
  - Exact branch disproofs: `Papers.arxiv_2104_08468.counterexample_theorem_1_1_branch1_unrepaired`, `Papers.arxiv_2104_08468.counterexample_theorem_1_1_branch2_unrepaired`, `Papers.arxiv_2104_08468.counterexample_theorem_1_2_branch1_unrepaired`, `Papers.arxiv_2104_08468.counterexample_theorem_1_2_branch2_unrepaired`, `Papers.arxiv_2104_08468.counterexample_theorem_1_3_unrepaired`.
- **Sharp repair**: Replace $C I_{0,l}^2$ with the linear factor $C I_{0,l}$ (`initialDataNorm l u₀ u₁`), proved in [`AsymptoticProfile.lean`](Papers/arxiv_2104_08468/AsymptoticProfile.lean) as `theorem_diffusive_profile_high_reg`, `theorem_diffusive_profile_low_reg`, `theorem_diffusive_profile`, `theorem_wavelike_profile_high_reg`, `theorem_wavelike_profile_low_reg`, `theorem_wavelike_profile`, and `theorem_critical_profile`.

### 2. Omitted Cauchy–Schwarz factor $3$ and Plancherel factor $(2\pi)^n$ in Lemma 4.2 and display `(4.14)`

- **Compiled location**: `main.tex`, Lemma 4.2 (``, lines 1156–1164) and display `(4.14)` (Section 4.2(i), line 1190).
- **Literal source statement**:
  - Lemma 4.2 asserts that for some $C_\eta > 0$,
    $$\int_{\eta \le |\xi| \le \delta} |\hat{u}(t,\xi)|^2\,d\xi \le e^{-C_\delta t}\|u_0\|^2 + C_\eta t^2 e^{-C_\delta t}\|u_0\|^2 + t^2 e^{-C_\delta t}\|u_1\|^2.$$
  - Display `(4.14)` asserts
    $$\int_{\delta \le |\xi| \le \sqrt{e-1}} |\hat{u}(t,\xi)|^2\,d\xi \le e^{-t/2}\|u_0\|^2 + \frac{1}{4}t^2 e^{-t/2}\|u_0\|^2 + t^2 e^{-t/2}\|u_1\|^2.$$
- **Mathematical issue**: First, in both three-term estimates (`main.tex:1141–1142, 1187`), squaring the sum of three terms via $|a + b + c|^2 \le 3(|a|^2 + |b|^2 + |c|^2)$ introduces a factor of $3$ that is dropped in lines 1143–1144 and 1188. Second, under the paper's unnormalized Fourier transform convention $\hat{f}(\xi) = \int_{\mathbb{R}^n} e^{-ix\cdot\xi} f(x)\,dx$ (`main.tex:98`), Plancherel's identity gives $\|\hat{f}\|_2^2 = (2\pi)^n \|f\|_2^2$, not $\|\hat{f}\|_2^2 = \|f\|_2^2$. At small $t > 0$ (where $e^{-ct} = 1 - O(t)$ and $t^2 = o(t)$), radial shell data with $u_1 = u_0$ satisfy $|\hat{u}(t,\xi)|^2 = (1 + t + O(t^2))|\hat{u}_0(\xi)|^2$, strictly exceeding both the Fourier-norm and spatial-norm right-hand sides for every $C_\eta \in \mathbb{R}$.
- **Lean disproof**: Proved for every $n \ge 1$ (and every $C_\eta \in \mathbb{R}$ in Lemma 4.2) in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_08468/ErrataCounterexamples.lean):
  - Fourier-norm disproofs (even if $(2\pi)^n$ were absorbed): `Papers.arxiv_2104_08468.counterexample_lemma_lowMidFrequency_unrepaired_fourier` and `Papers.arxiv_2104_08468.counterexample_highMidFrequency_unrepaired_fourier`.
  - Literal spatial-norm disproofs: `Papers.arxiv_2104_08468.counterexample_lemma_lowMidFrequency_unrepaired` and `Papers.arxiv_2104_08468.counterexample_highMidFrequency_unrepaired`.
- **Sharp repair**: Retain factor $3$ on the Fourier-side estimates (`lemma_lowMidFrequency_decay_fourier`, `highMidFrequency_decay_fourier`) and factor $3(2\pi)^n$ on the spatial $L^2$-norm estimates (`lemma_lowMidFrequency_decay`, `highMidFrequency_decay`), proved in [`LowMidFrequency.lean`](Papers/arxiv_2104_08468/LowMidFrequency.lean).

### 3. Omitted Plancherel factor $(2\pi)^n$ and domain shrink $|\xi| \le 1$ in `\eqref{varphi_2baixafrequencia}` and `\eqref{estimatevarphi_2low}`

- **Compiled location**: `main.tex`, Section 4.3, `\eqref{varphi_2baixafrequencia}` (lines 1409–1414, stated for $t \ge 0$, including intermediate lines 1411–1412) and `\eqref{estimatevarphi_2low}` (lines 1570–1572, stated for $t > 0$).
- **Literal source statement**:
  - Lines 1411–1412 write
    $$\int_{|\xi| \le \sqrt{e-1}} |\varphi_2(t,\xi)|^2\,d\xi \le 2 t^2 e^{-t}\int_{|\xi| \le \sqrt{e-1}} |\hat{u}_1|^2\,d\xi + 2 e^{-t}\int_{|\xi| \le 1} |\hat{u}_0|^2\,d\xi.$$
  - Lines 1413 and 1571 conclude (for $t \ge 0$ and $t > 0$, respectively)
    $$\int_{|\xi| \le \sqrt{e-1}} |\varphi_2(t,\xi)|^2\,d\xi \le 2 t^2 e^{-t} \|u_1\|_2^2 + 2 e^{-t} \|u_0\|_2^2.$$
- **Mathematical issue**: First, because $1 < \sqrt{e - 1}$, shrinking the integration domain of the second term in lines 1411–1412 from $|\xi| \le \sqrt{e - 1}$ to $|\xi| \le 1$ omits the spherical shell $1 < |\xi| \le \sqrt{e - 1}$. Taking $u_1 = 0$ and nonzero $\hat{u}_0$ supported on $\{r_1 \le |\xi| \le \sqrt{e - 1}\}$ with $r_1 = \frac{1}{2}(1 + \sqrt{e - 1}) > 1$ makes the right-hand side of line 1412 identically $0$ while the left-hand side is strictly positive at $t = 0$. Second, under the unnormalized Fourier convention (`main.tex:98`), Plancherel gives $\|\hat{f}\|_2^2 = (2\pi)^n \|f\|_2^2$, so passing from Fourier-side estimates (`profilePhi2_lowFreq_decay_fourier`) to spatial $L^2$ norms requires a factor of $(2\pi)^n$. On the same shell with $u_1 = 0$ at $t = 0$ (for `\eqref{varphi_2baixafrequencia}`) and at $t = 1/10 > 0$ (for `\eqref{estimatevarphi_2low}`), $\int_{|\xi|\le\sqrt{e-1}}|\varphi_2(t,\xi)|^2\,d\xi \ge \frac{1}{2}\|\hat{u}_0\|_2^2 = \frac{(2\pi)^n}{2}\|u_0\|_2^2 > 2\|u_0\|_2^2 \ge 2 e^{-t}\|u_0\|_2^2$ for every $n \ge 1$ (since $(2\pi)^n \ge 2\pi > 6$).
- **Lean disproof**: Proved for every $n \ge 1$ in [`ErrataCounterexamples.lean`](Papers/arxiv_2104_08468/ErrataCounterexamples.lean):
  - Domain-shrink disproof (`main.tex:1411–1412`): `Papers.arxiv_2104_08468.counterexample_varphi2_lowFreq_domain_shrink`.
  - Literal spatial-norm disproofs: `Papers.arxiv_2104_08468.counterexample_varphi2_lowFreq_unrepaired_ge_zero` ($t \ge 0$, `\eqref{varphi_2baixafrequencia}`) and `Papers.arxiv_2104_08468.counterexample_varphi2_lowFreq_unrepaired_pos` ($t > 0$, `\eqref{estimatevarphi_2low}`).
- **Sharp repair**: Retain the integration domain $|\xi| \le \sqrt{e-1}$ in Fourier space (`profilePhi2_lowFreq_decay_fourier`) and include the Plancherel factor $(2\pi)^n$ in the spatial $L^2$-norm estimate (`profilePhi2_lowFreq_decay`), proved in [`HighFrequency.lean`](Papers/arxiv_2104_08468/HighFrequency.lean).
