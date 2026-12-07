# `arxiv-2105.00355`: On fractional semidiscrete Dirac operators of Lévy-Leblond type

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nelson Faustino, *On fractional semidiscrete Dirac operators of
Lévy-Leblond type* (`arXiv:2105.00355v2`, DOI `10.1002/mana.202100234`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
and zero `sorry`s.

## Source & Attribution

- **Title**: *On fractional semidiscrete Dirac operators of Lévy-Leblond type*
- **Author(s)**: Nelson Faustino
- **Copyright**: Copyright © 2021 Nelson Faustino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00355 (`arXiv:2105.00355v2`); DOI: https://doi.org/10.1002/mana.202100234; *Mathematische Nachrichten* (Wiley)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled sections (Sections 1–5), all numbered results (Theorem 3.1, Remark
  3.1, Lemma 3.1, Theorem 3.2, Remark 3.2, Theorem 4.1, Remark 4.1, Theorem 4.2), all discrete
  Fourier/Clifford/semigroup constructions, and the structural content of Figures 1–3 are
  formalized on canonical `Mathlib`/`TauCeti`/`PaperLib` carriers (`CliffordAlgebra`, `Lp`,
  `EuclideanSpace`, `AddSubgroup`, `ContinuousLinearMap`, `Complex.besselI`, `Lattice.heatKernel`).
- **Discrepancies & repairs**: Six local mathematical discrepancies in `arXiv:2105.00355v2` are
  documented in [Formalization Notes](#formalization-notes), each accompanied by a formal counterexample and a sharp
  repaired theorem proved under standard Lean axioms. In particular, Theorems 4.1 and 4.2 hold
  unconditionally for every spatial dimension $n \ge 2$ (`semigroupCauchySolver_of_two_le`,
  `levyLeblondSolutions_of_two_le`) and for $n = 1$ under the sharp admissibility condition
  `SemigroupTimeFractionalAdmissible` (while the literal $n = 1$ time-fractional tail integral
  diverges at $\alpha = 4/5$ on $\delta_0 \otimes 1$). Additionally, Section 5.2's explicitly
  conjectured $\ell_q \to L_p$ isometric isomorphism is formalized as
  `DiscreteFourierLpIsometricIsoConjecture` and refuted at $(q, p) = (2, 1)$ and $(1, 1)$.

## Module Architecture

All 17 modules live under `Papers/arxiv_2105_00355/` in `namespace Papers.arxiv_2105_00355`.

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `CliffordWitt.lean` | §2.1 | Complexified Clifford algebra `ClComplex`, Witt basis `wittF`/`wittFDag`, Witt decomposition `wittComp`, involution `dagConj`, `scalarPart`, Hilbert norm, Note 1 counterexample (`dagConj_mul_self_counterexample`) |
| `RiemannLiouville.lean` | §1.2, §3.2, §4.2 | Gel'fand–Shilov kernel `gelfandShilov`, right-sided Riemann–Liouville derivative `riemannLiouvilleRight`, Laplace/exponential eigenfunction identities (`riemannLiouvilleRight_cexp_symbol_smul`, `rpow_eq_integral_gelfandShilov_exp_sub_one`) |
| `LatticeSpaces.lean` | §2.1–2.2, §5.2 | Lattice `latticeSubgroup`, `latticeMeasure`, `L2Lattice`, discrete Schwartz space `SchwartzLattice`, Fréchet seminorms, density of $\mathcal{S}$ in $\ell_2$ (`denseRange_schwartzToL2Lattice`) |
| `TemperedDistributions.lean` | §2.2 | Tempered growth space `TemperedGrowthLattice`, `TemperedDistLattice`, Ruzhansky–Turunen characterization `temperedDistEquiv` |
| `BrillouinZone.lean` | §2.2, §3.2, §4.1 | Brillouin zone `brillouinZone`, `L2Brillouin`, `SmoothPeriodicBrillouin`, `discreteFourier`, `discreteFourierInv`, `tildeConj`, `discreteConv`, `laplacianSymbol`, `diracSymbol`, `fractionalLaplacian`, `fractionalSemigroup` |
| `DiscreteFourier.lean` | §2.2 | Unitary equivalence `discreteFourierL2Equiv`, Plancherel, Parseval, and $L_2$ Fourier inversion |
| `SchwartzFourier.lean` | §2.2 | Continuous linear equivalence `discreteFourierSchwartzEquiv` ($\mathcal{S}(h\mathbb{Z}^n) \cong C^\infty(Q_h)$) and distributional duality `discreteFourierDistEquiv` |
| `DiscreteConvolution.lean` | §2.2 | `tildeConj` involution laws, `discreteConv` on $\mathcal{S}' \times \mathcal{S}$, $\mathcal{S} \times \mathcal{S}$, $\ell_1 \times \ell_1$, repaired duality and Fourier convolution theorems, Note 2 counterexamples |
| `TimeFractionalDirac.lean` | §3.1–3.2 | Discrete Dirac `discreteDiracSpatial`/`discreteDirac`, discrete Laplacian `discreteLaplacian`, $D_h^2 = -\Delta_h$, Fourier multipliers, semidiscrete & time-fractional Dirac operators (`semidiscreteDirac`, `timeFractionalDirac`) |
| `TimeFractionalSystem.lean` | §3.1–3.2 | `IsRiemannLiouvilleRegularAt`, square factorizations (`semidiscreteDirac_sq`, `timeFractionalDirac_sq`), **Theorem 3.1** (`coupledSystemParabolicDiracRLt`), **Remark 3.1** (`coupledSystemParabolicDiracRLt_remark`) |
| `SpaceFractionalDirac.lean` | §3.2 | Bochner heat representation (`fractionalLaplacian_bochner_repr`), `spaceFractionalDirac`, **Lemma 3.1** (`spaceFractionalDirac_integro_diff_repr`), **Theorem 3.2** (`coupledSystemParabolicDiract`, `spaceFractionalDirac_eq_zero_iff`), **Remark 3.2**, Note 3 counterexamples |
| `SemigroupHeat.lean` | §4.1 | Discrete heat kernel `discreteHeatKernel`, repaired Bessel integral (`complex_besselI_int_eq_integral`) + Note 4 counterexample (`modifiedBessel_eq_counterexample`), Bessel product formula (`discreteHeatKernel_eq_besselI_prod`), Wiener $\ell_1$ convolution algebra `scalarConv`, quantitative $\ell_1$ heat-kernel identity bound |
| `SemigroupKernel.lean` | §4.1 | Wiener $\ell_1$ fractional Laplacian kernel `fracLapKernel` and exponential semigroup kernel `fracSemigroupKernel`, $\ell_1$/$\ell_2$ mapping & semigroup law, commutation with $D_h$/Witt basis, Lévy stable subordination scaling (`levy_subordination_symbol`) |
| `SemigroupCauchy.lean` | §4.2 | Fourier-space Cauchy equations, $C^\infty$ time regularity & $\ell_1$ derivative summability, `SemigroupTimeFractionalAdmissible`, **Theorem 4.1** (`semigroupCauchySolver`, unconditional $n \ge 2$ `semigroupCauchySolver_of_two_le`), **Remark 4.1**, Note 5 counterexample (`semigroupCauchySolver_rl_integral_not_integrable_counterexample`) |
| `LevyLeblondCauchy.lean` | §4.3, Fig. 2 | Ansatz `levyLeblondAnsatz`, `levyLeblondSolution`, Witt-component decomposition, **Theorem 4.2** (`levyLeblondSolutions`, unconditional $n \ge 2$ `levyLeblondSolutions_of_two_le`), Note 5 propagation, non-vacuity witness on $n = 2$ (`levyLeblondSolutions_nonvacuous_two_dim`) |
| `Postscripts.lean` | §5.1 | Eulerian Gamma integral, $L_1(Q_h)$ integrability of $(d_h(\xi)^2)^\sigma$ ($\sigma > -n/2$), kernel `deltaKernel` and $\sigma \to 0^+$ limit, Note 6 counterexample (`fractionalLaplacian_neg_not_rapidDecay_counterexample`), `fractionalRieszTransform`, alternative factorizing operator `altSpaceFractionalDirac` and square factorization (`altSpaceFractionalDirac_sq`) |
| `HelmholtzLeray.lean` | §5.2–5.3, Fig. 3 | `LpLattice`, `LpBrillouin`, $L_1 \to L_\infty$ and $L_2 \to L_p$ ($1 \le p \le 2$) bounds, `DiscreteFourierLpIsometricIsoConjecture` + refutations at $(2, 1)$ and $(1, 1)$, discrete Teodorescu operator `discreteTeodorescu`, discrete Helmholtz–Leray projection `helmholtzLerayProj` (P1–P4), abstract Figure 3 projection theorem (`abstractLerayProj_directSum`) + nontrivial finite-dimensional witness |

## Main Results Mapping

| Paper Label (`LevyLeblond_Preprint.tex`) | Lean Declaration (`Papers.arxiv_2105_00355.*`) |
| --- | --- |
| Theorem 3.1 (`CoupledSystemParabolicDiracRLt`, L478–497) | `coupledSystemParabolicDiracRLt`, `timeFractionalDirac_eq_zero_iff` |
| Remark 3.1 (L499–501) | `coupledSystemParabolicDiracRLt_remark` |
| Lemma 3.1 (`SpaceFractionalDirac`, L555–584) | `spaceFractionalDirac_integro_diff_repr`, `spaceFractionalDiracSqOp_integro_diff_repr`, `spaceFractionalDirac_one` |
| Theorem 3.2 (`CoupledSystemParabolicDiract`, L590–612) | `coupledSystemParabolicDiract`, `spaceFractionalDirac_eq_zero_iff` |
| Remark 3.2 (L672–674) | `coupledSystemParabolicDiract_remark` |
| Section 4.1 (`ClosedFormulaBessel`, L695–731) | `discreteHeatKernel_eq_besselI_prod`, `fractionalSemigroup_one_eq_discreteConv_discreteHeatKernel`, `levy_subordination_symbol` |
| Theorem 4.1 (`SemigroupCauchySolver`, L741–765) | `semigroupCauchySolver`, `semigroupCauchySolver_of_two_le` |
| Remark 4.1 (L832–834) | `semigroupCauchySolver_remark` |
| Theorem 4.2 (`LevyLeblondSolutions`, L847–878) & Figure 2 | `levyLeblondSolutions`, `levyLeblondSolutions_of_two_le`, `levyLeblondSolutions_spaceFractional`, `levyLeblondSolutions_timeFractional`, `levyLeblondSolutions_nonvacuous_two_dim` |
| Section 5.1 (`SpaceFractionalVariant`, L975–1028) | `laplacianSymbol_neg_rpow_eq_integral_gelfandShilov`, `tendsto_deltaKernel_zero_right`, `fractionalRieszTransform`, `altSpaceFractionalDirac_eq_fractionalLaplacian`, `altSpaceFractionalDirac_sq` |
| Section 5.2 (L1029–1052) | `discreteFourierL2ToLpCLM`, `DiscreteFourierLpIsometricIsoConjecture`, `discreteFourier_not_isometry_l2_to_lp_one`, `discreteFourier_not_isometry_l1_to_l1` |
| Section 5.3 (P1–P4, L1053–1076) & Figure 3 (L1081–1104) | `discreteDiracSpatial_discreteTeodorescu`, `helmholtzLerayProj_idem`, `discreteDiracSpatial_helmholtzLerayProj`, `helmholtzLerayProj_eq_self_of_ker`, `helmholtzLerayProj_discreteDiracSpatial`, `abstractLerayProj_directSum` |

## Formalization Notes

This document records factual mathematical discrepancies identified in the compiled source
`LevyLeblond_Preprint.tex` (`arXiv:2105.00355v2`, Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type*), together with formal
counterexamples and repaired theorems proved under standard Lean axioms in
`namespace Papers.arxiv_2105_00355`.

### 1. Clifford Hilbert norm formula (Section 2.1, `LevyLeblond_Preprint.tex:326-327`)

- **Compiled claim**: In Section 2.1 (`LevyLeblond_Preprint.tex:326-327`, `arXiv:2105.00355v2`),
  the paper states that $\mathbf{a}^\dagger \mathbf{a} = \mathbf{a}\mathbf{a}^\dagger$ is a
  non-negative real number for every $\mathbf{a} \in \mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$
  and sets $\|\mathbf{a}\| := \sqrt{\mathbf{a}^\dagger \mathbf{a}}$.
- **Counterexample**: `Papers.arxiv_2105_00355.dagConj_mul_self_counterexample`
  (`CliffordWitt.lean`) takes the $1$-vector $\mathbf{a} = \mathbf{e}_0 + \mathbf{e}_{n+1}$ and
  proves $\mathbf{a}^\dagger \mathbf{a} = 2 + 2\mathbf{e}_{n+1}\mathbf{e}_0 \neq
  2 - 2\mathbf{e}_{n+1}\mathbf{e}_0 = \mathbf{a}\mathbf{a}^\dagger$, and
  $\mathbf{a}^\dagger \mathbf{a} \notin \mathbb{R} \cdot 1$.
- **Repair**: Taking the scalar part $[\mathbf{a}^\dagger \mathbf{a}]_0 =
  [\mathbf{a}\mathbf{a}^\dagger]_0 \ge 0$ (`Papers.arxiv_2105_00355.scalarPart`) recovers the
  intended Hilbert norm $\|\mathbf{a}\| = \sqrt{[\mathbf{a}^\dagger \mathbf{a}]_0}$
  (`Papers.arxiv_2105_00355.norm_clComplex_eq`, `Papers.arxiv_2105_00355.norm_sum_smul_eGen`).

### 2. Clifford discrete convolution duality and Fourier convolution order/constant (Section 2.2, `LevyLeblond_Preprint.tex:392, 396-403`)

- **Compiled claims**:
  1. Line 392 writes the duality identity as $\langle \Psi \star_h \Phi, g \rangle_h =
     \langle \Psi, \widetilde{\Phi} \star_h g \rangle_h$ under eq. `discreteConvolution`
     ($(\Psi \star_h \Phi)(x) = \sum_{y \in h\mathbb{Z}^n} h^n \Phi(y)\Psi(x - y)$).
  2. Lines 396–403 write $\mathcal{F}_h[\Psi \star_h \Phi]{}(\xi) =
     (\mathcal{F}_h \Psi)(\xi)\,(\mathcal{F}_h \Phi)(\xi)$ on $Q_h$ (and write
     $\langle \cdot, \cdot \rangle_h$ in place of $\langle \cdot, \cdot \rangle_{Q_h}$ at line
     401).
- **Counterexamples**:
  1. `Papers.arxiv_2105_00355.discreteConv_duality_counterexample` (`DiscreteConvolution.lean`)
     exhibits Schwartz point masses on $h\mathbb{Z}^n$ ($n \ge 1, h > 0$) where the un-swapped
     identity fails because $\widetilde{\Phi} \star_h g$ places $g$ on the left of
     $[\Phi(y)]^\dagger$ rather than on the right.
  2. `Papers.arxiv_2105_00355.discreteFourier_discreteConv_counterexample`
     (`DiscreteConvolution.lean`) exhibits Schwartz point masses at $\xi = 0 \in Q_h$ ($n \ge 1,
     h > 0$) refuting both $(\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$ and the rescaled un-swapped
     product $(2\pi)^{n/2}(\mathcal{F}_h \Psi)(\mathcal{F}_h \Phi)$.
- **Repairs**:
  1. Reversing the right-hand convolution arguments yields $\langle \Psi \star_h \Phi, g \rangle_h
     = \langle \Psi, g \star_h \widetilde{\Phi} \rangle_h$
     (`Papers.arxiv_2105_00355.lpInner_discreteConv_left`).
  2. With the normalization $h^n / (2\pi)^{n/2}$ of eq. `discreteFh`, the exact identity is
     $\mathcal{F}_h[\Psi \star_h \Phi]{}(\xi) = (2\pi)^{n/2}(\mathcal{F}_h \Phi)(\xi)\,
     (\mathcal{F}_h \Psi)(\xi)$ (`Papers.arxiv_2105_00355.discreteFourier_discreteConv`); for
     scalar-valued kernels in $\mathbb{C} \cdot 1$, the factors commute
     (`Papers.arxiv_2105_00355.discreteFourier_discreteConv_of_mem_range_algebraMap`).

### 3. Smoothness of $(d_h(\xi)^2)^\sigma$, Schwartz preservation of $(-\Delta_h)^\sigma$, and $\alpha = 1$ Lemma 3.1 typo (Section 3.2, `LevyLeblond_Preprint.tex:542, 551, 572`)

- **Compiled claims**:
  1. Lines 542–551 state that $(d_h(\xi)^2)^\sigma$ defines a smooth Fourier multiplier mapping
     $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ into itself for
     $0 < \sigma < 1$.
  2. In Lemma 3.1 (`LevyLeblond_Preprint.tex:572`), the $\alpha = 1$ branch writes
     ${}_\theta\mathcal{D}_{h,t}^1\Psi = (D_h + \mathfrak{f}\partial_t + \mathfrak{f}^\dagger
     e^{-i\theta}\partial_t)\Psi$, inserting a spurious $\partial_t$ on the $\mathfrak{f}^\dagger
     e^{-i\theta}$ term.
- **Counterexamples**:
  1. `Papers.arxiv_2105_00355.laplacianSymbol_rpow_not_contDiffAt_zero`,
     `Papers.arxiv_2105_00355.laplacianSymbol_rpow_not_contDiff_two`, and
     `Papers.arxiv_2105_00355.laplacianSymbol_rpow_not_contDiff_infty` (`SpaceFractionalDirac.lean`)
     prove that for $n \ge 1$, $h > 0$, and $0 < \sigma < 1$, $(d_h(\xi)^2)^\sigma$ is not $C^2$
     (hence not $C^\infty$) at $\xi = 0$.
  2. `Papers.arxiv_2105_00355.fractionalLaplacian_not_rapidDecay_counterexample`
     (`SpaceFractionalDirac.lean`) proves that for $n \ge 1$, $h > 0$, and $0 < \sigma < 1$,
     $(-\Delta_h)^\sigma(\delta_0 \otimes 1) \notin \mathcal{S}(h\mathbb{Z}^n)$.
  3. `Papers.arxiv_2105_00355.lemma3_1_alpha_one_typo_counterexample`
     (`SpaceFractionalDirac.lean`) exhibits a constant-in-time Schwartz function refuting the
     spurious $\partial_t$ factor at $\alpha = 1$.
- **Repairs**:
  1. $(-\Delta_h)^\sigma$ maps $\ell_2(h\mathbb{Z}^n) \to \ell_2(h\mathbb{Z}^n)$
     (`Papers.arxiv_2105_00355.memLp_fractionalLaplacian`,
     `Papers.arxiv_2105_00355.discreteFourierL2Equiv_fractionalLaplacian`) and
     $\ell_1(h\mathbb{Z}^n) \to \ell_1(h\mathbb{Z}^n)$ via its Wiener $\ell_1$ Bochner kernel
     (`Papers.arxiv_2105_00355.summable_norm_fractionalLaplacian`,
     `Papers.arxiv_2105_00355.fractionalLaplacian_bochner_repr`).
  2. Lemma 3.1 (`Papers.arxiv_2105_00355.spaceFractionalDirac_integro_diff_repr`,
     `Papers.arxiv_2105_00355.spaceFractionalDirac_one`) and Theorem 3.2
     (`Papers.arxiv_2105_00355.spaceFractionalDirac_eq_zero_iff`,
     `Papers.arxiv_2105_00355.coupledSystemParabolicDiract`) hold with the exact $\alpha = 1$
     operator ${}_\theta\mathcal{D}_{h,t} = D_h + \mathfrak{f}\partial_t + \mathfrak{f}^\dagger
     e^{-i\theta}$.

### 4. Half-range integral in the modified Bessel representation (Section 4.1, `LevyLeblond_Preprint.tex:707`)

- **Compiled claim**: Equation `ModifiedBessel` (`LevyLeblond_Preprint.tex:707`,
  `arXiv:2105.00355v2`) writes $I_k(z) = \frac{1}{\pi}\int_0^\pi e^{z\cos\omega}
  e^{-ik\omega}\,d\omega$, replacing $\cos(k\omega)$ with $e^{-ik\omega}$ on the half-interval
  $[0, \pi]$.
- **Counterexample**: `Papers.arxiv_2105_00355.modifiedBessel_eq_counterexample`
  (`SemigroupHeat.lean`) proves that at $k = 1$ and $z = 0$, the half-range integral equals
  $-2i/\pi \neq 0 = I_1(0)$.
- **Repair**: Using the symmetric full-period integral $\frac{1}{2\pi}\int_{-\pi}^\pi
  e^{z\cos\omega} e^{-ik\omega}\,d\omega$ recovers $I_k(z)$ for all $k \in \mathbb{Z}$ and
  $z \in \mathbb{C}$ (`Papers.arxiv_2105_00355.complex_besselI_int_eq_integral`), yielding the
  exact closed Bessel product formula for the discrete heat kernel
  (`Papers.arxiv_2105_00355.discreteHeatKernel_eq_besselI_prod`).

### 5. One-dimensional tail-integral divergence in Theorems 4.1 and 4.2 (Sections 4.2–4.3, `LevyLeblond_Preprint.tex:759, 869-876`)

- **Compiled claims**: Theorem 4.1 (`SemigroupCauchySolver`, `LevyLeblond_Preprint.tex:741-765`)
  and Theorem 4.2 (`LevyLeblondSolutions`, `LevyLeblond_Preprint.tex:847-878`) assert that for
  every $n \ge 1$, $0 < \alpha \le 1$, $|\theta| \le \alpha\pi/2$, and Schwartz initial data, the
  semigroup orbit $\Phi(x, t) = \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$ and the
  associated spinor $\Psi(x, t) = \Phi(x, t) - \mathfrak{f} e^{i\theta} D_h \Phi(x, t)$ satisfy
  the right-sided Riemann–Liouville equations (`CauchyTimeFractional`, `CauchyFractionalRLt`).
- **Counterexamples**: When $n = 1$, $1/\alpha \notin \mathbb{N}$, and
  $(\lceil 1/\alpha \rceil \alpha - 1) \ge 1/2$ (for example $\alpha = 4/5$, where
  $\lceil 5/4 \rceil = 2$ and $\Phi(0, s) \gtrsim s^{-5/8}$ as $s \to \infty$), the tail integrand
  $s \mapsto g_{\lceil 1/\alpha \rceil - 1/\alpha}(s - t)\,\Phi(0, s)$ decays only like
  $s^{-7/8}$ and fails to be integrable on $(t, \infty)$:
  - `Papers.arxiv_2105_00355.semigroupCauchySolver_rl_integral_not_integrable_counterexample`
    (`SemigroupCauchy.lean`) refutes integrability of the Theorem 4.1 tail integral at $n = 1$,
    any $h > 0$, $\alpha = 4/5$, $\theta = 0$, any $t \ge 0$, and $\Phi_0 = \delta_0 \otimes 1$.
  - `Papers.arxiv_2105_00355.levyLeblondSolutions_rl_integral_not_integrable_counterexample`
    (`LevyLeblondCauchy.lean`) propagates this divergence to Theorem 4.2 at $\Phi_0^{[0]} =
    \delta_0 \otimes 1$, $\Phi_0^{[2]} = 0$.
- **Repairs**:
  - The space-fractional Cauchy problems (`CauchySemidiscrete` and `CauchyFractionalDiracAlpha`)
    hold unconditionally for every $n \ge 1$ (`Papers.arxiv_2105_00355.deriv_fractionalSemigroup`,
    `Papers.arxiv_2105_00355.levyLeblondSolutions_spaceFractional`).
  - Both Cauchy problems in Theorem 4.1 and Theorem 4.2 hold under the sharp admissibility
    condition `Papers.arxiv_2105_00355.SemigroupTimeFractionalAdmissible`
    ($1/\alpha \in \mathbb{N}$, or $\lceil 1/\alpha \rceil \alpha - 1 < n/2$, or
    $\mathcal{F}_h \Phi_0(0) = 0$) (`Papers.arxiv_2105_00355.semigroupCauchySolver`,
    `Papers.arxiv_2105_00355.levyLeblondSolutions`).
  - In every dimension $n \ge 2$, admissibility holds automatically for all $0 < \alpha \le 1$ and
    all Schwartz data, giving unconditional Theorem 4.1 and Theorem 4.2
    (`Papers.arxiv_2105_00355.semigroupCauchySolver_of_two_le`,
    `Papers.arxiv_2105_00355.levyLeblondSolutions_of_two_le`).

### 6. Schwartz preservation of the inverse fractional Laplacian $(-\Delta_h)^{-\sigma}$ (Section 5.1, `LevyLeblond_Preprint.tex:994`)

- **Compiled claim**: Section 5.1 (`LevyLeblond_Preprint.tex:994`, `arXiv:2105.00355v2`) asserts
  that $(-\Delta_h)^{-\sigma}$ maps $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C}\otimes
  \mathcal{C}\ell_{n,n})$ into itself for every $0 < \sigma < 1/2$.
- **Counterexample**: `Papers.arxiv_2105_00355.fractionalLaplacian_neg_not_rapidDecay_counterexample`
  (`Postscripts.lean`) proves that for every $n \ge 1$, $h > 0$, and $0 < \sigma < n/4$ (in
  particular $0 < \sigma < 1/4$ for all $n \ge 1$), $(-\Delta_h)^{-\sigma}(\delta_0 \otimes 1)$
  does not have rapid decay because its discrete Fourier transform $(d_h(\xi)^2)^{-\sigma}
  \mathcal{F}_h(\delta_0 \otimes 1)(\xi)$ is unbounded near $\xi = 0 \in Q_h$.
- **Repair**: The symbol $(d_h(\xi)^2)^{-\sigma}$ belongs to $L_1(Q_h)$ whenever $\sigma < n/2$
  (`Papers.arxiv_2105_00355.integrableOn_laplacianSymbol_rpow`), so the convolution kernel
  $\delta_{h,-\sigma}$ (`Papers.arxiv_2105_00355.deltaKernel`) and the pointwise convolution
  representation (`Papers.arxiv_2105_00355.fractionalLaplacian_eq_tsum_deltaKernel`) are
  well-defined on $\ell_1(h\mathbb{Z}^n)$ and $\mathcal{S}(h\mathbb{Z}^n)$ for all
  $|\sigma| < 1/2$ and $n \ge 1$, and yield the exact square factorization
  $({}_\theta\mathbf{D}_{h,t}^\alpha)^2 = e^{-i\theta}\partial_t + (-\Delta_h)^\alpha$
  (`Papers.arxiv_2105_00355.altSpaceFractionalDirac_sq`).

### Note on Section 5.2 open conjecture (`LevyLeblond_Preprint.tex:1043-1049`)

In Section 5.2, the paper explicitly poses as an open conjecture (`one can conjecture that ...`)
that $\mathcal{F}_h : \ell_q(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n}) \to
L_p(Q_h; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ yields an isometric isomorphism for $q = 2$,
$1 \le p < \infty$ or $p \le q \le 2$. Because this is framed as a conjecture rather than a
claimed theorem, it is not listed as a formalization discrepancy above; for completeness,
`Papers.arxiv_2105_00355.discreteFourier_not_isometry_l2_to_lp_one` and
`Papers.arxiv_2105_00355.discreteFourier_not_isometry_l1_to_l1` (`HelmholtzLeray.lean`) prove
that isometric isomorphism fails at $(q, p) = (2, 1)$ and $(q, p) = (1, 1)$ for every $n \ge 1$
and $h > 0$, while `Papers.arxiv_2105_00355.discreteFourierL2ToLpCLM` establishes boundedness
$\ell_2(h\mathbb{Z}^n) \to L_p(Q_h)$ for $1 \le p \le 2$.
