# Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems* (`arXiv:2111.04170`, DOI `10.1007/978-3-031-07171-3_16`, `stat-torus-paper5.tex`). Every definition, inequality, theorem, corollary, and remark in the compiled source paper is formalized with zero `sorry`s and verified purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
- **Author(s)**: Sergey E. Mikhailov
- **Copyright**: Copyright © 2021 Sergey E. Mikhailov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04170 (`arXiv:2111.04170v2`); DOI: https://doi.org/10.1007/978-3-031-07171-3_16; In: C. Constanda et al. (eds.), Integral Methods in Science and Engineering, Springer Nature Switzerland, 2022, 227-243
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Three repaired discrepancies**: Three minor quantitative/domain discrepancies identified during formalization (`\eqref{eq:mik23}`–`\eqref{eq:mik24}` dimensional factor, `\eqref{eq:mik38}`/`\eqref{eq:mik41}` divergence-free hypothesis, and Section 6 `\eqref{eq:mik54}`–`\eqref{eq:mik55}` `n ≤ 4` dimensional restriction) are explicitly refuted by formal counterexamples and sharply repaired in `ErrataCounterexamples.lean`, `Errata5DCounterexample.lean`, `SymbolSystem.lean`, `Convection.lean`, and `ConvectionSkew.lean`; see [Formalization Notes](#formalization-notes). All downstream Stokes and Navier–Stokes existence and regularity theorems hold without weakening.

## Module Overview

### Paper Modules (`Papers/arxiv_2111_04170/`)

- [`Papers/arxiv_2111_04170.lean`](Papers/arxiv_2111_04170/): top-level export module.
- [`Defs.lean`](Papers/arxiv_2111_04170/Defs.lean): fourth-order constant viscosity tensors (`ViscosityTensor`, `IsSymmetric`, `IsRelaxedElliptic`, `tensorNorm`, `isotropicTensor`), toroidal Bessel-potential spaces (`TorusSobolev`, `MeanZeroTorusSobolev`, `VecTorusSobolev`, `MeanZeroVecTorusSobolev`, `DivFreeTorusSobolev`), `IsSmoothPeriodic`, `IsMeanZeroSmoothPeriodic`, norm equivalence with `PeriodicBoxSobolev`, compact Sobolev inclusions (`isCompactOperator_sobolevInclusion`), and reindexing (`sobolevCast`).
- [`Operators.lean`](Papers/arxiv_2111_04170/Operators.lean): toroidal differential operators (`partDeriv`, `symGrad`, `viscousOp`, `viscousOpSimplified`, `viscousOp_eq_simplified`, `divOp`, `gradOp`, `laplacianOp`, `vecLaplacianOp`, `gradDivOp`, `isotropicViscousOp_eq`, `stokesOp`, `neg_stokesOp_coeff`).
- [`SobolevInequalities.lean`](Papers/arxiv_2111_04170/SobolevInequalities.lean): Bessel weight comparisons (`\eqref{eq:mik9}`), scalar and vector gradient norm equivalences (`\eqref{eq:mik13}`, `\eqref{eq:mik14}`), the first Korn inequality (`first_korn_inequality`, `\eqref{eq:mik15}`), viscous coercivity on divergence-free fields (`viscous_form_coercive_divFree`), and smooth finite-mode spectral density (`truncModes`, `tendsto_truncModes`).
- [`SymbolSystem.lean`](Papers/arxiv_2111_04170/SymbolSystem.lean): Fourier symbol system (`StokesSymbolSystem`, `\eqref{eq:mik20}`–`\eqref{eq:mik22}`), Babuška–Brezzi symbol bounds (`norm_stokesSymbolSolU_le`, `norm_stokesSymbolSolP_le`, `\eqref{eq:mik23}`–`\eqref{eq:mik24}`), and **Remark 1** closed-form isotropic symbol characterization (`isotropic_stokesSymbolSystem_iff`, ``, `\eqref{eq:mik25}`–`\eqref{eq:mik28}`).
- [`Stokes.lean`](Papers/arxiv_2111_04170/Stokes.lean): **Theorem 1** (``, `\eqref{eq:mik29}`–`\eqref{eq:mik31}`: `stokesMeanZeroOp`, `stokes_exists_unique`, `stokes_apriori_l2_bound`, `stokes_apriori_bound`, `stokesEquiv`, `stokes_smooth_regularity`) and **Corollary 1** (``, `\eqref{eq:mik32}`: `incompressibleStokesOp`, `incompressibleStokes_exists_unique`, `incompressibleStokes_apriori_bound`, `incompressibleStokesEquiv`, `incompressibleStokes_smooth_regularity`).
- [`Duality.lean`](Papers/arxiv_2111_04170/Duality.lean): scalar and vector Sobolev duality pairings (`torusPairing`, `vecTorusPairing`), Cauchy–Schwarz bounds, integration by parts (`torusPairing_partDeriv`), and weak Stokes identity (`vecTorusPairing_neg_stokesOp`, `\eqref{eq:mik51}`).
- [`Convection.lean`](Papers/arxiv_2111_04170/Convection.lean): **Theorem 3** (``, `\eqref{eq:mik37}`–`\eqref{eq:mik41}`) for the subcritical (`0 < s < n / 2`: `convSubcritBilin`, `convSubcritOp`, `norm_convSubcritOp_le`, `continuous_convSubcritOp`) and supercritical (`s > n / 2`, `n ≥ 2`: `convSuperBilin`, `convSuperOp`, `convSuperOp_coeff_eq_divProd`, `norm_convSuperOp_le`, `continuous_convSuperOp`) convection operators.
- [`ConvectionH1.lean`](Papers/arxiv_2111_04170/ConvectionH1.lean): **Corollary 2** (``, `\eqref{eq:mik42}`) establishing well-definedness, quadratic boundedness, continuity, and bounded-to-precompact image compactness of `convH1Op : \dot{\mathbf{H}}^1_{#\sigma} → \dot{\mathbf{H}}^{-1}_#` for `n ∈ {2, 3}` (`norm_convH1Op_le`, `continuous_convH1Op`, `isCompact_convH1Op_image`).
- [`ConvectionSkew.lean`](Papers/arxiv_2111_04170/ConvectionSkew.lean): Section 6 trilinear convection pairing (`h1ProdToL2`, `convH1Trilin`), integration-by-parts skew-symmetry (`convH1Trilin_skew`, `\eqref{eq:mik54}`), divergence-free skew-symmetry and energy vanishing (`convH1Trilin_skew_divFree`, `convH1Trilin_self_eq_zero`, `\eqref{eq:mik55}` for arbitrary non-mean-zero `v₁ ∈ \mathbf{H}^1_{#\sigma}`, `v₂, v₃ ∈ \mathbf{H}^1_#`, `n ≤ 4`), compatibility (`vecTorusPairing_convH1Op_eq`), and mean-zero energy vanishing (`convH1Op_pairing_self_eq_zero`, `n ∈ {2, 3}`).
- [`NavierStokes.lean`](Papers/arxiv_2111_04170/NavierStokes.lean):
  - **Theorem 2** (``): `leray_schauder_banach` (Leray–Schauder fixed-point theorem on real normed spaces, generalizing Banach spaces, proved via `TauCeti.leraySchauderFixedPoint_closedBall` from `TauCeti.Analysis.Convex.SchauderFixedPoint`).
  - **Theorem 4** (``, `\eqref{eq:mik35}`): `navierStokes_exists_weak` (weak solution existence for `n ∈ {2, 3}`).
  - **Theorem 5** (``): `convectionOp`, `navierStokes_regularity`, `navierStokes_smooth_regularity` (finite-step bootstrap and $C^\infty_\#$ regularity for `n ≥ 2`, `-1 + n / 2 < s₁ < s₂`).
  - **Theorem 6** (``): `navierStokes_exists_regularity`, `navierStokes_exists_smooth` (combined existence and Sobolev/$C^\infty_\#$ regularity for `n ∈ {2, 3}`, `s ≥ 1`).
  - Joint non-vacuity witness (`navierStokes_anisotropic_nonvacuity`): explicit genuinely non-isotropic symmetric relaxed-elliptic viscosity tensor in `n = 3` with nonzero smooth forcing yielding a nonzero smooth divergence-free solution.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2111_04170/ErrataCounterexamples.lean): formal counterexamples `erratum_mik24_constant_counterexample`, `erratum_mik23_constant_counterexample`, and `erratum_mik38_41_nonsolenoidal_counterexample` (see [Formalization Notes](#formalization-notes)).
- [`Errata5DCounterexample.lean`](Papers/arxiv_2111_04170/Errata5DCounterexample.lean): formal `n = 5` Section 6 trilinear pairing counterexample `erratum_sec6_5d_trilinear_counterexample` (see [Formalization Notes](#formalization-notes)).

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib/Analysis/Sobolev/PeriodicProduct.lean`: lattice shell counting, discrete Schur test on `ℤᵈ`, and supercritical periodic box Sobolev product estimates (`s > d / 2`).
- `PaperLib/Analysis/Sobolev/PeriodicSubcriticalProduct.lean`: subcritical periodic box Sobolev multiplication (`0 < s < d / 2`).

## Formalization Notes

Source: Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*, `arXiv:2111.04170` (`stat-torus-paper5.tex`).

Three minor discrepancies in intermediate constants, non-solenoidal subcritical convection bounds, and the dimension range of the auxiliary `H¹` trilinear identities were identified during formalization. Each is refuted by a formal counterexample and sharply repaired under standard Lean axioms in `Papers/arxiv_2111_04170/`; all main existence, uniqueness, isomorphism, and regularity theorems of the paper hold with the repaired constants and domains.

### 1. Dimensional Factor in the Babuška–Brezzi Constants $C_{ug}$, $C_{pf}$, and $C_{pg}$ (`\eqref{eq:mik23}`–`\eqref{eq:mik24}`, `stat-torus-paper5.tex`, lines 353–369)

- **Source statement**: Section 2 defines the viscosity tensor norm as the entrywise maximum norm $\|\mathbb A\| := \max \{ |a_{kj}^{\alpha\beta}| : k, j, \alpha, \beta = 1, \dots, n \}$ (`stat-torus-paper5.tex`, lines 148–151). Section 4 then writes the Babuška–Brezzi symbol estimates `\eqref{eq:mik23}`–`\eqref{eq:mik24}` with
  $$C_{uf} = 2 C_{\mathbb A}, \qquad C_{ug} = C_{pf} = 1 + 2 C_{\mathbb A} \|\mathbb A\|, \qquad C_{pg} = \|\mathbb A\| (1 + 2 C_{\mathbb A} \|\mathbb A\|)$$
  (`stat-torus-paper5.tex`, lines 353–369).
- **Discrepancy**: Converting the entrywise max-norm $\|\mathbb A\|$ of a fourth-order tensor in $\mathbb R^{n^4}$ to the induced operator norm on symmetric matrices in $\mathbb R^{n \times n}$ incurs a factor of $n^2$ in general. Consequently, the unscaled formulas for $C_{ug}$, $C_{pf}$, and $C_{pg}$ do not hold uniformly in $n$.
- **Formal counterexamples**:
  - For `\eqref{eq:mik23}` ($C_{ug}$): `Papers.arxiv_2111_04170.erratum_mik23_constant_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_04170/ErrataCounterexamples.lean) constructs in dimension $n = 10$ the symmetric relaxed-elliptic tensor
    $$a_{kj}^{\alpha\beta} = (\delta_{\alpha j}\delta_{\beta k} + \delta_{\alpha\beta}\delta_{kj}) + \frac{(-1)^k + (-1)^\alpha}{2}\delta_{j\beta}$$
    ($C_{\mathbb A} = 1/2$, $\|\mathbb A\| = 3$), nonzero wavevector $\xi = (1, \dots, 1)$ ($|\xi|^2 = 10$), forcing $\hat f(\xi) = 0$, and divergence $\hat g(\xi) = 1$, for which the exact symbol solution satisfies $|\widehat{\mathbf u}(\xi)|_{\ell^2}^2 = \frac{13}{20\pi^2}$ while $\left(C_{ug} \frac{|\hat g(\xi)|}{2\pi |\xi|}\right)^2 = \frac{8}{20\pi^2} < \frac{13}{20\pi^2}$.
  - For `\eqref{eq:mik24}` ($C_{pg}$): `Papers.arxiv_2111_04170.erratum_mik24_constant_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_04170/ErrataCounterexamples.lean) constructs in dimension $n = 10$ the symmetric relaxed-elliptic tensor
    $$a_{kj}^{\alpha\beta} = (\delta_{\alpha j}\delta_{\beta k} + \delta_{\alpha\beta}\delta_{kj}) + (-1)^{k + \alpha + j + \beta}$$
    ($C_{\mathbb A} = 1/2$, $\|\mathbb A\| = 3$), nonzero wavevector $\xi_k = (-1)^k$, forcing $\hat f(\xi) = 0$, and divergence $\hat g(\xi) = 1$, for which the exact symbol solution has $|\hat p(\xi)| = 102$ while $C_{pf} \cdot 0 + C_{pg} \cdot 1 = 12 < 102$.
- **Repair and downstream impact**: Replacing $\|\mathbb A\|$ by $n^2 \|\mathbb A\|$ yields
  $$C_{ug} = C_{pf} = 1 + 2 C_{\mathbb A} n^2 \|\mathbb A\|, \qquad C_{pg} = n^2 \|\mathbb A\| (1 + 2 C_{\mathbb A} n^2 \|\mathbb A\|),$$
  proved under standard Lean axioms in `norm_stokesSymbolSolU_le` and `norm_stokesSymbolSolP_le` in [`SymbolSystem.lean`](Papers/arxiv_2111_04170/SymbolSystem.lean). Theorem 1 (`stokes_exists_unique`, `stokes_apriori_bound`, `stokesEquiv`), Corollary 1 (`incompressibleStokes_*`), and Theorems 4–6 hold intact with $C = C(C_{\mathbb A}, \|\mathbb A\|, n)$.

### 2. Missing Divergence-Free Hypothesis in Subcritical Convection Estimates `\eqref{eq:mik38}` and `\eqref{eq:mik41}` (`stat-torus-paper5.tex`, lines 542–548, 568–573)

- **Source statement**: In Theorem 3(i) (``, $n \ge 2$, $0 < s < n / 2$), `\eqref{eq:mik38}` asserts
  $$\|B w\|_{\mathbf H_\#^{2s - 1 - n/2}} \le C_{n,s} \|w\|_{\mathbf H_\#^s}^2 \qquad \forall\, w \in \mathbf H_\#^s$$
  (`stat-torus-paper5.tex`, lines 544–548), deduced from the bilinear estimate `\eqref{eq:mik41}` for $(v_1 \cdot \nabla) v_2$ on all $v_1, v_2 \in \mathbf H_\#^s$ (`stat-torus-paper5.tex`, lines 569–573) via Theorem 1(iii) of Runst–Sickel §4.6.1.
- **Discrepancy**: Multiplying $v_1 \in H_\#^s$ by $\nabla v_2 \in H_\#^{s-1}$ requires $s + (s - 1) > 0$, i.e., $s > 1/2$, so `\eqref{eq:mik38}` and `\eqref{eq:mik41}` fail for general non-divergence-free vector fields when $0 < s \le 1/2$.
- **Formal counterexample**: `Papers.arxiv_2111_04170.erratum_mik38_41_nonsolenoidal_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_04170/ErrataCounterexamples.lean) exhibits for $n = 2$, $s = 1/4 \in (0, n/2)$, and smooth periodic non-solenoidal fields $w_N(x) = (\sin(2\pi N x_2), \cos(2\pi N x_2))$ that the $0$-th Fourier mode of $((w_N \cdot \nabla) w_N)_1$ has magnitude $\pi N$, whereas $\|w_N\|_{\mathbf H_\#^{1/4}}^2 \le \frac{1}{2}(1 + N^2)^{1/4}$, falsifying any uniform quadratic constant $C > 0$ even over $(\mathcal C_\#^\infty)^2$.
- **Repair and downstream impact**: On the divergence-free subspace $\dot{\mathbf H}_{\#\sigma}^s$ stated in `\eqref{eq:mik37}` (or in conservative form $\sum_j \partial_j (v_{1j} v_{2k})$), integration by parts gives $(w \cdot \nabla) w = \sum_j \partial_j (w_j w)$, which falls within the Runst–Sickel range $s + s > 0$ for all $0 < s < n / 2$. This sharp form is proved under standard Lean axioms in `convSubcritBilin`, `convSubcritOp`, `norm_convSubcritBilin_le`, `norm_convSubcritOp_le`, and `continuous_convSubcritOp` in [`Convection.lean`](Papers/arxiv_2111_04170/Convection.lean). All downstream results (Corollary 2 and Theorems 4–6) restrict $B$ to $\dot{\mathbf H}_{\#\sigma}^s$ (with $s = 1 > 1/2$ for weak solutions in $n \in \{2, 3\}$) and hold under standard Lean axioms.

### 3. Dimensional Restriction $n \le 4$ for the Section 6 $\mathbf H_\#^1$ Trilinear Identities (`\eqref{eq:mik54}`–`\eqref{eq:mik55}`, `stat-torus-paper5.tex`, lines 819–846)

- **Source statement**: Section 6 (``, lines 819–846) states the integration-by-parts identity `\eqref{eq:mik54}`,
  $$\langle (\mathbf v_1 \cdot \nabla) \mathbf v_2, \mathbf v_3 \rangle_{\mathbb T} = -\langle (\mathbf v_1 \cdot \nabla) \mathbf v_3, \mathbf v_2 \rangle_{\mathbb T} - \langle (\nabla \cdot \mathbf v_1)\mathbf v_3, \mathbf v_2 \rangle_{\mathbb T} \qquad \forall\, \mathbf v_1, \mathbf v_2, \mathbf v_3 \in \mathbf H_\#^1,$$
  and the skew-symmetry / energy-vanishing identity `\eqref{eq:mik55}` for $\mathbf v_1 \in \mathbf H_{\#\sigma}^1$, $\mathbf v_2, \mathbf v_3 \in \mathbf H_\#^1$, without restricting the ambient dimension $n$.
- **Discrepancy**: For the $L^2(\mathbb T^n)$ pairing $\langle (\mathbf v_1 \cdot \nabla) \mathbf v_2, \mathbf v_3 \rangle_{\mathbb T}$ to extend continuously from $(\mathcal C_\#^\infty)^n$ to $\mathbf H_{\#\sigma}^1 \times (\mathbf H_\#^1)^2$, the Sobolev product $H_\#^1 \times H_\#^1 \to H_\#^0 = L^2_\#$ (equivalently $H_\#^1(\mathbb T^n) \hookrightarrow L^4(\mathbb T^n)$) is required. By Sobolev scaling, $H_\#^1(\mathbb T^n) \times H_\#^1(\mathbb T^n) \to H_\#^0(\mathbb T^n)$ holds if and only if $n \le 4$, and fails for $n \ge 5$.
- **Formal counterexample**: `Papers.arxiv_2111_04170.erratum_sec6_5d_trilinear_counterexample` in [`Errata5DCounterexample.lean`](Papers/arxiv_2111_04170/Errata5DCounterexample.lean) constructs in dimension $n = 5$ explicit smooth mean-zero fields $\mathbf v_1 \in \dot{\mathbf H}_{\#\sigma}^1$ and $\mathbf v_2, \mathbf v_3 \in \dot{\mathbf H}_\#^1$ supported on frequency boxes of scale $N$ such that $|\langle (\mathbf v_1 \cdot \nabla) \mathbf v_2, \mathbf v_3 \rangle_{\mathbb T}| \ge 18\pi N^{12}$ while $\|\mathbf v_1\|_{\mathbf H_\#^1} \|\mathbf v_2\|_{\mathbf H_\#^1} \|\mathbf v_3\|_{\mathbf H_\#^1} \le 2.7 \times 10^7 N^{11.5}$, refuting any uniform trilinear bound even on $(\dot{\mathcal C}_\#^\infty)^5$.
- **Repair and downstream impact**: Restricting `\eqref{eq:mik54}` and `\eqref{eq:mik55}` to $n \le 4$ (covering $n = 0, 1$ via `torusMulWithLower` and $n = 2, 3, 4$ via `torusMulSubcritical`), [`ConvectionSkew.lean`](Papers/arxiv_2111_04170/ConvectionSkew.lean) proves `convH1Trilin`, `convH1Trilin_skew` (`\eqref{eq:mik54}`), `convH1Trilin_skew_divFree`, and `convH1Trilin_self_eq_zero` (`\eqref{eq:mik55}`) for arbitrary (including non-mean-zero) $\mathbf v_1 \in \mathbf H_{\#\sigma}^1$ and $\mathbf v_2, \mathbf v_3 \in \mathbf H_\#^1$ across all $n \le 4$. Downstream weak-solution theorems (Theorems 4 and 6) assume $n \in \{2, 3\} \subset [1, 4]$ and hold intact.
