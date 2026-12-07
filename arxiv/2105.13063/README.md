# The Perturbation Method for Skew-Symmetric Strongly Elliptic Systems of PDEs (`arXiv:2105.13063v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Astamur Bagapsh, *The perturbation method for the
skew-symmetric strongly elliptic systems of PDEs*, `arXiv:2105.13063v1`
(https://arxiv.org/abs/2105.13063).

## Formalization Notes

**Source**: Astamur Bagapsh, *The perturbation method for the skew-symmetric strongly elliptic
systems of PDEs*, `arXiv:2105.13063v1` (`main.tex`).

All statements and counterexample witnesses below are verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). None of the typographical discrepancies
below affect the validity of the main theorem (Theorem 1).

### 1. Strong Ellipticity Inequality Exponent Transposition (Section 1, `main.tex` line 118)

- **Source text**: Line 118 states strong ellipticity of the real `2 × 2` skew-symmetric system
  (2) as `\det(A + 2\alpha B + \beta C) \ne 0` for every `\alpha \le \beta^2`, and
  line 121 states that this condition is equivalent to the two roots of the characteristic equation
  `a\lambda^2 + 2b\lambda + c = 0` belonging to opposite open half-planes with respect to the real
  axis.
- **Discrepancy and Lean counterexample**: For the Laplace operator (`a = 1, b = 0, c = 1`, whose
  characteristic roots `\pm i` lie in opposite half-planes), taking `\alpha = 0` and `\beta = -1`
  satisfies `\alpha \le \beta^2` (`0 \le 1`) while `\det(A + 2\alpha B + \beta C) = \det(I - I) = 0`
  (`Papers.arxiv_2105_13063.laplacian_not_forall_le_sq` in
  `Papers/arxiv_2105_13063/EllipticPDE.lean`).
- **Resolution**: Formalized with the standard inequality `\alpha^2 \le \beta`
  (`Papers.arxiv_2105_13063.IsStronglyEllipticCoeffs`), which holds for the Laplacian
  (`Papers.arxiv_2105_13063.isStronglyEllipticCoeffs_laplacian`) and is proved equivalent to the
  two characteristic roots lying in opposite half-planes
  (`Papers.arxiv_2105_13063.isStronglyEllipticCoeffs_iff_opposite_halfPlanes`).

### 2. Prefactor of the Contour Integral for `\mathcal{P}` (Section 2, Equation (14), `main.tex` line 238)

- **Source text**: Line 226 defines `\mathcal{P}[\varphi(z)]:= \frac{1}{2i} \int_{\mathbb{T}}
  \partial_\zeta G(\zeta, z)\varphi(\zeta)\,d\zeta`, where `G(\zeta, z) = \frac{2}{\pi}
  \log\left|\frac{\zeta - z}{1 - \zeta\overline{z}}\right|` (Equation (13)). Substituting
  `\partial_\zeta G(\zeta, z) = \frac{1}{\pi}\left(\frac{1}{\zeta - z} +
  \frac{\overline{z}}{1 - \zeta\overline{z}}\right)` gives prefactor `\frac{1}{2\pi i}`, whereas
  Equation (14) (line 238) prints `\frac{1}{2\pi}` without `i` in the denominator.
- **Discrepancy and Lean counterexample**: On constant boundary data `\varphi \equiv 1` at `z = 0`,
  `\frac{1}{2\pi} \int_{\mathbb{T}} \frac{d\zeta}{\zeta} = i \ne 1`
  (`Papers.arxiv_2105_13063.diskPoissonOp_erratum_one_zero` in
  `Papers/arxiv_2105_13063/DiskOperators.lean`), which would not reproduce the boundary value `1`.
- **Resolution**: `Papers.arxiv_2105_13063.diskPoissonOp` uses the prefactor `(2\pi i)^{-1}` from
  the unnumbered definition of `\mathcal{P}` (line 226), matching the classical Poisson integral on
  the unit disk (`Papers.arxiv_2105_13063.diskPoissonOp_eq_complexPoissonIntegral`) and satisfying
  `\mathcal{P}[1] = 1` (`Papers.arxiv_2105_13063.diskPoissonOp_const`).

### 3. Leading Sign of `\psi_2` in the Proof of Lemma 1 (Section 3, `main.tex` line 278)

- **Source text**: In the proof of Lemma 1 (lines 275–280), `\mathcal{P}\varphi`
  is decomposed as `\psi_1(z) + \overline{\psi_2(z)}` with
  `\psi_1(z) = \frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\varphi(\zeta)\,d\zeta}{\zeta - z}` and
  `\psi_2(z) = -\frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\overline{\varphi(\zeta)}\,d\zeta}{\zeta - z}
  - \frac{1}{2\pi} \int_{\mathbb{T}} \overline{\varphi(\zeta)}\,|d\zeta|`.
- **Discrepancy and Lean counterexample**: On `\varphi \equiv 1` at `z = 0`, `\psi_1(0) = 1` while
  the printed expression for `\psi_2(0)` evaluates to `-1 - 1 = -2`, giving
  `\psi_1(0) + \overline{\psi_2(0)} = -1 \ne 1 = \mathcal{P}[1](0)`
  (`Papers.arxiv_2105_13063.poisson_cauchy_sign_erratum_witness` in
  `Papers/arxiv_2105_13063/PoissonSobolev.lean`).
- **Resolution**: `Papers.arxiv_2105_13063.cauchyConjBoundaryIntegral` uses `+` on the Cauchy
  integral term (`\psi_2(z) = +\frac{1}{2\pi i}\int_{\mathbb{T}}
  \frac{\overline{\varphi(\zeta)}\,d\zeta}{\zeta - z} - \frac{1}{2\pi}\int_{\mathbb{T}}
  \overline{\varphi(\zeta)}\,|d\zeta|`), establishing `\mathcal{P}\varphi(z) = \psi_1(z) +
  \overline{\psi_2(z)}` on `\mathbb{D}` (`Papers.arxiv_2105_13063.diskPoissonOp_eq_cauchy_add_conj`)
  and preserving the radial derivative estimate and Lemma 1.

### 4. Sign of `\mathcal{I}` in `\overline{\partial} F_n` (Section 3, `main.tex` line 350)

- **Source text**: In the proof of Theorem 1 (line 350), the distributional
  antiholomorphic derivative of `F_n = \mathcal{K}[(\overline{\omega'}/\omega')\partial F_{n-1}]`
  is written as `\overline{\partial} F_n = (\mathcal{I} + \mathcal{K}_{\overline{z}})
  [(\overline{\omega'}/\omega')\partial F_{n-1}]`.
- **Discrepancy and Lean counterexample**: Because `\mathcal{K}[\varphi](z) = \frac{1}{\pi}
  \int_{\mathbb{D}} \left(\frac{1}{\zeta - z} + \frac{\overline{z}}{1 - \zeta\overline{z}}\right)
  \varphi(\zeta)\,d\mu(\zeta)` carries `(\zeta - z)^{-1} = -(z - \zeta)^{-1}`, the distributional
  identity is `\overline{\partial}\mathcal{K}[\varphi] = (-\mathcal{I} +
  \mathcal{K}_{\overline{z}})[\varphi]` (`Papers.arxiv_2105_13063.hasWeakFDerivOn_diskGreenDerivOp_of_memLp`,
  `Papers.arxiv_2105_13063.ae_conjWirtingerDeriv_diskGreenDerivOp_of_memLp`). In particular, on
  `\varphi \equiv 1`, `\mathcal{K}[1] = 0` on `\overline{\mathbb{D}}` so
  `\overline{\partial}(\mathcal{K}[1])(0) = 0`, whereas `(\mathcal{I} +
  \mathcal{K}_{\overline{z}})[1](0) = 1 + 1 = 2 \ne 0` and `(-\mathcal{I} +
  \mathcal{K}_{\overline{z}})[1](0) = 0`
  (`Papers.arxiv_2105_13063.conjWirtingerDeriv_diskGreenDerivOp_erratum_one` in
  `Papers/arxiv_2105_13063/PoissonSobolev.lean`).
- **Resolution**: Using `\overline{\partial}\mathcal{K}[\varphi] = -\varphi +
  \mathcal{K}_{\overline{z}}[\varphi]` gives the identical triangle-inequality `L^p` bound
  `\|\overline{\partial} F_n\|_{L^p(\mathbb{D})} \le (1 + \|K\|_p)\|\partial F_{n-1}\|_{L^p(\mathbb{D})}`
  in Equation (20).

## Source & Attribution

- **Title**: *The perturbation method for the skew-symmetric strongly elliptic systems of PDEs*
- **Author(s)**: Astamur Bagapsh
- **Copyright**: Copyright © 2021 Astamur Bagapsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13063 (`arXiv:2105.13063v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, auxiliary lemma, theorem, corollary, and proof in `arXiv:2105.13063v1` is
formalized inside `namespace Papers.arxiv_2105_13063` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or literature axioms.

Minor typographical sign/prefactor/exponent discrepancies in `arXiv:2105.13063v1` are documented
alongside Lean counterexample witnesses and their standard mathematical resolutions in
`## Formalization Notes`.

## Module Map

Umbrella module: `Papers.arxiv_2105_13063` (`Papers/arxiv_2105_13063/`).

| Module | Source Correspondence (`main.tex`) | Main Results (`Papers.arxiv_2105_13063`) |
| --- | --- | --- |
| `EllipticPDE.lean` | Section 1 (Equations (1), (2), (3), (4), Problem 1) | Skew-symmetric `2 × 2` matrix operator (`skewSymmMatrix`, `secondOrderComplexPDE_eq_zero_iff_skewSymmMatrix`), ellipticity and strong ellipticity root criteria (`isEllipticCoeffs_iff_no_real_roots`, `isStronglyEllipticCoeffs_iff_opposite_halfPlanes`), canonical reduction to $\mathcal{L} f = \partial\overline{\partial} f + \tau \partial^2 f = 0$ with $0 \le \tau < 1$ (`exists_canonical_reduction_of_isStronglyEllipticCoeffs`), and classical/Dirichlet/distributional solution predicates (`IsClassicalEllipticSol`, `IsDirichletProblemSol`, `IsDistributionalEllipticSol`). |
| `EllipticWeyl.lean` | Section 3 (line 441, Weyl's lemma for $\mathcal{L} f = 0$) | Smoothness and classical PDE satisfaction for continuous distributional solutions of $\mathcal{L} f = 0$ on open sets when $0 \le \tau < 1$ (`contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol`, `isClassicalEllipticSol_iff_isDistributionalEllipticSol_of_continuousOn`). |
| `DiskOperators.lean` | Section 2 (Equations (13)--(15)) & Section 3 (Equation (18)) | Unit disk Green's function (`unitDiskGreen`), Poisson integral (`diskPoissonOp`), area Green-derivative operator (`diskGreenDerivOp`), planar Calderón--Zygmund--Beurling transform (`calderonZygmundBeurlingOp`, $\|K\|_2 = 1$, Cauchy principal value agreement), and disk singular integral operators (`diskBeurlingZOp`, `diskBeurlingConjOp`). |
| `PoissonSobolev.lean` | Section 3, **Lemma 1** & Green operator Sobolev theory | Cauchy boundary decomposition of $\mathcal{P}\varphi$, radial derivative growth $|\partial\psi(z)| \le C(1 - |z|)^{\alpha - 1}$, **Lemma 1** (`exists_w1p_re_im_diskPoissonOp_of_holderOn`: $\mathcal{P}\varphi \in W^{1,p}(\mathbb{D})$ for $\varphi \in C^\alpha(\mathbb{T})$ and $p < (1 - \alpha)^{-1}$), and $C(\overline{\mathbb{D}})$ / weak Wirtinger derivative / $W^{1,p}(\mathbb{D})$ regularity of $\mathcal{K}$ (`continuousOn_closedBall_diskGreenDerivOp_of_memLp`, `hasWeakFDerivOn_diskGreenDerivOp_of_memLp`). |
| `PerturbationCorollaries.lean` | Section 3, **Lemma 1** (full exponent range $0 < p < (1 - \alpha)^{-1}$) | Full-exponent-range Sobolev and weak-derivative regularity for $\mathcal{P}\varphi$ (`memLp_grad_and_hasWeakFDerivOn_diskPoissonOp_of_holderOn`, covering both $0 < p < 1$ and $1 \le p < (1 - \alpha)^{-1}$). |
| `PerturbationRecursion.lean` | Section 1 (lines 158--166) & Section 2 (Equations (8)--(17)) | Carathéodory extension (`caratheodoryExt`, `caratheodoryHomeomorph`), Lindelöf / continuous-derivative Hölder pullback (`exists_holderOnWith_comp_caratheodoryExt_of_continuousOn_deriv`), perturbation recursion and power series on $\mathbb{D}$ and $\varOmega$ (`diskPerturbTerm`, `diskPerturbPartialSum`, `diskPerturbSeries`, `domainPerturbTerm`, `domainPerturbPartialSum`, `domainPerturbSeries`), and conformal pullback identity for $\mathcal{L}$ and $\mathcal{M}$ (`setIntegral_mul_perturbationEllipticOp_eq_unitDisk`). |
| `DiskLpBounds.lean` | Section 3, **Lemma 2** & lines 308, 453--455 | **Lemma 2(i)** (`diskGreenDerivLpOp`), **Lemma 2(ii)** (`norm_diskBeurlingZOp_eq`: $\|\mathcal{K}_z\|_p = \|K\|_p$), **Lemma 2(iii)** (`norm_diskBeurlingConjLpOp_le`, `norm_diskBeurlingConjLpOp_two`: $\|\mathcal{K}_{\overline{z}}\|_p \le \|K\|_p$ for $p \ge 2$ with equality at $p = 2$), Riesz--Thorin continuity $\|K\|_p \to 1$ as $p \to 2$ (`tendsto_norm_calderonZygmundBeurlingOp_nhds_two`, `tendsto_norm_calderonZygmundBeurlingOp_nhdsGT_two`), and exponent selection $2 < p < (1 - \alpha)^{-1}$ with $\tau \|K\|_p < 1$ (`exists_exponent_two_lt_and_beurling_mul_lt_one`). |
| `SeriesEstimates.lean` | Section 3 (Equations (20), (21), lines 346--366, 446--450) | Inductive $L^p(\mathbb{D})$ bounds for $\partial F_n$, $\overline{\partial} F_n$, and $F_n$ (`eLpNorm_wirtingerDeriv_diskPerturbTerm_le`, `eLpNorm_conjWirtingerDeriv_diskPerturbTerm_succ_le`, `eLpNorm_diskPerturbTerm_succ_le`), Sobolev uniform supremum bound on $\overline{\mathbb{D}}$ (`exists_norm_diskPerturbTerm_succ_le_closedBall`), and boundary agreement $S_m|_{\mathbb{T}} = h \circ \omega$ (`diskPerturbPartialSum_eqOn_sphere`). |
| `WeakTelescoping.lean` | Section 2 (Equations (6)--(11)) & Section 3 (lines 396--427) | Base-case and inductive perturbation PDEs (`isClassicalEllipticSol_zero_domainPerturbTerm_zero`, `setIntegral_unitDisk_diskPerturbTerm_succ_mul_wirtinger_conjWirtinger`, `setIntegral_domainPerturbTerm_succ_mul_wirtinger_conjWirtinger`), distributional Green-operator identity $\langle F_n \mid \partial\overline{\partial}\phi \rangle = \langle (\overline{\omega'}/\omega')\partial F_{n-1} \mid \partial\phi \rangle$, and partial-sum telescoping identity on $\mathbb{D}$ and $\varOmega$ (`setIntegral_unitDisk_diskPerturbPartialSum_mul_diskPulledBackNumOp`, `setIntegral_domainPerturbPartialSum_mul_perturbationEllipticOp`). |
| `SeriesConvergence.lean` | Section 3 (Equations (22), (23), (24), lines 367--390, 446--452) | Uniform convergence, $C(\overline{\mathbb{D}})$ / $C(\overline{\varOmega})$ continuity, and boundary agreement of $F$ and $f$ (`tendstoUniformlyOn_diskPerturbPartialSum`, `tendstoUniformlyOn_domainPerturbPartialSum`, `domainPerturbSeries_eqOn_frontier`), $L^p(\mathbb{D})$ series bounds (`eLpNorm_diskPerturbSeries_le`, `exists_weakFDerivOn_and_eLpNorm_wirtinger_diskPerturbSeries_le`), and $W^{1,p}(\mathbb{D})$ norm convergence (`exists_w1p_tendsto_diskPerturbPartialSum`). |
| `MainTheorem.lean` | Section 1 (lines 123--166), Section 2 **Theorem 1**, & Section 3 (lines 428--456) | Distributional and classical PDE satisfaction (`isDistributionalEllipticSol_domainPerturbSeries`, `contDiffOn_and_isClassicalEllipticSol_domainPerturbSeries`), **Theorem 1** (`dirichletProblem_solvable_of_holderOn_caratheodoryExt`), Lindelöf boundary corollary (`dirichletProblem_solvable_of_continuousOn_deriv`), general skew-symmetric strongly elliptic Dirichlet solvability (`dirichletProblem_solvable_of_canonical_reduction`, `exists_canonical_reduction_and_dirichlet_sol_of_isStronglyEllipticCoeffs`), and intended-domain non-holomorphic witness (`theorem1_nonholomorphic_witness`). |
