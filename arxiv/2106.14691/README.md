# Formalization of `arXiv:2106.14691v1`: Lyapunov Spectra Behavior for Linear Discrete-Time Systems Under Small Perturbations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lyapunov spectra behavior for linear discrete-time systems under small perturbations*
- **Author(s)**: Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev
- **Copyright**: Copyright © 2021 Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14691 (`arXiv:2106.14691v1`); DOI: https://doi.org/10.1109/ACCESS.2022.3189566; arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Verification Scope

This formalization covers **100% of the mathematical content** (Sections 2–7: every definition, lemma, theorem, corollary, remark, and concrete example) of `main.tex` (`arXiv:2106.14691v1`). All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

### Summary of Main Results

1. **Angular Distortion & Parametric $\limsup$ Envelopes (Section 2)**:
   - Vector-to-subspace angle $\sphericalangle(p; V) = \inf_{0 \neq q \in V} \sphericalangle(p, q)$ in real inner product spaces (`InnerProductGeometry.subspaceAngle`), orthogonal-projection representations (`InnerProductGeometry.sin_subspaceAngle_eq`, `InnerProductGeometry.cos_subspaceAngle_eq`), condition-number lower bounds under nonsingular matrices (`Matrix.subspaceAngle_map_ge`), and the exact $\ell^2$ operator norm $\Vert H \Vert = (\sin \sphericalangle(p; V))^{-1}$ for rank-one oblique hyperplane projections (`Matrix.norm_obliqueProj_eq_inv_sin_subspaceAngle`).
   - Convexity, global Lipschitz continuity, strict monotonicity on $[0, \infty)$, and intermediate-value realization for $\psi(\mu) = \limsup_{k \to \infty}(a(k) + \mu b(k))$ (`Dynamics.limsupEnvelope`).

2. **Lyapunov Spectra & Perturbation Equivalence (Sections 2–3)**:
   - Discrete-time linear systems $x(n+1) = A(n)\,x(n)$ ($n \in \mathbb{N}^+$) on $\mathbb{R}^s$ (`EuclideanSpace ℝ (Fin s)`) with Lyapunov sequences (`Dynamics.IsLyapunovSeq`), two-sided transition matrices (`Dynamics.transitionMatrix`), fundamental systems of solutions (`Dynamics.IsFSS`), upper Lyapunov exponents (`Dynamics.lyapExp`), normal and incompressible FSS (`Dynamics.IsNormalFSS`, `Dynamics.IsIncompressibleFSS`), Gaishun's equivalence and existence theorem (`Dynamics.isNormalFSS_iff_isIncompressibleFSS`, `Dynamics.exists_isNormalFSS`), and well-definedness of the sorted Lyapunov spectrum $\lambda(A) \in \mathbb{R}^s_{\le}$ (`Dynamics.lyapSpectrum`).
   - Equivalence of admissible additive perturbations $Q$ (`Dynamics.IsAdmissibleAddPert`) and multiplicative perturbations $R$ (`Dynamics.IsAdmissibleMultPert`) via $Q(n) = A(n)R(n) - A(n)$, quantitative norm-ball inclusions $\mathcal{Q}_\delta \subset \mathcal{R}_{a\delta}$ and $\mathcal{R}_\delta \subset \mathcal{Q}_{a\delta}$, coincidence of spectral sets $\lambda(\mathcal{Q}) = \lambda(\mathcal{R})$, and equivalence of additive and multiplicative spectral stability (`Dynamics.isLyapSpectrumStable_iff_mult`).

3. **Broken-Away Solutions & Splitted Systems (Section 4)**:
   - Complementary solution spans $V_i(n)$ (`fssSpanExcept`), angles $\varphi_i(n)$ (`fssAngle`), step-$\sigma$ frequency functions $g_i^\gamma(k; \sigma)$ (`anglePrefixFreq`), exponential averages $f_i(k; \sigma)$ (`expAvg`), $\sigma$-broken-away solutions (`IsSigmaBrokenAway`), and $\sigma$-splitted FSS (`IsSigmaSplitted`).
   - Independence of the step size $\sigma \in \mathbb{N}^+$ (`isSigmaBrokenAway_of_isSigmaBrokenAway`, `isSigmaSplitted_of_isSigmaSplitted`), invariance under Lyapunov transformations (`isBrokenAway_lyapTransform`, `isSplittedFSS_lyapTransform`, `isSplitted_lyapTransform`), splitness of systems reducible to diagonal form (`isSplitted_of_diag`, `isSplitted_of_lyapTransform_diag`), and the unipotent shear counterexample `jordanShearSeq` (`not_isSplittedFSS_jordanShearSeq`).

4. **Main Perturbation Theorem, Spectral Instability & Openness (Sections 5–6)**:
   - **Main Theorem (`exists_multPert_lyapExp_eq_add`)**: For any splitted FSS $x_1, \dots, x_s$, there exist $\beta, \delta > 0$ such that any shifts $\xi_i \in [-\delta, \delta]$ are realized as $\lambda[\overline{x}_i] = \lambda[x_i] + \xi_i$ by an admissible multiplicative perturbation $R$ with $\Vert R - I \Vert_\infty \le \beta \max_i \lvert \xi_i \rvert$.
   - **Instability Criterion (`not_isLyapSpectrumStable_of_isSplittedFSS_not_normal` & `isNormalFSS_of_isLyapSpectrumStable_of_isSplittedFSS`)**: A system with a non-normal splitted FSS has an unstable Lyapunov spectrum; equivalently, for a system with stable Lyapunov spectrum, every splitted FSS is normal.
   - **Openness & Local Assignability (`isLyapSpectrumOpen_of_isSplitted_of_strictMono` & `isLyapSpectrumLocallyAssignable_of_isSplitted_of_strictMono`)**: Every splitted system with pairwise distinct Lyapunov exponents $\lambda(A) \in \mathbb{R}^s_<$ has an open (locally assignable) Lyapunov spectrum.

5. **Concrete Examples (Section 7)**:
   - Oscillatory limits $\limsup_{n \to \infty} \sin(\ln n) = 1$ and $\liminf_{n \to \infty} \sin(\ln n) = -1$ (`limsup_sin_log_eq_one`, `liminf_sin_log_eq_neg_one`).
   - Oscillatory diagonal system `oscDiagSeq` with spectrum $(1, 2)$ (`lyapSpectrum_oscDiagSeq`), an explicit non-normal splitted FSS `oscNonNormalFSS` (`not_isNormalFSS_oscNonNormalFSS`, `isSplittedFSS_oscNonNormalFSS`), and unstable spectrum (`not_isLyapSpectrumStable_oscDiagSeq`).
   - Time-invariant system `constDiagOneTwoSeq` ($\mathrm{diag}(1, 2)$) with spectrum $(0, \ln 2)$ (`lyapSpectrum_constDiagOneTwoSeq`), proved unconditionally to be spectrally stable (`isLyapSpectrumStable_constDiagOneTwoSeq`) and splitted (`isSplitted_constDiagOneTwoSeq`), while every non-normal FSS fails to be splitted (`not_isSplittedFSS_of_not_isNormalFSS_constDiagOneTwoSeq`).

## Section-to-Module Mapping

| Source Section (`arXiv:2106.14691v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Angles, Condition Numbers, $\limsup$) | `PaperLib.Dynamics.LyapunovSpectrum.SubspaceAngle` | `InnerProductGeometry.subspaceAngle`, `Matrix.subspaceAngle_map_ge`, `Matrix.norm_obliqueProj_eq_inv_sin_subspaceAngle`, `Dynamics.limsupEnvelope` |
| Section 2 (Lyapunov Sequences, FSS, Spectrum) | `PaperLib.Dynamics.LyapunovSpectrum.Basic`, `PaperLib.Dynamics.LyapunovSpectrum.Spectrum` | `Dynamics.IsLyapunovSeq`, `Dynamics.transitionMatrix`, `Dynamics.IsFSS`, `Dynamics.lyapExp`, `Dynamics.IsNormalFSS`, `Dynamics.IsIncompressibleFSS`, `Dynamics.exists_isNormalFSS`, `Dynamics.lyapSpectrum` |
| Section 3 (Perturbations & Stability) | `PaperLib.Dynamics.LyapunovSpectrum.Perturbation` | `Dynamics.IsAdmissibleAddPert`, `Dynamics.IsAdmissibleMultPert`, `Dynamics.isAdmissibleAddPert_iff_exists_multPert`, `Dynamics.addSpectralSet_eq_multSpectralSet`, `Dynamics.IsLyapSpectrumStable`, `Dynamics.isLyapSpectrumStable_iff_mult`, `Dynamics.IsLyapSpectrumOpen`, `Dynamics.IsLyapSpectrumLocallyAssignable` |
| Section 4 (Splitted Systems & Invariance) | `Papers.arxiv_2106_14691.Splitness` | `IsSigmaBrokenAway`, `isSigmaBrokenAway_iff_isRealizingSeq`, `IsSigmaSplitted`, `isSigmaBrokenAway_of_isSigmaBrokenAway`, `isSigmaSplitted_of_isSigmaSplitted`, `IsBrokenAway`, `IsSplittedFSS`, `IsSplitted`, `jordanShearSeq`, `not_isSplittedFSS_jordanShearSeq`, `isBrokenAway_lyapTransform`, `isSplitted_lyapTransform`, `isNormalFSS_solOfInit_single_of_diag`, `fssAngle_solOfInit_single_of_diag`, `isSplitted_of_diag`, `isSplitted_of_lyapTransform_diag` |
| Section 5 (Main Perturbation Theorem) | `Papers.arxiv_2106_14691.MainTheorem` | `exists_multPert_lyapExp_eq_add` |
| Section 6 (Stability & Openness Applications) | `Papers.arxiv_2106_14691.MainTheorem` | `not_isLyapSpectrumStable_of_isSplittedFSS_not_normal`, `isNormalFSS_of_isLyapSpectrumStable_of_isSplittedFSS`, `isLyapSpectrumOpen_of_isSplitted_of_strictMono`, `isLyapSpectrumLocallyAssignable_of_isSplitted_of_strictMono` |
| Section 7 (Concrete Examples) | `Papers.arxiv_2106_14691.Examples`, `Papers.arxiv_2106_14691` | `limsup_sin_log_eq_one`, `liminf_sin_log_eq_neg_one`, `oscDiagSeq`, `lyapSpectrum_oscDiagSeq`, `isSplittedFSS_oscNonNormalFSS`, `not_isNormalFSS_oscNonNormalFSS`, `not_isLyapSpectrumStable_oscDiagSeq`, `constDiagOneTwoSeq`, `isLyapSpectrumStable_constDiagOneTwoSeq`, `not_isSplittedFSS_of_not_isNormalFSS_constDiagOneTwoSeq` |
