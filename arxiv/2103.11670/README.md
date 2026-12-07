# Absolute Stability and Absolute Hyperbolicity in Systems with Discrete Time-Delays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, and Dmitry Turaev**,
*"Absolute stability and absolute hyperbolicity in systems with discrete time-delays"*,
`arXiv:2103.11670v1` (published in *Journal of Differential Equations*, 2022).

## Source & Attribution

- **Title**: *Absolute stability and absolute hyperbolicity in systems with discrete time-delays*
- **Author(s)**: Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev
- **Copyright**: Copyright © 2021–2022 Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11670 (`arXiv:2103.11670v1`); DOI: https://doi.org/10.1016/j.jde.2022.02.026; *Journal of Differential Equations* (published 2022-05-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of `CC BY 4.0`; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_11670.lean` and `Papers/arxiv_2103_11670/*.lean`) and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted and translated into Lean 4 from the `arXiv:2103.11670v1` LaTeX preprint (`as-v15.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, asymptotic spectral
characterizations, and numerical benchmark examples of `arXiv:2103.11670v1` (`as-v15.tex`), proved
under standard Lean axioms with zero `sorry`s and zero custom or megatheorem axioms. All
declarations live inside `namespace Papers.arxiv_2103_11670`:

- **Canonical mathematical carriers**: linear autonomous discrete-delay systems
  $\dot{x}(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$ on `Matrix ι ι ℂ` (`[Fintype ι]
  [DecidableEq ι]`) with classically differentiable trajectories `x : ℝ → ι → ℂ`
  (`ODE.IsLinearDelaySol`), compact feedback phase tori `Fin m → Real.Angle`
  ($\mathbb{T}^m = (\mathbb{R} / 2\pi\mathbb{Z})^m$) with feedback family
  $S(\Phi) = A_0 + \sum_{k=1}^m e^{i\varphi_k} A_k$ (`ODE.feedbackMatrix`), characteristic
  quasipolynomial $Q(\lambda) = \det(\lambda I - A_0 - \sum_{k=1}^m e^{-\lambda \tau_k} A_k)$
  (`ODE.delayCharQuasipoly`) linked directly to nonzero exponential solutions
  $t \mapsto e^{\lambda t} v$, operator spectra `spectrum ℂ`, and Banach-algebra spectral radii
  `spectralRadius ℂ`.
- **Main results formalized**:
  - Equivalence of absolute stability with instantaneous Hurwitz stability of $A_0$, nonsingularity
    of $S(0)$, and absence of nonzero purely imaginary eigenvalues of $S(\Phi)$ across
    $\Phi \in \mathbb{T}^m$, together with the necessary and sufficient criterion `(A1.2) ∧ (A1.3)`
    for absolute hyperbolicity (`ODE.isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance`,
    `ODE.isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance`,
    `ODE.isAbsolutelyStable_and_isAbsolutelyHyperbolic_criteria`).
  - Equivalence of absolute stability with nonsingularity of $S(0)$ and the almost-Hurwitz property
    of $S(\Phi)$ for all $\Phi \in \mathbb{T}^m$
    (`ODE.isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz`).
  - Equivalence of absolute stability with exponential stability for hierarchically large delays
    $\tau_1 = \varepsilon^{-1}$, $\tau_k = \nu_k \varepsilon^{-k}$ ($\nu_k \in [1, 1 + \varepsilon^{k-1})$)
    as $\varepsilon \to 0^+$ (`ODE.isAbsolutelyStable_iff_eventually_hierarchicalDelay`), and for a
    single delay with stability for all sufficiently large $\tau > \tau_L$
    (`ODE.isAbsolutelyStable_singleDelay_iff_exists_gt`).
  - Single-delay spectral-radius, extended-singular-map (`Matrix.IsDiscreteExpStable`), and
    asymptotic-continuous-spectrum criteria (`ODE.isAbsolutelyStable_singleDelay_iff_spectralRadius`,
    `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix`,
    `ODE.isAbsolutelyStable_singleDelay_iff_asymptoticContinuousSpectrum`), together with exact
    bridges to `PaperLib.Analysis.ODE.Observability` (`Matrix.isHurwitz_map_ofReal_iff`) and
    `PaperLib.Analysis.ODE.DelayStability`
    (`ODE.isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable`,
    `ODE.isDelayIndepStable_iff_spectralRadius`,
    `ODE.isDelayIndepStable_iff_asymptoticContinuousSpectrum`,
    `ODE.isDelayIndepStable_iff_extendedSingularMatrix`, `ODE.isDelayIndepStable_iff_exists_gt`).
  - Explicit multi-delay and single-delay complex scalar criteria, phase-maximum and asymptotic
    decay-curve formulas (`ODE.isScalarAbsolutelyStable_iff_re_add_sum_norm`,
    `ODE.isScalarAbsolutelyStable_singleDelay_iff`, `ODE.sSup_range_scalarAsymptoticDecay`,
    `ODE.scalarAsymptoticDecay_eq_zero_iff`), coupled non-commuting `2 × 2` matrix DDE witnesses
    (`ODE.exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable`,
    `ODE.exists_fin_two_noncommuting_isDelayIndepStable`,
    `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable`), and the scalar benchmarks from
    Figures 4.1 and 5.1.

## Formalization Notes

All main theorems and corollaries of `arXiv:2103.11670v1` — specifically ``,
``, ``, ``,
``, ``, ``, and
`` — hold unconditionally as stated (in Section 4.4, `as-v15.tex:658,664`
writes $a_1, a_2$ by a minor 1-index typographical shift for the single-delay coefficients $a_0, a_1$
of Eq. `\eqref{eq:scalar}`, formalized faithfully in `ODE.scalarAsymptoticDecay_eq_zero_iff` using
$a_0, a_1$). Two minor mutual-exclusivity statement discrepancies in auxiliary phase-perturbation
lemmas of `as-v15.tex` (where `defn`, `cor`, and `lem` share the global `thm` counter `1`–`18`, lines
16–22) are documented below along with compiling `Fin 2` counterexamples satisfying every standing
hypothesis and sharp mutually exclusive refinements proved alongside the literal exhaustive
disjunctions:

1. **Overlap between Cases II and III in Lemma 9 (``, `as-v15.tex:415–426`)
   and Lemma 15 (``, `as-v15.tex:749–760`, `arXiv:2103.11670v1`)**:
   - In dimension $n \ge 2$, the literal phrasing of Case III does not exclude an exceptional phase
     $\tilde{\varphi}_j$ (or $\Phi \in \mathcal{T}_0$) from simultaneously carrying *both* $0$ and a
     nonzero purely imaginary eigenvalue $i\tilde{\omega}$ ($\tilde{\omega} \ne 0$) on separate
     blocks. For $A_0 = \mathrm{diag}(-1, -1 + i)$ (Hurwitz) and $A_1 = I_2$, $S(0) = \mathrm{diag}(0, i)$
     has both $0$ and $i$ in its spectrum (Case II), while for all $\varphi \ne 0$,
     $\mathrm{Re}(e^{i\varphi}) < 1$ implies $S(\varphi)$ is Hurwitz (literal Case III with
     $\mathcal{T}_0 = \{0\}$).
   - **Formalization**: Compiling `Fin 2` counterexamples and refutations of universal mutual
     exclusivity (`Papers.arxiv_2103_11670.Matrix.exists_fin_two_isHurwitz_and_resonance_and_literal_zero_phase`,
     `Papers.arxiv_2103_11670.Matrix.not_hurwitz_add_angle_smul_literal_cases_mutually_exclusive`,
     `Papers.arxiv_2103_11670.ODE.exists_fin_two_feedbackMatrix_resonance_and_literal_zero_phase`,
     `Papers.arxiv_2103_11670.ODE.not_feedbackMatrix_hurwitz_literal_cases_mutually_exclusive`),
     literal exhaustive disjunctions (`Papers.arxiv_2103_11670.Matrix.hurwitz_add_angle_smul_literal_cases`,
     `Papers.arxiv_2103_11670.ODE.feedbackMatrix_hurwitz_literal_cases`), and sharp mutually
     exclusive refinements requiring `Matrix.IsAlmostHurwitz` at the singular phases, matching
     Eqs. `(4.4)`–`(4.5)` (`as-v15.tex:457–471`) and condition `(A2.2)` in Section 6
     (`as-v15.tex:1122–1129`) (`Papers.arxiv_2103_11670.Matrix.hurwitz_add_angle_smul_trichotomy`,
     `Papers.arxiv_2103_11670.Matrix.hurwitz_add_angle_smul_cases_mutually_exclusive`,
     `Papers.arxiv_2103_11670.ODE.feedbackMatrix_hurwitz_trichotomy`,
     `Papers.arxiv_2103_11670.ODE.feedbackMatrix_hurwitz_cases_mutually_exclusive`).

2. **Overlap between Cases I and II in Lemma 14 (``, `as-v15.tex:714–723`)
   and Lemma 16 (``, `as-v15.tex:811–819`, `arXiv:2103.11670v1`)**:
   - In dimension $n \ge 2$, decoupled invariant subspaces can realize Case I ($\exists \tilde{\omega} \ne 0,
     \tilde{\varphi}$ with $i\tilde{\omega} \in \sigma(A + B e^{i\tilde{\varphi}})$) and Case II
     ($\omega_0 = 0$ and $0 \in \sigma(A + B e^{i\varphi})$ for all $\varphi \in \mathbb{T}$)
     simultaneously: take $A_0 = \mathrm{diag}(0, -1)$, $A_1 = \mathrm{diag}(0, 2)$, $\omega_0 = 0$,
     so $0 \in \sigma(S(\varphi))$ for all $\varphi$ while $i\sqrt{3} \in \sigma(S(\pi/3))$.
   - **Formalization**: Compiling `Fin 2` counterexamples
     (`Papers.arxiv_2103_11670.Matrix.exists_fin_two_imag_mem_spectrum_both_cases`,
     `Papers.arxiv_2103_11670.ODE.exists_fin_two_feedbackMatrix_imag_both_cases`), exhaustive
     literal disjunctions (sufficient for all downstream proofs in Sections 5–6:
     `Papers.arxiv_2103_11670.Matrix.imag_mem_spectrum_add_angle_smul_dichotomy`,
     `Papers.arxiv_2103_11670.ODE.imag_mem_spectrum_feedbackMatrix_dichotomy`), and mutually
     exclusive refinements adding absence of nonzero purely imaginary eigenvalues to Case II
     (`Papers.arxiv_2103_11670.Matrix.imag_mem_spectrum_add_angle_smul_exclusive_dichotomy`,
     `Papers.arxiv_2103_11670.ODE.imag_mem_spectrum_feedbackMatrix_exclusive_dichotomy`).

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2103_11670`:

| Paper section (`as-v15.tex`, `arXiv:2103.11670v1`) | Lean 4 module | Principal declarations |
| :--- | :--- | :--- |
| Sec. 1–2 (Setup, Definition 1, Eqs. `(1.1)`–`(1.2)`, `(2.1)`, `(2.4)`, `DelayStability` bridge) | `Papers/arxiv_2103_11670/Defs.lean` | `Matrix.IsHurwitz`, `Matrix.IsAlmostHurwitz`, `Matrix.IsDiscreteExpStable`, `ODE.IsLinearDelaySol`, `ODE.feedbackMatrix`, `ODE.delayCharQuasipoly`, `ODE.isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable`, `ODE.IsAbsolutelyStable`, `ODE.IsAbsolutelyHyperbolic`, `ODE.hierarchicalDelay`, `ODE.extendedSingularMatrix`, `ODE.asymptoticContinuousSpectrum`, `ODE.hierarchicalSpectralSet` |
| Sec. 4.1–4.3, 5.1, 6 (Phase-perturbation trichotomies & resolvent spectral radius) | `Papers/arxiv_2103_11670/PhasePerturbation.lean` | `Matrix.isHurwitz_of_forall_angle_add_smul`, `Matrix.hurwitz_add_angle_smul_trichotomy`, `Matrix.imag_mem_spectrum_add_angle_smul_dichotomy`, `ODE.feedbackMatrix_hurwitz_trichotomy`, `ODE.imag_mem_spectrum_feedbackMatrix_dichotomy`, `Matrix.exists_angle_not_isAlmostHurwitz_of_not_isHurwitz`, `ODE.forall_ne_zero_spectralRadius_imag_resolvent_mul_lt_one_iff`, `ODE.forall_mem_asymptoticContinuousSpectrum_re_neg_iff` |
| Sec. 2, 5.1, 6 (Resonance reappearance, absolute hyperbolicity & Rouché–Hurwitz continuation) | `Papers/arxiv_2103_11670/Resonance.lean` | `ODE.resonantDelay`, `ODE.delayCharQuasipoly_resonantDelay_eq_zero`, `ODE.exists_injective_nonneg_resonantDelays`, `ODE.exists_hierarchicalDelay_resonant_lt`, `ODE.isAbsolutelyHyperbolic_iff_isUnit_and_no_resonance`, `ODE.isAbsolutelyStable_of_isHurwitz_zero_and_isAbsolutelyHyperbolic`, `ODE.exists_large_delay_unstable_root_of_re_pos` |
| Sec. 2, 5.1–5.2, 6 (General & hierarchical-delay stability criteria, `Fin 2` witnesses) | `Papers/arxiv_2103_11670/GeneralCriteria.lean` | `ODE.isAbsolutelyStable_iff_isHurwitz_and_isUnit_and_no_resonance`, `ODE.isAbsolutelyStable_iff_isUnit_and_forall_isAlmostHurwitz`, `ODE.isAbsolutelyStable_iff_eventually_hierarchicalDelay`, `ODE.isAbsolutelyStable_singleDelay_iff_exists_gt`, `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_im_ne_zero`, `ODE.IsAbsolutelyStable.re_neg_of_mem_hierarchicalSpectralSet_of_isUnit`, `ODE.exists_fin_two_noncommuting_twoDelay_isAbsolutelyStable` |
| Sec. 2, 3, 4.2–4.4, 5.3 (Single-delay singular map, `DelayStability` criteria, scalar DDEs & Fig. 4.1 / 5.1) | `Papers/arxiv_2103_11670/SingleAndScalar.lean` | `ODE.isAbsolutelyStable_singleDelay_iff_spectralRadius`, `ODE.isDelayIndepStable_iff_spectralRadius`, `ODE.isAbsolutelyStable_singleDelay_iff_extendedSingularMatrix`, `ODE.isDelayIndepStable_iff_extendedSingularMatrix`, `ODE.isScalarAbsolutelyStable_iff_re_add_sum_norm`, `ODE.isScalarAbsolutelyStable_singleDelay_iff`, `ODE.sSup_range_scalarAsymptoticDecay`, `ODE.scalarAsymptoticDecay_eq_zero_iff`, `ODE.exists_fin_two_noncommuting_singleDelay_isAbsolutelyStable`, `ODE.exists_fin_two_noncommuting_isDelayIndepStable`, `ODE.isScalarAbsolutelyStable_fig4_stable`, `ODE.isScalarAbsolutelyStable_fig5_stable` |
