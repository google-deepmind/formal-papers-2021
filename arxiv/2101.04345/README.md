# From Control to Mathematics — Part I: Controllability-Based Design for Iterative Methods in Solving Linear Equations (`arXiv:2101.04345v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2101.04345v1` (`tilc_s.tex`) inside `namespace Papers.arxiv_2101_04345`.

## Formalization Notes

- **Paper**: Deyuan Meng and Yuxin Wu, *"From Control to Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear Equations"*, `arXiv:2101.04345v1` (https://arxiv.org/abs/2101.04345, DOI: https://doi.org/10.1109/TAC.2021.3115455).
- **Compiled source**: `tilc_s.tex` (lines 36–2485).

All formalization boundary counterexamples and amended statements below are proved on canonical matrix and vector carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Completely Uncontrollable Zero-Transfer Boundary in Theorem 1(2) (``) and Theorem 7 (``, `\eqref{eq27}`)

- **Compiled source locations (`arXiv:2101.04345v1`, `tilc_s.tex`)**:
  - Section III-B, Theorem 1(2) (``, lines 282–294, proof at lines 304–318): states that either $\mathcal{Y}_{R} = \mathcal{Y}_{T}$ or $\mathcal{Y}_{R} = \{0\}$ holds, *"where $\mathcal{Y}_{R} = \mathcal{Y}_{T}$ if and only if $\mathrm{rank}(\bm{G}) = q$."*
  - Section V, Theorem 7 (``, `\eqref{eq27}`, lines 660–687, proof in Appendix A at lines 1950–1957): states that $\mathcal{U}_{\mathrm{ILC}}(\bm{Y}_{d}) = \mathcal{U}_{d}(\bm{Y}_{d}) = \{(\bm{G}^{\mathrm{T}}\bm{G})^{-1}\bm{G}^{\mathrm{T}}\bm{Y}_{d}\}$ for all $\bm{Y}_{d} \in \mathcal{Y}_{T}$ *"if and only if $\mathcal{Y}_{T} = \mathcal{Y}_{R}$ holds."*
- **Mathematical boundary note**:
  Section IV-A (``, lines 354–356 and line 434) explicitly includes $\bm{G} = 0 \in \mathbb{R}^{p \times q}$ as the *completely uncontrollable* regime of the ILC error system. When $\bm{G} = 0$ with $q \ge 1$ (for instance $p = q = 2$), $\mathcal{Y}_{T} = \mathrm{span}\,\bm{G} = \{0\}$, and $\bm{Y}_{d} = 0$ admits infinitely many solutions $\bm{U}_{d} \in \mathbb{R}^{q}$, so $\mathcal{Y}_{R} = \{0\} = \mathcal{Y}_{T}$ holds even though $\mathrm{rank}(\bm{G}) = 0 \neq q$, while $\mathcal{U}_{\mathrm{ILC}}(0) = \mathcal{U}_{d}(0) = \mathbb{R}^{q}$ is not a singleton. In Theorem 1(2) (line 317), the proof deduces $\mathcal{Y}_{R} = \{0\}$ when $\mathrm{rank}(\bm{G}) < q$ by testing nonzero elements $\bm{Y}_{d} \in \mathcal{Y}_{T}$, which is vacuous when $\mathcal{Y}_{T} = \{0\}$ ($\bm{G} = 0$).
- **Counterexample and formalization**:
  - **Counterexamples (`Papers/arxiv_2101_04345/Errata.lean`)**:
    - `Papers.arxiv_2101_04345.isCompletelyUncontrollable_errataZeroG`
    - `Papers.arxiv_2101_04345.realizabilitySubspace_eq_trackabilitySubspace_errataZeroG_and_rank_ne`
    - `Papers.arxiv_2101_04345.learnedInputSet_errataZeroDecomp_counterexample`
  - **Amended theorems (`Papers/arxiv_2101_04345/Basic.lean`, `Papers/arxiv_2101_04345/Synthesis.lean`)**:
    - `Papers.arxiv_2101_04345.realizabilitySubspace_eq_trackabilitySubspace_iff` ($\mathcal{Y}_{R} = \mathcal{Y}_{T} \iff \mathrm{rank}(\bm{G}) = q \lor \bm{G} = 0$) and `Papers.arxiv_2101_04345.realizabilitySubspace_eq_trackabilitySubspace_iff_of_ne_zero` (for $\bm{G} \neq 0$).
    - `Papers.arxiv_2101_04345.forall_learnedInputSet_eq_singleton_iff_rank_eq` (singleton equivalence with $\mathrm{rank}(\bm{G}) = q$) and `Papers.arxiv_2101_04345.forall_learnedInputSet_eq_singleton_iff_eq_realizabilitySubspace_of_ne_zero` (for $\bm{G} \neq 0$).

---

### 2. Initial-Input Quantification vs. Matrix Nilpotency Index in Theorem 9 (``, `\eqref{e013}`–`\eqref{e14}`)

- **Compiled source locations (`arXiv:2101.04345v1`, `tilc_s.tex`)**:
  - Section VI, Theorem 9 (``, lines 834–890, `\eqref{e013}`–`\eqref{e14}`) and Appendix C (`\eqref{e015}`–`\eqref{e016}`, lines 2232–2260).
- **Mathematical boundary note**:
  Theorem 9 (``) states that for $\bm{Y}_{d} \in \mathcal{Y}_{T}$, there exists $\nu_{1} \in \mathbb{Z}_{m}$ ($m = \mathrm{rank}(\bm{G})$) satisfying
  $$\bm{U}_{k} \neq \bm{U}_{d} \text{ and } \bm{Y}_{k} \neq \bm{Y}_{d} \quad (\forall k \le \nu_{1} - 1), \qquad \bm{U}_{k} = \bm{U}_{d} \text{ and } \bm{Y}_{k} = \bm{Y}_{d} \quad (\forall k \ge \nu_{1})$$
  for some $\bm{U}_{d} \in \mathcal{U}_{\mathrm{ILC}}(\bm{Y}_{d})$ if and only if $\rho(I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1}) = 0$, where $\nu_{1}$ is the minimal integer satisfying $(I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1})^{\nu_{1} - 1} \neq 0$ and $(I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1})^{\nu_{1}} = 0$ (and analogously for $\bm{Y}_{d} \notin \mathcal{Y}_{T}$ with $\bm{K} = \widehat{\bm{K}}\bm{F}_{1}^{\mathrm{T}}$ and $\nu_{2}$).

  In Appendix C (`\eqref{e015}`–`\eqref{e016}`, line 2257), the proof identifies the vector trajectory condition $(I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1})^{k}(\bm{U}_{1,0}^{\ast} - \bm{F}_{1}^{\mathrm{T}}\bm{Y}_{d}) \neq 0$ ($\forall k \le \nu_{1} - 1$) for an individual initial input $\bm{U}_{0}$ with the matrix nilpotency-index condition $(I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1})^{\nu_{1} - 1} \neq 0$:
  1. Even on Example 1's rank-$2$ matrix $\bm{G} \in \mathbb{R}^{5 \times 3}$ and deadbeat gain $\bm{K} = \widehat{\bm{K}}\bm{F}_{1}^{\mathrm{T}}$ where $I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}\bm{H}_{1} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ has spectral radius $0$ and unique matrix nilpotency index $\nu_{1} = \nu_{2} = 2$, a non-solution initial input such as $\bm{U}_{0} = [2, 1, 0]^{\mathrm{T}}$ for $\bm{Y}_{d} = [1, 3, 4, 2, 2]^{\mathrm{T}} \in \mathcal{Y}_{T}$ (or $\bm{U}_{0} = [2, 2/5, 0]^{\mathrm{T}}$ for $\bm{Y}_{d} = [1, 2, 1, 1, 2]^{\mathrm{T}} \notin \mathcal{Y}_{T}$) reaches exact convergence at $k = 1 = \nu_{1} - 1$.
  2. Conversely, for a single fixed initial input $\bm{U}_{0} = [2, 1, 0]^{\mathrm{T}}$, a stabilizing gain with $I - \bm{F}_{1}^{\mathrm{T}}\bm{G}\bm{K}'\bm{H}_{1} = \mathrm{diag}(0, 1/2)$ achieves exact $1$-step convergence along that trajectory while having spectral radius $1/2 \neq 0$.
- **Counterexample and formalization**:
  - **Counterexamples (`Papers/arxiv_2101_04345/Errata.lean`)**:
    - `Papers.arxiv_2101_04345.errataEx1_trackable_early_termination`
    - `Papers.arxiv_2101_04345.errataEx1_single_trajectory_not_nilpotent`
    - `Papers.arxiv_2101_04345.errataEx1_untrackable_early_termination`
  - **Amended theorems (`Papers/arxiv_2101_04345/Deadbeat.lean`)**:
    - Uniform-in-$\bm{U}_{0}$ finite-step equivalences: `Papers.arxiv_2101_04345.hasReducedDeadbeatCondition_iff_finite_convergence` and `Papers.arxiv_2101_04345.hasSubsystemDeadbeatCondition_iff_finite_convergence`.
    - Sharp matrix nilpotency index ($\nu_{1}, \nu_{2} = \deg \mathrm{minpoly}$) with an initial-input witness requiring all $\nu_{1}$ (respectively $\nu_{2}$) steps for $m \ge 1$: `Papers.arxiv_2101_04345.deadbeat_convergence_of_hasReducedDeadbeatCondition` and `Papers.arxiv_2101_04345.deadbeat_convergence_of_hasSubsystemDeadbeatCondition`.
    - Unique per-trajectory stopping step $\nu_{0} \le \nu_{1} \le m$ (respectively $\nu_{0} \le \nu_{2} \le m$) for each individual $\bm{U}_{0} \in \mathbb{R}^{q}$: `Papers.arxiv_2101_04345.existsUnique_stopping_step_of_hasReducedDeadbeatCondition` and `Papers.arxiv_2101_04345.existsUnique_stopping_step_of_hasSubsystemDeadbeatCondition`.

## Source & Attribution

- **Title**: *From Control to Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear Equations*
- **Author(s)**: Deyuan Meng, Yuxin Wu
- **Copyright**: Copyright © 2021 Deyuan Meng, Yuxin Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04345 (`arXiv:2101.04345v1`); DOI: https://doi.org/10.1109/TAC.2021.3115455; arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, iterative stopping algorithm (Algorithms 1 and 2), and concrete benchmark example (Examples 1 and 2) in the compiled source `tilc_s.tex` (`arXiv:2101.04345v1`) is formalized in `namespace Papers.arxiv_2101_04345` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture hypotheses.

Two subtle boundary conditions in the compiled statements (the completely uncontrollable $\bm{G} = 0$ case in Theorem 1(2) and Theorem 7 (``, `\eqref{eq27}`), and the relationship between initial-input quantification and the matrix nilpotency index in Theorem 9 (``)) are documented with self-contained counterexamples and sharp repaired equivalences in `## Formalization Notes` and `Papers/arxiv_2101_04345/Errata.lean`. The numerical trajectory plot in Figure 2 (``) illustrates the horizon-$100$ tracking convergence proved symbolically in `Papers/arxiv_2101_04345/TwoDimExample.lean`.

## Module Map (`Papers/arxiv_2101_04345.lean`)

| Module | Sections in `tilc_s.tex` (`arXiv:2101.04345v1`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_04345/Basic.lean` | Sections II & III (``, ``, ``, ``–``, ``) | LAE formulation, iteration-axis error dynamics, $k$-stability, trackability/realizability subspaces, `ColumnSpaceDecomp`, and trackability/realizability criteria |
| `Papers/arxiv_2101_04345/Controllability.lean` | Section IV (``, ``, ``–``) | Controllable $k$-states, controllability/uncontrollability subspaces, $k$-stabilizability equivalences, controllability decomposition, spectral nilpotency, and P-type ILC update law |
| `Papers/arxiv_2101_04345/Synthesis.lean` | Section V (trackable) & Appendix A (``–``, ``, ``) | Equality of trackability and controllability subspaces, necessary/sufficient P-type ILC tracking, asymptotic affine/convex solution learning, and full-rank corollaries |
| `Papers/arxiv_2101_04345/LeastSquares.lean` | Section V (untrackable) & Appendix B (``, ``) | Euclidean $\ell^2$ least-squares solutions, $\{1,3\}$-inverse parameterizations, untrackable P-type ILC convergence, and complement-orthogonality criteria |
| `Papers/arxiv_2101_04345/Deadbeat.lean` | Section VI & Appendix C (``, ``) | Matrix nilpotency index, minimal polynomial degree, and finite-iteration deadbeat convergence (uniform and per-trajectory forms) |
| `Papers/arxiv_2101_04345/LinearSolvers.lean` | Section VII (``, `\eqref{e017}`–`\eqref{e018}`, ``, ``, Algorithms 1 & 2) | Reduced-gain equivalence, Schur-stable and nilpotent candidate gain formulas, solvable/unsolvable LAE synthesis, and finite-tolerance stopping algorithms |
| `Papers/arxiv_2101_04345/LinearSolverExample.lean` | Section VII, Example 1 | Concrete `5 × 3` rank-`2` deadbeat LAE solver benchmark (solvable and unsolvable cases) |
| `Papers/arxiv_2101_04345/TwoDimLifting.lean` | Section VIII-A (``, ``) | 2-D discrete-time LTI ILC systems, uniform relative degree, super-vector lifting, and block-Toeplitz rank bounds |
| `Papers/arxiv_2101_04345/TwoDimSynthesis.lean` | Section VIII-B (``–``, ``) | 2-D trackability, realizability, controllability/decomposition, and block P-type ILC tracking synthesis |
| `Papers/arxiv_2101_04345/TwoDimExample.lean` | Section VIII-B, Example 2 | Concrete rank-`1` `2 × 2` MIMO 2-D ILC benchmark over horizon `N = 100` with closed-loop spectral radius `0.96` |
| `Papers/arxiv_2101_04345/Errata.lean` | Statement boundary counterexamples | Genuine-carrier counterexamples accompanying `## Formalization Notes` |
