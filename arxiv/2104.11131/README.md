# Self-Gravitating Static Balls of Power-Law Elastic Matter (`arXiv:2104.11131v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Self-gravitating static balls of power-law elastic matter*
- **Author(s)**: Artur Alho, Simone Calogero, Astrid Liljenberg
- **Copyright**: Copyright © 2021 Artur Alho, Simone Calogero, Astrid Liljenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11131 (`arXiv:2104.11131v2`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in `arXiv:2104.11131v2` (`Power_law_revision.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside inside `namespace Papers.arxiv_2104_11131` across the 12 submodules under `Papers/arxiv_2104_11131/`.

### Formalized Mathematical Results

- **Power-law stored energy framework (Section 2)**: Definition 1 (`powerdef`), stored energy `(2.2)`, constitutive principal pressures `(2.3)`–`(2.4)`, ODE coefficients `(2.5a)` and repaired `(2.5b)`, and equivalence between the linear compatibility conditions `(2.1a)`–`(2.1b)` and linear elasticity at the stress-free reference state `(2.6)`–`(2.8)`.
- **Lamé-type classification (Section 2)**: Lemma 1 (`inadstored`, inadmissibility of `(1,2)`, `(2,1)`, and `(2,2)`), Lemma 2 (`lametheo`, complete classification of Lamé types `(2.9a)`–`(2.9b)`), explicit type `(2,2,2)` solution `(2.10)`, Figure 1 (`lamefig`) limiting reductions from `(2,2,2)` to `(2,2,1)`, `(2,1,2)`, `(1,2,2)` and onward to `(1,2,1)`, `(2,1,1)`, `(1,1,2)`, and from `(2,3)`/`(3,2)` to `(1,3)`/`(3,1)` and barotropic `(1,1)` at $\nu = 1/2$ (with the sharp condition $\exists k, \beta_{kj} = \theta_j$), and barotropic fluid models `(1,\dots,1)` and `(1,1)` (`(2.19)`–`(2.20)`).
- **Explicit hyperelastic models (Sections 2–3)**: Saint Venant–Kirchhoff (SVK, `(2.11)`), quasi-linear Signorini (`(2.12)`), repaired quasi-linear John (`(2.13)`, $\varepsilon = 0$), and Hadamard (`(2.14)`) stored energy functions, principal pressures, center expansions, hyperbolicity and sign bounds, and critical density ratios $\Delta_*$, $\Delta_\flat$, and $\Delta_\sharp$.
- **Affine models and self-similar solutions (Section 2)**: Derivation of the self-similar ODE condition from `(1.3a)`, repaired Proposition 1 (`propsim`, `(2.16)`–`(2.17)`), and the affine polytropic family `(2.18)`.
- **Existence and uniqueness of static self-gravitating elastic balls (Section 3)**: Full self-contained ODE proof (local Banach contraction near the $r = 0$ singularity, global continuation, $C^1([0, R])$ regularity `ContDiffOn ℝ 1 δ (Set.Icc 0 R)`, free-boundary radial-pressure crossing, and global uniqueness) establishing:
  - **Theorem 1 (`svktheo`)**: Necessity of $\delta_c > 1$ for regular ($C^1([0, R])$) balls and existence, monotonicity, and uniqueness of strongly regular SVK balls for $1 < \delta_c < \Delta_\flat(\nu)$.
  - **Theorem 2 (`johntheo`)**: Existence, monotonicity, and uniqueness of strongly regular quasi-linear John balls for all $\delta_c > 1$.
  - **Theorem 3 (`hadtheo`)**: Necessity of $\delta_c > 1$ for regular ($C^1([0, R])$) balls and existence, monotonicity, and uniqueness of strongly regular Hadamard balls for $1 < \delta_c < \Delta_\sharp(\nu)$.

### Non-Theorem Content

- Section 3 also presents numerical ODE integrations, solution plots (Figures 2–11), and open qualitative questions (including a numerically estimated threshold $\Delta_\circ(\nu)$ for sub-unit central densities in the John and Signorini models). Those numerical experiments and open questions are exploratory rather than proved theorems in the source paper and are not asserted as theorems here.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2104_11131/PowerLawDefs.lean` | Definition 1, `(1.2)`–`(1.3)`, `(2.1)`–`(2.8)`, linear-elasticity compatibility, `(2.5b)` discrepancy analysis |
| `Papers/arxiv_2104_11131/LameClassification.lean` | Lemma 1 (`inadstored`) and Lemma 2 (`lametheo`, `(2.9)`) |
| `Papers/arxiv_2104_11131/LameExplicit.lean` | Type `(2,2,2)` explicit solution `(2.10)`, Figure 1 (`lamefig`) limits & barotropic-limit repair, Lamé realizability witnesses |
| `Papers/arxiv_2104_11131/MaterialModels.lean` | SVK `(2.11)`, quasi-linear Signorini `(2.12)`, and barotropic fluid models `(2.19)`–`(2.20)`; SVK `(2.5b)` counterexample |
| `Papers/arxiv_2104_11131/JohnHadamardModels.lean` | Repaired John model `(2.13)`, `(2.13)` discrepancy disproof, Hadamard model `(2.14)`, center formulas & thresholds |
| `Papers/arxiv_2104_11131/MaterialBounds.lean` | Removable-singularity formulas, hyperbolicity/sign bounds, and compact-box Lipschitz regularity |
| `Papers/arxiv_2104_11131/AffineSelfSimilar.lean` | Self-similar ansatz, repaired Proposition 1 (`propsim`), `(2.15)`–`(2.17)` counterexamples |
| `Papers/arxiv_2104_11131/AffinePolytropic.lean` | Affine polytropic family `(2.18)` and line 457 $C(\theta)$ counterexample & general-$\beta$ formula |
| `Papers/arxiv_2104_11131/StaticBallODE.lean` | Enclosed mass, mean density ratio, Euler equilibrium equivalence, regular ($C^1([0,R])$) & strongly regular balls |
| `Papers/arxiv_2104_11131/StaticBallLocal.lean` | Local singular-IVP existence and uniqueness on $[0, r_0]$ via contraction mapping |
| `Papers/arxiv_2104_11131/StaticBallGlobal.lean` | Global ODE continuation, $C^1([0, R])$ regularity, free-boundary crossing, and global uniqueness |
| `Papers/arxiv_2104_11131/StaticBallModels.lean` | Theorems 1, 2, and 3 (`svktheo`, `johntheo`, `hadtheo`) and joint non-vacuity witnesses |

## Formalization Notes

During formalization of `Power_law_revision.tex` (`arXiv:2104.11131v2`), several local algebraic and statement discrepancies were identified under all standing hypotheses of the paper. Each is verified by a formal counterexample and accompanied by the sharp repaired statement proved under standard Lean axioms in `Papers/arxiv_2104_11131/`:

1. **Power-law ODE coefficient $\widehat{b}$ in `(2.5b)` (`Power_law_revision.tex:167`, `arXiv:2104.11131v2`)**:
   - Equation `(2.5b)` restricts the sums to active indices $j \in J$, $i \in I_j$ ($\beta_{ij} \notin \{-1, 0\}$) while writing numerator $(\delta/\eta)^{1+\beta_{ij}} - 1$.
   - Dropping inactive indices $\beta_{ij} = 0$ from `(1.3b)` via `(2.1b)` ($\sum_{i=1}^{n_j}\alpha_{ij}(\theta_j-\beta_{ij}) = 0$) requires numerator $(\delta/\eta)^{1+\beta_{ij}} - \delta/\eta$; keeping $-1$ shifts $\widehat{b}$ by $-3\kappa\sum_{j\in J}\eta^{\theta_j}\sum_{i\in I_j}\alpha_{ij}(\theta_j-\beta_{ij})$.
   - Formalized via `Papers.arxiv_2104_11131.paperPowerBHat_sub_powerBHat`, concrete SVK counterexample `Papers.arxiv_2104_11131.paperPowerBHat_svk_ne_generalBHat` ($\kappa = 1, \nu = 1/4, \delta = 1, \eta = 2$), and repaired formula `Papers.arxiv_2104_11131.powerBHat` / `Papers.arxiv_2104_11131.generalBHat_powerStoredEnergy_eq`.

2. **Figure 1 barotropic limit arrows `(1,3) → (1,1)` and `(3,1) → (1,1)` at $\nu = 1/2$ (`Power_law_revision.tex:349–353`, `arXiv:2104.11131v2`)**:
   - Figure 1 depicts unconditioned limits `(1,3) → (1,1)` and `(3,1) → (1,1)` at $\nu = 1/2$.
   - Without the extra condition $\exists k, \beta_{kj} = \theta_j$ in the $3$-block, a genuine Lamé-type `(1,3)` model can admit a unique solution of `(2.1a)`–`(2.1b)` at $\nu = 1/2$ with all four coefficients nonzero (e.g., $\theta = (-1, 1)$, $\beta_{\cdot 1} = (-1)$, $\beta_{\cdot 2} = (-2, 0, 2)$ gives coefficients $1/2, -1/16, 3/8, 3/16$), so it does not collapse to a `(1,1)` barotropic fluid.
   - Formalized via the concrete counterexample `Papers.arxiv_2104_11131.oneThree_at_half_not_barotropic_counterexample` and the sharp repaired collapse theorems `Papers.arxiv_2104_11131.oneThree_limit_barotropic_at_half` and `Papers.arxiv_2104_11131.threeOne_limit_barotropic_at_half`.

3. **John model coefficients in `(2.13)` and Section 3.2 pressures (`Power_law_revision.tex:396–400, 609–610`, `arXiv:2104.11131v2`)**:
   - Equation `(2.13)` and the unnumbered pressure displays in Section 3.2 (lines 609–610) print coefficients with denominators $1 + 4\nu$ (and without the $1 - \nu$ factors).
   - With those printed coefficients, $\sum \alpha_{ij}\beta_{ij}^2 = 3/(1 + 4\nu)$ for every $\varepsilon$, violating `(2.1a)` ($\sum \alpha_{ij}\beta_{ij}^2 = 3(1-\nu)/(1+\nu)$) for all $\nu \notin \{-1/4, 0, 1/2\}$ and disagreeing with the center formulas in lines 618–620.
   - Formalized via `Papers.arxiv_2104_11131.paperJohn_fails_linearSystem`, concrete witness `Papers.arxiv_2104_11131.paperJohn_fails_linearSystem_quarter` ($\nu = 1/4, \varepsilon = 0$), and repaired $1+\nu$ coefficients `Papers.arxiv_2104_11131.johnAlpha`, `Papers.arxiv_2104_11131.john_powerLawLinearSystem`, `Papers.arxiv_2104_11131.john_isAdmissiblePowerLaw`, `Papers.arxiv_2104_11131.johnPrad_diag`, and `Papers.arxiv_2104_11131.johnAHat_diag`.

4. **Self-similar ODE condition `(2.15)` (`Power_law_revision.tex:421`, `arXiv:2104.11131v2`)**:
   - Substituting $\delta(r) = c r^\alpha$ and $\eta(r) = \frac{3}{3+\alpha}\delta(r)$ into `(1.3a)`, line 421 prints $-\widehat{b}\frac{\alpha}{\alpha+3}$ and omits the gravitational constant $G$.
   - Since $\eta - \delta = -\frac{\alpha}{\alpha+3}\delta$, moving the $\widehat{b}$ term to the left-hand side of `(1.3a)` yields $+\widehat{b}\frac{\alpha}{\alpha+3}$ and retains $G$.
   - Formalized via `Papers.arxiv_2104_11131.not_paperAffineCondition_of_isAffineConstitutive`, `Papers.arxiv_2104_11131.polytropic_paper_eq214_erratum`, and the exact equivalence `Papers.arxiv_2104_11131.IsAffineConstitutive` / `Papers.arxiv_2104_11131.selfSimilar_satisfiesStaticBallODE_iff`.

5. **Necessity of unique active block `(2.16)` in Proposition 1 (`Power_law_revision.tex:425–428, 441`, `arXiv:2104.11131v2`)**:
   - Proposition 1 states that a necessary condition for a power-law material to admit a self-similar solution for all $\delta > 0$ is that there exists a unique $q \in \{1,\dots,m\}$ with $I_q \ne \varnothing$.
   - An admissible power-law material can have two distinct active blocks with $I_j \ne \varnothing$ when one active block's combined affine coefficient $\alpha\widehat{a}_j + \frac{\alpha}{\alpha+3}\widehat{b}_j$ cancels identically at $\eta/\delta = 3/(3+\alpha)$.
   - Formalized via the explicit admissible two-active-block counterexample `Papers.arxiv_2104_11131.twoBlockExponents`, `Papers.arxiv_2104_11131.twoBlock_isAdmissiblePowerLaw`, `Papers.arxiv_2104_11131.twoBlock_affine_counterexample`, and the sharp repaired necessity theorems `Papers.arxiv_2104_11131.propsim_activeBlock_vanish_or_match` and `Papers.arxiv_2104_11131.propsim_necessary_unique_active_block`.

6. **Self-similar constants $C(\theta)$, $c$ in `(2.17)` and proof displays (`Power_law_revision.tex:432, 436, 444–445`, `arXiv:2104.11131v2`)**:
   - Proposition 1 reverses the sign of the $\widehat{b}$ term in $C(\theta)$, omits $G$ from $c$, leaves the ratio $\frac{1-3\theta}{3-3\theta}$ outside the exponent $\frac{1}{1-\theta}$ in `(2.17)`, and writes an extra factor $(3/(3+\alpha))^\theta$ on the right-hand sides of lines 444–445.
   - From the repaired `(2.15)` and true homogeneity $\widehat{a}(\delta,\lambda\delta) = \delta^\theta\widehat{a}(1,\lambda)$, the exact formula is $c = \left(\frac{3}{4\pi G\mathcal{K}^2}\frac{1-3\theta}{3-3\theta}C(\theta)\right)^{\frac{1}{1-\theta}}$ with $-\frac{1-\theta}{1-3\theta}\widehat{b} - \widehat{a}$ inside $\frac{2}{\theta-1}[\cdots]$.
   - Formalized via `Papers.arxiv_2104_11131.john_paperAffineC_eq`, `Papers.arxiv_2104_11131.john_paper_eq217_erratum`, and the repaired Proposition 1 characterization `Papers.arxiv_2104_11131.powerAHat_scale_single_block`, `Papers.arxiv_2104_11131.powerBHat_scale_single_block`, `Papers.arxiv_2104_11131.affineC`, `Papers.arxiv_2104_11131.affineCoeff`, and `Papers.arxiv_2104_11131.propsim_iff`.

7. **Unnumbered polytropic $C(\theta)$ display after `(2.18)` (`Power_law_revision.tex:457`, `arXiv:2104.11131v2`)**:
   - For the affine polytropic family `(2.18)`, the unnumbered display at line 457 prints $C(\theta) = \frac{1-\nu}{1+\nu}\frac{18((3-3\theta)/(1-3\theta))^\theta(5-2\theta)}{(1-3\theta)^2} > 0 \iff \theta \in (-\infty, 1/3) \cup (1, 5/2)$.
   - In general $C(\theta)$ depends on both $\kappa$ and $\beta$; even at $\kappa = 1$ and $\beta = -1$, the repaired formula has linear factor $(1 - 4\theta)$ rather than $(5 - 2\theta)$, which is positive only on $(-\infty, 1/4)$ (excluding $\theta = -1, 0$) and strictly negative on $(1/4, 1/3) \cup (1, \infty)$ (in particular negative at $\theta = 2 \in (1, 5/2)$, where no positive self-similar solution exists).
   - Formalized via `Papers.arxiv_2104_11131.polytropic13_affineC_depends_on_beta`, `Papers.arxiv_2104_11131.polytropic_paper_eq217_counterexample` ($\theta = 2, \beta = -1, \nu = 1/4, \kappa = 1, G = 1, \mathcal{K} = 1$), and the exact formulas `Papers.arxiv_2104_11131.polytropic31_affineC_eq`, `Papers.arxiv_2104_11131.polytropic13_affineC_eq`, `Papers.arxiv_2104_11131.polytropic13_affineC_neg_one`, and `Papers.arxiv_2104_11131.polytropic13_affineC_neg_one_pos_iff`.

8. **Minor LHS omissions in Sections 3.3 and 3.4 (`Power_law_revision.tex:765–766, 774, 895–897`, `arXiv:2104.11131v2`)**:
   - The unnumbered principal pressure displays for Hadamard (lines 765–766) and Signorini (lines 895–897) omit the factor $\kappa^{-1}$ on the left-hand side, and line 774 prints $\kappa^{-1}\widehat{p}_{\mathrm{rad}}(\delta_c,\delta_c) = \kappa^{-1}\widehat{p}_{\mathrm{rad}}(\delta_c,\delta_c)$ instead of $\kappa^{-1}\widehat{p}_{\mathrm{rad}}(\delta_c,\delta_c) = \kappa^{-1}\widehat{p}_{\mathrm{tan}}(\delta_c,\delta_c)$.
   - Formalized with the exact $\kappa$-scaled identities in `Papers.arxiv_2104_11131.hadPrad_eq`, `Papers.arxiv_2104_11131.hadPtan_eq`, `Papers.arxiv_2104_11131.sigPrad_eq`, and `Papers.arxiv_2104_11131.sigPtan_eq`.
