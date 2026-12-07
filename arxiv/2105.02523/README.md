# Formalization of `arXiv:2105.02523v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Front propagation of a sexual population with evolution of dispersion: a formal analysis*  
**Authors**: Léonard Dekens and Florian Lavigne  
**Source**: `main.tex`, `supplementary.tex`, and `Supplementaries/cemracs_sex.m`  
**Umbrella module**: `Papers.arxiv_2105_02523` (`Papers/arxiv_2105_02523.lean`)

## Formalization Notes

Three genuine mathematical/code formalization notes in `arXiv:2105.02523v1` (singularity of $a(y)$ and $g(y, \eta)$ at $y = 0 \in \mathbb{R} \setminus \{y_c\}$, single global power-law jump obstruction and $(-\infty, 0)$ singular Euler non-uniqueness in Remark 1, and 1-based index assignment `xlimi(it+1) = I(1)` in `cemracs_sex.m:112`) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

Paper: Léonard Dekens and Florian Lavigne, *Front propagation of a sexual population with evolution
of dispersion: a formal analysis* (`arXiv:2105.02523v1`,
`main.tex`, `supplementary.tex`, and
`Supplementaries/cemracs_sex.m`).

Every repair hypothesis added to a mathematical statement in `Papers/arxiv_2105_02523/` is
justified below with compiling Lean 4 counterexamples satisfying all remaining original hypotheses
alongside sharp amended theorems.

---

## Source & Attribution

- **Title**: *Front propagation of a sexual population with evolution of dispersion: a formal analysis*
- **Author(s)**: Léonard Dekens, Florian Lavigne
- **Copyright**: Copyright © 2021 Léonard Dekens, Florian Lavigne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02523 (`arXiv:2105.02523v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2105.02523v1` in `namespace Papers.arxiv_2105_02523`, covering the continuous reaction-diffusion-reproduction PDEs and nondimensionalization, the accelerating $t^{5/4}$ front propagation conjecture (`Papers.arxiv_2105_02523.SexualFrontConjecture`) and its conditional consequences under standard Lean axioms, the finite-difference explicit Euler numerical scheme and MATLAB script analysis, the self-similar Hopf–Cole transformation and 1D/2D Laplace asymptotics, the coupled front ODE system and power-law uniqueness classification, and the dyadic midpoint functional equation resolution of the first-order corrector $u_1(y, \eta)$.

## Module Architecture

| Package | Module | Scope |
|:--- |:--- |:--- |
| `PaperLib` | `PaperLib/Analysis/FunctionalEquation/DyadicMidpoint.lean` | Dyadic midpoint operator $L_{a_0} u(t) = u(t) + u(a_0) - 2 u((t + a_0)/2)$, $2$D affine kernel under differentiability at $a_0$, dyadic series $\sum_{k=0}^\infty 2^k T(a_0 + (t - a_0)/2^k)$, quadratic remainder bounds, and second-derivative Taylor integral representation. |
| `Papers` | `Papers/arxiv_2105_02523/Model.lean` | Gaussian segregation kernel (`segregationKernel`), asexual & Fisher infinitesimal sexual reproduction operators, variance-$2\lambda^2$ Gaussian equilibrium (`gaussianTraitProfile`), unrescaled/rescaled PDEs, and exact nondimensionalization equivalence (`isRescaledPDESolution_rescaleDensity_iff`). |
| `Papers` | `Papers/arxiv_2105_02523/FrontConjecture.lean` | Front constant $y_c = 4\sqrt{\lambda / 3}$, front position $X(t) = y_c t^{5/4}$, mean traits behind/ahead of the front, exponential prefactor, unrescaled Discussion & supplementary formulas, truncated Gaussian IC & median front position $\sqrt{2\log 2}$, open conjecture `SexualFrontConjecture`, conditional peak limits & unrescaled transfer, and stationary/time-decaying witnesses. |
| `Papers` | `Papers/arxiv_2105_02523/Scheme.lean` | Spatial/trait/time meshes, discrete Neumann–Dirichlet Laplacian $A_x^N$ (summation by parts & negative definiteness), discrete sexual reproduction matrix & MATLAB `rho_without_dth` cancellation, explicit Euler scheme & CFL nonnegativity preservation, simulation diffusive CFL verification, and numerical front/mean-trait observables + `cemracs_sex.m` loop formalization note. |
| `Papers` | `Papers/arxiv_2105_02523/SelfSimilar.lean` | Self-similar Hopf–Cole transform $f(t,x,\theta) = \exp(-t u(\log t, t^{-5/4} x, t^{-1/2} \theta))$ & exact PDE equivalence, uniform little-$o$, quadratic profile $u_0$ & variance-$2\lambda^2$ saddle-point selection, 1D/2D Laplace method limits, and asymptotic limit equation `SatisfiesAsymptoticLimitEqAt`. |
| `Papers` | `Papers/arxiv_2105_02523/AsymptoticODE.lean` | Coupled front ODE system `SatisfiesFrontODESystemAt`, explicit piecewise profiles `asymptoticMeanTrait` & `asymptoticPrefactor`, bridges to `FrontConjecture`, repaired regularity & ODE solution on $\mathbb{R} \setminus \{0, y_c\}$, vertical-cusp counterexamples at $y = 0$, and sharp power-law uniqueness & global classification on $\mathbb{R}$. |
| `Papers` | `Papers/arxiv_2105_02523/AsymptoticSolution.lean` | Logarithmic target $T_y = \log g(y, \cdot)$, $\mathrm{finrank}\,\ker(L_y) = 2$, tangency–ODE equivalence, cubic factorizations & strict positivity of $g(y, \eta)$ on $a(y)\cdot(0,2)$, dyadic corrector `asymptoticCorrector` with quadratic-in-$|J|$ bounds & uniqueness, and Hopf–Cole ansatz reconstruction (`hopfColeAnsatzDensity`). |
| `Papers` | `Papers/arxiv_2105_02523.lean` | Umbrella module re-exporting all six paper modules. |

## Source Correspondence Summary

- **Section 1–2 (`main.tex:95–220`) & Section 5 Discussion (`main.tex:790–820`)**: `Model.lean` and `FrontConjecture.lean` (formalizing Conjecture 1 / `` as an explicit `: Prop` predicate `Papers.arxiv_2105_02523.SexualFrontConjecture` with conditional theorems under standard Lean axioms).
- **Section 3 (`main.tex:221–377`), `supplementary.tex`, & `Supplementaries/cemracs_sex.m`**: `FrontConjecture.lean` and `Scheme.lean`.
- **Section 4.1–4.2 (`main.tex:379–557`)**: `SelfSimilar.lean`.
- **Section 4.3 (`main.tex:559–726`)**: `PaperLib/Analysis/FunctionalEquation/DyadicMidpoint.lean`, `AsymptoticODE.lean`, and `AsymptoticSolution.lean`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2105_02523.SexualFrontConjecture` (`def` in `Papers/arxiv_2105_02523/FrontConjecture.lean`, formalizing Conjecture 1 / `` of `main.tex:177–195`), passed as an explicit hypothesis `(hconj : SexualFrontConjecture)` to `Papers.arxiv_2105_02523.satisfiesSexualFrontAsymptotics_rescaleDensity_of_conjecture` (and `hf : SatisfiesSexualFrontAsymptotics lam f` to `Papers.arxiv_2105_02523.tendsto_peak_behind_of_satisfiesSexualFrontAsymptotics`, `Papers.arxiv_2105_02523.tendsto_peak_ahead_div_of_satisfiesSexualFrontAsymptotics`, `Papers.arxiv_2105_02523.tendsto_peak_frontPos_of_satisfiesSexualFrontAsymptotics`, and `Papers.arxiv_2105_02523.unrescaleDensity_asymptotics_of_satisfiesSexualFrontAsymptotics`).

## Formalization note 1: Singularity of $a(y)$ and $g(y, \eta)$ at $y = 0 \in \mathbb{R} \setminus \{y_c\}$

1. **Source location**:
   - `main.tex`, lines 612–632, Proposition 1 (``,
     `arXiv:2105.02523v1`): claims that $a, b \in \mathcal{C}^0(\mathbb{R}) \cap
     \mathcal{C}^1(\mathbb{R} \setminus \{y_c\})$ given behind the front ($y \le y_c$) by $a(y) =
     \lambda^{4/5} 6^{1/5} y^{2/5}$ (real symmetric fifth-root power $\lambda^{4/5} 6^{1/5}
     (y^2)^{1/5}$) and $b(y) = 0$ satisfy the coupled ODE system
     `` (eq. (27)) for all $y \neq y_c$.
   - `main.tex`, lines 641–647 (Proposition 2), lines 686–689
     (``, eq. (28)), and lines 720–722: claim that for every $y \in \mathbb{R} \setminus
     \{y_c\}$, making the change of variable $\eta = a(y) X$ yields $g(y, \eta) > 0$ on
     $a(y) \cdot (0, 2)$, smoothness of $T_y = \log g(y, \cdot)$, convergence of the dyadic
     corrector series $u_1(y, \eta)$, and a solution $(a, b, u_1)$ of the asymptotic limit equation
     `` (eq. (21)).

2. **Mathematical counterexample**:
   Since $y_c = 4\sqrt{\lambda / 3} > 0$ for every $\lambda > 0$, the origin $y = 0$ belongs to
   $\mathbb{R} \setminus \{y_c\}$. However:
   - Near $y = 0$, $a(y) = \lambda^{4/5} 6^{1/5} |y|^{2/5}$ satisfies
     $|(a(y) - a(0)) / y| = \lambda^{4/5} 6^{1/5} |y|^{-3/5} \to +\infty$ as $y \to 0$ ($y \neq 0$).
     Hence $a$ has a vertical cusp at $y = 0$, is **not** differentiable at $y = 0$, does **not**
     belong to $\mathcal{C}^1(\mathbb{R} \setminus \{y_c\})$, and fails the differential system
     eq. (27) at $y = 0$. (By contrast, $b(y) \equiv 0$ on $(-\infty, y_c]$ *is* genuinely
     $\mathcal{C}^1(\mathbb{R} \setminus \{y_c\})$.)
   - At $y = 0$, $a(0) = 0$, so the rescaled interval $a(0) \cdot (0, 2) = \emptyset$ collapses,
     the change of variables $X = \eta / a(0)$ divides by zero, $(a, b, u_1)$ cannot satisfy the
     asymptotic limit equation at $y = 0$ (which differentiates $a$ at $y$), and for any fixed
     $\eta > 0$,
     $$g(y, \eta) = 1 - \frac{6}{25} \frac{\eta}{a(y)} \left(\frac{\eta}{a(y)} - 1\right)^2 \longrightarrow -\infty \quad \text{as } y \to 0,\; y \neq 0.$$

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2105_02523.zero_mem_compl_frontConst` (`Papers/arxiv_2105_02523/AsymptoticODE.lean`):
     `(0 : ℝ) ∈ ({frontConst lam}ᶜ)` for `0 < lam`.
   - `Papers.arxiv_2105_02523.tendsto_abs_div_asymptoticMeanTrait_nhdsNE_zero` (`AsymptoticODE.lean`):
     `Filter.Tendsto (fun y ↦ |(asymptoticMeanTrait lam y - asymptoticMeanTrait lam 0) / y|) (𝓝[≠] 0) Filter.atTop`.
   - `Papers.arxiv_2105_02523.not_differentiableAt_asymptoticMeanTrait_zero` (`AsymptoticODE.lean`):
     `¬ DifferentiableAt ℝ (asymptoticMeanTrait lam) 0` for `0 < lam`.
   - `Papers.arxiv_2105_02523.not_contDiffOn_asymptoticMeanTrait_compl` (`AsymptoticODE.lean`):
     `¬ ContDiffOn ℝ 1 (asymptoticMeanTrait lam) ({frontConst lam}ᶜ)` for `0 < lam`.
   - `Papers.arxiv_2105_02523.not_satisfiesFrontODESystemAt_asymptotic_zero` (`AsymptoticODE.lean`):
     `¬ SatisfiesFrontODESystemAt lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) 0` for `0 < lam`.
   - `Papers.arxiv_2105_02523.not_satisfiesAsymptoticLimitEqAt_asymptotic_zero` (`AsymptoticSolution.lean`):
     `¬ SatisfiesAsymptoticLimitEqAt lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) u₁ 0 η` for `0 < lam`.
   - `Papers.arxiv_2105_02523.tendsto_asymptoticPoly_asymptotic_nhdsNE_zero` (`AsymptoticSolution.lean`):
     `Tendsto (fun y ↦ asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η) (𝓝[≠] 0) atBot` for `0 < lam` and `0 < η`.

4. **Sharp repaired Lean theorems**:
   Excluding $y = 0$ where required (`y ∈ ({0, frontConst lam}ᶜ)`) while preserving global
   continuity on $\mathbb{R}$ and $\mathcal{C}^1(\mathbb{R} \setminus \{y_c\})$ regularity of $b$:
   - `Papers.arxiv_2105_02523.continuous_asymptoticMeanTrait`,
     `Papers.arxiv_2105_02523.continuous_asymptoticPrefactor`,
     `Papers.arxiv_2105_02523.contDiffOn_asymptoticPrefactor` (on `{frontConst lam}ᶜ`),
     `Papers.arxiv_2105_02523.contDiffOn_asymptoticMeanTrait` (on `{0, frontConst lam}ᶜ`), and
     `Papers.arxiv_2105_02523.satisfiesFrontODESystemAt_asymptotic` (on `{0, frontConst lam}ᶜ`),
     together with front-kink sharpness
     `Papers.arxiv_2105_02523.not_differentiableAt_asymptoticMeanTrait_frontConst` and
     `Papers.arxiv_2105_02523.not_differentiableAt_asymptoticPrefactor_frontConst`
     (`AsymptoticODE.lean`).
   - `Papers.arxiv_2105_02523.asymptoticPoly_asymptotic_pos`,
     `Papers.arxiv_2105_02523.contDiffOn_asymptoticLogTarget_asymptotic`,
     `Papers.arxiv_2105_02523.exists_closedInterval_pos_and_dyadicMidpointSeries_bounds`,
     `Papers.arxiv_2105_02523.satisfiesAsymptoticLimitEqAt_asymptoticCorrector`, and
     `Papers.arxiv_2105_02523.eq_asymptoticCorrector_iff_on_scaledInterval` on
     `{0, frontConst lam}ᶜ` (`AsymptoticSolution.lean`).

---

## Formalization note 2: Global Single Power-Law Obstruction and $(-\infty, 0)$ Branch Non-Uniqueness (Remark 1)

1. **Source location**:
   - `main.tex`, lines 634–636 (Remark 1, `arXiv:2105.02523v1`):
     states verbatim: *"The functions $a$, $b$ and $y_c$ given in the previous proposition are the
     only solutions of `\eqref{chap_cemracs_sex:sys:aetbetyc}` of the form: $a(y) = Cy^m$,
     $b(y)=Ky^n-1$ that are positive for $y>y_c$ and continuous in $y_c$."*

2. **Mathematical counterexamples**:
   Taken literally on $\mathbb{R} \setminus \{y_c\}$ (or even $(0, \infty) \setminus \{y_c\}$), the
   statement fails in two distinct ways:
   - **Jump obstruction across $y_c$**: No single pair of power laws $a(y) = C y^m$ and
     $b(y) = K y^n - 1$ can solve eq. (27) on both $(0, y_c)$ and $(y_c, \infty)$, because
     $-b(y) + \frac{5}{4} y b'(y) - a(y) b'(y)^2$ is continuous at $y_c > 0$ for smooth power laws,
     yet eq. (27) equates it to $\mathbf{1}_{\{y \ge y_c\}}$, jumping from $0$ on $(0, y_c)$ to $1$
     on $(y_c, \infty)$.
   - **Singular Euler non-uniqueness on $(-\infty, 0)$**: Even after restricting the power-law
     ansatz to the tail $(y_c, \infty)$ with $b \equiv 0$ behind $y_c$, behind the front eq. (27)
     reduces to the singular homogeneous Euler ODE $-\frac{5}{4} y a'(y) + \frac{1}{2} a(y) = 0$,
     whose solutions on $(-\infty, 0)$ and $(0, y_c)$ decouple across $y = 0$: for **every**
     $Q_{\mathrm{neg}} \in \mathbb{R}$, patching $Q_{\mathrm{neg}} (-y)^{2/5}$ on $(-\infty, 0)$ with
     `asymptoticMeanTrait lam` on $[0, \infty)$ yields a global $\mathcal{C}^0(\mathbb{R}) \cap
     \mathcal{C}^1(\mathbb{R} \setminus \{0, y_c\})$ solution of eq. (27) on $\mathbb{R} \setminus
     \{0, y_c\}$ (strictly positive away from $0$ whenever $Q_{\mathrm{neg}} > 0$).

3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2105_02523.not_satisfiesFrontODESystemAt_powerLaw` and
     `Papers.arxiv_2105_02523.not_satisfiesFrontODESystemAt_powerLaw_sq` (`AsymptoticODE.lean`):
     prove that for every `0 < y_c` and `C K m n : ℝ`, no single power-law pair solves
     `SatisfiesFrontODESystemAt` on `(0, y_c) ∪ (y_c, ∞)`.
   - `Papers.arxiv_2105_02523.asymptoticNegBranch`,
     `Papers.arxiv_2105_02523.satisfiesFrontODESystemAt_asymptoticNegBranch`, and
     `Papers.arxiv_2105_02523.exists_distinct_asymptotic_solution` (`AsymptoticODE.lean`):
     construct the 1-parameter family and prove that for `0 < lam` there exists
     `a ≠ asymptoticMeanTrait lam` that is continuous on `ℝ`, `ContDiffOn ℝ 1` on
     `ℝ \ {0, frontConst lam}`, strictly positive on `ℝ \ {0}`, and solves
     `SatisfiesFrontODESystemAt` on `ℝ \ {0, frontConst lam}` with `asymptoticPrefactor lam`.

4. **Sharp repaired Lean theorems**:
   - `Papers.arxiv_2105_02523.eq_frontConst_of_powerLaw_ahead` (`AsymptoticODE.lean`):
     ahead-of-front power-law tails $a(y) = C y^m > 0$, $b(y) = K y^n - 1 > 0$ on $(y_c, \infty)$
     with $b(y_c^+) = 0$ uniquely force $m = 2/3$, $n = 4/3$, $C = (3\lambda^2 / 2)^{1/3}$,
     $K = (3 / (16\lambda))^{2/3}$, and $y_c = y_c(\lambda)$.
   - `Papers.arxiv_2105_02523.eqOn_Ici_asymptotic_of_powerLaw_ahead` (`AsymptoticODE.lean`):
     continuous profiles on $[0, \infty)$ with $b = 0$ on $(0, y_c]$ and power-law tails ahead of
     $y_c$ uniquely equal `asymptoticMeanTrait lam` and `asymptoticPrefactor lam` on $[0, \infty)$
     with $y_c = \mathrm{frontConst}(\lambda)$.
   - `Papers.arxiv_2105_02523.eq_asymptotic_classification_of_powerLaw_ahead`
     (`AsymptoticODE.lean`): global classification on $\mathbb{R}$, proving
     $a = \mathrm{asymptoticMeanTrait}\;\lambda$ on all of $\mathbb{R}$ **if and only if**
     $a(-y) = a(y)$ on $(0, y_c)$.

---

## Formalization note 3: Array-Index vs. Spatial-Position Bug in `cemracs_sex.m` Loop Front Tracker

1. **Source location**:
   - `Supplementaries/cemracs_sex.m`, line 112 (inside
     `for it=1:Nt`): writes `xlimi(it+1) = I(1);`, whereas initialization on line 80 writes
     `xlimi(1) = Vx(I(1));` and `main.tex` lines 315–325
     (``) defines the numerical front position as the spatial
     mesh coordinate $x_{i^n} = i^n \Delta x$ (`Vx(I(1))`).

2. **Mathematical counterexample**:
   In MATLAB (1-based indexing), if the threshold index in `0 .. Nx - 1` is $m$, then `I(1) = m + 1`
   while the spatial grid coordinate is `Vx(I(1)) = m * dx`. These coincide if and only if
   $m \cdot \Delta x = m + 1$. On the paper's simulation mesh $\delta x = 4$ (`main.tex` lines 307,
   337, 363, 370, and 821; passed as parameter `dx` in `cemracs_sex.m` line 1 with `Vx=0:dx:xmax;`
   on line 19), $4 m = m + 1 \iff 3 m = 1$, which has **no** integer solution $m \in \mathbb{N}$:
   `xlimi(it+1)` never equals the spatial front position for any state matrix!

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2105_02523.matlabLoopFrontOutput` and
     `Papers.arxiv_2105_02523.matlabLoopFrontOutput_ne_numericalFrontPos_four`
     (`Papers/arxiv_2105_02523/Scheme.lean`): prove unconditionally that for every `Nx > 0`, `Nθ`,
     `dth`, `thresh`, and state matrix `F`, `matlabLoopFrontOutput hNx dth thresh F ≠
     numericalFrontPos hNx 4 dth thresh F`.

4. **Sharp repaired Lean theorems**:
   - `Papers.arxiv_2105_02523.matlabLoopFrontOutput_eq_numericalFrontPos_iff` (`Scheme.lean`):
     exact necessary and sufficient condition `i * dx = i + 1` for agreement at arbitrary `dx : ℝ`.
   - `Papers.arxiv_2105_02523.frontIndex`, `Papers.arxiv_2105_02523.numericalFrontPos`, and
     `Papers.arxiv_2105_02523.numericalMeanTraitAt` (`Scheme.lean`): formalize the mathematical
     front index and spatial/trait observables of `main.tex` eqs. (12)–(13) and `cemracs_sex.m` line
     80.

---

## Minor Typographical Notes (No Repair Hypotheses Required)

- **Prefactor exponent typo in prose (`main.tex` line 194)**: Line 194 writes the prefactor exponent
  as $1/3$ when quoting the main display on line 187 (``), which
  correctly has $4/3$ (consistent with line 796 and Proposition 1). `prefactorRate` and
  `frontPrefactor` (`FrontConjecture.lean`) follow the mathematical formula $4/3$.
- **Logarithmic time domain (`main.tex` line 394)**: Line 394 writes $t \ge 0$ and
  $\eta \ge e^{-s/2}$ after setting $s(t) = \log t$; for $t > 0$ and $\theta > 1$, $s = \log t$
  ranges over $\mathbb{R}$ and $\eta = t^{-1/2} \theta > e^{-s/2}$ (`IsHopfColePDESolution` in
  `SelfSimilar.lean`).
- **Ahead-of-front cubic factor $y^{4/3}$ (`main.tex` lines 668–676)**: Line 668 includes $y^{4/3}$
  inside $\gamma$, lines 672–674 write an extra $y^{4/3}$ factor alongside $\gamma$, and line 676
  reverts to the $y$-independent constant $K_{a^+}^5 / (9\lambda^4)$ (`aheadCubicCoeff` in
  `AsymptoticSolution.lean`, with the exact identity proved in `asymptoticPoly_asymptotic_mul_of_gt`).
