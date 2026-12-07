# Soliton Resolution for the Harry Dym Equation with Weighted Sobolev Initial Data (`arXiv:2103.10053v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the well-posed mathematical definitions, PDE transformations, conservation
laws, Lax pair and gauge identities, scattering unimodularity relations, stationary-phase and
conjugation properties, surviving propositions (`Proposition 4.1(1, 2, 3, 5)` and
`Proposition 6.1`), local repairs of equations (2.3), (5.10), and (6.6), and disproofs of the
discrete spectrum assumption and specific intermediate claims in **Lin Deng, Zhenyun Qin**,
*"Soliton resolution for the Harry Dym equation with weighted Sobolev initial data"*,
`arXiv:2103.10053v1` (`arXiv:2103.10053`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Because key upstream spectral and Riemann–Hilbert claims in `HDE.tex` (`Assumption 1`,
`Proposition 4.1(4, 6)`, and `Proposition 7.1`) do not hold under the paper's standing hypotheses,
this directory formalizes all sound definitions, upstream identities, and surviving properties
(`Proposition 4.1(1, 2, 3, 5)` and `Proposition 6.1` with the repaired $\Sigma_7$ jump factor
from `HDE.tex:871`), provides public `0`-`sorry` disproof theorems and joint non-vacuity witnesses
for each refuted claim under standard Lean axioms, and omits downstream asymptotic propositions
and `Theorem 1` whose proofs in `HDE.tex` depend strictly on those refuted claims (see
`## Formalization Notes`).

## Formalization Notes

**Source**: Lin Deng, Zhenyun Qin, *"Soliton resolution for the Harry Dym equation with weighted
Sobolev initial data"*, `arXiv:2103.10053v1` (`arXiv:2103.10053`, `HDE.tex`), licensed under
CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/`).

All disproof theorems, amended statements, surviving propositions, and joint non-vacuity witnesses
cited below are proved in `namespace Papers.arxiv_2103_10053` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

---

### 1. Local Repairable Discrepancies

### 1.1 Missing factor of $\lambda$ in $V_0(x, t, \lambda)$ (`HDE.tex:161`, Eq. (2.3))

- **Compiled statement (`HDE.tex:150, 161`, `arXiv:2103.10053v1`)**: Under the $\lambda = 0$ gauge
  transformation $\Phi^0 = P \varphi$ with $P^{-1} = \begin{pmatrix} 1 & 1 \\ -i\lambda & i\lambda \end{pmatrix}$,
  the temporal Lax equation $\Phi^0_t + 4 i \lambda^3 \sigma_3 \Phi^0 = V_0 \Phi^0$ is stated with
  $$V_0(x, t, \lambda) = 2\lambda^3 \left[\frac{q}{u}\sigma_2 - i\left(\frac{1}{u} + u - 2\right)\sigma_3\right]
    - 2\lambda^2 \left(\frac{1}{u}\right)_x \sigma_1
    + \left(\frac{1}{u}\right)_{xx} (\sigma_2 - i\sigma_3).$$
- **Mathematical note**: Conjugating the $-2\lambda^2 (1/u)_{xx}$ entry of $N$ in (2.2) by $P$
  introduces a factor $(2\lambda)^{-1} (-2\lambda^2) = -\lambda$, so the final term of
  $P N P^{-1} + 4 i \lambda^3 \sigma_3$ is $\lambda (1/u)_{xx} (\sigma_2 - i\sigma_3)$ (vanishing at
  $\lambda = 0$, consistent with $U_0 = O(\lambda)$).
- **Lean formalization**:
  - Literal-formula counterexample:
    `Papers.arxiv_2103_10053.refute_laxV0Literal_gauge_identity`
  - Non-vacuity witness:
    `Papers.arxiv_2103_10053.nonvacuity_laxV0Literal_hypotheses`
  - Repaired gauge identity:
    `Papers.arxiv_2103_10053.laxV0Repaired_gauge_identity`

### 1.2 Sign and exponent discrepancies in Eq. (5.10) (`HDE.tex:918`) and Eq. (6.6) (`HDE.tex:1039–1040`) for `Proposition 6.1`

- **Compiled statements (`HDE.tex:871, 918, 936, 1035–1044`, `arXiv:2103.10053v1`)**:
  In Section 5 (`HDE.tex:871`), the matrix extension $\mathcal{R}^{(2)}(\lambda)$ on $\Omega_4$
  (and its $\bar{\partial}$-derivative at `HDE.tex:936`) uses $\exp(-2 i t \theta(\lambda))$,
  matching Figure 1 (`HDE.tex:511`, where $|e^{2 i t \theta}| \to \infty$ below $(-\infty, -\lambda_0)$
  for $t \to +\infty$, so $|e^{-2 i t \theta}| \to 0$). In Eq. (5.10) (`HDE.tex:918`, copied into
  Eq. (8.1) at `HDE.tex:1333`), the $(1, 2)$ entry of $J^{(2)}$ on $\Sigma_7$ is printed as
  $-R_4(\lambda) e^{+2 i t \theta(\lambda)}$ (with $+2 i t \theta$ instead of $-2 i t \theta$).
  Additionally, in Eq. (6.6) (`HDE.tex:1039–1040`), the printed exponents write
  $(|p| - \lambda_0)$ on $\Sigma_+^{(2)}$ (which changes sign on the inner segments
  $\Sigma_2, \Sigma_3$ where $|p| < \lambda_0$) and $(|p| + \lambda_0)$ on $\Sigma_-^{(2)}$
  (which is strictly smaller than the true phase exponent on $\Sigma_7$).
- **Mathematical note**:
  - Using the consistent $\Omega_4$ exponent $\exp(-2 i t \theta(\lambda))$ (`HDE.tex:871`) on
    $\Sigma_7$ gives $\mathrm{Re}(-2 i t \theta(-\lambda_0 - s - i s)) = -16 t s^2(s + 3\lambda_0) < 0$
    for $t > 0, s > 0$, restoring full exponential decay across all eight contours
    $\Sigma_1, \dots, \Sigma_8$.
  - Across every contour $\Sigma_k$ ($k = 1, \dots, 8$) with $\lambda = p + i q$, the exact real part
    of the oscillatory phase exponent is $-16 t \, ||p| - \lambda_0| \, |q| \, (2\lambda_0 + |p|)$,
    giving the uniform bound $\|J^{(2)}_{\mathrm{rep}}(\lambda) - I\| \le M e^{-16 t \varepsilon^2 \lambda_0}$
    on $\Sigma_{\pm}^{(2)} \setminus U_{\pm\lambda_0}$.
- **Lean formalization**:
  - Literal vs. repaired definitions: `Papers.arxiv_2103_10053.jumpJ2Sigma7`,
    `Papers.arxiv_2103_10053.jumpJ2Sigma7Repaired`, `Papers.arxiv_2103_10053.jumpJ2Repaired`
  - Exact phase identities & surviving `Proposition 6.1` decay bounds:
    `Papers.arxiv_2103_10053.prop6_1_outer_abs_re_sub`,
    `Papers.arxiv_2103_10053.prop6_1_exponent_on_sigmaContour`,
    `Papers.arxiv_2103_10053.prop6_1_pointwise_decay`,
    `Papers.arxiv_2103_10053.prop6_1_sigma7_exp_decay`,
    `Papers.arxiv_2103_10053.prop6_1_uniform_exp_decay`
  - Sign-discrepancy diagnostic & exponent comparison:
    `Papers.arxiv_2103_10053.jumpJ2Sigma7_literal_unbounded`,
    `Papers.arxiv_2103_10053.prop6_1_exponent_note_sigma7`
  - Joint non-vacuity witness: `Papers.arxiv_2103_10053.nonvacuity_prop6_1_repaired`

### 1.3 Domain precision on surviving items of `Proposition 4.1` (`HDE.tex:562–585`)

- **Item 1 (`HDE.tex:565`)**: The printed subscript $\Delta_{z_0}^-$ stands for
  $\Delta_{\lambda_0}^- = \{z \in \text{poles} : \|z\| < \lambda_0\}$. Formalized in
  `prop4_1_item1_differentiableOn`, `prop4_1_item1_meromorphicOn`, `prop4_1_item1_simplePole`, and
  `prop4_1_item1_simpleZero`.
- **Item 2 (`HDE.tex:566`)**: Unit-conjugate symmetry $T(\lambda)\overline{T(\bar{\lambda})} = 1$
  holds on $\mathbb{C} \setminus (I_- \cup \Delta_{\lambda_0}^- \cup \overline{\Delta_{\lambda_0}^-})$ (`prop4_1_item2_unit_conj_symm`),
  explicitly including the full outer real axis $I_+ = (-\infty, -\lambda_0) \cup (\lambda_0, +\infty)$
  (`prop4_1_item2_unit_conj_symm_Iplus`) while excluding the finite pole/zero set
  $\Delta_{\lambda_0}^- \cup \overline{\Delta_{\lambda_0}^-}$ where $T(\lambda)$ or $T(\bar{\lambda})$ has poles/zeros.
- **Item 3 (`HDE.tex:567–573`)**: The printed `r(z)` in (4.7) stands for `r(\lambda)`. Continuity
  across $I_+$ is proved in `prop4_1_item3_jump_Iplus`, and the Plemelj jump
  $T_+(\lambda) = T_-(\lambda)(1 - |r(\lambda)|^2)$ is proved on the interior
  $I_-^\circ = (-\lambda_0, \lambda_0)$ (`prop4_1_item3_jump_Iminus`) directly under the standing
  hypotheses $r \in H^{1,1}(\mathbb{R})$ and continuity on $[-\lambda_0, \lambda_0]$ (via the
  1D Sobolev embedding $H^{1,1}(\mathbb{R}) \cap C^0 \hookrightarrow C^{0, 1/2}$ in
  `SobolevHolder.lean`), excluding the endpoints $\pm\lambda_0$ where
  $(\lambda \mp \lambda_0)^{\pm i\nu}$ oscillates whenever $\nu > 0$ (as shown in
  `refute_prop4_1_item6_ray_asymptotic`).
- **Item 5 (`HDE.tex:582–585`)**: The large-$\lambda$ expansion (4.10)
  $T(\lambda) = 1 + \frac{i}{\lambda}\left[2\sum_{z \in \Delta_{\lambda_0}^-} \mathrm{Im}(z) -
  \int_{-\lambda_0}^{\lambda_0} \eta(s)\,ds - 2\nu\lambda_0\right] + \mathcal{O}(\lambda^{-2})$ is
  proved unconditionally along `cocompact ℂ` (without requiring $|\arg\lambda| \le c < \pi$) in
  `prop4_1_item5_asymptotic`.

---

### 2. Statements with Counterexamples Under the Stated Hypotheses

### 2.1 `Assumption 1` (`HDE.tex:311–317`, `arXiv:2103.10053v1`)

- **Compiled statement (`HDE.tex:311–317`)**: Assumes that initial data $q_0 \in H^{1,1}(\mathbb{R})$
  satisfying the Section 1 conditions ($q_0 \ge -1$, moment conditions (1.5)) generate scattering
  data such that (i) $a(\lambda)$ has $N$ simple zeros
  $\Lambda = \{\lambda_n \in \mathbb{C}_+ : a(\lambda_n) = 0\}_{n=1}^N$ and (ii) both $a(\lambda)$
  and $r(\lambda)$ belong to $H^{1,1}(\mathbb{R})$.
- **Mathematical note**:
  1. **Absence of $\mathbb{C}_+$ bound states and Jost zeros**: The spatial Lax equation (2.1)
     (`HDE.tex:119`) is the Wadati–Konno–Ichikawa / Sturm–Liouville spectral problem
     $\psi''(x) = -\lambda^2 (1 + q_0(x)) \psi(x)$. Under the standing condition $q_0(x) \ge -1$
     (`HDE.tex:86`), multiplying by $\overline{\psi(x)}$ and integrating by parts over $\mathbb{R}$
     gives
     $$\int_{-\infty}^{+\infty} \|\psi'(x)\|^2\,dx
       = \lambda^2 \int_{-\infty}^{+\infty} (1 + q_0(x)) \|\psi(x)\|^2\,dx.$$
     For any non-identically-zero $C^2 \cap H^1(\mathbb{R})$ bound state vanishing at $\pm\infty$,
     the left-hand side is strictly positive and $1 + q_0(x) \ge 0$, which forces
     $\lambda^2 \in (0, +\infty)$ and hence $\mathrm{Im}\lambda = 0$, $\lambda \ne 0$. Thus
     no $\lambda \in \mathbb{C}_+$ (including purely imaginary $\lambda = i\kappa$, $\kappa > 0$,
     where $-\lambda^2 = +\kappa^2 > 0$) can be a bound-state eigenvalue or a zero of the Jost
     Wronskian $a(\lambda) = \det(\Psi_-^{(1)}, \Psi_+^{(2)})$ (consistent with `xiao2019`, cited on
     `HDE.tex:310`, where $a(\lambda) \ne 0$ on $\overline{\mathbb{C}}_+$). Furthermore, the
     explicit cusp-soliton profile $\tanh^{-4}(\xi) - 1$ cited in (7.12) (`HDE.tex:1203`) has a
     fourth-order pole at $\xi = 0$ and does not belong to $L^1_{\mathrm{loc}}(\mathbb{R})$ or
     $H^{1,1}(\mathbb{R})$.
  2. **Non-membership of $a$ in $H^{1,1}(\mathbb{R})$**: From (2.14) and (2.16) (`HDE.tex:283,
     294–299`), $\det s(\lambda) = |a(\lambda)|^2 - |b(\lambda)|^2 = 1$ for all $\lambda \in
     \mathbb{R}$, hence $\|a(\lambda)\| \ge 1$ for all $\lambda \in \mathbb{R}$ (matching
     $a(\lambda) = 1 + O(1/\lambda)$ on `HDE.tex:305`). Since $H^{1,1}(\mathbb{R}) \subseteq
     L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, $a$ cannot belong to $H^{1,1}(\mathbb{R})$ for any
     $N \ge 0$.
- **Lean formalization**:
  - Counterexample theorems: `Papers.arxiv_2103_10053.refute_assumption1_scattering`,
    `Papers.arxiv_2103_10053.refute_wki_upperHalfPlane_boundState`,
    `Papers.arxiv_2103_10053.refute_jost_wronskian_zero_upperHalfPlane`,
    `Papers.arxiv_2103_10053.not_memWeightedH11_of_det_scatteringMatrix_eq_one`, and
    `Papers.arxiv_2103_10053.not_memWeightedH11_cuspSolitonProfile`
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2103_10053.nonvacuity_standing_initial_conditions`

### 2.2 `Proposition 4.1(4, 6)` (`HDE.tex:562–600`, `arXiv:2103.10053v1`)

- **Compiled statement (`HDE.tex:562–600`)**: Asserts six properties of the conjugation function
  $T(\lambda, \lambda_0) = \prod_{n \in \Delta_{\lambda_0}^-} \frac{\lambda - \bar{\lambda}_n}{\lambda - \lambda_n} \delta(\lambda)$,
  including (item 4, `HDE.tex:574–581`) the expansion $T(\lambda) = T(0)(1 + \lambda T_1) + O(\lambda^2)$
  with $T_1 = 2 \sum_{n \in \Delta_{\lambda_0}^-} \frac{\mathrm{Im}\lambda_n}{\lambda_n} -
  \int_{-\lambda_0}^{\lambda_0} \frac{\eta(s)}{s^2}\,ds$, and (item 6, `HDE.tex:586–599`) the ray
  estimate $|T(\lambda, \lambda_0) - T_0(\pm\lambda_0)(\lambda \mp \lambda_0)^{i\eta(\pm\lambda_0)}|
  \le C |\lambda \mp \lambda_0|^{1/2}$ as $\lambda \to \pm\lambda_0$.
- **Mathematical note**:
  1. Items 1, 2, 3, and 5 of `Proposition 4.1` hold and are formalized in `ConjugationDefs.lean`,
     `ConjugationProp4Analytic.lean`, `ConjugationProp4Jump.lean`, and `ConjugationProp4Asymp.lean`
     (re-exported and jointly witnessed on `poles = {I / 2}` in `ConjugationProp4.lean` via
     `nonvacuity_prop4_1_positive_items`).
  2. By (4.6) (`HDE.tex:560`) and $r(0) = 0$ (`HDE.tex:306`), $\eta(0) = -\nu < 0$ whenever
     $\nu > 0$, so $\eta(s) / s^2 \sim -\nu / s^2$ in item 4 (4.9) is not Lebesgue integrable on
     $[-\lambda_0, \lambda_0]$.
  3. By (4.6), $\eta(\pm\lambda_0) = -\frac{1}{2\pi}\log(1) = 0$, so
     $(\lambda - \lambda_0)^{i\eta(\lambda_0)} = 1$ in item 6 (4.11), whereas
     $\delta(\lambda_0 + \rho)$ ($\rho > 0$) contains the oscillatory factor
     $(\rho / (2\lambda_0 + \rho))^{i\nu}$ ($\nu > 0$), which takes both $+1$ and $-1$ along
     sequences $\rho_k \to 0^+$ while the remaining factors of $T(\lambda_0 + \rho, \lambda_0)$
     converge to a unit-modulus limit. Hence no constant $T_0$ and $C$ can satisfy (4.11), even
     when $\Lambda = \emptyset$.
- **Lean formalization**:
  - Sound items (1, 2, 3, 5) proved: `Papers.arxiv_2103_10053.prop4_1_item1_differentiableOn`,
    `Papers.arxiv_2103_10053.prop4_1_item1_meromorphicOn`,
    `Papers.arxiv_2103_10053.prop4_1_item1_simplePole`,
    `Papers.arxiv_2103_10053.prop4_1_item1_simpleZero`,
    `Papers.arxiv_2103_10053.prop4_1_item2_unit_conj_symm`,
    `Papers.arxiv_2103_10053.prop4_1_item2_unit_conj_symm_Iplus`,
    `Papers.arxiv_2103_10053.prop4_1_item3_jump_Iplus`,
    `Papers.arxiv_2103_10053.prop4_1_item3_jump_Iminus`,
    `Papers.arxiv_2103_10053.prop4_1_item5_asymptotic`, and
    `Papers.arxiv_2103_10053.nonvacuity_prop4_1_positive_items`
  - Counterexample theorems (items 4 and 6):
    `Papers.arxiv_2103_10053.refute_prop4_1_item4_integrability` and
    `Papers.arxiv_2103_10053.refute_prop4_1_item6_ray_asymptotic`
  - Standing Section 4 non-vacuity witness: `Papers.arxiv_2103_10053.nonvacuity_prop4_1_hypotheses`

### 2.3 `Proposition 7.1` (`HDE.tex:1117–1119`, `arXiv:2103.10053v1`)

- **Compiled statement (`HDE.tex:1117–1119`)**: States that the reflectionless discrete-data
  problem `RHP 8` (`HDE.tex:1101–1116`) admits a unique solution for discrete data
  $\sigma_d = \{(\lambda_n, c_n)\}_{n=1}^N$.
- **Mathematical note**: In `RHP 8`, $-\sigma_2 \overline{K_n}\sigma_2 =
  \begin{pmatrix} 0 & \overline{\kappa_n} \\ 0 & 0 \end{pmatrix}$ has a positive entry
  $+\overline{\kappa_n}$. For $N = 1$ with $\lambda_1 \in \mathbb{C}_+$ and
  $\|\kappa_1\| = 2 \mathrm{Im}\lambda_1 > 0$, Liouville's theorem forces any solution of
  `RHP 8` to take the rational form $I + (\lambda - \lambda_1)^{-1} R_+ +
  (\lambda - \bar{\lambda}_1)^{-1} R_-$, whose residue equations reduce to
  $\left(1 - \frac{\|\kappa_1\|^2}{4(\mathrm{Im}\lambda_1)^2}\right) (R_-)_{12} =
  \overline{\kappa_1}$, yielding $0 = \overline{\kappa_1} \ne 0$.
- **Lean formalization**:
  - Disproof theorem: `Papers.arxiv_2103_10053.refute_prop7_1_rhp8_existence`
  - Uniqueness away from the critical locus: `Papers.arxiv_2103_10053.rhp8_singlePole_unique`
  - Non-vacuity witness: `Papers.arxiv_2103_10053.nonvacuity_prop7_1_hypotheses`

---

### 3. Downstream Results Omitted Due to Dependence on Refuted Claims

The following downstream claims in `HDE.tex` rely directly on the refuted statements above and are
therefore omitted rather than wrapped in vacuous or false-premise conditionals:

- `Proposition 5.1` (`HDE.tex:805–859`): the boundary conditions (unnumbered display at
  `HDE.tex:808`) invoke $T_0(\pm\lambda_0)$,
  $(\lambda \mp \lambda_0)^{\pm 2 i \eta(\pm\lambda_0)} = 1$ from refuted `Proposition 4.1(6)`, and
  the discrete-spectrum cutoff $X_\Lambda$ from refuted `Assumption 1` to assert
  $|\bar{\partial} R_j(\lambda)| \lesssim |\lambda \mp \lambda_0|^{-1/2}$.
- `Proposition 7.2` (`HDE.tex:1183–1197`), `Proposition 7.3` (`HDE.tex:1273–1279`), and
  `Proposition 7.4` (`HDE.tex:1285–1303`): outer-model soliton existence and cone localization
  depending on refuted `Assumption 1`, `Proposition 4.1(6)`, and `Proposition 7.1`.
- `Proposition 10.1` (`HDE.tex:1611–1616`) and `Proposition 10.2`
  (`HDE.tex:1655–1663`): pure $\bar{\partial}$-operator norm bounds depending directly on
  `Proposition 5.1` (and thus on refuted `Proposition 4.1(6)` and `Assumption 1`).
- `Theorem 1` (`HDE.tex:1694–1726`): main soliton-resolution asymptotic formula (Eq. (11.5))
  explicitly assuming refuted `Assumption 1` and combining refuted `Proposition 4.1(4, 6)`
  ($T_1$, $T_0$), `Proposition 5.1`, `Propositions 7.1–7.4`, and `Propositions 10.1–10.2`.

## Source & Attribution

- **Title**: *Soliton resolution for the Harry Dym equation with weighted Sobolev initial data*
- **Author(s)**: Lin Deng, Zhenyun Qin
- **Copyright**: Copyright © 2021 Lin Deng, Zhenyun Qin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10053 (`arXiv:2103.10053v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Positive Definitions and Sound Results Formalized

| Module | Mathematical content (`HDE.tex`, `arXiv:2103.10053v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_10053/Defs.lean` | Weighted Sobolev space $H^{1,1}(\mathbb{R})$ (1.3), $\mathbb{R}$-submodule structure, continuous embedding $H^{1,1}(\mathbb{R}) \subseteq L^1(\mathbb{R})$, lower-bound non-membership criterion, Harry Dym PDE (1.1) and $u = \sqrt{1+q}$ transformed PDE (1.4) with equivalence, conservation law (`HDE.tex:245, 338`), space-time cone (0.1)/(7.10), and smooth compactly supported non-vacuous initial potential satisfying (1.2)–(1.5) | `MemWeightedH11`, `weightedH11Submodule`, `integrable_of_memWeightedH11`, `not_memWeightedH11_of_const_le_norm`, `harryDymResidual`, `transformedHarryDymResidual_transformedAmplitude`, `transformedHarryDymResidual_eq_conservation`, `spaceTimeCone`, `nonvacuity_standing_initial_conditions` |
| `Papers/arxiv_2103_10053/PhaseTheta.lean` | Stationary phase $\lambda_0 = \sqrt{-y/(12t)}$, reduced cubic phase $\theta(\lambda) = 4\lambda^3 - 12\lambda\lambda_0^2$ (4.1)–(4.2), and exact signature identity (4.3) | `stationaryPhasePoint`, `phaseTheta`, `phaseTheta_eq_coord`, `re_two_I_mul_phaseTheta` |
| `Papers/arxiv_2103_10053/LaxSpectral.lean` | Pauli matrices $\sigma_1, \sigma_2, \sigma_3$, scalar and $2\times 2$ matrix Lax pairs (2.1)–(2.2), tracelessness, exact zero-curvature compatibility, $\lambda = 0$ gauge transformation (2.3) (with literal counterexample and repaired $V_0$), $\lambda = \infty$ gauge transformation (2.6)–(2.7), $\sigma_1$-symmetry of $U$, scattering unimodularity $|a|^2 - |b|^2 = 1$ and $\|r\| < 1$, gauge bridge $G = P D P^{-1}$ (2.19), RHP reconstruction (3.9)/(3.17), jump matrix factorizations (`HDE.tex:611–632`), WKI Sturm–Liouville spectral positivity (`HDE.tex:119`), and non-$H^{1,1}$ singularity of the cusp-soliton profile (7.12) | `sigma1`, `sigma2`, `sigma3`, `laxM`, `laxN`, `zeroCurvature_laxM_laxN_eq_zero_iff`, `laxU0_gauge_identity`, `laxV0Repaired_gauge_identity`, `refute_laxV0Literal_gauge_identity`, `nonvacuity_laxV0Literal_hypotheses`, `laxU_gauge_identity`, `laxV_gauge_identity`, `norm_one_le_and_reflection_lt_one_of_det_eq_one`, `gaugeG_eq_mul`, `reconstructPotential_gaugeG`, `jumpHat_factor_outer`, `jumpHat_factor_inner`, `wki_boundState_eigenvalue_real_nonzero`, `not_memWeightedH11_cuspSolitonProfile` |
| `Papers/arxiv_2103_10053/SobolevHolder.lean` | 1D Sobolev–Hölder embedding $H^{1,1}(\mathbb{R}) \cap C^0 \hookrightarrow C^{0, 1/2}$ on compact intervals and inverse-square-root integrability | `norm_sub_le_of_memWeightedH11_continuousOn`, `reflection_halfHolder_of_memWeightedH11`, `abs_rpow_neg_half_intervalIntegrable` |
| `Papers/arxiv_2103_10053/ConjugationDefs.lean` | Conjugation quantities $\nu, \eta, \delta, T(\lambda, \lambda_0)$ (4.4)–(4.6), unit-conjugate symmetry $T(\lambda)\overline{T(\bar{\lambda})} = 1$ on $\mathbb{C} \setminus I_-$ (`Proposition 4.1(2)`), standing admissibility predicate `IsAdmissibleReflection`, and witness `reflectionExample` | `nuParam`, `etaFunc`, `deltaConjugation`, `blaschkeFactor`, `conjugationT`, `prop4_1_item2_unit_conj_symm`, `IsAdmissibleReflection`, `reflectionExample`, `nonvacuity_prop4_1_hypotheses` |
| `Papers/arxiv_2103_10053/CauchyKernel.lean` | Explicit complex-logarithm evaluation of the Cauchy-kernel integral $\int_{-\lambda_0}^{\lambda_0} (s - z)^{-1}\,ds$ off the real axis | `cauchyKernel_intervalIntegral` |
| `Papers/arxiv_2103_10053/ConjugationProp4Analytic.lean` | Surviving positive parts of `Proposition 4.1(1, 2, 3)` off $I_-$: outer real-axis symmetry on $I_+$, analyticity away from $I_- \cup \Delta_{\lambda_0}^-$, meromorphicity on $\mathbb{C} \setminus I_-$, simple poles/zeros at $\lambda_n, \bar{\lambda}_n$, and continuity across $I_+$ | `prop4_1_item2_unit_conj_symm_Iplus`, `deltaConjugation_ne_zero`, `deltaConjugation_differentiableOn`, `prop4_1_item1_differentiableOn`, `prop4_1_item1_meromorphicOn`, `prop4_1_item1_simplePole`, `prop4_1_item1_simpleZero`, `prop4_1_item3_jump_Iplus` |
| `Papers/arxiv_2103_10053/ConjugationProp4Jump.lean` | Plemelj boundary jump $T_+(\lambda) = T_-(\lambda)(1 - |r(\lambda)|^2)$ on $I_-^\circ = (-\lambda_0, \lambda_0)$ under $r \in H^{1,1}(\mathbb{R}) \cap C^0$ (`Proposition 4.1(3)`) | `prop4_1_item3_jump_Iminus` |
| `Papers/arxiv_2103_10053/ConjugationProp4Asymp.lean` | Large-$\lambda$ asymptotic expansion (4.10) of `Proposition 4.1(5)` | `conjugationAsymptoticCoeff`, `prop4_1_item5_asymptotic` |
| `Papers/arxiv_2103_10053/ConjugationProp4.lean` | Re-exports `Proposition 4.1(1, 2, 3, 5)` and provides the joint non-vacuity witness on non-empty `poles = {I / 2}` | `nonvacuity_prop4_1_positive_items` |
| `Papers/arxiv_2103_10053/DbarContours.lean` | Steepest-descent contours $\Sigma_1, \dots, \Sigma_8$ (5.1) with Cartesian characterizations, literal and repaired jump matrices $J^{(2)}$ (`HDE.tex:871, 895–921`), and exact phase real-part identities along $\Sigma_7$ | `sigmaContour`, `sigma7Point`, `mem_sigmaContour_iff`, `sigma7Point_mem_sigmaContour`, `jumpJ2Sigma7`, `jumpJ2Sigma7Repaired`, `jumpJ2Repaired`, `re_two_I_mul_t_phaseTheta_sigma7`, `re_neg_two_I_mul_t_phaseTheta_sigma7` |
| `Papers/arxiv_2103_10053/DbarDecomposition.lean` | Surviving pointwise and uniform exponential-decay estimates of `Proposition 6.1` (`HDE.tex:1035–1044`) across $\Sigma_1, \dots, \Sigma_8$ using the consistent $\Omega_4$ exponent $\exp(-2 i t \theta)$ from `HDE.tex:871`, plus literal Eq. (5.10) discrepancy diagnostic and Eq. (6.6) exponent comparison | `prop6_1_outer_abs_re_sub`, `prop6_1_exponent_on_sigmaContour`, `prop6_1_pointwise_decay`, `prop6_1_sigma7_exp_decay`, `prop6_1_uniform_exp_decay`, `jumpJ2Sigma7_literal_unbounded`, `prop6_1_exponent_note_sigma7` |
| `Papers/arxiv_2103_10053/DbarWitness.lean` | Joint non-vacuity witness for `Proposition 6.1` (`reflectionExample`, $\lambda_0 = 1$, $t = 1$, $\varepsilon = 1/2$, $M = 1$) satisfying all decay hypotheses and contour non-emptiness | `nonvacuity_prop6_1_repaired` |
| `Papers/arxiv_2103_10053/OuterModelRHP.lean` | Trace-formula Blaschke subproduct splitting (7.3), discrete residue matrices $K_n$ and $-\sigma_2 \overline{K_n}\sigma_2$ in `RHP 8`, and Liouville uniqueness away from the critical locus $\|\kappa_1\| = 2\mathrm{Im}\lambda_1$ | `traceBlaschkeSubproduct`, `traceBlaschkeSubproduct_mul_sdiff`, `residueMatrixK`, `conjResidueMatrixK_eq_of`, `IsSinglePoleRHP8Solution`, `rhp8_singlePole_unique` |
