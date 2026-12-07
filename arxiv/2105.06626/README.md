# Near- and Far-Field Expansions for Stationary Solutions of Poisson--Nernst--Planck Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Root module**: `Papers/arxiv_2105_06626.lean` (`Papers.arxiv_2105_06626`, namespace `Papers.arxiv_2105_06626`)
- **Axiom profile**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`s, and zero open-conjecture or conditional hypotheses.

## Formalization Notes

Source inspected: `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex` (`arXiv:2105.06626`, Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia Lin, *Math. Meth. Appl. Sci.* **44** (2021), 1–24, DOI `10.1002/mma.7453`). Every counterexample below is proved in Lean on the canonical smooth solution `Papers.arxiv_2105_06626.singleIonSol` satisfying all standing assumptions of the paper (`λ > 0`, `p > 0`, `α > 0`).

---

### 1. Vanishing multiplicative prefactor at `(p, α) = (4, 2)` in Theorem 2.2(b1), Eq. `(2.06)`

- **Source location (`arXiv:2105.06626`)**: Section 2, Theorem 2.2(b1), Eq. `(2.06)` (`Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`, lines 411–415) and Section 3.1, Case 2 (lines 646–650).
- **Note**: For $\alpha = 2$ and $p > 0$, Eq. `(2.06)` writes the third-order term in multiplicative form:
  $$u_\lambda(r_{p,2}^\lambda) = 2\log\frac{1}{\lambda} + 2\log\pi + \frac{p - 4}{\lambda}(1 + o_\lambda).$$
  At $p = 4$, the factor $(p - 4)/\lambda$ is identically zero, so the literal formula forces $u_\lambda(1 - 4/\lambda^2) = 2\log(1/\lambda) + 2\log\pi$ eventually; however, the next term in the expansion is $-\pi^2 / \lambda^2 \neq 0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2105_06626/NearFieldOrders.lean`):
  - Counterexample at $(p, \alpha) = (4, 2)$ on `singleIonSol`: `Papers.arxiv_2105_06626.eq_2_06_counterexample_at_four`.
  - Sharp $\lambda^2$-scaled limit $\lambda^2 \bigl(u_\lambda(1 - 4/\lambda^2) - (2\log(1/\lambda) + 2\log\pi)\bigr) \to -\pi^2$: `Papers.arxiv_2105_06626.theorem_2_2_b1_two_eq_four`.
  - Additive expansion valid for all $p > 0$: `Papers.arxiv_2105_06626.theorem_2_2_b1_two_additive`.
  - Multiplicative expansion for $p > 0$ with $p \neq 4$: `Papers.arxiv_2105_06626.theorem_2_2_b1_two`.

---

### 2. Additive versus multiplicative remainder for `1/2 ≤ α < 1` in Theorem 2.2(d2), Eq. `(2.11)`

- **Source location (`arXiv:2105.06626`)**: Section 2, Theorem 2.2(d2), Eq. `(2.11)` (lines 447–450) and Section 3.1, Case 4, Eq. `(3.24)` and line 716 (lines 708–717).
- **Note**: For $0 < \alpha < 1$ and $p > 0$, Eq. `(2.11)` writes the near-field derivative expansion with an additive $o_\lambda$ remainder:
  $$u_\lambda'(r_{p,\alpha}^\lambda) = -\frac{2}{p}\lambda^\alpha + o_\lambda.$$
  In `(3.24)`, expanding $\cot\bigl(\frac{p\pi}{2\lambda^\alpha} + \frac{\pi}{\lambda}(1 + o_\lambda)\bigr)$ produces a subleading correction of order $\lambda^{2\alpha - 1}$:
  $$u_\lambda'(r_{p,\alpha}^\lambda) + \frac{2}{p}\lambda^\alpha = \frac{4}{p^2}\lambda^{2\alpha - 1}(1 + o_\lambda).$$
  The additive remainder tends to $0$ only when $0 < \alpha < 1/2$; at $\alpha = 1/2$ it converges to $4/p^2 > 0$, and for $1/2 < \alpha < 1$ it diverges to $+\infty$. Writing the expansion multiplicatively as $-\frac{2}{p}\lambda^\alpha(1 + o_\lambda)$ holds uniformly across all $0 < \alpha < 1$.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2105_06626/NearField.lean`):
  - Counterexamples on `singleIonSol` for $\alpha = 1/2$ and $1/2 < \alpha < 1$: `Papers.arxiv_2105_06626.eq_2_11_counterexample_half` and `Papers.arxiv_2105_06626.eq_2_11_counterexample_gt_half`.
  - Multiplicative expansion valid for all $0 < \alpha < 1$, $p > 0$: `Papers.arxiv_2105_06626.theorem_2_2_d2_rel`.
  - Exact three-regime additive remainder limits across $\alpha = 1/2$: `Papers.arxiv_2105_06626.theorem_2_2_d2_lt_half`, `Papers.arxiv_2105_06626.theorem_2_2_d2_eq_half`, and `Papers.arxiv_2105_06626.theorem_2_2_d2_gt_half`.

---

### 3. Vanishing $\lambda^{-1}$ coefficient at $\alpha = 1/3$, $p = (48/\pi^2)^{1/3}$ in Section 3.1, Case 4

- **Source location (`arXiv:2105.06626`)**: Section 3.1, Case 4, displayed three-branch logarithmic formula (line 697).
- **Note**: In the intermediate proof step for $\alpha = 1/3$, the inner expansion inside $2\log(\cdots)$ is written multiplicatively for all $p > 0$ as
  $$u_\lambda(r_{p,1/3}^\lambda) = 2\log\left(\frac{p\pi}{2\lambda^{1/3}} + \frac{48\pi - p^3\pi^3}{48\lambda}(1 + o_\lambda)\right).$$
  When $48\pi - p^3\pi^3 = 0$, i.e., $p = (48/\pi^2)^{1/3} > 0$, the $\lambda^{-1}$ coefficient vanishes while
  $$\sin\psi_\lambda - \frac{p\pi}{2\lambda^{1/3}} = -\frac{p\pi}{\lambda^{4/3}}(1 + o_\lambda) \neq 0,$$
  so the literal $\lambda^{-1}$ multiplicative remainder forces $u_\lambda(r_{p,1/3}^\lambda) = 2\log\bigl(\frac{p\pi}{2\lambda^{1/3}}\bigr)$ eventually, which fails at order $\lambda^{-4/3}$. (Theorem 2.2(d1) itself, Eq. `(2.10)`, is unaffected because it extracts only the two leading outer terms.)
- **Lean counterexample & amended statements** (`Papers/arxiv_2105_06626/NearField.lean`):
  - Counterexample at $p = (48/\pi^2)^{1/3} > 0$, $\alpha = 1/3$ on `singleIonSol`: `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_counterexample`.
  - Sharp $\lambda^{4/3}$-scaled exponential limit and multiplicative inner expansion at $48\pi - p^3\pi^3 = 0$: `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_critical_limit` and `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_critical`.
  - Unconditional additive inner expansion valid for all $p > 0$: `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third_additive`.
  - Multiplicative $\lambda^{-1}$ inner expansion for $p > 0$ with $48\pi - p^3\pi^3 \neq 0$: `Papers.arxiv_2105_06626.theorem_2_2_d1_inner_eq_third` (alongside `Papers.arxiv_2105_06626.theorem_2_2_d1` for `(2.10)`).

---

### 4. Omitted factor of `r` in the `O(λ⁻¹)` far-field density coefficient, Corollary 2.3(a), Eq. `(2.12)`

- **Source location (`arXiv:2105.06626`)**: Section 2, Corollary 2.3(a), Eq. `(2.12)` (lines 471–473) and Section 3.2 (lines 727–729).
- **Note**: Eq. `(2.12)` states that on any compact subset $K \subseteq [0, 1)$,
  $$\rho_\lambda(r) = \frac{\pi^2}{2}\sec^2\left(\frac{\pi}{2}r\right) - \frac{1}{\lambda}\left[2\pi^2\sec^2\left(\frac{\pi}{2}r\right) + \pi^3\sec^2\left(\frac{\pi}{2}r\right)\tan\left(\frac{\pi}{2}r\right)\right](1 + o_\lambda).$$
  Because $\sec^2\bigl(\frac{\pi r}{2} - \frac{\pi r}{\lambda} + O(\lambda^{-2})\bigr) = \sec^2(\frac{\pi}{2}r) - \frac{2\pi r}{\lambda}\sec^2(\frac{\pi}{2}r)\tan(\frac{\pi}{2}r) + O(\lambda^{-2})$, multiplying by $J_\lambda = \frac{\pi^2}{2} - \frac{2\pi^2}{\lambda} + O(\lambda^{-2})$ retains a factor of $r$ on the $\pi^3$ term:
  $$2\pi^2\sec^2\left(\frac{\pi}{2}r\right) + \pi^3 r \sec^2\left(\frac{\pi}{2}r\right)\tan\left(\frac{\pi}{2}r\right).$$
  At $r = 1/2$, $\lambda\bigl(\rho_\lambda(1/2) - \frac{\pi^2}{2}\sec^2(\frac{\pi}{4})\bigr) \to -(4\pi^2 + \pi^3)$, whereas the printed coefficient without $r$ gives $-(4\pi^2 + 2\pi^3)$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2105_06626/Concentration.lean`):
  - Counterexample at $r = 1/2$ on `singleIonSol`: `Papers.arxiv_2105_06626.eq_2_12_counterexample`.
  - Repaired coefficient and uniform compact-set expansion: `Papers.arxiv_2105_06626.densityFarFieldFirstCoeff`, `Papers.arxiv_2105_06626.densityFarField_uniform_isBigO`, `Papers.arxiv_2105_06626.corollary_2_3_a`, and `Papers.arxiv_2105_06626.tendsto_density_firstOrder`.

---

### 5. Vanishing multiplicative prefactor at `(α, p) = (3, 4π²)` in Theorem 5.1(a)

- **Source location (`arXiv:2105.06626`)**: Section 5, Theorem 5.1(a) (lines 1050–1054).
- **Note**: For $\alpha > 1$ and $p > 0$, Theorem 5.1(a) states
  $$\mathscr{C}^+\bigl(u_\lambda; [r_{p,\alpha}^\lambda, 1]\bigr) = \frac{1}{2} + \left(-\frac{p}{8\lambda^{\alpha - 1}}\chi_1(\alpha) + \frac{\pi^2}{2\lambda^2}\chi_2(\alpha)\right)(1 + o_\lambda),$$
  noting that $\chi_1(3) = \chi_2(3) = 1$. When $\alpha = 3$ and $p = 4\pi^2$, the bracketed $\lambda^{-2}$ prefactor vanishes identically ($-\frac{4\pi^2}{8\lambda^2} + \frac{\pi^2}{2\lambda^2} = 0$), whereas $\mathscr{C}^+(u_\lambda; [1 - 4\pi^2/\lambda^3, 1]) - \frac{1}{2} = -\frac{2\pi^2}{\lambda^3}(1 + o_\lambda) \neq 0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2105_06626/CapacitanceIdentities.lean`):
  - Counterexample at $(\alpha, p) = (3, 4\pi^2)$ on `singleIonSol`: `Papers.arxiv_2105_06626.theorem_5_1_a_counterexample_critical`.
  - Sharp $\lambda^3$-scaled limit $\lambda^3\bigl(\mathscr{C}^+(u_\lambda; [r_{4\pi^2, 3}^\lambda, 1]) - 1/2\bigr) \to -2\pi^2$: `Papers.arxiv_2105_06626.theorem_5_1_a_eq_three_critical`.
  - Additive expansion valid for all $\alpha > 1$ and $p > 0$: `Papers.arxiv_2105_06626.theorem_5_1_a_additive` (with regime limits `theorem_5_1_a_lt_three`, `theorem_5_1_a_eq_three`, `theorem_5_1_a_gt_three`).
  - Multiplicative expansion for $\alpha \neq 3 \lor p \neq 4\pi^2$: `Papers.arxiv_2105_06626.theorem_5_1_a`.

---

### 6. Monotonicity direction and `p → ∞` limit of `g(p)` after Eq. `(5.05)`

- **Source location (`arXiv:2105.06626`)**: Section 5, discussion immediately following Eq. `(5.05)` (line 1082).
- **Note**: For the critical-regime capacitance limit
  $$g(p) \coloneqq \frac{p}{2(p + 2)\log\left(1 + \frac{p}{2}\right)}, \qquad p > 0,$$
  line 1082 writes that $g(p)$ is strictly increasing in $p > 0$ with $\lim_{p \to \infty} g(p) = 1/2$. Because $g'(p) = \frac{4\log(1 + p/2) - 2p}{[2(p+2)\log(1 + p/2)]^2} < 0$ for all $p > 0$ (since $\log(1 + t) < t$ for $t = p/2 > 0$), $g$ is strictly decreasing on $(0, \infty)$, with $\lim_{p \to 0^+} g(p) = 1/2$ (matching thinner layers as $p \to 0^+$) and $\lim_{p \to \infty} g(p) = 0$.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2105_06626/Capacitance.lean`):
  - Refutations of strict increase and of $\lim_{p \to \infty} g(p) = 1/2$: `Papers.arxiv_2105_06626.capacitanceCritLimit_not_strictMonoOn` and `Papers.arxiv_2105_06626.capacitanceCritLimit_not_tendsto_half`.
  - Repaired strict decrease and endpoint limits: `Papers.arxiv_2105_06626.capacitanceCritLimit_strictAntiOn`, `Papers.arxiv_2105_06626.tendsto_capacitanceCritLimit_zero_right`, and `Papers.arxiv_2105_06626.tendsto_capacitanceCritLimit_atTop`.

---

### Minor Typographical Notes (Handled Directly in Proofs)

- In Section 1.2, item **(2)** (lines 318–319), the introductory sketch of the interior gradient bound omits the factor of $2$ that is included in the detailed derivation at Eq. `(4.21)` (lines 968–970); `Papers.arxiv_2105_06626.solDiff_derivWithin_sq_le_at_interior_max` and `Papers.arxiv_2105_06626.solDiff_derivWithin_sq_le` formalize the exact bound from `(4.21)` (and `(4.28)`).
- In Section 4.3, Eq. `(4.22)` (line 986) and Section 4.1, Eq. `(4.07)` (lines 852–853), the lower/middle integral denominators print $u_{\boldsymbol{\mu}}$ and $e^{u_{\boldsymbol{\lambda}}(s)}$ in place of $u_{\boldsymbol{\lambda}}$ and $e^{-v_{\boldsymbol{\mu},\boldsymbol{\lambda}}(s)}$; `Papers.arxiv_2105_06626.chargeRatio_comparison_bounds` and `Papers.arxiv_2105_06626.solDiff_secondDeriv_factored` use the intended expressions from `(4.03)` and `(4.13)`.

## Source & Attribution

- **Title**: *Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck equations*
- **Author(s)**: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia Lin
- **Copyright**: Copyright © 2021 Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06626 (`arXiv:2105.06626v1`); DOI: https://doi.org/10.1002/mma.7453; Math. Meth. Appl. Sci. 44 (2021) 1-24
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the stationary one-dimensional Poisson--Nernst--Planck (PNP) and bi-nonlocal charge-conserving Poisson--Boltzmann boundary-value analysis of `arXiv:2105.06626` across Sections 1–6 (including the Appendix and the companion neutrality property illustrated in Figure 1):

1. **Single-ion nonlocal Liouville--Bratu--Gelfand (LBG) model (`(1.05)–(1.13)`, `(3.01)–(3.02)`, `(6.02)`)**:
   On the domain $[0, 1]$, a function $u_\lambda \in C^2([0, 1])$ satisfies `IsSingleIonSol lam u` when $u_\lambda(0) = u_\lambda'(0) = 0$ and
   $$-u_\lambda''(r) = \rho_\lambda(r) \coloneqq \frac{\lambda e^{-u_\lambda(r)}}{\int_0^1 e^{-u_\lambda(s)} \,\mathrm{d}s}, \qquad r \in (0, 1).$$
   Every solution for $\lambda > 0$ is uniquely given on $[0, 1]$ by $u_\lambda(r) = 2 \log \cos(\theta_\lambda r)$, where $\theta_\lambda \in (0, \pi/2)$ is the unique root of $2\theta_\lambda \tan\theta_\lambda = \lambda$, and converges pointwise on $[0, 1)$ to the singular outer solution $U(r) = 2 \log \cos(\frac{\pi}{2} r)$ solving $-U'' = \frac{\pi^2}{2} e^{-U}$ on $(0, 1)$.

2. **Four-term nonlocal parameter expansions (`Lemma 3.1`, `Remark 2`, `(2.01)`, `Section 6`)**:
   Quantitative Taylor bounds for $\tan\delta_\lambda$ with $\delta_\lambda = \frac{\pi}{2} - \theta_\lambda$ yield the four-term asymptotic expansion
   $$J_\lambda = \frac{\lambda}{\int_0^1 e^{-u_\lambda(s)} \,\mathrm{d}s} = \pi^2 \left(\frac{1}{2} - \frac{2}{\lambda} + \frac{6}{\lambda^2} - \frac{48 - 2\pi^2}{3\lambda^3}(1 + o_\lambda)\right),$$
   the resulting two-sided squeezed bounds on $J_\lambda$, and the three-term integral expansion $I_\lambda = \frac{2}{\pi^2}\bigl(\lambda + 4 + \frac{4}{\lambda}(1 + o_\lambda)\bigr)$.

3. **Far-field and near-field expansions (`Theorem 2.1`, `Remark 1`, `Theorem 2.2`, `(1.16)–(1.19)`)**:
   - On every compact subset $K \subseteq [0, 1)$, the three-term far-field approximant `farFieldApprox` approximates $u_\lambda$ in the $C^1(K)$ norm `domainC1Norm` with $O(\lambda^{-3})$ error, so $\lambda^2 \lVert u_\lambda - \text{farFieldApprox}_\lambda \rVert_{C^1(K)} \to 0$ as $\lambda \to \infty$.
   - At the boundary-layer points $r_{p,\alpha}^\lambda = 1 - p/\lambda^\alpha$ ($p, \alpha > 0$), $u_\lambda(r_{p,\alpha}^\lambda)$ and $u_\lambda'(r_{p,\alpha}^\lambda)$ satisfy distinct asymptotic expansions across the four scaling regimes $\alpha > 2$, $1 < \alpha \le 2$, $\alpha = 1$, and $0 < \alpha < 1$, yielding the global leading law $u_\lambda(r_{p,\alpha}^\lambda) = \min\{2, 2\alpha\}\log(1/\lambda) + \mathcal{O}_{p,\alpha}$ and the sharp boundary/two-point potential-difference transitions at $\alpha = 1$.

4. **Charge-density asymptotics, $\alpha = 1/2$ threshold, and Dirac concentration (`Corollary 2.3`)**:
   Far-field and near-field expansions of $\rho_\lambda$ establish the $\alpha = 1/2$ blow-up threshold for $\lambda^{-1}\rho_\lambda$ and $\lambda^{-1}(u_\lambda')^2$ on $[0, r_{p,\alpha}^\lambda]$, and show that both $\lambda^{-1}\rho_\lambda$ and $(2\lambda)^{-1}(u_\lambda')^2$ converge weakly to the Dirac measure at $r = 1$ against every continuous test function $h \in C([0, 1])$.

5. **Comparison with bi-nonlocal charge-conserving Poisson--Boltzmann equations (`Theorem 1.1`, `Figure 1`, `Section 4`)**:
   For $0 < \mu < \lambda$, global existence and uniqueness in $C^2([0, 1])$ of the bi-nonlocal charge-conserving Poisson--Boltzmann system
   $$v_{\mu,\lambda}''(r) = \frac{\mu e^{v_{\mu,\lambda}(r)}}{\int_0^1 e^{v_{\mu,\lambda}(s)}\,\mathrm{d}s} - \frac{\lambda e^{-v_{\mu,\lambda}(r)}}{\int_0^1 e^{-v_{\mu,\lambda}(s)}\,\mathrm{d}s}, \qquad v_{\mu,\lambda}(0) = v_{\mu,\lambda}'(0) = 0,$$
   are proved unconditionally via elliptic-type quadrature inversion, alongside neutrality $v_{\lambda,\lambda} \equiv 0$ when $\mu = \lambda$. Both $v_{\mu,\lambda}$ and $u_\lambda$ are strictly decreasing on $[0, 1]$, their difference $w_{\mu,\lambda} = v_{\mu,\lambda} - u_\lambda$ is strictly increasing on $[0, 1]$, and $\lVert v_{\mu,\lambda} - u_\lambda \rVert_{C^1([0, 1])} \to 0$ both as $\lambda \to \infty$ with $\mu\lambda \to 0$ and as $\mu \to 0^+$ for fixed $\lambda > 0$.

6. **Double-layer differential capacitance (`Theorem 5.1`, `(5.01)`, `(5.05)`)**:
   For the double-layer capacitance functional
   $$\mathscr{C}^+(u_\lambda; K) = \frac{\left|\int_K \lambda^{-1}\rho_\lambda(r)\,\mathrm{d}r\right|}{\sup_{x, y \in \overline{K}} |u_\lambda(x) - u_\lambda(y)|},$$
   exact trigonometric product identities yield the higher-order expansions on $[r_{p,\alpha}^\lambda, 1]$ for $\alpha > 1$, $\alpha = 1$, and $0 < \alpha < 1$, the fixed-interval logarithmic decay $\mathscr{C}^+(u_\lambda; [r, 1]) \sim (\log \lambda^2)^{-1}$ for $r \in [0, 1)$, and the strict monotonicity and endpoint limits of the critical-regime limit $g(p) = \frac{p}{2(p+2)\log(1 + p/2)}$.

See `## Formalization Notes` for minor statement discrepancies in `arXiv:2105.06626` (vanishing multiplicative prefactors at isolated parameter values, additive versus multiplicative remainder conventions, an omitted factor of $r$ in `(2.12)`, and the monotonicity direction and $p \to \infty$ limit of $g(p)$ in Section 5), each documented with a compiling Lean counterexample on `singleIonSol` and a proved sharp statement.

## Section-to-Module Mapping

| Module (`Papers/arxiv_2105_06626/`) | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1, 4, 5: `(1.05)–(1.06)`, `(1.10)`, `(1.12)–(1.15)`, `(1.20)–(1.21)`, `(4.01)`, `(5.01)` | `IsSingleIonSol`, `singleIonIntegral`, `singleIonChargeRatio`, `singleIonDensity`, `IsLBGEigenSol`, `IsLimitingOuterSol`, `limitOuterSol`, `nearFieldPt`, `domainC1Norm`, `doubleLayerCapacitance`, `biNonlocalPosIntegral`, `IsChargeConservingSol`, `solDiff` |
| `SingleIonSolution.lean` | Sec. 1.1, 3, 6: `(1.07)–(1.13)`, `(3.01)–(3.02)`, `(3.10)`, `(4.10)`, `(6.02)` | `singleIonTheta`, `singleIonSol`, `existsUnique_eqOn_isSingleIonSol`, `IsSingleIonSol.eqOn_singleIonSol`, `IsSingleIonSol.strictAntiOn`, `IsSingleIonSol.strictConcaveOn`, `lbgEigenSol_isLBGEigenSol`, `not_isLBGEigenSol_of_pi_sq_div_two_le`, `IsLimitingOuterSol.eqOn_limitOuterSol` |
| `AsymptoticTheta.lean` | Sec. 2, 3, 6 (Appendix): `(1.11)`, `(2.01)`, `Lemma 3.1` (`(3.03)`), `Remark 2`, `(6.02)–(6.10)` | `singleIonDelta`, `singleIonTheta_sub_isBigO`, `singleIonChargeRatio_expansion`, `singleIonChargeRatio_squeezed_bounds`, `singleIonIntegral_expansion`, `tendsto_singleIonIntegral_atTop` |
| `FarField.lean` | Sec. 1.1, 2, 3: `(1.16)`, `Theorem 2.1` (`(2.02)`), `Remark 1` (`(2.03)–(2.04)`), `(3.06)–(3.11)` | `farFieldApprox`, `farField_val_uniform_isBigO`, `farField_deriv_uniform_isBigO`, `farField_c1Norm_isBigO`, `farField_c1Norm_tendsto_zero`, `farField_sup_tilde_tendsto_zero`, `farField_pointwise_tendsto` |
| `NearFieldOrders.lean` | Sec. 2, 3.1: `(2.05)–(2.09)`, `Theorem 2.2`(a)–(c), `(3.12)–(3.20)` | `nearFieldAngle`, `theorem_2_2_boundary`, `theorem_2_2_a_val`, `theorem_2_2_a_deriv`, `theorem_2_2_a_deriv_diff`, `theorem_2_2_b1_lt_two`, `theorem_2_2_b1_two_additive`, `theorem_2_2_b1_two`, `theorem_2_2_b1_two_eq_four`, `eq_2_06_counterexample_at_four`, `theorem_2_2_b2`, `theorem_2_2_c1`, `theorem_2_2_c2` |
| `NearField.lean` | Sec. 1.1, 2, 3.1: `(1.17)–(1.19)`, `(2.10)–(2.11)`, `Theorem 2.2`(d), `(3.22)–(3.24)` | `theorem_2_2_d1`, `theorem_2_2_d1_inner_gt_third`, `theorem_2_2_d1_inner_eq_third`, `theorem_2_2_d1_inner_eq_third_additive`, `theorem_2_2_d1_inner_eq_third_critical`, `theorem_2_2_d1_inner_eq_third_counterexample`, `theorem_2_2_d1_inner_lt_third`, `theorem_2_2_d2_rel`, `theorem_2_2_d2_lt_half`, `theorem_2_2_d2_eq_half`, `theorem_2_2_d2_gt_half`, `eq_2_11_counterexample_half`, `eq_2_11_counterexample_gt_half`, `nearField_leading_order`, `nearField_boundary_diff_lt_one`, `nearField_boundary_diff_eq_one`, `nearField_boundary_diff_gt_one`, `nearField_two_pt_diff_lt_one`, `nearField_two_pt_diff_eq_one`, `nearField_two_pt_diff_gt_one` |
| `Concentration.lean` | Sec. 2, 3.2: `Corollary 2.3` (`(2.12)–(2.15)`), $\alpha = 1/2$ thresholds, `(3.27)–(3.32)` | `densityFarFieldFirstCoeff`, `corollary_2_3_a`, `eq_2_12_counterexample`, `corollary_2_3_b_gt_one`, `corollary_2_3_b_eq_one`, `corollary_2_3_b_lt_one`, `sup_density_threshold_lt_half`, `sup_density_threshold_eq_half`, `sup_density_threshold_gt_half`, `corollary_2_3_c_density`, `corollary_2_3_c_derivSq` |
| `ChargeConservingQuadrature.lean` | Sec. 1.2, 4: quadrature parameter theory for `(1.20)–(1.21)` | `pbWeight`, `pbI0`, `pbIMinus`, `pbIPlus`, `pbRatio`, `pbParams_unique`, `exists_pbParams`, `existsUnique_pbParams` |
| `ChargeConservingPB.lean` | Sec. 1.2, 4.1: `(1.20)–(1.21)`, `(1.25)`, `Figure 1` neutrality, `Lemma 4.1`, `(4.11)` | `exists_isChargeConservingSol`, `IsChargeConservingSol.eqOn`, `chargeConservingSol`, `IsChargeConservingSol.strictAntiOn`, `IsChargeConservingSol.strictConcaveOn`, `IsChargeConservingSol.coeff_prod_bounds`, `zero_isChargeConservingSol_self`, `IsChargeConservingSol.eqOn_zero_of_eq` |
| `ComparisonLimit.lean` | Sec. 1.2, 4.1–4.4: `Theorem 1.1`, `(1.22)`, `(1.26)`, `(1.29)`, `Lemmas 4.2–4.4`, `(4.02)–(4.28)` | `solDiff_strictMonoOn`, `solDiff_val_one_bounds`, `solDiff_derivWithin_sq_le`, `tendsto_solDiff_val_one`, `tendsto_chargeRatio_diff_atTop`, `tendsto_posCoeff_mul_two_exp_sub_one_atTop`, `theorem_1_1_monotonicity`, `theorem_1_1_a`, `theorem_1_1_b` |
| `CapacitanceIdentities.lean` | Sec. 5: `(5.01)`, `Theorem 5.1`(a) | `doubleLayerCapacitance_Icc_eq`, `doubleLayerCapacitance_singleIonSol_eq`, `capacitanceChi1`, `capacitanceChi2`, `capacitanceCritLimit`, `capacitanceSecondOrderCoeff`, `theorem_5_1_a_additive`, `theorem_5_1_a`, `theorem_5_1_a_eq_three_critical`, `theorem_5_1_a_counterexample_critical` |
| `Capacitance.lean` | Sec. 5: `Theorem 5.1`(b)–(c), `(5.05)`, fixed-interval scaling, $g(p)$ analysis | `theorem_5_1_b`, `theorem_5_1_c`, `capacitance_leading_gt_one`, `capacitance_leading_eq_one`, `capacitance_leading_lt_one`, `doubleLayerCapacitance_fixed_Icc`, `capacitanceCritLimit_strictAntiOn`, `tendsto_capacitanceCritLimit_zero_right`, `tendsto_capacitanceCritLimit_atTop`, `capacitanceCritLimit_not_strictMonoOn`, `capacitanceCritLimit_not_tendsto_half` |
