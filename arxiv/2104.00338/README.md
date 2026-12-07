# Formalization of `arXiv:2104.00338v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Dynamics of nonlocal and local discrete Ginzburg–Landau equations: global attractors and their congruence*
- **Authors**: Dirk Hennig, Nikos I. Karachalios
- **Publication**: Nonlinear Analysis 215 (2022), 112647 (`arXiv:2104.00338v3`)
- **Informal source**: `GLEv27_NonlinearAnalysis.tex`
- **Lean umbrella target**: `Papers.arxiv_2104_00338` (`Papers/arxiv_2104_00338.lean`)

## Formalization Notes

Formal verification of `GLEv27_NonlinearAnalysis.tex` (*Dynamics of nonlocal and local discrete Ginzburg–Landau equations: global attractors and their congruence* by Dirk Hennig and Nikos I. Karachalios) uncovered six mathematical issues, each documented below with a compiling Lean 4 disproof or counterexample satisfying all remaining original hypotheses and a sharp amended theorem.

---

### Note 1: Discrete Laplacian Squared $\ell^2$ Norm Bound

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`, Section II, eq. (2.8).
2. **Mathematical issue and counterexample**:
   The paper claims $\|\Delta_d u\|_{\ell^2}^2 \le 4\|u\|_{\ell^2}^2$ for all $u \in \ell^2(\mathbb{Z}, \mathbb{C})$, where $(\Delta_d u)_n = u_{n+1} - 2u_n + u_{n-1}$. On the unit impulse $u = e_0$, $\|u\|_{\ell^2}^2 = 1$, whereas $\Delta_d e_0 = e_1 - 2e_0 + e_{-1}$ has $\|\Delta_d e_0\|_{\ell^2}^2 = 1 + 4 + 1 = 6 > 4$ (and $\|\Delta_d\|_{\mathcal{L}(\ell^2)} = 4$, giving the sharp bound $\|\Delta_d u\|_{\ell^2}^2 \le 16\|u\|_{\ell^2}^2$).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2104_00338.not_norm_discreteLaplacian_sq_le_four` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2104_00338.norm_discreteLaplacian_le` ($\|\Delta_d u\| \le 4\|u\|$) and `Papers.arxiv_2104_00338.norm_discreteLaplacian_sq_le` ($\|\Delta_d u\|^2 \le 16\|u\|^2$) (`Papers/arxiv_2104_00338/DiscreteLaplacian.lean`).

---

### Note 2: Duhamel Integral Double-Counts the Linear Generator

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`, Section II, eq. (2.9) and eq. (2.10).
2. **Mathematical issue and counterexample**:
   For the decomposition $\dot{u} = \mathbf{L} u + N(u)$ where $F(u) = \mathbf{L}u + N(u)$ is the full vector field (eq. (2.10)) and $U(t) = \exp(\mathbf{L} t)$, eq. (2.9) writes $u(t) = U(t)u^0 + \int_0^t U(t-s) F(u(s))\,ds$ using $F$ instead of the perturbation $N$, which double-counts the linear generator $\mathbf{L}$. At $\alpha = \beta = \gamma = \mu = 0$, $\delta = 1$, $g = 0$, and $u^0 = e_0$, the exact linear solution $u(t) = U(t)e_0$ satisfies $U(t)u^0 + \int_0^t U(t-s)F(u(s))\,ds = u(t) + t U(t)\mathbf{L}e_0 \ne u(t)$ for small $t > 0$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2104_00338.not_duhamel_full_vector_field` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorem**:
   `Papers.arxiv_2104_00338.isLocalForwardODESol_salernoOp_iff_duhamel` (`Papers/arxiv_2104_00338/LocalWellPosedness.lean`), using `Papers.arxiv_2104_00338.salernoPerturb` inside the Duhamel integral.

---

### Note 3: Negative-Discriminant Riccati Sign, NL-DGL Finite-Time Blowup, and Failed Absorbing Ball

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`:
   - Section II, Lemma II.3 Case 1 (eqs. (2.15)–(2.16)) and its proof;
   - Section III, Lemma III.1 Cases 1–2 (eqs. (3.1)–(3.2)).
2. **Mathematical issue and counterexamples**:
   - In the Riccati differential inequality $\dot{\chi} + A\chi - B\chi^2 - C \le 0$ with $A, B, C > 0$, when $D = A^2 - 4BC < 0$, the quadratic $A\chi - B\chi^2 - C$ has leading coefficient $-B < 0$, so $A\chi - B\chi^2 - C < 0$ for all $\chi \in \mathbb{R}$ (not $> 0$ as claimed in the proof of Lemma II.3). Consequently $\dot{\chi} \le 0$ fails (`A = B = C = 1`, $\chi(t) = t/2$).
   - Under $(\delta - 1)^3 < 8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2$ (`nldglDisc β δ g < 0`), solutions to the NL-DGL need neither satisfy $\|v(t)\|^2 \le \|v^0\|^2$ (`v^0 = 0`, `g = e_0` increases in norm) nor exist globally: antisymmetric two-site data $v^0 = 100(e_0 - e_1)$ with $\alpha = \beta = 1$, $\delta = 2$, $g = 10(e_0 - e_1)$ satisfy `nldglDisc < 0` yet blow up in finite time $T^* < 1$.
   - Even starting from $v^0 = 0 \in \overline{\mathcal{B}}(0, R_{v,0})$ where $R_{v,0}^2 = \frac{\delta - 1}{2\sqrt{1+\beta^2}}$, taking $\alpha = \beta = 10^{-3}$, $\delta = 2$, and $g = 10^7(e_0 - e_1)$ gives `nldglDisc < 0` and finite-time blowup before $t = 1$, giving a counterexample to Lemma III.1 Cases 1–2.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2104_00338.not_riccati_nonincreasing_of_disc_neg` (`Papers/arxiv_2104_00338/ScalarODE.lean`),
   - `Papers.arxiv_2104_00338.not_nldgl_norm_sq_nonincreasing_of_disc_neg` (`Papers/arxiv_2104_00338/GlobalWellPosedness.lean`),
   - `Papers.arxiv_2104_00338.exists_blowup_nldgl_of_disc_neg` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`),
   - `Papers.arxiv_2104_00338.not_absorbing_ball_of_disc_neg` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorems**:
   The true dissipative global-existence and trapping regime is `0 ≤ nldglDisc β δ g` (i.e., $8\sqrt{1+\beta^2}\|g\|_{\ell^2}^2 \le (\delta - 1)^3$) with $\|v^0\|_{\ell^2}^2 \le \mathrm{nldglR1}\,\beta\,\delta\,g$ (and `0 < nldglDisc`, $\|v^0\|^2 < \mathrm{nldglR1}$ for finite-time Riccati absorption into balls of radius $\tilde{\rho} > \sqrt{\mathrm{nldglR2}}$):
   `Papers.arxiv_2104_00338.existsUnique_globalForwardODESol_nldglOp_of_le_R1`, `Papers.arxiv_2104_00338.norm_sq_nldglSemigroup_le_max_R2`, `Papers.arxiv_2104_00338.isForwardInvariant_closedBall_nldglSemigroup`, `Papers.arxiv_2104_00338.nldglSemigroup_mapsTo_closedBall_of_absorbing_time`, `Papers.arxiv_2104_00338.isAbsorbingSet_restrictSemigroup_nldglSemigroup` (`Papers/arxiv_2104_00338/GlobalWellPosedness.lean`), and `Papers.arxiv_2104_00338.riccati_antitoneOn_of_neg_B_of_disc_neg` (`Papers/arxiv_2104_00338/ScalarODE.lean`).

---

### Note 4: Non-Invariance of the Annulus $\mathcal{A}_{1,2}$ and Failure of $\|v(t)\|^2 \to R_2$

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`:
   - Section II, Lemma II.3 Case 2 (eq. (2.19));
   - Section III, Lemma III.1 Case 3 (eq. (3.3));
   - Section III, Lemma III.2 and Proposition III.1 (which invoke eqs. (2.15) and (3.2) and use invalid subsequence/contradiction arguments).
2. **Mathematical issue and counterexamples**:
   - In the Riccati differential inequality $\dot{x} + Ax - Bx^2 - C \le 0$ with $D > 0$: at the upper threshold $x(0) = R_1$, the constant solution $x \equiv R_1$ fails to converge to $R_2$; for $x(0) \in (R_2, R_1)$, $x(t) = e^{-t}$ solves the inequality for $A = 2, B = 1, C = 3/4$ ($R_2 = 1/2, R_1 = 3/2$) and crosses below $R_2$ toward $0 \ne R_2$.
   - For the NL-DGL itself with $g \ne 0$ and $0 < \mathrm{nldglDisc}$: the annulus $\mathcal{A}_{1,2} = \{v \in \ell^2 : R_2 < \|v\|^2 \le R_1\}$ is not forward invariant ($g = \frac{1}{10} e_0$ and initial data supported at site $n = 10$ exit below $R_2$ in finite time), and at $\alpha = 1$, $\beta = \frac{1}{10}$, $\delta = 2$, $g = \frac{1}{10}e_0$, trajectories starting at $v^0 = \frac{1}{4}e_0 \in \mathcal{A}_{1,2}$ converge to an equilibrium $v_{\mathrm{eq}}$ satisfying $\|v_{\mathrm{eq}}\|^2 < R_2$ strictly, so $\|S_v(t)v^0\|^2 \not\to R_2$.
   - In Lemma III.2 and Proposition III.1, the source invokes the inaccurate regime eq. (2.15) and radius $R_{v,0}^2 > R_1$ (when $g \ne 0$), and negates uniform tail decay into a fixed time-independent index subsequence.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2104_00338.not_riccati_tendsto_R2_of_eq_R1`, `Papers.arxiv_2104_00338.not_riccati_tendsto_R2_of_ineq` (`Papers/arxiv_2104_00338/ScalarODE.lean`),
   - `Papers.arxiv_2104_00338.not_isForwardInvariant_nldgl_annulus` (`Papers/arxiv_2104_00338/GlobalWellPosedness.lean`),
   - `Papers.arxiv_2104_00338.not_nldgl_tendsto_R2_of_disc_pos` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorems**:
   - Closed balls $\overline{B}(0, R)$ with $R_2 \le R^2 \le R_1$ are forward invariant (`Papers.arxiv_2104_00338.isForwardInvariant_closedBall_nldglSemigroup`), trajectories with $\|v^0\|^2 \le R_1$ satisfy $\limsup_{t \to \infty} \|S_v(t)v^0\|^2 \le R_2$ (`Papers.arxiv_2104_00338.limsup_norm_sq_nldglSemigroup_le_R2`), and the Riccati equality $\dot{x} + Ax - Bx^2 - C = 0$ with $R_2 \le x(0) < R_1$ yields $x(t) \to R_2$ (`Papers.arxiv_2104_00338.riccati_tendsto_R2_of_eq`).
   - Direct constructive tail-cutoff proof on $\overline{B}(0, R_v)$ under $0 \le \mathrm{nldglDisc}$ and $R_v^2 \le \mathrm{nldglR1}$: `Papers.arxiv_2104_00338.nldgl_tailWeight_bound`, `Papers.arxiv_2104_00338.nldgl_asymptotic_tail`, `Papers.arxiv_2104_00338.isAsymptoticallyCompact_restrictSemigroup_nldgl`, and `Papers.arxiv_2104_00338.isCompactGlobalAttractorOn_nldglRestrictedAttractor` (`Papers/arxiv_2104_00338/RestrictedAttractorNLDGL.lean`).

---

### Note 5: Missing Guards in Theorem I.1 ($\mathcal{O}(\epsilon^3)$ Closeness)

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`, Section I, Theorem I.1 and Section IV.1.
2. **Mathematical issue and counterexamples**:
   - **Fixed nonzero forcing $g \ne 0$**: Starting at $u^0 = v^0 = 0$ satisfies $\|u^0 - v^0\| \le C_0 \epsilon^3$, $\|u^0\| \le C_{u,0}\epsilon$, and $\|v^0\| \le C_{v,0}\epsilon$ for every $\epsilon > 0$, yet for any $g \ne 0$ and any parameters $\alpha, \beta, \delta$, $S_u(t)0$ and $v(t)$ separate immediately on $(0, 1)$, making any $\mathcal{O}(\epsilon^3)$ bound with $\epsilon$-independent constant $C$ false as $\epsilon \to 0^+$.
   - **Missing initial-data smallness guard**: Even when $g = 0$, large initial data $v^0 = 100(e_0 - e_1)$ blow up in finite time $T^* < 1$ for every $\delta \in [0, 2]$, so global closeness ($\delta > 1$) requires $(C_{v,0}\epsilon)^2 \le \mathrm{nldglR1}\,\beta\,\delta\,0$ (or `≤ nldglR1 β δ g` when $\|g\| \le C_g \epsilon$), and finite-horizon closeness on $[0, T_f]$ ($\delta \le 1$) requires an $\epsilon$-smallness threshold relative to $T_f$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2104_00338.not_closeness_of_nonzero_forcing` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`),
   - `Papers.arxiv_2104_00338.exists_blowup_nldgl_zero_forcing` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorems**:
   - Case (a) ($\delta > 1$, $g = 0$): `Papers.arxiv_2104_00338.ldgl_sub_nldgl_closeness_zero_of_one_lt`, `Papers.arxiv_2104_00338.limsup_ldgl_sub_nldgl_of_one_lt`, `Papers.arxiv_2104_00338.tendsto_ldgl_sub_nldgl_zero_of_one_lt`.
   - Case (a) ($\delta > 1$, $\mathcal{O}(\epsilon)$-scaled forcing $\|g\| \le C_g \epsilon$): `Papers.arxiv_2104_00338.ldgl_sub_nldgl_closeness_forcing_of_one_lt`, `Papers.arxiv_2104_00338.limsup_ldgl_sub_nldgl_forcing_of_one_lt`.
   - Case (b) ($\delta \le 1$, $g = 0$ on $[0, T_f]$): `Papers.arxiv_2104_00338.ldgl_sub_nldgl_closeness_of_le_one`, `Papers.arxiv_2104_00338.ldgl_sub_nldgl_closeness_eventually_of_le_one`.
   - $\ell^\infty$ and pointwise corollaries (Corollary IV.1): `Papers.arxiv_2104_00338.toLpInfty_ldgl_sub_nldgl_closeness_zero_of_one_lt`, `Papers.arxiv_2104_00338.toLpInfty_ldgl_sub_nldgl_closeness_forcing_of_one_lt`, `Papers.arxiv_2104_00338.toLpInfty_ldgl_sub_nldgl_closeness_of_le_one`, `Papers.arxiv_2104_00338.site_ldgl_sub_nldgl_closeness_zero_of_one_lt`, `Papers.arxiv_2104_00338.site_ldgl_sub_nldgl_closeness_of_le_one` (`Papers/arxiv_2104_00338/ClosenessAndCongruence.lean`).

---

### Note 6: Non-Congruence of Attractors $\mathrm{dist}(\mathcal{A}_v, \mathcal{A}_u) = 0$ for Nonzero Forcing $g \ne 0$

1. **Source location**: `GLEv27_NonlinearAnalysis.tex`, Section I, Theorem I.2 and Section IV.2.
2. **Mathematical issue and counterexample**:
   The theorem asserts $\mathrm{dist}(\mathcal{A}_v, \mathcal{A}_u) = 0$ under $\delta > 1$ (with general $g \ne 0$, per Section I). The proof in Section IV.2 falsely assumes symmetry $\mathrm{dist}(S_u(t)\mathcal{B}, \mathcal{A}_u) = \mathrm{dist}(\mathcal{A}_u, S_u(t)\mathcal{B})$, writes $\inf$ in place of $\sup$, and attempts to send $\epsilon \to 0^+$ while keeping $\mathcal{B} = \mathcal{B}_{v,0}$ fixed. In reality, for $\alpha = 1$, $\beta = \frac{1}{10}$, $\delta = 2$, $g = \frac{1}{10}e_0 \ne 0$, and $R_v = \frac{1}{4}$ ($R_2 < R_v^2 < R_1$, $D > 0$, with $u^0 = \frac{1}{10}e_0, v^0 = \frac{1}{4}e_0 \in \overline{\mathcal{B}}(0, R_v)$ satisfying the initial bounds), $S_u$ and $S_v$ are strict contractions on $\ell^2$ and $\overline{B}(0, R_v)$ respectively, so $\mathcal{A}_u = \{u_{\mathrm{eq}}\}$ and $\mathcal{A}_v = \{v_{\mathrm{eq}}\}$ are singletons; since L-DGL and NL-DGL share no nonzero equilibria, $u_{\mathrm{eq}} \ne v_{\mathrm{eq}}$ and $\mathrm{dist}(\mathcal{A}_v, \mathcal{A}_u) > 0$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2104_00338.not_congruence_of_nonzero_forcing` (`Papers/arxiv_2104_00338/ErrataDisproofs.lean`).
4. **Sharp amended theorems**:
   - Exact congruence when $g = 0$ ($\mathcal{A}_v = \mathcal{A}_u = \{0\}$): `Papers.arxiv_2104_00338.nldglRestrictedAttractor_eq_ldglGlobalAttractor_zero`, `Papers.arxiv_2104_00338.hausdorffSemidist_nldgl_ldgl_zero`, `Papers.arxiv_2104_00338.hausdorffDist_nldgl_ldgl_zero` (`Papers/arxiv_2104_00338/ClosenessAndCongruence.lean`).
   - Quantitative $\mathcal{O}(\|g\|^3)$ / $\mathcal{O}(\epsilon^3)$ proximity in both Hausdorff semidistances and symmetric Hausdorff distance for general $g$ with $0 < \mathrm{nldglDisc}\,\beta\,\delta\,g$ and $R_2 \le R_v^2 < R_1$: `Papers.arxiv_2104_00338.hausdorffSemidist_nldgl_ldgl_le`, `Papers.arxiv_2104_00338.hausdorffSemidist_ldgl_nldgl_le`, `Papers.arxiv_2104_00338.hausdorffDist_nldgl_ldgl_le`, and `Papers.arxiv_2104_00338.hausdorffDist_nldgl_ldgl_le_eps_cube` (`Papers/arxiv_2104_00338/ClosenessAndCongruence.lean`).

---

### Minor Typographical / Hypothesis-Generality Notes in Source Prose

* The proof of Lemma II.1 omits $(1+\beta^2)$ on the cross term (the formalization proves the exact factor $3(|\gamma| + |\mu|)\sqrt{1+\beta^2}R^2$ in `Papers.arxiv_2104_00338.lipschitzOnWith_salernoNonlinOp_closedBall`).
* The NL-DGL energy identity eq. (2.20) writes $v_{n+1} + v_n$ instead of $v_{n+1} + v_{n-1}$, and eq. (2.22) prints $(\|v\|_{l^2})^2$ instead of $(\|v\|_{l^2})^4$.
* The proof of Lemma III.1 Case 2 prints $\tilde{\delta}$ instead of $\delta_0$ in the absorption-time formula.
* Lemma III.4 omits the $\delta > 1$ hypothesis from its statement (inherited from Lemma III.3), and the paragraph before Theorem III.2 cites Proposition III.1 instead of Proposition III.2.
* Section IV.1 (eqs. (4.2)–(4.7)) omits a factor of $1/2$ when dividing by $2\|\Delta\|$ in eq. (4.2), leaving spurious factors of $2$ in eq. (4.3) and eq. (4.5), and omits the $e^{3(1-\delta)T_f}$ amplification of $R_u^3 + R_v^3$ in eq. (4.7) for $\delta < 1$. Eq. (4.5) inaccurately includes $\epsilon^3$ in $C_1$, and eq. (4.6) prints $\exp[-2(1-\delta)t] - 1$.
* Hypotheses $\beta > 0$ (Lemma II.2, Lemma III.3, etc.) and $\alpha, \beta \in \mathbb{R}_+$ (Section I) are generalized throughout the formalization to arbitrary real $\alpha, \beta \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Dynamics of nonlocal and local discrete Ginzburg-Landau equations: global attractors and their congruence*
- **Author(s)**: Dirk Hennig, Nikos I. Karachalios
- **Copyright**: Copyright © 2021 Dirk Hennig, Nikos I. Karachalios (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00338v3 (`arXiv:2104.00338v3`); DOI: https://doi.org/10.1016/j.na.2021.112647
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Layer 3 Reuse

The formalization models all objects on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

- Sequence spaces $\ell^2(\mathbb{Z}, \mathbb{C})$ and $\ell^\infty(\mathbb{Z}, \mathbb{C})$: `lp (fun _ : ℤ ↦ ℂ) 2` and `lp (fun _ : ℤ ↦ ℂ) ∞`.
- Linear diffusion semigroup $U(t) = \exp(t(1 + i\alpha)\Delta_d)$: `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded`.
- Local/maximal ODE solutions, Duhamel variation-of-constants, compact-exit blow-up dichotomy, and scalar comparison: `PaperLib.Analysis.ODE.{AutonomousFlow,CompactExit}` and `TauCeti.Analysis.ODE.{ScalarComparison,Regularity}`.
- Continuous dynamical semigroups, subset semiflows, $\omega$-limit sets, compact global attractors (`IsCompactGlobalAttractor`), restricted compact global attractors (`IsCompactGlobalAttractorOn`), and asymmetric Hausdorff semidistances (`Metric.hausdorffESemidist`, `Metric.hausdorffSemidist`): `PaperLib.Dynamics.Semigroup.{Defs,OmegaLimit,GlobalAttractor,EventualSemiflow,HausdorffSemidistance}`.

## Module Inventory

| Module | Scope & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2104_00338/DiscreteLaplacian.lean` | $\ell^2$/$\ell^4$/$\ell^\infty$ inequalities, lattice shifts, $\Delta_d$, linear semigroup, uniform-tail compactness, ramp cutoff `tailWeightOp` (Section II, eqs. (2.4)–(2.8)) |
| `Papers/arxiv_2104_00338/ScalarODE.lean` | $\varepsilon$-regularized norm Grönwall comparison, Riccati ODI barriers, Bernoulli finite-time absorption (Lemma II.3, Lemma III.1) |
| `Papers/arxiv_2104_00338/LocalWellPosedness.lean` | Salerno/L-DGL/NL-DGL operators, local Lipschitz bounds (Lemma II.1), Duhamel equivalence (eq. (2.9)), local existence/blow-up/continuous dependence (Proposition II.1), energy & difference identities |
| `Papers/arxiv_2104_00338/GlobalWellPosedness.lean` | Global well-posedness and absorbing balls for L-DGL (Lemma II.2, Lemma III.3) and restricted Riccati semiflow/absorbing balls for NL-DGL (Lemma II.3, Lemma III.1) |
| `Papers/arxiv_2104_00338/GlobalAttractorLDGL.lean` | Constructive asymptotic tails (Lemma III.4), asymptotic compactness (Proposition III.2), and unique connected compact global attractor $\mathcal{A}_u$ for L-DGL (Theorem III.2) |
| `Papers/arxiv_2104_00338/RestrictedAttractorNLDGL.lean` | Constructive asymptotic tails (Lemma III.2), asymptotic compactness (Proposition III.1), and unique connected restricted compact global attractor $\mathcal{A}_v$ on $\overline{B}(0, R_v)$ (Theorem III.1) |
| `Papers/arxiv_2104_00338/ClosenessAndCongruence.lean` | $\ell^2 \hookrightarrow \ell^\infty$ embedding, repaired $\mathcal{O}(\epsilon^3)$ closeness (Theorem I.1) in $\ell^2$/$\ell^\infty$/site norms (Corollary IV.1), exact zero-forcing and $\mathcal{O}(\|g\|^3)$ attractor proximity (Theorem I.2), and joint intended-domain witnesses |
| `Papers/arxiv_2104_00338/ErrataDisproofs.lean` | Self-contained compiling Lean 4 disproofs (including finite-time NL-DGL blowup and nonzero-forcing attractor separation) for all six formalization notes |
| `Papers/arxiv_2104_00338.lean` | Umbrella module publicly exporting all eight formalization modules |
