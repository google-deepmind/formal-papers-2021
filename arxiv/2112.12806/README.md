# Cucker–Smale Model with Finite Speed of Information Propagation (`arXiv:2112.12806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Haskovec's paper *"Cucker-Smale model with finite speed of information propagation: well-posedness, flocking and mean-field limit"* inside `namespace Papers.arxiv_2112_12806`.

## Formalization Notes

Compiled source checked: `main.tex` (lines 1–2081 up to
`\end{document}`, `arXiv:2112.12806v1`, DOI `10.3934/krm.2022033`; un-compiled post-`\end{document}`
notes at lines 2082–2168 are excluded).

Every entry below documents a literal claim in the compiled paper that does not hold as stated
under the paper's stated hypotheses, pairs it with a compiling Lean 4 counterexample on genuine
mathematical carriers inside `namespace Papers.arxiv_2112_12806`, and points to the repaired
formalization proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Completeness and separability of literal $\Omega_{\mathfrak{s}}^T$ ((15)–(16), `main.tex` L451–465, L1324–1352)

- **Compiled claim**: For $T \ge 0$ and $\mathfrak{s} > 0$, the literal trajectory space
  (15),
  $$\Omega_{\mathfrak{s}}^T = \bigl\{ \gamma \in C_b^1((-\infty, T]; \mathbb{R}^d) \cap C_{\mathfrak{s}}((-\infty, T]; \mathbb{R}^d) : \dot\gamma|_{[0, T]} \in C_{2\mathfrak{s}}([0, T]; \mathbb{R}^d) \bigr\},$$
  equipped with the norm (16),
  $$\lVert \gamma \rVert_{\Omega_{\mathfrak{s}}^T} := \lVert \gamma \rVert_{L^\infty(-\infty, T)} + \lVert \dot\gamma \rVert_{L^\infty(0, T)},$$
  is asserted to yield completeness of $\mathcal{P}(\Omega_{\mathfrak{s}}^T)$ under $\mathcal{W}_T$
  (`main.tex` L1352) for the Banach contraction argument in Lemma 15 (`main.tex` L1797).
- **Note**:
  1. Because (16) omits $\lVert \dot\gamma \rVert_{L^\infty(-\infty, 0)}$, a sequence of
     smooth trajectories in $\Omega_{\mathfrak{s}}^T$ can be Cauchy in
     $\lVert \cdot \rVert_{\Omega_{\mathfrak{s}}^T}$ while developing a non-differentiable corner at
     $t = -1 < 0$, so its uniform limit fails to lie in $\Omega_{\mathfrak{s}}^T$.
  2. Because $C_b^1((-\infty, T]; \mathbb{R}^d)$ imposes no asymptotic decay on $\dot\gamma(t)$ as
     $t \to -\infty$, $\Omega_{\mathfrak{s}}^T$ contains a continuum family indexed by
     $\mathbb{N} \to \mathrm{Bool}$ whose distinct members stay separated by at least
     $\mathfrak{s}/\pi > 0$ in $L^\infty(-\infty, T)$, so neither $\Omega_{\mathfrak{s}}^T$ nor
     $\mathcal{P}_1(\Omega_{\mathfrak{s}}^T)$ is separable under (16).
- **Lean counterexamples** (`Papers/arxiv_2112_12806/PathSpaceErrata.lean`):
  - `Papers.arxiv_2112_12806.literal_omega_not_complete`: for all $T \ge 0$, $\mathfrak{s} > 0$,
    and $d > 0$, constructs smooth regularized absolute-value trajectories in `InLiteralOmega s T`
    that are uniformly Cauchy in
    $\lVert \gamma_m - \gamma_n \rVert_{L^\infty(-\infty, T]} + \lVert \dot\gamma_m - \dot\gamma_n \rVert_{L^\infty(0, T]}$
    whose uniform limit has distinct left/right slopes at $t = -1$ and is not in
    `InLiteralOmega s T`.
  - `Papers.arxiv_2112_12806.literal_omega_not_separable`: constructs an injection from
    `ℕ → Bool` into `InLiteralOmega s T` with pairwise $L^\infty(-\infty, T]$ distance at least
    $\mathfrak{s}/\pi$, giving a counterexample to any countable $\mathfrak{s}/(2\pi)$-dense sequence.
  - `Papers.arxiv_2112_12806.repPathSpace_not_separable`: shows that even after enforcing the
    global $2\mathfrak{s}$-Lipschitz velocity condition and the full $W^{1,\infty}(-\infty, T]$
    metric, `RepPathSpace s T d` remains genuinely non-separable for $\mathfrak{s} > 0, d > 0$
    because bounded persistent oscillations as $t \to -\infty$ are retained.
- **Repaired formalization** (`Papers/arxiv_2112_12806/PathSpace.lean`, `WassersteinPath.lean`):
  `RepPathSpace s T d` models paths directly on $(-\infty, T]$ inside
  `BoundedPath T d × BoundedPath T d` (`BoundedContinuousFunction (Set.Iic T) (EuclideanSpace ℝ (Fin d))`),
  imposing no asymptotic limit or velocity decay as $t \to -\infty$ (retaining persistent
  oscillations, witnessed by `RepPathSpace.sinWitness`), together with the mathematically
  necessary repairs: global $2\mathfrak{s}$-Lipschitz continuity of $\dot\gamma$ on all of
  $(-\infty, T]$ (rather than on $[0, T]$ alone) and the full $W^{1,\infty}(-\infty, T]$ metric
  $\lVert \gamma_1 - \gamma_2 \rVert_{L^\infty(-\infty, T]} + \lVert \dot\gamma_1 - \dot\gamma_2 \rVert_{L^\infty(-\infty, T]}$.
  `exists_repPathSpace_iff_inLiteralOmega_and_vel_lip` characterizes `RepPathSpace s T d` as
  `InLiteralOmega s T` plus global $2\mathfrak{s}$-Lipschitz velocity on $(-\infty, T]$.
  `CompleteSpace (RepPathSpace s T d)` holds unconditionally. On this complete (non-separable)
  path space, `BorelWT s T d` models all finite-first-moment Borel probability laws (including
  the unconditional Lemma 13 displacement bounds `BorelWT.wDist_map_le_sup` and
  `BorelWT.wDist_map_le_iSup`), while `WT s T d` restricts to tight (equivalently
  separably-supported, `hasSeparableSupport_iff_isTightMeasureSet`) finite-first-moment Borel
  probability laws so that `CompleteSpace (WT s T d)`, optimal couplings
  (`WT.exists_isOptimalCoupling`), and closed complete initial-datum fibers `ICFiber` hold.

---

### 2. Missing monotonicity of $\psi$ in Theorem 2 (`main.tex` L392–406)

- **Compiled claim**: Theorem 2 assumes only that $0 \le \psi \le 1$ is uniformly
  Lipschitz on $[0, \infty)$, $\mathbf{v}^0$ is constant on $(-\infty, 0]$ with
  $\max_{i} \lvert v_i^0 \rvert \le \mathfrak{s}$, and (12) holds:
  $$\psi\bigl(d_{\mathbf{x}}(0) + d_{\mathbf{v}}(0)/\eta\bigr) > \eta$$
  for some $\eta > 0$, and concludes existence of $\mathfrak{c}^\ast > \mathfrak{s}$ such that
  every solution with $\mathfrak{c} \ge \mathfrak{c}^\ast$ exhibits asymptotic flocking.
- **Note**: The proof in Section 4 (`main.tex` L963–969) assumes $\psi$ is nonincreasing (or
  replaces $\psi$ by its nonincreasing rearrangement $\Psi(u) = \inf_{s \in [0, u]} \psi(s)$). When
  $\psi$ is nonmonotone, (12) at a single point $d_{\mathbf{x}}(0) + d_{\mathbf{v}}(0)/\eta$
  does not control $\Psi$, and literal Theorem 2 fails for arbitrarily large
  $\mathfrak{c} \ge 100$: agents can pass through the interaction peak, enter the region where
  $\psi = 0$, and separate linearly forever.
- **Lean counterexample** (`Papers/arxiv_2112_12806/SectionErrata.lean`):
  - `Papers.arxiv_2112_12806.thm_flocking_counterexample_nonmonotone`: constructs the $5$-Lipschitz
    influence function $\psi(r) = \frac{1}{2}\max(0, 1 - 10\lvert r - 9\rvert)$ ($0 \le \psi \le 1$)
    and $2$-particle constant-velocity initial data with $d_{\mathbf{x}}(0) = 1$,
    $d_{\mathbf{v}}(0) = 2$, and $\eta = 1/4$ satisfying $\psi(1 + 2 / (1/4)) = \psi(9) = 1/2 > 1/4$,
    yet for every $\mathfrak{c} \ge 100$, the unique global solution (`existsUnique_globalDiscreteSol`
    from `DiscreteExistence.lean`) satisfies $d_{\mathbf{x}}(t) \ge 9.28 + 1.2(t - 4.3)$ for all
    $t \ge 4.3$ and violates `IsAsymptoticFlocking`.
- **Repaired formalization** (`Papers/arxiv_2112_12806/FlockingTheorem.lean`):
  Both `flocking_of_constant_ic` / `existsUnique_globalSol_and_flocking` (adding `AntitoneOn ψ (Ici 0)`)
  and `flocking_of_constant_ic_rearrangement` / `existsUnique_globalSol_and_flocking_rearrangement`
  (assuming (12) for `nonincreasingRearrangement ψ`) are proved in full.

---

### 3. Missing monotonicity of $\psi$ in Proposition 1 (`main.tex` L416–423)

- **Compiled claim**: Proposition 1 states that if an influence function $\psi$
  satisfies (13),
  $$\liminf_{s \to \infty} \frac{\psi(s)}{s^\alpha} > 0$$
  for some $\alpha > -1$, then for any $d_{\mathbf{x}}(0), d_{\mathbf{v}}(0) \ge 0$ there exists
  $\eta > 0$ such that (12) holds ($\psi(d_{\mathbf{x}}(0) + d_{\mathbf{v}}(0)/\eta) > \eta$).
- **Note**: The proof (`main.tex` L1302–1303) invokes monotonicity of $\psi$ (or replacement by
  $\Psi$). Without monotonicity, $\psi$ can vanish at $r = 0$ while satisfying (13)
  at $\infty$, violating (12) when $d_{\mathbf{x}}(0) = d_{\mathbf{v}}(0) = 0$.
- **Lean counterexample** (`Papers/arxiv_2112_12806/SectionErrata.lean`):
  - `Papers.arxiv_2112_12806.corr_CS_counterexample_nonmonotone`: constructs $\psi(r) = \min(r, 1)$
    satisfying `IsInfluenceFn ψ 1` and $\lim_{r \to \infty} \psi(r) / r^0 = 1 > 0$ ($\alpha = 0 > -1$),
    for which zero initial diameters $d_{\mathbf{x}}(0) = d_{\mathbf{v}}(0) = 0$ admit no $\eta > 0$
    with $\eta < \psi(0) = 0$.
- **Repaired formalization** (`Papers/arxiv_2112_12806/FlockingTheorem.lean`):
  Proved both under `AntitoneOn ψ (Ici 0)` (`exists_eta_of_liminf_pos`) and for
  `nonincreasingRearrangement ψ` (`exists_eta_of_liminf_pos_rearrangement`).

---

### 4. Literal $L^\infty(0, t)$ norms in Lemma 10 ((71)–(72), `main.tex` L1427–1441)

- **Compiled claim**: For $\gamma, \xi \in \Omega_{\mathfrak{s}}^T$, $x, y \in \mathbb{R}^d$, and
  $t \in [0, T]$, Lemma 10 states
  $$\lvert \Gamma_{t, x}[\gamma] - \Gamma_{t, y}[\xi] \rvert \le \frac{\mathfrak{c}}{\mathfrak{c} - \mathfrak{s}} \bigl( \lVert \gamma - \xi \rVert_{L^\infty(0, t)} + \mathfrak{s}\mathfrak{c}^{-1} \lvert x - y \rvert \bigr),$$
  $$\lvert \Pi_{t, x}[\gamma] - \Pi_{t, y}[\xi] \rvert \le \lVert \dot\gamma - \dot\xi \rVert_{L^\infty(0, t)} + \frac{2\mathfrak{s}}{\mathfrak{c} - \mathfrak{s}} \bigl( \lVert \gamma - \xi \rVert_{L^\infty(0, t)} + \lvert x - y \rvert \bigr).$$
- **Note**: Even when $t \in [0, T]$, the retarded evaluation time $t - \tau_{t, x}[\gamma]$
  can lie in $(-\infty, 0)$ (e.g., when $t = 0$ and $x \ne \gamma(0)$). Consequently, two paths
  coinciding identically on $[0, T]$ (with $x = y$) have zero $L^\infty(0, t)$ right-hand sides in
  (71) and (72) while $\Gamma_{0, x}[\gamma] \ne \Gamma_{0, x}[\xi]$ and
  $\Pi_{0, x}[\gamma] \ne \Pi_{0, x}[\xi]$. Likewise, the proof at L1491–1494 requires
  $2\mathfrak{s}$-Lipschitz continuity of $\dot\xi$ across $(-\infty, t]$, not merely on $[0, T]$.
- **Lean counterexample** (`Papers/arxiv_2112_12806/SectionErrata.lean`):
  - `Papers.arxiv_2112_12806.lem_gamma_gamma_Linfty_zero_t_counterexample`: exhibits smooth paths
    $\gamma, \xi \in \text{RepPathSpace}\; 1\; 1\; 1$ agreeing identically on $[0, 1]$ with $x = y$
    such that $0 < \lVert \text{mfGamma}\; 2\; 0\; x\; \gamma - \text{mfGamma}\; 2\; 0\; x\; \xi \rVert$
    and $0 < \lVert \text{mfPi}\; 2\; 0\; x\; \gamma - \text{mfPi}\; 2\; 0\; x\; \xi \rVert$.
- **Repaired formalization** (`Papers/arxiv_2112_12806/MeanFieldChar.lean`):
  `norm_mfGamma_sub_le` and `norm_mfPi_sub_le` use the $(-\infty, t]$-restricted `RepPathSpace.restr`
  distances `dist (γ.restr ht).posMap (ξ.restr ht).posMap` and
  `dist (γ.restr ht).velMap (ξ.restr ht).velMap` together with global $2\mathfrak{s}$-Lipschitz
  regularity of $\dot\xi$ on $(-\infty, T]$.

---

### 5. Literal Lemma 11 under the literal $T = 0$ norm (16) (`main.tex` L463–464, L1502–1597)

- **Compiled claim**: At $T = 0$, the paper explicitly states (`main.tex` L463–464) that
  (16) reduces to $\lVert \gamma \rVert_{\Omega_{\mathfrak{s}}^0} = \lVert \gamma \rVert_{L^\infty(-\infty, 0)}$,
  and Lemma 11 claims a constant $L_Z^T > 0$ such that
  $$\lVert Z[\nu] (\eta_0) - Z[\nu] (\xi_0) \rVert_{\Omega_{\mathfrak{s}}^T} \le L_Z^T \lVert \eta_0 - \xi_0 \rVert_{\Omega_{\mathfrak{s}}^0} \qquad \text{for all } \eta_0, \xi_0 \in \Omega_{\mathfrak{s}}^0,$$
  with the proof (`main.tex` L1518–1597) concluding $\lVert v - w \rVert_{L^\infty(0, T)} \le K_T \lvert x(0) - y(0) \rvert$.
- **Note**: In (69), $v(t) = \dot\eta_0(0) + \int_0^t F_s[\nu] (x(s), v(s)) \, \mathrm{d}s$
  depends directly on the initial velocity $\dot\eta_0(0)$. Because the literal $\Omega_{\mathfrak{s}}^0$
  norm $\lVert \cdot \rVert_{L^\infty(-\infty, 0)}$ omits velocity norms on $(-\infty, 0]$, initial
  histories with $\eta_0 = 0$ and high-frequency oscillations $\xi_{0, k}(t) = \frac{1}{k+1}\sin((k+1)t)e_0$
  converge to $0$ in $L^\infty(-\infty, 0)$ while their characteristic derivatives on $[0, 1]$ (even for
  $\psi \equiv 0$) stay separated by $1$.
- **Lean counterexample** (`Papers/arxiv_2112_12806/SectionErrata.lean`):
  - `Papers.arxiv_2112_12806.lem_LipschZ_literal_norm_counterexample`: exhibits $\eta_0 = 0$ and
    $\xi_{0, k}$ in `InLiteralOmega 1 0` with $\lVert \xi_{0, k} - \eta_0 \rVert_{L^\infty(-\infty, 0)} \le \frac{1}{k + 1}$,
    whose $\psi \equiv 0$ characteristic trajectories $Z_{\xi, k}, Z_\eta \in \text{InLiteralOmega}\; 1\; 1$
    solve (68)–(69) with $\lVert (Z_{\xi, k})'(t) - Z_\eta'(t) \rVert = 1$ on
    $[0, 1]$, disproving existence of any Lipschitz constant $L$.
- **Repaired formalization** (`Papers/arxiv_2112_12806/MeanFieldChar.lean`):
  On `RepPathSpace s 0 d`, the metric includes both $\lVert \eta_0 - \xi_0 \rVert_{L^\infty(-\infty, 0]}$
  and $\lVert \dot\eta_0 - \dot\xi_0 \rVert_{L^\infty(-\infty, 0]}$, and `charLipConst` /
  `lipschitzWith_charMap` include the initial velocity discrepancy in the Grönwall bound.

## Source & Attribution

- **Title**: *Cucker-Smale model with finite speed of information propagation: well-posedness, flocking and mean-field limit*
- **Author(s)**: Jan Haskovec
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2112.12806v1 (`arXiv:2112.12806v1`); DOI: https://doi.org/10.3934/krm.2022033; Kinetic and Related Models
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text formalized**: `main.tex` lines 1–2081 up to `\end{document}` (`arXiv:2112.12806v1`, DOI `10.3934/krm.2022033`). Post-`\end{document}` obsolete draft fragments at lines 2082–2168 are excluded.
- **Statement discrepancies and repairs**: Five literal claims in `main.tex` do not hold verbatim under the stated hypotheses:
  1. Completeness and separability of literal $\Omega_{\mathfrak{s}}^T$ under the norm (16) (`main.tex` L451–465, L1352);
  2. Flocking (Theorem 2, `main.tex` L392–406) without monotonicity or nonincreasing rearrangement of $\psi$;
  3. The power-law tail criterion (Proposition 1, `main.tex` L416–423) without monotonicity or nonincreasing rearrangement of $\psi$;
  4. The $L^\infty(0, t)$ delayed-evaluation bounds in Lemma 10 (`main.tex` L1427–1441);
  5. Lipschitz continuity of $Z[\nu]$ under the literal $T = 0$ norm (16) omitting $\lVert \dot\gamma \rVert_{L^\infty(-\infty, 0)}$ (`main.tex` L463–464, L1502–1597).
  Each is paired with a compiling counterexample on genuine mathematical carriers in [`PathSpaceErrata.lean`](Papers/arxiv_2112_12806/PathSpaceErrata.lean) and [`SectionErrata.lean`](Papers/arxiv_2112_12806/SectionErrata.lean) (see [Formalization Notes](#formalization-notes)), and the amended statements are proved in full.

## Proof Adaptation Notes

- **Continuous non-Lipschitz initial velocities in Lemma 3 (`main.tex` L818)**: When $s - \tau_{ij}^\eta(s) \le 0$, the proof in `main.tex` invokes $2\mathfrak{m}$-Lipschitz continuity of $\omega_j$ at past times where $\omega_j = v_j^0$ is only assumed continuous in $\mathbb{V}_{\mathfrak{s}}^0$. [`PicardDelaySub.lean`](Papers/arxiv_2112_12806/PicardDelaySub.lean) (`integral_delayed_vel_ic`) establishes bi-Lipschitz invertibility and a retarded-time Doppler change of variables $u = r - \tau_{ij}(r)$ that eliminates Lipschitz assumptions on $v_j^0$ while preserving the exact statement of Lemma 3.
- **Exponential rate factor in the proof of Lemma 14 (`main.tex` L1759)**: Integrating the Grönwall rate over $[0, t]$ yields an outer factor $t$ inside the exponential of $\bar{r}(t)$ omitted in the displayed formula for $\bar{r}(t)$; `zGronwallBarRate` ([`MeanFieldWellPosed.lean`](Papers/arxiv_2112_12806/MeanFieldWellPosed.lean)) uses the corrected exponent $(2\mathfrak{s}(\mathfrak{c} - \mathfrak{s})^{-1}(\mathfrak{c}L_\psi + 1) t + 1) t$.
- **Characteristic ODE construction in Lemma 9 (`main.tex` L1387–1424)**: Instead of differentiating $t \mapsto \lvert v(t) \rvert$, [`MeanFieldChar.lean`](Papers/arxiv_2112_12806/MeanFieldChar.lean) builds `charMap` by applying Picard–Lindelöf (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) to a radially retracted vector field (`TauCeti.radialRetraction`) and proving the a priori invariant $\lVert v(t) \rVert \le \mathfrak{s}$ directly.
- **Discrete-to-mean-field error in Corollary 1 (`main.tex` L560–589)**: Resolves the typographical $\rho^N$ / $\rho_N$ / $\rho$ notation and proves the explicit $O(1/N)$ stability bound `dist_empirical_meanFieldSol_le` bridging the $(N-1)^{-1}$-normalized discrete force and $N^{-1}$-normalized empirical mean-field force without time rescaling.
- **Weak transport and Fokker–Planck non-closure (Section 5 Fokker–Planck discussion, `main.tex` L1856–1910)**: Proves both the rigorous weak transport equation for $g_t = (X_t, V_t)\#\rho$ (`hasDerivWithinAt_integral_phaseSpaceMarginal`) and an explicit two-law counterexample (`fokker_planck_nonclosure`) showing distinct mean-field solutions with identical $g_0$ yet distinct $F_0[\rho] (0, 0)$ and distinct $g_t$ for some $t \in (0, 1]$.

## Module Map

- [`Defs.lean`](Papers/arxiv_2112_12806/Defs.lean): `IsInfluenceFn`, `nonincreasingRearrangement`, `stateDelayEq`, `posDiam`, `velDiam`, `velRadius`, `InVelSpace`, `IsCompatibleIC`, `IsDiscreteSolOn`, `IsDiscreteGlobalSol`, `cutoffHorizon`, `IsAsymptoticFlocking`.
- [`DelayEquation.lean`](Papers/arxiv_2112_12806/DelayEquation.lean): `existsUnique_stateDelayEq`, `delayTime`, `delayTime_le_posDiam_div`, `sub_delayTime_ge_neg_cutoffHorizon`, delay Lipschitz/continuity/locality, and `delayTime_witness_nondegenerate`.
- [`PathSpace.lean`](Papers/arxiv_2112_12806/PathSpace.lean): Complete bounded $C^1$ path space `RepPathSpace s T d`, `BoundedPath`, `IsRepPath`, `measurable_edist_repPathSpace`, `RepPathSpace.sinWitness`, `RepPathSpace.bumpWitness`, `RepPathSpace.restr`, `RepPathSpace.initRestr`, `RepPathSpace.extendFromZero`, `RepPathSpace.extendConstVel`, `RepPathSpace.extendConstVelFrom`, and `ext_of_Iic`.
- [`WassersteinPath.lean`](Papers/arxiv_2112_12806/WassersteinPath.lean): `BorelWT s T d`, `HasSeparableSupport`, `hasSeparableSupport_iff_isTightMeasureSet`, `WT s T d`, `WT.exists_isOptimalCoupling`, `WT.mapMeas`, `WT.hasFiniteMoment_map_of_dist_le`, `WT.wassersteinEDist_map_le_ofReal_sup`, `WT.wassersteinDist_map_le_sup`, `WT.wassersteinDist_map_le_iSup`, `WT.dist_map_le_sup`, `WT.dist_map_le_iSup`, `WT.dist_map_le_sup_of_lipschitz`, `WT.restrPush`, `WT.empirical`, `BorelICFiber`, and `ICFiber`.
- [`PathSpaceErrata.lean`](Papers/arxiv_2112_12806/PathSpaceErrata.lean): `InLiteralOmega`, `RepPathSpace.inLiteralOmega`, `exists_repPathSpace_iff_inLiteralOmega_and_vel_lip`, `literal_omega_not_complete`, `literal_omega_not_separable`, and `repPathSpace_not_separable`.
- [`MeanFieldChar.lean`](Papers/arxiv_2112_12806/MeanFieldChar.lean): `mfGamma`, `mfPi`, `mfForce`, `norm_mfGamma_sub_le`, `norm_mfPi_sub_le`, `IsMeanFieldChar`, `existsUnique_meanFieldChar`, `charMap`, `charLipConst`, `lipschitzWith_charMap`, `charPush`, and `dist_charPush_right_le`.
- [`SectionErrata.lean`](Papers/arxiv_2112_12806/SectionErrata.lean): `thm_flocking_counterexample_nonmonotone`, `corr_CS_counterexample_nonmonotone`, `lem_gamma_gamma_Linfty_zero_t_counterexample`, and `lem_LipschZ_literal_norm_counterexample`.
- [`MeanFieldWellPosed.lean`](Papers/arxiv_2112_12806/MeanFieldWellPosed.lean): `zGronwallBarRate`, `zGronwallRate`, `dist_charPush_left_le_integral`, `dist_charPush_left_le`, `dist_charPush_left_le_of_restrPush_eq`, `contractingWith_charPush_on_icFiber`, `IsMeanFieldSol`, `existsUnique_meanFieldSol`, `meanFieldSol`, and `restrPush_meanFieldSol`.
- [`FlockingEstimates.lean`](Papers/arxiv_2112_12806/FlockingEstimates.lean): `psiMin`, `velDelayDefect`, `maxDelay`, `velDiam_lipschitzOnWith`, `ae_hasDerivAt_velDiam_le`, `velDelayDefect_le`, `exp_decay_of_algebraic_conditions_rearrangement`, and `exp_decay_of_algebraic_conditions`.
- [`PicardOperator.lean`](Papers/arxiv_2112_12806/PicardOperator.lean): `localPicardTime`, `VelMap`, `velBall`, `extPos`, `extVel`, `picardOp`, and `picardOp_mapsTo`.
- [`PicardDelaySub.lean`](Papers/arxiv_2112_12806/PicardDelaySub.lean): Bi-Lipschitz invertibility and Doppler Jacobian change of variables (`integral_delayed_vel_ic`).
- [`PicardContraction.lean`](Papers/arxiv_2112_12806/PicardContraction.lean): `picardOp_dist_le`, `contractingWith_picardOp`, `isDiscreteSolOn_vel_lip`, `exists_localDiscreteSol`, `eqOn_of_isDiscreteSolOn_short`, and `existsUnique_localDiscreteSol`.
- [`DiscreteExistence.lean`](Papers/arxiv_2112_12806/DiscreteExistence.lean): `norm_vel_le_of_isDiscreteSolOn`, `velRadius_le_of_isDiscreteGlobalSol`, `eqOn_of_isDiscreteSolOn`, `existsUnique_globalDiscreteSol`, `globalDiscretePos`, `globalDiscreteVel`, `discreteSol_cutoffHorizon_bound`, and `discreteSol_eq_of_ic_eqOn_cutoffHorizon`.
- [`FlockingTheorem.lean`](Papers/arxiv_2112_12806/FlockingTheorem.lean): `flockingSigma`, `flockingEps`, `flockingKappa`, `criticalFlockingSpeed`, `criticalSpeed_algebraic_conditions`, `flocking_of_constant_ic`, `existsUnique_globalSol_and_flocking`, `flocking_of_constant_ic_rearrangement`, `existsUnique_globalSol_and_flocking_rearrangement`, `pos_ereal_liminf_div_rpow_iff`, `exists_eta_of_liminf_pos`, `exists_eta_of_liminf_pos_rearrangement`, and `csInfluence` theorems.
- [`MeanFieldStability.lean`](Papers/arxiv_2112_12806/MeanFieldStability.lean): `stabilityConst`, `dist_meanFieldSol_le`, `dist_of_isMeanFieldSol_le`, `discreteTrajToRepPath`, `mfForce_empirical`, `particleErrorConst`, `dist_empirical_meanFieldSol_le`, `tendsto_empirical_meanFieldSol`, `phaseSpaceEval`, `phaseSpaceMarginal`, `hasDerivWithinAt_integral_phaseSpaceMarginal`, and `fokker_planck_nonclosure`.

## Fidelity Audit Table

| Source item (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1, (8)–(9) (`main.tex:269-279`) | `posDiam`, `velDiam`, `IsAsymptoticFlocking` (`Defs.lean`) | Source defines spatial and velocity diameters `d_x(t)`, `d_v(t)` over `i ∈ [N]` and asymptotic flocking for `t ≥ 0`; Lean parametrizes `{N d : ℕ}` and `Fin N → ℝ → EuclideanSpace ℝ (Fin d)` with `Tendsto (velDiam v) atTop (𝓝 0)` and `BddAbove ((posDiam x) '' Ici 0)`. | Exact equivalence via `isAsymptoticFlocking_iff_exists_bound`: uniform upper bound on `posDiam x t` for `t ≥ 0` and limit `0` of `velDiam v t` as `t → ∞`. | `EuclideanSpace ℝ (Fin d)`, `Finset.univ.sup` in `ℝ≥0` coerced to `ℝ`, `Filter.Tendsto`, `BddAbove`. | `Finset.univ.sup` in `ℝ≥0` prevents junk infinities at `N = 0`; `exists_eq_posDiam` and `exists_eq_velDiam` verify attainment for `N > 0`; all standard typeclasses infer automatically. | FAITHFUL |
| Theorem 1, (11) (`main.tex:365-377`) | `exists_discreteSolOn`, `existsUnique_globalDiscreteSol`, `globalDiscretePos`, `globalDiscreteVel`, `isDiscreteGlobalSol_globalDiscrete`, `globalDiscreteVel_lip`, `cutoffHorizon`, `discreteSol_cutoffHorizon_bound`, `discreteSol_eq_of_ic_eqOn_cutoffHorizon` (`Defs.lean`, `DiscreteExistence.lean`) | Source fixes `IsInfluenceFn ψ Lψ`, `0 < s < c`, `v₀ ∈ V_s^0`, compatible `x₀`; Lean proves the global existence/uniqueness theorem under `0 ≤ s` (`hs0 : 0 ≤ s`), `hsc : s < c`, `hic : IsCompatibleIC x₀ v₀`, `hv₀ : InVelSpace s 0 v₀`. | Matches global unique solvability of (3)–(7) in `InVelSpace s T` (`inVelSpace_of_isDiscreteGlobalSol`) and past-horizon dependence strictly on `[-cutoffHorizon c s (posDiam x₀ 0) T, 0]` (`discreteSol_eq_of_ic_eqOn_cutoffHorizon`). | `EuclideanSpace ℝ (Fin d)`, `IsDiscreteSolOn`, `IsDiscreteGlobalSol`, `InVelSpace`, `IsCompatibleIC`, `cutoffHorizon`. | Generalizes `0 < s` to `0 ≤ s`; handles `N = 0, 1` without `(N - 1)⁻¹` totalization leakage; `0 < c - s` guarded throughout; non-degeneracy witnessed by `delayTime_witness_nondegenerate` and `thm_flocking_counterexample_nonmonotone` solutions. | GENERALIZES |
| Theorem 2, (12) (`main.tex:392-406`) | `flocking_of_constant_ic`, `existsUnique_globalSol_and_flocking`, `flocking_of_constant_ic_rearrangement`, `existsUnique_globalSol_and_flocking_rearrangement` (`FlockingTheorem.lean`); `thm_flocking_counterexample_nonmonotone` (`SectionErrata.lean`) | Literal source omits monotonicity of `ψ` in the statement (`main.tex:392-406`) while assuming it in Section 4 (`main.tex:963-969`). Lean repairs via either `hanti : AntitoneOn ψ (Ici 0)` or `h_ass : η < nonincreasingRearrangement ψ (posDiam x₀ 0 + velDiam v₀ 0 / η)`, keeping `hs : 0 < s`, `hη : 0 < η`, `hic`, constant `v₀` on `(-∞, 0]`, `‖v₀ i 0‖ ≤ s`. | Existence of explicit `c_star > s` (`criticalFlockingSpeed`) such that for all `c ≥ c_star`, unique global solutions satisfy exponential velocity alignment `velDiam v t < σ * exp (-η * t)`, `posDiam x t ≤ dx0 + σ / η`, and `IsAsymptoticFlocking x v`. Counterexample shows literal theorem fails for `c ≥ 100` without monotonicity. | `EuclideanSpace ℝ (Fin d)`, `nonincreasingRearrangement`, `criticalFlockingSpeed`, `flockingSigma`, `IsDiscreteGlobalSol`, `IsAsymptoticFlocking`. | Guarded `c - s > 0`, `η > 0`, `4 * max Lψ 1 > 0`; `N ≤ 1` vs `2 ≤ N` handled cleanly; literal claim disproved on nonmonotone 5-Lipschitz `counterPsi` in 1D with `2` particles (`thm_flocking_counterexample_nonmonotone`). | SOURCE_NOTE_REPAIRED (with counterexample in README.md `## Formalization Notes`) |
| Proposition 1, (13)–(14) (`main.tex:416-423, 433-439`) | `pos_ereal_liminf_div_rpow_iff`, `exists_eta_of_liminf_pos`, `exists_eta_of_liminf_pos_rearrangement`, `csInfluence`, `antitoneOn_csInfluence`, `isInfluenceFn_csInfluence`, `csInfluence_liminf_pos_iff`, `csInfluence_forall_exists_eta_iff`, `csInfluence_unconditional_flocking` (`FlockingTheorem.lean`); `corr_CS_counterexample_nonmonotone` (`SectionErrata.lean`) | Literal proposition omits monotonicity of `ψ` in its statement. Lean repairs using `hanti : AntitoneOn ψ (Ici 0)` or `nonincreasingRearrangement ψ`, with `hα : -1 < α`, `EReal`-valued `0 < Filter.liminf`, and `dx0, dv0 ≥ 0`. | Existence of `η > 0` satisfying (12); for `ψ(r) = (1 + r^2)^(-β)` (`csInfluence β`), proves exact equivalence of (13) and (12) with `β < 1/2` and unconditional flocking above `c_star`. Counterexample `min r 1` disproves nonmonotone literal claim. | `EReal`, `Filter.liminf`, `Real.rpow`, `IsInfluenceFn`, `nonincreasingRearrangement`, `csInfluence`. | `EReal` avoids totalized `ℝ`-valued `liminf` pathologies (such as `liminf = +∞`); `0 < r` and `0 < η` strictly maintained; `csInfluence` proves sharpness at `β = 1/2` (`csInfluence_forall_exists_eta_iff`). | SOURCE_NOTE_REPAIRED (with counterexample in README.md `## Formalization Notes`) |
| (15)–(16), (24), (26), and $\mathcal{P}_{\mathfrak{s}}^T[\rho^0]$ (`main.tex:449-533, 1324-1352, 1778-1781`) | `IsRepPath`, `RepPathSpace`, `RepPathSpace.initRestr`, `BorelWT`, `HasSeparableSupport`, `hasSeparableSupport_iff_isTightMeasureSet`, `WT`, `ICFiber` (`PathSpace.lean`, `WassersteinPath.lean`); `InLiteralOmega`, `RepPathSpace.inLiteralOmega`, `exists_repPathSpace_iff_inLiteralOmega_and_vel_lip`, `literal_omega_not_complete`, `literal_omega_not_separable`, `repPathSpace_not_separable` (`PathSpaceErrata.lean`) | Literal (15) and (16) omit `‖γ'‖_{L^∞(-∞, 0)}` and global `2s`-Lipschitz velocity on `(-∞, 0]`, failing completeness (`main.tex:1352`) and separability. | `RepPathSpace s T d` models paths directly on `(-∞, T]` in `BoundedPath T d × BoundedPath T d` without asymptotic decay at `-∞`, imposing global `2s`-Lipschitz `γ'` on `(-∞, T]` and the full `L^∞(-∞, T]` position + velocity metric (`CompleteSpace`, `BorelSpace`, `measurable_edist_repPathSpace`), characterized exactly by `exists_repPathSpace_iff_inLiteralOmega_and_vel_lip`. `BorelWT s T d` holds all finite-first-moment Borel laws; `WT s T d` restricts to tight/separably-supported laws (`HasSeparableSupport`, `CompleteSpace`, `WT.exists_isOptimalCoupling`). | `BoundedContinuousFunction (Set.Iic T) (EuclideanSpace ℝ (Fin d))`, `TauCeti.WassersteinSpace`, `HasSeparableSupport`, `TauCeti.Probability.empiricalMeasureOfFintype`. | Non-degeneracy witnessed by `RepPathSpace.sinWitness`, `RepPathSpace.bumpWitness` (`bumpWitness_nonconst`), and `WT.nonempty_of_nonneg`; both literal discrepancies and genuine non-separability of `RepPathSpace` proved in `PathSpaceErrata.lean`. | SOURCE_NOTE_REPAIRED (with counterexample in README.md `## Formalization Notes`) |
| Theorem 3 (`main.tex:520-524`) | `IsMeanFieldSol`, `isMeanFieldSol_restrPush`, `existsUnique_meanFieldSol`, `meanFieldSol`, `restrPush_meanFieldSol` (`MeanFieldWellPosed.lean`) | Source fixes `T > 0`, `s < c`, `ρ^0 ∈ P(Ω_s^0)`; Lean generalizes `T > 0` to `hT : 0 ≤ T` on `RepPathSpace`/`WT` (`hψ : IsInfluenceFn ψ Lψ`, `hsc : s < c`, `ρ₀ : WT s 0 d`), where `RepPathSpace` imposes global `2s`-Lipschitz `γ'` on `(-∞, T]` and the `L^∞(-∞, T]` velocity metric without `-∞` decay, and `WT` models tight/separably-supported finite-first-moment laws (Note 1). | Unique tight probability measure `ρ : WT s T d` in `ICFiber hT ρ₀` satisfying `charPush hψ hsc hT ρ ρ₀ = ρ`, with time consistency `WT.restrPush ht (meanFieldSol ...) = meanFieldSol ...`. | `WT`, `ICFiber`, `charPush`, `charMap`, `IsMeanFieldSol`, `ContractingWith.exists_fixedPoint'`. | `hT : 0 ≤ T` handles `T = 0` via `isMeanFieldSol_zero`; `0 ≤ s` extracted from `Measure.nonempty_of_neZero ρ₀.toMeasure`; formulated on repaired `RepPathSpace`/`WT` (Note 1: global `2s`-Lipschitz `γ'` on `(-∞, T]`, no `-∞` decay, tight finite-first-moment laws); zero `sorry`, standard Lean axioms. | GENERALIZES (`T ≥ 0`; on repaired `RepPathSpace`/`WT`, see Note 1) |
| Theorem 4 / Theorem 5, (27) (`main.tex:536-544, 1819-1827`) | `charLipConst_mono`, `stabilityConst`, `stabilityConst_pos`, `dist_meanFieldSol_le`, `dist_of_isMeanFieldSol_le` (`MeanFieldStability.lean`) | Source fixes `T > 0` and `ρ^0, ν^0 ∈ P(Ω_s^0)`; Lean assumes `hψ : IsInfluenceFn ψ Lψ`, `hsc : s < c`, `hT : 0 ≤ T`, and `ρ₀ ν₀ : WT s 0 d` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | Explicit positive `stabilityConst c s T Lψ` (`> 0`) bounding `dist (meanFieldSol ... ρ₀) (meanFieldSol ... ν₀) ≤ stabilityConst c s T Lψ * dist ρ₀ ν₀`. | `WT`, `meanFieldSol`, `IsMeanFieldSol`, `TauCeti.le_mul_exp_of_le_add_mul_integral`. | `stabilityConst_pos` guarantees `0 < M_T`; `RepPathSpace.extendConstVelFrom` bridges `WT s t d` measures cleanly across `[0, T]`; Grönwall inequality applied on continuous `t ↦ dist (WT.restrPush _ ρ) (WT.restrPush _ ν)`; stated on repaired `RepPathSpace`/`WT` (Note 1). | GENERALIZES (`T ≥ 0`; on repaired `RepPathSpace`/`WT`, see Note 1) |
| Corollary 1 (`main.tex:575-589`) | `WT.dist_empirical_le`, `WT.map_empirical`, `discreteTrajToRepPath`, `mfForce_empirical`, `particleErrorConst`, `dist_empirical_meanFieldSol_le`, `tendsto_empirical_meanFieldSol`, `tendsto_empirical_meanFieldSol_nat`, `tendsto_empirical_nhds_meanFieldSol` (`MeanFieldStability.lean`) | Source takes `ρ^0_N` atomic converging in `W_0` to `ρ^0` and discrete solutions `(x, v)` (`N ≥ 2`); Lean assumes `hψ`, `hsc : s < c`, `hT : 0 ≤ T`, `hN2 : 2 ≤ N`, `γ₀ : Fin N → RepPathSpace s 0 d`, and `IsDiscreteSolOn` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | Proves the explicit quantitative bound `dist ρ_N (meanFieldSol ... ρ₀) ≤ stabilityConst * dist (WT.empirical hN γ₀) ρ₀ + particleErrorConst / N` and both metric and topological convergence as `N → ∞`. | `TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.Probability.empiricalFiniteMeasure`, `WT.empirical`, `discreteTrajToRepPath`, `meanFieldSol`. | Resolves Corollary 1 typo `ρ^N` vs `ρ_N` / `ρ`; explicit `N ≥ 2` and `N > 0` guards avoid `(N - 1)⁻¹` or `N⁻¹` totalization at `N = 0, 1`; direct `O(1/N)` error eliminates unproved time-rescaling gap; operates on repaired `RepPathSpace`/`WT` (Note 1). | FAITHFUL (on repaired `RepPathSpace`/`WT`, see Note 1) |
| Lemma 1, (30) (`main.tex:606-615`) | `existsUnique_stateDelayEq`, `delayTime`, `stateDelayEq_delayTime`, `eq_delayTime_of_stateDelayEq` (`DelayEquation.lean`) | Source assumes `t ∈ ℝ`, `x ∈ C_s((-∞, t]; ℝ^d)` with `s < c`, `z ∈ ℝ^d`; Lean passes `hsc : s < c` and `hx : ∀ u ≤ t, ∀ v ≤ t, ‖x u - x v‖ ≤ s * \lvert u - v \rvert`. | Unique existence of `τ ≥ 0` solving `c * τ = ‖z - x (t - τ)‖`, plus canonical selector `delayTime` and API (`delayTime_nonneg`, `delayTime_self`, `sub_pos_div_le_delayTime`). | `EuclideanSpace ℝ (Fin d)`, `stateDelayEq`, `Classical.choose`. | `lipConst_nonneg_of_Iic` derives `0 ≤ s` from `hx`, ensuring `0 < c` and `0 < c - s`; `delayTime_witness_nondegenerate` exhibits positive explicit delay for `z ≠ x t`. | FAITHFUL |
| Lemma 2, (31) (`main.tex:622-630`) | `delayTime_le_posDiam_div`, `norm_delayed_sub_pos_le`, `norm_delayed_sub_other_le` (`DelayEquation.lean`) | Source assumes `s < c` and `s`-Lipschitz `x_i` on `(-∞, t]`; Lean requires `s`-Lipschitz continuity only on `x j` over `(-∞, t]` (`hsc : s < c`). | Proves `delayTime c (x j) (x i t) t ≤ posDiam x t / (c - s)` and `‖x j (t - τ) - x i t‖ ≤ (c / (c - s)) * posDiam x t`. | `delayTime`, `posDiam`, `EuclideanSpace ℝ (Fin d)`. | Only `j`'s Lipschitz bound is needed; `0 < c - s` prevents division by zero; `posDiam x t` attains `max_{i, j}` on `Fin N`. | GENERALIZES |
| Lemma 3 (`main.tex:652-658`) | `localPicardTime`, `picardOp`, `picardOp_mapsTo`, `integral_delayed_vel_ic`, `picardOp_dist_le`, `contractingWith_picardOp`, `exists_localDiscreteSol`, `eqOn_of_isDiscreteSolOn_short`, `existsUnique_localDiscreteSol` (`PicardOperator.lean`, `PicardDelaySub.lean`, `PicardContraction.lean`) | Source assumes `0 ≤ ψ ≤ 1` `Lψ`-Lipschitz, `0 < s < c`, `v₀ ∈ V_s^0`, compatible `x₀`; Lean generalizes `0 < s` to `0 ≤ s` (`hs0 : 0 ≤ s`, `hsm : s < m`, `hmc : m < c`). | Existence of explicit `T = localPicardTime s m c Lψ > 0` with unique discrete solution on `(-∞, T]` in the `2m`-Lipschitz, `m`-bounded class. | `BoundedContinuousFunction`, `velBall`, `picardOp`, `invSubDelay`, `ContractingWith.exists_fixedPoint'`. | Repairs `main.tex` L818 gap for non-Lipschitz continuous `v₀ ∈ V_s^0` using retarded-time Doppler substitution `integral_delayed_vel_ic` (`c - m > 0`); `N = 0, 1` handled cleanly. | GENERALIZES |
| Lemma 4, (43) (`main.tex:854-862`) | `norm_vel_le_of_isDiscreteSolOn`, `inVelSpace_of_isDiscreteSolOn`, `velRadius_le_of_isDiscreteSolOn`, `velRadius_le_of_isDiscreteGlobalSol`, `inVelSpace_of_isDiscreteGlobalSol` (`DiscreteExistence.lean`) | Source assumes `v₀ ∈ V_s^0` with `s < c` and global solution; Lean states both local (`IsDiscreteSolOn` with `hs0 : 0 ≤ s`, `hv₀ : InVelSpace s 0 v₀`) and global versions without needing `s < c` in the inner barrier proof. | Proves `‖v i t‖ ≤ s` and `velRadius v t ≤ s` for all `t ≤ T` (or all `t : ℝ`), hence `InVelSpace s T v`. | `velRadius`, `InVelSpace`, `IsDiscreteSolOn`, `IsDiscreteGlobalSol`. | Avoids unproved right-derivative sign claims by proving strict inequality `< s + ε * (1 + u)` via `sInf` of first crossing time; works uniformly for `0 ≤ s` and all `N : ℕ`. | GENERALIZES |
| Lemma 5, (48)–(50) (`main.tex:972-985`) | `psiMin`, `velDelayDefect`, `velDiam_lipschitzOnWith`, `ae_hasDerivAt_velDiam_le` (`FlockingEstimates.lean`) | Source assumes discrete solution; Lean makes explicit `hN : 2 ≤ N` (since `(N : ℝ) - 1 > 0` appears in `-N / (N - 1)`), `hψ : IsInfluenceFn ψ Lψ`, `hs0 : 0 ≤ s`, `hsol`, `hv : ∀ T ≥ 0, InVelSpace s T v`. | Proves `velDiam v` is `4s`-Lipschitz on `[0, T]` and almost everywhere on `(0, ∞)` admits `dv'` with `HasDerivAt (velDiam v) dv' t` and `dv' ≤ -(N / (N - 1)) * psiMin ψ c x t * velDiam v t + 2 * velDelayDefect ψ c x v t`. | `psiMin`, `velDelayDefect`, `velDiam`, `MeasureTheory.volume.restrict (Ioi 0)`. | Uses Lebesgue differentiation / monotone decomposition for `4s`-Lipschitz `velDiam` rather than unverified countable interval covering; explicit `2 ≤ N` prevents `(N - 1) = 0` division. | FAITHFUL |
| Lemma 6, (54) (`main.tex:1044-1053`) | `maxDelay`, `velDelayDefect_le` (`FlockingEstimates.lean`) | Source assumes `v₀` Lipschitz on `(-∞, 0]` with constant `Lv0`; Lean requires `hψ`, `hs0 : 0 ≤ s`, `hLv0 : 0 ≤ Lv0`, `hv₀_lip`, `hsol`, `hv`. | For all `t ≥ 0`, `velDelayDefect ψ c x v t ≤ Lv0 * max (-(t - maxDelay c x t)) 0 + ∫_{max (t - maxDelay c x t) 0}^t (velDelayDefect + velDiam)`. | `maxDelay`, `velDelayDefect`, `velDiam`, `intervalIntegral`. | Measurability of `delayTime` established via compact graph projection (`measurable_indicator_delayTime_on_Icc`); `N ≤ 1` vs `2 ≤ N` handled cleanly; matches `[a]⁺` and `[a]⁻`. | FAITHFUL |
| Lemma 7, (55)–(57) (`main.tex:1083-1106`) | `exp_decay_of_algebraic_conditions_rearrangement`, `exp_decay_of_algebraic_conditions` (`FlockingEstimates.lean`) | Source fixes `dx0`, `dv0`, `Lv0 ≥ 0`, `s > 0`, `η > 0`, `c > s`, `κ > D(0)`, `σ > dv0` satisfying (55)–(56); Lean states both the antitone version (`AntitoneOn ψ (Ici 0)`) and the general nonincreasing-rearrangement version. | For all `t > 0`, `velDiam v t < σ * exp (-η * t)` and `velDelayDefect ψ c x v t < κ * exp (-η * t)`, plus `posDiam x t ≤ dx0 + σ / η` for all `t ≥ 0`. | `velDiam`, `velDelayDefect`, `posDiam`, `nonincreasingRearrangement`, `Real.exp`. | Continuity of `velDelayDefect` and `velDiam` avoids unproved interval-selection assumptions; `hN : 2 ≤ N` vs `N ≤ 1` cleanly splits; handles boundary `τ* < 1` automatically from `h1`. | FAITHFUL |
| Lemma 8 & Remark 1 (`main.tex:1206-1212, 1289-1297`) | `flockingSigma`, `flockingEps`, `flockingKappa`, `criticalFlockingSpeed`, `criticalFlockingSpeedRearr`, `criticalSpeed_algebraic_conditions`, `exists_criticalSpeed_algebraic_conditions`, `criticalSpeedRearr_algebraic_conditions` (`FlockingTheorem.lean`) | Source assumes `L_{v^0} = 0`, `D(0) = 0`, `dx0, dv0 ≥ 0`, `s > 0`, `η > 0` satisfying (12); Lean passes `hψ`, `hanti` (or rearrangement), `hs : 0 < s`, `hη : 0 < η`, `hdx0 : 0 ≤ dx0`, `hdv0 : 0 ≤ dv0`, `h_ass`. | Explicit formulas give `s < c_star`, `dv0 < σ`, `0 < κ`, and both bootstrap inequalities (55)–(56) for every `c ≥ c_star`. | `flockingSigma`, `flockingEps`, `flockingKappa`, `criticalFlockingSpeed`, `Real.log`, `Real.exp`. | Note that `main.tex:1268` prints `σ - s` while `main.tex:1222` proves `σ - dv0`; Lean proves the sharp `σ - dv0` bound (Lemma 7 requirement) and guards `0 < σ + κ` and `0 < ψ* - η`. | FAITHFUL |
| Lemma 9 (`main.tex:1390-1393`) | `IsMeanFieldChar`, `existsUnique_meanFieldChar`, `charMap`, `isMeanFieldChar_charMap`, `eq_charMap_of_isMeanFieldChar` (`MeanFieldChar.lean`) | Source fixes `T > 0`, `ρ ∈ P(Ω_s^T)`; Lean assumes `hψ`, `hsc : s < c`, `hT : 0 ≤ T`, `ρ : WT s T d`, `γ₀ : RepPathSpace s 0 d` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | Unique existence of `γ : RepPathSpace s T d` restricting to `γ₀` on `(-∞, 0]` and solving the characteristic system on `[0, T]`, defining `charMap`. | `IsMeanFieldChar`, `RepPathSpace`, `WT`, `mfForce`, `TauCeti.radialRetraction`, `IsPicardLindelof`. | Generalizes `T > 0` to `0 ≤ T`; avoids differentiating `‖v(t)‖` by using `TauCeti.radialRetraction` + `velocity_norm_le_of_retracted_ode` + Grönwall uniqueness; formulated on repaired `RepPathSpace`/`WT` (Note 1). | GENERALIZES (`T ≥ 0`; on repaired `RepPathSpace`/`WT`, see Note 1) |
| Lemma 10, (71)–(72) (`main.tex:1427-1441`) | `norm_mfGamma_sub_le`, `norm_mfPi_sub_le`, `norm_mfGamma_sub_le'`, `norm_mfPi_sub_le'` (`MeanFieldChar.lean`); `lem_gamma_gamma_Linfty_zero_t_counterexample` (`SectionErrata.lean`) | Literal source uses `L^∞(0, t)` norms while retarded times `t - τ` may lie in `(-∞, 0)`; Lean replaces `L^∞(0, t)` by `dist (γ.restr ht).posMap (ξ.restr ht).posMap` and `dist (γ.restr ht).velMap (ξ.restr ht).velMap` over `(-∞, t]` on `RepPathSpace` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay; Note 1). | Establishes sharp `(-∞, t]` stability estimates for `mfGamma` and `mfPi`; explicit counterexample confirms literal `L^∞(0, t)` bounds fail at `t = 0`. | `mfGamma`, `mfPi`, `RepPathSpace.restr`, `delayTime`. | Guards `0 < c - s` and `0 < c`; both `(-∞, t]` (`restr`) and `(-∞, T]` forms proved on `RepPathSpace` (Note 1); smooth witness path disproves literal `L^∞(0, t)` inequality. | SOURCE_NOTE_REPAIRED (with counterexample in README.md `## Formalization Notes`) |
| Lemma 11 (`main.tex:1502-1511`) | `charLipConst`, `lipschitzWith_charMap`, `continuous_charMap`, `measurable_charMap` (`MeanFieldChar.lean`); `lem_LipschZ_literal_norm_counterexample` (`SectionErrata.lean`) | Literal `T = 0` norm (`main.tex:463-464`) omits initial velocity norms, making `Z[ν]` discontinuous; Lean uses `RepPathSpace s 0 d` (global `2s`-Lipschitz `γ'` on `(-∞, 0]`, full `L^∞(-∞, 0]` position+velocity metric, no `-∞` decay; Note 1) and `charLipConst c s T Lψ`. | Proves `LipschitzWith (charLipConst c s T Lψ).toNNReal (charMap hψ hsc hT ρ)` uniformly in `ρ : WT s T d`; counterexample refutes literal `L^∞(-∞, 0)` claim. | `charMap`, `charLipConst`, `RepPathSpace`, `TauCeti.le_mul_exp_of_le_add_mul_integral`. | Guards `0 ≤ charLipConst c s T Lψ` for `.toNNReal`; incorporates `‖η₀.vel 0 - ξ₀.vel 0‖` omitted in `main.tex:1518-1597`; operates on repaired `RepPathSpace` (Note 1); counterexample uses `ψ ≡ 0` and high-frequency sine initial histories. | SOURCE_NOTE_REPAIRED (with counterexample in README.md `## Formalization Notes`) |
| Lemma 12 (`main.tex:1599-1606`) | `charPush`, `restrPush_charPush`, `dist_charPush_right_le` (`MeanFieldChar.lean`) | Source fixes `T > 0` and `ν ∈ P(Ω_s^T)`; Lean assumes `hψ`, `hsc : s < c`, `hT : 0 ≤ T`, `ν : WT s T d`, `ρ₀ μ₀ : WT s 0 d` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | `dist (charPush ... ν ρ₀) (charPush ... ν μ₀) ≤ charLipConst c s T Lψ * dist ρ₀ μ₀`, and `WT.restrPush hT (charPush ... ν ρ₀) = ρ₀`. | `charPush`, `WT.map`, `WT.dist_map_le`, `charLipConst`. | Proved directly via `WT.dist_map_le` and `lipschitzWith_charMap`, generalizing `T > 0` to `0 ≤ T` on repaired `RepPathSpace`/`WT` (Note 1) with zero cited gaps. | GENERALIZES (`T ≥ 0`; on repaired `RepPathSpace`/`WT`, see Note 1) |
| Lemma 13 (`main.tex:1615-1622`) | `BorelWT.wDist_map_le_sup`, `BorelWT.wDist_map_le_iSup`, `WT.mapMeas`, `WT.wassersteinEDist_map_le_ofReal_sup`, `WT.wassersteinDist_map_le_sup`, `WT.wassersteinDist_map_le_iSup`, `WT.hasFiniteMoment_map_of_dist_le`, `WT.dist_map_le_sup`, `WT.dist_map_le_iSup`, `WT.dist_map_le_sup_of_lipschitz` (`WassersteinPath.lean`) | Source assumes Borel measurable `Y₁, Y₂ : Ω_s^0 → Ω_s^T` and `μ⁰ ∈ P(Ω_s^0)`; `BorelWT.wDist_map_le_sup` holds on **all** finite-first-moment Borel laws `ρ₀ : BorelWT s 0 d` (without tightness/separability), `WT.wassersteinDist_map_le_sup` drops even finite moments, and `WT.dist_map_le_sup` / `WT.dist_map_le_iSup` hold on tight laws `WT` (under finite first moments and separable support of pushforwards, with `LipschitzWith` specialization `WT.dist_map_le_sup_of_lipschitz`); stated on `RepPathSpace` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay; Note 1). | `wDist (BorelWT.mapMeas f₁ hf₁ ρ₀ hfin₁) (BorelWT.mapMeas f₂ hf₂ ρ₀ hfin₂) ≤ M` (and `WT.dist_map_le_sup`, `≤ ⨆ γ, dist (f₁ γ) (f₂ γ)` under `BddAbove`, or `(TauCeti.wassersteinEDist 1 ...).toReal ≤ M` unconditionally) whenever `∀ γ, dist (f₁ γ) (f₂ γ) ≤ M`. | `BorelWT`, `WT.mapMeas`, `TauCeti.wassersteinEDist`, `Measure.diagonalCoupling`, `TauCeti.HasFiniteMoment`, `RepPathSpace`, `WT`. | Eliminates `LipschitzWith` and separability/tightness strengthenings in `BorelWT.wDist_map_le_sup` and `BorelWT.wassersteinDist_map_le_sup`; `dist_map_le_sup` avoids unguarded `iSup` totalization while `dist_map_le_iSup` provides the `iSup` form under `BddAbove`; operates on repaired `RepPathSpace` (Note 1). | FAITHFUL (on repaired `RepPathSpace`/`BorelWT`, see Note 1) |
| Lemma 14 (`main.tex:1629-1641`) | `zGronwallBarRate`, `zGronwallRate`, `tendsto_zGronwallRate_zero`, `dist_charPush_left_le_integral`, `dist_charPush_left_le`, `dist_charPush_left_le_of_restrPush_eq` (`MeanFieldWellPosed.lean`) | Source fixes `μ^0 ∈ P(Ω_s^0)`, `ρ, ν ∈ P(Ω_s^T)`; Lean passes `hψ`, `hsc : s < c`, `hT : 0 ≤ T`, `ρ ν : WT s T d`, `μ₀ : WT s 0 d` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | Explicit continuous `zGronwallRate c s Lψ` with `zGronwallRate ... 0 = 0`, `Tendsto ... (𝓝 0) (𝓝 0)`, integral estimate, global `W_T` bound, and anchored `[t₀, T]` estimate. | `zGronwallBarRate`, `zGronwallRate`, `TauCeti.IsCoupling`, `TauCeti.wassersteinEDist_lt_top`, `TauCeti.le_mul_exp_of_le_add_mul_integral`. | Repairs missing `t` factor in the displayed formula for $\bar{r}(t)$ (`main.tex:1759`) inside `zGronwallBarRate`; proves monotonicity of `t ↦ W_t(ρ, ν)` (`dist_restrPush_min_mono`); operates on repaired `RepPathSpace`/`WT` (Note 1). | FAITHFUL (on repaired `RepPathSpace`/`WT`, see Note 1) |
| Lemma 15 (`main.tex:1790-1794`) | `exists_local_contraction_time`, `charPush_mapsTo_icFiber`, `contractingWith_charPush_on_icFiber` (`MeanFieldWellPosed.lean`) | Source fixes `ρ^0 ∈ P(Ω_s^0)` and small `T > 0`; Lean assumes `hψ`, `hsc : s < c`, `hT : 0 < T`, `hcontr : zGronwallRate c s Lψ T < 1`, `ρ₀ : WT s 0 d` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1). | `charPush` restricts to a `ContractingWith (zGronwallRate c s Lψ T).toNNReal` self-map on `ICFiber hT.le ρ₀`, and `exists_local_contraction_time` provides `δ > 0` with rate `≤ 1/2`. | `ICFiber`, `CompleteSpace (ICFiber ...)`, `ContractingWith`, `charPush`. | `ICFiber` is proved closed and nonempty (`nonempty_icFiber` via constant-velocity extension) in `WT s T d`, ensuring complete-metric Banach fixed-point validity on repaired `RepPathSpace`/`WT` (Note 1). | FAITHFUL (on repaired `RepPathSpace`/`WT`, see Note 1) |
| Section 5 (Fokker–Planck discussion, `main.tex:1856-1910`) | `phaseSpaceEval`, `phaseSpaceMarginal`, `hasDerivWithinAt_integral_phaseSpaceMarginal`, `isInfluenceFn_const_one`, `fokker_planck_nonclosure` (`MeanFieldStability.lean`) | Weak transport assumes `C^1_b` test function `φ` with bounded continuous Fréchet derivative `φ'` on `RepPathSpace`/`WT` (global `2s`-Lipschitz `γ'` on `(-∞, T]`, `L^∞(-∞, T]` velocity metric, no `-∞` decay, tight finite-first-moment laws; Note 1); non-closure gives explicit `ρ₀₁, ρ₀₂ : WT 1 0 1` with `ψ ≡ 1`, `s = 1 < c = 2`, `T = 1`. | Proves the rigorous time-derivative formula for `∫ φ dg_t` along `meanFieldSol` and exhibits two global solutions sharing identical `g_0` with `mfForce ... ρ₁ 0 0 ≠ mfForce ... ρ₂ 0 0` and `g_t(ρ₁) ≠ g_t(ρ₂)` for some `t ∈ (0, 1]`. | `phaseSpaceEval`, `phaseSpaceMarginal`, `meanFieldSol`, `WT.empirical`, `nonclosureWitnessPath`. | Dominated differentiation and Fubini justified rigorously via `intervalIntegral_integral_swap`; `nonclosureWitnessPath` proves two empirical initial laws can match at `t = 0` while diverging at `t > 0`; stated on repaired `RepPathSpace`/`WT` (Note 1). | FAITHFUL (on repaired `RepPathSpace`/`WT`, see Note 1) |
