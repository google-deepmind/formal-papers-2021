# On Langmuir's Periodic Orbit (`arXiv:2108.13762`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytic existence proof of Langmuir's periodic orbit in the
classical planar two-electron helium problem, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source checked: `Langmuir-26-11-21.tex` (revised manuscript for
*Archiv der Mathematik* 118, 413–425, 2022; [arXiv:2108.13762](https://arxiv.org/abs/2108.13762),
compiled text strictly before `\end{document}`, excluding commented blocks).

Every formal proposition, theorem, and step statement in the compiled article
(Proposition 2, Theorem 1, and the conclusions of STEP 1–4)
is true as stated. Below are three localized proof-step claims in the exposition that require
refinement when formalized, together with Lean counterexamples on the canonical objects and the
repaired proof routes used in this formalization.

### 1. Section 3.2 (STEP 1, lines 799–801): Global sign of `∂F/∂t` on `W`

* **Source claim**: On the open set $W = \bigcup_{h \in (0, 7/2)} \{h\} \times (0, t_L(h))$ and
  $F(h, t) = \dot{x}_h(t)$, the exposition writes that
  $\frac{\partial F}{\partial t}(h, t) = \ddot{x}_h(t) < 0$ for all $(h, t)$, and concludes from
  the implicit function theorem that $F^{-1}(0)$ is the graph of a smooth function $h \mapsto t_h$.
* **Note**: By the equation of motion $\ddot{x}_h(t) = -8 x_h(t)/(x_h(t)^2 + y_h(t)^2)^{3/2}$,
  the partial derivative $\partial F / \partial t$ is negative only while $x_h(t) > 0$. Along any
  trajectory surviving beyond $2 t_h$ (in particular, along a periodic Langmuir orbit, for which
  $t_L(h) = \infty$), the coordinate $x_h$ returns to $0$ at time $2 t_h$ and becomes negative on
  $(2 t_h, 4 t_h)$, so $\partial F/\partial t$ vanishes at $(h, 2 t_h)$, becomes strictly positive
  at $(h, 3 t_h)$, and $F(h, 3 t_h) = 0$ gives a second point of $F^{-1}(0)$ over the same
  parameter $h$.
* **Lean witness**: `Langmuir.step1_partial_t_not_neg_on_step1W` in
  [`Step3And4.lean`](Papers/arxiv_2108_13762/Step3And4.lean) exhibits $h \in (0, 7/2)$ and $T = t_h > 0$ such that
  $(h, T), (h, 2T), (h, 3T) \in \mathrm{step1W}$ with `step1F (h, T) = 0`, `step1F (h, 3 * T) = 0`,
  `deriv (fun t ↦ step1F (h, t)) (2 * T) = 0`, and `0 < deriv (fun t ↦ step1F (h, t)) (3 * T)`.
* **Formalization**: Because $t_h$ is the *first* positive zero of $\dot{x}_h$, we have
  $x_h(t) > 0$ for all $t \in (0, t_h]$ (`Langmuir.posX_langmuirFlow_pos_of_le_tHit`), hence
  $\partial F/\partial t(h, t_h) < 0$ (`Langmuir.accelX_tHit_neg`). Continuity of $h \mapsto t_h$
  is proved directly from the positivity of $\dot{x}_h$ on $[0, t_h)$ and $\ddot{x}_h(t_h) < 0$
  (`Langmuir.continuousOn_tHit`), and the local implicit function theorem applied at each $(h, t_h)$
  gives $C^\infty$ smoothness (`Langmuir.contDiffOn_tHit`).

### 2. Section 3.3 (STEP 2, lines 834 and 847–848): Lifetime bound and Hill-region potential limit

* **Source claims**:
  1. Line 834 deduces $t_* \le t_L(7/2)$ from $t_n < t_L(h_n)$, $h_n \nearrow 7/2$, and
     $t_n \to t_*$. This requires upper semicontinuity of $t_L$ at $h = 7/2$ (via finite-time
     collision $y_{7/2}(t) \to 0$ as $t \nearrow t_L(7/2)$), whereas $t_L$ is in general only
     lower semicontinuous ($t_L(7/2) < \infty$ by `Langmuir.bddAbove_flowInterval_yAxis`, while a
     periodic Langmuir orbit at $h \in (0, 7/2)$ has $t_L(h) = \infty$ by
     `Langmuir.exists_periodic_langmuirOrbit`).
  2. Lines 847–848 deduce from $(x_{h_n}(t_n), y_{h_n}(t_n)) \in \mathcal{H}_{-1}$ and
     $(x_{h_n}(t_n), y_{h_n}(t_n)) \to (0, 0)$ that the potential energy tends to $-\infty$.
* **Discrepancy (potential limit)**: Within $\mathcal{H}_{-1} = \{V \le -1\}$, the attractive term
  $-4/\sqrt{x^2 + y^2}$ and repulsive term $1/(2y)$ can cancel along sequences approaching $(0, 0)$
  near the equipotential boundary $V = -1$, so $(x_n, y_n) \in \mathcal{H}_{-1}$ with
  $(x_n, y_n) \to (0, 0)$ does not imply $V(x_n, y_n) \to -\infty$.
* **Lean witness**: `Langmuir.qSeq` and `Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one`
  in [`Step2.lean`](Papers/arxiv_2108_13762/Step2.lean) construct an explicit sequence $q_n \in \mathrm{hillRegion}(-1)$
  converging to $0$ along which $V(q_n) = -1$ for every $n$.
* **Formalization**: Taking the first positive zero $t_0 \in (0, t_h]$ of $\dot{y}_h$, energy
  conservation is evaluated at the last crossing $s_0 \in (0, t_0]$ of the magical line
  $\sqrt{3} y = x$, where $V(q_h(s_0)) = -3 / (2 y_h(s_0)) \to -\infty$ as $h \nearrow 7/2$,
  combined with the monotonic bound on $\dot{y}_h + (64/\sqrt{3})\dot{x}_h$ across $[s_0, t_0]$
  (`Langmuir.step2_momY_neg`, `Langmuir.step2_exists_delta`).

### 3. Section 2.6 (Proposition 2 proof, line 652): Global forward existence in `\widetilde{H}`

* **Source claim**: In the proof of Proposition 2, the text obtains
  $\ddot{r} < 0$ for the inverted Hamiltonian $\widetilde{H}$ starting from $\dot{r}(0) = 0$ and
  concludes $\dot{r}(t) < 0$ for all $t > 0$.
* **Note**: Because $\widetilde{V}$ is homogeneous of degree $-3$, along any zero-energy
  solution $(q(s), p(s))$ of $\widetilde{H}$ starting at `langmuirInit 0 1` inside $\{y > 0\}$,
  $f(s) = \lVert q(s) \rVert^2$ satisfies $f'(s) = 4 \langle q(s), p(s) \rangle$ and
  $f''(s) = -4 \lVert p(s) \rVert^2 \le 0$ with $f''(0) = -14 < 0$, forcing $f(s)$ to vanish in
  finite forward time. Hence the $\widetilde{H}$ trajectory exists only on a finite maximal forward
  interval $[0, S_{\max})$ ($S_{\max} < \infty$), and $\dot{r}(s) < 0$ holds only on $(0, S_{\max})$
  rather than for all $s \in (0, \infty)$.
* **Lean witness**: `Langmuir.not_exists_globalForward_tildeSol` in
  [`LimitOrbit.lean`](Papers/arxiv_2108_13762/LimitOrbit.lean) proves that no forward solution of `tildeVectorField`
  starting at `langmuirInit 0 1` remains in `domain = {y > 0}` on all of $[0, \infty)$.
* **Formalization**: Applying Euler homogeneity $\langle q, -\nabla V(q) \rangle = V(q)$ directly
  to the original Hamiltonian $H = 0$ yields $\frac{d}{dt}\langle q(t), p(t) \rangle = \lVert p(t) \rVert^2 \ge 0$
  with $\langle q(0), p(0) \rangle = 0$ and initial rate $7/2 > 0$, directly establishing global
  existence on $\mathbb{R}$ (`Langmuir.flowInterval_limitOrbit_eq_univ`) and $\dot{r}(t) > 0$ for
  all $t > 0$ (`Langmuir.propLimitOrbit`).

## Source & Attribution

- **Title**: *On Langmuir's periodic orbit*
- **Authors**: Kai Cieliebak, Urs Frauenfelder, Martin Schwingenheuer
- **Source**: [arXiv:2108.13762v3](https://arxiv.org/abs/2108.13762)
  (staged source `Langmuir-26-11-21.tex`, revised manuscript for
  *Archiv der Mathematik* 118, 413–425, 2022,
  DOI [10.1007/s00013-022-01709-1](https://doi.org/10.1007/s00013-022-01709-1))
- **Copyright**: Copyright © 2021–2022 Kai Cieliebak, Urs Frauenfelder, Martin Schwingenheuer
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications**: These Lean 4 modules, and `README.md` are an AI-generated
  formalization adapted from the source article.
- **Disclaimer of Warranties & Non-Endorsement**: Provided without warranties (see Section 5 of
  CC BY 4.0). No endorsement of this adaptation by the original authors is implied.

## Scope & Overview

This formalization covers **all** formal mathematical definitions, invariants, constructions, and
theorems in the compiled source `Langmuir-26-11-21.tex` (strictly
before `\end{document}` and excluding uncompiled `\begin{comment}` blocks):

1. **Symplectic symmetry reduction & setup** (Sections 2.1–2.4): the 8-dimensional planar
   two-electron helium Hamiltonian `heliumHamiltonian` on `HeliumPhase`, its canonical symplectic
   form `heliumSymplectic`, the symplectic involution `tauInvolution`, its fixed-point subspace
   `tauFixedSubspace` parameterized by `embedPhase`, the reduced 4-dimensional Langmuir Hamiltonian
   `hamiltonian` and vector field `vectorField` on `{y > 0}`, explicit Hill's region bounds
   `hillRegion`, conformal scaling `scaleEquiv`, and the vertical acceleration trichotomy along
   the magical line `√3 y = |x|`.
2. **Dynamical system, symmetries & maximal flow** (Sections 2.2–2.5, 3.2): initial conditions
   `langmuirInit`, solution and orbit predicates (`IsLangmuirSolOn`, `IsLangmuirOrbit`), time
   reversal (`reversePhase`), horizontal reflection (`reflectXPhase`), trajectory scaling
   (`scaleSol`), lift to the 8-dimensional helium ODE (`IsLangmuirSolOn.heliumLift`), the `C^∞`
   maximal flow `langmuirFlow` on the open submanifold `{y > 0}`, finite-time collision on the
   `y`-axis (`bddAbove_flowInterval_yAxis`, `tendsto_posY_langmuirFlow_yAxis_nhdsLT`), and the
   Wronskian upper bound `tMaxNegOne` (`exists_first_zero_dotX_neg_one`).
3. **Zero-energy limit orbit (Proposition 2)** (Section 2.6): cotangent-lift
   circle inversion `invertPhase` and inverted Hamiltonian `tildeHamiltonian`, global existence
   `flowInterval_limitOrbit_eq_univ`, and strict radial monotonicity `propLimitOrbit`
   (`deriv (fun s ↦ ‖(langmuirFlow s (langmuirInit 0 1)).1‖) t > 0` for all `t > 0`).
4. **Existence and periodicity (Theorem 1)** (Sections 2.5, 3.1–3.5):
   - **STEP 1** (`Step1.lean`): openness of `step1W`, `C^∞` smoothness of `step1F`, continuity and
     `C^∞` smoothness of the first horizontal stopping time `tHit` and shooting vertical velocity
     `alpha` on `(0, 7/2)` via the local implicit function theorem.
   - **STEP 2** (`Step2.lean`): explicit near-axis threshold `step2Delta ∈ (0, 7/2)` with
     `momY < 0` on `(0, tHit h]` and `alpha h < 0` for `h ∈ [7/2 - step2Delta, 7/2)`.
   - **STEP 3 & STEP 4** (`Step3And4.lean`): contradiction from assuming no energy `-1` orbit
     exists via uniform `momY < 0` (`step3_momY_neg`), height-`1` scaling limit `τ_h → ∞`
     (`tendsto_tauHit_atTop`), existence of an energy `-1` orbit (`exists_alpha_eq_zero`),
     `exists_langmuirOrbit` for every `E < 0`, and global `(4T)`-periodic extension and
     `(8T)`-periodic 8D helium lift (`exists_periodic_langmuirOrbit`).

Section 4 (*Numeric visualisation and outlook*) contains Runge–Kutta plots and heuristic discussion
of another periodic orbit; it contains no formal theorems and is outside deductive scope.

See `## Formalization Notes` for three proof-step formalization notes with Lean counterexamples on
the canonical types.

## Section-to-Module Mapping

| Source location | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella module | `Papers/arxiv_2108_13762.lean` | Re-exports all six modules below (under `namespace Papers.arxiv_2108_13762.Langmuir`) |
| Sec. 2.1–2.4 (Setup, Hill's regions, Scaling, Magical line) | [`Symmetry.lean`](Papers/arxiv_2108_13762/Symmetry.lean) | `Langmuir.heliumSymplectic`, `Langmuir.tauInvolution`, `Langmuir.embedPhase`, `Langmuir.hamiltonian`, `Langmuir.vectorField`, `Langmuir.hillRegion`, `Langmuir.scaleEquiv`, `Langmuir.magicalLine` |
| Sec. 2.2–2.5, 3.2 | [`Dynamics.lean`](Papers/arxiv_2108_13762/Dynamics.lean) | `Langmuir.langmuirInit`, `Langmuir.IsLangmuirSolOn`, `Langmuir.IsLangmuirOrbit`, `Langmuir.reversePhase`, `Langmuir.reflectXPhase`, `Langmuir.langmuirFlow`, `Langmuir.tendsto_posY_langmuirFlow_yAxis_nhdsLT`, `Langmuir.wronskian_zero_of_accel_le`, `Langmuir.exists_first_zero_dotX_neg_one` |
| Sec. 2.6 (Zero-energy limit orbit, Proposition 2) | [`LimitOrbit.lean`](Papers/arxiv_2108_13762/LimitOrbit.lean) | `Langmuir.invertPhase`, `Langmuir.tildeHamiltonian`, `Langmuir.flowInterval_limitOrbit_eq_univ`, `Langmuir.propLimitOrbit`, `Langmuir.not_exists_globalForward_tildeSol` |
| Sec. 3.1–3.2 (STEP 1) | [`Step1.lean`](Papers/arxiv_2108_13762/Step1.lean) | `Langmuir.step1W`, `Langmuir.step1F`, `Langmuir.tHit`, `Langmuir.continuousOn_tHit`, `Langmuir.contDiffOn_tHit`, `Langmuir.alpha`, `Langmuir.contDiffOn_alpha` |
| Sec. 3.3 (STEP 2) | [`Step2.lean`](Papers/arxiv_2108_13762/Step2.lean) | `Langmuir.step2Delta`, `Langmuir.step2_momY_neg`, `Langmuir.step2_alpha_neg`, `Langmuir.step2_exists_delta`, `Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one` |
| Sec. 2.1, 2.5, 3.4–3.5 (STEP 3, STEP 4, Theorem 1) | [`Step3And4.lean`](Papers/arxiv_2108_13762/Step3And4.lean) | `Langmuir.step3_momY_neg`, `Langmuir.exists_alpha_eq_zero`, `Langmuir.exists_langmuirOrbit`, `Langmuir.exists_periodic_langmuirOrbit`, `Langmuir.step1_partial_t_not_neg_on_step1W` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2108_13762
```
