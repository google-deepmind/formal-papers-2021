# `arXiv:2103.08260` — Boundary Exact Controllability of 1D Wave Equations with Interior Degeneration

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to `arXiv:2103.08260v1` (*On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and Strong Interior Degeneration*, Peter I. Kogut, Olha P. Kupenko, Günter Leugering) and line numbers in `main.tex`, using the compiled `siamltex` numbering (Introduction = Section 1, Preliminaries = Section 2, Well-posedness = Section 3, Observability = Section 4, Controllability = Section 5, with independent per-section counters for Remarks and Examples).

Every formal counterexample and repaired theorem listed below is machine-checked in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

---

### Note 1: Strict Inequality $\mu_{i,a} < 2$ Claimed in Proposition 2.2

- **Source location**: Proposition 2.2 (equation `(1.0.4a)`, `main.tex:218–225`, proof at `main.tex:226–291`).
- **Source statement**: Claims that for every weight $a : \overline{\Omega} \to \mathbb{R}$ satisfying structural hypotheses `(i)`–`(iii)` (`main.tex:62–71`) and `(0.0a)`–`(0.0b)` (`main.tex:63–68`), the exponents satisfy strict upper bounds $0 < \mu_{1,a} < 2$ and $0 < \mu_{2,a} < 2$.
- **Diagnosis**: In the proof (`main.tex:240–290`), after rescaling so that $\|(\sqrt{a})_x^{-1}\|_{L^\infty(\Omega)} \le 1$, integration yields $\sqrt{a(x)} \ge |x - 1|$ and hence $a(x) \ge (x - 1)^2$ on $[x_1^*, x_2^*]$ (`(2.25)`, `main.tex:274–277`). At `main.tex:278–290`, the authors then deduce from monotonicity near $1$ and $(\sqrt{a})_x \notin L^\infty(\Omega)$ (`(iii)`, `main.tex:70`) that there exists $\gamma \in (0, 2)$ with $a(x) = \mathcal{O}(|x - 1|^{2 - \gamma})$ (`a(x) \sim |x - 1|^{2 - \gamma}`) and hence $\mu_{1,a} = \mu_{2,a} = 2 - \gamma < 2$ (`(2.26a)`–`(2.26b)`). However, sub-quadratic logarithmic weights decaying slower than $(x - 1)^2$ only by a logarithmic factor satisfy $a(x) \ge (x - 1)^2$ near $1$, $(\sqrt{a})_x \notin L^\infty(\Omega)$, and $(\sqrt{a})_x^{-1} \in L^\infty(\Omega)$ while attaining $|x - 1| |a'(x)| / a(x) \to 2$ as $x \to 1$, achieving $\mu_{1,a} = \mu_{2,a} = 2$ under all axioms `(i)`–`(iii)` and `(0.0a)`–`(0.0b)`.
- **Formal counterexample (`WeightExamples.lean`)**:
  - `logBorderlineWeight` constructs the explicit weight $a(x) = (x - 1)^2 (2 - \ln|x - 1|)^2$ ($a(1) = 0$) as a `DegenerateWeight SpatialDomain.unitSymm` on $\Omega = (0, 2)$, verifying all axioms `(i)`–`(iii)` (specifically `sqrt_deriv_not_memLp_top`, `sqrt_deriv_ae_ne_zero`, and `sqrt_deriv_inv_memLp_top`) and `(0.0a)`–`(0.0b)`, with $\mu_{1,a} = 2$ (`logBorderlineWeight_mu1`) and $\mu_{2,a} = 2$ (`logBorderlineWeight_mu2`).
  - `exists_degenerateWeight_mu_eq_two` and `not_forall_mu_lt_two` formally refute universal strictness $\mu_{i,a} < 2$.
- **Sharp repair (`Weights.lean`, `Friedrichs.lean`, `Observability.lean`, `Controllability.lean`)**:
  - `DegenerateWeight.mu1_pos`, `DegenerateWeight.mu2_pos`, `DegenerateWeight.mu1_le_two`, and `DegenerateWeight.mu2_le_two` prove the sharp universal bound $0 < \mu_{i,a} \le 2$.
  - Downstream results where $2 - \mu_{i,a}$ appears in denominators (Lemma 2.3, Theorem 2.5, Theorem 4.3, and Theorem 5.5) carry explicit hypotheses `(hμ1 : W.mu1 < 2)` and `(hμ2 : W.mu2 < 2)`, which hold automatically for all power weights $a(x) = |x - 1|^p$ with $0 < p < 2$.

---

### Note 2: Global Weak Differentiability in $W^1_a(\Omega)$ Under Strong Degeneration (Plus Flux Sign Typo)

- **Source location**: Definition of $W^1_a(\Omega)$ (`main.tex:141`), claimed inclusion $H^1_a(\Omega) \subseteq W^1_a(\Omega)$ (`main.tex:155`), strong-degeneration example (`main.tex:506–532`), and flux formula (`main.tex:522`).
- **Source statement**: Defines $W^1_a(\Omega)$ as functions $u \in L^2(\Omega)$ whose *distributional derivative on all of $\Omega$* satisfies $\int_\Omega a u_x^2\,dx < +\infty$, and claims $H^1_a(\Omega) \subseteq W^1_a(\Omega)$ (`main.tex:155`) as well as $y \in W^1_a(0, 2)$ for $a(x) = |x - 1|^{7/4}$ and $y(x) = |x - 1|^{-1/4} - 1$ on $(0, 1)$, $|x - 1|^{1/2}$ on $[1, 2)$ (`main.tex:508–515`). In addition, `main.tex:522` writes $a(x) y'(x) = -\frac{1}{4}|x - 1|^{1/2}$ for $x \in (0, 1)$.
- **Diagnosis**:
  1. Under strong degeneration ($1/a \notin L^1(\Omega)$), elements of $H^1_a(\Omega)$ can jump or blow up across $x = 1$, and their classical/punctured derivative need not belong to $L^1_{\mathrm{loc}}(\Omega)$ near $x = 1$: in the authors' own example (`main.tex:508–515`), $y'(x) = \frac{1}{4}(1 - x)^{-5/4} \notin L^1_{\mathrm{loc}}(0, 2)$ near $x = 1$, so $y$ does not possess a distributional weak derivative on the unpunctured interval $\Omega = (0, 2)$. Even bounded step functions jumping at $x = 1$ lie in $H^1_a(\Omega)$ when $a(x) = |x - 1|^{7/4}$ (approximated in $\|\cdot\|_a$ by smooth ramps of width $\delta \searrow 0$ since $\int_1^{1+\delta} (x-1)^{7/4} \delta^{-2}\,dx = \frac{4}{11}\delta^{3/4} \to 0$), while their global distributional derivative on $(0, 2)$ is a Dirac mass at $x = 1$ rather than zero.
  2. On $(0, 1)$, $y(x) = (1 - x)^{-1/4} - 1$ is strictly increasing with $y'(x) = +\frac{1}{4}(1 - x)^{-5/4}$, so $a(x) y'(x) = (1 - x)^{7/4} \cdot \frac{1}{4}(1 - x)^{-5/4} = +\frac{1}{4}|x - 1|^{1/2}$ rather than $-\frac{1}{4}|x - 1|^{1/2}$.
- **Formal counterexamples (`BoundarySpaces.lean`, `StrongExample.lean`)**:
  - `exists_h1a_not_literal_w1a` proves that for $a(x) = |x - 1|^{7/4}$ on $\Omega = (0, 2)$, there exists $J \in H^1_a(\Omega)$ failing literal global weak differentiability `IsLiteralW1a` on $\Omega$, refuting $H^1_a(\Omega) \subseteq W^1_{a,\mathrm{literal}}(\Omega)$.
  - `exists_paper_example_w1a_not_literal_w1a` proves that the paper's explicit example $y(x)$ satisfies $y' \notin L^1(0, 2)$ and $\neg \mathrm{IsLiteralW1a}$, while lying in our repaired $W^1_a(0, 2)$.
  - `exists_strong_example_74_flux_and_blowup` (`StrongExample.lean`) upgrades the paper's example to $y \in H^1_a(0, 2)$, proves $\lim_{x \nearrow 1} y(x) = +\infty$, computes the exact flux $a(x) y'(x) = +\frac{1}{4}|x - 1|^{1/2}$ on $(0, 1)$ and $+\frac{1}{2}|x - 1|^{5/4}$ on $(1, 2)$, and verifies both zero-flux transmission limits `(1.0c)`.
- **Sharp repair (`Spaces.lean`, `BoundarySpaces.lean`, `WeakDegeneracy.lean`)**:
  - `HasWeightedWeakDeriv` (`Spaces.lean`) requires weak differentiability on the punctured domain $\Omega_0 = \Omega \setminus \{1\}$ together with global weak differentiability on $\Omega$ whenever $1/a \in L^1(\Omega)$. Under this canonical two-sided weighted Sobolev definition, $W^1_a(\Omega)$ is a closed Hilbert subspace of $L^2(\Omega) \times L^2(\Omega; a\,dx)$, $H^1_a(\Omega) \subseteq W^1_a(\Omega)$ holds unconditionally (`h1aSubmodule_le_w1aSubmodule`), and under weak degeneration $H^1_a(\Omega) = W^1_a(\Omega)$ (`h1aSubmodule_eq_w1aSubmodule`) recovers global weak differentiability on all of $\Omega$.

---

### Note 3: Missing Left Dirichlet Condition $u(c) = 0$ in Generator Domain `(2.1a)`–`(2.1b)`

- **Source location**: Equations `(2.1a)` and `(2.1b)` (`main.tex:717–735`).
- **Source statement**: Writes
  $$D(\mathcal{A}) = \bigl\{ [u; v] \in W^2_a(\Omega) \times V^1_{a,0}(\Omega) : u(d) = 0 \bigr\}$$
  (and $W^2_a(\Omega) \times V^1_{a,0}(\Omega)$ with only $u(d) = 0$ and the strong-degeneration transmission limits in `(2.1b)`), while simultaneously asserting $D(\mathcal{A}) \subset \mathcal{H}_a = V^1_{a,0}(\Omega) \times L^2(\Omega)$ (`main.tex:738`) and later writing the elliptic domain correctly as $D(A_a) = \{ z \in V^1_{a,0}(\Omega) : (a z_x)_x \in L^2(\Omega) \}$ (`main.tex:1095`).
- **Diagnosis**: Every $u \in V^1_{a,0}(\Omega) \subseteq W^1_{a,0}(\Omega)$ must vanish at *both* boundary endpoints $x = c$ and $x = d$ (`(0.1c)`/`(2.5.b)`, `main.tex:153, 158`), and integration by parts in Lemma 3.1 (`main.tex:753–762`) uses both $u(c) = 0$ and $u(d) = 0$ so that boundary terms cancel. Without imposing $u(c) = 0$, for every domain $\Omega = (c, d)$ and every degenerate weight $a$, one can pick $b = (c + 1)/2$ and define a $C^1$ flux profile $\psi(s) = -(b - s)^2$ for $s \le b$ and $\psi(s) = 0$ for $s > b$ (so $\psi \in W^{1,2}(\Omega)$ vanishes identically near $1$ and $d$), and set $u(x) = \int_b^x (\psi(s) / a(s))\,ds$. Then $u \equiv 0$ on $[b, d]$ (so $u(d) = 0$ and all interior limits at $x = 1$ vanish), $a u_x = \psi \in W^{1,2}(\Omega)$ so $u \in H^1_a(\Omega) \cap W^2_a(\Omega)$, yet $u(c) = \int_c^b (b - s)^2 / a(s)\,ds > 0$, whence $u \notin W^1_{a,0}(\Omega)$ and $[u; 0] \notin \mathcal{H}_a$.
- **Formal counterexample (`Semigroup.lean`)**:
  - `exists_literal_domain_2_1_not_mem_w1a0` proves universally for every `(D : SpatialDomain)` and `(W : DegenerateWeight D)` that there exists $u \in H^1_a(\Omega) \cap W^2_a(\Omega)$ with $\gamma_d(u) = 0$, $(a u_x)_x \in L^2(\Omega)$, and all interior continuity/weighted-trace/zero-flux limits at $x = 1$, such that $\gamma_c(u) > 0$ and $u \notin W^1_{a,0}(\Omega)$.
- **Sharp repair (`Semigroup.lean`)**:
  - `waveDomain V` defines $D(\mathcal{A}) = \{ (u, v) \in \mathcal{H}_a = V^1_{a,0}(\Omega) \times L^2(\Omega) : \mathrm{HasW12Flux}(u) \text{ and } v \in V^1_{a,0}(\Omega) \}$, which equals $(V^1_{a,0}(\Omega) \cap W^2_a(\Omega)) \times V^1_{a,0}(\Omega)$ (and matches $D(A_a)$ at `main.tex:1095`), making $\mathcal{A}$ genuinely skew-adjoint ($\mathcal{A}^* = -\mathcal{A}$) on $\mathcal{H}_a$.

---

### Note 4: Constant $\max\{1, C_a^2\}$ Instead of $\max\{4, C_a^2\}$ in Lemma 4.1 (`(4.1.1)` & `(4.1.1a)`)

- **Source location**: Lemma 4.1 equations `(4.1.1)` and `(4.1.1a)` (`main.tex:876, 878`, proof at `main.tex:930–942`).
- **Source statement**: Claims that for every $V^1_a$-mild solution $y$ on $(0, T) \times \Omega$,
  $$(1 - c) a(c) \int_0^T y_x^2(t, c)\,dt \le \bigl(\max\{1, C_a^2\} + 2T + 2T \max\{\kappa_i \mu_{i,a}\}\bigr) E_y(0)$$
  and analogously at $x = d$ with $\max\{1, C_a^2\}$.
- **Diagnosis**: Bounding the Rellich temporal endpoint term $2 \bigl[\int_\Omega (x - 1) y_t y_x\,dx\bigr]_0^T$ requires factoring $(x - 1) y_t y_x$ against the unweighted kinetic norm $\|y_t\|_{L^2(\Omega)}$ and weighted gradient norm $\|\sqrt{a}\, y_x\|_{L^2(\Omega)}$ (or via $|x - 1| \le 1$ when $a(x) \ge (x - 1)^2$). Because $E_y(t) = \frac{1}{2}\int_\Omega (y_t^2 + a y_x^2)\,dx$ carries a factor of $1/2$ on the kinetic energy, summing the two endpoints $t = 0$ and $t = T$ multiplied by $2$ yields $4 E_y(0)$ on the kinetic part rather than $1 \cdot E_y(0)$. Indeed, in equation `(4.1.5.1)` inside Lemma 4.1's own proof (`main.tex:935–936`), the authors themselves derive the bound $\frac{\max\{4, C_a^2\}}{4} E_y(0)$ for a single endpoint — and cite it at `main.tex:1021` in the proof of Theorem 4.3 to obtain $\max\{4, C_a^2\} E_y(0)$ (matching Theorem 4.3's statement at `main.tex:988`) — whereas in the stated bounds `(4.1.1)`–`(4.1.1a)` of Lemma 4.1 (`main.tex:876, 878`) the factor $4$ was inadvertently written as $1$. When $C_a^2 \le 1$ and $T \to 0^+$, a localized outgoing wave pulse reflecting off $x = c$ or $x = d$ attains boundary energy flux exceeding $\max\{1, C_a^2\} E_y(0) = E_y(0)$.
- **Formal counterexample (`HiddenRegularityCounterexample.lean`)**:
  - For $\Omega = (0, 2)$ and $a(x) = 4 |x - 1|^{4/3}$, we have $\mu_{1,a} = \mu_{2,a} = 4/3 < 2$, $C_a^2 = 1$, and $\max\{1, C_a^2\} = 1$. Using the exact Darboux–Liouville Euler–Poisson–Darboux wave representation in radial coordinate $r = (1 - x)^{1/3}$ and optical coordinate $z = \frac{3}{2}\bigl(1 - (1 - x)^{1/3}\bigr)$, `exists_counterexample_lemma_3_1_max_one` constructs explicit classical solutions in $D(\mathcal{A})$ for **every** intermediate space $V^1_{a,0}(\Omega)$ at horizon $T = 1/10$ violating `(4.1.1)` and `(4.1.1a)` with $\max\{1, C_a^2\}$.
  - `not_forall_lemma_3_1_left_max_one` and `not_forall_lemma_3_1_right_max_one` establish the universal negations of the literal $\max\{1, C_a^2\}$ bounds.
- **Sharp repair (`Rellich.lean`, `Observability.lean`)**:
  - `hidden_regularity_left` and `hidden_regularity_right` (`Observability.lean`) establish `(4.1.1)` and `(4.1.1a)` for all $V^1_a$-mild solutions with the sharp factor $\max\{4, C_a^2\}$, matching `(4.1.5.1)` (`main.tex:935–936`, cited at `main.tex:1021`) and Theorem 4.3 (`main.tex:988`).

---

### Minor Typographical Note in Theorem 5.6

- **Source location**: Theorem 5.6 (`main.tex:1236–1239`).
- **Observation**: Line 1236 states that the right-side HUM bilinear form is coercive on $H^1_{a,0}(\Omega) \times L^2(\Omega)$, while the immediately following displayed coercivity inequality (`main.tex:1238–1239`) quantifies over $\forall\, [w^0_T; w^1_T] \in V^1_{a,0}(\Omega) \times L^2(\Omega)$ and concludes null controllability in $L^2(\Omega) \times V^{-1}_a(\Omega)$.
- **Resolution (`Controllability.lean`)**: Both statements are formalized: `isRightSideBoundaryNullControllable_of_coercive` proves the general result for any closed intermediate space $V^1_{a,0}(\Omega)$, and `isRightSideBoundaryNullControllable_ofH1a0` provides the direct specialization to $V^1_{a,0}(\Omega) = H^1_{a,0}(\Omega)$.

## Source & Attribution

- **Title**: *On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and Strong Interior Degeneration*
- **Author(s)**: Peter I. Kogut, Olha P. Kupenko, Günter Leugering
- **Copyright**: Copyright © 2021 Peter I. Kogut, Olha P. Kupenko, Günter Leugering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08260 (`arXiv:2103.08260`); DOI: https://doi.org/10.1002/mma.7811 (*Mathematical Methods in the Applied Sciences*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2103.08260v1` (*On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and Strong Interior Degeneration*), establishing well-posedness, weighted Rellich multiplier identities, hidden boundary trace regularity, explicit weighted boundary observability estimates, transposition well-posedness, and boundary null and exact controllability for one-dimensional wave equations

$$y_{tt} - \bigl(a(x)\, y_x\bigr)_x = 0 \quad \text{in } (0, T) \times \Omega, \qquad \Omega = (c, d),\; 0 \le c < 1 < d \le 2,$$

whose weight $a \in C(\overline{\Omega}) \cap C^1(\overline{\Omega}_1 \cup \overline{\Omega}_2)$ vanishes solely at the interior point $x_0 = 1$, covering **both** weak interior degeneration ($1/a \in L^1(\Omega)$) and strong interior degeneration ($1/a \notin L^1(\Omega)$) across every closed intermediate Dirichlet energy space $H^1_{a,0}(\Omega) \subseteq V^1_{a,0}(\Omega) \subseteq W^1_{a,0}(\Omega)$.

### Non-Vacuity Witnesses & Source Repairs

- **Concrete non-vacuity witnesses**: `Witnesses.lean` and `ObservabilityExamples.lean` construct explicit end-to-end witnesses on $\Omega = (0, 2)$ simultaneously instantiating all structural, spectral, observability, and exact-controllability hypotheses in both regimes:
  - Weak degeneration ($p = 1/2$, $a(x) = |x - 1|^{1/2}$, $1/a \in L^1(0,2)$, $H^1_a(\Omega) = W^1_a(\Omega)$): `exists_weak_degeneration_controllable_witness`.
  - Strong degeneration ($p = 3/2$, $a(x) = |x - 1|^{3/2}$, $1/a \notin L^1(0,2)$) and the upper critical-time branch ($p = 7/4$, $a(x) = |x - 1|^{7/4}$, $T_a = 30$): `exists_strong_degeneration_controllable_witness` and `exists_strong_74_controllable_witness`.
- **Formalization notes & counterexamples**: Four mathematical inaccuracies in `arXiv:2103.08260v1` are formally refuted by closed-form counterexamples and repaired with sharp hypotheses/constants; see `README.md` (`## Formalization Notes`).

---

## Module Architecture

| Module | Lines | Scope |
| :--- | ---: | :--- |
| `Papers/arxiv_2103_08260.lean` | 48 | Root umbrella module re-exporting all 20 submodule files |
| `Weights.lean` | 1,051 | Spatial domain $\Omega = (c, d)$, degenerate weight axioms `(i)`–`(iii)` & `(0.0a)`–`(0.0b)`, exponents $\mu_{i,a}, \kappa_i$, Proposition 2.1 & sharp Proposition 2.2 |
| `WeightExamples.lean` | 1,255 | Rescaled weights, asymmetric & symmetric power weights `(1.0.01)`, logarithmic borderline weight achieving $\mu_{1,a} = \mu_{2,a} = 2$ (Note 1 disproof) |
| `Spaces.lean` | 1,404 | Weighted measure $a(x)\,dx$, ambient Hilbert space `WeightedH1Jet`, smooth/Sobolev embeddings, closed subspaces $H^1_a(\Omega)$, $H^1_{a,0}(\Omega)$, and $W^1_a(\Omega)$ |
| `SpaceTraces.lean` | 639 | Membership of $W^{1,2}(\Omega)$ and $W^{1,2}_0(\Omega)$ jets, local $W^{1,2}$ restrictions away from $x = 1$, continuous boundary trace operators $\gamma_c, \gamma_d$ |
| `Representatives.lean` | 539 | Canonical continuous representatives on $[c, 1)$ and $(1, d]$, piecewise a.e. identification, fundamental theorem of calculus & integration by parts away from $1$ |
| `BoundarySpaces.lean` | 782 | Closed boundary-vanishing space $W^1_{a,0}(\Omega)$, identity $H^1_{a,0}(\Omega) = H^1_a(\Omega) \cap W^1_{a,0}(\Omega)$, and Note 2 counterexamples for literal global weak derivatives |
| `Friedrichs.lean` | 1,370 | Intermediate spaces `V1a0Space`, constants $D_a$ and $C_a$, Hardy-type Lemma 2.4, localized Lemma 2.3, and Theorem 2.5 (Friedrichs's inequality) |
| `EnergySpace.lean` | 324 | Hilbert space `V1a0Energy V` equipped with the gradient inner product $\int_\Omega a u_x v_x\,dx$, Corollary 2.6 |
| `WeakDegeneracy.lean` | 1,129 | Weak vs. strong degeneration predicates, flux regularity `HasW12Flux`, $W^2_a(\Omega)$ and $V^2_a(\Omega)$, and Theorem 2.7 ($H^1_a = W^1_a$ & global IBP under $1/a \in L^1$) |
| `StrongDegeneracy.lean` | 1,146 | Vanishing weighted flux `(1.1.2)`, Theorem 2.8 (`(1.1.1a)`–`(1.1.1ee)` under strong degeneration), global flux IBP, and Remark 2.1 |
| `StrongExample.lean` | 898 | Explicit Section 2 strong-degeneration example $a(x) = |x - 1|^{7/4}$ (`main.tex:506–532`): $y \in H^1_a(0,2)$, $\lim_{x \nearrow 1} y(x) = +\infty$, exact flux, and zero-flux transmission `(1.0c)` |
| `Semigroup.lean` | 1,193 | State space $\mathcal{H}_a = V^1_{a,0}(\Omega) \times L^2(\Omega)$, Lax–Milgram elliptic/Helmholtz solvers, `waveDomain` (plus Note 3 disproof), skew-adjointness $\mathcal{A}^* = -\mathcal{A}$, Lemma 3.1, unitary $C_0$-group, mild/classical solutions, Proposition 3.2 |
| `Rellich.lean` | 1,108 | Core classical-solution weighted Rellich multiplier identity `(4.1.2)` with test multiplier $(x - 1) y_x$ and zero interior jump across $x = 1$, plus classical hidden boundary trace bounds |
| `Observability.lean` | 1,145 | Continuous $L^2(0, T)$ normal-derivative trace extensions (Lemma 4.1), energy equipartition Lemma 4.2 `(4.1.6)`, Theorem 4.3 `(4.1.7)`, critical time $T_a$ `(4.17)`, observability for $T > T_a$ |
| `ObservabilityExamples.lean` | 328 | Outer log-derivative bounds `(4.0.1)`–`(4.0.2)` for power/rescaled weights and complete formalization of Example 4.1 (both $p \in (0, 7/4)$ and $p \in [7/4, 2)$ regimes and endpoint limits) |
| `HiddenRegularityCounterexample.lean` | 1,495 | Closed-form Darboux–Liouville reflected wave pulse for $a(x) = 4|x - 1|^{4/3}$ on $(0, 2)$ refuting the literal $\max\{1, C_a^2\}$ constant in Lemma 4.1 (Note 4 disproof) |
| `BackwardProblem.lean` | 345 | Dual space $V^{-1}_a(\Omega)$, Riesz–Fréchet pivot embedding $L^2(\Omega) \hookrightarrow V^{-1}_a(\Omega)$, elliptic isomorphism $A_a : V^1_{a,0}(\Omega) \xrightarrow{\sim} V^{-1}_a(\Omega)$, backward mild problem `(5.3)`–`(5.7b)`, and boundary trace extensions `(5.5.1)` |
| `Transposition.lean` | 1,494 | Definition 5.3 (solutions by transposition), explicit transposition operator, full $C^1([0, T]; V^{-1}_a(\Omega)) \cap C([0, T]; L^2(\Omega))$ regularity, uniqueness, linearity, and Theorem 5.4 (`main.tex:1176–1186`) |
| `Controllability.lean` | 493 | Reachable set, Definition 5.1, Definition 5.2, Remark 5.1 (null $\Leftrightarrow$ exact controllability via time-reversibility), HUM coercive forms, Theorem 5.5 (two-sided controllability for $T > T_a$), and Theorem 5.6 (one-sided right boundary controllability) |
| `Witnesses.lean` | 213 | End-to-end joint non-vacuity witnesses for weak ($p = 1/2$) and strong ($p = 3/2, 7/4$) interior degeneration |

---

## Complete Paper-to-Lean Correspondence

Line numbers refer to `main.tex` (`arXiv:2103.08260v1`).

| Source Item (`main.tex`) | Mathematical Content | Lean Module & Primary Declarations |
| :--- | :--- | :--- |
| Section 1 (`L52–129`), `(0.1a)`–`(0.1e)`, `(0.0a)`–`(0.0b)` | Spatial domain $\Omega = (c, d)$, interior degeneration at $x = 1$, weight assumptions `(i)`–`(iii)`, exponents $\mu_{1,a}, \mu_{2,a}$ | `Weights.lean`: `SpatialDomain`, `DegenerateWeight`, `DegenerateWeight.mu1`, `DegenerateWeight.mu2` |
| Section 2 (`L130–175`) | Weighted Sobolev spaces $H^1_a(\Omega)$, $H^1_{a,0}(\Omega)$, $W^1_a(\Omega)$, $W^1_{a,0}(\Omega)$ | `Spaces.lean`, `SpaceTraces.lean`, `BoundarySpaces.lean`: `h1aSubmodule`, `h1a0Submodule`, `w1aSubmodule`, `w1a0Submodule`, `h1a0Submodule_eq_h1a_inf_w1a0` |
| **Proposition 2.1** (`L176–206`) | Monotonicity bounds `(1.0.1b)`–`(1.0.1e)`: $a(x) \ge a(c)((1-x)/(1-c))^{\kappa_{1,a}\mu_{1,a}}$, $a(x) \ge a(d)((x-1)/(d-1))^{\kappa_{2,a}\mu_{2,a}}$ (and local versions on $[x_1^*, 1]$, $[1, x_2^*]$) | `Weights.lean`: `DegenerateWeight.ge_boundary_left_rpow`, `DegenerateWeight.ge_boundary_right_rpow`, `DegenerateWeight.ge_star_left_rpow`, `DegenerateWeight.ge_star_right_rpow` |
| **Proposition 2.2** (`L218–291`) | Sharp exponent range $0 < \mu_{i,a} \le 2$ (plus counterexample to strict $< 2$; see Note 1) | `Weights.lean`: `DegenerateWeight.mu1_pos`, `DegenerateWeight.mu2_pos`, `DegenerateWeight.mu1_le_two`, `DegenerateWeight.mu2_le_two`; `WeightExamples.lean`: `exists_degenerateWeight_mu_eq_two`, `not_forall_mu_lt_two` |
| **Lemma 2.3** (`L301–364`) | Outer-zone $L^2$ bounds `(2.4a)`–`(2.4b)` with constants $D_{1,a}, D_{2,a}, D_a$ | `Friedrichs.lean`: `DegenerateWeight.friedrichsD1`, `DegenerateWeight.friedrichsD2`, `DegenerateWeight.friedrichsD`, `norm_value_sq_le_friedrichsD_sq_mul_norm_deriv_sq`, `norm_value_le_friedrichsD_mul_norm_deriv` |
| **Lemma 2.4** (`L368–441`) | Degenerate-zone Hardy-type $L^2$ bounds `(2.6a)` & `(2.6aa)` with constant $C_a^2$ `(1.0.1dd)` | `Friedrichs.lean`: `DegenerateWeight.friedrichsCSq`, `DegenerateWeight.friedrichsC`, `norm_value_sq_le_friedrichsCSq_mul_norm_deriv_sq`, `norm_value_le_friedrichsC_mul_norm_deriv`, `norm_value_sq_le_endpoint_friedrichs` |
| **Theorem 2.5** (`L445–454`) | Weighted Friedrichs's inequality $\|u\|_{L^2(\Omega)} \le \min\{D_a, C_a\} \|\sqrt{a}\, u_x\|_{L^2(\Omega)}$ on $V^1_{a,0}(\Omega)$ | `Friedrichs.lean`: `norm_value_le_min_friedrichs` |
| **Corollary 2.6** (`L457–463`) | Hilbert energy norm $\|u\|_{V^1_{a,0}(\Omega)} = \|\sqrt{a}\, u_x\|_{L^2(\Omega)}$ equivalent to $\|\cdot\|_a$ | `EnergySpace.lean`: `V1a0Energy`, `V1a0Energy.toSubmoduleEquiv`, `V1a0Energy.instCompleteSpace` |
| **Theorem 2.7** (`L480–503`) | Weak degeneration ($1/a \in L^1(\Omega)$): $H^1_a(\Omega) = W^1_a(\Omega)$, $W^1_a \hookrightarrow W^{1,1}$, compact $W^1_a \hookrightarrow L^1$, global AC representative on $[c, d]$, flux transmission `(1.0b)` | `WeakDegeneracy.lean`: `h1aSubmodule_eq_w1aSubmodule`, `toGlobalW11L`, `isCompactOperator_w1aToL1L`, `weakGlobalRepL`, `absolutelyContinuousOnInterval_weakGlobalRepL`, `tendsto_rep_at_one_of_weak`, `tendsto_sqrt_a_mul_rep_at_one_of_weak`, `tendsto_flux_at_one_of_mem_w2a` |
| Strong Example (`L506–532`) | $a(x) = |x - 1|^{7/4}$ on $(0, 2)$: $1/a \notin L^1$, $y \in H^1_a(0,2)$, $\lim_{x \nearrow 1} y(x) = +\infty$, zero weighted flux limits `(1.0c)` | `StrongExample.lean`: `exists_strong_example_74_flux_and_blowup`; `BoundarySpaces.lean`: `exists_paper_example_w1a_not_literal_w1a` |
| **Theorem 2.8** (`L534–650`) | Strong degeneration ($1/a \notin L^1(\Omega)$): Hardy limits `(1.1.1a)`, little-$o$ decay `(1.1.1b)`, vanishing flux at $x = 1$ `(1.1.1d)`, energy decay `(1.1.1e)`, vanishing flux product `(1.1.1ee)`, unified flux IBP | `StrongDegeneracy.lean`: `tendsto_abs_sub_one_mul_rep_sq_at_one`, `exists_littleO_inv_sqrt_abs_sub_one`, `tendsto_flux_eq_zero_at_one_of_strong`, `tendsto_abs_sub_one_mul_a_deriv_sq_at_one`, `tendsto_flux_mul_rep_at_one_of_strong`, `integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary` |
| **Remark 2.1** (`L692–695`) | Vanishing flux-product jump across $x = 1$ and unified global IBP `(1.1.6a)`–`(1.1.7b)` | `StrongDegeneracy.lean`: `tendsto_flux_mul_rep_jump_eq_zero`, `integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary` |
| **Lemma 3.1** (`L739–787`) | $\mathcal{A} : D(\mathcal{A}) \subset \mathcal{H}_a \to \mathcal{H}_a$ is skew-adjoint ($\mathcal{A}^* = -\mathcal{A}$), m-dissipative, and generates a unitary $C_0$-group of contractions | `Semigroup.lean`: `waveDomain`, `waveOperator`, `inner_waveOperator_eq_neg`, `waveOperator_adjoint_eq_neg`, `isMDissipative_waveOperator`, `waveSemigroup`, `waveGroup` |
| Mild & Classical Solutions (`L790–834`) | $V^1_a$-mild solutions $U(t) = e^{\mathcal{A}t} U_0$ and classical solutions for $U_0 \in D(\mathcal{A})$ | `Semigroup.lean`: `isMildSolution_waveGroup`, `isClassicalSolution_waveGroup` |
| **Proposition 3.2** (`L836–856`) | Conservation of wave energy $E_y(t) = E_y(0)$ for every $V^1_a$-mild solution `(2.3)` | `Semigroup.lean`: `waveEnergy`, `waveEnergy_waveGroup_eq` |
| **Lemma 4.1** (`L871–943`) | Hidden $L^2(0, T)$ boundary regularity `(4.1.1)`–`(4.1.1a)` (with sharp constant $\max\{4, C_a^2\}$; see Note 4) and weighted Rellich identity `(4.1.2)` | `Rellich.lean`, `Observability.lean`: `normalTraceLeftCLM`, `normalTraceRightCLM`, `hidden_regularity_left`, `hidden_regularity_right`, `rellich_identity_mild`; `HiddenRegularityCounterexample.lean`: `exists_counterexample_lemma_3_1_max_one` |
| **Lemma 4.2** (`L946–971`) | Weighted energy equipartition identity `(4.1.6)` on $[0, T]$ | `Observability.lean`: `equipartition_identity_mild` |
| **Theorem 4.3** (`L973–1051`) | Explicit weighted boundary observability inequality `(4.1.7)`, critical time $T_a$ `(4.17)`, and observability for every $T > T_a$ | `Observability.lean`: `HasOuterLogDerivBounds`, `weighted_boundary_observability_estimate`, `criticalObservabilityTime`, `explicitObservabilityConst`, `isBoundaryObservable_of_gt_criticalTime` |
| **Example 4.1** (`L1053–1076`) | $\Omega = (0, 2)$, $a(x) = |x - 1|^p$ ($0 < p < 2$): exact formula for $T_a$ on $(0, 7/4)$ and $[7/4, 2)$, $\lim_{p \searrow 0} T_a = 2$, $\lim_{p \nearrow 2} T_a = +\infty$ | `ObservabilityExamples.lean`: `example41_constants`, `example41_criticalTime_lt`, `example41_criticalTime_ge`, `tendsto_example41CriticalTimeFun_zero_right`, `tendsto_example41CriticalTimeFun_two_left` |
| **Definitions 5.1 & 5.2** (`L1096–1103`) | Boundary null controllability and boundary exact controllability in $L^2(\Omega) \times V^{-1}_a(\Omega)$ | `Controllability.lean`: `reachableSet`, `IsBoundaryNullControllable`, `IsBoundaryExactlyControllable` |
| **Remark 5.1** (`L1104–1106`) | Equivalence of boundary null controllability and boundary exact controllability by linearity and time-reversibility | `Controllability.lean`: `isBoundaryExactlyControllable_iff_isBoundaryNullControllable` |
| **Definition 5.3** (`L1110–1174`) | Solutions by transposition `(5.2)` against backward mild orbits `(5.3)`–`(5.7b)` | `BackwardProblem.lean`, `Transposition.lean`: `V1aDual`, `pivotCLM`, `ellipticDualIso`, `backwardOrbit`, `backwardTraceLeftCLM`, `backwardTraceRightCLM`, `IsTranspositionSolution` |
| **Theorem 5.4** (`L1176–1186`) | Existence, uniqueness, linearity, $C^1([0, T]; V^{-1}_a(\Omega)) \cap C([0, T]; L^2(\Omega))$ regularity, and $L^\infty(0, T)$ energy bound for transposition solutions | `Transposition.lean`: `isTranspositionSolution_transposition`, `IsTranspositionSolution.unique`, `transposition_linear`, `transposition_well_posedness` |
| **Theorem 5.5** (`L1189–1225`) | Two-sided boundary null and exact controllability for every $T > T_a$ via Lions' HUM | `Controllability.lean`: `humBilin`, `isBoundaryNullControllable_of_gt_criticalTime`, `isBoundaryExactlyControllable_of_gt_criticalTime` |
| **Theorem 5.6** (`L1229–1242`) | One-sided right boundary null controllability ($f_c \equiv 0$) under one-sided coercivity on $V^1_{a,0}(\Omega) \times L^2(\Omega)$ (and $H^1_{a,0}(\Omega) \times L^2(\Omega)$) | `Controllability.lean`: `rightHumBilin`, `isRightSideBoundaryNullControllable_of_coercive`, `isRightSideBoundaryNullControllable_ofH1a0` |
