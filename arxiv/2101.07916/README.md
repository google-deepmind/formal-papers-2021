# Soliton Solutions to the Curve Shortening Flow on the 2-Dimensional Hyperbolic Plane (`arXiv:2101.07916`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Fábio Nunes da Silva and Keti Tenenblat, *"Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane"*, `arXiv:2101.07916v2` (`soliton_v2.tex`), strictly inside `namespace Papers.arxiv_2101_07916`.

## Formalization Notes

Reference source: Fábio Nunes da Silva and Keti Tenenblat, *"Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane"*, `arXiv:2101.07916v2` (`soliton_v2.tex`). All theorems and counterexamples below compile in `namespace Papers.arxiv_2101_07916` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 3.2 (`soliton_v2.tex`, L328–L335): Omitted $\alpha(0) > 0$ Condition for Timelike and Lightlike Vectors

- **Source statement (`L328–L335`)**: Given a solution $(\alpha(s), \tau(s), \eta(s))$ of Eq. (3.3) with $a > 0$ and initial condition satisfying $-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 = -1$ (respectively $0$ and $1$), the proposition asserts the existence of a curve $X : I \to \mathbb{H}^2$ satisfying $\alpha(s) = \langle X(s), e \rangle_L$, $\tau(s) = \langle T(s), e \rangle_L$, and $\eta(s) = \langle N(s), e \rangle_L$ for $e = (-1, 0, 0)$ (respectively $(-1, 1, 0)$ and $(0, 0, 1)$).
- **Note**: Every point $X(0) = (x_1, x_2, x_3) \in \mathbb{H}^2$ satisfies $x_1 = \sqrt{1 + x_2^2 + x_3^2} \ge 1 > 0$ and $x_1 + x_2 > 0$. Consequently, $\alpha(0) = \langle X(0), (-1, 0, 0) \rangle_L = x_1 > 0$ in the timelike case and $\alpha(0) = \langle X(0), (-1, 1, 0) \rangle_L = x_1 + x_2 > 0$ in the lightlike case (as noted later in Remark 3.3 at L351–L352 and encoded in the invariant sets $H$ and $C$ at L391–L392). Without requiring $\alpha(0) > 0$ in those two cases, initial conditions satisfying $-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 \in \{-1, 0\}$ do not correspond to any curve in $\mathbb{H}^2$.
- **Compiling counterexamples (`ReductionODE.lean`)**:
  - `erratum_prop_p2_timelike_counterexample`: takes `ψ(0) = (-1, 0, 0)` (`a = 1`), satisfying `-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 = -1`, and proves no curve `X : ℝ → Hyp2` has `TauCeti.lorentzForm (X 0) canonVec1 = -1`.
  - `erratum_prop_p2_lightlike_counterexample`: takes `ψ(s) = (0, 0, 0)` (`a = 1`), satisfying `-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 = 0`, and proves no curve `X : ℝ → Hyp2` has `TauCeti.lorentzForm (X 0) canonVec2 = 0`.
- **Formalized statement**: `prop_p2_exists_curve` (`ReductionODE.lean`) assumes `ψ 0 ∈ invariantSet i` (equivalently `ψ 0 ∈ invariantH` for `i = 0`, `invariantC` for `i = 1`, `invariantS` for `i = 2`).

### 2. Lemma 3.4 (`soliton_v2.tex`, L403–L410): Converse Biconditional Phrasing and Sign Typo in Item (ii)

- **Source statement (`L405–L408`)**:
  1. Asserts "$\tau(s) = b$, $s \in I$, where $b$ is a real constant if, and only if, $b \in \{-1, 0, 1\}$, $I = \mathbb{R}$ and $\psi(s) \in S$ for all $s \in \mathbb{R}$."
  2. Item (ii) for $b^2 = 1$ prints $\psi(s) = (\pm s + \alpha(0), \pm 1, -s \pm \alpha(0))$.
- **Note**:
  1. In the reverse ("if") direction, the condition "$b \in \{-1, 0, 1\}$, $I = \mathbb{R}$, and $\psi(s) \in S$" is satisfied by any global solution in $S$, including non-trivial solutions and linear solutions with constant $\tau(s) = b' \neq b$; the valid equivalence places the explicit formulas of items (i) and (ii) on the right-hand side.
  2. In item (ii), differentiating $\tau(s) \equiv b \in \{\pm 1\}$ in Eq. (3.8) gives $0 = \tau'(s) = a b \eta(s) + \alpha(s)$ with $a = 1$, hence $\eta(s) = -b\alpha(s) = -s - b\alpha(0)$ (`-s ∓ α(0)` when $\tau = \pm 1$), matching $\alpha(s) = \mp \eta(s)$ in the proof at L419 rather than `-s ± α(0)` printed at L408.
- **Compiling counterexamples (`SolitonODESystem.lean`)**:
  - `erratum_lemma_l1_converse_counterexample`: exhibits `ψ(s) = (s, 1, -s)` (`a = 1`) on `I = ℝ` with `ψ(s) ∈ invariantS` for all `s` and `b = 0 ∈ {-1, 0, 1}`, while `τ(s) = 1 ≠ 0`.
  - `erratum_lemma_l1_sign_counterexample`: takes the printed expression `ψ_typo(s) = (s + 1, 1, -s + 1)` (`a = 1`, `b = 1`, `α(0) = 1`), showing `ψ_typo(0) ∈ invariantS` while `IsSolitonODESol 1 ψ_typo univ` fails because `τ'(0) = 0 ≠ 1 · 1 · 1 + 1 = 2`.
- **Formalized statement**: `lemma_l1_trivial_iff` (`SolitonODESystem.lean`).

### 3. Lemma 3.10 (`soliton_v2.tex`, L535–L538): "unbounded" Typo for "bounded"

- **Source statement (`L537`)**: "If $\alpha(s)$ has one critical point, then the function $\tau(s)$ is unbounded on $I$ and it has only two critical points."
- **Note**: In the proof at L582, the authors prove $\tau(s_1) \le \tau(s) \le \tau(s_2)$ for all $s \in I$ and state "$\tau(s)$ is bounded on the interval $I$"; Lemmas 3.11 (L590) and 3.20 (L836) likewise rely on boundedness of $\tau$. The word "unbounded" at L537 is a misprint for "bounded".
- **Compiling counterexample (`HyperbolicHorocycles.lean`)**:
  - `erratum_lemma_l7_unbounded_counterexample`: constructs the maximal solution `ψ` of `solitonODE 1` starting at `(1, 0, 0) ∈ invariantH` (where `0` is the unique critical point of `α`), and proves `∃ M, ∀ s ∈ I, |τ(s)| ≤ M`, giving a counterexample to `∀ M, ∃ s ∈ I, M < |τ(s)|`.
- **Formalized statement**: `lemma_l7_tau_bounded_two_crit` (`HyperbolicHorocycles.lean`).

### 4. Lemmas 3.15 (`L731–L733`) and 3.18 (`L806–L808`): Omitted Second Saddle Point $-p = (0, 0, -1)$

- **Source statements (`L732`, `L807`)**: With $p = (0, 0, 1)$, Lemma 3.15 states that if $\psi(0) \in S \setminus W^u(p)$ (respectively $S \setminus W^s(p)$), then $\lim_{s \to \omega_-} |\alpha(s)| = +\infty$ (respectively $\lim_{s \to \omega_+} |\alpha(s)| = +\infty$); Lemma 3.18 states that under the same hypotheses, $\lim_{s \to \omega_-} \eta(s) = +\infty$ (respectively $\lim_{s \to \omega_+} \eta(s) = -\infty$).
- **Note**: By Lemma 3.12 (L607), $\Phi$ on $S$ has two saddle equilibria, $p = (0, 0, 1)$ and $-p = (0, 0, -1)$, each possessing non-empty stable and unstable manifolds (`stableSet_saddleNeg_diff_nonempty`, `unstableSet_saddleNeg_diff_nonempty`). Any non-trivial trajectory in $W^s(-p) \setminus \{-p\}$ lies in $S \setminus W^s(p)$ yet exists for all $s \ge 0$ and converges to $(0, 0, -1)$ as $s \to +\infty$, so $|\alpha(s)| \to 0$ and $\eta(s) \to -1$. (The proof of Lemma 3.19 at L824 and L826 similarly omits $-p$, although Lemma 3.19's global-existence conclusion $I = \mathbb{R}$ remains valid unconditionally since trajectories converging to $\pm p$ remain bounded and extend for all time.)
- **Compiling counterexamples (`SaddleAndSpacelike.lean`)**:
  - `erratum_lemma_ld4_counterexample`: constructs a non-trivial maximal solution with `q ∈ invariantS \ stableSet 1 saddlePos`, `Ici 0 ⊆ I`, and `|(ψ s).1| → 0` as `s → +∞`.
  - `erratum_lemma_et_counterexample`: uses the same trajectory to prove `(ψ s).2.2 → -1` as `s → +∞`, giving a counterexample to divergence to `-∞`.
- **Amended theorems**: `lemma_ld4_alpha_right`, `lemma_ld4_alpha_left`, `lemma_et_eta_right`, and `lemma_et_eta_left` (`SaddleAndSpacelike.lean`) exclude both `W^{s/u}(p)` and `W^{s/u}(-p)`.

### 5. Lemma 3.16 Item (i) (`soliton_v2.tex`, L743–L748): Missing Guard for $\tau^2(s_0) \neq 1$, Missing $a$, and Swapped Local Extremum Thresholds

- **Source statement (`L746`)**: At a critical point $s_0$ of $\tau$ for a non-trivial solution in $S$, states that $\tau^2(s_0) \neq 1$ and $a^2 \tau^2(s_0) \neq 1$; that for $\tau(s_0) > 0$, $s_0$ is a local minimum (respectively maximum) iff $\tau(s_0) > 1$ (respectively $0 < \tau(s_0) < 1$); and that for $\tau(s_0) < 0$, $s_0$ is a local minimum (respectively maximum) iff $\tau(s_0) < -1$ (respectively $-1 < \tau(s_0) < 0$).
- **Note**:
  1. In the proof at L751, $0 = \tau'(s_0) = \pm a\eta(s_0) + \alpha(s_0)$ together with $\alpha^2(s_0) = \eta^2(s_0)$ yields $a = 1$ only under the additional condition $\eta(s_0) \neq 0$. When $\eta(s_0) = \alpha(s_0) = 0$ and $a \neq 1$, $\tau'(s_0) = 0$ and $\tau(s_0)^2 = 1$ occur for non-trivial solutions.
  2. By Eq. (3.10) (L453), $\tau''(s_0) = \tau(s_0)(1 - a^2 \tau^2(s_0))$. Therefore the critical-value threshold involves $a\tau(s_0)$ rather than $\tau(s_0)$, and for $\tau(s_0) > 0$ the local minimum and maximum inequalities are reversed: $s_0$ is a local minimum iff $0 < a\tau(s_0) < 1$, and a local maximum iff $a\tau(s_0) > 1$ (while for $\tau(s_0) < 0$, local minimum corresponds to $a\tau(s_0) < -1$ and local maximum to $-1 < a\tau(s_0) < 0$).
- **Compiling counterexamples (`SaddleAndSpacelike.lean`)**:
  - `erratum_lemma_ld2a_tau_sq_one_counterexample`: with `a = 2` and `ψ(0) = (0, 1, 0) ∈ invariantS`, `ψ` is non-trivial, `τ'(0) = 0`, and `τ(0)^2 = 1`.
  - `erratum_lemma_ld2a_minmax_swap_counterexample`: with `a = 1` and `ψ(0) = (-2, 2, 1) ∈ invariantS`, `ψ` is non-trivial, `τ'(0) = 0`, and `τ(0) = 2 > 1` is a strict local maximum (`IsLocalMax`) and not a local minimum (`¬ IsLocalMin`).
- **Amended theorems**: `lemma_ld2a_crit` and `lemma_ld2a_crit_finite` (`SaddleAndSpacelike.lean`).

## Source & Attribution

- **Title**: *Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane*
- **Author(s)**: Fabio Nunes da Silva, Keti Tenenblat
- **Copyright**: Copyright © 2021 Fabio Nunes da Silva, Keti Tenenblat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07916 (`arXiv:2101.07916v2`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical coverage**: Every compiled definition, lemma, proposition, remark, theorem, and proof from Sections 2–4 of `soliton_v2.tex` (`arXiv:2101.07916v2`, lines 1–1114) is formalized:
  - Minkowski ambient geometry $\mathbb{R}_1^3$, upper-sheet hyperboloid $\mathbb{H}^2$, $O_1(3)$ Frenet invariance, Frenet equations (3.5), and an isometric bridge to intrinsic Levi-Civita `TauCeti.Manifold.geodesicCurvature` on `TauCeti.Mostow.HypSpace 1`.
  - Curve Shortening Flow (2.1), soliton solutions (Definition 2.1), one-parameter isometry groups (3.1), and the characterization Theorem 2.2 ($k(s) = \langle T(s), v\rangle_L$).
  - Causal orbit reduction (`canonVec1`, `canonVec2`, `canonVec3`), invariant sets $H, C, S$ (3.9), the autonomous ODE system (3.8), Remark 3.3, Propositions 3.1, 3.2, and 3.13, and Lemma 3.4.
  - Qualitative phase-plane analysis on $H \cup C$ (Lemmas 3.5–3.11) and $S$ (Lemmas 3.12, 3.14–3.19, including constructive nonemptiness of the stable/unstable manifolds of both saddles $\pm p = (0, 0, \pm 1)$).
  - Upper half-plane conformal chart, Green's-theorem area non-negativity, 1-corner Hopf Umlaufsatz, hyperbolic Gauss–Bonnet non-vanishing on simple 1-corner loops, Lemma 3.20, global extendability, closed topological embeddedness in $\mathbb{H}^2$ and `TauCeti.Mostow.HypSpace 1`, and Theorem 2.3 (both the 2-parameter non-constant-curvature family for every $v \neq 0$ and the universal global/embedded/asymptotic theorem).
  - Section 4 graph parametrization $\chi(u, w)$, coordinate ODE system (4.1), and the Figure 5 initial data (`section4_fig7_initial_cond`), instantiated as a genuine global non-constant-curvature soliton witness in `joint_nonvacuity_example`. The Maple-generated numerical figures (Figures 3–5) themselves lie outside formal verification.
- **Statement discrepancies**: Five mathematical discrepancies identified in compiled `soliton_v2.tex` statements are amended in the corresponding theorems and refuted literally by compiling counterexamples; see `## Formalization Notes`.

## Canonical Shared Carriers

The formalization builds directly on canonical upstream types and ODE/topology/geometry APIs:

- Ambient space & hyperboloid: `Minkowski3 := ℝ × EuclideanSpace ℝ (Fin 2)` with `TauCeti.lorentzForm` and `TauCeti.Hyperboloid.lorentzCross`; `Hyp2 := TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` (`PaperLib.Topology.GeometricManifolds.LorentzGeometry`, `PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon`).
- Isometric hyperbolic manifold & symmetries: `TauCeti.Mostow.LorentzGroup 1`, `TauCeti.Mostow.HypSpace 1`, and `TauCeti.Manifold.geodesicCurvature` (`TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature`).
- ODE existence & saddle manifolds: `ODE.exists_maximalSolutionOn_open` (`PaperLib.Analysis.ODE.AutonomousFlow`) and `ODE.exists_unique_analyticAt_planarSaddle_separatrix` (`PaperLib.Analysis.ODE.PlanarSeparatrix`).
- Turning angle, Jordan domains & Green's theorem: `TauCeti.angleDeriv`, `TauCeti.Contour.jordanSign` (`PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz`), `TauCeti.Green.green_ac_jordan` (`TauCeti.Analysis.Green.Jordan`), and `PaperLib.Topology.JordanCurve.Enclosure`.

## Module Map

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv-2101.07916.lean`](Papers/arxiv_2101_07916/) | Top-level umbrella export | Re-exports all 10 modules |
| [`MinkowskiFrame.lean`](Papers/arxiv_2101_07916/MinkowskiFrame.lean) | Minkowski space, $\mathbb{H}^2$, Frenet frame, Riemannian bridge | `Minkowski3`, `Hyp2`, `IsArcLengthCurve`, `geodesicCurv`, `frenet_tangent_deriv`, `frenet_normal_deriv`, `geodesicCurv_eq_manifold_geodesicCurvature` |
| [`SolitonCharacterization.lean`](Papers/arxiv_2101_07916/SolitonCharacterization.lean) | CSF, solitons, Lie flows (3.1), Theorem 2.2, Eq. (4.1) | `IsCSFSolution`, `IsCSFSoliton`, `lorentzFlowOfVec`, `soliton_iff_exists_vec`, `chart_arcLength_eq`, `chart_curvature_eq`, `section4_fig7_initial_cond` |
| [`SolitonODESystem.lean`](Papers/arxiv_2101_07916/SolitonODESystem.lean) | System (3.8), invariants `H/C/S`, symmetries, Lemma 3.4 | `canonVec1`, `canonVec2`, `canonVec3`, `invariantH`, `invariantC`, `invariantS`, `solitonODE`, `IsMaximalSolitonODESol`, `lemma_l1_trivial_iff`, `not_isTrivialSolitonODESol_of_mem_HC` |
| [`ReductionODE.lean`](Papers/arxiv_2101_07916/ReductionODE.lean) | Causal orbits, Remark 3.3, Propositions 3.1, 3.2, 3.13 | `exists_lorentzGroup_canonVec_of_ne_zero`, `frameProjCurve`, `prop_p1`, `prop_p2_exists_curve`, `exists_lorentzGroup_det_one_of_geodesicCurv_eq`, `prop_pex` |
| [`HyperbolicHorocycles.lean`](Papers/arxiv_2101_07916/HyperbolicHorocycles.lean) | Qualitative ODE analysis on $H \cup C$ | `lemma_l2_alpha_crit`, `lemma_l2_tau_crit`, `lemma_l3_pos`, `lemma_l3_neg`, `lemma_l4_unique_crit`, `lemma_l5_alpha_tendsto`, `lemma_l6_eta_tendsto`, `lemma_l7_tau_bounded_two_crit`, `lemma_lb8_global` |
| [`SaddleAndSpacelike.lean`](Papers/arxiv_2101_07916/SaddleAndSpacelike.lean) | Saddles $\pm p$, separatrices, ODE analysis on $S$ | `saddlePos`, `saddleNeg`, `lemma_ld1_equilibria`, `lemma_ld1_eigenvalues`, `stableSet_saddlePos_diff_nonempty`, `lemma_ld2_alpha_crit`, `lemma_ld4_alpha_right`, `lemma_ld2a_crit`, `lemma_ld2a_crit_finite`, `lemma_ld6_tau_bounded`, `lemma_et_eta_right`, `lemma_ld7_global` |
| [`UpperHalfPlaneModel.lean`](Papers/arxiv_2101_07916/UpperHalfPlaneModel.lean) | UHP conformal model, curvature, Green area | `hyp2ToUHP`, `uhpToMinkowski3`, `geodesicCurv_eq_uhp`, `jordanSign_mul_integral_re_deriv_div_im_nonneg` |
| [`GaussBonnetEmbedded.lean`](Papers/arxiv_2101_07916/GaussBonnetEmbedded.lean) | 1-corner Hopf Umlaufsatz & hyperbolic Gauss–Bonnet | `integral_geodesicCurv_ne_zero_of_simple_corner_loop` |
| [`AsymptoticInjectivity.lean`](Papers/arxiv_2101_07916/AsymptoticInjectivity.lean) | Lemma 3.20, injectivity, properness, closed embedding | `lemma_coro1_ode`, `lemma_coro1_soliton`, `lemma_coro1_soliton_hypSpace`, `closedEmbedding_of_global_soliton` |
| [`MainTheorem.lean`](Papers/arxiv_2101_07916/MainTheorem.lean) | Global extension, Theorem 2.3, joint non-vacuity | `exists_global_soliton_extension`, `theorem_c2t2_two_param_family`, `theorem_c2t2_universal_global_embedded`, `theorem_c2t2`, `joint_nonvacuity_example` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_07916'
lake exe axioms --module 'Papers.arxiv_2101_07916'
```
