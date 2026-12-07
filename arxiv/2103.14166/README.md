# Variational Symplectic Accelerated Optimization on Lie Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`, 2021-03-25; compiled LaTeX source
`CDC21.1.tex`).

## Source & Attribution

- **Title**: *Variational Symplectic Accelerated Optimization on Lie Groups*
- **Author(s)**: Taeyoung Lee, Molei Tao, Melvin Leok
- **Copyright**: Copyright © 2021 Taeyoung Lee, Molei Tao, Melvin Leok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14166 (`arXiv:2103.14166v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every mathematical definition, equation, proposition (Propositions 1–5),
  convergence guarantee ($\mathcal{O}(t^{-p})$), explicit integrator step, product-group
  decomposition, Wahba SVD global optimality result, camera reprojection gradient formula, and
  splitting/group-preservation result in `CDC21.1.tex` (Sections II–V)
  is formalized.
- **Experimental observations**: Numerical simulation runs, MATLAB `lsqnonlin` / `ode45` solver
  timings, empirical convergence-rate plots (Figures 1–6), and dataset measurements on random
  matrices and the KITTI benchmark in Section V are experimental numerical simulations rather than
  mathematical claims.

## Formalization Notes

- **Proposition 5, Eq. (40) (`CDC21.1.tex:458`, `arXiv:2103.14166v1`)**:
  The printed recursive discrete momentum update on $\mathsf{SO}(3)$,
  $$\mu_{k+1} = F_k^T \mu_k - \frac{h_k\theta_k}{2} \nabla_{\mathsf{L}} \mathsf{f}_k - \frac{h_k\theta_k}{2} \nabla_{\mathsf{L}} \mathsf{f}_{k+1},$$
  omits the $F_k^T$ coadjoint action on $-\frac{h_k\theta_k}{2}\nabla_{\mathsf{L}}\mathsf{f}_k$ and evaluates $\theta$ at $t_k$ rather than $t_{k+1}$ in the final term when specializing Proposition 3, Eq. (27) (`CDC21.1.tex:349`) via $\mathrm{Ad}^*_{F_k}\eta = F_k^T\eta$ (`CDC21.1.tex:428`).
  - **Counterexample**: `Papers.arxiv_2103_14166.eqn_mukp_SO3_counterexample` (`Papers/arxiv_2103_14166/SO3Integrator.lean`) constructs concrete data satisfying all standing and local hypotheses of Proposition 5 ($J = I \succ 0$, $p = 2$, $C = 1$, $t_0 = 1 < t_1 = 2$, $R_0 = I$, $F_0 = \exp(\frac{\pi}{2}\hat e_1) \in \mathsf{SO}(3)$, and the smooth Wahba objective $\mathsf{f}(R) = \frac{1}{2}\|e_1 e_2^T - R\|_F^2$) and proves under standard Lean axioms that the discrete momentum differs strictly from both the printed right-hand side and the parenthesized $\theta_0$-only variant.
  - **Repair and downstream results**: `Papers.arxiv_2103_14166.so3MomentumPlus_bregman_true` (`Papers/arxiv_2103_14166/SO3Integrator.lean`) proves the exact update
    $$\mu_{k+1} = F_k^T \!\left(\mu_k - \frac{h_k\theta_k}{2}\nabla_{\mathsf{L}}\mathsf{f}_k\right) - \frac{h_k\theta_{k+1}}{2}\nabla_{\mathsf{L}}\mathsf{f}_{k+1}$$
    for arbitrary symmetric $J$ and differentiable $\mathsf{f}$. All downstream results use this exact form, including `Papers.arxiv_2103_14166.elgviStep`, `Papers.arxiv_2103_14166.elgviStep_satisfies_discreteMomentum` (`Papers/arxiv_2103_14166/VariationalSchemes.lean`, `CDC21.1.tex:593`), and `Papers.arxiv_2103_14166.so3ProdEuc_momentumPlus_eq` (`Papers/arxiv_2103_14166/ProductIntegrator.lean`, `CDC21.1.tex:492`).

## Module Map

| Module | Paper Section | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_14166.lean` | Umbrella | Re-exports all 12 paper modules |
| `Papers/arxiv_2103_14166/ExtendedMechanics.lean` | Sec. II preamble | Left-trivialized kinematics (Eq. (1)), inertia operators, coadjoint actions, associated curves (Eq. (2)), extended action (Eq. (3)) |
| `Papers/arxiv_2103_14166/ExtendedContinuous.lean` | Sec. II.A | Continuous Euler–Lagrange (Eq. (4)) and momentum Euler–Poincaré (Eq. (5)) equations, variation IBP |
| `Papers/arxiv_2103_14166/ExtendedDiscrete.lean` | Sec. II.B | Discrete kinematics (Eq. (6)), action sum (Eq. (7)), Prop. 1 (Eqs. (8)–(9)), discrete energies (Eqs. (11)–(13)), extended discrete Legendre transforms (Eqs. (14)–(17)) |
| `Papers/arxiv_2103_14166/BregmanContinuous.lean` | Sec. III.A | Bregman Lagrangian (Eq. (19)), left-trivialized gradient (Eq. (20)), Prop. 2 (Eqs. (21)–(22)), Riemannian bridge, $\mathcal{O}(t^{-p})$ convergence rate |
| `Papers/arxiv_2103_14166/BregmanDiscrete.lean` | Sec. III.B | Discrete Bregman Lagrangian (Eq. (23)), Prop. 3 (Eqs. (26)–(29)), self-adjointness and time-reversal symmetry |
| `Papers/arxiv_2103_14166/EuclideanIntegrator.lean` | Sec. IV.A | Continuous ODE (Eq. (30)), $\mathcal{O}(t^{-p})$ rate, discrete kinetic energy (Eq. (31)), Prop. 4 (Eqs. (32)–(33)), explicit $\Delta x_k$ solve |
| `Papers/arxiv_2103_14166/SO3LieCalculus.lean` | Sec. IV.B | Hat/vee calculus, $J_d$ metric (Eq. (34)), $\mathrm{Ad}$/$\mathrm{ad}$/$\mathrm{Ad}^*$/$\mathrm{ad}^*$, Rodrigues formula, explicit $\arcsin$ update (Eq. (41)) |
| `Papers/arxiv_2103_14166/WahbaReprojection.lean` | Sec. V.A.1–2, V.B | Wahba objective (Eq. (42)), SVD optimality, left-trivialized gradient; camera projection, dehomogenization, reprojection error (Eq. (43)), partial gradients |
| `Papers/arxiv_2103_14166/SO3Integrator.lean` | Sec. IV.B | Continuous `SO(3)` Bregman ODE (Eqs. (35)–(36)), Prop. 5 (Eqs. (39)–(41)), repaired Eq. (40), `eqn_mukp_SO3_counterexample`, `arcsin` solver |
| `Papers/arxiv_2103_14166/ProductIntegrator.lean` | Sec. IV.C | Continuous and discrete decomposition of Bregman variational integrators on $\mathsf{SO}(3) \times \mathbb{R}^n$ |
| `Papers/arxiv_2103_14166/VariationalSchemes.lean` | Sec. V.A.3–4 | Fixed-step `ELGVI`, Strang splitting `SPLT` ($\phi_{h/2} \circ \psi_h \circ \phi_{h/2}$) with exact ODE flow certificates, `SO(3)` conservation, `Lie-NAG-C = SPLT|_{p=2}` |
| `Papers/arxiv_2103_14166/NonVacuity.lean` | All sections | Unconditional non-degenerate joint-hypothesis witnesses for Propositions 1–5, product integrators, Wahba/reprojection, and `ELGVI` |

Supporting paper-independent library modules in `PaperLib/`:
- `PaperLib/Geometry/Lie/SpecialOrthogonalExt.lean`: smooth Lie-group structure on `SO(n)` / `SU(n)`, exponential, left-translation differential, adjoint, and Killing-form APIs.
- `PaperLib/Geometry/Riemannian/HessianUpperComparison.lean`: Riemannian Hessian upper comparison and smooth half-squared distance potential on normal balls.
- `PaperLib/Optimization/RiemannianGradient/AcceleratedBregman.lean`: Riemannian Bregman Euler–Lagrange curves, Lyapunov functional, and $\mathcal{O}(t^{-p})$ convergence rate.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2103_14166
```
