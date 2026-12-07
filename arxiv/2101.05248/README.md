# Solving Min-Max Optimization with Hidden Structure via Gradient Descent Ascent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis, and
Georgios Piliouras, *Solving Min-Max Optimization with Hidden Structure via Gradient Descent
Ascent* (`arXiv:2101.05248v1`).

## Source & Attribution

- **Title**: *Solving Min-Max Optimization with Hidden Structure via Gradient Descent Ascent*
- **Author(s)**: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Georgios Piliouras
- **Copyright**: Copyright © 2021 Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05248 (`arXiv:2101.05248v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, claim, theorem, and corollary in Sections 2–4 and Appendices A–D
of `arXiv:2101.05248v1` is formalized and proved with zero `sorry`s in `Papers/arxiv-2101.05248/`,
strictly inside `namespace Papers.arxiv_2101_05248`, with exact repairs and machine-checked
counterexamples for two source discrepancies documented under
[## Formalization Notes](#formalization-notes) (omitted gradient-flow completeness in the
reparametrization lemma/theorem and a sign error in the equilibrium Lagrange multiplier
$\lambda^* = \log 2$ for constrained Goodfellow GAN). Numerical trajectory illustrations
accompanying the preprint are outside the formal theorem statements and are not re-executed as
numerical plots, though all underlying mathematical models (1D regularized WGAN, hidden bilinear
Rock–Paper–Scissors, and constrained Goodfellow GAN) are formally proved.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2101.05248.lean` | Package umbrella re-exporting all sections and appendices |
| `Papers/arxiv-2101.05248/Background.lean` | Umbrella for Appendix A (`Background/{Dynamical,Conjugacy,ConvexMinimax}.lean`), recalling reusable ODE stability/conjugacy theory in `PaperLib.Analysis.ODE.{DomainStability,StabilityConjugacy}` and Kneser–Fan minimax in `PaperLib.Optimization.Minimax.FanMinimax` |
| `Papers/arxiv-2101.05248/Background/Dynamical.lean` | Appendix A.1: equilibria, invariance, Lyapunov stability, LaSalle invariance, pointwise convergence (`PaperLib.Analysis.ODE.DomainStability`) |
| `Papers/arxiv-2101.05248/Background/Conjugacy.lean` | Appendix A.1: topological, diffeomorphic, and flow conjugacy of stability (`PaperLib.Analysis.ODE.StabilityConjugacy`) |
| `Papers/arxiv-2101.05248/Background/ConvexMinimax.lean` | Appendix A.2–A.3: first/second-order convexity and strong convexity, Kneser–Fan and Sion minimax (`PaperLib.Optimization.Minimax.FanMinimax`) |
| `Papers/arxiv-2101.05248/Defs.lean` | Umbrella for Section 2 & Appendix B (`Defs/{Sigmoid,Games,Reparam,Transformed,Instances}.lean`) |
| `Papers/arxiv-2101.05248/Defs/Sigmoid.lean` | Sigmoid/logit diffeomorphism, convex-concave predicates, von Neumann solutions |
| `Papers/arxiv-2101.05248/Defs/Games.lean` | Separable `HiddenGame`, `HiddenBilinearGame`, GDA vector fields, block gradient chain rules |
| `Papers/arxiv-2101.05248/Defs/Reparam.lean` | Complete gradient flows, `lemma_reparametrization`, `gradFlowRange`, `reparamMap` |
| `Papers/arxiv-2101.05248/Defs/Transformed.lean` | Transformed operator system `transformedVec`, `theorem_reparametrization`, `IsSafeInit` |
| `Papers/arxiv-2101.05248/Defs/Instances.lean` | Concrete games: `evalHiddenGame`, `sigmoidHiddenGame`, `wganHiddenGame`, `rpsHiddenBilinearGame` |
| `Papers/arxiv-2101.05248/Stability.lean` | Umbrella for Section 3.1 & Appendix C.1 (`Stability/{Lyapunov,HiddenStability}.lean`) |
| `Papers/arxiv-2101.05248/Stability/Lyapunov.lean` | Integral Lyapunov potential, `lemma_lyapunov_function`, `claim_omega_interior`, operator/sigmoid stability |
| `Papers/arxiv-2101.05248/Stability/HiddenStability.lean` | Regular values, `outputSqDist`, Hidden Stability Theorem (`th_hidden_meta_stability`), non-vacuity witness |
| `Papers/arxiv-2101.05248/StrictConvergence.lean` | Section 3.2, Appendix C.2.1, Section 4: `lemma_las`, `th_strict_convergence`, `cor_global_conv`, non-hidden corollaries, 1D WGAN |
| `Papers/arxiv-2101.05248/BlowupCounterexample.lean` | Finite-time blowup counterexamples (`blowup_lemma_reparam_incomplete`, `blowup_gda_hidden_bilinear_incomplete`) |
| `Papers/arxiv-2101.05248/Regularization.lean` | Section 3.3, Appendix C.3, Appendix D.3: `th_regularization_main`, `th_regularization_rate`, RPS exponential rate |
| `Papers/arxiv-2101.05248/Hamiltonian.lean` | Appendix C.2.2: Modified Hamiltonian Gradient Descent (`th_hamiltonian_main`) |
| `Papers/arxiv-2101.05248/GoodfellowGAN.lean` | Appendix D.2: constrained sigmoid Goodfellow GAN (`goodfellow_convergence`, `goodfellow_lagrange_erratum_sign`) |
| `Papers/arxiv-2101.05248/GANConnections.lean` | Umbrella for Appendix D.1 (`GAN/{VanillaGAN,FGAN,FGANNonRealizable,WassersteinGAN}.lean`) |
| `Papers/arxiv-2101.05248/GAN/VanillaGAN.lean` | Appendix D.1.1: Vanilla GAN optimal discriminator/generator, min-max, max-min, non-realizable equilibrium |
| `Papers/arxiv-2101.05248/GAN/FGAN.lean` | Appendix D.1.2: $f$-GAN best responses, Csiszár $f$-divergence bridge, realizable min-max and max-min |
| `Papers/arxiv-2101.05248/GAN/FGANNonRealizable.lean` | Appendix D.1.2: non-realizable $f$-GAN minimax (`lemma_f_non_realizable`) and squared Hellinger `Fin 2` witness |
| `Papers/arxiv-2101.05248/GAN/WassersteinGAN.lean` | Appendix D.1.3: WGAN Kantorovich–Rubinstein duality, best responses, min-max, and max-min |

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2101.05248v1`) | Lean Declaration (`Papers.arxiv_2101_05248.*`) |
| --- | --- |
| Convex-concave & von Neumann solution defs (`contents/preliminaries.tex:6`) | `IsConvexConcave`, `IsStrictlyConvexConcave`, `vonNeumannSolutions` |
| Lemma 1 (`contents/theorems/lemma_reparam.tex`) | `lemma_reparametrization`, `lemma_reparametrization_local` (counterexample without completeness: `blowup_lemma_reparam_incomplete`) |
| Range of gradient flow def (`contents/preliminaries.tex:101`) | `gradFlowRange` |
| Theorem 1 (`contents/theorems/th_reparam.tex`) | `theorem_reparametrization`, `theorem_reparametrization_on` (counterexample without completeness: `blowup_gda_hidden_bilinear_incomplete`) |
| Safety conditions def (`contents/preliminaries.tex:116`) | `IsSafeInit` |
| Lemma 2 (`contents/theorems/lemma_lyapunov.tex`) | `hccLyapunov`, `lemma_lyapunov_function` |
| Theorem 2 (`contents/theorems/th_stable.tex`) | `th_conv_conc_transformed` |
| Theorem 3 (`contents/theorems/th_stable_sigmoid.tex`) | `th_stability_sigmoid_main` |
| Theorem 4 (`contents/theorems/th_output_stable.tex`) | `IsRegularValue`, `outputSqDist`, `th_hidden_meta_stability`, `nonvacuity_th_hidden_meta_stability` |
| Lemma 3 (`contents/theorems/lemma_las.tex`) | `lemma_las` |
| Theorem 5 (`contents/theorems/th_strict_conv.tex`) | `th_strict_convergence` |
| Corollary 1 (`contents/theorems/corr_global_assymptotic.tex`) | `cor_global_conv` |
| Theorem 6 (`contents/theorems/th_regularization.tex`) | `th_regularization_main` |
| Theorem 7 (`contents/theorems/th_conv_rate.tex`) | `th_regularization_rate` |
| Section 4 WGAN example (`contents/insights.tex:30-41`) | `wganHiddenGame`, `wganHiddenGame_converges_to_zero` |
| Theorems 8–10, Appendix A.1 (`appendix/background_dynamical.tex`) | `IsLyapunovStable`, `IsAsymptoticallyStable`, `IsUnstable`, `lyapunov_stable`, `lyapunov_asymptoticallyStable`, `ApproachesSet`, `IsInvariant`, `lasalle_invariance`, `tendsto_of_mem_positiveLimitSet_of_isLyapunovStable`, `exists_tendsto_of_isCompact_of_subset_isLyapunovStable`, `isLyapunovStable_iff_diffeomorph`, `isFlowLyapunovStable_iff_of_isSemiconjugacy` |
| Theorems 11–12, Appendix A.2 (`appendix/background_convex.tex`) | `convexOn_iff_tangent_le`, `strictConvexOn_iff_tangent_lt`, `strongConvexOn_iff_tangent_le`, `strongConvexOn_univ_iff_hessian_ge` |
| Corollary 2, Appendix A.3 (`appendix/background_games.tex`) | `kneserFan_minimax_real`, `kneserFan_exists_sSup_eq_maximinValue`, `sion_minimax_real` (backed by `PaperLib.Optimization.Minimax.FanMinimax`) |
| Corollary 3, Corollary 4, Corollary 5 (`appendix/convex.tex:165,235,300`) | `coro_non_hidden_lemma_las`, `coro_non_hidden_strict_las`, `coro_non_hidden_strict_convex_concave` |
| Claim 1 (`appendix/convex.tex:274`) | `claim_omega_interior` |
| Theorem 13 (`appendix/convex.tex:331`) | `modifiedHGDVec`, `th_hamiltonian_main` |
| Lemmas 4–8, Appendix D.1.1 Vanilla GAN (`appendix/gan_connections.tex:61-178`) | `lemma_vanilla_opt_d`, `lemma_vanilla_opt_g`, `lemma_vanilla_opt_maxmin`, `lemma_vanilla_opt_minmax`, `lemma_vanilla_non_realizable` |
| Lemmas 9–13, Appendix D.1.2 $f$-GAN (`appendix/gan_connections.tex:188-320`) | `lemma_f_opt_d`, `lemma_f_opt_g`, `lemma_f_opt_maxmin`, `lemma_f_opt_minmax`, `lemma_f_non_realizable`, `lemma_f_non_realizable_full_support`, `squaredHellinger_fin2_non_realizable_witness` |
| Lemmas 14–17, Appendix D.1.3 WGAN (`appendix/gan_connections.tex:334-418`) | `lemma_wgan_opt_d`, `lemma_wgan_opt_g`, `lemma_wgan_opt_maxmin`, `lemma_wgan_opt_minmax` |
| Theorem 14, Appendix D.2 Constrained Goodfellow GAN (`appendix/GANLagrange.tex:10`) | `goodfellowLagrange`, `goodfellow_lagrange_erratum_sign`, `goodfellow_convergence`, `goodfellow_convergence_outputs` |
| Appendix D.3 Hidden Bilinear Zero-Sum Game & RPS (`appendix/RockPaperScissor.tex:5-40`) | `HiddenBilinearGame`, `rpsHiddenBilinearGame`, `th_centered_regularization_rate`, `rps_centered_regularization_rate` |

## Formalization Notes

### 1. Omitted Gradient-Flow Completeness in Reparametrization and Global GDA Convergence

- **Location in `arXiv:2101.05248v1`**:
  - `Lemma 1` (`contents/theorems/lemma_reparam.tex:1-13`, restated in
    `appendix/preliminaries.tex:11-13`).
  - `Theorem 1` (`contents/theorems/th_reparam.tex:1-9`, restated in
    `appendix/preliminaries.tex:41-43`), and downstream global `[0, ∞)` GDA trajectory results
    (`Lemma 2`, `Theorem 2`, `Lemma 3`, `Theorem 5`, `Corollary 1`, `Claim 1`, `Theorem 7`, and
    `Theorem 13`).
- **Note**: The compiled statement of `Lemma 1` assumes only that
  $k : \mathbb{R}^d \to \mathbb{R}$ is $C^2$ and $h : \mathbb{R} \to \mathbb{R}$ is $C^1$, and
  asserts the existence of global unique solutions $\mathbf{x}(t)$ to $\dot{\mathbf{x}} = \nabla k(\mathbf{x})$
  and $\mathbf{z}(t) = \mathbf{x}(\int_0^t h(s)\,\mathrm{d}s)$ to $\dot{\mathbf{z}} = h(t)\nabla k(\mathbf{z})$.
  Similarly, `Theorem 1` assumes only $C^2$ operators $f_i, g_j$ and
  payoff $L$ without requiring completeness of the gradient flows $\dot{\mathbf{x}} = \nabla f_i(\mathbf{x})$
  and $\dot{\mathbf{y}} = \nabla g_j(\mathbf{y})$. Under $C^2$ (even $C^\infty$) regularity alone,
  both the gradient flow $\Sigma_1$ and the hidden-game GDA flow can blow up in finite time:
  1. For $k(x) = x^3 / 3$ on $\mathbb{R}$, $k \in C^\infty(\mathbb{R})$, yet $\dot{x} = x^2$ from
     $x(0) = 1$ blows up at $t = 1$ and admits no global solution on $\mathbb{R}$.
  2. For the $C^\infty$ hidden bilinear game $f(\theta) = \exp(\exp \theta) - \exp 1$, $g(\phi) = \phi$,
     $L(x, y) = x y$ (which has nowhere-vanishing operator gradients and unique saddle point $(0, 0)$),
     GDA from $(\theta_0, \phi_0) = (0, -2)$ blows up in time $\le 1$ and admits no global forward
     solution on $[0, \infty)$.
- **Machine-checked counterexamples** (`Papers/arxiv-2101.05248/BlowupCounterexample.lean`):
  - `Papers.arxiv_2101_05248.blowup_lemma_reparam_incomplete` (cubic Riccati potential `cubicPotential`).
  - `Papers.arxiv_2101_05248.blowup_gda_hidden_bilinear_incomplete` (double-exponential hidden
    bilinear game `doubleExpHiddenGame`).
- **Sharp repair**:
  - In `Defs/Reparam.lean`, `lemma_reparametrization` takes a single complete trajectory
    `(hx : ∀ u : ℝ, HasDerivAt x (gradient k (x u)) u)` from `x₀`, while
    `lemma_reparametrization_local` holds on any open interval `U` (and more generally any set `I`)
    containing the image of `∫_0^t h` over `J ∋ 0` without requiring global completeness on `ℝ`.
  - In `Defs/Transformed.lean`, `theorem_reparametrization`, `theorem_reparametrization_on`, and
    `theorem_reparametrization_Ico` require `HasCompleteGradFlow (G.f i)` and
    `HasCompleteGradFlow (G.g j)` for the coordinate reparametrization maps `reparamMap`, with
    `theorem_reparametrization_on` / `theorem_reparametrization_Ico` allowing the GDA curve `(θ, φ)`
    to be defined on any order-connected interval `J ∋ 0` or `[0, T)`.
  - The global operator-space stability and convergence theorems (`th_conv_conc_transformed`,
    `th_strict_convergence`, `cor_global_conv`, `th_regularization_rate`, `th_hamiltonian_main`)
    likewise require `HasCompleteGradFlow`. Moreover, for the Hidden Stability Theorem
    (`Theorem 4`, `th_hidden_meta_stability`), properness and the regular-value hypothesis already
    yield smooth compactly-supported localization without assuming `HasCompleteGradFlow` globally.

### 2. Sign of the Equilibrium Lagrange Multiplier in Theorem 14 (Constrained Goodfellow GAN)

- **Location in `arXiv:2101.05248v1`**: `Theorem 14` (`contents/theorems/GoodFellow.tex` and
  `appendix/GANLagrange.tex:79`).
- **Note**: For the Lagrangian
  $L(\mathbf{F}, \mathbf{G}, \lambda) = \sum_x p_{\mathrm{data}}(x)\log G(x) + \sum_x F(x)\log(1 - G(x)) + \lambda(\sum_x F(x) - 1)$,
  the partial derivative with respect to $F(x)$ is $\log(1 - G(x)) + \lambda$. Line 79 of
  `appendix/GANLagrange.tex` writes
  $\frac{\partial L}{\partial f_i}(p_{\mathrm{data}}, \tfrac{1}{2}\mathbf{1}, \lambda) = 0 \implies \lambda = \log(\tfrac{1}{2})$.
  However, at $G(x) = 1/2$, $\log(1 - 1/2) + \log(1/2) = -2\log 2 \neq 0$; the unique root is
  $\lambda^* = -\log(1/2) = \log 2$.
- **Machine-checked counterexample** (`Papers/arxiv-2101.05248/GoodfellowGAN.lean`):
  - `Papers.arxiv_2101_05248.goodfellow_lagrange_erratum_sign`.
- **Sharp repair**: Replacing $\lambda^* = \log(1/2)$ by $\lambda^* = \log 2$ in the generalized
  Lyapunov function `goodfellowLyapunov` restores the exact monotonicity and LaSalle invariance
  argument, yielding global convergence to $(p_{\mathrm{data}}, \frac{1}{2}\mathbf{1}, \log 2)$
  (`goodfellow_convergence`, `goodfellow_convergence_outputs`).

### 3. Full-Support Positivity Guards and Boundary Extension in Appendix D.1 GAN Equilibria

- **Location in `arXiv:2101.05248v1`**: `Lemmas 4, 6, 7, 8, 9, 11, 12, 13, 17`
  (`appendix/gan_connections.tex:61-418`).
- **Note**:
  1. **Full-support positivity guards**: The formalizations make explicit the standing full-support
     positivity hypotheses `∀ x, 0 < pData x` (across `Lemmas 4, 6, 7, 8, 9, 11, 12, 13, 17`)
     and `∀ x, 0 < pG x` (in `Lemmas 9, 11`), together with `DifferentiableOn ℝ f (Set.Ioi 0)` in
     `Lemmas 9, 11, 12, 13`. In particular, uniqueness of the max-min discriminator in `Lemma 7`,
     `Lemma 12`, and `Lemma 17` genuinely fails when `pData x = 0` for some coordinate `x`, because
     any discriminator perturbation at a zero-mass coordinate leaves the payoff unchanged.
  2. **Boundary extension in `Lemma 13`** (`appendix/gan_connections.tex:296-320`): When the
     minimizing generator $p_{G^*} \in \mathcal{G}$ places zero mass on a coordinate
     $x \in \mathcal{N}$ and the recession limit $c = \lim_{t \to 0^+} t f(1/t)$ lies outside
     $\mathrm{dom}(f^*)$ (as for squared Hellinger $f(u) = (\sqrt{u} - 1)^2$, where $c = 1$ and
     $f^*(1) = \infty$), $D^*(x) = c$ lies on the closure boundary of $\mathrm{dom}(f^*)$ rather
     than inside $\mathrm{dom}(f^*)$. Both the general minimax characterization with boundary
     extension (`lemma_f_non_realizable`) and the genuine interior saddle-point theorem under full
     support or $c \in \mathrm{dom}(f^*)$ (`lemma_f_non_realizable_full_support`) are proved in
     `Papers/arxiv-2101.05248/GAN/FGANNonRealizable.lean`.

### 4. Minor Proof-Display Clarifications

The following localized proof-display typos in `arXiv:2101.05248v1` do not invalidate the stated
theorems:

- **`appendix/convex.tex:475`** (proof of `Theorem 7`): Writes
  $\dot{H} \le -\lambda r(t) \le -\frac{2\kappa\lambda}{2} H(t)$, omitting the factor $1/2$ from
  line 441 ($\dot{H} \le -\frac{\lambda}{2} r(t)$). Combining $\dot{H} \le -\frac{\lambda}{2} r(t)$
  with $H(t) \le \frac{r(t)}{2\kappa}$ (line 470) still yields $\dot{H} \le -\lambda\kappa H(t)$
  and the stated theorem (`th_regularization_rate`) verbatim.
- **`appendix/gan_connections.tex:275,287`** (proof of `Lemma 12`): Line 275 cites `Lemma 5`
  instead of `Lemma 10`, and line 287 writes
  $V(G_{D_{\mathrm{const}}}^*, D_{\mathrm{const}}) = D + f^*(D)$ in place of $D - f^*(D)$. The
  stated conclusion $D^*(x) = f'(1)$ holds verbatim (`lemma_f_opt_minmax`).
- **`appendix/gan_connections.tex:306`** (proof of `Lemma 13`): Cites `Lemma 12` where `Lemma 11`
  is applied.
