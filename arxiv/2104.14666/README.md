# The Effects of Degree Distributions in Random Networks of Type-I Neurons

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, Ott/Antonsen continuum reductions, coordinate
equivalences, degree-distribution families, and steady-state bifurcation results of Carlo R. Laing,
*"The effects of degree distributions in random networks of Type-I neurons"*, `arXiv:2104.14666v1`
(`arXiv:2104.14666`, submitted 2021-04-29; published in *Physical Review E* **103**, 052305, 2021).

## Formalization Notes

The notes below record two localized statement discrepancies encountered while formalizing the staged
LaTeX source `revised.tex` of Carlo R. Laing, *"The effects of degree distributions in random
networks of Type-I neurons"*, `arXiv:2104.14666v1` (`arXiv:2104.14666`, 2021-04-29; *Phys. Rev. E*
**103**, 052305, DOI: `10.1103/PhysRevE.103.052305`). All subsequent synaptic equations, the Cayley
equivalence between the gap-junction order-parameter and firing-rate/voltage formulations, the
homogeneous ($k = \langle k \rangle$) reduction, and the quiescent stability analysis are
unaffected, and both the sharp amended statements and explicit counterexamples on non-degenerate
domain carriers are formalized in Lean.

---

### 1. Threshold Velocity Factor `v(π) = 2` in the Firing-Rate Flux Integral

- **Source location**: Section II.A, Eq. (10) (`revised.tex` lines 212–216, `arXiv:2104.14666v1`):
  $$\widehat{F}(\mathbf{k}, t) = \int_{-\infty}^{\infty} f(\pi, \eta \mid \mathbf{k}, t)\, d\eta = \frac{1}{\pi}\mathrm{Re}\left(\frac{1 - \bar{b}(\mathbf{k}, t)}{1 + \bar{b}(\mathbf{k}, t)}\right).$$
- **Description**: As stated in the immediately preceding prose (lines 212–213), the instantaneous
  firing rate $\widehat{F}(\mathbf{k}, t)$ is the expected probability flux $v(\theta, \mathbf{k},
  \eta, t)\, f(\theta, \eta \mid \mathbf{k}, t)$ across the spiking threshold $\theta = \pi$. At
  $\theta = \pi$, $\cos \pi = -1$, so the theta-neuron velocity (line 191) evaluates identically to
  $v(\pi, \mathbf{k}, \eta, t) = 1 - (-1) + (1 + (-1))[\eta + I(\mathbf{k}, t)] = 2$ for every
  $\eta$ and input $I$. Evaluating the unscaled marginal density integral $\int_{-\infty}^{\infty}
  f(\pi, \eta \mid \mathbf{k}, t)\, d\eta$ on the Poisson Ott/Antonsen manifold instead yields
  $\frac{1}{2\pi}\mathrm{Re}\left(\frac{1 - \bar{b}}{1 + \bar{b}}\right)$, i.e. half of the right-hand
  side, whereas including the threshold flux factor $v(\pi, \mathbf{k}, \eta, t) = 2$ inside the
  integral recovers $\frac{1}{\pi}\mathrm{Re}\left(\frac{1 - \bar{b}}{1 + \bar{b}}\right)$ exactly.
  All subsequent equations in the paper use the right-hand expression $F(b) = \frac{1}{\pi}
  \mathrm{Re}\left(\frac{1 - \bar{b}}{1 + \bar{b}}\right)$, which is unaffected.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_14666/ThetaNeuron.lean`):
  - `Papers.arxiv_2104_14666.integral_ottAntonsenJointDensity_pi`: proves that the unscaled
    marginal integral equals `(1 / 2) * firingRateFromOrderParam (α (η₀ + Δ * I))`.
  - `Papers.arxiv_2104_14666.integral_ottAntonsenJointDensity_pi_ne_firingRate` and
    `Papers.arxiv_2104_14666.erratum1_uniform_counterexample`: prove that for every Lorentzian
    parameter pair `η₀ : ℝ`, `0 < Δ` and uniformly sub-unit holomorphic `α` (and concretely at
    `η₀ = 1`, `Δ = 1 / 20`, `α = 0`), the unscaled integral (`1 / (2π)`) strictly differs from
    `firingRateFromOrderParam` (`1 / π`).
  - `Papers.arxiv_2104_14666.integral_thetaFlux_pi`: proves the exact flux identity
    `∫ η, thetaVelocity (η + I_val) π * f(π, η) dη = firingRateFromOrderParam (α (η₀ + Δ * I))`.

---

### 2. Degree-Scaled Self-Conductance `g k / ⟨k⟩` in the Gap-Junction Ott/Antonsen Reduction

- **Source location**: Section III.A, Eqs. (32), (39), and (40)–(41) (`revised.tex` lines 600–601,
  636, and 641–643) versus Eq. (27) (`revised.tex` line 574) (`arXiv:2104.14666v1`).
- **Description**: In the discrete gap-junction network (Eqs. (19)–(24), lines 518–564) and
  the continuum phase velocity Eq. (27) (lines 574–575),
  $$v(\eta, \theta, k, t) = 1 - \cos\theta - \frac{g k}{\langle k \rangle}\sin\theta + (1 + \cos\theta)[\eta + g T(k, t)],$$
  a neuron of degree $k$ experiences diffusive self-leak proportional to its relative degree
  $k / \langle k \rangle$ from summing $\frac{g}{\langle k \rangle}\sum_l A_{jl}(V_l - V_j)$.
  Applying the Ott/Antonsen ansatz and Lorentzian residue evaluation to Eqs. (26)–(27) therefore
  produces the self-conductance coefficient $\gamma(k) = g k / \langle k \rangle$ in the
  $(1 - b^2)/2$ term of Eq. (32) (and correspondingly $-(g k / \langle k \rangle) w$ in Eq. (39),
  $-(g k / \langle k \rangle)\phi$ in Eq. (40), and $g[T(k, t) - (k / \langle k \rangle) V(k, t)]$
  in Eq. (41)), whereas lines 600–643 carry over the all-to-all coefficient $g$ from homogeneous
  networks ($k = \langle k \rangle$). Notably, the Cayley equivalence between Eq. (32), Eq. (39),
  and Eqs. (40)–(41) (lines 652–653) holds identically for any local conductance parameter
  $\gamma$, and the homogeneous ($k = \langle k \rangle$) reduction and quiescent stability analysis
  are completely unaffected.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_14666/GapJunctionNetwork.lean`):
  - `Papers.arxiv_2104_14666.ottAntonsen_gapJunction_orderParam_reduction`: proves the exact
    Ott/Antonsen reduction of Eqs. (26)–(27) to `gapScaledOrderParamRHS` (`γ = g * k / mk`).
  - `Papers.arxiv_2104_14666.gapScaledOrderParamRHS_eq_printed`: confirms agreement when
    `k = mk ≠ 0`.
  - `Papers.arxiv_2104_14666.gapScaledOrderParamRHS_ne_printed` and
    `Papers.arxiv_2104_14666.erratum2_twoDegree_counterexample`: prove strict inequality whenever
    `g ≠ 0`, `mk ≠ 0`, `k ≠ mk`, and `b ^ 2 ≠ 1`, instantiated on a concrete two-degree probability
    distribution (`k ∈ {50, 150}`, weights `1 / 2`, `mk = 100`, `g = 2 / 5`, `Δ = 1 / 100`,
    `η₀ = 0`) across Eqs. (32), (39), (40), and (41).
  - `Papers.arxiv_2104_14666.hasDerivAt_gapOrderParam_iff_w` and
    `Papers.arxiv_2104_14666.hasDerivAt_gapOrderParam_iff_firingRate_voltage`: prove the complete
    equivalence `b ↔ w ↔ (φ, V)` parameterized over general `γ : ℝ`, covering both `γ = g` and
    `γ = g * k / mk`.

## Source & Attribution

- **Title**: *The effects of degree distributions in random networks of Type-I neurons*
- **Author(s)**: Carlo R. Laing
- **Copyright**: Copyright © 2021 Carlo R. Laing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14666 (`arXiv:2104.14666`, formalized from staged source `revised.tex` corresponding to `arXiv:2104.14666v1`); DOI: https://doi.org/10.1103/PhysRevE.103.052305; Published (math.DS, DOI 10.1103/PhysRevE.103.052305)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `namespace Papers.arxiv_2104_14666` are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and
zero open-conjecture hypotheses.

- **Formalized analytical content**: Every mathematical model, exact coordinate change, Fourier /
  Poisson / residue identity, Ott/Antonsen PDE-to-ODE reduction, assortativity factorization,
  Grönwall out-degree independence proof, steady-state self-consistency equation, concavity /
  uniqueness / multistability mechanism, and conductance-based Morris–Lecar network and threshold
  equation across Sections I–IV and Appendix A of `revised.tex` is formalized (Section V is a prose
  summary).
- **Empirical numerical figures**: Numerical bifurcation curves computed via pseudo-arclength
  continuation and Euler-integrated finite-size (`N = 500`, `N = 2500`) network simulations plotted
  in Figures 1–14 — including Section IV's empirical Morris–Lecar simulations under Gaussian and
  uniform excitability distributions (Figures 11–12, where the Lorentzian Ott/Antonsen residue
  closure does not apply analytically, while the underlying finite-network Morris–Lecar ODEs
  `IsMLSynapticSolution` and `IsMLGapSolution` in `MorrisLecar.lean` allow arbitrary heterogeneity
  vectors `Ihet : Fin N → ℝ`) — are computational illustrations in the source paper rather than
  formal mathematical theorems. At key benchmark parameters from those figures — including the
  excitatory bistability (`σ = 10`) versus monostability (`σ = 90`) transition in Figure 5, the
  linearly stable quiescent fixed point at positive drive (`η₀ = 0.0005 > 0`) in Section III.B, and
  the Morris–Lecar SNIC fold current `I₀ ≈ 39.693455` in Appendix A — rigorous analytical theorems
  are proved directly.

## Mathematical Overview & Section-to-Module Mapping

| Paper Section (`revised.tex`) | Lean Module | Highlighted Results |
|:--- |:--- |:--- |
| Sec. II.A & III.A foundations (lines 134–217, 506–607) | `Papers/arxiv_2104_14666/ThetaNeuron.lean` | Lorentzian PDF normalization and upper-half-plane residue theorem (`integral_uhp_mul_lorentzianPdf`); theta-neuron SNIC bifurcation trichotomy and QIF `V = tan (θ / 2)` diffeomorphism (`hasDerivAt_tan_half_of_theta`, `hasDerivAt_two_arctan_of_qif`); Poisson Ott/Antonsen phase manifold, continuity PDE (`ottAntonsen_theta_continuity_pde`, `ottAntonsen_gapJunction_continuity_pde`), and threshold firing-rate flux (`integral_thetaFlux_pi`). |
| Sec. II.B, III.B, IV & Appendix A (lines 150–152, 271–314, 348–404, 471–484, 523–527, 798–800, 974–1023) | `Papers/arxiv_2104_14666/MorrisLecar.lean` | Directed/undirected `0–1` adjacency matrices and degree conservation; uniform (`uniformDegreePdf`), `100`-point midpoint (`midpointDegreeNode`, `midpointDegreeWeight`), and shifted symmetric Beta (`betaDegreePdf`) degree distributions with exact normalization, mean, and variance formulas; synaptic and gap-junction Morris–Lecar network ODEs with arbitrary drive heterogeneity, gating forward invariance (`mlSynaptic_forward_invariance`), synchronized manifold reduction, and SNIC fold threshold enclosure `\|I_fold - 39.693455\| < 10⁻³` (`exists_mlFoldThreshold_near`). |
| Sec. II.A & II.B dynamics (lines 134–263) | `Papers/arxiv_2104_14666/SynapticNetwork.lean` | Discrete synaptic theta network and exact impulse-decay response with `1 / τ` spike jumps (`hasDerivAt_synapticSpikeTrainResponse_of_not_mem`, `synapticSpikeTrainResponse_jump`); degree-based Ott/Antonsen reduction (`synaptic_ottAntonsen_reduction`); neutral directed assortativity, reduced scalar-drive system, Grönwall proof of dynamical out-degree independence (`synaptic_outDegree_independence_gronwall`), and closed unit-disk forward invariance (`reducedSynapticSystem_unitDisk_invariance`). |
| Sec. II.B steady states & Fig. 5 (lines 250–495) | `Papers/arxiv_2104_14666/SynapticEquilibria.lean` | Steady-state transfer function `steadyFiringRate` and unique open-disk equilibrium characterization (`isReducedSynapticSystem_equilibrium_iff`); exact first/second derivatives and strict concavity on `[Δ / √3, ∞)` (`steadyFiringRate_strictConcaveOn_suprathreshold`); universal positive fixed-point existence (`steadyFiringRate_fixedPoint_exists`), inhibitory uniqueness (`inhibitory_equilibrium_unique`), excitatory Jensen narrowing (`excitatory_jensen_narrowing`), and Fig. 5 `σ = 10` three-equilibrium bistability (`bistable_narrow_sigma10_exists_three`) vs. `σ = 90` global uniqueness (`monostable_broad_sigma90_unique`). |
| Sec. III gap-junction networks (lines 517–684) | `Papers/arxiv_2104_14666/GapJunctionNetwork.lean` | Discrete QIF/theta gap-junction transformations (`discreteGapJunctionThetaVelocityTan_eq`, `discreteGapJunctionTheta_of_qif`); Fourier series of `sin θ / (1 + cos θ + ε)` and `ε → 0⁺` limit (`hasSum_regularizedGapPulse`, `tendsto_gapExpectedPulse_zero`); Ott/Antonsen reduction (`ottAntonsen_gapJunction_orderParam_reduction`), Cayley/Möbius equivalence `b ↔ w ↔ (φ, V)` (`hasDerivAt_gapOrderParam_iff_firingRate_voltage`), neutral assortativity, degree-scaling invariance (`gapNeutralCoupling_scale_invariant`), and stable quiescent equilibrium at `η₀ = 1 / 2000 > 0` (`exists_stable_quiescent_fixedPoint_pos_drive`). |
