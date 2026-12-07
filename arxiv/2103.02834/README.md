# Causal Channels (`arXiv:2103.02834v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kevin Shu, *Causal Channels* (`arXiv:2103.02834v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Kevin Shu, *Causal Channels* (`arXiv:2103.02834v1`, `causal2.tex`), three statements in the preprint required minor hypothesis or constant adjustments to hold in full generality. These adjustments are documented below together with compiling counterexamples and amended theorems in `Papers/arxiv_2103_02834/`.

### 1. Marginal Consistency Condition in Feasibility and Duality of $P_\mu$ (`causal2.tex:655-657` & `680-682`, Lemma 8 and Lemma 9)

- **Preprint statement (`causal2.tex:655-657`, Lemma 8)**:
  > For each $\mu \in \mathcal{J}(\Omega, \Gamma)$, $P_\mu$ is bounded and feasible.
- **Note**:
  The feasibility constraint of $P_\mu$ requires $\sum_{u \in \Gamma} \mu_{x, u} \nu_{z, x, u} = \pi_{x, z}$ for all $x, z \in \Omega$, where $\sum_{z \in \Omega} \nu_{z, x, u} = 1$. Summing over $z \in \Omega$ forces the $X$-marginal consistency identity $\mu_X(x) = \sum_{u \in \Gamma} \mu_{x, u} = \sum_{z \in \Omega} \pi_{x, z} = \pi_X(x)$ for every $x \in \Omega$. In the preprint's proof (`causal2.tex:661-667`), the candidate $\nu_{z, x, u} = \pi_{x, z} / \pi_x$ satisfies $\sum_{u \in \Gamma} \mu_{x, u} \nu_{z, x, u} = \mu_X(x) (\pi_{x, z} / \pi_x) = \pi_{x, z}$ only when $\mu_X(x) = \pi_X(x)$. Without $\mu_X = \pi_X$, the feasible slice $M_{\pi, \mu}$ can be empty. Consequently, the strong duality identity of Lemma 9 (`causal2.tex:680-682`) also inherits this $\mu_X = \pi_X$ feasibility condition.
- **Counterexample (`exists_infeasible_muSlice_without_marginal_match`)**:
  In `Papers/arxiv_2103_02834/BoundsAndCounterexamples.lean`, taking $\Omega = \mathrm{Fin}\, 2$, $\Gamma = \mathrm{Fin}\, 1$, $\pi = \delta_{(0, 0)}$, and $\mu = \delta_{(1, 0)}$ gives $\mu_X(0) = 0 \neq 1 = \pi_X(0)$, and `muSlice π μ = ∅`.
- **Amended formalization (`muSlice_nonempty_of_marginalX_eq`, `exists_isMaxOn_dualObj`, `muProgramVal_eq_sSup_dualObj`)**:
  In `Papers/arxiv_2103_02834/LinearProgram.lean`, adding the hypothesis $\forall x \in \Omega,\; \mu_X(x) = \pi_X(x)$ (which holds automatically whenever $(\mu, \nu) \in M_\pi$, as shown in `marginalX_eq_of_mem_compatibleModels`) yields nonemptiness and compactness of `muSlice π μ` (Lemma 8) as well as dual attainment and zero-gap strong duality for $P_\mu$ (Lemma 9).

### 2. Pinsker Constant in the Mutual Information Bound (`causal2.tex:319-324`, Lemma 2 in Section 3.3, & `causal2.tex:714-717`, Section 6.1)

- **Preprint statement (`causal2.tex:319-324` & `714-717`)**:
  Section 6.1 (`causal2.tex:714-717`) states that Pinsker's inequality implies $\delta(\mu) \le \sqrt{\frac{1}{2} I(U; X)}$, and Lemma 2 in Section 3.3 (`causal2.tex:319-324`) concludes
  $$\|\zeta - \eta\|_1 \le \frac{1}{\min_x \pi(X = x)} \sqrt{\frac{1}{2} I(X; U)}.$$
- **Note**:
  Because total variation distance is $\mathrm{TV}(P, Q) = \frac{1}{2} \|P - Q\|_1$, Pinsker's inequality $\mathrm{TV}(P, Q) \le \sqrt{\frac{1}{2} D(P \,\|\, Q)}$ (in natural logarithms, or $\sqrt{\frac{\ln 2}{2} D_2(P \,\|\, Q)}$ in base-2 logarithms; see Cover and Thomas, *Elements of Information Theory*, Theorem 11.6.1) translates to the $\ell_1$ norm bound
  $$\|P - Q\|_1 \le \sqrt{2 D(P \,\|\, Q)} \qquad \left(\text{resp. } \sqrt{2 (\ln 2)\, D_2(P \,\|\, Q)}\right)$$
  rather than $\sqrt{\frac{1}{2} D(P \,\|\, Q)}$.
- **Counterexample (`exists_pinsker_half_factor_counterexample`)**:
  In `Papers/arxiv_2103_02834/BoundsAndCounterexamples.lean`, taking $\Omega = \Gamma = \mathrm{Fin}\, 2$, $\mu = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)}$, and $\nu(u, x) = \delta_u$ yields $(\mu, \nu) \in M_\pi$ with $\pi(X = 0) = \pi(X = 1) = \frac{1}{2}$, $\delta(\mu) = 1$, $I(X; U) = \ln 2$ nats ($1$ bit), $\eta(z \mid x) = \mathbf{1}_{z = x}$, and $\zeta(z \mid \mathrm{do}(x)) = \frac{1}{2}$ for all $x, z$. Thus $\|\zeta - \eta\|_1 = 2$, whereas the unadjusted expression evaluates to
  $$\frac{1}{\min_x \pi(X = x)} \sqrt{\frac{1}{2} I(X; U)} = 2 \sqrt{\frac{\ln 2}{2}} = \sqrt{2 \ln 2} < 2.$$
- **Amended formalization (`corrDist_le_sqrt_two_mul_jointMutualInfo`, `l1DistCond_le_inv_min_mul_sqrt_two_mul_jointMutualInfo`)**:
  In `Papers/arxiv_2103_02834/BoundsAndCounterexamples.lean`, we prove $\delta(\mu) \le \sqrt{2 I(X; U)}$ and
  $$\|\zeta - \eta\|_1 \le \frac{1}{\min_x \pi(X = x)} \sqrt{2 I(X; U)}.$$

### 3. Full-Support $X$-Marginal Guard and Section 3.1 Typo in the Perfect-Channel Convex-Hull Identity (`causal2.tex:228-232`, Section 3.1 preview of Theorem 2)

- **Preprint statement (`causal2.tex:228-232`)**:
  > If $X$ and $Z$ are perfectly correlated under $\pi$, then $\bigcup_{f \in \Gamma^\Omega} Q_f \subseteq I_\pi$ and the convex hull of $M_\pi$ is equal to the convex hull of $\bigcup_{f \in \Gamma^\Omega} Q_f$.
- **Note**:
  First, "$M_\pi$" in Section 3.1 is a typographical slip for "$I_\pi$", since each $Q_f \subseteq I_\pi$ lies in $\mathcal{C}(\Omega \mid \Omega)$ rather than the parameter space $\mathcal{J}(\Omega, \Gamma) \times \mathcal{C}(\Omega \mid \Gamma \times \Omega)$ (as written in Section 5.1, `causal2.tex:587`). Second, the convex-hull identity $\mathrm{conv}(I_\pi) = \mathrm{conv}(\bigcup_{f \in \Gamma^\Omega} Q_f)$ requires full support of the $X$-marginal, $\forall x \in \Omega,\; \pi_X(x) > 0$. When $\pi_X(x_0) = 0$ for some $x_0 \in \Omega$, a compatible model $(\mu, \nu) \in M_\pi$ has $\mu_{x_0, u} = 0$ for all $u \in \Gamma$, placing no constraint on $\nu(\cdot, x_0, u)$, whereas every $S_f = \{(x, f(x)) : x \in \Omega\}$ forces $\nu(z, x_0, f(x_0)) = \mathbf{1}_{z = x_0}$. For example, on $\Omega = \mathrm{Fin}\, 2$ and $\Gamma = \mathrm{Fin}\, 1$ with the degenerate perfect channel $\pi = \delta_{(0, 0)}$ ($\pi_X(0) = 1$, $\pi_X(1) = 0$), the unique function $f : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 1$ yields $Q_f = \{\zeta : \zeta(0 \mid \mathrm{do}(0)) = 1,\; \zeta(1 \mid \mathrm{do}(1)) = 1\}$, while $I_\pi$ contains distributions with $\zeta(0 \mid \mathrm{do}(1)) = 1$ and $\zeta(1 \mid \mathrm{do}(1)) = 0$, so $\mathrm{conv}(I_\pi) \neq \mathrm{conv}(\bigcup_f Q_f)$.
- **Amended formalization (`iUnion_fiberPolytope_subset_and_convexHull_eq`)**:
  In `Papers/arxiv_2103_02834/PerfectChannels.lean`, we state the convex-hull identity for $I_\pi$ (replacing $M_\pi$) under the full-support $X$-marginal guard `hπX : ∀ x, 0 < (marginalX π).weights x`.

## Source & Attribution

- **Title**: *Causal Channels*
- **Author(s)**: Kevin Shu
- **Copyright**: Copyright © 2021 Kevin Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02834 (`arXiv:2103.02834v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and theorems in the active compiled source (`causal2.tex`, `arXiv:2103.02834v1`, Sections 2–7) for the three-variable causal graphical model $U \to X$, $U \to Z$, $X \to Z$ on finite alphabets $\Omega$ and $\Gamma$, under standard Lean axioms:

1. **Causal Graphical Model & Simplex Operators** (`Papers/arxiv_2103_02834/Defs.lean`):
   - Joint distributions $\mathcal{J}(S_1, S_2) = \Delta(S_1 \times S_2)$ and conditional distributions $\mathcal{C}(S_1 \mid S_2) = \Delta(S_1)^{S_2}$ on `Convexity.StdSimplex ℝ` (Section 2.3).
   - Observational map $\mathrm{Obs}(\mu, \nu)$, interventional map $\phi_{\mathrm{int}}(\mu, \nu)$, compatible parameter set $M_\pi$, interventional set $I_\pi$, fixed-$\mu$ and fixed-$\nu$ slices $M_{\pi, \mu}$ and $M_{\pi, \nu}$, correlation distance $\delta(\mu) = \|\mu - \mu_X \otimes \mu_U\|_1$, observational conditional distribution $\eta(Z = z \mid X = x)$, perfect-channel faces $\Sigma_S, N_S, Q_S, Q_f$, and diagonal functionals (Sections 2–7).

2. **Perfect Channels & Polytope Decomposition** (`Papers/arxiv_2103_02834/PerfectChannels.lean`):
   - Support characterization of $M_\pi$ and union decomposition $I_\pi = \bigcup_{S \subseteq \Omega \times \Gamma} Q_S$ (`mem_compatibleModels_iff_exists_subset`, `interventionalSet_eq_iUnion_polytopeSet`, Section 5, Lemma 3).
   - Convexity of each image polytope $Q_S$ (`convex_polytopeSet`, Section 5, Lemma 4) and characterization of extreme points of $Q_S$ via extreme points of $\Sigma_S$ and $N_S$ (`mem_extremePoints_polytopeSet`, Section 5, Lemma 5).
   - Full polyhedral decomposition of $I_\pi$ into compact convex polytopes (`perfectChannel_decomposition_and_polytopes`, Section 5, Theorem 1).
   - Explicit extreme-point characterizations $\mu^f$ and $\nu^g$ (`mem_extremePoints_sigmaSet`, Section 5.1, Lemma 6; `mem_extremePoints_nuSet`, Section 5.1, Lemma 7), inequality characterization of $Q_f$ (`mem_fiberPolytope_iff`, Section 5.1, Theorem 2), and convex-hull identity $\mathrm{conv}(I_\pi) = \mathrm{conv}(\bigcup_{f : \Omega \to \Gamma} Q_f)$ under full $X$-marginal support (`iUnion_fiberPolytope_subset_and_convexHull_eq`, Section 3.1 preview of Theorem 2).

3. **Slice Geometry & $\mu$-Linear Program Strong Duality** (`Papers/arxiv_2103_02834/LinearProgram.lean`):
   - Convexity of fixed-$\mu$ and fixed-$\nu$ slices and linearity of $\phi_{\mathrm{int}}$ on each slice (`convex_muSlice`, `affine_intDist_muSlice`, `convex_nuSlice`, `affine_intDist_nuSlice`, Section 4).
   - Feasibility and compactness of $P_\mu$ under the marginal consistency condition $\mu_X = \pi_X$ (`muSlice_nonempty_of_marginalX_eq`, `isCompact_muSlice`, Section 6, Lemma 8).
   - Weak duality, dual attainment, and zero-gap strong duality $\mathrm{val}(P_\mu) = \max_{\alpha \in \mathbb{R}^{\Omega \times \Omega}} f(\mu, \alpha)$ (`dualObj_le_evalLinear_intDist`, `exists_isMaxOn_dualObj`, `muProgramVal_eq_sSup_dualObj`, Section 6, Lemma 9).

4. **Information-Theoretic & Diagonal Bounds** (`Papers/arxiv_2103_02834/BoundsAndCounterexamples.lean`):
   - Correlation-distance bound $\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \delta(\mu)$ (`l1DistCond_le_inv_min_mul_corrDist`, Section 3.3 / Section 6.1, Theorem 3).
   - Mutual-information bound $\|\zeta - \eta\|_1 \le (\min_x \pi(X = x))^{-1} \sqrt{2 I(X; U)}$ (`corrDist_le_sqrt_two_mul_jointMutualInfo`, `l1DistCond_le_inv_min_mul_sqrt_two_mul_jointMutualInfo`, Section 3.3, Lemma 2, and Section 6.1; see `## Formalization Notes` for the factor-of-2 constant adjustment inside the square root).
   - AM-HM inequality (`sq_card_div_sum_le_sum_inv`, Section 7, Lemma 10), diagonal functional lower bound (`exists_mem_diagSupp_bound_le_evalLinear`, Section 3.2 / Section 7, Theorem 4), and non-independence of interventional distributions for $\epsilon$-perfect channels (`not_isIndependentOfX_of_epsPerfect`, Section 3.2, Lemma 1).

## Module Map

| File | Summary |
|:--- |:--- |
| `Papers/arxiv_2103_02834.lean` | Umbrella import module exporting all declarations in `Papers.arxiv_2103_02834` |
| `Papers/arxiv_2103_02834/Defs.lean` | Core simplex, graphical-model, polyhedral, and functional definitions |
| `Papers/arxiv_2103_02834/PerfectChannels.lean` | Perfect-channel decomposition, extreme points, and convex-hull characterization |
| `Papers/arxiv_2103_02834/LinearProgram.lean` | Slice convexity/linearity and strong duality for the $\mu$-linear program $P_\mu$ |
| `Papers/arxiv_2103_02834/BoundsAndCounterexamples.lean` | Mutual-information bounds, diagonal bounds, $\epsilon$-perfect channels, and formalization notes counterexamples |
| `README.md` | Documentation, module overview, and formalization notes for `arXiv:2103.02834v1` |
