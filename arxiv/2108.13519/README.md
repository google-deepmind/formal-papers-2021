# Infinite Compositions and Complex Dynamics; Generalizing Schröder and Abel Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James David Nixon, *Infinite Compositions and Complex Dynamics;
Generalizing Schröder and Abel Functions* (`arXiv:2108.13519v1`, submitted 2021-08-18;
`main.tex`).

## Formalization Notes

Source preprint: James David Nixon, *Infinite Compositions and Complex Dynamics; Generalizing
Schröder and Abel Functions*, `arXiv:2108.13519v1` (`main.tex`,
submitted `2021-08-18`).

All discrepancies below refer strictly to the compiled text of `main.tex`
up to `\end{document}` and are accompanied by compiling counterexamples and adjusted formulations inside
`Papers/arxiv_2108_13519/`.

### 1. Global uniform convergence in the infinite-composition theorem (Section 2)

- **Compiled location**: `main.tex`, Section 2, Theorem 2.1 (lines 96–110).
- **Note**: The conclusion of Theorem 2.1 states that
  $\Omega_{j=1}^n H_j(s, z) \bullet z$ converges *uniformly* for $s \in \mathcal{S}$ and
  $z \in \mathcal{N}$ (for every compact $\mathcal{N} \subset \mathcal{G}$) to $H(s)$ under the
  summable uniform bound $\sum_{j=1}^\infty \sup_{z \in \mathcal{N}, s \in \mathcal{S}} |H_j(s,z) - A| < \infty$.
  Because $\mathcal{S}$ is only assumed to be an open domain (not necessarily compact) and the
  step images $H_j(\mathcal{S} \times K)$ for compact $K \subseteq \mathcal{G}$ can approach the
  boundary $\partial \mathcal{G}$ and fail to be relatively compact inside $\mathcal{G}$,
  convergence is only *locally uniform* on $\mathcal{S} \times \mathcal{G}$ in general. Global
  uniform convergence on $\mathcal{S} \times \mathcal{N}$ holds whenever the maps $H_j$
  additionally send $\mathcal{S} \times K$ into a compact subset of $\mathcal{G}$ for each
  compact $K \subseteq \mathcal{G}$ (which holds automatically in all applications of the paper,
  where $\mathcal{S}$ is exhausted by compact polydisks $\mathbb{D}_\rho^2$ or compact sets in
  $\mathbb{C}$).
- **Counterexample**:
  `Papers.arxiv_2108_13519.infiniteComposition_not_tendstoUniformlyOn_without_relCompact` in
  `Papers/arxiv_2108_13519/InfiniteComposition.lean` takes open connected domains
  $\mathcal{S} = \{s \in \mathbb{C} \mid \mathrm{Re}(s) > 0\}$,
  $\mathcal{G} = \mathbb{C} \setminus \{0\}$, base point $A = 1 \in \mathcal{G}$, compact
  $\mathcal{N} = \{1, 2\} \subset \mathcal{G}$, and
  $H_0(s, z) = z^{-1}$, $H_1(s, z) = \exp(-s + (z - 1))$,
  $H_{k+2}(s, z) = \exp(2^{-(k+2)}(z - 1))$. Every hypothesis of Theorem 2.1 is satisfied, yet
  uniform convergence fails on $\mathcal{S} \times \{1, 2\}$.
- **Formalized repairs**:
  - `Papers.arxiv_2108_13519.infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn`
    proves locally uniform convergence on $\mathcal{S} \times \mathcal{G}$, invariance in
    $\mathcal{G}$, holomorphy on $\mathcal{S}$, and the outer shift equation.
  - `Papers.arxiv_2108_13519.infiniteComposition_tendstoUniformlyOn_of_relCompact` proves global
    uniform convergence on $\mathcal{S} \times \mathcal{N}$ under the relative-compactness condition.

### 2. Second summand multiplier in the derivative infinite composition (Section 2)

- **Compiled location**: `main.tex`, Section 2, line 170.
- **Note**: Differentiating $P_\lambda(w) = p(\lambda w) f(P_\lambda(\lambda w))$ with
  respect to $w$ gives
  $$P'_\lambda(w) = \lambda p'(\lambda w) f(P_\lambda(\lambda w)) +
    p(\lambda w) f'(P_\lambda(\lambda w)) \bigl(\lambda P'_\lambda(\lambda w)\bigr),$$
  so the $j$-th composition step on $z \mapsto \lambda^{j-1} P'_\lambda(\lambda^{j-1} w)$ is
  $$\lambda^j p'(\lambda^j w) f(P_\lambda(\lambda^j w)) +
    p(\lambda^j w) f'(P_\lambda(\lambda^j w)) z$$
  (or equivalently, when iterating on the unscaled derivatives $P'_\lambda(\lambda^{j-1} w)$, a
  single factor of $\lambda$ multiplies the sum as a whole at each step). In `main.tex` line 170,
  the printed second summand carries an extra $\lambda^j$ factor:
  $\lambda^j p(\lambda^j w) f'(P_\lambda(\lambda^j w)) z$.
- **Counterexample**:
  `Papers.arxiv_2108_13519.modifiedSchroderDerivTerm_literal_counterexample` in
  `Papers/arxiv_2108_13519/ModifiedSchroder.lean` takes $p(w) = w$, $f(z) = (1 + z)/2$, and
  $\lambda = 1/2$, showing $(P_\lambda)''(0) = 1/16$ while the literal shifted composition with
  the extra $\lambda^j$ factor has derivative $3/64$ at $0$.
- **Formalization**:
  `Papers.arxiv_2108_13519.deriv_modifiedSchroder_eq_omegaCompLimit` proves
  $P'_\lambda(w) = \Omega_{j=1}^\infty (\lambda^j p'(\lambda^j w) f(P_\lambda(\lambda^j w)) +
  p(\lambda^j w) f'(P_\lambda(\lambda^j w)) z) \bullet 0$ for all $\lambda, w \in \mathbb{D}$.

### 3. Domain of the logarithmic change of variables $w = \lambda^{-s}$ (Section 2)

- **Compiled location**: `main.tex`, Section 2, lines 177–184.
- **Note**: For a general complex multiplier $\lambda \in \mathbb{D} \setminus \{0\}$, the
  change of variables $w = \lambda^{-s} = \exp(-s \log \lambda)$ sends $s$ into $\mathbb{D}$ if
  and only if $\mathrm{Re}(-s \log \lambda) < 0$, which is the half-plane
  $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ when $\lambda \in (0, 1)$ is positive real, but is
  rotated by $\arg \lambda$ otherwise. Consequently, $F_\lambda(s) = P_\lambda(\exp(-s \log \lambda))$
  is not in general holomorphic on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ for non-positive-real
  $\lambda \in \mathbb{D} \setminus \{0\}$.
- **Counterexample**:
  `Papers.arxiv_2108_13519.localAbelFromSchroder_counterexample_re_lt_zero` in
  `Papers/arxiv_2108_13519/ModifiedSchroder.lean` takes $\lambda = -1/2$,
  $p(w) = w / (4 - 2w)$, and $f(z) = 1/2$, proving both that $\exp(-s \log \lambda) \notin \mathbb{D}$
  at $s = -1 + i$ and that no holomorphic function on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$
  agrees with $F_\lambda(s)$ where $\exp(-s \log \lambda) \in \mathbb{D}$.
- **Formalized repairs**:
  - `Papers.arxiv_2108_13519.localAbelFromSchroder_halfPlane` establishes holomorphy and the
    local Abel equation on the rotated half-plane $\{s \in \mathbb{C} \mid \mathrm{Re}(-s \log \lambda) < 0\}$
    for every $0 < |\lambda| < 1$.
  - `Papers.arxiv_2108_13519.localAbelFromSchroder_re_lt_zero` establishes the literal
    $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$ statement for positive real $\lambda \in (0, 1)$.

### 4. Domain of the Alternative Schröder Function (Section 4)

- **Compiled location**: `main.tex`, Section 4, Theorem 4.1 (lines 421–433).
- **Note**: Theorem 4.1 states the existence of a holomorphic solution
  $\Phi_\lambda : \mathcal{U} \to \mathcal{A}$ to $\Phi_\lambda(\lambda w) = f(\Phi_\lambda(w))$
  on the full punctured disk $\mathcal{U} = \{w \in \mathbb{C} \mid 0 < |w| < \delta,\ w \neq -\lambda^j\}$.
  While the preceding discussion (lines 364–365, 383) restricts attention to a $\lambda$-invariant
  domain $\mathbb{E}$ or an appropriate path $w \to 0$ along which $P_\lambda(w)$ escapes to
  $\infty$, the statement of Theorem 4.1 and its proof (lines 436–465, which works on a
  two-dimensional punctured compact set $\mathcal{B} \subset \mathcal{U}$) omit this restriction.
  On the paper's prototypical example $f(z) = e^z$ with real escaping ray
  $\mathcal{A} = [2, \infty)$, no holomorphic map $\Phi_\lambda$ on the full open punctured disk
  $\mathcal{U}$ can map into $\mathcal{A}$ and solve $\Phi_\lambda(\lambda w) = e^{\Phi_\lambda(w)}$
  (a real-valued holomorphic map on a connected open subset of $\mathcal{U}$ is constant).
- **Counterexample**:
  `Papers.arxiv_2108_13519.alternativeSchroder_counterexample_punctured_disk` in
  `Papers/arxiv_2108_13519/AlternativeSchroder.lean` verifies all standing hypotheses on
  $f = \exp$, $g = \log$, $b = 2$, $\mathcal{A} = [2, \infty) \subset \mathbb{R}$, and proves
  nonexistence on the full punctured disk $\mathcal{U}$ for every $\delta > 0$ and every
  $0 < |\lambda| < 1$.
- **Formalized repairs**:
  - `Papers.arxiv_2108_13519.alternativeSchroder_exists_of_invariant_domain` establishes existence,
    uniqueness, continuity, and uniform convergence of $v_n$ to $v$, together with the Schröder
    equation $\Phi_\lambda(\lambda w) = f(\Phi_\lambda(w))$, on any $\lambda$-invariant subset
    $W \subseteq \mathcal{U}$ where $P_\lambda$ stays in the asymptotic contraction basin
    $\mathcal{A}$ of $f^{-1}$ (assuming $|f(u)| \le b |f'(u)|$ only on $\mathcal{A}$ rather than
    globally on $\{u \mid |u| \ge R\}$).
  - `Papers.arxiv_2108_13519.alternativeSchroder_differentiableOn_of_isOpen` establishes
    holomorphy (`DifferentiableOn ℂ`) of $v$ and $\Phi_\lambda$ when $W$ is open and $g$ is
    holomorphic on $B_{\mathrm{dom}}$.
  - `Papers.arxiv_2108_13519.alternativeSchroder_tendstoUniformlyOn_param` proves joint uniform
    convergence of $v_n$ in both $\lambda$ and $w$ over uniformly contractive parameter sets
    $\Lambda$.
  - `Papers.arxiv_2108_13519.alternativeSchroder_exp_real_ray` instantiates this theorem on
    $f = \exp$ along the positive real ray $W = (0, \delta]$ for any $0 < \lambda < 1$, yielding a
    continuous real-valued solution $\Phi_\lambda : (0, \delta] \to [2, \infty)$ with
    $\Phi_\lambda(x) \to +\infty$ as $x \to 0^+$.
  - `Papers.arxiv_2108_13519.alternativeSchroder_exp_add_one_real_ray` instantiates the localized
    theorem on $f(z) = e^z + 1$ (which fails $|f(u)| \le b |f'(u)|$ on the left half-plane while
    satisfying it on the escaping region $\mathcal{A}$), yielding a real-valued solution
    $\Phi_\lambda : (0, \delta] \to [2, \infty)$ to $\Phi_\lambda(\lambda x) =
    e^{\Phi_\lambda(x)} + 1$ with $\Phi_\lambda(x) \to +\infty$ as $x \to 0^+$.

## Source & Attribution

- **Title**: *Infinite Compositions and Complex Dynamics; Generalizing Schröder and Abel Functions*
- **Author(s)**: James David Nixon
- **Copyright**: Copyright © 2021 James David Nixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13519v1 (`arXiv:2108.13519v1`, submitted 2021-08-18); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate estimates, functional equations, asymptotic results, Banach
fixed-point constructions, non-vacuity witnesses, and statement-discrepancy counterexamples from
Sections 2–4 of `main.tex` are formalized inside
`namespace Papers.arxiv_2108_13519` and verified `sorry`-free under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

No external axiomatized pillars or open-conjecture assumptions are used. Four discrepancies in the
compiled preprint—three repairs in Section 2 (locally vs. globally uniform convergence in
Theorem 2.1, an extra $\lambda^j$ multiplier on the second summand of the derivative infinite
composition, and the rotated half-plane for $w = \lambda^{-s}$ when $\lambda \notin (0, 1)$)
together with a refutation of the full punctured-disk claim of Theorem 4.1 on $f = \exp$ with
$\mathcal{A} = [2, \infty)$ (accompanied by the localized $\lambda$-invariant domain replacement,
open-domain holomorphy, joint uniform convergence in $(\lambda, w)$, and positive-real-ray
instantiations on $e^z$ and $e^z + 1$)—are documented with compiling counterexamples and adjusted
formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2108_13519/InfiniteComposition.lean](Papers/arxiv_2108_13519/InfiniteComposition.lean) | Section 2 | `omegaComp`, `omegaCompParam`, `omegaCompLimit`, locally uniform convergence & holomorphy, global uniformity under relative compactness, counterexample without relative compactness |
| [Papers/arxiv_2108_13519/ModifiedSchroder.lean](Papers/arxiv_2108_13519/ModifiedSchroder.lean) | Section 2 | `schroderTerm`, `modifiedSchroder`, Modified Schröder functional equation, differentiated equation & `modifiedSchroderDerivTerm` infinite composition (+ counterexample), `localAbelFromSchroder` on `localAbelHalfPlane` (+ $\lambda = -1/2$ counterexample), non-vacuity example |
| [Papers/arxiv_2108_13519/ModifiedAbel.lean](Papers/arxiv_2108_13519/ModifiedAbel.lean) | Section 3 | `abelTerm`, `modifiedAbel`, Modified Abel functional equation, exponential (`expAbel`) and logistic (`logisticAbel`, `logisticAbelDomain`) specializations |
| [Papers/arxiv_2108_13519/LocalInverseAsymptotics.lean](Papers/arxiv_2108_13519/LocalInverseAsymptotics.lean) | Section 3 | Cauchy/Gronwall contraction construction of local preimages `exists_local_inv_div_one_add_tight_bound_on`, `exists_local_inv_div_one_add_tight_bound`, `exists_local_inv_div_one_add_bound_on`, `exists_local_inv_div_one_add_bound`, `local_inv_on_closedBall_sub_bound_on`, `local_inv_on_closedBall_sub_bound`, `local_inv_branch_sub_bound`, `local_right_inv_branch_sub_bound` |
| [Papers/arxiv_2108_13519/AsymptoticAbel.lean](Papers/arxiv_2108_13519/AsymptoticAbel.lean) | Section 3 | Preimage bound for $\|\delta\| \le r < 1$, half-plane boundedness of `logisticAbel`, asymptotic Abel equations (`logisticAbel_asymptotic_preimage_isBigO`, `logisticAbel_asymptotic_inv_isBigO`), $n$-step iterated error `logisticAbelIterError_isBigO`, `Complex.exp`/`Complex.log` non-vacuity |
| [Papers/arxiv_2108_13519/GoodAsymptotics.lean](Papers/arxiv_2108_13519/GoodAsymptotics.lean) | Section 3 | `almostSchroderTerm`, `almostSchroderDomain`, `almostSchroder`, change-of-variables bridges (`almostSchroder_exp_eq_logisticAbel`, `almostSchroder_eq_logisticAbel_log_div`), Good Asymptotics Theorem (`almostSchroder_good_asymptotics_*`) |
| [Papers/arxiv_2108_13519/RiemannSphereComposition.lean](Papers/arxiv_2108_13519/RiemannSphereComposition.lean) | Section 4 | `riemannSphereSchroder`, `sphereSchroder`, bridge `sphereSchroder_eq_almostSchroder_inv`, local $O(w)$ asymptotics (`sphereSchroder_local_inv_sub_bound_on`, `sphereSchroder_local_inv_isBigO`), `sphereSchroderPerturb` holomorphy & limit criteria |
| [Papers/arxiv_2108_13519/AlternativeSchroder.lean](Papers/arxiv_2108_13519/AlternativeSchroder.lean) | Section 4 | Weighted Banach fixed-point construction (`alternativeSchroder_exists_of_invariant_domain`, `alternativeSchroder_differentiableOn_of_isOpen`, `alternativeSchroder_tendstoUniformlyOn_param`), punctured-disk counterexample on $\exp$, real-ray instantiations (`alternativeSchroder_exp_real_ray`, `alternativeSchroder_exp_add_one_real_ray`) |
