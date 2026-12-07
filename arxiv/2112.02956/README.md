# Formalization of *Mixed Deffuant Dynamics* (`arXiv:2112.02956v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hsin-Lun Li's paper *"Mixed Deffuant Dynamics"* (`arXiv:2112.02956v1`), covering time-varying social networks and convergence rates in finite-dimensional real normed spaces and Euclidean spaces $\mathbb{R}^d$.

## Formalization Notes

The notes below record verified statement and proof-step discrepancies encountered while formalizing Hsin-Lun Li, *"Mixed Deffuant Dynamics"*, `arXiv:2112.02956v1` (`main.tex`, submitted 2021-12-06). Each item cites the exact location in `arXiv:2112.02956v1`, provides a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and identifies the amended statement proved in the formalization.

---

### 1. Unselected Social Edges in Lemma 1 (`main.tex`, lines 108–119)

- **Source location (`arXiv:2112.02956v1`)**: Section 2, Lemma 1 (`main.tex`, lines 108–116) and the first sentence of its proof (`main.tex`, line 119).
- **Statement in source**: Lemma 1 states that for all $c \in \mathbf{R}^d$,
  $$\|x_i(t+1) - c\| + \|x_j(t+1) - c\| \le \|x_i(t) - c\| + \|x_j(t) - c\|$$
  and
  $$\|x_i(t+1) - c\| + \|x_j(t+1) - c\| \le \|x_i(t) - c\| + \|x_j(t) - c\| - 2\|x_i(t) - x_i(t+1)\| + 2\|c_{ij}(t) - c\|,$$
  without restricting $(i, j)$ in the lemma statement to the pair selected at time $t$; line 119 begins the proof with *"It is clear that the two inequalities hold if $(i, j) \in E(t)$ is not selected at time $t$."*
- **Note**: If $(i, j) \in E(t)$ is not selected at time $t$, another social edge $(i, k) \in E(t)$ sharing endpoint $i$ may be selected and opinion-active. Moving $x_i$ toward $x_k$ while keeping $x_j$ fixed can strictly increase $\|x_i - c\| + \|x_j - c\|$. For instance, on $V = \{0, 1, 2\}$ with complete connected social graph $G(t) = K_3$, dimension $d = 1$, confidence threshold $\epsilon = 2 > 0$, convergence rate $\mu(t) = 1/2 \in [0, 1/2]$, and initial opinions $x(0) = (0, 0, 1) \in [0, 1]^3$, if social edge $\{0, 2\} \in E(0)$ is selected at $t = 0$, then $x(1) = (1/2, 0, 1/2)$. For the unselected social edge $\{0, 1\} \in E(0)$ and $c = 0$, we have $c_{01}(0) = 0$ and $\|x_0(1) - 0\| + \|x_1(1) - 0\| = 1/2$, whereas the right-hand sides of the two inequalities evaluate to $0$ and $-1$, respectively.
- **Lean counterexample**: `Papers.arxiv_2112_02956.exists_unselected_social_edge_violates_lemma_inq` in `Papers/arxiv_2112_02956/Model.lean`.
- **Formalized statement**: Both inequalities hold whenever $\{i, j\}$ is the pair selected at time $t$ (`Papers.arxiv_2112_02956.norm_mixedDeffuantStep_sub_add_le` and `Papers.arxiv_2112_02956.norm_mixedDeffuantStep_sub_add_le_sub_two_mul` in `Model.lean`), as used in lines 86–93 and equation (1) (`main.tex`, lines 136–140). Because all agents $k \notin \{i, j\}$ remain unchanged when $\{i, j\}$ is selected, summing over $V$ still gives unconditional pathwise monotonicity $Z_c(t+1) \le Z_c(t)$ and equation (1) (`Papers.arxiv_2112_02956.lyapunovZ_mixedDeffuantStep_le` and `Papers.arxiv_2112_02956.two_mul_sub_le_lyapunovZ_sub`).

---

### 2. Profile Connectedness vs. Social-Graph Connectedness in $T_\delta$ (`main.tex`, lines 175–178)

- **Source location (`arXiv:2112.02956v1`)**: Section 3, definition of $T_\delta$ and the sentence immediately following it (`main.tex`, lines 175–178).
- **Statement in source**: Under Section 3's standing assumptions (i.i.d. initial opinions on a nonempty bounded convex set $\Delta \subseteq \mathbf{R}^d$ and social graph $G(t)$ connected infinitely often), lines 175–178 define
  $$T_\delta = \inf\{t \ge 0 : G(t) \cap \mathscr{G}(t) \text{ is connected and all edges of } G(s) \cap \mathscr{G}(s) \text{ are of length at most } \delta \text{ for all } s \ge t\}$$
  and state: *"Thus, $T_\delta$ is almost surely finite if $\inf_{t \ge 0} \mu(t) > 0$."*
- **Note**: When $\mathbf{r} < \epsilon < \mathrm{diam}(\Delta)$ (the nontrivial regime of Section 3), initial opinions can lie more than $\epsilon$ apart with strictly positive probability so that the profile $G(t) \cap \mathscr{G}(t)$ is disconnected at every time $t \ge 0$, making the literal $T_\delta$ equal to $+\infty$ with positive probability. Concretely, on $V = \{0, 1\}$ with constant connected social graph $G(t) = K_2$, open Euclidean ball $\Delta = (-5, 5) \subseteq \mathbb{R}^1$ ($\mathbf{c} = 0$, $\mathbf{r} = 5$), $\epsilon = 6 > \mathbf{r}$, $\mu(t) = 1/4 > 0$, and i.i.d. $\mathrm{Uniform}(\Delta)$ initial opinions, the event $\{x_0(0) \in (-5, -3.5),\ x_1(0) \in (3.5, 5)\}$ has positive probability $(1.5 / 10)^2 = 9 / 400$; on this event $|x_0(0) - x_1(0)| > 7 > \epsilon$, no opinion update ever occurs, $G(t) \cap \mathscr{G}(t)$ has no edges for any $t \ge 0$, and the literal $T_\delta$ is $+\infty$ for every $\delta \in \mathbb{R}$. As the proof of Lemma 4 (`main.tex`, lines 185–194) shows — where paths are taken in $G(T_\delta)$ and edges along the path are proved by contradiction to lie in $\mathscr{E}(T_\delta)$ — the intended condition at time $t$ is connectedness of the social graph $G(t)$ rather than $G(t) \cap \mathscr{G}(t)$.
- **Lean counterexample**: `Papers.arxiv_2112_02956.measure_literalProfileSettlingTime_eq_top_pos` in `Papers/arxiv_2112_02956/Settling.lean`.
- **Formalized statement**: Replacing connectedness of $G(t) \cap \mathscr{G}(t)$ by connectedness of $G(t)$ defines `Papers.arxiv_2112_02956.socialProfileSettlingTime` (`Settling.lean`), which is almost surely finite whenever $\inf_{t \ge 0} \mu(t) > 0$ and $G(t)$ is connected infinitely often (`Papers.arxiv_2112_02956.ae_socialProfileSettlingTime_lt_top` in `Consensus.lean`), and suffices to prove the Section 3 consensus probability lower bound (`Papers.arxiv_2112_02956.consensus_prob_ge_one_sub_div_euclidean`) without extra hypotheses.

---

### 3. Quantifier Dependence of $\delta$ on $\eta$ in Lemma 4 (`main.tex`, lines 180–185)

- **Source location (`arXiv:2112.02956v1`)**: Section 3, Lemma 4 (`main.tex`, lines 180–185).
- **Statement in source**: Line 181 writes *"Then, there is $\delta$ such that $A = \{\|x_i(T_\delta) - \mathbf{c}\| \le \epsilon - \mathbf{r} - \eta \text{ for some } i \in V\} \subset \mathscr{C}$ for all $0 < \eta < \epsilon - \mathbf{r}$"*, whereas the first sentence of the proof (line 185) sets *"Take $\delta = \eta / |V|$."*
- **Note**: If read with $\exists \delta > 0$ scoped outside $\forall \eta \in (0, \epsilon - \mathbf{r})$, no single $\delta > 0$ works uniformly across all $\eta \in (0, \epsilon - \mathbf{r})$: on the connected 3-vertex path graph $P_3$ ($0 \sim 1 \sim 2$) with $\Delta = (-5, 5) \subseteq \mathbb{R}^1$ ($\mathbf{c} = 0$, $\mathbf{r} = 5$), $\epsilon = 6$, and $\mu(t) = 1/2$, for any fixed $\delta > 0$ and small $\eta = \min(\delta, 1) / 8 \in (0, 1)$, there is a positive-probability event on which `socialProfileSettlingTime` equals $0$ and $\|x_0(0) - 0\| \le 1 - \eta$, yet selecting edge $\{0, 1\}$ at $t = 0$ merges agents $0$ and $1$ above $1$ at distance $> 6$ from agent $2$ near $-5$, permanently preventing consensus. (Meanwhile, $\delta \le 0$ fails almost-sure finiteness of $T_\delta$ when $\mu(t) = 1/4$.) In line with line 185 ($\delta = \eta / |V|$) and Theorem 5's proof (lines 207–214, which fixes $\eta \in (0, \epsilon - \mathbf{r})$ before letting $\eta \to 0$), $\delta$ depends on $\eta$.
- **Lean counterexample**: `Papers.arxiv_2112_02956.not_exists_uniform_delta_for_all_eta` in `Papers/arxiv_2112_02956/Settling.lean`.
- **Formalized statement**: For every $\eta \in (0, \epsilon - \mathbf{r})$, there exists $\delta > 0$ (specifically $\delta = \eta / |V|$) such that the anchor event at `socialProfileSettlingTime` is almost surely contained in $\mathscr{C}$ (`Papers.arxiv_2112_02956.socialProfileSettlingTime_anchorEvent_ae_le_consensusEvent`, `Papers.arxiv_2112_02956.ae_consensusEvent_of_socialProfileSettlingTime`, and `Papers.arxiv_2112_02956.lemma_consensus_euclidean` in `Consensus.lean`).

---

### 4. Radial Distribution on Open Euclidean Balls for $d \ge 2$ (Example 6, `main.tex`, lines 219–221)

- **Source location (`arXiv:2112.02956v1`)**: Section 3, Example 6 (`main.tex`, lines 219–221).
- **Statement in source**: For $X$ uniformly distributed on the open Euclidean ball $\Delta = B(\vec{0}, r) \subseteq \mathbf{R}^d$ ($r > 0$), Example 6 states: *"we have $\mathbf{c} = \vec{0}$, $\mathbf{r} = r$ and $\|X - \vec{0}\| = \mathrm{uniform}((0, r))$, therefore $P(\mathscr{C}) \ge 1 - \frac{r/2}{\epsilon - r} = \frac{2\epsilon - 3r}{2\epsilon - 2r}$."*
- **Note**: Under the normalized Lebesgue measure on the $d$-dimensional open Euclidean ball $B(\vec{0}, r) \subseteq \mathbb{R}^d$ ($r > 0$), the cumulative distribution function of $\|X - \vec{0}\|$ on $[0, r]$ is $(t / r)^d$, with radial expectation
  $$\mathbb{E}[\|X - \vec{0}\|] = \frac{d}{d + 1}\,r.$$
  When $d = 1$ ($\Delta = (-r, r)$), $\|X - 0\|$ is indeed $\mathrm{Uniform}((0, r))$ with mean $r / 2$. For every dimension $d \ge 2$, however, $P(\|X - \vec{0}\| \le r / 2) = 2^{-d} \ne 1 / 2$, so $\|X - \vec{0}\|$ is not uniformly distributed on $(0, r)$, and $\mathbb{E}[\|X - \vec{0}\|] = \frac{d}{d + 1} r \ne \frac{r}{2}$.
- **Lean counterexamples**: `Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_ne_uniform_Ioo` and `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball_ne_half` in `Papers/arxiv_2112_02956/Geometry.lean`.
- **Formalized statement**: In dimension $d = 1$, both $\|X - 0\| \sim \mathrm{Uniform}((0, r))$ and $P(\mathscr{C}) \ge \frac{2\epsilon - 3r}{2\epsilon - 2r}$ (together with $P(\mathscr{C}) \ge \frac{4\epsilon - 3}{4\epsilon - 2}$ on $\Delta = [0, 1]$) hold as stated (`Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_fin_one` in `Geometry.lean`, `Papers.arxiv_2112_02956.consensus_prob_ball_fin_one_ge`, and `Papers.arxiv_2112_02956.consensus_prob_unitInterval_fin_one_ge` in `Consensus.lean`). In arbitrary dimension $d \ge 1$, $\mathbb{E}[\|X - \vec{0}\|] = \frac{d}{d + 1} r$ (`Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball` in `Geometry.lean`), which via Theorem 5 yields the dimension-explicit consensus lower bound
  $$P(\mathscr{C}) \ge 1 - \frac{\frac{d}{d + 1} r}{\epsilon - r} = \frac{(d + 1)\epsilon - (2d + 1)r}{(d + 1)(\epsilon - r)}$$
  (`Papers.arxiv_2112_02956.consensus_prob_ball_euclidean_ge` in `Consensus.lean`), recovering $\frac{2\epsilon - 3r}{2\epsilon - 2r}$ at $d = 1$.

## Source & Attribution

- **Title**: *Mixed Deffuant Dynamics*
- **Author**: Hsin-Lun Li
- **Source**: https://arxiv.org/abs/2112.02956v1 (`arXiv:2112.02956v1`, submitted 2021-12-06, `math.PR`)
- **Copyright**: Copyright © 2021 Hsin-Lun Li, retained under the Creative Commons license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the source work is provided as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2112_02956/`, the umbrella file `Papers/arxiv_2112_02956.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from the `arXiv:2112.02956v1` preprint.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by the original author.

## Scope

- **Complete section coverage**: Every definition, lemma, theorem, corollary, inline identity, and worked example in Sections 1–4 of `arXiv:2112.02956v1` (`main.tex`, lines 73–224) is formalized without omissions.
- **Mathematical generality**: Section 1–2 dynamics, hitting-time finiteness, asymptotic stability, and the abstract Section 3 consensus lower bound are proved for arbitrary finite-dimensional real normed spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]`) alongside explicit specializations to `EuclideanSpace ℝ (Fin d)`, instantiated concretely on Kolmogorov infinite-product probability spaces (`MeasureTheory.Measure.infinitePi`).

## Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2112_02956`) |
|:--- |:--- |:--- |
| Section 1: Social/opinion graphs, profile $G(t) \cap \mathscr{G}(t)$, $\delta$-triviality, convex hull, classical & mixed updates (`lines 73–106`) | `Papers/arxiv_2112_02956/Model.lean` | `opinionGraph`, `profileGraph`, `IsDeltaTrivial`, `maxOpinionDiam`, `mem_convexHull_range_iff_exists_stochastic`, `mixedDeffuantStep`, `deffuantStep`, `mixedDeffuantStep_const_eq_deffuantStep`, `convexHull_range_mixedDeffuantStep_subset`, `IsDeltaTrivial.mixedDeffuantStep` |
| Section 2: Pairwise norm inequalities (Lemma 1), Lyapunov functional $Z_c(t)$, equation (1), filtration, supermartingale & product model (`lines 108–140, 207`) | `Papers/arxiv_2112_02956/Model.lean` | `norm_mixedDeffuantStep_sub_add_le`, `norm_mixedDeffuantStep_sub_add_le_sub_two_mul`, `exists_unselected_social_edge_violates_lemma_inq`, `lyapunovZ`, `lyapunovZ_mixedDeffuantStep_le`, `two_mul_sub_le_lyapunovZ_sub`, `IsMixedDeffuantProcess`, `mixedDeffuantFiltration`, `supermartingale_lyapunovZ`, `mixedDeffuantMeasure` |
| Section 2–3: Convex-cluster Cauchy engine, Euclidean Chebyshev centers & Jung bounds, open-ball & $[0, 1]$ radial distributions (`lines 158–173, 219–222`) | `Papers/arxiv_2112_02956/Geometry.lean` | `IsPairwiseSegmentStep`, `exists_tendsto_of_isPairwiseSegmentStep`, `existsUnique_isCircumcenter_euclidean`, `diam_div_two_le_circumradius_circumcenter`, `circumradius_circumcenter_le_sqrt_three_mul_diam_div_two`, `integral_norm_sub_zero_cond_volume_ball`, `map_norm_sub_zero_cond_volume_ball_fin_one`, `unitIntervalEuclidean1D` |
| Section 2: Profile hitting time $\tau_\delta$ (Theorem 2) and eventual profile bounds & asymptotic stability (Corollary 3, `lines 141–170`) | `Papers/arxiv_2112_02956/Stability.lean` | `profileHittingTime`, `ae_profileHittingTime_lt_top`, `ae_profileHittingTime_lt_top_of_limsup_pos`, `ae_eventually_profileGraph_norm_sub_le`, `ae_exists_tendsto_mixedDeffuantTrajectory`, `ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le` |
| Section 3: Consensus event $\mathscr{C}$, $\mu = 0$ case, settling times $T_\delta$, connected-graph path induction (`lines 171–196, 217`) | `Papers/arxiv_2112_02956/Settling.lean` | `consensusEvent`, `consensusEvent_of_forall_eq_zero`, `literalProfileSettlingTime`, `measure_literalProfileSettlingTime_eq_top_pos`, `socialProfileSettlingTime`, `isDeltaTrivial_of_connected_of_profile_le`, `profileGraph_mixedDeffuantTrajectory_eq_of_connected_of_profile_le`, `not_exists_uniform_delta_for_all_eta` |
| Section 3–4: Anchor consensus lemma (Lemma 4), consensus probability lower bound (Theorem 5), full-consensus criterion, ball/$[0,1]$ bounds (Example 6) & 2D witness (`lines 178–224`) | `Papers/arxiv_2112_02956/Consensus.lean` | `ae_socialProfileSettlingTime_lt_top`, `ae_consensusEvent_of_socialProfileSettlingTime`, `lemma_consensus_euclidean`, `consensus_prob_ge_one_sub_div_euclidean`, `consensus_prob_eq_one_of_diam_le_euclidean`, `consensus_prob_ball_fin_one_ge`, `consensus_prob_unitInterval_fin_one_ge`, `consensus_prob_ball_euclidean_ge`, `witness_joint_nonvacuity` |
