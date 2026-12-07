# Lean 4 Formalization of `arXiv:2103.16708v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spread of Infection over P.A. random graphs with edge insertion*
- **Author(s)**: Caio Alves, Rodrigo Ribeiro
- **Copyright**: Copyright © 2021 Caio Alves, Rodrigo Ribeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16708v1 (`arXiv:2103.16708v1`, submitted 2021-03-30); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes **100% of compiled definitions, lemmas, propositions, theorems, and
corollaries** from `arXiv:2103.16708v1`, **unconditionally under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2103_16708`. No extra axioms or megatheorems are introduced or imported.

All constructions use canonical shared carriers from `Mathlib` (`Graph ℕ ℕ`,
`Kernel.trajMeasure`, `ProbabilityTheory.bernoulliMeasure`, `Measure.pi`, `Martingale`,
`Filtration.piLE`) and `PaperLib` (`IsSlowlyVarying`, `IsRegularlyVarying`,
`HasKaramataRepresentation`, `Azuma`, `SequentialChernoff`, `MultiplicativeChernoff`).

## Module Map

- [Papers/arxiv_2103_16708.lean](Papers/arxiv_2103_16708/) — root export module importing all nine
  submodules.
- [Appendix.lean](Papers/arxiv_2103_16708/Appendix.lean) — Azuma–Hoeffding inequalities (Theorem 3), Karamata's
  representation and integration theorems (Corollary 4, Corollary 5, Theorem 6), and
  counterexamples for printed appendix discrepancies.
- [Model.lean](Papers/arxiv_2103_16708/Model.lean) — edge-step functions and regularity conditions (`IsEdgeStepFn`,
  `DecreasesTo`, `SatisfiesVInf`, `SatisfiesCondS`, `InRES`), normalizing products `phi`/`xi`,
  preferential-attachment state/law (`PAState`, `paLaw`, `paGraph`, `paDegree`, `paNeighborCard`,
  `paDegOneCard`, `paBirthTime`), bootstrap percolation (`bpStep`, `bpIter`, `bpFinal`,
  `bpOutbreakTime`, `bpProb`, `bpLaw`), and non-vacuity witness `exists_inRES_satisfiesCondS`.
- [Transitions.lean](Papers/arxiv_2103_16708/Transitions.lean) — exact degree/vertex updates under `vertexStep` and
  `edgeStep`, one-step Markov and history-dependent conditional expectations under `paLaw`, valid
  trajectory invariants (`IsValidPATraj`, `paLaw_validTraj`, `sum_paDegree_eq`), filtration
  measurability, and the deterministic 3-round outbreak cascade (`bpOutbreakTime_le_three_of_star`).
- [DegreeTransitions.lean](Papers/arxiv_2103_16708/DegreeTransitions.lean) — vertex-step indicators `paVertexStepInd`,
  exact MGF product identity and expectation for `paVertexCount`, conditional degree recurrence, and
  tail-window degree sum and excess bounds.
- [GraphTransitions.lean](Papers/arxiv_2103_16708/GraphTransitions.lean) — monotonicity of `paGraph`, `paNeighborCard`, and
  `bpEdgeCount` on `IsValidPATraj`, plus one-step conditional probability lower bounds for single
  and disjoint-set edge insertions and neighborhood growth.
- [AsymptoticsAndCounts.lean](Papers/arxiv_2103_16708/AsymptoticsAndCounts.lean) — `f(t) log t → 0` (Lemma 3.1),
  `𝔼[V_t(f)] ~ f(t)t/(1 - γ)` (`bootstrap.tex:19-23`), `V_t(f)` Chernoff tail (`bootstrap.tex:92-95`),
  and the exponential lower tail and w.h.p. linear-in-`f(t)t` lower bound on degree-`1` vertices
  `N_t(1)` (`bootstrap.tex:230`).
- [DegreeLowerBound.lean](Papers/arxiv_2103_16708/DegreeLowerBound.lean) — degree increment recurrence and single-vertex
  martingale (Lemma 2.1), slow variation of `ξ` (Lemma 2.2), linear-growth equivalence
  `φ(t, f) ≍ t ↔ (S)`, block martingale `paBlockMartingale`, Karamata quadratic-variation tail
  bound, and Theorem 1.
- [GraphProperties.lean](Papers/arxiv_2103_16708/GraphProperties.lean) — condition `(L)` (`SatisfiesCondL`), `scaleG`,
  `scaleH`, graph observables (`graphDegree`, `graphNeighborCard`), families `GraphProp1`–`GraphProp4`
  and `outbreakGraphs`, Lemma 3.3–Lemma 3.6, and all-times extension
  `exists_all_times_outbreak_family`.
- [Outbreak.lean](Papers/arxiv_2103_16708/Outbreak.lean) — monotonicity of `bpLaw` (`bpLaw_mono_final`,
  `bpLaw_mono_outbreakTime`), monotone `(L)` slowdown (`exists_monotone_condL_slowdown`), round-0
  star-neighbor Chernoff bound (`bpLaw_star_neighbors_ge_of_outbreakGraph`), and the main outbreak
  theorems (`thm_tau_and_bootstrap`, `thm_tau`, `thm_bootstrap`).
- [Formalization Notes](#formalization-notes) — statement discrepancies and formalization notes with verified
  counterexamples.

## Source-to-Lean Correspondence

| Source item (`file.tex:line`) | Lean declaration(s) |
| :--- | :--- |
| PA rule (`intro_nova.tex:20-34`) | `PAState`, `PAState.toGraph`, `paStepMeasure`, `paKernel`, `paLaw`, `paGraph`, `paDegree` |
| Conditions `(D_p)`, `(V_∞)`, `(S)`, `(RES)` (`intro_nova.tex:38-61`) | `IsEdgeStepFn`, `DecreasesTo`, `SatisfiesVInf`, `SatisfiesCondS`, `InRES`, `exists_inRES_satisfiesCondS` |
| Definition of `φ(t)`, `φ(t) ≍ t ↔ (S)` (`intro_nova.tex:69-73`) | `phi`, `phi_linear_bounds_of_satisfiesCondS`, `phi_isTheta_iff_satisfiesCondS` |
| Theorem 1 (`intro_nova.tex:74-88`) | `deg_lower_bound_all_times`, `deg_lower_bound_eventually` |
| Bootstrap percolation and `τ_c` (`intro_nova.tex:92-120`) | `bpStep`, `bpIter`, `bpFinal`, `bpOutbreakTime`, `bpSeed`, `bpProb`, `bpLaw` |
| Theorem 2 (`intro_nova.tex:106-114`) | `thm_bootstrap`, `thm_tau_and_bootstrap` |
| Theorem 2' (`intro_nova.tex:122-126`) | `thm_tau`, `thm_tau_and_bootstrap` |
| Lemma 2.1 (`bound_on_the_degree.tex:6-25`) | `condExp_paDegree_inc_ge_birth`, `paDegMartingale`, `martingale_paDegMartingale` |
| Definition of `ξ(s)`, Lemma 2.2 (`bound_on_the_degree.tex:44-53`) | `xi`, `phi_eq_mul_xi`, `xiReal`, `isSlowlyVarying_xiReal`, `lemma_xi_slowly` |
| Lemma 3.1 (`bootstrap.tex:5-9`) | `tendsto_mul_log_nhds_zero` |
| `𝔼[V_t(f)]` asymptotic (`bootstrap.tex:19-23`) | `expected_paVertexCount_isEquivalent`, `eventually_integral_paVertexCount_le` |
| Condition `(L)` (`bootstrap.tex:26-30`) | `SatisfiesCondL`, `exists_monotone_condL_slowdown` |
| Lemma 3.2 (monotonicity on `(a_t)`, `bootstrap.tex:32-37`) | `bpLaw_mono_final`, `bpLaw_mono_outbreakTime` |
| Scaling functions `g`, `h` (`bootstrap.tex:43-52`) | `scaleG`, `scaleH`, `tendsto_scaleH_atTop` |
| Property `𝒫_t^1`, Lemma 3.3, `V_t(f)` Chernoff bound (`bootstrap.tex:75-97`) | `GraphProp1`, `lemma_p1`, `tendsto_measureReal_graphProp1_one`, `eventually_measureReal_paVertexCount_ge_le` |
| Property `𝒫_{(r+1)t}^2`, Lemma 3.4 (`bootstrap.tex:99-114`) | `GraphProp2`, `lemma_p2` |
| Property `𝒫_{(r+1)^2 t}^3`, Lemma 3.5, `N_t(1)` lower bound (`bootstrap.tex:168-244`) | `GraphProp3`, `eventually_measureReal_paDegOneCard_lt_le_exp`, `tendsto_measureReal_paDegOneCard_mul_ge_one`, `lemma_p3` |
| Property `𝒫_{2(r+1)^2 t}^4`, Lemma 3.6, all-times family (`bootstrap.tex:246-320`) | `GraphProp4`, `outbreakGraphs`, `lemma_p4`, `exists_all_times_outbreak_family` |
| Theorem 3 (`appendix.tex:6-14`) | `azuma_hoeffding_one_sided`, `azuma_hoeffding`, `azuma_printed_bound_counterexample` |
| Corollary 4, Corollary 5, Theorem 6 (`appendix.tex:20-50`) | `karamata_representation`, `rvf_neg_tendsto_zero`, `slowlyVarying_rpow_neg_tendsto_zero`, `slowlyVarying_rpow_pos_tendsto_atTop`, `karamata_integral_direct`, `karamata_integral_tail`, `karamata_tail_sign_counterexample` |

## Model Conventions & Formalization Notes

- **1-based indexing**: Following the paper's positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$,
  times `t`, vertex labels `i`, and block sizes `N` satisfy `1 ≤ t`, `1 ≤ i`, `1 ≤ N`
  (`paVertexCount 1 ω = 1`, `paLaw` indexed at `n = t - 1`).
- **Clamped percolation probability (`bpProb V a`)**: Defined as `min 1 (max 0 (a / (#V : ℝ)))` (and
  `0` if `#V = 0`), which coincides with `a / |V|` whenever `0 ≤ a ≤ |V|` (`bpProb_coe_eq_div`)
  while remaining a valid probability in `[0, 1]` when an arbitrary sequence `a_t → +∞` exceeds
  `|V(G_t)|`.
- **Generalizations**:
  - `deg_lower_bound_all_times` and `deg_lower_bound_eventually` require only
    `IsEdgeStepFn f ∧ Tendsto f atTop (𝓝 0)` (without requiring monotonicity `(D_0)`), and the
    constant `C_f > 0` is uniform across all `N ≥ 1`.
  - `bpLaw_mono_final` and `bpLaw_mono_outbreakTime` hold for arbitrary reals `a ≤ a'`.
  - `thm_tau_and_bootstrap`, `thm_tau`, and `thm_bootstrap` hold for every sequence `a : ℕ → ℝ`
    with `Tendsto a atTop atTop` (not merely monotone increasing sequences) via
    `exists_monotone_condL_slowdown`, with constant `c > 0` depending only on `(f, γ, r)` and
    uniform convergence `lb t ≤ ℚ_{G, a_t, r}(...)` across all `G ∈ 𝒢_t`.
- **Standing asymptotic regime in Section 3 (Lemma 3.3)**: Matching Section 3's
  large-$t$ convention (`bootstrap.tex:4, 21–23, 54, 81, 96`) and unbounded rate sequence
  $a_t \to \infty$, `lemma_p1` (`bootstrap.tex:82-85`) establishes its quantitative lower bound
  eventually (`∀ᶠ t : ℕ in atTop`).
- **Local conventions and source adjustments**: Documented in full in [Formalization Notes](#formalization-notes)
  (`intro_nova.tex:30` step-index shift, `appendix.tex:8, 10, 12` Azuma prefactor/denominator/index,
  `appendix.tex:47` Karamata tail sign, and `bootstrap.tex:112, 124, 142, 158, 162, 210–230, 264` /
  `bound_on_the_degree.tex:132-135` index and constant typos).

## Formalization Notes

Formalization target: Caio Alves and Rodrigo Ribeiro, *Spread of Infection over P.A. random
graphs with edge insertion*, [`arXiv:2103.16708v1`](https://arxiv.org/abs/2103.16708v1) (submitted
2021-03-30; source in `arXiv:2103.16708v1`).

All formalizations, repairs, and counterexamples below are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2103_16708`.

### 1. Bernoulli parameter index shift at step $t \to t+1$ (`intro_nova.tex:30`)

- **Compiled source**: `intro_nova.tex:30` states $Z_t \eqd \mathrm{Ber}(f(t))$ when advancing from
  $G_t(f)$ to $G_{t+1}(f)$, whereas the definition of $\phi(t)$ (`intro_nova.tex:71`),
  Lemma 2.1 (`bound_on_the_degree.tex:14, 34`), the definition of $\xi(s)$
  (`bound_on_the_degree.tex:47`), and Lemma 3.4 / Lemma 3.5
  (`bootstrap.tex:124, 210`) consistently use $f(t+1)$ at step $t \to t+1$.
- **Lean formalization**: `Papers.arxiv_2103_16708.paStepProb` evaluates `f ((n : ℝ) + 2)` at
  step `n` (`t = n + 1 → n + 2`), matching `phi`, `xi`, and all proofs throughout the paper.

### 2. Prefactor, denominator, and summation index in Azuma–Hoeffding (`appendix.tex:8, 10, 12`, Theorem 3)

- **Compiled source**: `appendix.tex:12` states the two-sided bound as
  $\mathbb{P}(|M_n - M_0| > \lambda) \le \exp(-\lambda^2 / \sum_{i=1}^n a_i^2)$ (and `appendix.tex:10`
  prints `\l > 0` for $\lambda > 0$), omitting the factor of $2$ in front of $\exp$, omitting the
  factor of $2$ in the denominator, and indexing the sum over $i = 1, \dots, n$ despite $M_0$ on
  line `12` and $|M_{i+1} - M_i| \le a_i$ on line `8`.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2103_16708.azuma_printed_bound_counterexample` (`Appendix.lean`) constructs a
    1-step symmetric Rademacher martingale ($M_0 = 0$, $M_1 = \pm 1$, $a_0 = 1$, $\lambda = 1/2$)
    for which $\mathbb{P}(|M_1 - M_0| > 1/2) = 1 > \exp(-1/4)$.
  - `Papers.arxiv_2103_16708.azuma_hoeffding` (`Appendix.lean`) proves the exact two-sided
    bound `2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k : ℝ) ^ 2))`.

### 3. Sign in Karamata tail integration (`appendix.tex:47`, Theorem 6, part (b))

- **Compiled source**: For $\alpha < -1$, `appendix.tex:47` prints
  $\int_x^\infty t^\alpha \ell(t)\,dt \sim \frac{x^{1+\alpha}\ell(x)}{1+\alpha}$, omitting the
  leading minus sign (since $1 + \alpha < 0$, the printed right-hand side is negative whenever
  $\ell > 0$, whereas the integral is positive).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2103_16708.karamata_tail_sign_counterexample` (`Appendix.lean`) refutes the
    unsigned asymptotic for $\ell \equiv 1$ and $\alpha = -2$.
  - `Papers.arxiv_2103_16708.karamata_integral_tail` (`Appendix.lean`) proves the signed
    asymptotic `-(x ^ (1 + α) * ℓ x / (1 + α))`.

### 4. Graph-index typos and proof constants in Lemma 3.4, Lemma 3.5, Lemma 3.6, and Theorem 1

- **Lemma 3.4 (`bootstrap.tex:112, 124, 142, 158, 162`)**: The statement (`bootstrap.tex:112`)
  prints $G_t(f) \in \mathcal{P}_{(r+1)t}^2$ instead of $G_{(r+1)t}(f) \in \mathcal{P}_{(r+1)t}^2$
  (matching `bootstrap.tex:115, 161`). Inside the proof, `bootstrap.tex:124` writes denominator
  $2 s^2$ instead of $4 s^2$ (self-loop attachments when $j = v^*$ occur with probability
  $(1 - f(s+1)) d_s(v^*)^2 / (4 s^2)$), `bootstrap.tex:142` writes $k \in \{2, \dots, r\}$ instead
  of $\{2, \dots, r+1\}$ as on `bootstrap.tex:119`, `bootstrap.tex:158` omits $(1 - \gamma)$ in
  $15 f(t) t / 8$ (cf. `bootstrap.tex:117, 150`), and `bootstrap.tex:162` prints stray
  $G_{(r+1)t}^1 \notin \mathcal{P}_{(r+1)t}^1$. Formalized with the uniform $1/(4 s^2)$ bound and
  $1 - f(s+1) \ge 8/9$ as `Papers.arxiv_2103_16708.lemma_p2`.
- **Lemma 3.5 (`bootstrap.tex:210, 214, 219–221, 227, 230`)**: `bootstrap.tex:210` puts $65$
  in the numerator ($\frac{65 |A_s|}{t}$) and drops $(r+1)^2$ in the denominator (instead of
  $\frac{|A_s|}{65(r+1)^2 t}$), and `bootstrap.tex:214` omits $(r+1)^2$ in the denominator of
  $q_{(r+1)t}$. Furthermore, `bootstrap.tex:219, 221, 227, 230` write $\mathrm{bin}(t, q_{(r+1)t})$
  instead of the $(r+1)t$ available steps, `bootstrap.tex:221` prints $c N_{(r+1)t}(1)/4$, and
  `bootstrap.tex:230` prints $C_{2(r+1)t}$ without $|\cdot|$. Formalized via sequential Chernoff
  over $(r+1)t$ steps with parameter $\zeta_0 = \frac{1}{64} \cdot (128(r+1)^3)^{-r} > 0$ as
  `Papers.arxiv_2103_16708.lemma_p3`.
- **Lemma 3.6 (`bootstrap.tex:264`)**: Prints $G_t(f) \in \mathcal{P}_{2(r+1)^2 t}^4(\zeta, \kappa)$
  instead of $G_{2(r+1)^2 t}(f) \in \mathcal{P}_{2(r+1)^2 t}^4(\zeta_0, \kappa_0)$ (matching
  `bootstrap.tex:262, 267, 284`). Formalized with explicit $(f, r)$-dependent constants $\zeta_0, \kappa_0 > 0$
  as `Papers.arxiv_2103_16708.lemma_p4`.
- **Theorem 1 proof (`bound_on_the_degree.tex:132–135`)**: Prints the increment
  bound as $3/\phi(s+1)$ and its square as $9\phi(s+1)^{-1}$ (missing the exponent $2$). The sharp
  increment bound $|\Delta W_{N,s}| \le 2/\phi(s+1)$ is proved in
  `Papers.arxiv_2103_16708.paBlockMartingale_inc_bound` (`DegreeLowerBound.lean`).
