# A Phase Transition for the Probability of Being a Maximum Among Random Vectors with General i.i.d. Coordinates (`arXiv:2112.15534v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Royi Jacobovic and Or Zuk's preprint *A phase transition for the probability of being a maximum among random vectors with general iid coordinates* (`arXiv:2112.15534v2`, `ParetoPhaseTransition_Revision02.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Royi Jacobovic and Or Zuk, *A phase transition for the probability of being a maximum among random vectors with general iid coordinates* (`ParetoPhaseTransition_Revision02.tex`, `arXiv:2112.15534v2`). Every counterexample below compiles under standard Lean axioms on genuine probability measures or deterministic vector arrays satisfying the standing assumptions of the preprint.

---

### 1. Generalized Survival Inverse Inequality `S(S⁻¹(y)) ≤ y` (Section 2.4)

- **Source location**: `ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`), Section 2.4 ("The factor $\gamma$").
- **Printed statement**:
  "Since $S$ is a nonincreasing leftcontinuous function, $S[S^{-1}(y)] \le y$ for every $y \in (0, 1)$." This inequality is then invoked in the last inequality step of the integral chain
  $$\gamma = \int_0^\infty P[X > S^{-1}(e^{-t})]\,dt = \int_0^\infty S[S^{-1}(e^{-t})]\,dt \le \int_0^\infty e^{-t}\,dt = 1.$$
- **Note**: Because $S(x) = P(X \ge x)$ is antitone and **left-continuous** (not right-continuous), taking the infimum $S^{-1}(y) = \inf \{x \in \mathbb{R} : S(x) \le y\}$ approaches $x_0 = S^{-1}(y)$ from the right, where $S$ can jump downward whenever $\mu$ has an atom at $x_0$. Thus $\lim_{x \downarrow x_0} S(x) = P(X > x_0) \le y$, whereas $S(x_0) = P(X \ge x_0) = P(X > x_0) + \mu(\{x_0\})$ can strictly exceed $y$. Moreover, in the integral chain, $P(X > S^{-1}(e^{-t}))$ is strictly smaller than $S(S^{-1}(e^{-t}))$ whenever $\mu(\{S^{-1}(e^{-t})\}) > 0$ (for example, $S(S^{-1}(e^{-t})) = 1/2$ for all $t > \log 2$ under $\mathrm{Bernoulli}(1/2)$, making $\int_0^\infty S[S^{-1}(e^{-t})]\,dt = \infty$), and at flat plateaus of $S$, $P(S(X) < y)$ can differ from $P(X > S^{-1}(y))$ at the plateau level.
- **Lean counterexamples**:
  - Point mass witness (`Papers.arxiv_2112_15534.survivalFun_survivalInv_dirac_gt` in [SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean)): for $\mu = \delta_0$ and $y = 1/2$, `survivalInv (Measure.dirac 0) (1 / 2) = 0` and `survivalFun (Measure.dirac 0) 0 = 1 > 1 / 2`.
  - Non-Dirac witness (`Papers.arxiv_2112_15534.survivalFun_survivalInv_bernoulli_gt` in [MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean)): for $\mu = \mathrm{Bernoulli}(1/2)$ on $\{0, 1\}$ (`bernoulliMeasure 1 0 pHalf`) and $y = 1/4$, `survivalInv μ (1 / 4) = 1` and `survivalFun μ 1 = 1 / 2 > 1 / 4`.
- **Amended statements**:
  - `measureReal_Ioi_survivalInv_le` ([SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean)): for every real probability measure $\mu$ and $y \in (0, 1]$, $P(X > S^{-1}(y)) = \mu.\mathrm{real}((S^{-1}(y), \infty)) \le y$.
  - `measureReal_survivalFun_le_le` ([SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean)): for every real probability measure $\mu$ and $y \in [0, 1]$, $\mu.\mathrm{real}(\{x : S(x) \le y\}) \le y$. Applying this sublevel bound in the layer-cake integral proves $\gamma \le 1$ unconditionally (`lintegral_neg_log_survivalFun_le_one`, `gammaConst_le_one`).

---

### 2. Characterization of `γ = 0` and Non-Dirac Hypothesis (Sections 2.2 and 2.4)

- **Source location**: `ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`), Section 2.4 ("The factor $\gamma$"), Section 2.2 (Initial observation, item 2), and Section 4 (Proof of Theorem 1).
- **Printed statements**:
  - Section 2.4: "Moreover, $\gamma = 0$ if and only if $S \equiv 1$, which means that $X$ is infinite. Thus, the assumption that $X$ is real-valued implies that $\gamma \in (0, 1]$."
  - Section 2.2 (Initial observation 2): "For every fixed $n \ge 1$, $\mathbf{1}_{\mathcal{P}_{k,n}}(1) \xrightarrow{k \to \infty} 1$, $P$-a.s."
- **Note**: For any Dirac point mass $\mu = \delta_c$ ($c \in \mathbb{R}$), the random variable $X$ is real-valued and its survival function satisfies $S(x) = 1$ for $x \le c$ and $S(x) = 0$ for $x > c$ (so $S \not\equiv 1$), yet $S(X) = 1$ almost surely and hence $\gamma = -\mathbb{E}[\log S(X)] = 0$. Furthermore, for any Dirac law and any fixed $n \ge 2$, all vectors $X_1^k, \dots, X_n^k$ equal $(c, \dots, c)$ almost surely, so every vector weakly dominates the first and $\mathbf{1}_{\mathcal{P}_{k,n}}(1) = 0$ almost surely for all $k$, contradicting Initial Observation 2 (as well as making $\gamma^{-1}$ undefined in Theorem 1 and Corollary 1).
- **Lean counterexamples**:
  - `gammaConst_dirac` ([SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean)): `gammaConst (Measure.dirac c) = 0` for all $c \in \mathbb{R}$ (while `survivalFun_dirac` shows $S(x) = 0 \ne 1$ for $x > c$).
  - `paretoProb_dirac_of_two_le` ([MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean)): `paretoProb (Measure.dirac c) k n = 0` for all $c \in \mathbb{R}$, $k \in \mathbb{N}$, and $2 \le n$.
  - `ae_tendsto_paretoIndicator_dirac_zero` ([MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean)): for any array $X$ with marginal law `Measure.dirac c` and $2 \le n$, `1_{0 ∈ randomParetoSet X k n} → 0` almost surely as $k \to \infty$.
- **Amended statements**:
  - `gammaConst_eq_zero_iff_dirac` and `gammaConst_pos_iff_not_dirac` ([SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean)): $\gamma = 0 \iff \exists c \in \mathbb{R},\ \mu = \delta_c$, and $0 < \gamma \iff \neg \exists c \in \mathbb{R},\ \mu = \delta_c$.
  - `ae_tendsto_paretoIndicator_one_of_fixed_n` ([MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean)): Initial Observation 2 holds under the sharp condition `n = 1 ∨ ¬ ∃ c : ℝ, μ = Measure.dirac c`.
  - Coupling and phase-transition results (`exists_ae_maxGeom_le_maxDomRunLength`, `exists_ae_maxDomRunLength_le_maxGeom`, `ae_tendsto_maxDomRunLength_div_log`, Theorem 1, Corollary 1) assume `¬ ∃ c : ℝ, μ = Measure.dirac c`.

## Source & Attribution

- **Title**: *A phase transition for the probability of being a maximum among random vectors with general iid coordinates*
- **Author(s)**: Royi Jacobovic, Or Zuk
- **Copyright**: Copyright © 2021 Royi Jacobovic, Or Zuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15534 (`arXiv:2112.15534v2`); arXiv math.PR (2021, v2 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom profile**: Every formalized definition, theorem, and counterexample is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no external axiom pillars, and no open-conjecture hypotheses. Ferguson's geometric-maximum limit (Theorem 2 of Ferguson 1993) is proved directly in `SurvivalGamma.lean`.
- **Formalized content**: All formalizable definitions, lemmas, propositions, theorems, corollaries, examples, and remarks across Sections 2, 3, and 4 of `ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`).
- **Boundary & qualifications**:
  - Literature results cited solely for external comparison in Section 3.1 (Hwang's uniform normal/Gamma approximation and fixed-$k$ variance/CLT asymptotics) and numerical plots/open conjectures in Section 3.3 are outside the paper's own theorem set.
  - Two mathematical discrepancies in the preprint (atom behavior of $S(S^{-1}(y))$, and Dirac degeneracy $\gamma = 0$ affecting $\gamma \in (0, 1]$ and Initial Observation 2 when $n \ge 2$) are documented with concrete counterexamples and amended statements in `## Formalization Notes`.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2112_15534`.

## Section-to-Module Mapping

| Source section (`ParetoPhaseTransition_Revision02.tex`) | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Umbrella export | [arxiv-2112.15534.lean](Papers/arxiv_2112_15534/) | Re-exports all six submodules |
| §2.1 Multivariate maximum (Def. 1, Rems. 1–2) | [ParetoFront.lean](Papers/arxiv_2112_15534/ParetoFront.lean) | `isParetoMax`, `paretoSet`, `isWeakParetoMax`, `weakParetoSet`, invariance and examples |
| §2.2 Problem description, item 1 (fixed $k$) | [ParetoFront.lean](Papers/arxiv_2112_15534/ParetoFront.lean) | `vecPrefix`, `randomParetoSet`, `tendsto_paretoProb_atTop_zero`, `ae_eventually_not_mem_randomParetoSet_zero`, `ae_tendsto_indicator_randomParetoSet_zero` |
| §2.2 Problem description, item 2 (fixed $n$) | [MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean) | `ae_tendsto_paretoIndicator_one_of_fixed_n` (with non-Dirac qualification for $n \ge 2$) |
| §2.3 Main result (`Theorem 1`, `Corollary 1`) | [MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean) | `ae_tendsto_paretoIndicator_one_of_liminf_gt`, `ae_tendsto_paretoIndicator_zero_of_limsup_lt`, `tendsto_paretoProb_one_of_liminf_gt`, `tendsto_paretoProb_zero_of_limsup_lt` |
| §2.4 Factor $\gamma$ & Bernoulli example | [SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean) | `survivalFun`, `survivalInv`, `gammaConst`, `gammaConst_nonneg`, `gammaConst_le_one`, `gammaConst_eq_one_of_nullSingletonClass`, `gammaConst_eq_zero_iff_dirac`, `gammaConst_bernoulliMeasure`, `gammaConst_bernoulliMeasure_le_exp_neg_one` |
| §3 Distribution effect (`Proposition 1`, Rem.) | [ParetoFront.lean](Papers/arxiv_2112_15534/ParetoFront.lean), [BernoulliCase.lean](Papers/arxiv_2112_15534/BernoulliCase.lean) | `paretoProb_le_weakParetoProb`, `paretoProb_eq_weakParetoProb_of_nullSingletonClass`, `paretoProb_eq_uniform_of_nullSingletonClass`, `paretoProb_le_uniform`, `bernoulli_paretoProb_le`, non-ordering witnesses |
| §3.1 Continuous distribution | [ContinuousCase.lean](Papers/arxiv_2112_15534/ContinuousCase.lean) | `paretoProb_eq_combSum_of_nullSingletonClass`, `paretoProb_one_left_of_nullSingletonClass`, `paretoProb_recurrence_of_nullSingletonClass`, `orderedTupleFinset`, `paretoProb_eq_orderedSum_of_nullSingletonClass`, `tendsto_paretoProb_div_log_pow_of_nullSingletonClass` |
| §3.2 Bernoulli distribution & variance | [BernoulliCase.lean](Papers/arxiv_2112_15534/BernoulliCase.lean) | `paretoProb_bernoulli_eq`, `tendsto_paretoProb_bernoulli_asymp`, `weakParetoProb_bernoulli_eq`, `tendsto_weakParetoProb_bernoulli`, `bernoulliCellCounts`, `hasLaw_bernoulliCellCounts`, `jointParetoProb_bernoulli_eq`, `variance_card_randomParetoSet_bernoulli`, `tendsto_mul_paretoProb_bernoulli_zero`, `tendsto_variance_bernoulli_zero` |
| §4 Geometric coupling (`Lemma 1`) | [PhaseTransition.lean](Papers/arxiv_2112_15534/PhaseTransition.lean) | `domRunLength`, `maxDomRunLength`, `ae_exists_lt_of_not_dirac`, `mem_randomParetoSet_zero_iff_maxDomRunLength_lt`, `firstDomExceed`, `firstGeomExceed`, `exists_ae_maxGeom_le_maxDomRunLength`, `exists_ae_maxDomRunLength_le_maxGeom` |
| §4 Extended Ferguson limit & Theorem 1 proof | [SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean), [MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean) | `maxGeom`, `tendsto_maxGeom_div_log_ae`, `ae_tendsto_maxDomRunLength_div_log` |
| Counterexamples & boundary witnesses | [SurvivalGamma.lean](Papers/arxiv_2112_15534/SurvivalGamma.lean), [MainResults.lean](Papers/arxiv_2112_15534/MainResults.lean) | `survivalFun_survivalInv_dirac_gt`, `survivalFun_survivalInv_bernoulli_gt`, `paretoProb_dirac_of_two_le`, `ae_tendsto_paretoIndicator_dirac_zero`, `maxDomRunLength_eq_not_mem_randomParetoSet`, `reversed_runLength_lt_not_mem_randomParetoSet` |
