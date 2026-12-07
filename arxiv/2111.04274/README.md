# Critical Branching as a Pure Death Process Coming Down from Infinity (`arXiv:2111.04274`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serik Sagitov, *Critical branching as a pure death process coming down from infinity* (`arXiv:2111.04274`, DOI `10.1017/jpr.2022.74`, compiled source `JAP2022.tex`).

## Summary & Scope

All declarations live in `namespace Papers.arxiv_2111_04274` and are verified with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This formalization establishes **all sound definitions, algebraic and analytic identities, lemmas, propositions, examples, and asymptotic theorems** in `JAP2022.tex`, including:

- the canonical Ulam–Harris tree probability space and discrete-time Galton–Watson process with overlapping generations (GWO-process) $Z(t)$ (Section 1 & equation (3.1));
- the Bellman–Harris implications $a = \mathrm{E}(L)$ and $a < \infty$, the Sevastyanov identity $a = \mathrm{Cov}(L, N) + \mathrm{E}(L)$, and the Section 1 Sevastyanov counterexample with $d = 0$ and $a = \infty$;
- all Section 2 formulas, increment transformations, arrival/absorption distributions $T$ and $T_0$, probability densities, and jump asymptotics for the limiting pure death process generating functions;
- the complete Section 3 proof of the single-time survival asymptotic $t Q(t) \to h$ (equation (1.4)), covering equation (3.2), Lemmas 1–4, Propositions 1–2, and Section 3.3–3.4 perturbation linearization;
- the Section 4 multi-time branching decomposition (4.5), Lemma 5, conditioned generating-function identities, lifespan-interval tail asymptotics, and positive proofs of Theorem 1, (4.4), and (4.9) in the short-lived regime $d = 0$ (all $k \ge 1$) as well as for Sevastyanov laws at $k = 1, y \ge 1$ ($d \ge 0$).

**Important scope notice:** During formalization, we found and formally proved under standard Lean axioms that the paper's multi-time scaling claims (4.4), (4.9), and Theorem 1 are **false as stated in the heavy-tailed regime $d > 0$ for $k \ge 2$**. Concrete and universally quantified disproofs on an explicit critical GWO law (`heavyTailCriticalGWOLaw`, satisfying all standing hypotheses (1.1), (1.3) with $d = 1 > 0$, and $a = 1 < \infty$), together with standing-hypothesis non-vacuity witnesses, are proved in `MultiDimAsymptotics.lean` and `ShortLivedLimit.lean`. See `## Formalization Notes` below.

## Formalization Notes

1. **Multi-time shift invariance vs. proportional scaling in Section 4.1 (`JAP2022.tex:795-806`, `JAP2022.tex:842-906`, `JAP2022.tex:922-938`, `arXiv:2111.04274`):**
   Lemma 5 holds for the fixed-lag function $P_k(m) = P_k(m + \bar t, \bar z)$, because the branching recursion (4.5) shifts all time coordinates by the same birth age $-\tau_j$ and therefore keeps the lag vector $\bar t = (t_1, \dots, t_k)$ constant. When $\bar t$ is specialized to $t_i = T(y_i - 1)$ at a target observation time $T$, evaluating the recursion at intermediate times $m \in \{1, \dots, T\}$ tracks the points $(m, m + T(y_2 - 1), \dots, m + T(y_k - 1))$ rather than the proportionally scaled points $(m, m y_2, \dots, m y_k)$. Consequently, the Section 3.4 maximum-modulus argument does not transfer to $Q_k(t \bar y, \bar z)$ when $d > 0$ and $k \ge 2$: on `Papers.arxiv_2111_04274.heavyTailCriticalGWOLaw` (where $L \ge 1$ has $\mathrm{P}(L > t) = (t + 1)^{-2}$ independently of $N \in \{0, 2\}$ with birth ages $\tau_1 = \tau_2 = 1$, giving $d = 1, a = 1, b = 1/2, c = 2$, and satisfying all standing hypotheses (1.1), (1.3) with $0 \le d < \infty$, and $a < \infty$), the exact one-step recurrence (`gwoMultiPGF_heavyTail_two_step`) produces a non-autonomous forcing term $\frac{1}{2(m+1)^2} + \frac{1}{2(m+t+1)^2}$ that is strictly smaller than $\frac{5/8}{m^2}$ for $m < t$. Induction against the rational barrier `heavyTailBarrier m t` at $\bar y = (1, 2)$, $\bar z = (1/2, 0)$ proves $t Q_2(t, 2t; 1/2, 0) \le 497/200 < 5/2 = h_2$ for all $t \ge 2$ (`Papers.arxiv_2111_04274.mul_gwoMultiQ_heavyTail_two_le`), which yields concrete and universally quantified counterexamples under all standing and local hypotheses for:
   - **Equation (4.4) (`JAP2022.tex:802-805`, `arXiv:2111.04274`)**: `Papers.arxiv_2111_04274.not_tendsto_mul_gwoMultiQ_heavyTailCriticalGWOLaw` and `Papers.arxiv_2111_04274.not_forall_tendsto_mul_gwoMultiQ`.
   - **Equation (4.9) (`JAP2022.tex:903-906`, `arXiv:2111.04274`)**: `Papers.arxiv_2111_04274.not_tendsto_gwoMultiQ_div_gwoSurvivalProb_heavyTailCriticalGWOLaw` and `Papers.arxiv_2111_04274.not_forall_tendsto_gwoMultiQ_div_gwoSurvivalProb`.
   - **Theorem 1 (`JAP2022.tex:179-207`, `arXiv:2111.04274`)**: for $k = 2, j = 0, \bar y = (1, 2), \bar z = (1/2, 0)$ under all standing and local hypotheses (1.1), (1.3), $a < \infty$, and (2.1), proved in `Papers.arxiv_2111_04274.not_tendsto_gwoCondMultiPGF_heavyTailCriticalGWOLaw` and `Papers.arxiv_2111_04274.not_forall_tendsto_gwoCondMultiPGF`.

   Standing-hypothesis non-vacuity witnesses are formalized in `Papers.arxiv_2111_04274.exists_critical_gwo_positive_tail_index` ($d = 1 > 0$) and `Papers.arxiv_2111_04274.exists_critical_gwo_zero_tail_index` ($d = 0$). Every compiled lemma, proposition, and theorem in `JAP2022.tex` is either proved unconditionally in full (Sections 1–3, Section 4.1–4.2 branching/conditioned identities, and the short-lived $d = 0$ and Sevastyanov $k = 1, y \ge 1$ regimes of Theorem 1) or formally disproved above under standard Lean axioms (equations (4.4), (4.9), and Theorem 1 in the heavy-tailed regime $d > 0, k \ge 2$); zero conditional wrappers assuming those claims are included.
2. **Parenthetical remark on $a = 1$ (`JAP2022.tex:136`, `arXiv:2111.04274`):**
   Section 1 remarks in passing that "$a = 1$ if and only if $L \equiv 1$". In fact, $a = \mathrm{E}(\tau_1 + \dots + \tau_N) = 1$ under $\mathrm{E}(N) = 1$ holds whenever all birth ages satisfy $\tau_j = 1$ almost surely, without forcing $L \equiv 1$. This is witnessed by `Papers.arxiv_2111_04274.heavyTailCriticalGWOLaw_meanGenerationLength_eq_one_and_tail_pos`, where $a = 1$ while $\mathrm{P}(L > 1) = 1/4 > 0$.
3. **Starting index in the Section 1 Sevastyanov $a = \infty$ example (`JAP2022.tex:166-175`, `arXiv:2111.04274`):**
   In the explicit Sevastyanov example $\mathrm{P}(L = t) = p_1 t^{-3} (\ln \ln t)^{-1}$, starting at $t = 2$ yields $\ln \ln 2 < 0$ (`Papers.arxiv_2111_04274.log_log_two_neg`), so no nonzero $p_1$ yields non-negative weights for all $t \ge 2$ (`Papers.arxiv_2111_04274.not_exists_nonneg_sevastyanovWeight_from_two`). Starting the support at $t \ge 3$ (where $\ln \ln t > 0$ and $n_t = \lfloor t / \ln t \rfloor \ge 2$) yields a genuine probability measure satisfying (1.1), (1.3) with $d = 0$, and $a = \infty$, formalized in `Papers.arxiv_2111_04274.exists_critical_sevastyanov_infinite_generationLength`.
4. **Illustrative plots (`JAP2022.tex:278-284`, `density.png`, `density1.png`):**
   Figure 1 illustrates the closed-form densities $f(y)$ and $f_0(y)$ for $c = 5$ and $c = 15$; all analytical properties of $f$ and $f_0$ (derivatives, jump at $y = 1$, and ratio limit as $c \to \infty$) are formalized in `PureDeathLimit.lean`.

## Module Structure

- `Papers/arxiv_2111_04274.lean` — public re-export umbrella.
- `Papers/arxiv_2111_04274/Defs.lean` — Ulam–Harris tree space `gwoTreeMeasure`, GWO life-law classes, population process `gwoPop` / `gwoPopReal`, $P(t), Q(t)$, and Section 3 functionals.
- `Papers/arxiv_2111_04274/Lemmas.lean` — root–subtree disintegration, non-linear branching equation (3.2), Lemmas 1–4, and $\Phi(z) \sim b z^2$ (3.18).
- `Papers/arxiv_2111_04274/SevastyanovAndExamples.lean` — parameter bounds $a \ge 1$, $b h^2 = a h + d$ (3.22), Sevastyanov and Bellman–Harris laws, and critical GWO witnesses (`binaryCriticalGWLaw` with $d = 0$, `heavyTailCriticalGWOLaw` with $d = 1$).
- `Papers/arxiv_2111_04274/SevastyanovCounterexample.lean` — Bellman–Harris $a < \infty$ theorem (`JAP2022.tex:148`), Section 1 Sevastyanov $d = 0, a = \infty$ counterexample (`JAP2022.tex:165-175`), and line-136 witness.
- `Papers/arxiv_2111_04274/SurvivalBounds.lean` — Propositions 1 and 2 and two-sided survival bounds (3.7).
- `Papers/arxiv_2111_04274/PerturbationLinearization.lean` — general Section 3.3 perturbation linearization transitions ((3.8) $\Rightarrow$ (3.11) $\Rightarrow$ (3.12)).
- `Papers/arxiv_2111_04274/SurvivalAsymptotics.lean` — Section 3.3–3.4 asymptotics ((3.21), (3.8), (3.11), (3.12), (3.26)) and equation (1.4): $t Q(t) \to h$.
- `Papers/arxiv_2111_04274/PureDeathLimit.lean` — Section 2 limiting pure death process PGFs, increment transformations ((2.2), (2.3)), arrival/absorption distributions $T$ and $T_0$, densities, and jump asymptotics.
- `Papers/arxiv_2111_04274/MultiDimGenerating.lean` — Section 4.1–4.2 multi-dimensional generating functions $P_k, Q_k, P_k^*, Q_k^*$, multi-time branching equation (4.5), Lemma 5, and conditioned PGF decompositions.
- `Papers/arxiv_2111_04274/MultiDimAsymptotics.lean` — lifespan-interval tail asymptotics, $t^2 D_k(ty, t) \to 0$ (for $d = 0$ and Sevastyanov laws), $d > 0$ non-vacuity witness, and concrete $d = 1, k = 2$ disproofs of (4.4), (4.9), and Theorem 1.
- `Papers/arxiv_2111_04274/ShortLivedLimit.lean` — positive proofs of (4.4), (4.9), and Theorem 1 for $d = 0$ (all $k \ge 1$) and for Sevastyanov laws at $k = 1, y \ge 1$, plus universally quantified disproofs of (4.4), (4.9), and Theorem 1.

## Source & Attribution

- **Title**: *Critical branching as a pure death process coming down from infinity*
- **Author(s)**: Serik Sagitov
- **Copyright**: Copyright © 2021 Serik Sagitov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04274 (`arXiv:2111.04274v2`); DOI: https://doi.org/10.1017/jpr.2022.74; arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
