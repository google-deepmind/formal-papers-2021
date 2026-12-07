# Follow-the-Regularized-Leader Routes to Chaos in Routing Games

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, and Georgios Piliouras, *Follow-the-Regularized-Leader Routes to Chaos in Routing Games*, `arXiv:2102.07974v2` (ICML 2021, PMLR 139:925–935).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`FoReL_arxiv_submission.tex`, lines 1–1166) of Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, and Georgios Piliouras, *Follow-the-Regularized-Leader Routes to Chaos in Routing Games*, `arXiv:2102.07974v2`, together with sharp repaired formalizations and compiling Lean 4 counterexamples.

---

### 1. Boundary Inclusion $a = -2\Psi'(b)$ in Corollary 6.3 (Section 6.1)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 560–562 (Corollary 6.3), `arXiv:2102.07974v2`.
* **Note**: Corollary 6.3 states that under $\Psi''' < 0$ on $(0, 1)$, the Nash equilibrium $b$ attracts all points from $(0, 1)$ *"if and only if $a \in (0, -2\Psi'(b))$"*. At the period-doubling boundary $a = -2\Psi'(b)$ (where $f'_{a,b}(b) = -1$), Lemma 6.1 and $\Psi''' < 0$ still exclude period-$2$ points of $f_{a,b}$ in $(0, 1)$, so every trajectory starting in $(0, 1)$ still converges to $b$. Across all $a \in \mathbb{R}$, global attraction on $(0, 1)$ holds if and only if $a \in (0, -2\Psi'(b)]$; the open interval $(0, -2\Psi'(b))$ instead characterizes hyperbolic linear stability $|f'_{a,b}(b)| < 1$ combined with global attraction.
* **Amended statements in Lean**: `IsSSCRegularizer.tendsto_all_Ioo_iff_mem_Ioc` (equivalence with `Set.Ioc 0 (-2 * deriv (psiOf R) b)`) and `IsSSCRegularizer.hyperbolic_and_global_attracting_fixedPt_iff` in [`CesaroAndStability.lean`](Papers/arxiv_2102_07974/CesaroAndStability.lean).
* **Lean counterexample**: `shannonReg_boundary_global_attraction` in [`CesaroAndStability.lean`](Papers/arxiv_2102_07974/CesaroAndStability.lean) verifies that for `shannonReg` at $b = 1/2$ and $a = 8 = -2\Psi'(1/2)$, $a \notin (0, -2\Psi'(1/2))$ and $|f'_{8, 1/2}(1/2)| = 1$, yet every $x \in (0, 1)$ converges to $1/2$:

```lean
import Papers.arxiv_2102_07974.CesaroAndStability

open Papers.arxiv_2102_07974

example :
    (8 : ℝ) ∉ Set.Ioo 0 (-2 * deriv (psiOf shannonReg) (1 / 2)) ∧
    |deriv (forelMap shannonReg 8 (1 / 2)) (1 / 2)| = 1 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ ↦ (forelMap shannonReg 8 (1 / 2))^[n] x)
        Filter.atTop (nhds (1 / 2)) :=
  let h := shannonReg_boundary_global_attraction
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
```

---

### 2. Game Symmetry Hypothesis in Corollary 6.5 (Section 6.2)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 729–741 (Corollary 6.5), compared with lines 167 and 603–607, `arXiv:2102.07974v2`.
* **Note**: Corollary 6.5 writes *"when applied to symmetric linear congestion games with only two strategies/paths"*. In algorithmic game theory, "symmetric congestion game" can refer to player symmetry (all players share the same strategy set, as in non-atomic routing) rather than link-cost symmetry ($b = 1/2$, $\alpha = \beta$). In the paper's link-symmetry notation (`FoReL_arxiv_submission.tex`, line 805), symmetric games correspond to $b = 1/2$; for every $R \in \mathbf{SSC}$ and every $a > 0$, the symmetric map $f_a = f_{a, 1/2}$ has no periodic points of minimal period $> 2$ and no Li–Yorke pairs (as Section 1, line 167 notes). Thus coexistence of an attracting Nash equilibrium with Li–Yorke chaos and all even periods occurs under player symmetry with **asymmetric** link costs ($b \in (0, 1) \setminus \{1/2\}$, such as Proposition 6.4's $b = 0.61$).
* **Amended statement in Lean**: `exists_forel_coexistence_positive_measure_chaos_even_periods` in [`Coexistence.lean`](Papers/arxiv_2102_07974/Coexistence.lean) states the result with $b \in (0, 1)$.
* **Lean counterexample**: `IsSSCRegularizer.minimalPeriod_dvd_two_of_symmForelMap` and `IsSSCRegularizer.not_isLiYorkeChaoticOn_symmForelMap` in [`LargeDemandAndSymmetric.lean`](Papers/arxiv_2102_07974/LargeDemandAndSymmetric.lean) prove that for every `R` with `IsSSCRegularizer R` and every `a > 0`, symmetric $b = 1/2$ cannot realize any minimal period $> 2$ or Li–Yorke chaos:

```lean
import Papers.arxiv_2102_07974.LargeDemandAndSymmetric

open Papers.arxiv_2102_07974

example {R : ℝ × ℝ → ℝ} (hR : IsSSCRegularizer R) {a : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, 0 < Function.minimalPeriod (symmForelMap R a) x →
      Function.minimalPeriod (symmForelMap R a) x ∣ 2) ∧
    ¬ Dynamics.IsLiYorkeChaoticOn (symmForelMap R a) (Set.Icc 0 1) :=
  ⟨fun _ hx ↦ hR.minimalPeriod_dvd_two_of_symmForelMap ha hx,
    hR.not_isLiYorkeChaoticOn_symmForelMap ha (Set.Icc 0 1)⟩
```

---

### 3. Regularizer Sign Convention in Captions of Figures 1–3 (Section 6.2)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 157 (Figure 1), 578 (Figure 2), and 617 (Figure 3), compared with lines 595 and 622 (Section 6.2), `arXiv:2102.07974v2`.
* **Note**: The captions of Figures 1–3 write the coexistence regularizer as
  $$r(x) = (1 - x)\log(1 - x) + x\log x - 0.4167\log(-x^2 + x + 0.11)$$
  (with $-\frac{5}{12}$ in place of $-0.4167$ in Figure 1). Differentiating that caption expression would produce a subtracted barrier term in $\Psi = -r'$ with $\Psi'''(x) < 0$ everywhere on $(0, 1)$, so by Theorem 6.2 every trajectory starting in $(0, 1)$ at $a = 3.25 < -2\Psi'(0.61)$ would converge globally to $b = 0.61$ without chaos. The $+0.4167\log(-x^2 + x + 0.11)$ sign is required to yield the $\Psi(x) = \log(1 - x) - \log x + 0.4167(\frac{1}{1.1 - x} - \frac{1}{x + 0.1})$ analyzed in Section 6.2 (lines 595 and 622).
* **Amended formalization in Lean**: `coexistenceReg` in [`Coexistence.lean`](Papers/arxiv_2102_07974/Coexistence.lean) uses the $+0.4167\log(-x^2 + x + 0.11)$ sign from Section 6.2 (`coexistence_attracting_nash_and_chaos`).
* **Lean counterexample**: `coexistenceRegCaptionSign_global_convergence` in [`Coexistence.lean`](Papers/arxiv_2102_07974/Coexistence.lean) verifies that the caption-sign regularizer `coexistenceRegCaptionSign` belongs to $\mathbf{SSC}$, has $\Psi''' < 0$ on $(0, 1)$, and globally attracts all of $(0, 1)$ to $b = 0.61$ at $a = 3.25$:

```lean
import Papers.arxiv_2102_07974.Coexistence

open Papers.arxiv_2102_07974

example :
    IsSSCRegularizer coexistenceRegCaptionSign ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv 3 (psiOf coexistenceRegCaptionSign) x < 0) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ ↦ (forelMap coexistenceRegCaptionSign (325 / 100) (61 / 100))^[n] x)
        Filter.atTop (nhds (61 / 100)) :=
  coexistenceRegCaptionSign_global_convergence
```

---

### 4. Countable Preimage Fibers and Attracting Period-Two Orbits in Theorem 7.3(2) (Section 7.2)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 810–813 (Theorem 7.3), `arXiv:2102.07974v2`.
* **Discrepancies**:
  1. **Uncountable preimage of $1/2$ under $\mathcal{C}^2$ regularity alone**: The proof of Theorem 7.3(2) takes $a_b = -2\Psi'(1/2)$ and asserts that for $a > a_b$, only countably many initial points in $(0, 1)$ have trajectories eventually reaching $1/2$. Because $\mathbf{SSC}$ assumes only $r \in \mathcal{C}^2((0, 1))$ rather than real-analyticity or isolated critical points of $\Psi(x) + a(x - 1/2)$, $\Psi$ can be affine of slope $-a$ on a non-degenerate subinterval away from $1/2$, sending an entire subinterval to $1/2$ in one step (for instance, at $a = 4 > -2\Psi'(1/2) = 3$).
  2. **Non-attracting period-two orbits even with finite fibers**: Theorem 7.3(2) states that all points outside the preimage of $1/2$ are attracted by periodic *attracting* orbits $\{\sigma_a, 1 - \sigma_a\}$. Even when $f_a$ has finite point fibers and $a > -2\Psi'(1/2)$, $2\Psi(x) + a(x - 1/2)$ can vanish at a point $\sigma \in (0, 1/2)$ where $-2\Psi'(\sigma) < a$, making $\{\sigma, 1 - \sigma\}$ a **repelling** period-$2$ orbit with $|(f_a^2)'(\sigma)| > 1$ whose own points never hit $1/2$ and do not converge to any attracting period-$2$ orbit.
  3. **Scope of the counterexamples**: Both `uncountableFiberReg` and `repellingPeriodTwoReg` have $\Psi$ convex near $0$ and finite point fibers for sufficiently large $a$, so they satisfy the existential statement $\exists a_b,\, \forall a > a_b$ of Theorem 7.3(2) and specifically refute the proof's threshold choice $a_b = -2\Psi'(1/2)$ (as well as the omission of countable-fiber/convexity hypotheses in general).
* **Amended statements in Lean**:
  - `IsSSCRegularizer.countable_eventually_half_of_countable_fibers` and `IsSSCRegularizer.countable_eventually_half_of_iteratedDeriv_three_psiOf_neg` in [`LargeDemandAndSymmetric.lean`](Papers/arxiv_2102_07974/LargeDemandAndSymmetric.lean) (instantiated unconditionally on Shannon, log-barrier, and HCT ($q \in (0, 1)$) regularizers in [`Counterexamples.lean`](Papers/arxiv_2102_07974/Counterexamples.lean));
  - `IsSSCRegularizer.exists_symm_period_two_limit_of_forall_iterate_ne_half` in [`LargeDemandAndSymmetric.lean`](Papers/arxiv_2102_07974/LargeDemandAndSymmetric.lean) proves convergence of every non-preimage trajectory to a symmetric period-$2$ orbit $\{\sigma, 1 - \sigma\}$;
  - `IsSSCRegularizer.exists_threshold_unique_symm_period_two_of_convexOn` in [`LargeDemandAndSymmetric.lean`](Papers/arxiv_2102_07974/LargeDemandAndSymmetric.lean) proves uniqueness and open-neighborhood attraction under the Section 7.2 convexity hypothesis on $(0, \delta)$.
* **Lean counterexamples**: [`Counterexamples.lean`](Papers/arxiv_2102_07974/Counterexamples.lean) constructs `uncountableFiberReg` (`errata_theorem_7_3_uncountable_preimage_half`: $a = 4 > -2\Psi'(1/2) = 3$, mapping $[1/4, 3/8]$ onto $\{1/2\}$) and `repellingPeriodTwoReg` (`errata_theorem_7_3_repelling_period_two`: polynomial perturbation of `logBarrierReg` in $\mathbf{SSC}$ whose interior point fibers are all finite, yet $a = 161/10 > 16 = -2\Psi'(1/2)$ has a repelling period-$2$ orbit $\{\sigma, 1 - \sigma\}$ with $\sigma \in (3/8, 19/50)$ and $|(f_a^2)'(\sigma)| > 1$):

```lean
import Papers.arxiv_2102_07974.Counterexamples

open Papers.arxiv_2102_07974

example :
    IsSSCRegularizer uncountableFiberReg ∧
    ¬ {x ∈ Set.Ioo (0 : ℝ) 1 |
        ∃ N : ℕ, (symmForelMap uncountableFiberReg 4)^[N] x = 1 / 2}.Countable :=
  let h := errata_theorem_7_3_uncountable_preimage_half
  ⟨h.1, h.2.2.2⟩

example :
    IsSSCRegularizer repellingPeriodTwoReg ∧
    (∀ y : ℝ, ((symmForelMap repellingPeriodTwoReg (161 / 10)) ⁻¹' {y} ∩
      Set.Ioo (0 : ℝ) 1).Finite) ∧
    ∃ σ ∈ Set.Ioo (3 / 8 : ℝ) (19 / 50),
      Function.minimalPeriod (symmForelMap repellingPeriodTwoReg (161 / 10)) σ = 2 ∧
      (∀ N : ℕ, (symmForelMap repellingPeriodTwoReg (161 / 10))^[N] σ ≠ 1 / 2) ∧
      1 < |deriv ((symmForelMap repellingPeriodTwoReg (161 / 10))^[2]) σ| := by
  obtain ⟨hR, hfin, _, σ, hσ_mem, _, _, hmp, hne, hrep⟩ := errata_theorem_7_3_repelling_period_two
  exact ⟨hR, hfin, σ, hσ_mem, hmp, hne, hrep⟩
```

---

### 5. Strict Symmetric Concavity and Boundary Slope in Example A.2 (Appendix A)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 1032–1048 (Example A.2), `arXiv:2102.07974v2`.
* **Discrepancies**: Example A.2 assumes only that $\eta \in \mathcal{C}^2((0, 1))$ is *concave* ($\eta'' \le 0$) and asserts (1) that $r(x) = -\eta(x) - \eta(1 - x)$ is strictly convex with finite limit $\lim_{x \to 1^-} \eta'(x)$, and (2) that $R = -H_\eta \in \mathbf{SSC}$ if and only if $\lim_{x \to 0^+} \eta'(x) = +\infty$. Both deductions can fail:
  1. If $\eta$ is merely concave with $\eta''(x) + \eta''(1 - x) = 0$ at some $x \in (0, 1)$ (e.g., linear $\eta \equiv 0$, or vanishing on $[1/2, 1)$), then $r''(x) = 0$ so $R \notin \mathbf{SSC}$.
  2. Even when $\eta''(x) < 0$ everywhere on $(0, 1)$, $\lim_{x \to 1^-} \eta'(x)$ may equal $-\infty$ (e.g., $\eta(x) = \sqrt{1 - x}$), in which case $\lim_{x \to 0^+} r'(x) = -\infty$ still holds and $R \in \mathbf{SSC}$ even though $\lim_{x \to 0^+} \eta'(x) = -1/2 \ne +\infty$.
* **Amended statements in Lean**: `isSSCRegularizer_arimotoReg_iff_of_concave` (unconditional equivalence for concave $\eta \in \mathcal{C}^2((0, 1))$) and `isSSCRegularizer_arimotoReg_iff` in [`EntropiesAndRegularity.lean`](Papers/arxiv_2102_07974/EntropiesAndRegularity.lean).
* **Lean counterexamples**: `arimoto_sqrt_one_sub_counterexample` ($\eta(x) = \sqrt{1 - x}$) and `arimoto_zero_counterexample` ($\eta(x) = 0$) in [`EntropiesAndRegularity.lean`](Papers/arxiv_2102_07974/EntropiesAndRegularity.lean):

```lean
import Papers.arxiv_2102_07974.EntropiesAndRegularity

open Papers.arxiv_2102_07974

example :
    IsSSCRegularizer (arimotoReg (fun x : ℝ ↦ Real.sqrt (1 - x))) ∧
    ¬ Filter.Tendsto (deriv (fun x : ℝ ↦ Real.sqrt (1 - x)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  let h := arimoto_sqrt_one_sub_counterexample
  ⟨h.2.2.1, h.2.2.2.2.1⟩

example :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) x ≤ 0) ∧
    ¬ IsSSCRegularizer (arimotoReg (fun _ : ℝ ↦ (0 : ℝ))) :=
  let h := arimoto_zero_counterexample
  ⟨h.2.1, h.2.2.2⟩
```

---

### 6. Homeomorphism Threshold for the Log-Barrier Map (Appendix B)

* **Source location**: `FoReL_arxiv_submission.tex`, lines 1111–1113 (Appendix B), `arXiv:2102.07974v2`.
* **Note**: Appendix B states *"by Lemma 3.2(ii), if $a \le -\Psi'(b)$ then $f_{a,b}$ is a homeomorphism"*. Lemma 3.2(ii) (line 340) is the reflection conjugacy $\varphi \circ f_{a,b} = f_{a, 1 - b} \circ \varphi$, rather than a monotonicity criterion. Moreover, for the log-barrier regularizer, $\Psi'(x) = -\frac{1}{x^2} - \frac{1}{(1 - x)^2}$ attains its maximum $\Psi'(1/2) = -8$ at $1/2$. Whenever $a > 8$, $\Psi'(x) + a$ vanishes at two critical points in $(0, 1)$, so for $b \neq 1/2$ and any $a \in (8, -\Psi'(b)]$, $f_{a,b}$ is already non-monotone and fails to be injective (hence is not a homeomorphism).
* **Amended statement in Lean**: `schwarzian_forelMap_logBarrierReg_neg_of_eight_lt` and `hasNegSchwarzianOn_forelMap_logBarrierReg` in [`SchwarzianRegularity.lean`](Papers/arxiv_2102_07974/SchwarzianRegularity.lean) separate the global folding threshold $a > 8$ from $a > -\Psi'(b) \ge 8$.
* **Lean counterexample**: `not_injective_forelMap_logBarrierReg_ten_tenth` in [`SchwarzianRegularity.lean`](Papers/arxiv_2102_07974/SchwarzianRegularity.lean) proves for $b = 1/10$ and $a = 10$ that $8 < 10 < -\Psi'(1/10) = 9000/81$, $f_{10, 1/10}$ has an interior critical point in $(0, 1)$, and $\neg \mathrm{Function.Injective}(f_{10, 1/10})$:

```lean
import Papers.arxiv_2102_07974.SchwarzianRegularity

open Papers.arxiv_2102_07974

example :
    (8 : ℝ) < 10 ∧
    (10 : ℝ) < -deriv (psiOf logBarrierReg) (1 / 10) ∧
    ¬ Function.Injective (forelMap logBarrierReg 10 (1 / 10)) :=
  let h := not_injective_forelMap_logBarrierReg_ten_tenth
  ⟨h.1, h.2.1, h.2.2.2.2⟩
```

## Source & Attribution

- **Title**: *Follow-the-Regularized-Leader Routes to Chaos in Routing Games*
- **Author(s)**: Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras
- **Copyright**: Copyright © 2021 Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07974 (`arXiv:2102.07974v2`); Proceedings of the 38th International Conference on Machine Learning, PMLR 139:925-935, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalizable definitions, propositions, lemmas, theorems, and corollaries of `arXiv:2102.07974v2` (Sections 2–7, Table 1, and Appendices A–B; Section 8 consists of experimental bifurcation plots without theorems) are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Six compiled-source mathematical discrepancies in `arXiv:2102.07974v2` are analyzed with sharp amended hypotheses and verified counterexamples in `## Formalization Notes`:
1. Boundary inclusion `a = -2 * Ψ'(b)` for global convergence in Corollary 6.3 (`a ∈ (0, -2 * Ψ'(b)]`, witnessed by `shannonReg_boundary_global_attraction`).
2. Asymmetry (`b ∈ (0, 1) \ {1/2}`) in Corollary 6.5 (symmetric games `b = 1/2` permit no minimal periods `> 2` and no Li–Yorke chaos).
3. Sign convention of the barrier perturbation in Figure 1–3 captions vs. Section 6.2 (`coexistenceRegCaptionSign_global_convergence`).
4. Countable-fiber and attracting-orbit hypotheses in Theorem 7.3(2) (`errata_theorem_7_3_uncountable_preimage_half` and `errata_theorem_7_3_repelling_period_two`).
5. Strict symmetric concavity and boundary slope condition in Example A.2 (`isSSCRegularizer_arimotoReg_iff_of_concave`, `arimoto_sqrt_one_sub_counterexample`, `arimoto_zero_counterexample`).
6. Folding and non-injectivity in the intermediate range `8 < a < -Ψ'(b)` for log-barrier dynamics in Appendix B (`not_injective_forelMap_logBarrierReg_ten_tenth`).

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2102_07974`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2102_07974.lean` | Re-exports all nine modules below |
| Sec. 2 (Model, Nash optimality, Rosenthal potential, $\mathbf{SSC}$) | `Papers/arxiv_2102_07974/ModelAndDynamics.lean` | `cost1`, `cost2`, `stageCost`, `stageCost_sub_nash`, `stageCost_nash_lt_of_ne`, `potentialFunction`, `auxReg`, `IsSSCRegularizer`, `strictConvexOn_auxReg` |
| Sec. 3, Sec. 4 Eq. (9), Sec. 6.1 Eqs. (11)–(12) | `Papers/arxiv_2102_07974/ModelAndDynamics.lean` | `forelObjective`, `psiOf`, `psiInv`, `IsSSCRegularizer.psiHomeomorph`, `forelMap`, `flipMap`, `flipMap_comp_forelMap`, `exists_absorbing_invariant_Icc`, `iterate_forelMap_eq`, `deriv_forelMap` |
| Sec. 4 (Cesàro averages), Sec. 5 (Li–Yorke), Sec. 6.1 (Lemma 6.1, Block–Coppel, LMPY) | `Papers/arxiv_2102_07974/IntervalAnalysis.lean` | `cesaroAverage`, `IsCesaroAttracting`, `isLiYorkeChaoticOn_real_iff`, `lt_deriv_midpoint_of_iteratedDeriv_three_neg`, `tendsto_fixedPt_of_fixedPoints_sq_eq`, `tendsto_repelling_fixedPt_iff_of_one_lt_deriv`, `chaos_of_iterate_three_lt`, `chaos_and_even_periods_of_sq_iterate_three_lt` |
| Sec. 5 (Theorem 5.2, Misiurewicz–Szlenk) | `Papers/arxiv_2102_07974/MisiurewiczSzlenk.lean` | `misiurewicz_szlenk_lapGrowthRate`, `misiurewicz_szlenk_topologicalEntropy`, `misiurewicz_szlenk_theorem` |
| Sec. 4 (Theorem 4.2, Corollaries 4.3–4.4), Sec. 6.1 (Theorem 6.2, Corollary 6.3) | `Papers/arxiv_2102_07974/CesaroAndStability.lean` | `tendsto_cesaroAverage_forelMap`, `isCesaroAttracting_forelMap`, `cesaroAverage_eq_of_isPeriodicPt_forelMap`, `integral_id_eq_of_measurePreserving_forelMap`, `tendsto_iterate_forelMap_of_iteratedDeriv_three_psiOf_neg`, `tendsto_all_Ioo_iff_mem_Ioc`, `hyperbolic_and_global_attracting_fixedPt_iff`, `shannonReg_boundary_global_attraction` |
| Sec. 6.2 (Proposition 6.4, Corollary 6.5, Figure 1–3 sign note) | `Papers/arxiv_2102_07974/Coexistence.lean` | `coexistenceReg`, `isSSCRegularizer_coexistenceReg`, `coexistence_attracting_nash_and_chaos`, `exists_forel_coexistence_positive_measure_chaos_even_periods`, `coexistenceRegCaptionSign_global_convergence` |
| Sec. 7.1 (Theorem 7.1, Corollary 7.2), Sec. 7.2 (Theorem 7.3) | `Papers/arxiv_2102_07974/LargeDemandAndSymmetric.lean` | `exists_threshold_iterate_three_lt_of_lt_half`, `exists_threshold_minimalPeriod_three`, `exists_threshold_chaos`, `symmForelMap`, `symmAuxMap`, `minimalPeriod_dvd_two_of_symmForelMap`, `not_isLiYorkeChaoticOn_symmForelMap`, `exists_small_a_tendsto_symmForelMap_half`, `countable_eventually_half_of_countable_fibers`, `countable_eventually_half_of_iteratedDeriv_three_psiOf_neg`, `exists_threshold_unique_symm_period_two_of_convexOn` |
| Table 1, App. A (Examples A.1–A.4) | `Papers/arxiv_2102_07974/EntropiesAndRegularity.lean` | `shannonReg`, `arimotoReg`, `isSSCRegularizer_arimotoReg_iff_of_concave`, `arimoto_sqrt_one_sub_counterexample`, `arimoto_zero_counterexample`, `logBarrierReg`, `isSSCRegularizer_logBarrierReg`, `hctReg`, `isSSCRegularizer_hctReg`, `euclideanReg`, `not_isSSCRegularizer_euclideanReg`, `renyiReg`, `isSSCRegularizer_renyiReg` |
| App. B (Schwarzian derivative & critical-point obstruction) | `Papers/arxiv_2102_07974/SchwarzianRegularity.lean` | `IsSSCRegularizer.schwarzian_forelMap_relation`, `schwarzian_psiOf_logBarrierReg`, `hasNegSchwarzianOn_forelMap_logBarrierReg`, `exists_critical_pt_of_periodic_attracting_logBarrierReg`, `not_injective_forelMap_logBarrierReg_ten_tenth` |
| Sec. 7.2 Concrete Witnesses & Counterexamples | `Papers/arxiv_2102_07974/Counterexamples.lean` | `countable_eventually_half_shannonReg`, `countable_eventually_half_logBarrierReg`, `countable_eventually_half_hctReg`, `uncountableFiberReg`, `errata_theorem_7_3_uncountable_preimage_half`, `repellingPeriodTwoReg`, `errata_theorem_7_3_repelling_period_two` |
| Formalization notes & counterexamples | `## Formalization Notes` | Compiled-source discrepancies in `arXiv:2102.07974v2` and Lean counterexamples |
