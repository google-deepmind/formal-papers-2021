# Tail Estimations for Functions Belonging to Grand Lebesgue Spaces on Infinite-Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of M. R. Formica, E. Ostrovsky, and L. Sirota, *Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with infinite measure*, `arXiv:2110.02761` (2021).

## Scope

Every formalizable definition, example, remark, proposition, and theorem in `main.tex` (`arXiv:2110.02761`) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 5 (`Concluding remarks.`) notes an open question on multidimensional vector-valued extensions rather than a theorem.

## Module Map

- `Papers/arxiv-2110.02761/Defs.lean`: standing infinite-measure hypothesis (`InfiniteMeasureSpace`), the spaces $G\psi_0 = G\psi[1, \infty)$ (`glsSpaceZero`) and $G\Psi = \bigcup_{1 \le a < b < \infty} G\psi(a, b)$ (`glsUnion`), Remark 1.1 (`remark_1_1_tail_tendsto_top`), and Remark 1.3 (`remark_1_3_mgf_at_zero_eq_top`).
- `Papers/arxiv-2110.02761/Examples.lean`: Example 1.0 subgaussian moment/tail equivalence (`SubgaussianMomentBound`, `SubgaussianTailBound`, `example_1_0_tail_of_moment`, `example_1_0_moment_of_tail`, `example_1_0_subgaussian_equiv`), Example 1.1 natural generating functions (`naturalGenerating`, `example_1_1_natural_generating`), Sub-example 1.2 Weibull decay norms (`weibullDecay`, `sub_example_1_2_rpow_norm`, `sub_example_1_2_exp_one`, `sub_example_1_2_anti_subgaussian`), and Remark 1.2 asymptotic behavior (`remark_1_2_weibull_limits`).
- `Papers/arxiv-2110.02761/UpperEstimate.lean`: auxiliary log-generating function $\nu[\psi](p) = p \ln \psi(p)$ (`nuPsi`), `EReal`-valued regional Young–Fenchel transform $\nu^*$ (`regionalLegendre`), Theorem 2.1 (`tailMeasure_le_exp_neg_regionalLegendre`, `theorem_2_1_tail_upper_estimate`, `theorem_2_1_tail_upper_estimate_real`), Example 2.1 (`tailMeasure_exp_neg_rpow_Ioi_zero_of_one_le`, `tailMeasure_exp_neg_rpow_Ioi_zero_of_lt_one`), and joint non-vacuity (`upperEstimate_nonvacuity`).
- `Papers/arxiv-2110.02761/LowerEstimate.lean`: layer-cake moment identities (`moment_eq_lintegral_tail`, `lpNorm_rpow_eq_integral_tail`), natural generating function $\psi[f]$ (`genFromTail`, `naturalGenFromTail`, `proposition_3_1_natural_generating`), bilateral Grand Lebesgue seminorm estimates (`glsNorm_bilateral_of_tail_scaling`, `glsENorm_bilateral_of_tail_equiv`, `glsENorm_bilateral_of_tail_scaling_genFromTail`), and Example 3.1 on $(-1, 0) \oplus (0, \infty)$ (`example31Measure`, `example31Func`, `example_3_1_g_rpow_norm`, `example_3_1_h_rpow_norm`, `example_3_1_f_rpow_norm`, `example_3_1_tail_exact`, `example_3_1_norm_asymptotics`, `example_3_1_tail_asymptotics`).
- `Papers/arxiv-2110.02761/OrliczCharacterization.lean`: exponential tail representation (`tailExpWeight`), Chebyshev–Markov Orlicz bounds (`chebyshev_markov_tail_orlicz`, `chebyshev_markov_tail_orlicz_upper`), Young–Orlicz generator $N[T]$ (`orliczOfTail`, `isYoungOrlicz_orliczOfTail`), Stieltjes integrability condition (`TailOrliczCondition`), Theorem 4.1 (`theorem_4_1_orlicz_membership_of_bound`, `theorem_4_1_orlicz_membership`), Example 4.1 (`expTail`, `example_4_1_expTail_condition`, `example_4_1_infiniteMeasure_witness`), and Example 4.2 (`logTail`, `example_4_2_logTail_fails`).
- `Papers/arxiv-2110.02761/Errata.lean`: formal counterexamples for three minor discrepancies in `arXiv:2110.02761` (see `## Formalization Notes`).

Reusable library foundations are placed in `PaperLib/MeasureTheory/Function/GrandLebesgueSpace.lean` and `PaperLib/MeasureTheory/Function/StieltjesTailComparison.lean`.

## Formalization Notes

The following minor discrepancies were noted while formalizing `main.tex` (`arXiv:2110.02761`, M. R. Formica, E. Ostrovsky, and L. Sirota, *Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with infinite measure*):

1. **Missing exponential prefactor in Example 1.0 (Eq. (4), Section 1, line 195).**
   - *Compiled statement*: For $h(x) = h_0(x)\,\mathbf{1}_{[0,1]}(x)$ on $\mathbb{R}_+$, the moment growth condition $\exists m \in (0,\infty),\ \forall p \in [1,\infty),\ \|h\|_p \le C_1 p^{1/m}$ ($C_1 \in (0,\infty)$) is stated to be equivalent to $\exists c(m) \in (0,\infty] \Rightarrow T[h](t) \le \exp(-c(m) t^m)$ for all $t \ge 0$ (with unit prefactor $1$).
   - *Discrepancy*: Without a multiplicative prefactor $C > 1$, the implication fails for small $t > 0$ whenever $T[h](0^+) = 1$. For $h_0(x) = 1$, i.e., $h(x) = \mathbf{1}_{[0,1]}(x)$, we have $\|h\|_p = 1 \le 1 \cdot p^{1/m}$ for all $p \ge 1$ and $m > 0$, yet $T[h](1/2) = 1 > \exp(-c\,(1/2)^m)$ for every $c \in (0, \infty]$.
   - *Counterexample & repair*: Formalized in `Papers.arxiv_2110_02761.erratum_1_0_no_prefactor_counterexample` (`Papers/arxiv-2110.02761/Errata.lean`); the sharp equivalence with prefactor $e^{1/m}$ (and general prefactor $C > 0$) is proved in `Papers.arxiv_2110_02761.example_1_0_tail_of_moment` and `Papers.arxiv_2110_02761.example_1_0_subgaussian_equiv` (`Papers/arxiv-2110.02761/Examples.lean`).

2. **Inverted small-$t$ tail asymptotic in Example 3.1 (Section 3, line 441).**
   - *Compiled statement*: On the disjoint-sum infinite measure space $Z = (-1, 0) \sqcup (0, \infty)$ with $f(x, y) = |\ln |x||\,\mathbf{1}_{(-1,0)}(x) + e^{-y}\,\mathbf{1}_{(0,\infty)}(y)$, line 441 writes $T[f](t) \asymp \frac{1}{|\ln t|}$ for $t \in (0, 1)$.
   - *Discrepancy*: For $t \in (0, 1)$, the exact tail is $T[f](t) = T[g](t) + T[h](t) = e^{-t} + |\ln t|$, which diverges as $T[f](t) \sim |\ln t| \to \infty$ as $t \to 0^+$ (consistent with Remark 1.1), whereas $1 / |\ln t| \to 0$.
   - *Counterexample & repair*: Formalized in `Papers.arxiv_2110_02761.erratum_3_1_reciprocal_log_tail_false` (`Papers/arxiv-2110.02761/Errata.lean`); the exact formula $T[f](t) = e^{-t} + |\ln t|\,\mathbf{1}_{(0,1)}(t)$ and true asymptotic $T[f](t) \sim |\ln t|$ as $t \to 0^+$ are proved in `Papers.arxiv_2110_02761.example_3_1_tail_exact` and `Papers.arxiv_2110_02761.example_3_1_tail_asymptotics` (`Papers/arxiv-2110.02761/LowerEstimate.lean`).

3. **Sign typo in threshold domain of Eq. (13) (Section 4, line 486).**
   - *Compiled statement*: Following Eq. (12) ($T[f](t) \le I / G(t)$ for $t > 0$, where $I = \int_X G(|f(x)|)\,\mu(dx) < \infty$), Eq. (13) writes $G(t) \le I / T[f](t)$ for $t < 0$.
   - *Discrepancy*: For $t < 0$, the strict superlevel set $\{x \in X : |f(x)| > t\}$ is all of $X$, so on an infinite-measure space ($\mu(X) = \infty$) we have $T[f](t) = \infty$ and $I / T[f](t) = 0$, violating $G(t) \le I / T[f](t)$ whenever $G(t) > 0$ (e.g., $G(t) = t^2$ at $t = -1$).
   - *Counterexample & repair*: Formalized in `Papers.arxiv_2110_02761.erratum_4_1_negative_threshold_false` (`Papers/arxiv-2110.02761/Errata.lean`); the positive-threshold inequality $G(t) \le I / T[f](t)$ for $t > 0$ with $T[f](t) > 0$ is proved in `Papers.arxiv_2110_02761.chebyshev_markov_tail_orlicz_upper` (`Papers/arxiv-2110.02761/OrliczCharacterization.lean`).

## Source & Attribution

- **Title**: *Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with infinite measure*
- **Author(s)**: M. R. Formica, E. Ostrovsky, L. Sirota
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.02761 (`arXiv:2110.02761v1`); arXiv math.FA
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
