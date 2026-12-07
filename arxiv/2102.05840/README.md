# Sequential Convergence on the Space of Borel Measures (`arXiv:2102.05840v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liangang Ma, *Sequential convergence on the space of Borel measures*
(`arXiv:2102.05840v2`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two source claims over Zariski spaces (`Proposition 4.8` and
`Proposition 5.8`) are irreparably false and are formally disproved under all standing hypotheses
(see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Sequential convergence on the space of Borel measures*
- **Author(s)**: Liangang Ma
- **Copyright**: Copyright © 2021 Liangang Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.05840 (`arXiv:2102.05840v2`, submitted 2021-02-10, updated 2021-04-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Overview

This formalization covers all definitions, equivalences, propositions, lemmas, corollaries,
counterexamples, and disproofs in `main.tex` (`arXiv:2102.05840v2`),
stated on Mathlib's `MeasureTheory.Measure` and `PaperLib`'s Zariski algebraic set and
Noetherian Borel measure carriers under standard Lean axioms:

- **Convergence modes & hierarchy**: Vague convergence on $C_c(X)$ (`TendstoVague`), vague
  convergence on $C_0(X)$ (`TendstoVagueZeroAtInfty`), weak convergence on $C_b(X)$
  (`TendstoWeak`), setwise convergence on $M_b(X)$ (`TendstoSetwise`), total variation convergence
  (`TendstoTV`), general $F$- and $S$-convergence (`TendstoFuncFamily`, `TendstoSetFamily`), and
  the implication chain `TendstoTV → TendstoSetwise → TendstoWeak → TendstoVague`.
- **Vague convergence characterizations**: Ten-way equivalence (`tendstoVague_tfae`, Theorem 2.3)
  on separable complete Heine–Borel (`ProperSpace`) metric spaces, metric-space equivalences
  without `ProperSpace` (`tendstoVague_metric_tfae_without_proper`,
  `tendstoVague_of_closed_limsup_and_open_liminf`, Remark 2.5), Kallenberg's continuity-set lemma
  (`tendsto_of_null_frontier_iff_liminf_interior_le_limsup_closure`, Lemma 3.5), Portmanteau
  cutoff bounds (`tendstoVague_imp_measure_bounds`, `holder_integral_tendsto_imp_measure_bounds`,
  `tendstoVague_closed_limsup_iff_open_liminf_of_isBounded`,
  `remark34_without_mass_convergence_counterexample`), equivalence of $C_c$ and $C_0$ vague
  convergence on locally compact Hausdorff spaces under uniform mass bounds
  (`tendstoVague_iff_tendstoVagueZeroAtInfty`, Proposition 3.2), and the discrete $\mathbb{N}$
  counterexample (`tendstoVague_tailCountMeasure`, `not_tendstoVagueZeroAtInfty_tailCountMeasure`,
  Example 3.1).
- **Setwise convergence & unbounded integrands**: Feinberg–Kasyanov–Zgurovsky open/closed
  characterization on metric spaces (`tendstoSetwise_tfae`, Theorem 2.8), counterexamples on
  $[1, \infty)$ for bounded-set convergence (`example4_1_bounded_sets_not_setwise`, Example 4.1)
  and oscillating unbounded integrals (`example4_2_unbounded_integral_diverges`,
  `example4_2_limit_integral`, `example4_2_tendstoTV`, Example 4.2), and divergence of infinite
  nonnegative integrals under setwise convergence (`tendsto_lintegral_eq_top_of_tendstoSetwise`,
  Proposition 4.4).
- **Total variation convergence**: Integral-supremum and Hahn-decomposition identities
  (`tvIntegralSup_one_eq_tvDist`, `tvIntegralSup_one_eq_tvDist_of_univ_eq`), closed/open/compact
  set and bounded-support continuous approximations, seven-way equivalence (`tendstoTV_tfae`,
  Theorem 2.12), and $\sigma$-compact / Hölder corollaries (`tendstoTV_tfae_of_sigmaCompactSpace`,
  `tendstoTV_iff_tendsto_sSup_holderWith`, `tendstoTV_iff_forall_tendsto_sSup_holderWith`).
- **Non-metrizable spaces, Zariski spaces & TV attainability**: Non-metrizability obstructions
  (`Corollary 4.6`), repaired non-metrizable setwise counterexamples
  (`exists_not_tendstoSetwise_of_point_outside_proper_closed`,
  `exists_not_tendstoSetwise_of_excluded_closed_subsets`, Theorem 2.10) with a witness on
  `Option ℕ` (`exists_optionNat_excluded_closed_witness`), repaired Corollary 4.7 over uncountable
  fields (`zariski_affine_not_tendstoSetwise_of_uncountable`,
  `zariski_projective_not_tendstoSetwise_of_uncountable`), disproofs of Propositions 4.8 and 5.8,
  non-attainability of total variation distance on $(0, 1)$ (`Example 6.1`), unbounded metric space
  attainability on $\mathbb{R}$ (`eq21_attained_isOpen`, `eq21_attained_isClosed`,
  `eq21_not_attained_isBounded`, `eq21_not_attained_continuous`), and formal counterexamples for
  unguarded source statements documented under [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2102.05840.lean`](Papers/arxiv_2102_05840/) | Root export module | Re-exports all eight submodules |
| [`Defs.lean`](Papers/arxiv_2102_05840/Defs.lean) | Section 2 (Definitions 2.1, 2.6, 2.7, 2.11, Remark 2.2), Section 4, Section 6 | `VanishesAtInfty`, `MemCompactSupportCont`, `MemBoundedCont`, `MemBoundedMeasurable`, `MemMeasurableIcc`, `HasExtendedIntegral`, `extendedIntegral`, `TendstoVague`, `TendstoVagueZeroAtInfty`, `TendstoWeak`, `TendstoSetwise`, `etvIntegralSup`, `tvIntegralSup`, `TendstoTV`, `TendstoFuncFamily`, `TendstoSetFamily` |
| [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean) | Section 3 (Example 3.1, Proposition 3.2, Lemmas 3.3, 3.5, 3.6, Remark 3.4), Theorem 2.3, Remark 2.5 | `tailCountMeasure`, `tendstoVague_tailCountMeasure`, `not_tendstoVagueZeroAtInfty_tailCountMeasure`, `tendstoVague_iff_tendstoVagueZeroAtInfty`, `holder_integral_tendsto_imp_measure_bounds`, `tendstoVague_imp_measure_bounds`, `tendstoVague_closed_limsup_iff_open_liminf_of_isBounded`, `remark34_without_mass_convergence_counterexample`, `tendsto_of_null_frontier_iff_liminf_interior_le_limsup_closure`, `tendstoVague_tfae`, `tendstoVague_metric_tfae_without_proper`, `tendstoVague_of_closed_limsup_and_open_liminf` |
| [`Setwise.lean`](Papers/arxiv_2102_05840/Setwise.lean) | Theorem 2.8, Section 4 (Examples 4.1, 4.2, Proposition 4.4) | `tendstoSetwise_tfae`, `tendstoSetwise_iff_forall_isOpen`, `tendstoSetwise_iff_forall_isClosed`, `example4_1_bounded_sets_not_setwise`, `example4_2_unbounded_integral_diverges`, `example4_2_limit_integral`, `example4_2_tendstoTV`, `tendsto_lintegral_eq_top_of_tendstoSetwise`, `tendsto_extendedIntegral_eq_top_of_tendstoSetwise` |
| [`TotalVariation.lean`](Papers/arxiv_2102_05840/TotalVariation.lean) | Equation (2.2), Theorem 2.12, Section 5 (Lemmas 5.1, 5.3, 5.4, Remark 5.2, Corollaries 5.6–5.7) | `tvIntegralSup_one_eq_tvDist`, `tvIntegralSup_one_eq_tvDist_of_univ_eq`, `TendstoTV.tendstoSetwise`, `TendstoTV.tendstoWeak`, `TendstoTV.tendstoVague`, `sSup_measurableSet_eq_sSup_isClosed_isBounded`, `sSup_measurableSet_eq_sSup_isOpen_isBounded`, `sSup_isCompact_eq_sSup_measurableSet`, `sSup_isCompact_eq_sSup_isClosed`, `tvIntegralSup_eq_mul_tvIntegralSup_one`, `tvIntegralSup_eq_sSup_continuous_isBounded_tsupport`, `tendstoTV_tfae`, `tendstoTV_tfae_of_sigmaCompactSpace`, `tendstoTV_iff_tendsto_sSup_holderWith`, `tendstoTV_iff_forall_tendsto_sSup_holderWith` |
| [`UnboundedAttainability.lean`](Papers/arxiv_2102_05840/UnboundedAttainability.lean) | Section 6 (Equation (6.1), `main.tex:1171-1179`) | `eq21PosSet`, `eq21NegSet`, `eq21Mu`, `eq21Nu`, `eq21_tvDist`, `eq21_tvIntegralSup_one`, `eq21_attained_isOpen`, `eq21_attained_isClosed`, `eq21_not_attained_isBounded`, `eq21_not_attained_continuous` |
| [`NonMetrizable.lean`](Papers/arxiv_2102_05840/NonMetrizable.lean) | Theorem 2.10, Corollary 4.6 | `not_metrizable_of_infinite_disjoint_closed`, `not_metrizable_of_infinite_disjoint_open`, `not_metrizable_of_infinite_disjoint_closed_subsets`, `false_of_infinite_disjoint_open_subsets`, `exists_not_tendstoSetwise_of_infinite_disjoint_open`, `exists_not_tendstoSetwise_of_point_outside_proper_closed`, `exists_not_tendstoSetwise_of_excluded_closed_subsets`, `exists_optionNat_excluded_closed_witness` |
| [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean) | Section 6 (Example 6.1), source counterexamples | `example61_tvDist`, `example61_not_attained_isOpen`, `example61_not_attained_isClosed`, `example61_not_attained_continuous`, `erratum_prop32_unbounded_vague_counterexample`, `erratum_lem36_non_proper_hilbert_counterexample`, `erratum_rem25_non_proper_vague_counterexample`, `erratum_thm28_cofinite_nat_counterexample`, `erratum_thm28_cofinite_nat_proper_closed_finite`, `erratum_zariski_countable_algClosed_counterexample`, `erratum_thm210_unbounded_uniformlyContinuous_counterexample` |
| [`ZariskiMeasures.lean`](Papers/arxiv_2102_05840/ZariskiMeasures.lean) | Corollary 4.7, Proposition 4.8, Proposition 5.8 (`main.tex:1113-1123`) | `projectiveZariskiTopology`, `isClosed_projectiveZeroLocus`, `t1Space_projectiveZariskiTopology`, `preirreducibleSpace_zariskiTopology`, `preirreducibleSpace_projectiveZariskiTopology`, `noetherianSpace_zariskiTopology`, `noetherianSpace_projectiveZariskiTopology`, `zariski_affine_not_tendstoSetwise_of_uncountable`, `zariski_projective_not_tendstoSetwise_of_uncountable`, `zariski_affine_complex_witness`, `zariski_projective_complex_witness`, `erratum_zariski_projective_countable_algClosed_counterexample`, `prop48_zariski_affine_tendstoWeak_always`, `prop48_zariski_projective_tendstoWeak_always`, `prop48_hypotheses_nonempty`, `prop58_zariski_affine_tendstoTV_of_uniform_closed`, `prop58_zariski_projective_tendstoTV_of_uniform_closed` |

## Formalization Notes

The following formalization notes document claims in the compiled source
`main.tex` (`arXiv:2102.05840v2`) that require sharpened hypotheses
(with verified counterexamples to the unguarded source statements) or are disproved under all
standing hypotheses, together with minor arithmetic/notation adjustments verified under standard
Lean axioms:

1. **Proposition 3.2 (`main.tex:379-389`, `arXiv:2102.05840v2`) — Uniform mass bound required**:
   Without a uniform total-mass bound $\sup_n \nu_n(X) < \infty$, vague convergence on $C_c(X)$ does
   not imply convergence on $C_0(X)$ (the bound at `main.tex:406` requires $\sup_n \nu_n(X) < \infty$).
   - **Counterexample**: `Papers.arxiv_2102_05840.erratum_prop32_unbounded_vague_counterexample`
     in [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean) on discrete $\mathbb{N}$ with
     $\nu_n = n \delta_n$ and $g(m) = (m + 1)^{-1} \in C_0(\mathbb{N})$, where
     $\int_{\mathbb{N}} g\,d\nu_n \to 1 \neq 0$.
   - **Sharpened theorem**: `Papers.arxiv_2102_05840.tendstoVague_iff_tendstoVagueZeroAtInfty`
     in [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean) proves the equivalence on any locally compact Hausdorff space
     under $\exists C : \mathbb{R}_{\ge 0},\ \forall n,\ \nu_n(X) \le C$.

2. **Remark 2.5 (`main.tex:226-228`) and Lemma 3.6 (`main.tex:511-525`, `arXiv:2102.05840v2`) — Heine–Borel (`ProperSpace`) hypothesis**:
   In a general metric space without the Heine–Borel property (`ProperSpace X`), closed bounded sets
   need not be compact, so `(I) → (III)` and `(I) → (IV)` in Theorem 2.3 fail (while
   `(III) ↔ (IV) → (I)` holds on every metric space).
   - **Counterexamples**: `Papers.arxiv_2102_05840.erratum_lem36_non_proper_hilbert_counterexample`
     and `Papers.arxiv_2102_05840.erratum_rem25_non_proper_vague_counterexample` in
     [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean) on $\ell^2(\mathbb{N})$ with
     $\nu_n = \delta_{e_n}$ and closed bounded $A = \{e_n : n \in \mathbb{N}\}$.
   - **Sharpened theorems**: `Papers.arxiv_2102_05840.tendstoVague_metric_tfae_without_proper`,
     `Papers.arxiv_2102_05840.tendstoVague_of_closed_limsup_and_open_liminf`,
     `Papers.arxiv_2102_05840.tendstoVague_imp_measure_bounds` (with `[ProperSpace X]`), and
     `Papers.arxiv_2102_05840.holder_integral_tendsto_imp_measure_bounds` in
     [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean).

3. **Remark 3.4 (`main.tex:463-465`, applied `main.tex:615`, `arXiv:2102.05840v2`) — Total-mass convergence required**:
   On a bounded Heine–Borel space $X$, complementation between closed bounded `limsup` and open
   bounded `liminf` requires total-mass convergence $\nu_n(X) \to \mu(X)$ (without it, both
   implications fail even on compact $[0, 1]$, via $\nu_n = 2\delta_0$ and $\nu_n = 0$ against
   $\mu = \delta_0$).
   - **Counterexample**: `Papers.arxiv_2102_05840.remark34_without_mass_convergence_counterexample`
     in [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean).
   - **Sharpened theorem**: `Papers.arxiv_2102_05840.tendstoVague_closed_limsup_iff_open_liminf_of_isBounded`
     in [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean) proves the equivalence on any bounded metric space under
     $\nu_n(X) \to \mu(X)$.

4. **Theorem 2.10 (`main.tex:280-286`, `arXiv:2102.05840v2`) — Point-exclusion hypothesis and empty open-set domain**:
   For closed sets, the proof at `main.tex:753` relies on a point $a_*$ lying outside every proper
   closed subset; without that hypothesis the conclusion fails on $\mathbb{N}$ with the cofinite
   topology. For open sets, the parenthetical hypothesis is impossible whenever infinitely many
   pairwise disjoint nonempty open sets exist (the union $\bigcup_{i \ge 1} U_i$ is open and proper).
   - **Counterexamples & impossibility** (note: the identifiers `erratum_thm28_*` target Theorem 2.10):
     `Papers.arxiv_2102_05840.erratum_thm28_cofinite_nat_counterexample` and
     `Papers.arxiv_2102_05840.erratum_thm28_cofinite_nat_proper_closed_finite` in
     [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean);
     `Papers.arxiv_2102_05840.false_of_infinite_disjoint_open_subsets` and
     `Papers.arxiv_2102_05840.exists_not_tendstoSetwise_of_infinite_disjoint_open` in
     [`NonMetrizable.lean`](Papers/arxiv_2102_05840/NonMetrizable.lean).
   - **Sharpened theorems & witness**:
     `Papers.arxiv_2102_05840.exists_not_tendstoSetwise_of_point_outside_proper_closed`,
     `Papers.arxiv_2102_05840.exists_not_tendstoSetwise_of_excluded_closed_subsets`, and
     `Papers.arxiv_2102_05840.exists_optionNat_excluded_closed_witness` in
     [`NonMetrizable.lean`](Papers/arxiv_2102_05840/NonMetrizable.lean).

5. **Corollary 4.7 (`main.tex:780-790`, `arXiv:2102.05840v2`) — Uncountable base field required**:
   When the algebraically closed field $K$ is countable (e.g. $K = \overline{\mathbb{F}_2}$),
   $\mathbb{A}_K^n$ and $\mathbb{P}_K^n$ are countable $T_1$ spaces, so convergence on all Zariski
   closed sets implies convergence on singletons and hence total-variation (and setwise)
   convergence. The result holds for every uncountable field $K$ and $n \ge 2$.
   - **Counterexamples**:
     `Papers.arxiv_2102_05840.erratum_zariski_countable_algClosed_counterexample` in
     [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean) (affine $\mathbb{A}_K^2$) and
     `Papers.arxiv_2102_05840.erratum_zariski_projective_countable_algClosed_counterexample` in
     [`ZariskiMeasures.lean`](Papers/arxiv_2102_05840/ZariskiMeasures.lean) (projective $\mathbb{P}_K^2$) over
     `AlgebraicClosure (ZMod 2)`.
   - **Sharpened theorems & witnesses**:
     `Papers.arxiv_2102_05840.zariski_affine_not_tendstoSetwise_of_uncountable`,
     `Papers.arxiv_2102_05840.zariski_projective_not_tendstoSetwise_of_uncountable`,
     `Papers.arxiv_2102_05840.zariski_affine_complex_witness`, and
     `Papers.arxiv_2102_05840.zariski_projective_complex_witness` in
     [`ZariskiMeasures.lean`](Papers/arxiv_2102_05840/ZariskiMeasures.lean).

6. **Proposition 4.8 (`main.tex:803-813`, `arXiv:2102.05840v2`) — Disproved under all standing hypotheses**:
   Over every algebraically closed field $K$, both $\mathbb{A}_K^n$ and $\mathbb{P}_K^n$ are
   preirreducible in the Zariski topology, so every continuous real-valued function is constant and
   every sequence of Borel probability measures converges weakly (`TendstoWeak`) to every Borel
   probability measure (no downstream results in the paper depend on Proposition 4.8).
   - **Disproofs & non-vacuity witness**:
     `Papers.arxiv_2102_05840.not_exists_prop48_zariski_counterexample`,
     `Papers.arxiv_2102_05840.prop48_zariski_affine_tendstoWeak_always`,
     `Papers.arxiv_2102_05840.prop48_zariski_projective_tendstoWeak_always`, and
     `Papers.arxiv_2102_05840.prop48_hypotheses_nonempty` in
     [`ZariskiMeasures.lean`](Papers/arxiv_2102_05840/ZariskiMeasures.lean).

7. **Proposition 5.8 (`main.tex:1113-1123`, `arXiv:2102.05840v2`) — Disproved under all standing hypotheses**:
   For every field $K$ and $n \ge 2$, $\mathbb{A}_K^n$ and $\mathbb{P}_K^n$ are Noetherian in the
   Zariski topology. On any Noetherian Borel space, every finite Borel measure decomposes into a
   countable sum of $\{0, 1\}$-valued generic measures on irreducible closed subsets whose weights
   are continuous under uniform convergence on closed sets, so by Scheffé's lemma uniform
   convergence on closed sets implies total variation convergence
   (`TopologicalSpace.NoetherianSpace.tendsto_tvDist_of_tendsto_sSup_isClosed`; no downstream
   results in the paper depend on Proposition 5.8).
   - **Disproofs**:
     `Papers.arxiv_2102_05840.not_exists_prop58_zariski_counterexample`,
     `Papers.arxiv_2102_05840.prop58_zariski_affine_tendstoTV_of_uniform_closed`, and
     `Papers.arxiv_2102_05840.prop58_zariski_projective_tendstoTV_of_uniform_closed` in
     [`ZariskiMeasures.lean`](Papers/arxiv_2102_05840/ZariskiMeasures.lean).

8. **Theorem 2.12 `(VII)` (`main.tex:316`) and Corollary 5.7 (`main.tex:1102`, `arXiv:2102.05840v2`) — Uniform bound $\cap M_\gamma(X)$ required**:
   Without intersecting uniformly continuous / Hölder test functions with $M_\gamma(X)$, positive
   scalar multiples make the supremum $+\infty$ whenever $\nu_n \neq \nu$.
   - **Counterexample** (note: the identifier `erratum_thm210_*` targets Theorem 2.12(VII) and Corollary 5.7):
     `Papers.arxiv_2102_05840.erratum_thm210_unbounded_uniformlyContinuous_counterexample` in
     [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean) for $\delta_1$ and $\delta_0$ on
     $\mathbb{R}$ with $f_C(x) = C \max(0, \min(1, x))$.
   - **Sharpened theorems**: `Papers.arxiv_2102_05840.tendstoTV_tfae`,
     `Papers.arxiv_2102_05840.tendstoTV_iff_tendsto_sSup_holderWith`, and
     `Papers.arxiv_2102_05840.tendstoTV_iff_forall_tendsto_sSup_holderWith` in
     [`TotalVariation.lean`](Papers/arxiv_2102_05840/TotalVariation.lean).

9. **Arithmetic and notation notes (`arXiv:2102.05840v2`)**:
   - **Example 4.2 (`main.tex:676-681`)**: With density $x^{-4}$ on $[1, \infty)$
     and $f(x) = x^2$, the exact values are $\int_X f\,d\nu = \int_1^\infty x^{-2}\,dx = 1$
     (printed as $\frac{1}{3}$), $\lim_{k\to\infty} \int_X f\,d\nu_{2k+1} = 2$ (printed as
     $\frac{4}{3}$), and $\lim_{k\to\infty} \int_X f\,d\nu_{2k} = 3$ (printed as $\frac{7}{3}$),
     proved in `example4_2_unbounded_integral_diverges`, `example4_2_limit_integral`, and
     `example4_2_tendstoTV` in [`Setwise.lean`](Papers/arxiv_2102_05840/Setwise.lean).
   - **Example 6.1 (`main.tex:1160,1164,1168`)**: Under the paper's normalization
     $\|\mu - \nu\|_{TV} = \sup_{f \in M_1} |\int f\,d\mu - \int f\,d\nu| = 2 \sup_B |\mu(B) - \nu(B)|$,
     the measures on $(0, 1)$ satisfy $\sup_B |\mu(B) - \nu(B)| = \frac{2}{3}$ and
     $\|\mu - \nu\|_{TV} = \frac{4}{3}$ (`MeasureTheory.tvDist example61Mu example61Nu = 4 / 3`,
     `tvIntegralSup 1 example61Mu example61Nu = 4 / 3`), whereas `main.tex:1160,1164,1168` print
     $\frac{2}{3}$ for both quantities. Formalized in `example61_tvDist`,
     `example61_not_attained_isOpen`, `example61_not_attained_isClosed`, and
     `example61_not_attained_continuous` in
     [`AttainabilityAndErrata.lean`](Papers/arxiv_2102_05840/AttainabilityAndErrata.lean).
   - **Theorem 2.3 `(IV)` (`main.tex:208`) and Lemma 3.5 (`main.tex:471`)**: Condition `(IV)`
     prints $\nu_n(A^o) \le \liminf_{n\to\infty} \nu_n(A)$ with a subscript $n$ on the left-hand
     side; the intended Portmanteau lower bound $\nu(A^o) \le \liminf_{n\to\infty} \nu_n(A)$ is
     formalized in [`Vague.lean`](Papers/arxiv_2102_05840/Vague.lean).
