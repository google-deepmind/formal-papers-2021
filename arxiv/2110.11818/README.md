# Stability of Error Bounds for Convex Inequality Constraint Systems (`arXiv:2110.11818v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zhou Wei, Michel Théra, and Jen-Chih Yao**, *"Characterizations of Stability of Error Bounds for Convex Inequality Constraint Systems"* (`arXiv:2110.11818v2`, compiled LaTeX source `ojmo-sample.tex`).

All definitions, lemmas, propositions, theorems, remarks, and counterexamples of Sections 2–4 are formalized and proved in `namespace Papers.arxiv_2110_11818` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Characterizations of Stability of Error Bounds for Convex Inequality Constraint Systems*
- **Author(s)**: Zhou Wei, Michel Thera, Jen-Chih Yao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.11818 (`arXiv:2110.11818v2`); arXiv math.OC (2021; v2 2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Canonical carriers**: Finite-dimensional Euclidean space $\mathbb{R}^m$ is represented polymorphically as a finite-dimensional real inner product space `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]` (and instantiated explicitly on `ℝ` and `EuclideanSpace ℝ (Fin 2)` in examples and joint non-vacuity checks). The class $\Gamma_0(E)$ (`TauCeti.InGamma0`), extended-real magnitude (`EReal.abs`), properness (`TauCeti.IsProper`), convex subdifferentials (`TauCeti.subdifferential`), directional derivatives (`TauCeti.rightDirDeriv`), Ekeland/global slopes (`VariationalAnalysis.globalDescendingSlope`), metric projections (`Optimization.metricProj`), and compact supremum envelopes (`Optimization.supEnvelope`, `Optimization.activeSupSet`) are imported directly from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Revision `v2` alignment (`ojmo-sample.tex`)**: Revision `v2` replaces $\min_{\|h\|=1}$ with $\inf_{\|h\|=1}$ throughout and removes the `$-\infty <$` hypothesis from Lemma 2.1 (`ojmo-sample.tex:188-195`). Accordingly `lemma2_1` holds for every $\inf_{\|h\|=1} f'(\bar x, h) < 0$ (including $-\infty$, where $\partial f(\bar x) = \emptyset$ and `Metric.infEDist 0 ∅ = ⊤ = -⊥` in `EReal`, witnessed by `lemma2_1_bot_witness`), while `lemma2_1_of_gt_bot` and `lemma2_1_infDist` supply subdifferential nonemptiness and the real-valued `Metric.infDist` formula under $\perp < \inf_{\|h\|=1} f'(\bar x, h)$. Additionally `remark3_4_exp_not_qualificationQC` verifies Remark 3.4 for every $\tau > 0$.
- **Standard tacit assumptions**: Section 3 assumes feasibility (`(solSet f).Nonempty`, included explicitly in `theorem3_1_part_iii` and `theorem3_3_i_implies_ii` so that `⨆ x₀ ∈ ∅` on an empty boundary does not diverge from `globalErrorBoundModulus f = ⊤`), and Section 4 assumes `[Nonempty I]` so `max_{i ∈ I} f_i(x)` is well-defined over the compact index space `I`.
- **Minor source typo**: In Remark 4.1(b), example `△△` (`ojmo-sample.tex:944`) writes `$f_1(x) := x_1$ and $f_1(x) := -x_1 + |x_2| - 1$`, intending `$f_2(x) := -x_1 + |x_2| - 1$` as used on the immediately following symbols; `remark4_1_double_triangle` uses the intended second function.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2110_11818.lean` | Root export module for the formalization |
| `Papers/arxiv_2110_11818/Defs.lean` | `TauCeti.InGamma0` and `EReal.abs` bridge lemmas, `solSet`, `dirDeriv`, `sphereMinDirDeriv`, global/local error bounds and moduli, `etaGlobal`, `etaLocal` |
| `Papers/arxiv_2110_11818/Perturbation.lean` | Affine perturbation closure, directional-derivative shifts, `eDiffAt`, `eLipDiff`, `eLocalLipAt`, Lipschitz derivative transfer |
| `Papers/arxiv_2110_11818/SinglePrelims.lean` | Lemma 2.1 (`lemma2_1`, `lemma2_1_of_gt_bot`, `lemma2_1_infDist`, `lemma2_1_bot_witness`), Theorem 3.1(i)–(iii), Proposition 3.1, and Remark 3.1 |
| `Papers/arxiv_2110_11818/SingleStability.lean` | Theorem 3.2, Remark 3.2(b), Theorem 3.3, `QualificationQC`, Theorem 3.4, and Remark 3.3(b) / Remark 3.4 exponential counterexample (`remark3_4_exp_not_qualificationQC`, `remark3_3_exp_counterexample`) |
| `Papers/arxiv_2110_11818/SemiInfinite.lean` | Rockafellar Theorem 7.10 (`continuous_uncurry_of_convexOn_continuous`), Proposition 4.1, Theorem 4.1, Remark 4.1(b) (`△`, `△△`), Theorem 4.2, and joint non-vacuity on `EuclideanSpace ℝ (Fin 2)` |

## Source Correspondence

| Paper Item (`ojmo-sample.tex`, `arXiv:2110.11818v2`) | Main Lean Declaration(s) |
|:--- |:--- |
| Section 2 (`lines 149–185`) | `TauCeti.InGamma0`, `dirDeriv`, `secant_mono_of_isGammaZero`, `tendsto_dirDeriv_of_isGammaZero`, `mem_subdifferential_iff_forall_le_dirDeriv` |
| Lemma 2.1 (`lines 188–195`) | `lemma2_1`, `lemma2_1_of_gt_bot`, `lemma2_1_infDist`, `lemma2_1_bot_witness` |
| Section 3 error bounds (`lines 246–260`) | `solSet`, `HasGlobalErrorBoundWith`, `HasGlobalErrorBound`, `globalErrorBoundModulus`, `HasLocalErrorBoundWithAt`, `HasLocalErrorBoundAt`, `localErrorBoundModulus` |
| Theorem 3.1(i)–(iii) (`lines 268–286`) | `theorem3_1_part_i_modulus`, `theorem3_1_part_i`, `theorem3_1_part_ii_of_mem_solSet`, `theorem3_1_part_ii`, `theorem3_1_part_iii` |
| Proposition 3.1 (`lines 299–306`) | `proposition3_1` |
| Remark 3.1 (`lines 326–327`) | `remark3_1_unique_sol`, `remark3_1_zero_const` |
| Theorem 3.2 (`lines 330–341`) | `theorem3_2_tfae` |
| Remark 3.2(b) (`lines 410–441`) | `sphereMinDirDeriv_ne_zero_iff_notMem_frontier_subdifferential` |
| Theorem 3.3 (`lines 529–548`) | `theorem3_3_i_implies_ii`, `theorem3_3_linear_perturbation_implies_i`, `theorem3_3_iii_implies_i` |
| Remark 3.3(b) & Remark 3.4 (`lines 662–676, 766–770`) | `remark3_3_exp_counterexample`, `remark3_4_exp_not_qualificationQC` |
| Theorem 3.4 (`lines 693–705`) | `QualificationQC`, `theorem3_4_claim`, `theorem3_4_tfae` |
| Section 4 / Rockafellar 7.10 (`lines 773–803`) | `continuous_uncurry_of_convexOn_continuous`, `solSet_supEnvelope_eq`, `isGammaZero_supEnvelope`, `frontier_solSet_supEnvelope_subset_zero` |
| Proposition 4.1 (`lines 808–815`) | `proposition4_1_isGreatest`, `proposition4_1` |
| Theorem 4.1 (`lines 852–871`) | `theorem4_1_tfae` |
| Remark 4.1(b) `△` and `△△` (`lines 930–956`) | `remark4_1_triangle`, `remark4_1_double_triangle` |
| Theorem 4.2 (`lines 969–991`) | `theorem4_2_tfae` |
