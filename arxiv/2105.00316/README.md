# *t*-Entropy: A New Measure of Uncertainty with Some Applications (`arXiv:2105.00316v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, property, theorem, and corollary in
Saptarshi Chakraborty, Debolina Paul, and Swagatam Das, *"t-Entropy: A New Measure of Uncertainty
with Some Applications"* (`arXiv:2105.00316v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2105_00316`.

Three local source discrepancies in the preprint (the omitted $-\pi/4$ shift in the Bernoulli
example display, the unrestricted inverse-tangent addition step in Property 11's proof, and the
substitution of `k_n` for `g` in Theorem 2's Assumption `A3` relative to Park–Basu) are
formalized with explicit counterexamples, sharp repairs, and complete proofs of all downstream
results; see [Formalization Notes](#formalization-notes) below. Experimental image-segmentation
(BSDS500), clustering (UCI/KEEL/ASU), and Monte Carlo binomial histogram benchmarks in the paper
are empirical studies; the mathematical Kapur posterior $t$-entropy objective and
$t$-entropy-weighted $k$-means clustering objective from Sections 4 and 6 are formally defined and
connected to $t$-entropy.

## Source & Attribution

- **Title**: *t-Entropy: A New Measure of Uncertainty with Some Applications*
- **Author(s)**: Saptarshi Chakraborty, Debolina Paul, Swagatam Das
- **Copyright**: Copyright © 2021 Saptarshi Chakraborty, Debolina Paul, Swagatam Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00316 (`arXiv:2105.00316v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2105_00316.lean`](Papers/arxiv_2105_00316/): Root umbrella importing all modules of
  `Papers.arxiv_2105_00316`.
- [`Defs.lean`](Papers/arxiv_2105_00316/Defs.lean): Discrete, measure-level, random-variable, joint, and conditional
  $t$-entropy (``–``), Bernoulli $t$-entropy (`Example`), continuous
  $t$-divergence kernel and density/measure divergences (`Section 5`), Kapur multi-threshold
  posterior $t$-entropy (`Section 4`), and $t$-entropy-weighted $k$-means objective (`Section 6`).
- [`Convexity.lean`](Papers/arxiv_2105_00316/Convexity.lean): Lemmas 1–3 (``, ``, ``),
  exact derivatives and tangent-line bounds for $x \tan^{-1}(x^{-c})$, strict convexity of
  $u \tan^{-1}(u)$, kernel affine/Lipschitz bounds, and breakdown threshold comparison.
- [`Properties.lean`](Papers/arxiv_2105_00316/Properties.lean): Properties 1–8 and 14 (``–``,
  ``), uniform maximum and cardinality monotonicity, Bernoulli extrema, and the links to
  Rényi's postulates (`main.tex:599-600`).
- [`Conditional.lean`](Papers/arxiv_2105_00316/Conditional.lean): Properties 9–13 (``, ``,
  ``, ``), Strong Subadditivity Remark (`main.tex:474-476`), $n$-variable
  corollaries, and a counterexample witness for the unrestricted $\tan^{-1}$ addition identity.
- [`DivergenceAndEstimator.lean`](Papers/arxiv_2105_00316/DivergenceAndEstimator.lean): $f$-divergence representation
  bridging to `InformationTheory.fDiv`, nonnegativity/Gibbs identity, Theorem 1 (`main.tex:765-772`:
  existence, total-variation continuity, Fisher consistency), and a joint intended-domain witness.
- [`BreakdownPoint.lean`](Papers/arxiv_2105_00316/BreakdownPoint.lean): Non-asymptotic contamination bounds, fixed-parameter
  limit under `A1` and `A2` (`main.tex:868-873`), Theorem 2 (`main.tex:828-830`: asymptotic
  breakdown point $\epsilon^* \ge 1/2$ under `A1` and Park–Basu `A3'`, plus misspecified threshold
  `tEstimator_no_breakdown_general`), and a joint witness.
- [`BreakdownCounterexample.lean`](Papers/arxiv_2105_00316/BreakdownCounterexample.lean): Continuous identifiable
  location-mixture witness refuting literal `A1`–`A3` (`main.tex:825`) for all $\epsilon \in (0, 1/2)$.

## Source Correspondence

| Preprint item (`main.tex`) | Formalized declaration(s) |
| :--- | :--- |
| Definitions 1–5 (`d:1`–`cor1`, `L252-282`) | `tEntropy`, `pmfTEntropy`, `tEntropyMeasure`, `tEntropyRV`, `jointTEntropyRV`, `condTEntropy`, `condTEntropyAt`, `condTEntropyRV`, `condTEntropyRVAt` |
| Example (`L290-293`, `fig:e_plot`) | `bernoulliTEntropy`, `tEntropyRV_bernoulli`, `bernoulliTEntropy_strictMono_param`, `tendsto_bernoulliTEntropy_atTop`, `bernoulliTEntropy_le_half`, `bernoulliTEntropy_eq_half_iff`, `bernoulliTEntropy_eq_zero_iff` |
| Lemma 1 (`l:1`, `L297-300`) | `convexOn_arctan_inv`, `convexOn_arctan_inv_ext` |
| Lemma 2 (`l:2`, `L302-305`) | `strictConcaveOn_mul_arctan_inv_rpow`, `concaveOn_mul_arctan_inv_rpow` |
| Lemma 3 (`lem3`, `L437-439`) | `concaveOn_convexComb` |
| Properties 1–8 (`p:1`–`pa3`, `L308-432`) | `tEntropy_nonneg`, `tEntropy_eq_zero_iff`, `continuousOn_tEntropy_isProbDist`, `tEntropy_perm`, `tEntropy_lt_pi_div_four`, `strictConcaveOn_tEntropy`, `tEntropy_le_uniform`, `tEntropy_eq_uniform_iff`, `tEntropy_uniform_strictMono`, `tEntropy_fin_snoc_zero` |
| Property 9 & Remark (`p:cond`, `L441-476`) | `condTEntropyRV_le_tEntropyRV`, `condTEntropyRV_eq_tEntropyRV_iff`, `condTEntropyRV_prod_right_le`, `condTEntropyRV_prod_right_eq_iff` |
| Property 10 & Corollary (`p:max`, `L479-506`) | `max_tEntropyRV_le_jointTEntropyRV`, `sup'_tEntropyRV_le_pi_fin` |
| Property 11 & Corollary (`p:cond sum`, `L509-546`) | `jointTEntropyRV_le_add_condTEntropyRV`, `tEntropyRV_pi_fin_le_sum_condTEntropyRV` |
| Property 12 & Corollary (`p:sum`, `L547-561`) | `jointTEntropyRV_le_add`, `tEntropyRV_pi_fin_le_sum` |
| Properties 13–14 (`L563-581`) | `condTEntropyRV_eq_sum_condTEntropyRVAt`, `tEntropy_sum_elim_ge_weighted_avg`, `tEntropy_fin_append_ge_weighted_avg` |
| Sections 4 & 6 objectives (`L659-670`, `L926-929`) | `kapurPosteriorTEntropy`, `kapurPosteriorTEntropy_isProbDist_blocks`, `tEntropyWeightedKMeansObj`, `tEntropyWeightedKMeansObj_eq_sub_tEntropy` |
| Section 5 divergence (`L738-745`) | `tDivKern`, `tDivDensity`, `tDivMeasure`, `tDivMeasure_eq_fDiv`, `tDivMeasure_nonneg`, `tDivMeasure_eq_zero_iff` |
| Theorem 1 (`L765-812`) | `tEstimator_exists`, `tEstimator_tendsto_of_tv`, `tEstimator_self_eq_iff`, `tEstimator_self`, `witness_theorem1_joint` |
| Theorem 2 (`L828-885`) | `tDivDensity_contaminated_at_fixed_param_tendsto`, `tEstimator_breakdown_point_ge_half`, `tEstimator_no_breakdown_general`, `witness_theorem2_joint`, `breakdown_literal_A3_counterexample` |

## Formalization Notes

Three minor source discrepancies in `arXiv:2105.00316v2` were formally witnessed under standard
Lean axioms and repaired so that every downstream theorem is proved in full:

1. **Omitted $-\pi/4$ shift in the Bernoulli Example (`main.tex:290-293`, `arXiv:2105.00316v2`)**:
   The inline display writes $H_c(X) = p \tan^{-1}(1/p^c) + (1 - p)\tan^{-1}(1/(1 - p)^c)$ without
   the $-\pi/4$ normalization offset, which evaluates to $\pi/4 \neq 0$ at $p = 0$ and $p = 1$,
   contrary to Definitions ``–`` (`main.tex:254, 261`), the immediately
   following text stating $H_c(0) = H_c(1) = 0$ (`main.tex:292-293`), and Figure 1 (`fig:e_plot`).
   This is witnessed by `Papers.arxiv_2105_00316.example_bernoulli_missing_shift_counterexample`
   (`Defs.lean`), while `Papers.arxiv_2105_00316.bernoulliTEntropy` includes the $-\pi/4$ offset
   and recovers all stated boundary, monotonicity, concavity, maximum, and $c \to \infty$ limit
   properties (`bernoulliTEntropy_zero`, `bernoulliTEntropy_one`, `bernoulliTEntropy_le_half`,
   `bernoulliTEntropy_eq_half_iff`, `bernoulliTEntropy_strictMono_param`,
   `tendsto_bernoulliTEntropy_atTop`).

2. **Inverse-tangent addition step in Property 11's proof (`main.tex:522-524`, `arXiv:2105.00316v2`)**:
   The proof of Property 11 (``) applies the identity
   $\tan^{-1}(a) + \tan^{-1}(b) = \tan^{-1}((a + b) / (1 - ab))$ with $a = 1 / p(x, y)^c$ and
   $b = 1$, where $ab = 1 / p(x, y)^c > 1$ whenever $0 < p(x, y) < 1$ and $c > 0$, causing the two
   sides to differ by $\pi$. This is witnessed at $p = 1/2, c = 1$ by
   `Papers.arxiv_2105_00316.subadditivity_arctan_step_counterexample` (`Conditional.lean`).
   Property 11 itself ($H_c(X, Y) \le H_c(X) + H_c(Y \mid X)$ for $c \ge 0$) and its $n$-variable
   chain-rule corollary hold unconditionally and are proved directly via a Mean Value Theorem
   monotonicity bound on $u \mapsto \pi/4 + \tan^{-1}(ut) - \tan^{-1}(u) - \tan^{-1}(t)$ in
   `Papers.arxiv_2105_00316.jointTEntropyRV_le_add_condTEntropyRV` and
   `Papers.arxiv_2105_00316.tEntropyRV_pi_fin_le_sum_condTEntropyRV`.

3. **Overlap condition in Theorem 2 Assumption `A3` (`main.tex:825`, `arXiv:2105.00316v2`)**:
   Assumption `A3` is printed as $\int \min\{f_{\theta_n}(x), k_n(x)\}\,dx \to 0$ as
   $|\theta_n| \to \infty$ (repeating $k_n$ from `A1`–`A2`), whereas the proof (`main.tex:840, 848`)
   uses Park and Basu's overlap condition $\int \min\{g(x), f_{\theta_n}(x)\}\,dx \to 0$ (`A3'`)
   so that $\int_{A_n} f_{\theta_n} \to 0$ and $\int_{A_n^c} g \to 0$. Under literal `A1`–`A3`
   without `A3'`, `Papers.arxiv_2105_00316.breakdown_literal_A3_counterexample`
   (`BreakdownCounterexample.lean`) constructs a continuous identifiable parametric family on
   $(\mathbb{R}, \mathrm{volume})$ whose global minimizers exist on $\Theta = \mathbb{R}$ and
   diverge ($|\theta_n| \to \infty$) for every $\epsilon \in (0, 1/2)$. Under the intended Park–Basu
   condition `A3'` together with `A1`, Theorem 2 holds in full
   (`Papers.arxiv_2105_00316.tEstimator_breakdown_point_ge_half` and
   `Papers.arxiv_2105_00316.tEstimator_no_breakdown_general`, jointly witnessed by
   `Papers.arxiv_2105_00316.witness_theorem2_joint` in `BreakdownPoint.lean`).
