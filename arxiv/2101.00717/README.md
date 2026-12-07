# Algorithmic Complexities in Backpropagation and Tropical Neural Networks (`arXiv:2101.00717`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package (`Papers.arxiv_2101_00717`) provides a Lean 4 (`v4.36.0`) formalization of Özgür
Ceyhan, *"Algorithmic Complexities in Backpropagation and Tropical Neural Networks"*
(`arXiv:2101.00717`, `v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorem axioms. All sound algebraic, approximation-theoretic, and
computational-complexity results of the paper (Sections 2–3, Section 4.1, and the tropical linear
algebra and complexity comparisons of Section 4.2, including Proposition 3.5.1 / Proposition 5.1
and Corollary 4.2.3 / Corollary 2.3) are formalized and proved, while the two topological zero-locus
homeomorphism claims in Section 4.2 (Lemma 4.2.1 / Lemma 2.1 and Corollary 4.2.2 / Corollary 2.2)
are formally refuted under all Section 4 standing hypotheses.

## Source & Attribution

- **Title**: *Algorithmic Complexities in Backpropagation and Tropical Neural Networks*
- **Author(s)**: Özgür Ceyhan
- **Copyright**: Copyright © 2021 Özgür Ceyhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00717 (`arXiv:2101.00717v1`, `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `PaperLib.Algebra.Tropical.MaslovDequantization`: Shared textbook tropical algebra and geometry
  (Maslov dequantization semiring `MaslovSemiring`, isomorphism `maslovRingEquiv` with `ℝ≥0`,
  Maslov `h → +∞` limits, logarithmic positive-orthant homeomorphisms, tropical polynomial corner
  loci, classification of invertible tropical matrices as tropical monomial matrices, and the
  tropical Stone–Weierstrass theorem).
- `Papers.arxiv_2101_00717.ArithmeticComplexity`: Iterated backpropagation matrix chains (the
  backpropagation error equation `eqn_error`, Section 2.1), rectangular matrix multiplication query
  complexity (`O(n m p)`), De Morgan Boolean circuit bounds for `w`-bit addition (`12 w + 1`) and
  `max`/`min` (`9 w + 2`), worst-case (`≤ w`) and exact average-case (`2 - 2^{1 - w} < 2 = O(1)`)
  MSB-to-LSB `max` bit comparisons, Karatsuba `O(w^{log_2 3})` recall from `CslibFrontier`,
  tropical backpropagation update (iteration equation `eqn_iteration`, Section 4.2), Corollary 4.2.3
  (subsection numbering: Corollary 2.3), Remark 4.2.4 (`2^7` vs `2^14` on `128`-bit registers), and
  Remark 4.2.5 (non-invertibility of finite-entry tropical matrices for `n ≥ 2`).
- `Papers.arxiv_2101_00717.TropicalNetworks`: Maslov dequantization limits (equation `eqn_tropical`,
  Section 3.1), tropical corner-locus characterization (equation `eqn_variety`, Section 3.2), ReLU
  log-log degeneration (equations `eqn_relu` and `eqn_tropical_unit`, Section 3.3), and Proposition
  3.5.1 (label `prop:star`, subsection numbering: Proposition 5.1; universal approximation on
  compact domains `Ω ⊆ ℝ^n` by multilayered feedforward neural networks of any hidden depth `L ≥ 1`
  using tropical units `σ^{tr}` with linear output readout per `eqn_onelayer`).
- `Papers.arxiv_2101_00717.TopologicalClassification`: Connected-component classification
  formulation (equation `eqn_classify`, Section 4.1), the `≥ k` connected-components criterion,
  finite-`ħ` logarithmic zero-locus homeomorphisms (equation `eqn_log`, Section 4.2), and formal
  refutations of Lemma 4.2.1 (subsection numbering: Lemma 2.1) and Corollary 4.2.2 (label
  `cor:TropicClassification`, subsection numbering: Corollary 2.2).

## Formalization Notes

1. **Lemma 4.2.1 / Lemma 2.1 (`main.tex:475-488`, `arXiv:2101.00717`) and Corollary 4.2.2 / Corollary 2.2
   (label `cor:TropicClassification`, `main.tex:498-503`, `arXiv:2101.00717`)**:
   For every finite base `ħ > 1`, `Log_ħ : ℝ^n_+ → ℝ^n` is indeed a homeomorphism (formalized in
   `Papers.arxiv_2101_00717.realZeroLocusHomeomorphLogImage`) and
   `lim_{ħ → +∞} (d / dħ) log_ħ(x_i) = 0` (`Papers.arxiv_2101_00717.tendsto_deriv_logCoord_atTop`).
   However, vanishing of `(d / dħ) Log_ħ` as `ħ → +∞` does not preserve the topological type of the
   zero locus in the tropical limit `ħ → +∞`:
   - Under Viro / Maslov tropicalization to the tropical corner locus (`main.tex:313-331, 468-474`),
     for the smooth and exact ReLU classifier `f(x_0, x_1) = x_0 + x_1 - 1` on `ℝ^2_+` realizing
     the 2-class classification `N` on `Ω = {(1/4, 1/4), (2, 1), (1, 2)}`
     (`Papers.arxiv_2101_00717.section4_standing_hypotheses_nonvacuous`), the positive real zero
     locus `Z_f = {(t, 1 - t) | t ∈ (0, 1)}` is homeomorphic to `(0, 1)` (removing any point leaves
     2 connected components), whereas the tropical zero set `Z^{tr}_f` of
     `P^{tr}(u_0, u_1) = max(0, u_0, u_1)` is the 3-ray tropical line in `ℝ^2` (removing `(0, 0)`
     leaves 3 connected components), proved non-homeomorphic in
     `Papers.arxiv_2101_00717.refuted_lemma_4_2_1_cornerLocus`. Furthermore, for every `ħ > 1`,
     `Log_ħ(2, 1) = (log_ħ 2, 0)` and `Log_ħ(1, 2) = (0, log_ħ 2)` lie in distinct connected
     components of `ℝ^2 \ Z^{tr}_f` even though `N(2, 1) = N(1, 2)`, directly refuting Corollary
     4.2.2 (`Papers.arxiv_2101_00717.refuted_corollary_4_2_2_tropicClassification`).
   - Under the direct `ħ → +∞` limit of `Log_ħ(Z_g)` (`main.tex:480-488`), because
     `log_ħ(x_i) = (ln x_i) / (ln ħ) → 0` for every `x ∈ ℝ^n_+`, any multi-point zero locus such as
     the ReLU diamond `|x_0 - 2| + |x_1 - 2| - 1 = 0` in `ℝ^2_+` collapses to the singleton `{(0, 0)}`
     (`Papers.arxiv_2101_00717.refuted_lemma_4_2_1_logLimit`).
   - No downstream results were left unformalized due to Lemma 4.2.1: Corollary 4.2.2 is directly
     refuted by `Papers.arxiv_2101_00717.refuted_corollary_4_2_2_tropicClassification`, and
     Corollary 4.2.3 / Corollary 2.3 depends only on the algebraic tropical matrix update
     (`eqn_iteration`) and is proved in
     `Papers.arxiv_2101_00717.corollary_4_2_3_tropical_backprop_lower_complexity`.
2. **Domain of the Maslov dequantization isomorphism `D_ħ` (`main.tex:287-291`,
   `arXiv:2101.00717`)**:
   In `main.tex:289`, the domain of `D_ħ` is printed as `(𝕋, ×, +)`. Following Viro `[Vi01]` cited
   there, `D_ħ(y) = log_ħ(y)` (`0 ↦ -∞`) is a semiring isomorphism from `(ℝ≥0, +, ×)` onto
   `S_ħ = (𝕋, ⊕_ħ, ⊗_ħ)` (`Papers.arxiv_2101_00717.maslovDequantizationIso`), since `S_ħ` is
   zero-sum-free (`Papers.arxiv_2101_00717.maslovSemiring_add_eq_zero_iff`) whereas `ℝ` has
   additive inverses.
3. **Maximization condition in the tropical corner locus (`main.tex:321-331`,
   `arXiv:2101.00717`)**:
   Lines `322-326` write pairwise equality of two tropical monomials without explicitly writing that
   their common value equals `P^{tr}(x)`, while lines `329-331` identify the tropical zero set with
   the corner locus where `P^{tr}` is not locally affine-linear. When `|V| ≥ 3`, two dominated
   monomials can agree at a point where `P^{tr}` is locally affine-linear
   (`Papers.arxiv_2101_00717.nonmaximal_equal_monomials_locallyAffineLinear`); requiring the
   maximum `P^{tr}(x)` to be attained twice matches non-local-affine-linearity exactly
   (`Papers.arxiv_2101_00717.tropical_cornerLocus_iff_not_locallyAffineLinear`).
4. **Linear output readout in Proposition 3.5.1 / Proposition 5.1 (`main.tex:380-384, 416-420`,
   `arXiv:2101.00717`)**:
   Following the one-layer linear-combination formula (`eqn_onelayer`, `main.tex:382-383`),
   multilayered feedforward networks in `Papers.arxiv_2101_00717.TropicalFeedforwardNet` combine
   pure tropical hidden layers (`σ^{tr}`, zero multiplications) with a real linear output layer,
   yielding full universal approximation
   (`Papers.arxiv_2101_00717.proposition_3_5_1_universal_approx`); without real subtraction or
   negative output weights, pure compositions of `σ^{tr}` are coordinatewise monotone
   (`Papers.arxiv_2101_00717.tropicalHiddenStack_monotone`).
5. **Theorem and subsection numbering correspondence (`main.tex:30-34`, `arXiv:2101.00717`)**:
   In `main.tex`, all numbered theorem-like environments (`proposition`, `lemma`, `corollary`,
   `remark`) share the `theorem` counter reset per subsection. Standard `article`-class numbering
   prepends `section.subsection.` whereas subsection-only numbering drops the leading section index:
   - `Proposition 3.5.1` (label `prop:star`, Section 3.5) ↔ `Proposition 5.1`
   - `Lemma 4.2.1` (Section 4.2) ↔ `Lemma 2.1`
   - `Corollary 4.2.2` (label `cor:TropicClassification`, Section 4.2) ↔ `Corollary 2.2`
   - `Corollary 4.2.3` (Section 4.2) ↔ `Corollary 2.3`
   - `Remark 4.2.4` and `Remark 4.2.5` (Section 4.2) ↔ `Remark 2.4` and `Remark 2.5`
