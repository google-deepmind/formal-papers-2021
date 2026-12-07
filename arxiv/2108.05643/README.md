# On Minimal Representations of Shallow ReLU Networks (`arXiv:2108.05643v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Steffen Dereich and Sebastian Kassing, *On minimal representations of
shallow ReLU networks* (`arXiv:2108.05643v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Steffen Dereich and
Sebastian Kassing, *On minimal representations of shallow ReLU networks* (`arXiv:2108.05643v1`,
compiled source `Parameter_space_arXiv.tex`), together with the
compiling counterexamples and amended formulations proved in Lean 4 under standard Lean axioms.

### 1. Outgoing Weights and Domain Dimension in Remark 3.4 (Section 3, Eq. ``)

- **Source location**: `Parameter_space_arXiv.tex`, Section 3, Remark 3.4 (`Affine
  realization function`), lines 691–703 (specifically line 693 and Eq. ``, line
  700).
- **Statement in `arXiv:2108.05643v1`**:
  For $f(x) = a \cdot x + b$ with $a \in \mathbb{R}^{d_0} \setminus \{0\}$ and $b \in \mathbb{R}$,
  line 693 writes $\phi : (0, \infty)^2 \times \mathbb{R} \to \mathcal{W}^{d_0, d_1, 1}$, and lines
  697–700 define
  $$\widetilde{W}^1 = \Bigl(\mathrm{orient}(a) r_1 \frac{a}{|a|}, -\mathrm{orient}(a) r_2
  \frac{a}{|a|}\Bigr)^\dagger, \qquad \widetilde{b}^1 = (-\mathrm{orient}(a) r_1 r_3,
  \mathrm{orient}(a) r_2 r_3),$$
  $$\widetilde{W}^2 = \Bigl(\frac{|a|}{r_1}, \frac{|a|}{r_2}\Bigr), \qquad
  \widetilde{b}^2 = b + |a| r_3,$$
  claiming that $\phi$ is a $C^\infty$-diffeomorphism onto the set of $2$-neuron networks with
  first neuron positively oriented, second neuron negatively oriented, and response $f$.
- **Note**:
  1. Using the printed outgoing weights $\widetilde{W}^2 = (|a|/r_1, |a|/r_2)$, both ReLU terms add
     with coefficient $+|a|$ instead of subtracting, so for every $r \in (0, \infty)^2 \times
     \mathbb{R}$ and $a \neq 0$,
     $$\mathfrak{N}^{\phi(r)}(x) = b + |a| r_3 + |a|\,\Bigl|\frac{a}{|a|} \cdot x - r_3\Bigr|
     \neq a \cdot x + b.$$
  2. Line 693 also prints the codomain as $\mathcal{W}^{d_0, d_1, 1}$ rather than
     $\mathcal{W}^{d_0, 2, 1}$.
- **Formalized counterexample** (`Papers/arxiv_2108_05643/AffineManifold.lean`):
  - `phiAffineLiteral`: literal parameter map from lines 697–700.
  - `phiAffineLiteral_ne_affine_of_mem_posOrthant`: proves `response (phiAffineLiteral O a b r) ≠
    fun x ↦ ⟪a, x⟫_ℝ + b` for every orientation cone `O`, every `a ≠ 0`, every `b: ℝ`, and every
    `r.1 ∈ posOrthant 2`.
  - `phiAffineLiteral_counterexample` and `phiAffineLiteral_counterexample_dim_one`: explicit
    witness at `r = (![1, 1], 0)` (including `d₀ = 1`, `a = 1`, `b = 0`).
- **Amended formulation** (`Papers/arxiv_2108_05643/AffineManifold.lean`):
  - `phiAffineMap` replaces $\widetilde{W}^2$ by
    $$\widetilde{W}^2 = \Bigl(\frac{\mathrm{orient}(a)|a|}{r_1},
    -\frac{\mathrm{orient}(a)|a|}{r_2}\Bigr)$$
    while keeping $\widetilde{W}^1$, $\widetilde{b}^1$, and $\widetilde{b}^2 = b + |a| r_3$
    unchanged.
  - `response_phiAffineMap`, `phiAffineHomeomorph`, `isEmbeddedSubmanifold_affineRealizations`,
    and `natCard_connectedComponents_affineRealizations` prove that `phiAffineMap O a b` is a
    $C^\infty$-diffeomorphism `(0, ∞)^2 × ℝ ≃ₜ affinePosNegRealizations O a b` and that
    `{W : ParamSpace d₀ 2 | response W = fun x ↦ ⟪a, x⟫_ℝ + b}` is a `3`-dimensional `C^\infty`
    embedded submanifold with `2` connected components.

### 2. Active-Breakline Multiplicity Bound in Remark 4.4 (Section 4)

- **Source location**: `Parameter_space_arXiv.tex`, Section 4, Remark 4.4, line 807.
- **Statement in `arXiv:2108.05643v1`**:
  For neuron breaklines $S_1, \dots, S_n$ of $\mathbb{W} \in \mathcal{W}^{d_0, n, 1}$, line 807
  asserts that for Lebesgue almost every $\mathbb{W}$, the general-position condition
  `\dim(\bigcap_{j \in \rho(x)} S_j) = d_0 - \#\rho(x)` holds, and adds parenthetically:
  `"(Indeed, one even has that for Lebesgue almost-every \mathbb{W}, the function \#\rho is
  bounded by two.)"`
- **Note**:
  While $\#\rho(x) \le \min(d_0, n)$ holds for Lebesgue almost every $\mathbb{W} \in
  \mathcal{W}^{d_0, n, 1}$ (and hence $\#\rho(x) \le 2$ holds when $d_0 \le 2$ or $n \le 2$),
  when $d_0 \ge 3$ and $n \ge 3$ a generic choice of $3$ hyperplanes in $\mathbb{R}^{d_0}$ has
  linearly independent normals and therefore intersects. In particular, for $d_0 = 3$ and $n = 3$,
  for Lebesgue almost every $\mathbb{W} \in \mathcal{W}^{3, 3, 1}$, the three incoming weight
  vectors are linearly independent, so the linear system $\langle w_j^1, x \rangle + b_j^1 = 0$
  ($j = 1, 2, 3$) has a unique solution $x \in \mathbb{R}^3$ satisfying $\#\rho(x) = 3 > 2$.
- **Formalized counterexample** (`Papers/arxiv_2108_05643/GenericRepresentability.lean`):
  - `ae_exists_three_activeBreaklines_dim_three`: proves for Lebesgue almost every
    `W : ParamSpace 3 3` that `W` is non-degenerate, its neuron breaklines are pairwise distinct,
    and there exists `x : InputSpace 3` with `(activeNeuronIndices W x).card = 3`.
  - `not_ae_card_activeNeuronIndices_le_two_dim_three`: proves `¬ (∀ᵐ W ∂volume, ∀ x,
    (activeNeuronIndices W x).card ≤ 2)` in `ParamSpace 3 3`.
- **Amended formulation** (`Papers/arxiv_2108_05643/GenericRepresentability.lean`):
  - `ae_neuronBreaklines_generalPosition`: proves for all `0 < d₀` and `n : ℕ` that Lebesgue
    almost every `W : ParamSpace d₀ n` is non-degenerate with distinct breaklines satisfying the
    intersection-dimension condition and the sharp bound `(activeNeuronIndices W x).card ≤
    min d₀ n` for all `x`.
  - `ae_card_activeNeuronIndices_le_two`: recovers the bound `≤ 2` under the sharp condition
    `d₀ ≤ 2 ∨ n ≤ 2`, which suffices for the universal approximation conclusion
    `universal_approx_generalPosition`.

## Source & Attribution

- **Title**: *On minimal representations of shallow ReLU networks*
- **Author(s)**: S. Dereich, S. Kassing
- **Copyright**: Copyright © 2021 S. Dereich, S. Kassing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.05643 (`arXiv:2108.05643v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, examples, and remarks in the compiled
source `Parameter_space_arXiv.tex` (`arXiv:2108.05643v1`, Sections
2–4), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with no extra axioms or placeholders.

Two mathematical discrepancies found in the compiled preprint are formally refuted by compiling
counterexamples and replaced by their sharp amended forms (documented in full in
`## Formalization Notes`):

1. **Section 3, Remark 3.4 (Eq. ``)**: the printed outgoing weights
   $\widetilde{W}^2 = (|a|/r_1, |a|/r_2)$ omit $\mathrm{orient}(a)$ and the minus sign on the
   second coordinate (`phiAffineLiteral_counterexample`), and line 693 prints $\mathcal{W}^{d_0,
   d_1, 1}$ instead of $\mathcal{W}^{d_0, 2, 1}$. The repaired map `phiAffineMap` uses
   $\widetilde{W}^2 = (\mathrm{orient}(a)|a|/r_1, -\mathrm{orient}(a)|a|/r_2)$ and establishes
   the `3`-dimensional `C^\infty` embedded submanifold with `2` connected components.
2. **Section 4, Remark 4.4 (line 807)**: the parenthetical bound $\#\rho \le 2$ for Lebesgue almost
   every network fails when $d_0 \ge 3$ and $n \ge 3$, as proved in
   `ae_exists_three_activeBreaklines_dim_three` and
   `not_ae_card_activeNeuronIndices_le_two_dim_three` for $d_0 = n = 3$. The sharp almost-everywhere
   bound $\#\rho(x) \le \min(d_0, n)$ (`ae_neuronBreaklines_generalPosition`) suffices for
   `universal_approx_generalPosition`.

## Module Map

| Module | Source Correspondence (`Parameter_space_arXiv.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2108_05643.Defs` | Section 2 (lines 299–380, Eq. ``) | `ParamSpace`, `response`, `IsRepresentable`, `IsMinimalWidth`, `OrientationCone`, `EffectiveTuple`, `effectiveTupleOf`, `hasFDerivAt_effectiveResponse_off_breaklines` |
| `Papers.arxiv_2108_05643.EffectiveManifold` | Section 2 (lines 342–355, Eq. ``) | `posOrthant`, `psiMap`, `effectiveFiber`, `psiHomeomorph`, `isEmbeddedSubmanifold_effectiveFiber`, `natCard_connectedComponents_effectiveFiber` |
| `Papers.arxiv_2108_05643.BreaklineCalculus` | Section 3, proof of Lemma 3.1 (lines 414–442, 459–463) | `neuronBreakline`, `effectiveKink`, `exists_affine_decomp_response`, `directional_kink_jump`, `differentiableAt_stdResponse_add_affine_iff` |
| `Papers.arxiv_2108_05643.StandardRep` | Section 3, Lemma 3.1 & sets `J`, `J(\mathfrak{n})`, `J(\mathfrak{n}, \mathfrak{n}')` (lines 382–482) | `IsStdRep`, `stdRep_unique`, `exists_unique_stdRep_of_isRepresentable`, `stdRep_orientation_flip`, `agrees_up_to_affine_iff_effectiveKink`, `zeroSlopeOrientations`, `singleNormalOrientations`, `pairNormalOrientations` |
| `Papers.arxiv_2108_05643.MinimalRep` | Section 3, Theorem 3.2(i)–(ii) (lines 483–559, Eq. ``) | `isNonDegenerate_of_isMinimalWidth`, `EffectiveModPerm`, `effectiveRealizationEquivPermProd`, `minimalRep_case_one`, `minimalRep_case_two`, `not_hasWidthRep_succ_of_singleNormalOrientations_empty` |
| `Papers.arxiv_2108_05643.MinimalRepCaseThree` | Section 3, Theorem 3.2(iii) & Remark 3.3 (lines 559–689, Eq. ``) | `caseThreeFirstTuple`, `caseThreeSecondTuple`, `caseThree_classification`, `minimalRep_case_three`, `minimalRep_oneDim_dichotomy` |
| `Papers.arxiv_2108_05643.AffineManifold` | Section 3, Remark 3.4 (lines 691–703, Eq. ``) & assembly lemmas | `isClosed_effectiveFiber`, `isEmbeddedSubmanifold_iUnion_of_isClosed_pairwiseDisjoint`, `affinePairFiber`, `phiAffineLiteral_counterexample`, `phiAffineMap`, `phiAffineHomeomorph`, `isEmbeddedSubmanifold_affineRealizations`, `natCard_connectedComponents_affineRealizations` |
| `Papers.arxiv_2108_05643.MinimalManifold` | Section 3, Remark 3.5 (lines 705–720) | `realizationSet`, `isEmbeddedSubmanifold_minimalRealizations_case_one`, `natCard_connectedComponents_minimalRealizations_case_one`, `isEmbeddedSubmanifold_minimalRealizations_case_two`, `natCard_connectedComponents_minimalRealizations_case_two`, `isEmbeddedSubmanifold_minimalRealizations_case_three_pure`, `caseThreeFirstManifold`, `caseThreeSecondManifold`, `separatedNhds_caseThreeFirstManifold_caseThreeSecondManifold`, `natCard_connectedComponents_minimalRealizations_case_three_mixed` |
| `Papers.arxiv_2108_05643.PiecewiseAffineCounterexample` | Section 4, Definition 4.1 & Example 4.2 (lines 722–782) | `IsBreaklineCell`, `IsPiecewiseAffineWithBreaklines`, `counterexampleFunc`, `not_isRepresentable_counterexampleFunc`, `exists_piecewiseAffine_not_isRepresentable` |
| `Papers.arxiv_2108_05643.PiecewiseAffine` | Section 4, Theorem 4.3 (``, lines 790–802, 823–1001) | `ArrangementInGeneralPosition`, `not_arrangementInGeneralPosition_iff`, `piecewiseAffine_representable_of_dim_inter` |
| `Papers.arxiv_2108_05643.GenericRepresentability` | Section 4, Remark 4.4 (lines 804–821) & joint domain witnesses | `ae_neuronBreaklines_generalPosition`, `ae_card_activeNeuronIndices_le_two`, `ae_exists_three_activeBreaklines_dim_three`, `not_ae_card_activeNeuronIndices_le_two_dim_three`, `continuous_responseRestrict`, `universal_approx_generalPosition`, `witness_case_one`, `witness_case_two`, `witness_case_three_pure`, `witness_case_three_mixed`, `witness_generalPosition_arrangement` |

Root import module: `Papers/arxiv_2108_05643.lean` (`Papers.arxiv_2108_05643`).
