# Formalization of `arXiv:2108.06864v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Manuscript alignment (`arXiv:2108.06864v4`, *Commun. Contemp. Math.* 26 (2024), Paper No. 2350013)**: All 34 theorem-like statements in the published manuscript are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no divergences from `arXiv:2108.06864v4`.
- **Characteristic-free / ring-general statements**: Several results stated in the paper over an algebraically closed field $K$ are formalized in greater generality (over $\mathbb{Z}$ or an arbitrary commutative ring $R$, integral domain $K$, or infinite field $K$), and specialized to `[Field K] [IsAlgClosed K]` in the top-level theorems.

## Source & Attribution

- **Title**: *Standard monomials and invariant theory for arc spaces I: general linear group*
- **Author(s)**: Andrew R. Linshaw, Bailin Song
- **Copyright**: Copyright © 2024 Andrew R. Linshaw, Bailin Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06864 (`arXiv:2108.06864v4`); DOI: https://doi.org/10.1142/S021919972350013X; *Commun. Contemp. Math.* **26** (2024), no. 4, Paper No. 2350013, 38 pp.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned source version**: `arXiv:2108.06864v4` (`main.tex`, *Commun. Contemp. Math.* **26** (2024), Paper No. 2350013).
- **Coverage**: Formalizes all 34 theorem-like statements (plus Remark 2.5 on integral/rational shuffle relations) in `arXiv:2108.06864v4`:
  - **Standard monomial theory for $\mathfrak{R}_h$ and $J_\infty(D_h(K))$**: Proposition 2.1, Proposition 2.2, Lemma 2.3, Lemma 2.4 + Remark 2.5, Lemmas 2.7–2.8, Theorem 1.2, Corollary 1.3, Lemma 3.1, Theorem 3.2, Corollary 3.3, Proposition 4.1, Theorem 4.2, Section 5 (Lemmas 5.1–5.2, Corollary 5.3, Lemma 5.4, Corollaries 5.5–5.6, Lemmas 5.7–5.9), Section 6 (Lemmas 6.1–6.5), and Section 7 (Lemmas 7.1–7.2).
  - **Classical and arc invariant theory for $\mathrm{GL}_h(K)$**: Theorem 1.1 (FFT/SFT and $V /\!\!/ \mathrm{GL}_h(K) \cong D_{h+1}(K)$ over any infinite field $K$, plus coinvariant equality over any integral domain $K$), Lemma 4.4, Theorem 4.5, Theorem 1.4, Corollary 1.5 ($J_\infty(V) /\!\!/ J_\infty(\mathrm{GL}_h(K)) \cong J_\infty(V /\!\!/ \mathrm{GL}_h(K))$), and the joint non-vacuity witness `nonvacuity_witness_all_main_theorems` over `AlgebraicClosure ℚ` ($p = q = 3$, $h = 2$).

## Module Map

All modules reside under `Papers/arxiv_2108_06864/` in the namespace `Papers.arxiv_2108_06864`.

| Module | Contents & Corresponding Source Items |
| --- | --- |
| `Basic.lean` | Matrix arc ring `ArcMatPoly` / `ArcMatRing`, derivations `arcPartial`, normalized higher derivation `arcBPartial` (Props. 2.1–2.2), minor sequences `ArcMinorSeq`, ideals `arcMinorIdeal`, quotients `ArcDetQuotient`, element sequences `ArcElemSeq`. |
| `Orderings.lean` | Linear orders on `ArcMinorSeq` and `ArcElemSeq`, dominance `ArcElemSeq.DomLE`, norm monotonicity (Lemma 2.3). |
| `StandardMonomials.lean` | Finite fibers, permutation and insertion word-order inequalities (Lemmas 5.8–5.9), `maxElemOfMinor`, `IsStandardElemWord`, `IsStandardMinorWord`, bijection `standardMonomialEquiv` ($\pi_h$). |
| `ShiftCriteria.lean` | Row/column shift invariants `leftShift` / `rightShift` (Lemma 5.1), dominance criterion (Lemma 5.2, `isGreaterThan_iff_shift_le`), Corollary 5.3. |
| `LargestProperty.lean` | Sub-minor sets $\mathcal{W}_s(E, J')$, prefix minimality (Lemma 5.4), shift additivity & minimality (Corollaries 5.5–5.6), pivot bounds (Lemma 5.7). |
| `PartialDerivations.lean` | Row/column partial higher derivations `arcRowBPartial` / `arcColBPartial`, support subalgebras, `(degree, jetWeight)` projection `bihomogProj`. |
| `DoubleTableauxDefs.lean` | Bilinear arc ring `ArcBPoly`, homomorphisms `tildeQHom` / `qHom`, image subalgebra `arcCSubalgebra`, double tableaux `DoubleTableau`, reverse-column order, standard tableau map `tableauOfElemWord`. |
| `DeterminantalRelations.lean` | Set-indexed minors `setMinorPoly`, block Laplace expansions, row/column derivative identities in $\mathfrak{R}[h]$ (Lemmas 6.1–6.3). |
| `ShuffleRelations.lean` | Generating sums `relSumF`, unimodular binomial inversion (Lemmas 6.4–6.5), integral shuffle & rational permutation relations in $\mathfrak{R}[h + 1]$ (Lemma 2.4, Remark 2.5). |
| `DoubleTableaux.lean` | Triangular leading-monomial theorem with $\pm 1$ coefficient (Lemma 3.1), $\mathrm{Ld} \circ Q_h^R = T \circ \pi_h^{-1}$, and $R$-linear independence of standard monomials. |
| `DeltaSaturation.lean` | Top-left minor $\Delta = Q_h((h, \dots, 1 \mid 1, \dots, h))$ (`deltaPoly`), determinant factorization `deltaPoly_eq_det_mul_det`, and $\Delta^n$-saturation `mem_standardSpan_of_deltaPoly_pow_mul_mem`. |
| `TwoFactorStraightening.lean` | Preceding-word spans `precedingMinorWordSpan` / `bihomogPrecedingSpan` and two-factor straightening (Lemma 7.1). |
| `StraighteningStep.lean` | Boundary shifted-dominance bounds and fiber-maximal adjacent-pair straightening step (Lemma 7.2). |
| `ArcSpacePresentation.lean` | Quotient & localization arc presentations (`arcAlgebraMvPolynomialQuotientEquiv`, `arcAlgebraLocalizationAwayEquiv`, Proposition 4.1), determinantal varieties `determinantalVariety`, `arcSchemeDeterminantalIso`. |
| `Straightening.lean` | Complete straightening algorithm (Lemmas 2.7–2.8), $\mathbb{Z}$-basis `standardMonomialIntBasis` (Theorem 1.2), `determinantalArcAlgebraBasis` (Corollary 1.3), injectivity of `intQHom` & `qHom` (Theorems 3.2 & 4.2), `IsDomain` and scheme `IsIntegral` (Corollary 3.3 & Theorem 4.2). |
| `GLArcAction.lean` | $\mathrm{GL}_h(K)$ and $J_\infty(\mathrm{GL}_h(K))$ comodule-algebra and group actions on $B^K$ and $\mathfrak{B}^K$, $\mathrm{Sym}_K(V^*) \simeq_K B^K$, Zariski-density coinvariant equalities, and localized away comodule structures. |
| `ClassicalRetraction.lean` | Weight-$0$ sections/retractions, classical SFT (`injective_baseQQuotHom`, `ker_baseQHom_eq_determinantalIdeal`), classical standard monomial bases of $R^R / R^R[h + 1]$ and $B^R$. |
| `ClassicalSlice.lean` | Classical localized slice $B^K_{\Delta_0} \simeq_K K[H] \otimes_K K[\mathrm{GL}_h]$ and localized coinvariants $(B^K_{\Delta_0})^{\mathrm{co}\,\mathrm{GL}_h} = C^K_{\Delta_0}$. |
| `ClassicalInvariants.lean` | Classical $(p + h, q + h)$ padding retraction, global coinvariants `baseCSubalgebra_eq_coinvariants`, Theorem 1.1 (`theorem_1_1_classical_invariants`), and $V /\!\!/ \mathrm{GL}_h(K) \cong D_{h+1}(K)$. |
| `MainTheorems.lean` | Localized arc slice (Lemma 4.4, `lemma_4_6_equalGLinvariant`), Theorem 4.5 (`glArcFixedSubalgebra_eq_arcCSubalgebra`), Theorem 1.4 (`theorem_1_9_arc_invariants`), Corollary 1.5 (`arcInvariantSchemeMor`, `arcQuotientSchemeIso`, `corollary_1_10_quotient`), and `nonvacuity_witness_all_main_theorems`. |
