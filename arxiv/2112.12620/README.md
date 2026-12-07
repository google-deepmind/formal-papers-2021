# Excluding affine configurations over a finite field (`arXiv:2112.12620`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, and corollaries in Dion Gijswijt, *Excluding affine configurations over a finite field* (`arXiv:2112.12620`, Discrete Analysis 2023:21) are formalized verbatim without mathematical discrepancies in the compiled statements.

## Source & Attribution

- **Title**: *Excluding affine configurations over a finite field*
- **Author(s)**: Dion Gijswijt
- **Copyright**: Copyright © 2021 Dion Gijswijt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12620 (`arXiv:2112.12620v3`); DOI: https://doi.org/10.19086/da.91186; Discrete Analysis 2023:21
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the entire compiled paper *Excluding affine configurations over a finite field* (`arXiv:2112.12620`, Discrete Analysis 2023:21) by Dion Gijswijt under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib`:

- **Balanced linear systems, matroid union, and affine rank** (`BalancedSystems.lean`): row-balanced systems $A x^\transp = 0$, nontrivial / shape / generic solutions (`IsNontrivialSolution`, `IsShapeSolution`, `IsGenericSolution`), moderate and temperate systems (`IsModerate`, `IsTemperate`), variable-equality block elimination (`blockElimMatrix`), coordinate support isomorphism for subspaces of function spaces (Lemma 2.1), matrix column-rank matroid union min–max formula (Proposition 2.3), affine rank and balanced annihilator rank–nullity (Lemma 2.6), generic-solution affine rank characterization (Lemma 2.7), existence of generic solutions in dimension $k - m - 1$ (Lemma 2.8), and complementary affine-rank characterization of column bases (Lemma 2.9).
- **Slice rank and Croot–Lev–Pach bounds** (`SliceRank.lean`): $q$-reduced monomial counts $m_{q,n,d}$ and Chernoff exponential base $c_{q,\delta}$ (Lemma 1.1), finite-field reduced monomial expansion, the Croot–Lev–Pach matrix rank lemma (Section 2), tuple slice rank, Tao's diagonal lemma, the balanced-system slice-rank upper bound (Theorem 1.2) with tensor-power prefactor removal, and uniform asymptotic decay for $r \times (2m + 1)$ contraction parameters.
- **Tame matrices and extensions** (`TameMatrices.lean`): tame matrices (`IsTame`), equivalent column-rank and disjoint column-basis characterizations (Lemma 3.2), covering column bases after adding one row (Lemma 3.4), disjoint maximal-affine-rank index blocks for non-generic solutions (Proposition 3.5), single-step extensions (Lemma 3.7), five-column extensions over $\mathbb{F}_2$ (Lemma 3.8), the $1 \times 4$ binary obstruction witness, and odd-column extension reduction (Proposition 3.6).
- **Subspace counting and supersaturation** (`Supersaturation.lean`): product formula and two-sided exponential bounds $q^{d(n-d)} \le \qbin{n}{d} \le 4 q^{d(n-d)}$ (Lemma 4.2), linear and affine subspace containment enumeration (Lemma 4.1), and quantitative subspace-sampling supersaturation for solutions of affine rank $\ge r$ (Proposition 4.3).
- **Polynomial contraction and Theorem A** (`ContractionRank.lean`, `TheoremA.lean`): sparse-support rank bound (Lemma 5.2), three-block matrix contraction, moment-vanishing and factorized extension submodules, Section 5 matrix rank upper and expected lower bounds (Claims 1 and 2), inductive affine-rank forcing $P(r)$, the $r = 1$ and $r = 2$ (Remark 5.3) base cases, Theorem 5.1 ($m \times (2m + 1)$ tame systems), Theorem A (`isTemperate_of_isTame`), and moderateness of tame row-balanced systems (`IsTame.isModerate`).
- **Small fields and Theorem B** (`SmallFields.lean`): Jop Briët's fiber-slicing induction on top of the Ellenberg–Gijswijt cap-set bound for $d$-dimensional affine subspace forcing over $\mathbb{F}_2$ and $\mathbb{F}_3$ (Lemma 6.1) and Theorem B (`isTemperate_of_card_eq_two_or_three`), together with a non-tame $\mathbb{Z}/3\mathbb{Z}$ four-term arithmetic progression witness.
- **Affine copies, solution counting, and main corollaries** (`AffineCopies.lean`, `SolutionCounting.lean`, `ExcludedConfigurations.lean`): affine copies and annihilator row-basis equivalence (Definition 7.1, Lemma 7.2), exact and bounded-affine-rank solution counts,  (compiled as Corollary C, formalized as `cor_mainD`),  (compiled as Corollary D, formalized as `cor_mainC`), Section 8 tame supersaturation (`exists_solutions_supersat_of_isTame`), the four-term progression reduction (`fourAPMatrix_temperate_of_all_balanced_temperate`) for the Section 8 open problem asking whether every balanced system is temperate, and joint intended-domain instantiations on the five-point parabola configuration over $\mathbb{Z}/5\mathbb{Z}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2112_12620.lean](Papers/arxiv_2112_12620/) | Umbrella module re-exporting all paper submodules |
| [BalancedSystems.lean](Papers/arxiv_2112_12620/BalancedSystems.lean) | Balanced systems, Lemma 2.1, Proposition 2.3, Lemmas 2.6–2.9 |
| [SliceRank.lean](Papers/arxiv_2112_12620/SliceRank.lean) | Lemma 1.1, Theorem 1.2, Croot–Lev–Pach rank bound |
| [TameMatrices.lean](Papers/arxiv_2112_12620/TameMatrices.lean) | Section 3: Lemma 3.2, Lemma 3.4, Proposition 3.5, Lemmas 3.7–3.8, Proposition 3.6 |
| [Supersaturation.lean](Papers/arxiv_2112_12620/Supersaturation.lean) | Section 4: Lemma 4.1, Lemma 4.2, Proposition 4.3 |
| [ContractionRank.lean](Papers/arxiv_2112_12620/ContractionRank.lean) | Section 5: Lemma 5.2, contraction submodules, Claim 1, Claim 2 |
| [TheoremA.lean](Papers/arxiv_2112_12620/TheoremA.lean) | Section 5 induction, Remark 5.3, Theorem 5.1, Theorem A |
| [SmallFields.lean](Papers/arxiv_2112_12620/SmallFields.lean) | Section 6: Lemma 6.1, Theorem B, 4-AP benchmark over `ZMod 3` |
| [AffineCopies.lean](Papers/arxiv_2112_12620/AffineCopies.lean) | Section 7: Definition 7.1, Lemma 7.2, Corollary C tameness bridge |
| [SolutionCounting.lean](Papers/arxiv_2112_12620/SolutionCounting.lean) | Exact & rank-bounded counts, supersaturation transfer, `ZMod 5` parabola system |
| [ExcludedConfigurations.lean](Papers/arxiv_2112_12620/ExcludedConfigurations.lean) | Corollary C, Corollary D, Section 8 corollary, joint `ZMod 5` benchmarks |
