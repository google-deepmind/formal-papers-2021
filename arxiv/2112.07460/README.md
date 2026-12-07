# Abadie Condition for Infinite Programming Problems under `RCRCQ+` (`arXiv:2112.07460v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ewa M. Bednarczuk, Krzysztof W. Leśniewski, and Krzysztof E. Rutkowski, *"Abadie condition for infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus"* (`arXiv:2112.07460v5`).

## Scope

Every definition, construction, remark, example, lemma, proposition, and theorem in `atricle_arxiv.tex` (`arXiv:2112.07460v5`) is formalized inside `namespace Papers.arxiv_2112_07460` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero `sorry`s. Three compiled claims in Sections 4, 6, and 7 require minor neighborhood-shrinking, complementability, or `d = 0` boundary refinements; each is documented in `## Formalization Notes` alongside a compiling counterexample on canonical carriers and a proved adjusted formulation.

## Formalization Notes

- **Title**: *Abadie condition for infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus*
- **Authors**: Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski
- **Source**: `arXiv:2112.07460v5` (`atricle_arxiv.tex`)

---

### Item 1: Unshrunk Neighborhood `V(x_0)` vs. Shrunk Neighborhood `U_0 ⊆ V(x_0)` in Section 4

- **Compiled source locations** (`arXiv:2112.07460v5`, `atricle_arxiv.tex`):
  - Remark 4.4 (lines 1224–1244), claiming `\ker(Df_i(x)_{i \in J}) = \ker(Df_i(x_0)_{i \in J})` for all `x \in V(x_0)` under `CRC`;
  - Lemma 4.1 (lines 1261–1309), claiming `x`-independent coefficients `(\beta_j(e))_{j \in J_2}` expanding `Df_i(x)(e)` on all `e \in E` and all `x \in V(x_0)`;
  - Proposition 4.7 (lines 1523–1556), claiming that for the fixed basepoint complement `E_1 = \overline{\mathrm{span}}\{Df_i(x_0)^* \mid i \in J_2\}`, the restriction `Df(x)|_{E_1} : E_1 \to Df(x)(E)` is a topological isomorphism on the entire given `CRC+` neighborhood `V(x_0)`.
- **Mathematical analysis**:
  `CRC` and `CRC+` require that `(Df_i(x))_{i \in J_2}` be a Schauder basis of `\overline{\mathrm{span}}\{Df_i(x) \mid i \in J_1\}` equivalent to `(Df_i(x_0))_{i \in J_2}` for every `x \in V(x_0)`. Even for a single smooth scalar constraint (`J_1 = J_2 = \{0\}`), `Df_0(x)` may remain nonzero throughout `V(x_0)` while rotating smoothly as `x` moves away from `x_0`. If `Df_0(x_*)` becomes orthogonal to `E_1` at a point `x_* \in V(x_0)`, then `\ker Df(x_*) \neq \ker Df(x_0)`, `Df(x_*)|_{E_1} = 0` fails to be injective onto `Df(x_*)(E) \neq \{0\}`, and any `e \in \ker Df(x_0) \setminus \ker Df(x_*)` forces `\beta_0(e) = Df_0(x_0)(e) = 0` while `Df_0(x_*)(e) \neq 0`.
- **Counterexample in Lean** (`Papers/arxiv-2112.07460/Counterexamples.lean`):
  For `unshrunkMap : EuclideanSpace ℝ (Fin 2) → ℓ^2(ℕ, ℝ)` given by `f_0(x_0, x_1) = x_0(1 - x_1) + \tfrac{1}{2} x_1^2` on the open convex neighborhood `unshrunkNbd = \{x \in \mathbb{R}^2 \mid x_0 < 1\}` of `0` with `J_1 = J_2 = \{0\}` and `unshrunkE1 = \mathbb{R} e_0`:
  - `holdsCRCPlus_unshrunkMap` and `holdsCRC_unshrunkMap` verify `CRC+` and `CRC` at `0` on `unshrunkNbd`;
  - at `unshrunkPoint = (0, 1) \in unshrunkNbd`, `unshrunkMap_ker_ne_at_unshrunkPoint`, `unshrunkMap_not_exists_x_independent_coeff`, and `unshrunkMap_not_injective_restrict_unshrunkE1` refute the unshrunk kernel equality (Remark 4.4), the `x`-independent coefficient expansion off `E_1` (Lemma 4.1), and the unshrunk isomorphism (Proposition 4.7) on `unshrunkNbd`.
- **Adjusted formulations in Lean** (`Papers/arxiv-2112.07460/ComplementedKernels.lean`):
  - `HoldsCRC.jointKernel_eq` proves `\ker(Df_i(x)_{i \in J_1}) = \ker(Df_i(x)_{i \in J_2})` at each fixed `x \in V(x_0)`;
  - `lemma_basis2_on_complement` proves Lemma 4.1 across all `x \in V(x_0)` for `e_1 \in E_1`, and `lemma_basis2_at_basepoint` proves it for all `e \in E` at `x = x_0`;
  - `proposition_CRC_and_isomorphism` (via Neumann-series openness of units on `E_1`) proves `HasLocalConstantRankSplitting` on an open neighborhood `U_0 \subseteq U \cap V` of `x_0`, which suffices for all constant-rank and functional-dependence arguments in Sections 5, 7, and 8.

---

### Item 2: Predual Section and Kernel Complementation on Reflexive Banach Spaces

- **Compiled source locations** (`arXiv:2112.07460v5`, `atricle_arxiv.tex`):
  - Corollary 4.3 ( Section 4, lines 1207–1222), asserting that on any reflexive Banach space `E`, if `(Df_i(x_0))_{i \in J_2}` is a Besselian basis of `X_1 = \overline{\mathrm{span}}\{Df_i(x_0) \mid i \in J_1\}`, then `E = E_1 \oplus \ker Df(x_0)` splits automatically without assuming Condition `(iii)` (`Df_i(x_0)^* \in E`);
  - Remark 6.3 (Section 6, lines 2011–2040), asserting that when `E` is reflexive, `RCRCQ+` reduces to `CRC`, closedness of `(Dg_i(x_0))_{i \in J_2}(E)` in `Y(J_2)`, and Besselianity, omitting Condition 6 (`Dg_i(x_0)^* \in E`, i.e., `HasSubsetDualSection X_1`).
- **Mathematical analysis**:
  Reflexivity of `E` implies reflexivity of the closed subspace `X_1 \subseteq E^*` (hence shrinking and boundedly-complete qualifiers for `(Df_i(x_0))_{i \in J_2}` by James's theorem), and identifies `X_1^*` with the quotient `E^{**} / X_1^\perp \cong E / \ker Df(x_0)`. However, the existence of a continuous linear section `X_1^* \to E` (`HasSubsetDualSection X_1`) is equivalent to `\ker Df(x_0)` being complemented in `E`. By Lindenstrauss–Tzafriri, non-Hilbertian reflexive Banach spaces can contain closed subspaces without any closed algebraic complement.
- **Counterexample in Lean** (`Papers/arxiv-2112.07460/Counterexamples.lean`):
  On the reflexive Banach space `RadSpace := (\bigoplus_{n \in \mathbb{N}} \ell^\infty(\{0, 1\}^{n+1}))_{\ell^2}` (`radSpace_surjective_inclusionInDoubleDual`), the continuous linear Rademacher surjection `radMap : RadSpace →L[ℝ] ℓ^2(ℕ, ℝ)` satisfies `holdsCRC_radMap`, `radMap_closed_coeff_range`, and `radMap_subsetBasis_qualifiers` at `x_0 = 0` (`I_0 = \mathbb{N}`, `I_1 = \emptyset`), while Khintchine-averaging shows `not_exists_clm_rightInverse_radMap`, yielding `not_hasSubsetDualSection_radDualSpan`, `not_holdsCRCPlus_radMap`, `not_holdsRCRCQPlus_radMap`, and `not_isCompl_ker_radMap`.
- **Adjusted formulations in Lean** (`Papers/arxiv-2112.07460/ConstantRank.lean`, `Papers/arxiv-2112.07460/ComplementedKernels.lean`):
  - On real Hilbert spaces `E`, orthogonal complements exist unconditionally, so both statements hold as written (`hilbert_complemented_kernel_splitting`, `holdsRCRCQPlus_of_hilbert`);
  - On general reflexive Banach spaces `E`, adding closed complementability of the joint kernel gives the exact repair (`reflexive_complemented_kernel_splitting`, `holdsRCRCQPlus_of_reflexive_isCompl`).

---

### Item 3: Condition `(H1)` at the Boundary Direction `d = 0 ∈ Γ_ℱ(0)` in Example 7.1

- **Compiled source location** (`arXiv:2112.07460v5`, `atricle_arxiv.tex`):
  - Example 7.1 (Section 7, lines 2061–2088), asserting that for `h : \mathbb{R} \to \ell^p` (`1 \le p < \infty`) with `h_i(x) = a_i x^2 + b_i x + c_i` (`a_i \le 0`, `b_i > 0`, `c_{2k} = 0`, `c_{2k+1} < 0`) at `x_0 = 0`, Condition `(H1)` holds on `\Gamma_{\mathcal{F}}(0) = (-\infty, 0]`.
- **Mathematical analysis**:
  In lines 2084–2088, the verification of `(H1)` writes `b_i \cdot d < 0` for `i \in I_1 \setminus I(0, d)`, which holds for every strictly negative direction `d < 0` (`I(0, d) = \emptyset`), and `HoldsAbadieCQ` indeed holds at `0` (`\mathcal{T}_{\mathcal{F}}(0) = \Gamma_{\mathcal{F}}(0) = (-\infty, 0]`). However, `d = 0` also belongs to `\Gamma_{\mathcal{F}}(0)`, and at `d = 0` one has `I(0, 0) = I(0) = \{2k \mid k \in \mathbb{N}\}`, so `I_1 \setminus I(0, 0)` is the set of odd indices. If `|c_{2k+1}| / b_{2k+1} \to 0` as `k \to \infty`, then along `r(t) = t^2` (`|r(t)| / t \to 0`), for every `t > 0` sufficiently large odd indices satisfy `h_{2k+1}(t^2) = a_{2k+1} t^4 + b_{2k+1} t^2 + c_{2k+1} > 0`.
- **Counterexample in Lean** (`Papers/arxiv-2112.07460/AbadieExamples.lean`):
  `ex71CounterMap : ℝ → ℓ^2(ℕ, ℝ)` (`a_i = 0`, `b_i = 2^{-(i+1)}`, `c_{2k} = 0`, `c_{2k+1} = -4^{-(2k+2)}`) satisfies all standing hypotheses of Example 7.1 (`ex71CounterMap_satisfies_hypotheses`) as well as `holdsAbadieCQ_ex71Map`, while `not_holdsConditionH1_ex71CounterMap` proves `\neg \text{HoldsConditionH1}` at `0`.
- **Adjusted formulations in Lean** (`Papers/arxiv-2112.07460/AbadieExamples.lean`):
  - `ex71Map_conditionH1_of_neg` proves the `(H1)` remainder inequality for every strictly negative direction `d < 0`;
  - `holdsConditionH1_ex71Map_of_odd_bound` proves `HoldsConditionH1` on all of `\Gamma_{\mathcal{F}}(0) = (-\infty, 0]` under the additional uniform ratio bound `\exists \gamma > 0,\ \forall i,\ \mathrm{Odd}(i) \to c_i \le -\gamma b_i`.

## Source & Attribution

- **Title**: *Abadie condition for infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus*
- **Author(s)**: Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski
- **Copyright**: Copyright © 2021 Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07460 (`arXiv:2112.07460v5`); arXiv math.AT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers & Upstream Prerequisites

- **Schauder bases & duality**: `SchauderBasis ℝ F` (`Mathlib.Analysis.Normed.Module.Bases`, `TauCeti.Analysis.Normed.Module.Bases.*`), `SchauderBasis.IsBesselian`, `SchauderBasis.IsHilbertian`, `SchauderBasis.equivLpTwo`, and `SchauderBasis.isBoundedlyComplete_tfae` (`PaperLib.Analysis.Normed.BesselianHilbertian`), together with series coefficient spaces `NormedSpace.SeriesCoeffSpace` (`PaperLib.Analysis.Normed.SeriesCoeffSpace`).
- **Banach differential calculus & constant-rank theory**: `Calculus.complProdEquiv`, `Calculus.complProjFst`, `Calculus.exists_local_representation_of_split`, `Calculus.exists_rank_theorem_charts_of_range_disjoint`, and `Calculus.lyusternik_tangent_and_distance_of_hasStrictFDerivAt` (`PaperLib.Analysis.Calculus.BanachRank`), together with `Calculus.exists_pseudoInverse_of_isCompl`, `Calculus.eventually_disjoint_range_iff_bijective_restrict_of_continuousAt`, `Calculus.exists_functional_dependence_of_constant_rank`, `Calculus.lyusternik_curve_of_mem_ker`, and `Calculus.blot_lagrange_multiplier` (`PaperLib.Analysis.Calculus.BanachConstantRank`).
- **Variational analysis & weak\* duality**: Bouligand tangent cones `posTangentConeAt` (`Mathlib.Analysis.Calculus.TangentCone.Defs`, `PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus`), convex normal cones `VariationalAnalysis.convexNormalCone` (`PaperLib.Optimization.VariationalAnalysis.HilbertClarke`), and weak\* closures and separation `VariationalAnalysis.weakStarClosure` (`PaperLib.Optimization.VariationalAnalysis.WeakStarCone`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2112.07460.lean` | Top-level umbrella exporting the entire formalization. |
| `Papers/arxiv-2112.07460/Defs.lean` | `closedBasisSpan`, `basisCone` (`interior_basisCone_eq_empty`), `coordConstraint`, `feasibleSet`, `activeIndices`, `strictlyActiveIndices`, `linearizedCone`, `HoldsAbadieCQ`, `HoldsConditionH1`, `lagrangian`, `hilbertAdjoint`, `multiplierCone`, `IsLagrangeMultiplier`, `IsKKTPoint`, and §1–§2.1 preliminary exports. |
| `Papers/arxiv-2112.07460/SubsetCoeffSpace.lean` | Subset series coefficient spaces `SubsetSeriesCoeffSpace` (`Y(J)`), Banach completeness, `equivClosedBasisSpan`, Besselian/Hilbertian `equivLpTwo`, `coordProjCLM`, and `restrictCLM` (§2.1). |
| `Papers/arxiv-2112.07460/SubsetBasis.lean` | Unified `IsSubsetBasis` over arbitrary `J₂ ⊆ ℕ`, `IsSubsetShrinking`, `IsSubsetBoundedlyComplete`, `IsSubsetBesselian`, uniform reflexivity characterization, and `analysisCLM` / `dualSynthesisCLM` (§2.1–§3). |
| `Papers/arxiv-2112.07460/ConstantRank.lean` | `HasSubsetDualSection`, Fact 3.1 (`subset_basis_equiv_iff_condSummable`), `HoldsCRC` (`holdsCRC_iff_constant_finrank_of_finite`), `HoldsCRCPlus` (`holdsCRCPlus_iff_holdsCRC_of_finite`), and `HoldsRCRCQPlus` (`holdsRCRCQPlus_empty_right_iff`, `holdsRCRCQPlus_of_hilbert`, `holdsRCRCQPlus_of_reflexive_isCompl`) (§3 & §6). |
| `Papers/arxiv-2112.07460/TangentLinearized.lean` | `c`-space nonpositivity remark, Konyagin's `L^2([0, 1])` theorem (`konyagin_no_nonneg_cone_basis_Lp_Icc`, Example 1.3), `ℝ_-^n` tangent cone (Example 2.4), Proposition 2.5 (`posTangentConeAt_basisCone_eq`), Fact 2.1 (`fderiv_coordConstraint`), Proposition 2.6 (`linearizedCone_subset`, `linearizedCone_eq_of_union_eq_univ`), and finite-inactive `(H1)` (§1–§2). |
| `Papers/arxiv-2112.07460/ComplementedKernels.lean` | Booss–Bleecker non-closed range operator (Example 3.7), Proposition 4.1 (`proposition_E1_representation`), Schur property of `ℓ^1` (`finiteDimensional_of_reflexive_submodule_lpOne`, Remark 4.2), Corollary 4.3 (`hilbert_complemented_kernel_splitting`, `reflexive_complemented_kernel_splitting`), `HoldsCRC.jointKernel_eq`, Lemma 4.1 (`lemma_basis2_on_complement`, `lemma_basis2_at_basepoint`), and Proposition 4.7 (`proposition_CRC_and_isomorphism`) (§3–§4). |
| `Papers/arxiv-2112.07460/Counterexamples.lean` | Counterexample suites for `## Formalization Notes` Items 1 and 2 (`unshrunkMap : ℝ^2 → ℓ^2(ℕ, ℝ)` and the reflexive Banach space Rademacher surjection `radMap : RadSpace →L[ℝ] ℓ^2(ℕ, ℝ)`). |
| `Papers/arxiv-2112.07460/FunctionalDependence.lean` | Banach Rank & Local Representation exports (Theorems 5.1–5.2), Proposition 5.3 (`proposition_functional_dependence`), Lyusternik's theorem (Theorem 7.3), `CRC+` derivative surjectivity, and Main Theorem 7.4 (`theorem_tangent_cone`, `exists_feasible_curve_of_holdsRCRCQPlus`) (§5 & §7). |
| `Papers/arxiv-2112.07460/AbadieExamples.lean` | Example 7.1 on `ℓ^p(ℕ, ℝ)` (`holdsAbadieCQ_ex71Map`, `ex71Map_pmfcq_failure`, `ex71Map_conditionH1_of_neg`, `not_holdsConditionH1_ex71CounterMap`, `holdsConditionH1_ex71Map_of_odd_bound`, `## Formalization Notes` Item 3) and Example 7.2 (`ex72Coord` and `ex72Map`) (§7). |
| `Papers/arxiv-2112.07460/MultiplierCone.lean` | Riesz dual basis vectors (`hilbertDualBasisVec`), normal cone coordinate characterization (`mem_convexNormalCone_basisCone_iff`), Proposition 8.3 (`weakStarClosure_multiplierCone_eq_of_isClosed_span` and infinite-dimensional `weakStarClosure_multiplierCone_eq_of_isBesselian`), Hilbert polar duality, and `exists_lagrangeMultiplier_of_holdsAbadieCQ` (§8). |
| `Papers/arxiv-2112.07460/LagrangeMultipliers.lean` | Proposition 8.4 (`exists_lagrangeMultiplier_of_holdsRCRCQPlus`, `isKKTPoint_of_holdsRCRCQPlus`), Proposition 8.6 (`exists_lagrangeMultiplier_equalities`), and joint infinite-dimensional nonlinear `ℓ^2(ℕ, ℝ)` non-vacuity (`exists_infinite_nonlinear_rcrcqPlus_kkt_witness`) (§8). |

## Mathematical Notes

- **Proposition 8.3 (Weak\*-Closedness of `ℳ(x₀, 0)`)**: `MultiplierCone.lean` proves both the exact statement from lines 2525–2530 assuming `IsClosed (span {Dg_i(x₀) | i ∈ J₂})` (`weakStarClosure_multiplierCone_eq_of_isClosed_span`, without requiring `b.IsBesselian`) and its infinite-dimensional Besselian counterpart (`weakStarClosure_multiplierCone_eq_of_isBesselian`), which drops closedness of the algebraic span by synthesizing normal-cone multipliers via `besselianHilbertSynthesis`.
- **Formalization notes**: See `## Formalization Notes` for details on (1) shrinking `V(x₀)` to a local neighborhood `U₀ ⊆ U ∩ V` in Section 4, (2) closed kernel complementability on non-Hilbertian reflexive Banach spaces in Corollary 4.3 and Remark 6.3, and (3) the boundary direction `d = 0 ∈ Γ_ℱ(0)` in Example 7.1.
