# Polyhedral Analysis of a Service Center Location Polytope (`arXiv:2112.05252v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Fengqiao Luo**, *"Polyhedral Analysis of a Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer Demand"* (`arXiv:2112.05252v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source `article.tex` of Fengqiao Luo, *"Polyhedral Analysis of a Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer Demand"* (`arXiv:2112.05252v1`). Neither of the two auxiliary Section 2.1 items below affects the paper's main polyhedral results (Propositions 1–3 and Theorems 1–3 with their projected corollary), whose proofs rely only on the disjoint-span affine-independence lemma and hyperplane coefficient matching.

---

### 1. Section 2.1, Lemma 3(b) (`article.tex` lines 491–498 & 543–551)

- **Compiled statement**: Let $l, m, n$ be non-negative integers with $m \ge \max\{n, l\}$ and $n > 0$. If $\{v_k\}_{k=1}^n \subset \mathbb{R}^m$ are $n$ affinely independent vectors, $\{v'_k\}_{k=1}^l \subset \mathbb{R}^m$ are $l$ linearly independent vectors, $\mathrm{span}\{v'_k\} \subseteq \mathrm{span}\{u_k\}$, and $\mathrm{span}\{v_k\} \cap \mathrm{span}\{u_k\} = \{0\}$, then for every $r > 0$ there exists $0 < \epsilon < r$ such that $\{u_k + \epsilon v_k\}_{k=1}^n$ and $\{v'_k\}_{k=1}^l$ are $n + l$ affinely independent vectors.
- **Note**: At line 550 of the proof, $\sum_{k=1}^n \alpha_k v_k = 0$ is used to conclude $\alpha_k = 0$ for all $k \in [n]$. That step holds when $\{v_k\}_{k=1}^n$ are linearly independent (equivalently, affinely independent with $0 \notin \mathrm{aff}\{v_1, \dots, v_n\}$), whereas affine independence alone permits $0 \in \mathrm{aff}\{v_1, \dots, v_n\}$. When $m = 3, n = 2, l = 1$ with $v_1 = (1, 0, 0)$, $v_2 = (-1, 0, 0)$, $u_1 = (0, 1, 1)$, $u_2 = (0, 1, -1)$, and $v'_1 = (0, 1, 0)$, all stated assumptions hold, yet for every $\epsilon \in \mathbb{R}$,
  $$v'_1 = \frac{1}{2}(u_1 + \epsilon v_1) + \frac{1}{2}(u_2 + \epsilon v_2),$$
  so $\{u_1 + \epsilon v_1, u_2 + \epsilon v_2, v'_1\}$ are collinear and affinely dependent.
- **Counterexample in Lean**: `Papers.arxiv_2112_05252.not_forall_lemma3b_unrepaired` (`Papers/arxiv-2112.05252/AffineIndependenceLemmas.lean`).
- **Amended statement in Lean**: `Papers.arxiv_2112_05252.exists_pos_lt_affineIndependent_add_smul` (adding `(0 : Fin m → ℝ) ∉ affineSpan ℝ (Set.range v)`, along with the equivalent linear-independence corollary `Papers.arxiv_2112_05252.exists_pos_lt_affineIndependent_add_smul_of_linearIndependent`).

---

### 2. Section 2.1, Lemma 5 (`article.tex` lines 603–629)

- **Compiled statement**: For positive integers $l, m, n$, arbitrary $u^k \in \mathbb{R}^{l \times n}$, $v^k \in \mathbb{R}^{m \times n}$ ($k \in [n]$), arbitrary $u' \in \mathbb{R}^{l \times n}$, $v' \in \mathbb{R}^{m \times n}$, and $n$ linearly independent binary vectors $\{w^i\}_{i=1}^n \subset \{0, 1\}^n$, the set $S = \bigcup_{k=1}^n (U^k \cup V^k) \cup Y \cup W \subset \mathbb{R}^{l \times n} \oplus \mathbb{R}^{m \times n} \oplus \mathbb{R}^n$ contains $(l + m + 1) n$ affinely independent vectors.
- **Note**: Two conditions are omitted from the statement: the perturbation scalar $\epsilon$ (left unquantified in the statement) must satisfy $\epsilon \neq 0$, and the all-ones vector $1^n$ must satisfy $1^n \notin \mathrm{aff}\{w^1, \dots, w^n\}$. When $1^n \in \mathrm{aff}\{w^1, \dots, w^n\}$ — for example, $l = 2, m = 1, n = 2$ with linearly independent binary vectors $w^1 = (1, 1)$ and $w^2 = (1, 0)$ and zero base vectors $u^k = u' = 0, v^k = v' = 0$ — every point $(a, b, c) \in S$ satisfies the two independent affine equations $\sum_{i, j} a_{ij} = 0$ and $c_1 = 1$ for every $\epsilon \in \mathbb{R}$. Consequently $\dim \mathrm{aff}(S) \le 6$ inside $\mathbb{R}^8$, so $S$ contains at most $7 < 8 = (l + m + 1) n$ affinely independent vectors.
- **Counterexample in Lean**: `Papers.arxiv_2112_05252.not_forall_lemma5_unrepaired` (`Papers/arxiv-2112.05252/AffineIndependenceLemmas.lean`).
- **Amended statement in Lean**: `Papers.arxiv_2112_05252.exists_affineIndependent_perturbationSet` (proving that whenever $\epsilon \neq 0$ and `(fun _ ↦ (1 : ℝ)) ∉ affineSpan ℝ (Set.range w)`, $S$ contains an indexed family of $(l + m + 1) n$ affinely independent vectors).

## Source & Attribution

- **Title**: *Polyhedral Analysis of a Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer Demand*
- **Author(s)**: Fengqiao Luo
- **Copyright**: Copyright © 2021 Fengqiao Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05252 (`arXiv:2112.05252v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, lemma, theorem, corollary, and figure example in `arXiv:2112.05252v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2112_05252`, with zero custom axioms, zero external pillar assumptions, and zero unproved hypotheses.

- **Polytopes, faces, facets, and affine dimension** are modeled directly on real coordinate vector spaces `(Fin m → Fin n → ℝ) × (Fin n → ℝ)` and `(Fin m → Fin n → ℝ) × (Fin n → ℝ) × (Fin m → Fin n → ℝ)` via `Convex.IsPolytope`, `Convex.IsCompactPolyhedron`, `Convex.IsFace`, `Convex.IsFacet`, and `Convex.affineDim` (`Module.finrank ℝ (vectorSpan ℝ P)`).
- **Standing model conventions** of facility location (nonnegative capacities $c_j \ge 0$ and nonnegative demands $d_{ij} \ge 0$ for projection and valid-inequality results; positive capacities $c_j > 0$ — equivalently full dimension $\dim \mathrm{conv}(\chi^L) = (2m + 1) n$ — and positive demands $d_{ij} > 0$ for facet-defining results) are stated explicitly on the corresponding theorems.
- **Statement discrepancies in Section 2.1**: Two auxiliary linear-algebraic lemmas (Lemma 3(b) and Lemma 5, neither of which is needed by the proofs of the paper's main polyhedral results) omit affine-position conditions; both are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Module Structure & Source Mapping

| Module | Source Coverage (`arXiv:2112.05252v1`) | Key Lean Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2112.05252.lean`](Papers/arxiv_2112_05252/) | Paper umbrella re-exporting all modules | Re-exports `Papers.arxiv_2112_05252.*` |
| [`PolytopeFormulation.lean`](Papers/arxiv_2112_05252/PolytopeFormulation.lean) | Section 1 (Eqs. 1–2), Section 2 (Propositions 1–2, Eqs. 3–4), Section 2.2 (Eq. 5, unlabelled projection Proposition) | `chi`, `maxAttractionDemand`, `chiL`, `restrictedHull`, `isPolytope_convexHull_chi`, `convexHull_chi_eq_projXY_convexHull_chiL`, `IsValidInequality`, `IsFacetDefiningInequality`, `isValidInequality_of_fst_image`, `isFacetDefiningInequality_of_fst_image`, `isFacetDefiningInequality_dotProduct_of_proj`, `isFacetDefiningInequality_of_projXY` |
| [`AffineIndependenceLemmas.lean`](Papers/arxiv_2112_05252/AffineIndependenceLemmas.lean) | Section 2.1 (Lemmas 1–5) | `exists_linearIndependent_of_affineIndependent`, `affineIndependent_sumElim_of_disjoint_span`, `exists_pos_lt_linearIndependent_add_smul`, `not_forall_lemma3b_unrepaired`, `exists_pos_lt_affineIndependent_add_smul`, `affineIndependent_cyclicDiffVec`, `affineIndependent_blockDiff_fin`, `not_forall_lemma5_unrepaired`, `exists_affineIndependent_perturbationSet` |
| [`FacetExtension.lean`](Papers/arxiv_2112_05252/FacetExtension.lean) | Section 2.2 (full-dimensionality and Theorem 1) | `affineDim_convexHull_chiL`, `affineDim_convexHull_chi`, `subEmbedXYQ`, `restrictedHull_eq_image_subEmbedXYQ`, `affineDim_restrictedHull`, `liftedSubFunctional`, `isFacetDefiningInequality_convexHull_chiL_of_restrictedHull` |
| [`ValidInequalities.lean`](Papers/arxiv_2112_05252/ValidInequalities.lean) | Section 2.2 (Theorem 2) and Section 2.2 Corollary 1 (valid inequalities) | `singleOutsideFunctional`, `multiOutsideFunctional`, `isValidInequality_singleOutside_chiL`, `isValidInequality_multiOutside_chiL`, `isValidInequality_singleOutside_chi`, `isValidInequality_multiOutside_chi` |
| [`CriticalFacets.lean`](Papers/arxiv_2112_05252/CriticalFacets.lean) | Section 2 (Figure 1) and Section 2.2 (Theorem 3 and Corollary 1) | `IsCriticalPair`, `criticalFacetFunctional`, `criticalFacetRHS`, `critical_coeff_system_iff`, `isFacetDefiningInequality_critical_restrictedHull`, `isFacetDefiningInequality_critical_chiL`, `isFacetDefiningInequality_critical_chi`, `projected_polytope_valid_and_facet_summary`, `fig1_demand_capacity_competition` |
