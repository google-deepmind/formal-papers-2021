# Formalization of `arXiv:2112.11655` — *On the Rank of Hermitian Polynomials and the SOS Conjecture*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *On the rank of Hermitian polynomials and the SOS Conjecture*
**Authors:** Yun Gao and Sui-Chung Ng
**Source:** [arXiv:2112.11655](https://arxiv.org/abs/2112.11655) (`arXiv:2112.11655v1`; published in *International Mathematics Research Notices*, [https://doi.org/10.1093/imrn/rnac145](https://doi.org/10.1093/imrn/rnac145))
**Umbrella module:** `Papers.arxiv_2112_11655` (`Papers/arxiv-2112.11655.lean`)

## Formalization Notes

Paper: Yun Gao and Sui-Chung Ng, *"On the rank of Hermitian polynomials and the SOS Conjecture"*,
[arXiv:2112.11655](https://arxiv.org/abs/2112.11655) (`arXiv:2112.11655v1`; *Int. Math. Res. Not. IMRN*, 2022, DOI: [https://doi.org/10.1093/imrn/rnac145](https://doi.org/10.1093/imrn/rnac145)).

---

### 1. Omitted Nonzero Hypothesis ($A \neq 0$ / $B \neq 0$) in Theorem 1.2, Corollary 1.3, and Theorem 2.8

1. **Source location (`arXiv:2112.11655v1`, `main.tex`)**:
   - Section 1, Theorem 1.2 (lines 93–103) and Corollary 1.3 (lines 109–118).
   - Section 2, Theorem 2.8 (lines 399–409).

2. **Discrepancy explanation**:
   In Section 2, line 146 and Proposition 2.3 (line 172) explicitly assume that the Hermitian bihomogeneous polynomial $B(z, \bar z) \in \mathbb{C}[z, \bar z]$ is **non-zero** ($B \neq 0$) in order to associate a projective rational map $F : \mathbb{P}^{n-1} \dashrightarrow \mathbb{P}^{R-1}$ ($R \ge 1$) and deduce $R \ge r + s$.
   In the printed statements of Theorem 2.8, Theorem 1.2, and Corollary 1.3, the word *"non-zero"* is omitted before *"Hermitian bihomogeneous polynomial $B(z, \bar z)$"* and *"Hermitian polynomial $A(z, \bar z)$"*, even though the proof of Theorem 2.8 (lines 412 and 444) directly invokes the projective rational map construction (requiring $R \ge 1$) and Proposition 2.3 ($R \ge \rho + \sigma = n - \tau$).
   Under the definition on line 65 (*"$A(z, \bar z) \in \mathbb{C}[z_1, \dots, z_n, \bar z_1, \dots, \bar z_n]$, i.e. when $A(z, \bar z)$ is real valued"*), the zero polynomial $A = 0$ (respectively $B = 0$) is a real-valued (and bihomogeneous) Hermitian polynomial whose product $0 \cdot \|z\|_\star^2 = 0$ is spanned by the empty set of holomorphic polynomials and therefore has Hermitian rank $R = 0$. Whenever the Hermitian form $\langle \cdot, \cdot \rangle_\star$ on $\mathbb{C}^n$ is not identically zero ($\tau < n$, including every nondegenerate form in Corollary 1.3 for $n \ge 2$), we have $k_0 + \tau < n$, so every allowed band $1 \le k \le k_0$ satisfies $kn - k(k - 1 + \tau) \ge 1$ and the upper branch satisfies $(k_0 + 1)(n - k_0 - \tau) \ge 1$, excluding $R = 0$. (For instance, in Corollary 1.3 at $n = 2$ with Euclidean norm $\|z\|^2 = |z_1|^2 + |z_2|^2$, $\kappa_0 = 0$ and the printed conclusion asserts $R \ge 2$, whereas $A = 0$ yields $R = 0$.)

3. **Compiling Lean counterexamples (`Papers/arxiv_2112_11655/GeneralizedSOS.lean`)**:
   - `Papers.arxiv_2112_11655.zero_poly_counterexample_bihomogeneous`: for any Hermitian form $H$ on $\mathbb{C}^n$ with $\tau = \dim_{\mathbb{C}} \mathrm{rad}(H) < n$, proves that $B = 0$ satisfies `IsHermitianPoly B` and `IsBihomogeneous 0 0 B` with `hermitianFormPoly H ≠ 0` and $R = 0$, giving a counterexample to the disjunction of Theorem 2.8 without $B \neq 0$.
   - `Papers.arxiv_2112_11655.zero_poly_counterexample_general`: for any Hermitian form $H$ on $\mathbb{C}^n$ with $\tau < n$, proves that $A = 0$ satisfies `IsHermitianPoly A` with `hermitianFormPoly H ≠ 0` and $R = 0$, giving a counterexample to the disjunction of Theorem 1.2 without $A \neq 0$.
   - `Papers.arxiv_2112_11655.zero_poly_counterexample_nondegenerate`: on $\mathbb{C}^2$ ($n = 2 \ge 2$) equipped with the nondegenerate Euclidean Hermitian form `LinearMap.indefiniteHermitianForm 2 0 0`, proves that $A = 0$ satisfies all hypotheses of Corollary 1.3 except $A \neq 0$, yet yields $R = 0 < 2$.

4. **Amended Lean theorems (`Papers/arxiv_2112_11655/GeneralizedSOS.lean`)**:
   - `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous` and `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_signature`: prove Theorem 2.8 for all $n \in \mathbb{N}$, arbitrary signature $(\rho, \sigma, \tau)$, and every nonzero Hermitian bihomogeneous polynomial $B \neq 0$.
   - `Papers.arxiv_2112_11655.hermitianRank_mul_gap` and `Papers.arxiv_2112_11655.hermitianRank_mul_gap_signature`: prove Theorem 1.2 for all $n \in \mathbb{N}$, arbitrary signature $(\rho, \sigma, \tau)$, and every nonzero Hermitian polynomial $A \neq 0$.
   - `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_nondegenerate`, `Papers.arxiv_2112_11655.hermitianRank_mul_normSqPoly_gap`, and `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate`: prove Corollary 1.3 and the post-Corollary bihomogeneous Remark for all $n \ge 2$ and every nonzero Hermitian polynomial $A \neq 0$ (respectively $B \neq 0$).

## Source & Attribution

- **Title**: *On the rank of Hermitian polynomials and the SOS Conjecture*
- **Author(s)**: Yun Gao, Sui-Chung Ng
- **Source**: [https://arxiv.org/abs/2112.11655](https://arxiv.org/abs/2112.11655) (formalized source record: `arXiv:2112.11655v1`; journal publication: *International Mathematics Research Notices*, 2022, DOI: [https://doi.org/10.1093/imrn/rnac145](https://doi.org/10.1093/imrn/rnac145))
- **Copyright**: Copyright © 2021–2022 Yun Gao, Sui-Chung Ng (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2112.11655.lean` and `Papers/arxiv_2112_11655/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, propositions, theorems, and corollaries were translated into Lean 4 declarations with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope

This directory contains a `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of every definition, lemma, proposition, theorem, corollary, remark, and conjecture in `arXiv:2112.11655v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **No unproved citation axioms**: all external ingredients cited from Gao–Ng (`arXiv:2110.07673`), including Green's hyperplane restriction theorem, the holomorphic hyperplane restriction theorem (Theorem 2.1), Sylvester's law of inertia for indefinite/degenerate Hermitian forms, and the Macaulay staircase descent estimates (Lemma 2.5 and Proposition 2.6), are proved under standard Lean axioms in `PaperLib`.
- **Open conjecture isolation**: Ebenfelt's SOS Conjecture (Conjecture 1.1) is formulated once as a canonical `Prop` predicate `MvPolynomial.EbenfeltSOSConjecture` in `PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture`; no theorem in this formalization assumes any unproven conjecture.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2112_11655/OrthogonalRational.lean` | Algebraic rational maps `Papers.arxiv_2112_11655.RationalMap` between complex projective spaces (Zariski-open dense preconnected domain `dom`, holomorphic evaluation `toFun`, hyperplane-containment characterization), orthogonal rational maps `RationalMap.IsOrthogonal` (Definition 2.2), generic `m`-plane projective span dimension `genericSpanProjDim`, two-step Gram-projection existence of orthogonal generic subspace pairs for degenerate signatures `(r, s, t)` (Proposition 2.4), descending Macaulay staircase bounds (Proposition 2.6), and the degenerate-source hyperplane-containment gap theorem `image_subset_hyperplane_of_isOrthogonal` with witness `gap_thm_witness` (Theorem 2.7). |
| `Papers/arxiv_2112_11655/GeneralizedSOS.lean` | Gap-count thresholds (`bihomogeneousSOSBound`, `generalSOSBound`, `nondegenerateSOSBound`), minimal homogeneous signed-SOS polarization into orthogonal rational maps (`polarized_signedSOS_identity`, `exists_orthogonal_rationalMap_of_isBihomogeneous`), the sharp rank lower bound $R \ge r + s$ (Proposition 2.3), the bihomogeneous Generalized SOS rank-gap theorem (Theorem 2.8), the main Generalized SOS rank-gap theorem via bihomogeneous homogenization (Theorem 1.2), the nondegenerate corollary (Corollary 1.3) and its sharp bihomogeneous improvement $R \le \kappa n$, comparison with `EbenfeltSOSConjecture`, zero-polynomial counterexamples, and multi-band sharpness witnesses. |
| `Papers/arxiv-2112.11655.lean` | Top-level paper umbrella re-exporting `OrthogonalRational` and `GeneralizedSOS`. |
| `## Formalization Notes` | Statement discrepancy note and Lean counterexamples for the omitted nonzero polynomial hypothesis ($A \neq 0$ / $B \neq 0$) in Theorem 1.2, Corollary 1.3, and Theorem 2.8. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2112.11655v1`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Conjecture 1.1 (ll. 69–78) | `PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture`, `GeneralizedSOS.lean` | `MvPolynomial.ebenfeltSOSBound`, `MvPolynomial.EbenfeltSOSConjecture`, `Papers.arxiv_2112_11655.ebenfeltSOSConjecture_partial_confirmation` |
| Eq. (1) (ll. 83–86): signed-SOS decomposition & Hermitian rank | `PaperLib.Analysis.MvPolynomial.HermitianPolynomial.Basic` | `MvPolynomial.IsHermitianPoly`, `MvPolynomial.hermitianFormPoly`, `MvPolynomial.hermitianSq`, `MvPolynomial.hermitianRank`, `MvPolynomial.IsHermitianPoly.exists_signedSOS_decomposition`, `MvPolynomial.signedSOS_signature_unique` |
| Theorem 1.2 (ll. 93–103, 456–483) | `GeneralizedSOS.lean` | `Papers.arxiv_2112_11655.generalSOSBound`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap_signature`, `Papers.arxiv_2112_11655.general_thm_indefinite_degenerate_witness` |
| Corollary 1.3 (ll. 109–118) | `GeneralizedSOS.lean` | `Papers.arxiv_2112_11655.nondegenerateSOSBound`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_nondegenerate`, `Papers.arxiv_2112_11655.hermitianRank_mul_normSqPoly_gap` |
| Remark after Corollary 1.3 (ll. 120–123): bihomogeneous bound $R \le \kappa n$ | `GeneralizedSOS.lean` | `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_of_nondegenerate_strong`, `Papers.arxiv_2112_11655.hermitianRank_two_coord_mul_normSqPoly`, `Papers.arxiv_2112_11655.bihomogeneous_second_band_witness` |
| Theorem 2.1 (ll. 131–134): holomorphic hyperplane restriction | `PaperLib.Geometry.Complex.HolomorphicHyperplaneRestriction` | `Nat.macaulayLowerDual`, `Projectivization.hyperplane_restriction_holomorphic`, `Projectivization.dense_hyperplane_restriction_holomorphic` |
| Eqs. (2)–(3) (ll. 146–160) | `PaperLib.Analysis.MvPolynomial.HermitianPolynomial.Basic`, `GeneralizedSOS.lean` | `MvPolynomial.IsHermitianPoly.exists_homogeneous_signedSOS_decomposition`, `MvPolynomial.exists_isometry_of_signedSOS_eq`, `Papers.arxiv_2112_11655.polarized_signedSOS_identity`, `Papers.arxiv_2112_11655.exists_orthogonal_rationalMap_of_isBihomogeneous` |
| Definition 2.2 (ll. 162–165) | `OrthogonalRational.lean` | `Papers.arxiv_2112_11655.RationalMap`, `Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`, `Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm` |
| Proposition 2.3 (ll. 171–198) | `GeneralizedSOS.lean` | `Papers.arxiv_2112_11655.add_le_hermitianRank_of_isBihomogeneous`, `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_indefiniteHermitianForm`, `Papers.arxiv_2112_11655.add_le_hermitianRank_mul_canonicalHermitianForm` |
| Proposition 2.4 (ll. 200–213) | `OrthogonalRational.lean` | `Papers.arxiv_2112_11655.exists_orthogonal_glSubspace_of_isOpen_dense`, `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_two_le`, `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_le` |
| Lemma 2.5 (ll. 233–246) | `PaperLib.Geometry.Complex.SubspaceHyperplaneRestriction` | `Nat.macaulayStaircase`, `Nat.macaulayLowerDual_macaulayStaircase_of_le`, `Nat.macaulayLowerDual_macaulayStaircase_of_eq` |
| Proposition 2.6 (ll. 248–262) | `PaperLib.Geometry.Complex.SubspaceHyperplaneRestriction`, `OrthogonalRational.lean` | `Projectivization.glSubspace_spanProjDim_ge_isOpen_and_dense`, `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_ge_macaulayStaircase` |
| Theorem 2.7 (ll. 266–395) | `OrthogonalRational.lean` | `Papers.arxiv_2112_11655.RationalMap.degenerateGap_param_bounds`, `Papers.arxiv_2112_11655.RationalMap.degenerateGap_comb_lower_bound`, `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal`, `Papers.arxiv_2112_11655.RationalMap.not_linearIndependent_of_isOrthogonal`, `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal_canonical`, `Papers.arxiv_2112_11655.RationalMap.gap_thm_witness` |
| Theorem 2.8 (ll. 399–453) | `GeneralizedSOS.lean` | `Papers.arxiv_2112_11655.bihomogeneousSOSBound`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous`, `Papers.arxiv_2112_11655.hermitianRank_mul_gap_of_isBihomogeneous_signature` |
