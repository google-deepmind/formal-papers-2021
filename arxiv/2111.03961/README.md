# `arxiv-2111.03961`: *The Complex Plank Problem, Revisited*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Oscar Ortega-Moreno, *The complex plank problem, revisited*
([arXiv:2111.03961](https://arxiv.org/abs/2111.03961); *Discrete & Computational Geometry*, 2022;
DOI `10.1007/s00454-022-00423-7`) from `main.tex`.

## Source & Attribution

- **Title**: *The complex plank problem, revisited*
- **Author(s)**: Oscar Ortega-Moreno
- **Source**: [https://arxiv.org/abs/2111.03961](https://arxiv.org/abs/2111.03961) (latest arXiv record: [`arXiv:2111.03961v2`](https://arxiv.org/abs/2111.03961v2), 2021-12-02)
- **Copyright**: Copyright © 2021 Oscar Ortega-Moreno (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2111_03961.lean` and `Papers/arxiv_2111_03961/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Proof Approach

- **Independent proof of the complex plank theorem**: `ComplexPlank.lean` does **not** import
  `PaperLib.Geometry.Convex.Plank.ComplexHilbertPlank` (which uses a polynomial argument);
  instead it formalizes Ortega-Moreno's weighted Lagrange-multiplier and subharmonic maximum
  principle proof end-to-end over `PaperLib.Geometry.Complex.KobayashiHyperbolicity`.

## Architecture & Inner-Product Convention

- `BanachPlank.lean`: Unnormalized finite and countable (`ENNReal` and summable real) forms of
  Keith Ball's real Banach plank theorem over `PaperLib.Geometry.Convex.Plank.BanachPlank`,
  non-overlapping parallel-plank sharpness (`closedBall c r` and equal-width unit-ball
  partitions), and five infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses.
- `Maximizers.lean`: Formalization (under standard Lean axioms) in arbitrary `[InnerProductSpace ℂ H]` (without
  finite dimensionality or completeness) of hyperplane avoidance, non-vanishing on product
  maximizers, the equal-weight Lagrange multiplier equation (Eq. (1)), the equal-weight
  maximizer lower bound (`1 / √n ≤ ‖⟪v k, u⟫_ℂ‖`), the weighted Lagrange multiplier identity,
  and two joint non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.
- `ComplexPlank.lean`: Subharmonic lower bound for weighted maximizers via
  `Complex.IsLocSubMeanValue` on a perforated disc avoiding zeroes of the logarithmic factor sum,
  compactness maximizers on the finite-dimensional span, Ball's complex plank theorem in
  $\mathbb{C}^d$ and arbitrary complex inner product spaces (equal-sum `= 1`, subunit `≤ 1`,
  strict `< 1`, and unnormalized `StrongDual ℂ H` covering forms), orthonormal sharpness, and
  joint witnesses on $\mathbb{C}^2$ and $\ell^2(\mathbb{N}, \mathbb{C})$.

> **Inner-product linearity convention**: Ortega-Moreno's `.tex` denotes $\langle x, y \rangle$ as
> linear in the first argument and conjugate-linear in the second argument, whereas Mathlib's
> `InnerProductSpace ℂ H` makes `⟪x, y⟫_ℂ` conjugate-linear in the first argument and linear in
> the second (`⟨v_k, u⟩_OM = ⟪u, v k⟫_ℂ`). Hence `|⟨v_k, u⟩_OM| = ‖⟪v k, u⟫_ℂ‖`, while the
> Lagrange multiplier equation takes the exact matching form
> `u = ∑ k, ((t k ^ 2 : ℂ) / ⟪u, v k⟫_ℂ) • v k`.

## Source Correspondence

| Source location (`main.tex`) | Content | Lean declarations (in `Papers.arxiv_2111_03961`) | Module |
|:--- |:--- |:--- |:--- |
| Abstract (`line 39`) | Ball's complex plank theorem in $\mathbb{C}^d$ (`∑ t_k^2 = 1`) | `EuclideanSpace.exists_unit_norm_forall_le_norm_inner_complex`, `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_eq_one` | `ComplexPlank` |
| Theorem (`lines 50–52`) | Keith Ball's real Banach plank theorem (`[Ball1991]`) | `NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall`, `NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall`, `NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall` | `BanachPlank` |
| Sharpness remark (`line 55`) | Non-overlapping parallel planks covering a ball (`∑ w_k = r`) | `NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum`, `NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks` | `BanachPlank` |
| Covering & optimality (`line 55`) | Origin-symmetric complex plank covering & `∑ t_k^2 ≥ 1` optimality | `InnerProductSpace.exists_unit_norm_forall_le_norm_inner_of_sum_sq_le_one`, `InnerProductSpace.exists_unit_norm_forall_lt_norm_inner_of_sum_sq_lt_one`, `InnerProductSpace.one_le_sum_sq_of_closedCovers_closedBall_via_max`, `InnerProductSpace.one_le_sum_sq_div_norm_of_closedCovers_closedBall`, `EuclideanSpace.closedCovers_closedBall_orthonormal_complex`, `EuclideanSpace.not_exists_unit_norm_orthonormal_gt_one` | `ComplexPlank` |
| Historical remarks (`lines 54–56`) | Bang (1951), Tarski plank problem, Fejes Tóth zone theorem (`[Fejes1973]`, `[JP2017]`, `[OM2021]`, `[Zhao2021]`) | Already formalized in Layer 3 (`Convex.Plank.two_mul_le_totalWidth_of_closedCovers_closedBall`, `ConvexBody.minimalWidth_le_totalWidth_of_closedCovers`, `InnerProductSpace.exists_unit_abs_inner_ge_sin_pi_div_two_mul`) | Layer 3 (`PaperLib.Geometry.Convex.Plank.{Basic,TarskiBang,RealHilbertZone}`) |
| Lemma (Eq. (1), `lines 59–64`) | Equal-weight Lagrange multiplier equation | `InnerProductSpace.eq_inv_sum_of_isMaxOn_prod_norm_inner` | `Maximizers` |
| Compactness (`line 66`) | Unit-sphere product maximizer existence & general-`H` span reduction | `InnerProductSpace.exists_isMaxOn_prod_norm_inner_of_finiteDimensional`, `InnerProductSpace.exists_isMaxOn_prod_norm_inner_rpow_of_finiteDimensional`, `InnerProductSpace.exists_unit_norm_forall_inv_sqrt_le_norm_inner` | `ComplexPlank` |
| Theorem (`lines 68–86`) & remark (`line 71`) | Hyperplane avoidance, non-vanishing, and `1/√n ≤ ‖⟪v k, u⟫_ℂ‖` | `InnerProductSpace.exists_unit_norm_forall_inner_ne_zero`, `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner`, `InnerProductSpace.inv_sqrt_le_norm_inner_of_isMaxOn_prod_norm_inner` | `Maximizers` |
| Weighted Lemma (`lines 92–97`) | Weighted Lagrange multiplier equation (`t_k > 0`, `∑ t_k^2 = 1`) | `InnerProductSpace.inner_ne_zero_of_isMaxOn_prod_norm_inner_rpow`, `InnerProductSpace.eq_weighted_sum_of_isMaxOn_prod_norm_inner_rpow` | `Maximizers` |
| Weighted proof (`lines 90, 98–102`) | Weighted maximizer lower bound `t_k ≤ ‖⟪v k, u⟫_ℂ‖` via subharmonicity | `InnerProductSpace.le_norm_inner_of_isMaxOn_prod_norm_inner_rpow` | `ComplexPlank` |
| Witnesses | Joint intended-domain non-vacuity (`ℓ²(ℕ, ℝ)`, `ℂ²`, `ℓ²(ℕ, ℂ)`) | `NormedSpace.exists_*_l2`, `InnerProductSpace.isMaxOn_*_finTwo`, `InnerProductSpace.exists_complexPlank_*` | `BanachPlank`, `Maximizers`, `ComplexPlank` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2111_03961
  Papers/arxiv_2111_03961/BanachPlank.lean \
  Papers/arxiv_2111_03961/Maximizers.lean \
  Papers/arxiv_2111_03961/ComplexPlank.lean
```
