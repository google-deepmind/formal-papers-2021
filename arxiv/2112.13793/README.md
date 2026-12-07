# Formalization of `arxiv-2112.13793`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Pavel Gubkin, *On unique tensor rank decomposition of 3-tensors*,
`main.tex`
(`arXiv:2112.13793`, `arXiv:2112.13793v1`, submitted 2021-12-27).

---

### Discrepancy 1: Field-size restriction in Section 1 Remark on Condition W

1. **Source location**: `main.tex`, Section 1 (`Introduction`),
   Remark 2, lines 172–174 (`arXiv:2112.13793v1`):
   *"The theorem holds true if we demand Condition U (eq. (1)) not for all $\alpha\in F^n$, but only for
   $\alpha$ such that $\alpha = (\eta(x_1),\ldots,\eta(x_n))$ for some linear functional
   $\eta \in \mathcal{X}^*$. In other words, following the notations from [lovitz2021], the
   theorem holds with Condition U replaced by condition W."*
2. **Mathematical counterexample**:
   Over a finite field $\mathbb{F}$ with $|\mathbb{F}| < n - d + 2$ (where
   $d = \dim \langle x_i \mid i \in [n] \rangle$), Condition W does not necessarily force every
   $(n - d + 2)$-element subset of $\{y_i\}$ or $\{z_i\}$ to be linearly independent (used in Section 2
   at lines 346–349 and 366–368), because a linear combination $\eta_j + b \eta_k$ need not avoid
   vanishing on all vectors $x_i$ ($i \in J_j \cup J_k$).
   Concretely, take $\mathbb{F} = \mathbb{F}_2$ ($|\mathbb{F}_2| = 2 < 3 = n - d + 2$), $n = 3$,
   $d = 2$, $\mathcal{X} = \mathcal{Y} = \mathcal{Z} = \mathbb{F}_2^2$, and
   $$x_i = y_i = z_i \quad \text{with} \quad x_1 = e_0,\quad x_2 = e_1,\quad x_3 = e_0 + e_1.$$
   Here every $x_i \neq 0$ and no two $x_i, x_j$ are parallel. For every nonzero linear functional
   $\eta \in (\mathbb{F}_2^2)^*$, $\eta$ vanishes on exactly one of $\{e_0, e_1, e_0 + e_1\}$, so
   $\omega(\eta(x)) = 2$ and
   $$\mathrm{rank}\Bigl(\sum_{i=1}^3 \eta(x_i)\, y_i \otimes z_i\Bigr) = 2 = \min(\omega(\eta(x)),\, 3 - 2 + 2),$$
   establishing Condition W. However, Condition U fails at $\alpha = (1, 1, 1)$ (where
   $e_0 \otimes e_0 + e_1 \otimes e_1 + (e_0 + e_1) \otimes (e_0 + e_1) = e_0 \otimes e_1 + e_1 \otimes e_0$
   has rank $2 < 3$), and the 3-tensor $\theta = \sum_{i=1}^3 x_i \otimes y_i \otimes z_i$ admits
   the distinct rank-3 decomposition
   $$\theta = e_0 \otimes e_1 \otimes (e_0 + e_1) + e_1 \otimes (e_0 + e_1) \otimes e_0 + (e_0 + e_1) \otimes e_0 \otimes e_1.$$
3. **Compiling Lean counterexample** ([`FieldDependence.lean`](Papers/arxiv_2112_13793/FieldDependence.lean)):
   - `Papers.arxiv_2112_13793.isConditionW_not_isUnique_zmod2`: constructs the explicit
     $n = 3$, $d = 2$ witness over `ZMod 2`, verifies mode-`0` nonvanishing, pairwise
     non-parallelism, `finrank = 2`, and `Papers.arxiv_2112_13793.IsConditionW`, proves
     `¬ Papers.arxiv_2112_13793.IsConditionU`, exhibits the second decomposition `y` in
     `PiTensorProduct.puncturedSegreCone` summing to the same tensor, and proves
     `¬ PiTensorProduct.IsUniqueTensorRankDecomp`.
4. **Sharp amended statements** ([`MainTheorem.lean`](Papers/arxiv_2112_13793/MainTheorem.lean)):
   - `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_of_isConditionW`: proves unique tensor
     rank decomposition under `Papers.arxiv_2112_13793.IsConditionW` together with the sharp
     field-size guard
     `Infinite K ∨ n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 ≤ Nat.card K`
     (which holds automatically whenever `K` is infinite or `n = d`).
   - `Papers.arxiv_2112_13793.tensorRank_eq_of_isConditionW`: proves
     `PiTensorProduct.tensorRank K V (∑ i, ⨂ₜ[K] j, x i j) = n` under the same hypotheses.

### Note 2: Nonvanishing convention in Section 2 Lemma 3

- **Source location**: `main.tex`, Section 2, Lemma 3 (citing Landsberg 2012, Lemma 12.5.3.5), lines 180–202.
- **Clarification**: Lemma 3 assumes that $x_i$ and $x_j$ are not parallel for any two distinct indices $i, j$, without explicitly writing $x_i \ne 0$ (unlike Theorem 1). Whenever $2 \le n$, nonvanishing $\forall i, x_i \ne 0$ follows automatically from pairwise non-parallelism (`x i ∉ Submodule.span K {x j}`), as proved in `Papers.arxiv_2112_13793.exists_perm_smul_of_hyperplane_card_le_of_two_le`. In the degenerate case $n = d = 1$ (where pairwise non-parallelism over distinct indices is vacuous), `Papers.arxiv_2112_13793.exists_perm_smul_of_hyperplane_card_le` includes the standard standing assumption `∀ i, x i ≠ 0`.

## Source & Attribution

- **Title**: *On unique tensor rank decomposition of 3-tensors*
- **Author(s)**: Pavel Gubkin
- **Copyright**: Copyright © 2021 Pavel Gubkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13793 (`arXiv:2112.13793`, `arXiv:2112.13793v1`,
  submitted 2021-12-27; arXiv math.CO (2021); compiled source at
  `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv-2112.13793.lean`, `Papers/arxiv-2112.13793/*.lean`) and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Overview

This formalization covers all compiled mathematical definitions, lemmas, theorems, examples, and
statements of Pavel Gubkin's *On unique tensor rank decomposition of 3-tensors*
(`arXiv:2112.13793v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`
only; zero `sorry`, zero custom axioms or megatheorems), stated in `namespace Papers.arxiv_2112_13793`
on canonical `Mathlib`, `TauCeti`, and `PaperLib` tensor-product carriers (`PiTensorProduct`,
`PiTensorProduct.tensorRank`, `PiTensorProduct.IsUniqueTensorRankDecomp`,
`TensorProduct.tmulRank`, and `Module.kruskalRank`) over an arbitrary field `K` and
arbitrary-dimensional `K`-vector spaces.

It also documents and resolves a statement discrepancy in the Section 1 Remark (`main.tex:172-174`)
on Condition W over small finite fields (`|K| < n - d₀ + 2`) by supplying an explicit `ZMod 2`
counterexample and the sharp field-size-guarded repair (`Infinite K ∨ n - d₀ + 2 ≤ Nat.card K`);
see `## Formalization Notes`.

## Module Structure

| Module | LOC | Source Sections & Labels | Key Formalized Results |
| --- | ---: | --- | --- |
| [`Papers/arxiv-2112.13793.lean`](Papers/arxiv_2112_13793/) | 112 | Umbrella re-export | Root module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2112_13793/Defs.lean) | 773 | §1 (Condition U eq. (1), Remark 2, lines 154–174) & §2 (contraction eq. (2)) | `IsConditionU`, `IsConditionW`, mode-`1`/`2` nonvanishing, Kruskal-rank & `V 1 ⊗ V 2` independence bounds, `contractSlot0`/`contractSlot1`, mode-`0` span/support bounds, and `ℚ` witnesses |
| [`HyperplaneLemma.lean`](Papers/arxiv_2112_13793/HyperplaneLemma.lean) | 684 | §2 (Lemma 3, lines 180–202) | `exists_perm_smul_of_hyperplane_card_le` via downward subspace-dimension induction, `2 ≤ n` specialization, `exists_perm_smul_of_dual_support_le`, and `n = 4, d = 3` `ℚ` witness |
| [`ModeZeroBasis.lean`](Papers/arxiv_2112_13793/ModeZeroBasis.lean) | 437 | §2 (Step 1 `(♡)` & projector/basis setup, lines 269–350) | `exists_aligned_decomp_of_isConditionW`, `span_eq_and_linearIndepOn_of_sum_tmul_eq`, `exists_mode0_basis_decomp`, `mode0Support`, and `card_mode0Support_union_le` |
| [`FactorAlignment.lean`](Papers/arxiv_2112_13793/FactorAlignment.lean) | 598 | §2 (Step 2 pairwise alignment, lines 347–377) | `aligned_tmul_eq_of_isConditionW` and `isUniqueTensorRankDecomp_of_mode0Decomp` |
| [`MainTheorem.lean`](Papers/arxiv_2112_13793/MainTheorem.lean) | 494 | §§1–2 (Theorem 1, lines 162–171, 265–377; repaired Remark 2, lines 172–174) | `isUniqueTensorRankDecomp_of_isConditionU`, `tensorRank_eq_of_isConditionU`, `exists_perm_tprod_eq_of_isConditionU`, three-space specializations, sharp Condition W theorem `isUniqueTensorRankDecomp_of_isConditionW`, and `n = 4 > d = 3` `ℚ` witness |
| [`NecessaryCondition.lean`](Papers/arxiv_2112_13793/NecessaryCondition.lean) | 399 | §3 (Statement 4, lines 410–437) | Exact `d₀ = n` equivalence `isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq`, `tensorRank_and_isUnique_iff_isConditionU_of_finrank_eq`, and three-space specialization |
| [`FieldDependence.lean`](Papers/arxiv_2112_13793/FieldDependence.lean) | 703 | §3 (eqs. (4)–(6), lines 385–408) & §1 Remark 2 formalization note | `ZMod 2` vs `GaloisField 2 2` field-dependence example and `isConditionW_not_isUnique_zmod2` counterexample |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_13793
lake exe axioms --module Papers.arxiv_2112_13793
```
