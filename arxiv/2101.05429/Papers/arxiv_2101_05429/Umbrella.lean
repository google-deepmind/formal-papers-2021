module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Some new symmetric
   Hadamard matrices", arXiv:2101.05429 (v2), https://arxiv.org/abs/2101.05429, DOI:
   https://doi.org/10.31799/1684-8853-2022-2-2-10. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05429.Basic
public import Papers.arxiv_2101_05429.Propus
public import Papers.arxiv_2101_05429.Orders508And764
public import Papers.arxiv_2101_05429.SmallOrders55To59
public import Papers.arxiv_2101_05429.SmallOrders61To63

/-!
# Formalization of *"Some new symmetric Hadamard matrices"* (`arXiv:2101.05429v2`)

Root umbrella module re-exporting all definitions, constructions, and theorems from Dragomir Ž.
Đoković, *"Some new symmetric Hadamard matrices"* (`arXiv:2101.05429v2`), formalized in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2101_05429.Basic`: Section 1 4-block difference families, counting identity,
  Goethals–Seidel parameter sets and difference families, complementation invariance, `G`-invariant
  matrices, reverse-identity involution `R`, `{±1}`-incidence matrices, and the Goethals–Seidel
  Hadamard and skew-Hadamard theorems.
- `Papers.arxiv_2101_05429.Propus`: Section 1, 2, and 4 propus parameter sets, normalized and
  exceptional PPSs, propus difference families, the propus array `PA` and symmetric Hadamard
  theorem, symmetry symbols `(abc)`, multiplier subgroup orbit unions, half-range compression `X'`
  with unique skew/symmetric reconstruction, Conjecture 1 (`PropusExistenceConjecture`), and
  computable histogram verification on `ZMod v`.
- `Papers.arxiv_2101_05429.Orders508And764`: Section 2 explicit multiplier-orbit PDFs for
  `v = 127` (`H = {1, 19, 107}`, 5 pairwise distinct PDFs) and `v = 191`
  (`H = {1, 39, 49, 109, 184}`), yielding symmetric Hadamard matrices of orders `508` and `764`.
- `Papers.arxiv_2101_05429.SmallOrders55To59`: Section 4 Example 1 (`v = 55`, `k₁ = 27`), all 24
  explicit PDFs for `v ∈ {55, 57, 59}`, symmetric Hadamard matrix of order `236`, and exhaustive
  verification of Conjecture 1 at `v = 55, 57, 59`.
- `Papers.arxiv_2101_05429.SmallOrders61To63`: Section 4 all 22 explicit PDFs for `v ∈ {61, 63}`,
  dual `(**s)` swap for `(61; 25, 30, 30, 25; 49)`, and exhaustive verification of Conjecture 1 at
  `v = 61, 63`.
-/

namespace Papers.arxiv_2101_05429

@[expose] public section

/-- **Section 4 summary theorem**: Conjecture 1 (`PropusExistenceConjectureAt v`) holds for every
odd integer `v` in the range `53 < v ≤ 63` (namely `v ∈ {55, 57, 59, 61, 63}`). -/
theorem propusExistenceConjecture_53_lt_le_63 (v : ℕ) [NeZero v]
    (hv_odd : Odd v) (hv_gt : 53 < v) (hv_le : v ≤ 63) :
    PropusExistenceConjectureAt v := by
  have hv_cases : v = 55 ∨ v = 57 ∨ v = 59 ∨ v = 61 ∨ v = 63 := by
    rcases hv_odd with ⟨m, rfl⟩
    omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl
  · exact propusExistenceConjectureAt_55
  · exact propusExistenceConjectureAt_57
  · exact propusExistenceConjectureAt_59
  · exact propusExistenceConjectureAt_61
  · exact propusExistenceConjectureAt_63

end

end Papers.arxiv_2101_05429
