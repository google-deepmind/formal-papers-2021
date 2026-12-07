module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enhui Shi, Hui Xu, "A dynamical argument
   for a Ramsey property", arXiv:2104.02358, https://arxiv.org/abs/2104.02358. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Topological.ExpansiveActionExt
public import PaperLib.Topology.Dimension.HausdorffDimension
public import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Diameter Covering Numbers, Maximal Separated Cardinalities, and Sharp Sandwich

This module develops the compact-space diameter covering, maximal $\varepsilon$-separated
cardinality, and sharp sandwich foundations of Enhui Shi and Hui Xu, *A dynamical argument for a
Ramsey property* (`arXiv:2104.02358v3`):

1. **Compact-space diameter covering APIs (`Metric.diamCoveringNumber`)**: specializing
   `Metric.HasDiamCover` and `Metric.diamCoveringNumber ε (Set.univ : Set X)` to compact
   pseudometric spaces with finite-cover attainment, threshold equivalence, antitonicity, and
   positivity on nonempty spaces.
2. **Maximal $\varepsilon$-separated cardinalities (`separatedPackingNumber`, `maxSeparatedCard`)**:
   maximum cardinalities of $\varepsilon$-separated subsets (`Metric.IsSeparatedBy`), pigeonhole
   finiteness, $S(\varepsilon) \le N(\varepsilon / 2)$, antitonicity, and attainment by an
   inclusion-maximal $\varepsilon$-separated `Finset`.
3. **Sharp two-sided sandwich and infinite-dimensional counterexample**: every inclusion-maximal
   $\varepsilon$-separated set $E$ in a compact pseudometric space satisfies
   $N(2\varepsilon) \le |E| \le S(\varepsilon) \le N(\varepsilon / 2)$, while `UnitAddTorus ℕ`
   ($\dim(\mathbb{T}^{\mathbb{N}}) = \infty$) admits a compatible metric with
   $S(7/20) = 2 < 3 = N(7/20)$.

## Main declarations

- `Papers.arxiv_2104_02358.exists_fin_cover_univ_diam_le`,
  `Papers.arxiv_2104_02358.diamCoveringNumber_univ_le_iff`,
  `Papers.arxiv_2104_02358.diamCoveringNumber_univ_anti`,
  `Papers.arxiv_2104_02358.one_le_diamCoveringNumber_univ`.
- `Papers.arxiv_2104_02358.separatedPackingNumber`,
  `Papers.arxiv_2104_02358.maxSeparatedCard`,
  `Papers.arxiv_2104_02358.separatedPackingNumber_anti`,
  `Papers.arxiv_2104_02358.isSeparatedBy_finite_of_compactSpace`,
  `Papers.arxiv_2104_02358.isSeparatedBy_ncard_le_diamCoveringNumber_half`,
  `Papers.arxiv_2104_02358.separatedPackingNumber_univ_lt_top`,
  `Papers.arxiv_2104_02358.coe_maxSeparatedCard_eq_separatedPackingNumber`,
  `Papers.arxiv_2104_02358.isSeparatedBy_ncard_le_maxSeparatedCard`,
  `Papers.arxiv_2104_02358.isSeparatedBy_card_le_maxSeparatedCard`,
  `Papers.arxiv_2104_02358.maxSeparatedCard_anti`,
  `Papers.arxiv_2104_02358.one_le_maxSeparatedCard`,
  `Papers.arxiv_2104_02358.exists_maximal_finset_card_eq_maxSeparatedCard`.
- `Papers.arxiv_2104_02358.diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy`,
  `Papers.arxiv_2104_02358.diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half`,
  `Papers.arxiv_2104_02358.pentagonCounterexampleMetricSpace`,
  `Papers.arxiv_2104_02358.maxSeparatedCard_pentagonCounterexample`,
  `Papers.arxiv_2104_02358.diamCoveringNumber_pentagonCounterexample`,
  `Papers.arxiv_2104_02358.pentagonCounterexample_not_diamCoveringNumber_le_maxSeparatedCard`.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Section 1 (lines 144–148): `exists_fin_cover_univ_diam_le`, `diamCoveringNumber_univ_le_iff`.
- Section 1 (line 150): `separatedPackingNumber`, `maxSeparatedCard`,
  `exists_maximal_finset_card_eq_maxSeparatedCard`,
  `diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy`,
  `diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half`.

## Formalization Notes

- Section 1, line 150 states $N(\varepsilon) \le S(\varepsilon) \le N(\varepsilon / 2)$ where
  $N(\varepsilon)$ (line 144) is the minimal number of subsets of *diameter* at most $\varepsilon$
  covering $X$ (`Metric.diamCoveringNumber ε (Set.univ : Set X)`). Because closed balls of radius
  $\varepsilon$ around an inclusion-maximal $\varepsilon$-separated set have diameter at most
  $2\varepsilon$, the sharp inequality for diameter covering numbers is
  $N(2\varepsilon) \le |E| \le S(\varepsilon) \le N(\varepsilon / 2)$
  (`diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy`,
  `diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half`). On `UnitAddTorus ℕ` equipped with
  `pentagonCounterexampleMetricSpace`, $\varepsilon = 7/20$ satisfies $S(7/20) = 2 < 3 = N(7/20)$
  (`pentagonCounterexample_not_diamCoveringNumber_le_maxSeparatedCard`).
-/

public section

namespace Papers.arxiv_2104_02358

open Bornology Filter Metric Set Topology UnitAddTorus
open scoped ENNReal NNReal Topology Uniformity

/-! ### 1. Diameter Covering Numbers on Compact Spaces -/

section DiamCoveringCompact
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Attainment of `Metric.diamCoveringNumber ε (Set.univ : Set X)` on a compact pseudometric space
(`ε > 0`). -/
theorem exists_fin_cover_univ_diam_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Fin (diamCoveringNumber ε (Set.univ : Set X)) → Set X,
      (⋃ i, C i) = Set.univ ∧ ∀ i, Metric.diam (C i) ≤ ε := by
  rcases hasDiamCover_iff.mp (hasDiamCover_diamCoveringNumber_of_totallyBounded
      (K := (Set.univ : Set X)) isCompact_univ.totallyBounded hε) with
    ⟨C, hcov, hdiam⟩
  exact ⟨C, univ_subset_iff.mp hcov, fun i ↦ (hdiam i).2⟩

/-- Threshold characterization of `Metric.diamCoveringNumber ε (Set.univ : Set X)` on a compact
pseudometric space (`ε > 0`). -/
@[simp, grind =]
theorem diamCoveringNumber_univ_le_iff {ε : ℝ} {m : ℕ} (hε : 0 < ε) :
    diamCoveringNumber ε (Set.univ : Set X) ≤ m ↔
      ∃ C : Fin m → Set X, (⋃ i, C i) = Set.univ ∧ ∀ i, Metric.diam (C i) ≤ ε := by
  refine ⟨fun hle ↦ ?_, fun ⟨C, hcov, hdiam⟩ ↦
    diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_iff.mpr ⟨C, hcov.symm.subset,
      fun i ↦ ⟨isCompact_univ.isBounded.subset (subset_univ (C i)), hdiam i⟩⟩)⟩
  obtain ⟨C₀, hcov₀, hdiam₀⟩ := exists_fin_cover_univ_diam_le (X := X) hε
  refine ⟨fun i ↦ if h : i.1 < diamCoveringNumber ε (Set.univ : Set X) then C₀ ⟨i.1, h⟩ else ∅,
    eq_univ_of_forall fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov₀.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hle⟩, by simpa [j.2] using hj⟩
  · dsimp only; split_ifs with h
    exacts [hdiam₀ ⟨i.1, h⟩, by simp [hε.le]]

/-- Antitonicity of `Metric.diamCoveringNumber · (Set.univ : Set X)` on a compact pseudometric
space (`0 < ε₁ ≤ ε₂`). -/
theorem diamCoveringNumber_univ_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    diamCoveringNumber ε₂ (Set.univ : Set X) ≤ diamCoveringNumber ε₁ (Set.univ : Set X) :=
  diamCoveringNumber_le_of_hasDiamCover <|
    (hasDiamCover_diamCoveringNumber_of_totallyBounded isCompact_univ.totallyBounded hε₁).mono_scale
      h

/-- On a nonempty compact pseudometric space, `1 ≤ diamCoveringNumber ε (Set.univ : Set X)` for
every `ε > 0`. -/
theorem one_le_diamCoveringNumber_univ [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    1 ≤ diamCoveringNumber ε (Set.univ : Set X) := by
  by_contra! hlt
  obtain ⟨C, hcov, -⟩ := (diamCoveringNumber_univ_le_iff (X := X) hε).mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨i, -⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  exact Fin.elim0 i

end DiamCoveringCompact

/-! ### 2. Maximal `ε`-Separated Cardinalities -/

section SeparatedPackingDefs

/-- Extended supremum cardinality in `ℕ∞` of `ε`-separated subsets (`Metric.IsSeparatedBy ε`)
contained in `A ⊆ X`. -/
noncomputable def separatedPackingNumber {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (A : Set X) :
    ℕ∞ := ⨆ (E : Set X) (_ : E ⊆ A) (_ : Metric.IsSeparatedBy ε E), E.encard

/-- Maximum cardinality of an `ε`-separated subset of `X`, defined as
`(separatedPackingNumber ε (Set.univ : Set X)).toNat`. -/
noncomputable def maxSeparatedCard (ε : ℝ) (X : Type*) [PseudoMetricSpace X] : ℕ :=
  (separatedPackingNumber ε (Set.univ : Set X)).toNat

lemma separatedPackingNumber_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (A : Set X) :
    separatedPackingNumber ε A =
      ⨆ (E : Set X) (_ : E ⊆ A) (_ : Metric.IsSeparatedBy ε E), E.encard := by rfl

lemma maxSeparatedCard_def (ε : ℝ) (X : Type*) [PseudoMetricSpace X] :
    maxSeparatedCard ε X = (separatedPackingNumber ε (Set.univ : Set X)).toNat := by rfl

variable {X : Type*} [PseudoMetricSpace X]

/-- Antitonicity of `separatedPackingNumber` in the separation threshold `ε`. -/
theorem separatedPackingNumber_anti {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (A : Set X) :
    separatedPackingNumber ε₂ A ≤ separatedPackingNumber ε₁ A :=
  iSup₂_le fun E hEA ↦ iSup_le fun hsep ↦
    le_iSup₂_of_le E hEA (le_iSup_of_le (hsep.anti h) le_rfl)

end SeparatedPackingDefs

section SeparatedPackingCompact
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

private lemma exists_injective_to_diamCoveringNumber_half {ε : ℝ} {E : Set X}
    (hE : IsSeparatedBy ε E) (hε : 0 < ε) :
    ∃ f : E → Fin (diamCoveringNumber (ε / 2) (Set.univ : Set X)), Function.Injective f := by
  obtain ⟨C, hcov, hdiam⟩ := exists_fin_cover_univ_diam_le (X := X) (half_pos hε)
  choose f hf using fun x : E ↦ mem_iUnion.mp (hcov.symm ▸ mem_univ x.1)
  refine ⟨f, fun x y hxy ↦ ?_⟩; by_contra hne
  have hsep := isSeparatedBy_iff.mp hE x.1 x.2 y.1 y.2 (Subtype.val_injective.ne hne)
  linarith [(dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ (C (f x)))) (hf x)
    (hxy ▸ hf y)).trans (hdiam (f x))]

/-- On a compact pseudometric space, every `ε`-separated subset with `ε > 0` is finite. -/
theorem isSeparatedBy_finite_of_compactSpace {ε : ℝ} {E : Set X} (hE : IsSeparatedBy ε E)
    (hε : 0 < ε) : E.Finite := by
  obtain ⟨f, hf⟩ := exists_injective_to_diamCoveringNumber_half hE hε
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Pigeonhole bound: on a compact pseudometric space, any `ε`-separated subset `E` (`ε > 0`) has
cardinality `E.ncard ≤ diamCoveringNumber (ε / 2) (Set.univ : Set X)`. -/
theorem isSeparatedBy_ncard_le_diamCoveringNumber_half {ε : ℝ} {E : Set X}
    (hE : IsSeparatedBy ε E) (hε : 0 < ε) :
    E.ncard ≤ diamCoveringNumber (ε / 2) (Set.univ : Set X) := by
  obtain ⟨f, hf⟩ := exists_injective_to_diamCoveringNumber_half hE hε
  apply ENat.natCast_le_natCast.mp
  rw [(isSeparatedBy_finite_of_compactSpace hE hε).cast_ncard_eq]
  have henc_eq : E.encard = (Set.univ : Set E).encard := by
    rw [← Subtype.val_injective.injOn.encard_image, Subtype.coe_image_univ]
  have henc_le : (Set.univ : Set E).encard ≤
      (Set.univ : Set (Fin (diamCoveringNumber (ε / 2) (Set.univ : Set X)))).encard := by
    rw [← hf.injOn.encard_image]; exact encard_le_encard (subset_univ _)
  exact (henc_eq.trans_le henc_le).trans_eq (by simp)

/-- On a compact pseudometric space, `separatedPackingNumber ε Set.univ < ⊤` for every `ε > 0`. -/
theorem separatedPackingNumber_univ_lt_top {ε : ℝ} (hε : 0 < ε) :
    separatedPackingNumber ε (Set.univ : Set X) < ⊤ := by
  refine (iSup₂_le fun E _ ↦ iSup_le fun hE ↦ ?_).trans_lt
    (ENat.natCast_lt_top (diamCoveringNumber (ε / 2) (Set.univ : Set X)))
  rw [← (isSeparatedBy_finite_of_compactSpace hE hε).cast_ncard_eq]
  exact ENat.natCast_le_natCast.mpr (isSeparatedBy_ncard_le_diamCoveringNumber_half hE hε)

/-- On a compact pseudometric space (`ε > 0`), casting `maxSeparatedCard ε X` to `ℕ∞` recovers
`separatedPackingNumber ε Set.univ`. -/
@[simp, grind =]
theorem coe_maxSeparatedCard_eq_separatedPackingNumber {ε : ℝ} (hε : 0 < ε) :
    ((maxSeparatedCard ε X : ℕ) : ℕ∞) = separatedPackingNumber ε (Set.univ : Set X) :=
  ENat.natCast_toNat (separatedPackingNumber_univ_lt_top hε).ne

/-- Every `ε`-separated subset `E` (`ε > 0`) of a compact pseudometric space satisfies
`E.ncard ≤ maxSeparatedCard ε X`. -/
theorem isSeparatedBy_ncard_le_maxSeparatedCard {ε : ℝ} {E : Set X} (hE : IsSeparatedBy ε E)
    (hε : 0 < ε) : E.ncard ≤ maxSeparatedCard ε X := by
  apply ENat.natCast_le_natCast.mp
  rw [(isSeparatedBy_finite_of_compactSpace hE hε).cast_ncard_eq,
    coe_maxSeparatedCard_eq_separatedPackingNumber hε]
  exact le_iSup₂_of_le E (subset_univ E) (le_iSup_of_le hE le_rfl)

/-- Every `ε`-separated `V : Finset X` (`ε > 0`) in a compact pseudometric space satisfies
`V.card ≤ maxSeparatedCard ε X`. -/
theorem isSeparatedBy_card_le_maxSeparatedCard {ε : ℝ} {V : Finset X}
    (hV : IsSeparatedBy ε (V : Set X)) (hε : 0 < ε) : V.card ≤ maxSeparatedCard ε X := by
  simpa only [Set.ncard_coe_finset] using isSeparatedBy_ncard_le_maxSeparatedCard hV hε

/-- Antitonicity of `maxSeparatedCard` on a compact pseudometric space (`0 < ε₁ ≤ ε₂`). -/
theorem maxSeparatedCard_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    maxSeparatedCard ε₂ X ≤ maxSeparatedCard ε₁ X := by
  apply ENat.natCast_le_natCast.mp
  rw [coe_maxSeparatedCard_eq_separatedPackingNumber (hε₁.trans_le h),
    coe_maxSeparatedCard_eq_separatedPackingNumber hε₁]
  exact separatedPackingNumber_anti h Set.univ

/-- On a nonempty compact pseudometric space, `1 ≤ maxSeparatedCard ε X` for every `ε > 0`. -/
theorem one_le_maxSeparatedCard [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    1 ≤ maxSeparatedCard ε X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa using isSeparatedBy_ncard_le_maxSeparatedCard
    (IsSeparatedBy.singleton (s := ε) (x := x₀)) hε

/-- Attainment of `maxSeparatedCard` on a compact pseudometric space (`ε > 0`) by an
inclusion-maximal `ε`-separated `Finset X`. -/
theorem exists_maximal_finset_card_eq_maxSeparatedCard {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Finset X, Maximal (fun E : Set X ↦ Metric.IsSeparatedBy ε E) (V : Set X) ∧
      V.card = maxSeparatedCard ε X := by
  have : Nonempty {E : Set X // IsSeparatedBy ε E} := ⟨⟨∅, .empty⟩⟩
  have hsup_eq : (⨆ E : {E : Set X // IsSeparatedBy ε E}, E.1.encard) =
      separatedPackingNumber ε (Set.univ : Set X) := by
    rw [separatedPackingNumber_def, iSup_subtype]; congr 1 with E; simp
  obtain ⟨⟨E, hE⟩, hE_eq⟩ := ENat.exists_eq_iSup_of_lt_top
    (hsup_eq.trans_lt (separatedPackingNumber_univ_lt_top hε))
  have hfin : E.Finite := isSeparatedBy_finite_of_compactSpace hE hε
  let V : Finset X := hfin.toFinset
  have hcoe : (V : Set X) = E := Set.Finite.coe_toFinset hfin
  have hcard : V.card = maxSeparatedCard ε X := ENat.natCast_inj.mp <| by
    rw [coe_maxSeparatedCard_eq_separatedPackingNumber hε, ← hsup_eq, ← hE_eq,
      ← Set.encard_coe_eq_coe_finsetCard, hcoe]
  refine ⟨V, ⟨hcoe ▸ hE, fun E' hE' hsub ↦ ?_⟩, hcard⟩
  have hncard_le : E'.ncard ≤ (V : Set X).ncard := by
    rw [Set.ncard_coe_finset, hcard]; exact isSeparatedBy_ncard_le_maxSeparatedCard hE' hε
  exact (Set.eq_of_subset_of_ncard_le hsub hncard_le
    (isSeparatedBy_finite_of_compactSpace hE' hε)).symm.subset

/-! ### 3. Sharp Diameter-vs-Separation Sandwich -/

/-- Every inclusion-maximal `ε`-separated subset `E` (`ε > 0`) of a compact pseudometric space `X`
is finite and satisfies
`diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ E.ncard ≤ maxSeparatedCard ε X`. -/
theorem diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy {ε : ℝ} {E : Set X}
    (hε : 0 < ε) (hE : Maximal (Metric.IsSeparatedBy ε) E) :
    E.Finite ∧ diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ E.ncard ∧
      E.ncard ≤ maxSeparatedCard ε X := by
  have hfin : E.Finite := isSeparatedBy_finite_of_compactSpace hE.prop hε
  refine ⟨hfin, ?_, isSeparatedBy_ncard_le_maxSeparatedCard hE.prop hε⟩
  let F : Finset X := hfin.toFinset
  have hcard : Fintype.card F = E.ncard := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
  let e : Fin E.ncard ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  rw [diamCoveringNumber_univ_le_iff (mul_pos two_pos hε)]
  refine ⟨fun i ↦ closedBall (e i).1 ε, eq_univ_of_forall fun x ↦ ?_, fun i ↦ diam_closedBall hε.le⟩
  by_cases hxE : x ∈ E
  · exact mem_iUnion.mpr ⟨e.symm ⟨x, (Set.Finite.mem_toFinset hfin).mpr hxE⟩, by simp [hε.le]⟩
  · have hnot_sep : ¬ IsSeparatedBy ε (insert x E) := fun hins ↦ hxE (hE.mem_of_prop_insert hins)
    rw [isSeparatedBy_insert_of_notMem hxE] at hnot_sep; push Not at hnot_sep
    obtain ⟨y, hyE, hlt⟩ := hnot_sep hE.prop
    exact mem_iUnion.mpr ⟨e.symm ⟨y, (Set.Finite.mem_toFinset hfin).mpr hyE⟩, by simpa using hlt.le⟩

/-- Sharp two-sided sandwich on a compact pseudometric space (`ε > 0`):
`diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ maxSeparatedCard ε X ≤
diamCoveringNumber (ε / 2) (Set.univ : Set X)`. -/
theorem diamCoveringNumber_two_mul_le_maxSeparatedCard_and_le_half {ε : ℝ} (hε : 0 < ε) :
    diamCoveringNumber (2 * ε) (Set.univ : Set X) ≤ maxSeparatedCard ε X ∧
      maxSeparatedCard ε X ≤ diamCoveringNumber (ε / 2) (Set.univ : Set X) := by
  obtain ⟨V, hVmax, hVcard⟩ := exists_maximal_finset_card_eq_maxSeparatedCard (X := X) hε
  obtain ⟨-, hlo, -⟩ := diamCoveringNumber_two_mul_le_ncard_of_maximal_isSeparatedBy hε hVmax
  have hhi := isSeparatedBy_ncard_le_diamCoveringNumber_half hVmax.prop hε
  rw [Set.ncard_coe_finset, hVcard] at hlo hhi; exact ⟨hlo, hhi⟩

end SeparatedPackingCompact

/-! ### 4. Infinite-Dimensional Counterexample to `N(ε) ≤ S(ε)` on `UnitAddTorus ℕ` -/

section PentagonCounterexample

/-- Compatible metric on `UnitAddTorus ℕ` whose distance is
`max (dist (x 0) (y 0)) (min (1 / 4) (dist_shiZhou x y))`, witnessing `S(7/20) = 2 < 3 = N(7/20)`
on an infinite-dimensional compact metric space. -/
@[instance_reducible]
noncomputable def pentagonCounterexampleMetricSpace : MetricSpace (UnitAddTorus ℕ) :=
  let s : UnitAddTorus ℕ → UnitAddTorus ℕ → ℝ := @dist (UnitAddTorus ℕ) shiZhouNatMetricSpace.toDist
  let mRaw : MetricSpace (UnitAddTorus ℕ) :=
    { dist x y := max (dist (x 0) (y 0)) (min (1 / 4) (s x y))
      dist_self x := by
        have h0 : s x x = 0 := @dist_self _ shiZhouNatMetricSpace.toPseudoMetricSpace x
        rw [dist_self, h0, min_eq_right (by norm_num), max_self]
      dist_comm x y := by
        dsimp only [s]
        rw [dist_comm (x 0) (y 0), @dist_comm _ shiZhouNatMetricSpace.toPseudoMetricSpace x y]
      dist_triangle x y z := by
        have hs_tri := @dist_triangle _ shiZhouNatMetricSpace.toPseudoMetricSpace x y z
        have hs_xy := @dist_nonneg _ shiZhouNatMetricSpace.toPseudoMetricSpace x y
        have hs_yz := @dist_nonneg _ shiZhouNatMetricSpace.toPseudoMetricSpace y z
        have hmin_tri : min (1 / 4 : ℝ) (s x z) ≤ min (1 / 4) (s x y) + min (1 / 4) (s y z) := by
          rcases le_total (1 / 4 : ℝ) (s x y) with h1 | h1 <;>
            rcases le_total (1 / 4 : ℝ) (s y z) with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2]; linarith [min_le_left (1 / 4 : ℝ) (s x z)]
          · rw [min_eq_left h1, min_eq_right h2]; linarith [min_le_left (1 / 4 : ℝ) (s x z)]
          · rw [min_eq_right h1, min_eq_left h2]; linarith [min_le_left (1 / 4 : ℝ) (s x z)]
          · rw [min_eq_right h1, min_eq_right h2]; linarith [min_le_right (1 / 4 : ℝ) (s x z)]
        exact max_le
          ((dist_triangle (x 0) (y 0) (z 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          (hmin_tri.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      eq_of_dist_eq_zero {x y} h0 := by
        have hs_nn := @dist_nonneg _ shiZhouNatMetricSpace.toPseudoMetricSpace x y
        have hmin0 : min (1 / 4 : ℝ) (s x y) ≤ 0 := (le_max_right _ _).trans h0.le
        refine @eq_of_dist_eq_zero _ shiZhouNatMetricSpace x y ?_
        rcases le_total (1 / 4 : ℝ) (s x y) with hle | hle
        · rw [min_eq_left hle] at hmin0; linarith
        · rw [min_eq_right hle] at hmin0; linarith }
  MetricSpace.replaceUniformity mRaw <| by
    have hB₁ : (𝓤[(inferInstance : UniformSpace (UnitAddTorus ℕ))]).HasBasis (fun δ : ℝ ↦ 0 < δ)
        (fun δ ↦ {p : UnitAddTorus ℕ × UnitAddTorus ℕ | s p.1 p.2 < δ}) :=
      @Metric.uniformity_basis_dist (UnitAddTorus ℕ) shiZhouNatMetricSpace.toPseudoMetricSpace
    have hB₂ := @Metric.uniformity_basis_dist (UnitAddTorus ℕ) mRaw.toPseudoMetricSpace
    refine hB₁.ext hB₂ (fun δ hδ ↦ ?_) (fun ε hε ↦ ?_)
    · refine ⟨min δ (1 / 5), lt_min hδ (by norm_num), fun p hp ↦ ?_⟩
      have hmin_lt : min (1 / 4 : ℝ) (s p.1 p.2) < min δ (1 / 5) := (le_max_right _ _).trans_lt hp
      rcases le_total (1 / 4 : ℝ) (s p.1 p.2) with hle | hle
      · rw [min_eq_left hle] at hmin_lt; linarith [min_le_right δ (1 / 5)]
      · rw [min_eq_right hle] at hmin_lt; exact hmin_lt.trans_le (min_le_left δ (1 / 5))
    · have hball0 : {p : UnitAddCircle × UnitAddCircle | dist p.1 p.2 < ε} ∈ 𝓤 UnitAddCircle :=
        Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun {_ _} h ↦ h⟩
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := hB₁.mem_iff.mp ((Pi.uniformContinuous_proj _ 0) hball0)
      refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun p hp ↦ max_lt (hsub₁ (hp.trans_le (min_le_left δ₁ ε)))
        ((min_le_right _ _).trans_lt (hp.trans_le (min_le_right δ₁ ε)))⟩

/-- `pentagonCounterexampleMetricSpace` induces the standard product uniformity on
`UnitAddTorus ℕ`. -/
theorem pentagonCounterexampleMetricSpace_toUniformSpace :
    pentagonCounterexampleMetricSpace.toUniformSpace =
      (inferInstance : UniformSpace (UnitAddTorus ℕ)) := by rfl

/-- `UnitAddTorus ℕ` is compact under the topology induced by
`pentagonCounterexampleMetricSpace`. -/
theorem compactSpace_pentagonCounterexample :
    @CompactSpace (UnitAddTorus ℕ)
      pentagonCounterexampleMetricSpace.toUniformSpace.toTopologicalSpace := by
  have htop : pentagonCounterexampleMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UnitAddTorus ℕ)) :=
    congrArg (@UniformSpace.toTopologicalSpace (UnitAddTorus ℕ))
      pentagonCounterexampleMetricSpace_toUniformSpace
  exact htop.symm ▸ (inferInstance : CompactSpace (UnitAddTorus ℕ))

/-- Explicit distance formula for `pentagonCounterexampleMetricSpace`. -/
@[simp, grind =]
theorem pentagonCounterexampleMetricSpace_dist_eq (x y : UnitAddTorus ℕ) :
    @dist (UnitAddTorus ℕ) pentagonCounterexampleMetricSpace.toDist x y =
      max (dist (x 0) (y 0))
        (min (1 / 4) (@dist (UnitAddTorus ℕ) shiZhouNatMetricSpace.toDist x y)) := by rfl

private lemma unitAddCircle_dist_coe_le_sub {a b : ℝ} (hab : a ≤ b) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ b - a := by
  rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using round_le (1⁻¹ * (b - a)) 0

private lemma unitAddCircle_dist_coe_le_one_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ 1 + a - b := by
  rw [← AddCircle.coe_add_period (1 : ℝ) a, dist_comm]
  exact (unitAddCircle_dist_coe_le_sub (by linarith)).trans_eq (by ring)

private lemma ordered_triple_not_separated {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1)
    (h1 : (7 / 20 : ℝ) ≤ dist (a : UnitAddCircle) (b : UnitAddCircle))
    (h2 : (7 / 20 : ℝ) ≤ dist (b : UnitAddCircle) (c : UnitAddCircle))
    (h3 : (7 / 20 : ℝ) ≤ dist (a : UnitAddCircle) (c : UnitAddCircle)) : False := by
  linarith [unitAddCircle_dist_coe_le_sub hab, unitAddCircle_dist_coe_le_sub hbc,
    unitAddCircle_dist_coe_le_one_add_sub ha hc]

private lemma not_three_separated_unitAddCircle (u : Fin 3 → UnitAddCircle) :
    ¬ (∀ i j : Fin 3, i ≠ j → (7 / 20 : ℝ) ≤ dist (u i) (u j)) := by
  intro hsep; let e := AddCircle.equivIco (1 : ℝ) 0; let r : Fin 3 → ℝ := fun i ↦ (e (u i)).1
  have hr0 : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ (e (u i)).2.1
  have hr1 : ∀ i : Fin 3, r i ≤ 1 := fun i ↦ by linarith [(e (u i)).2.2]
  have hd : ∀ i j : Fin 3, i ≠ j →
      (7 / 20 : ℝ) ≤ dist (r i : UnitAddCircle) (r j : UnitAddCircle) := fun i j hij ↦ by
    rw [AddCircle.coe_equivIco, AddCircle.coe_equivIco]; exact hsep i j hij
  have d01 := hd 0 1 (by decide); have d10 := hd 1 0 (by decide); have d12 := hd 1 2 (by decide)
  have d21 := hd 2 1 (by decide); have d02 := hd 0 2 (by decide); have d20 := hd 2 0 (by decide)
  rcases le_total (r 0) (r 1) with le01 | le10 <;>
    rcases le_total (r 1) (r 2) with le12 | le21 <;> rcases le_total (r 0) (r 2) with le02 | le20
  exacts [ordered_triple_not_separated (hr0 0) le01 le12 (hr1 2) d01 d12 d02,
    ordered_triple_not_separated (hr0 2) le20 le01 (hr1 1) d20 d01 d21,
    ordered_triple_not_separated (hr0 0) le02 le21 (hr1 1) d02 d21 d01,
    ordered_triple_not_separated (hr0 2) le20 le01 (hr1 1) d20 d01 d21,
    ordered_triple_not_separated (hr0 1) le10 le02 (hr1 2) d10 d02 d12,
    ordered_triple_not_separated (hr0 1) le12 le20 (hr1 0) d12 d20 d10,
    ordered_triple_not_separated (hr0 1) le10 le02 (hr1 2) d10 d02 d12,
    ordered_triple_not_separated (hr0 2) le21 le10 (hr1 0) d21 d10 d20]

private lemma seven_twentieths_le_pentagon_dist_iff {x y : UnitAddTorus ℕ} :
    (7 / 20 : ℝ) ≤ @dist (UnitAddTorus ℕ) pentagonCounterexampleMetricSpace.toDist x y ↔
      (7 / 20 : ℝ) ≤ dist (x 0) (y 0) := by
  rw [pentagonCounterexampleMetricSpace_dist_eq, le_max_iff]
  exact or_iff_left fun _ ↦ by
    linarith [min_le_left (1 / 4 : ℝ) (@dist (UnitAddTorus ℕ) shiZhouNatMetricSpace.toDist x y)]

/-- With respect to `pentagonCounterexampleMetricSpace`, the maximum cardinality of a
`(7 / 20)`-separated subset of `UnitAddTorus ℕ` is `2`. -/
theorem maxSeparatedCard_pentagonCounterexample :
    @maxSeparatedCard (7 / 20) (UnitAddTorus ℕ)
      pentagonCounterexampleMetricSpace.toPseudoMetricSpace = 2 := by
  let _ : MetricSpace (UnitAddTorus ℕ) := pentagonCounterexampleMetricSpace
  let _ : CompactSpace (UnitAddTorus ℕ) := compactSpace_pentagonCounterexample
  have hε : (0 : ℝ) < 7 / 20 := by norm_num
  apply le_antisymm
  · obtain ⟨V, hVmax, hVcard⟩ :=
      exists_maximal_finset_card_eq_maxSeparatedCard (X := UnitAddTorus ℕ) hε
    rw [← hVcard]; by_contra! hgt
    have h3 : 3 ≤ Fintype.card V := by rw [Fintype.card_coe]; omega
    let emb : Fin 3 ↪ V := (Fin.castLEEmb h3).trans (Fintype.equivFin V).symm.toEmbedding
    refine not_three_separated_unitAddCircle (fun i ↦ (emb i).1 0) fun i j hij ↦ ?_
    exact seven_twentieths_le_pentagon_dist_iff.mp (Metric.isSeparatedBy_iff.mp hVmax.prop
      (emb i).1 (emb i).2 (emb j).1 (emb j).2 (Subtype.val_injective.ne (emb.injective.ne hij)))
  · let x₀ : UnitAddTorus ℕ := 0; let x₁ : UnitAddTorus ℕ := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
    have hd01 : dist (x₀ 0) (x₁ 0) = 1 / 2 := by
      change dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2
      rw [dist_zero_left]; simpa using AddCircle.norm_half_period_eq (1 : ℝ)
    have hne : x₀ ≠ x₁ := fun h ↦ by
      have := congrArg (fun z : UnitAddTorus ℕ ↦ dist (x₀ 0) (z 0)) h
      simp only [dist_self] at this; linarith
    have hsep : Metric.IsSeparatedBy (7 / 20) ({x₀, x₁} : Set (UnitAddTorus ℕ)) := by
      rw [Metric.isSeparatedBy_iff]; intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | ha' <;> rcases mem_insert_iff.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · rw [mem_singleton_iff.mp hb', seven_twentieths_le_pentagon_dist_iff, hd01]; norm_num
      · rw [mem_singleton_iff.mp ha', seven_twentieths_le_pentagon_dist_iff, dist_comm, hd01]
        norm_num
      · exact (hab ((mem_singleton_iff.mp ha').trans (mem_singleton_iff.mp hb').symm)).elim
    simpa only [Set.ncard_pair hne] using isSeparatedBy_ncard_le_maxSeparatedCard hsep hε

private lemma pentagon_chord_dist {j k : Fin 5} (h2 : (j : ℕ) + 2 ≤ (k : ℕ))
    (h3 : (k : ℕ) ≤ (j : ℕ) + 3) :
    dist (((j : ℝ) / 5 : ℝ) : UnitAddCircle) (((k : ℝ) / 5 : ℝ) : UnitAddCircle) = 2 / 5 := by
  rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  rcases (show (k : ℕ) - (j : ℕ) = 2 ∨ (k : ℕ) - (j : ℕ) = 3 by omega) with hdiff | hdiff
  · have hk : (k : ℝ) = (j : ℝ) + 2 := by exact_mod_cast (show (k : ℕ) = (j : ℕ) + 2 by omega)
    rw [show (k : ℝ) / 5 - (j : ℝ) / 5 = 2 / 5 by linarith,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]; norm_num
  · have hk : (k : ℝ) = (j : ℝ) + 3 := by exact_mod_cast (show (k : ℕ) = (j : ℕ) + 3 by omega)
    rw [show (k : ℝ) / 5 - (j : ℝ) / 5 = -2 / 5 + 1 by linarith,
      AddCircle.coe_add_period (1 : ℝ) (-2 / 5),
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]; norm_num

/-- With respect to `pentagonCounterexampleMetricSpace`, the minimal number of subsets
of diameter at most `7 / 20` needed to cover `UnitAddTorus ℕ` is `3`. -/
theorem diamCoveringNumber_pentagonCounterexample :
    @Metric.diamCoveringNumber (UnitAddTorus ℕ)
      pentagonCounterexampleMetricSpace.toPseudoMetricSpace (7 / 20)
      (Set.univ : Set (UnitAddTorus ℕ)) = 3 := by
  let _ : MetricSpace (UnitAddTorus ℕ) := pentagonCounterexampleMetricSpace
  let _ : CompactSpace (UnitAddTorus ℕ) := compactSpace_pentagonCounterexample
  have hε : (0 : ℝ) < 7 / 20 := by norm_num
  apply le_antisymm
  · rw [diamCoveringNumber_univ_le_iff hε]
    refine ⟨fun i ↦ {x | ∃ t ∈ Icc ((i : ℝ) / 3) (((i : ℝ) + 1) / 3), (t : UnitAddCircle) = x 0},
      eq_univ_of_forall fun x ↦ ?_, fun i ↦ ?_⟩
    · let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).1
      have ht_coe : (t : UnitAddCircle) = x 0 := AddCircle.coe_equivIco
      have ht0 : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2.1
      have ht1 : t < 1 := by linarith [(AddCircle.equivIco (1 : ℝ) 0 (x 0)).2.2]
      rcases le_total t (1 / 3) with h1 | h1
      · exact mem_iUnion.mpr ⟨0, t, ⟨by simpa using ht0, by simpa using h1⟩, ht_coe⟩
      · rcases le_total t (2 / 3) with h2 | h2
        · exact mem_iUnion.mpr ⟨1, t, ⟨by simpa using h1, by norm_num; exact h2⟩, ht_coe⟩
        · exact mem_iUnion.mpr ⟨2, t, ⟨by norm_num; exact h2, by norm_num; exact ht1.le⟩, ht_coe⟩
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x ⟨t, ht, htx⟩ y ⟨s, hs, hsy⟩ ↦ ?_
      rw [pentagonCounterexampleMetricSpace_dist_eq]
      refine max_le ?_ ((min_le_left _ _).trans (by norm_num)); rw [← htx, ← hsy]
      rcases le_total t s with hts | hst
      · exact (unitAddCircle_dist_coe_le_sub hts).trans (by linarith [ht.1, hs.2])
      · rw [dist_comm]; exact (unitAddCircle_dist_coe_le_sub hst).trans (by linarith [hs.1, ht.2])
  · classical
    by_contra! hlt
    obtain ⟨C, hcov, hdiam⟩ :=
      (diamCoveringNumber_univ_le_iff (X := UnitAddTorus ℕ) (m := 2) hε).mp (by omega)
    let p : Fin 5 → UnitAddTorus ℕ := fun j _ ↦ (((j : ℝ) / 5 : ℝ) : UnitAddCircle)
    let S : Fin 2 → Finset (Fin 5) := fun i ↦ Finset.univ.filter fun j ↦ p j ∈ C i
    have hcard_le : ∀ i : Fin 2, (S i).card ≤ 2 := fun i ↦ by
      by_contra! h3
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      let P (u v : Fin 5) : Prop := (u : ℕ) + 2 ≤ (v : ℕ) ∧ (v : ℕ) ≤ (u : ℕ) + 3
      have := Fin.val_injective.ne hab; have := Fin.val_injective.ne hac
      have := Fin.val_injective.ne hbc
      have hcases : P a b ∨ P b a ∨ P a c ∨ P c a ∨ P b c ∨ P c b := by dsimp [P]; omega
      have hpair : ∃ j ∈ S i, ∃ k ∈ S i, P j k := by
        rcases hcases with h | h | h | h | h | h
        exacts [⟨a, ha, b, hb, h⟩, ⟨b, hb, a, ha, h⟩, ⟨a, ha, c, hc, h⟩, ⟨c, hc, a, ha, h⟩,
          ⟨b, hb, c, hc, h⟩, ⟨c, hc, b, hb, h⟩]
      obtain ⟨j, hj, k, hk, h2, h3'⟩ := hpair
      have hdist_ge : (2 / 5 : ℝ) ≤ dist (p j) (p k) := by
        rw [pentagonCounterexampleMetricSpace_dist_eq]
        exact (pentagon_chord_dist h2 h3').symm.le.trans (le_max_left _ _)
      linarith [(Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ (C i)))
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2).trans (hdiam i)]
    have huniv_sub : (Finset.univ : Finset (Fin 5)) ⊆ Finset.univ.biUnion S := fun j _ ↦
      let ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (p j))
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩⟩
    have h5 : 5 ≤ (S 0).card + (S 1).card := by
      simpa [Fin.sum_univ_two] using (Finset.card_le_card huniv_sub).trans Finset.card_biUnion_le
    linarith [hcard_le 0, hcard_le 1]

private lemma coveringDim_unitAddTorus_nat : coveringDim (UnitAddTorus ℕ) = ⊤ := by
  by_contra hne
  exact PaperLib.Topology.not_hasFiniteCoveringDim_unitAddTorus_nat
    (by simpa [HasFiniteCoveringDim] using lt_top_iff_ne_top.mpr hne)

/-- Counterexample on `UnitAddTorus ℕ` (`coveringDim (UnitAddTorus ℕ) = ⊤`) equipped with
`pentagonCounterexampleMetricSpace`: at `ε = 7 / 20 > 0`, `maxSeparatedCard < diamCoveringNumber`
(and every inclusion-maximal `(7 / 20)`-separated set `E` has `E.ncard < diamCoveringNumber`). -/
theorem pentagonCounterexample_not_diamCoveringNumber_le_maxSeparatedCard :
    (0 : ℝ) < 7 / 20 ∧
      @CompactSpace (UnitAddTorus ℕ)
        pentagonCounterexampleMetricSpace.toUniformSpace.toTopologicalSpace ∧
      @coveringDim (UnitAddTorus ℕ)
        pentagonCounterexampleMetricSpace.toUniformSpace.toTopologicalSpace = ⊤ ∧
      @maxSeparatedCard (7 / 20) (UnitAddTorus ℕ)
        pentagonCounterexampleMetricSpace.toPseudoMetricSpace <
        @Metric.diamCoveringNumber (UnitAddTorus ℕ)
          pentagonCounterexampleMetricSpace.toPseudoMetricSpace (7 / 20)
          (Set.univ : Set (UnitAddTorus ℕ)) ∧
      ∀ E : Set (UnitAddTorus ℕ),
        Maximal (@Metric.IsSeparatedBy (UnitAddTorus ℕ)
          pentagonCounterexampleMetricSpace.toPseudoMetricSpace (7 / 20)) E →
        E.ncard < @Metric.diamCoveringNumber (UnitAddTorus ℕ)
          pentagonCounterexampleMetricSpace.toPseudoMetricSpace (7 / 20)
          (Set.univ : Set (UnitAddTorus ℕ)) := by
  have htop : pentagonCounterexampleMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UnitAddTorus ℕ)) :=
    congrArg (@UniformSpace.toTopologicalSpace (UnitAddTorus ℕ))
      pentagonCounterexampleMetricSpace_toUniformSpace
  refine ⟨by norm_num, compactSpace_pentagonCounterexample,
    htop.symm ▸ coveringDim_unitAddTorus_nat, ?_, fun E hE ↦ ?_⟩
  · rw [maxSeparatedCard_pentagonCounterexample, diamCoveringNumber_pentagonCounterexample]; omega
  · let _ : MetricSpace (UnitAddTorus ℕ) := pentagonCounterexampleMetricSpace
    let _ : CompactSpace (UnitAddTorus ℕ) := compactSpace_pentagonCounterexample
    have hle := isSeparatedBy_ncard_le_maxSeparatedCard hE.prop (by norm_num : (0 : ℝ) < 7 / 20)
    rw [maxSeparatedCard_pentagonCounterexample] at hle
    rw [diamCoveringNumber_pentagonCounterexample]; omega

end PentagonCounterexample

end Papers.arxiv_2104_02358

end
