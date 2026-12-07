module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import «Papers».arxiv_2101_06130.QuasiRandomDesigns
public import «Papers».arxiv_2101_06130.TargetPairs

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Disjunct Matrices, Macula's Construction, and COMP Decoding Efficiency

This module formalizes $d$-disjunct binary test matrices, their exact equivalence with
$d$-cover-free column families (`Finset.IsCoverFree`), Macula's subset-inclusion construction of
constant-column-weight and doubly regular $d$-disjunct matrices, combinatorial orthogonal matching
pursuit (COMP) decoding (its largest-satisfying-set characterization and exact-recovery equivalence
with $d$-disjunctness), and the COMP efficiency ratio on random designs under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».colSupport`, `Papers.«arxiv-2101.06130».setSupport`,
  `Papers.«arxiv-2101.06130».IsDisjunctMatrix`,
  `Papers.«arxiv-2101.06130».isDisjunctMatrix_iff_isCoverFree`:
  column supports, union supports, $d$-disjunct matrices, and bridge to `Finset.IsCoverFree`.
- `Papers.«arxiv-2101.06130».compDecode`, `Papers.«arxiv-2101.06130».compDecodeTarget`,
  `Papers.«arxiv-2101.06130».subset_compDecodeTarget`,
  `Papers.«arxiv-2101.06130».binaryTestFun_compDecodeTarget_eq`,
  `Papers.«arxiv-2101.06130».subset_compDecodeTarget_of_binaryTestFun_eq`,
  `Papers.«arxiv-2101.06130».isDisjunctMatrix_iff_compDecodeTarget_eq`,
  `Papers.«arxiv-2101.06130».IsDisjunctMatrix.designSeparatesAll`:
  COMP largest-satisfying-set decoding, exact recovery iff $d$-disjunct, and exact separation.
- `Papers.«arxiv-2101.06130».maculaRowEquiv`, `Papers.«arxiv-2101.06130».maculaMatrix`,
  `Papers.«arxiv-2101.06130».isDisjunctMatrix_maculaMatrix`,
  `Papers.«arxiv-2101.06130».isConstantColumnWeight_maculaMatrix`,
  `Papers.«arxiv-2101.06130».isConstantRowWeight_maculaMatrix`,
  `Papers.«arxiv-2101.06130».isDoublyRegularDesign_maculaMatrix`,
  `Papers.«arxiv-2101.06130».exists_macula_disjunctMatrix`,
  `Papers.«arxiv-2101.06130».exists_benchmark_twoDisjunct_matrices`:
  Macula's subset-inclusion $d$-disjunct matrices and benchmark table instantiations.
- `Papers.«arxiv-2101.06130».compDecodeTarget_eq_imp_designSeparates_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».compEfficiencyRatio`,
  `Papers.«arxiv-2101.06130».compEfficiencyRatio_subsetsOfCard_le_one`,
  `Papers.«arxiv-2101.06130».fourItemFiveTestDesign`,
  `Papers.«arxiv-2101.06130».compEfficiencyRatio_four_two_five_lt_one`:
  COMP efficiency ratio on random designs, upper bound `≤ 1`, and strict `< 1` witness.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 4.5 (`\label{sec:disj}`, lines 2133–2153) — `colSupport`, `setSupport`,
  `IsDisjunctMatrix`, `isDisjunctMatrix_iff_isCoverFree`, `compDecode`, `compDecodeTarget`,
  `subset_compDecodeTarget`, `binaryTestFun_compDecodeTarget_eq`,
  `subset_compDecodeTarget_of_binaryTestFun_eq`, `isDisjunctMatrix_iff_compDecodeTarget_eq`,
  `IsDisjunctMatrix.designSeparatesAll`, `maculaRowEquiv`, `maculaMatrix`,
  `isDisjunctMatrix_maculaMatrix`, `isConstantColumnWeight_maculaMatrix`,
  `isConstantRowWeight_maculaMatrix`, `isDoublyRegularDesign_maculaMatrix`,
  `exists_macula_disjunctMatrix`, `exists_benchmark_twoDisjunct_matrices`.
- Section 4.6 (`\label{sec:4.8}`, lines 2199–2209) —
  `compDecodeTarget_eq_imp_designSeparates_subsetsOfCard`, `compEfficiencyRatio`,
  `compEfficiencyRatio_subsetsOfCard_le_one`, `fourItemFiveTestDesign`,
  `compEfficiencyRatio_four_two_five_lt_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory
open scoped ENNReal

/-! ### Section 4.5: Disjunct matrices, cover-free column families, Macula's construction, COMP -/

/-- Support $\mathcal{S}(a_j) = \{i : M_{i,j} = 1\}$ of column `j` in a binary test matrix `M`. -/
def colSupport {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ M i j = true

lemma colSupport_def {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) :
    colSupport M j = Finset.univ.filter fun i ↦ M i j = true := by rfl

@[simp, grind =]
lemma mem_colSupport {N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} {j : Fin n} {i : Fin N} :
    i ∈ colSupport M j ↔ M i j = true := by
  simp [colSupport]

@[simp, grind =]
lemma card_colSupport {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) :
    (colSupport M j).card = colWeight M j := by
  rw [colSupport_def, colWeight_def]

/-- Union support $\mathcal{S}(\mathcal{L}) = \bigcup_{a_j \in \mathcal{L}} \mathcal{S}(a_j)$ of
a subset of items `L ⊆ Fin n`. -/
def setSupport {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (L : Finset (Fin n)) :
    Finset (Fin N) :=
  L.biUnion (colSupport M)

lemma setSupport_def {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (L : Finset (Fin n)) :
    setSupport M L = L.biUnion (colSupport M) := by rfl

@[simp, grind =]
lemma mem_setSupport {N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} {L : Finset (Fin n)}
    {i : Fin N} :
    i ∈ setSupport M L ↔ ∃ j ∈ L, M i j = true := by
  simp [setSupport]

@[simp, grind =]
lemma setSupport_empty {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    setSupport M ∅ = ∅ := by
  simp [setSupport]

@[simp, grind =]
lemma setSupport_singleton {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) :
    setSupport M {j} = colSupport M j := by
  simp [setSupport]

/-- A binary test matrix `M` is $d$-disjunct if for every item subset `L` of size `d` and every
item `j ∉ L`, the column support `colSupport M j` is not contained in `setSupport M L`. -/
def IsDisjunctMatrix (d : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) : Prop :=
  ∀ L : Finset (Fin n), L.card = d → ∀ j : Fin n, j ∉ L → ¬ (colSupport M j ⊆ setSupport M L)

lemma isDisjunctMatrix_def (d : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    IsDisjunctMatrix d M =
      (∀ L : Finset (Fin n), L.card = d → ∀ j : Fin n, j ∉ L →
        ¬ (colSupport M j ⊆ setSupport M L)) := by rfl

@[simp, grind =]
lemma isDisjunctMatrix_iff {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} :
    IsDisjunctMatrix d M ↔
      ∀ L : Finset (Fin n), L.card = d → ∀ j : Fin n, j ∉ L →
        ¬ (colSupport M j ⊆ setSupport M L) := by rfl

private lemma exists_superset_subset_card_eq {α : Type*} {s u : Finset α} {d : ℕ}
    (hsu : s ⊆ u) (hsd : s.card ≤ d) (hdu : d ≤ u.card) :
    ∃ t : Finset α, s ⊆ t ∧ t ⊆ u ∧ t.card = d := by
  classical
  have hdiff : d - s.card ≤ (u \ s).card := by
    have hcard := Finset.card_sdiff_add_card_eq_card hsu
    omega
  obtain ⟨w, hwu, hwcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨s ∪ w, Finset.subset_union_left,
    Finset.union_subset hsu (hwu.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hwu), hwcard]
  omega

/-- When `d < n`, $d$-disjunctness extends from subsets of exact cardinality `d` to all subsets
`L` of cardinality `L.card ≤ d`. -/
theorem IsDisjunctMatrix.not_subset_of_card_le {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hM : IsDisjunctMatrix d M) (hd : d < n) {L : Finset (Fin n)} (hL : L.card ≤ d)
    {j : Fin n} (hj : j ∉ L) :
    ¬ (colSupport M j ⊆ setSupport M L) := by
  have hsub_er : L ⊆ (Finset.univ : Finset (Fin n)).erase j :=
    fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩
  have hcard_er : d ≤ ((Finset.univ : Finset (Fin n)).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨L', hLL', hL'er, hL'card⟩ := exists_superset_subset_card_eq hsub_er hL hcard_er
  have hjL' : j ∉ L' := fun h ↦ (Finset.mem_erase.mp (hL'er h)).1 rfl
  have hmono : setSupport M L ⊆ setSupport M L' := fun i hi ↦ by
    obtain ⟨k, hk, hik⟩ := mem_setSupport.mp hi
    exact mem_setSupport.mpr ⟨k, hLL' hk, hik⟩
  intro hsub
  exact hM L' hL'card j hjL' (hsub.trans hmono)

theorem IsDisjunctMatrix.colSupport_nonempty {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hM : IsDisjunctMatrix d M) (hd : d < n) (j : Fin n) :
    (colSupport M j).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  exact hM.not_subset_of_card_le hd (L := ∅) (by simp) (Finset.notMem_empty j)
    (by simp [hemp])

theorem IsDisjunctMatrix.colSupport_injective {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hM : IsDisjunctMatrix d M) (hd₁ : 1 ≤ d) (hd : d < n) :
    Function.Injective (colSupport M) := by
  intro j₁ j₂ heq
  by_contra hne
  have hnot := hM.not_subset_of_card_le hd (L := {j₂}) (by simpa using hd₁)
    (Finset.notMem_singleton.mpr hne)
  exact hnot (by simp [heq])

/-- For `d < n`, the set of column supports of a $d$-disjunct matrix is a $d$-cover-free family. -/
theorem IsDisjunctMatrix.isCoverFree {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hM : IsDisjunctMatrix d M) (hd : d < n) :
    (Finset.univ.image (colSupport M)).IsCoverFree d := by
  classical
  rw [Finset.isCoverFree_def]
  refine ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
    exact hM.colSupport_nonempty hd j
  · intro A hA ℬ hℬ hℬcard
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
    let g : Finset (Fin N) → Fin n := fun B ↦
      if h : ∃ k : Fin n, colSupport M k = B then Classical.choose h else j
    let L : Finset (Fin n) := ℬ.image g
    have hg_eq : ∀ B ∈ ℬ, colSupport M (g B) = B := by
      intro B hB
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hℬ B hB).1
      dsimp only [g]
      split_ifs with hex
      · exact Classical.choose_spec hex
      · exact absurd ⟨k, hk⟩ hex
    have hjL : j ∉ L := by
      intro hj
      obtain ⟨B, hB, hgB⟩ := Finset.mem_image.mp hj
      exact (hℬ B hB).2 ((hg_eq B hB).symm.trans (congrArg (colSupport M) hgB))
    have hLcard : L.card ≤ d := Finset.card_image_le.trans hℬcard
    have hnot := hM.not_subset_of_card_le hd hLcard hjL
    obtain ⟨i, hiA, hiL⟩ := Finset.not_subset.mp hnot
    refine ⟨i, hiA, fun B hB hiB ↦ hiL ?_⟩
    rw [setSupport_def, Finset.mem_biUnion]
    exact ⟨g B, Finset.mem_image_of_mem g hB, by rwa [hg_eq B hB]⟩

/-- Conversely, any matrix with injective column supports whose column-support family is
$d$-cover-free is $d$-disjunct. -/
theorem isDisjunctMatrix_of_isCoverFree {d N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hinj : Function.Injective (colSupport M))
    (hcf : (Finset.univ.image (colSupport M)).IsCoverFree d) :
    IsDisjunctMatrix d M := by
  rw [Finset.isCoverFree_def] at hcf
  intro L hL j hjL hsub
  let ℬ := L.image (colSupport M)
  have hA : colSupport M j ∈ Finset.univ.image (colSupport M) :=
    Finset.mem_image_of_mem (colSupport M) (Finset.mem_univ j)
  have hℬ : ∀ B ∈ ℬ, B ∈ Finset.univ.image (colSupport M) ∧ B ≠ colSupport M j := by
    intro B hB
    obtain ⟨k, hkL, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k),
      fun heq ↦ hjL (hinj heq ▸ hkL)⟩
  have hℬcard : ℬ.card ≤ d := Finset.card_image_le.trans hL.le
  obtain ⟨i, hiA, hiℬ⟩ := hcf.2 (colSupport M j) hA ℬ hℬ hℬcard
  have hiL := hsub hiA
  rw [setSupport_def, Finset.mem_biUnion] at hiL
  obtain ⟨k, hkL, hik⟩ := hiL
  exact hiℬ (colSupport M k) (Finset.mem_image_of_mem _ hkL) hik

/-- Exact equivalence between $d$-disjunctness and $d$-cover-free injective column supports for
`1 ≤ d < n`. -/
theorem isDisjunctMatrix_iff_isCoverFree {d N n : ℕ} (hd₁ : 1 ≤ d) (hd : d < n)
    {M : Matrix (Fin N) (Fin n) Bool} :
    IsDisjunctMatrix d M ↔
      Function.Injective (colSupport M) ∧ (Finset.univ.image (colSupport M)).IsCoverFree d :=
  ⟨fun hM ↦ ⟨hM.colSupport_injective hd₁ hd, hM.isCoverFree hd⟩,
    fun ⟨hinj, hcf⟩ ↦ isDisjunctMatrix_of_isCoverFree hinj hcf⟩

/-- Combinatorial orthogonal matching pursuit (COMP) decoder: returns all items not belonging to
any negative test (`y i = 0`). -/
def compDecode {N n : ℕ} (D : Fin N → Finset (Fin n)) (y : Fin N → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∀ i : Fin N, y i = 0 → j ∉ D i

lemma compDecode_def {N n : ℕ} (D : Fin N → Finset (Fin n)) (y : Fin N → ℕ) :
    compDecode D y = Finset.univ.filter fun j ↦ ∀ i : Fin N, y i = 0 → j ∉ D i := by rfl

@[simp, grind =]
lemma mem_compDecode {N n : ℕ} {D : Fin N → Finset (Fin n)} {y : Fin N → ℕ} {j : Fin n} :
    j ∈ compDecode D y ↔ ∀ i : Fin N, y i = 0 → j ∉ D i := by
  simp [compDecode]

/-- COMP output on noiseless binary test outcomes generated by a true defective set `T`. -/
def compDecodeTarget {N n : ℕ} (D : Fin N → Finset (Fin n)) (T : Finset (Fin n)) :
    Finset (Fin n) :=
  compDecode D (fun i ↦ binaryTestFun (D i) T)

lemma compDecodeTarget_def {N n : ℕ} (D : Fin N → Finset (Fin n)) (T : Finset (Fin n)) :
    compDecodeTarget D T = compDecode D (fun i ↦ binaryTestFun (D i) T) := by rfl

@[simp, grind =]
lemma mem_compDecodeTarget {N n : ℕ} {D : Fin N → Finset (Fin n)} {T : Finset (Fin n)}
    {j : Fin n} :
    j ∈ compDecodeTarget D T ↔ ∀ i : Fin N, binaryTestFun (D i) T = 0 → j ∉ D i := by
  simp [compDecodeTarget]

/-- Item `j` belongs to `compDecodeTarget D T` if and only if its column support is contained in
the union support of `T`. -/
lemma mem_compDecodeTarget_iff_colSupport_subset {N n : ℕ} {D : Fin N → Finset (Fin n)}
    {T : Finset (Fin n)} {j : Fin n} :
    j ∈ compDecodeTarget D T ↔
      colSupport (designMatrix D) j ⊆ setSupport (designMatrix D) T := by
  rw [mem_compDecodeTarget, Finset.subset_iff]
  constructor
  · intro h i hi
    rw [mem_colSupport, designMatrix_apply, decide_eq_true_eq] at hi
    rw [mem_setSupport]
    by_contra hnot
    push Not at hnot
    have hzero : binaryTestFun (D i) T = 0 := by
      rw [binaryTestFun_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter] at hx
      exact hnot x hx.2 (by simp [hx.1])
    exact h i hzero hi
  · intro h i hzero hjD
    have hi_col : i ∈ colSupport (designMatrix D) j := by simp [hjD]
    obtain ⟨k, hkT, hik⟩ := mem_setSupport.mp (h hi_col)
    rw [designMatrix_apply, decide_eq_true_eq] at hik
    have hne : (D i ∩ T).Nonempty := ⟨k, Finset.mem_inter.mpr ⟨hik, hkT⟩⟩
    have hone : binaryTestFun (D i) T = 1 := binaryTestFun_eq_one_iff.mpr hne
    omega

/-- COMP never produces false negatives: `T ⊆ compDecodeTarget D T`. -/
theorem subset_compDecodeTarget {N n : ℕ} (D : Fin N → Finset (Fin n)) (T : Finset (Fin n)) :
    T ⊆ compDecodeTarget D T := by
  intro j hjT
  rw [mem_compDecodeTarget]
  intro i hzero hjD
  rw [binaryTestFun_eq_zero_iff] at hzero
  exact Finset.notMem_empty j (hzero ▸ Finset.mem_inter.mpr ⟨hjD, hjT⟩)

/-- `compDecodeTarget D T` is a satisfying set: it produces the exact same binary test vector as
`T` across all tests in `D`. -/
theorem binaryTestFun_compDecodeTarget_eq {N n : ℕ} (D : Fin N → Finset (Fin n))
    (T : Finset (Fin n)) (i : Fin N) :
    binaryTestFun (D i) (compDecodeTarget D T) = binaryTestFun (D i) T := by
  by_cases h0 : binaryTestFun (D i) T = 0
  · rw [h0, binaryTestFun_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_inter, mem_compDecodeTarget] at hj
    exact hj.2 i h0 hj.1
  · have hle := binaryTestFun_le_one (D i) T
    have h1 : binaryTestFun (D i) T = 1 := by omega
    rw [h1, binaryTestFun_eq_one_iff]
    obtain ⟨j, hj⟩ := binaryTestFun_eq_one_iff.mp h1
    exact ⟨j, Finset.inter_subset_inter_left (subset_compDecodeTarget D T) hj⟩

/-- Largest-satisfying-set property of COMP: every set `S` consistent with the binary test
outcomes of `T` satisfies `S ⊆ compDecodeTarget D T`. -/
theorem subset_compDecodeTarget_of_binaryTestFun_eq {N n : ℕ} {D : Fin N → Finset (Fin n)}
    {S T : Finset (Fin n)} (hST : ∀ i : Fin N, binaryTestFun (D i) S = binaryTestFun (D i) T) :
    S ⊆ compDecodeTarget D T := by
  have heq : compDecodeTarget D S = compDecodeTarget D T := by
    simp only [compDecodeTarget_def, hST]
  exact heq ▸ subset_compDecodeTarget D S

/-- For `d < n`, `designMatrix D` is $d$-disjunct if and only if COMP exactly recovers every
defective set `T ∈ subsetsLeCard n d`. -/
theorem isDisjunctMatrix_iff_compDecodeTarget_eq {d N n : ℕ} (hd : d < n)
    {D : Fin N → Finset (Fin n)} :
    IsDisjunctMatrix d (designMatrix D) ↔
      ∀ T ∈ subsetsLeCard n d, compDecodeTarget D T = T := by
  constructor
  · intro hM T hT
    refine Finset.Subset.antisymm ?_ (subset_compDecodeTarget D T)
    intro j hj
    by_contra hjT
    exact hM.not_subset_of_card_le hd (mem_subsetsLeCard.mp hT) hjT
      (mem_compDecodeTarget_iff_colSupport_subset.mp hj)
  · intro hcomp L hL j hjL hsub
    have hLj : compDecodeTarget D L = L := hcomp L (mem_subsetsLeCard.mpr hL.le)
    have hj_mem : j ∈ compDecodeTarget D L := mem_compDecodeTarget_iff_colSupport_subset.mpr hsub
    exact hjL (hLj ▸ hj_mem)

/-- Every $d$-disjunct design matrix (`d < n`) separates all target sets of size at most `d` under
noiseless binary group testing. -/
theorem IsDisjunctMatrix.designSeparatesAll {d N n : ℕ} {D : Fin N → Finset (Fin n)}
    (hM : IsDisjunctMatrix d (designMatrix D)) (hd : d < n) :
    DesignSeparatesAll binaryTestFun (subsetsLeCard n d) D := by
  have hcomp := (isDisjunctMatrix_iff_compDecodeTarget_eq hd).mp hM
  rw [designSeparatesAll_def]
  intro T hT T' hT' hne
  by_contra hall
  push Not at hall
  have heq : compDecodeTarget D T = compDecodeTarget D T' := by
    simp only [compDecodeTarget_def, hall]
  rw [hcomp T hT, hcomp T' hT'] at heq
  exact hne heq

/-- Existence of an injection of `Fin n` into `k`-subsets of `Fin m` is equivalent to
`n ≤ m.choose k`. -/
theorem nonempty_embedding_subsetsOfCard_iff {m k n : ℕ} :
    Nonempty (Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) ↔ n ≤ m.choose k := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe,
    card_subsetsOfCard]

/-- Canonical equivalence between `Fin (m.choose d)` and `d`-subsets of `Fin m`. -/
noncomputable def maculaRowEquiv (m d : ℕ) :
    Fin (m.choose d) ≃ {A : Finset (Fin m) // A ∈ subsetsOfCard m d} :=
  (finCongr (by rw [Fintype.card_coe, card_subsetsOfCard])).trans
    (Fintype.equivFin {A : Finset (Fin m) // A ∈ subsetsOfCard m d}).symm

lemma maculaRowEquiv_def (m d : ℕ) :
    maculaRowEquiv m d =
      (finCongr (by rw [Fintype.card_coe, card_subsetsOfCard])).trans
        (Fintype.equivFin {A : Finset (Fin m) // A ∈ subsetsOfCard m d}).symm := by rfl

@[simp, grind =]
lemma card_maculaRowEquiv (m d : ℕ) (i : Fin (m.choose d)) :
    ((maculaRowEquiv m d i).1).card = d :=
  mem_subsetsOfCard.mp (maculaRowEquiv m d i).2

/-- Subset-inclusion $\binom{m}{d} \times n$ binary test matrix from distinct $k$-subset column
labels in `Fin m`: entry `(i, j)` is `true` iff the $d$-subset of row `i` is contained in the
$k$-subset label of column `j`. -/
noncomputable def maculaMatrix {m k n : ℕ} (d : ℕ)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    Matrix (Fin (m.choose d)) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide ((maculaRowEquiv m d i).1 ⊆ (colLabel j).1)

lemma maculaMatrix_def {m k n : ℕ} (d : ℕ)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    maculaMatrix d colLabel =
      Matrix.of fun i j ↦ decide ((maculaRowEquiv m d i).1 ⊆ (colLabel j).1) := by rfl

@[simp, grind =]
lemma maculaMatrix_apply {m k n : ℕ} (d : ℕ)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k})
    (i : Fin (m.choose d)) (j : Fin n) :
    maculaMatrix d colLabel i j = decide ((maculaRowEquiv m d i).1 ⊆ (colLabel j).1) := by
  rfl

/-- Subset-inclusion construction theorem: whenever `d < k`, `maculaMatrix d colLabel` is
$d$-disjunct with `m.choose d` rows. -/
theorem isDisjunctMatrix_maculaMatrix {d k m n : ℕ} (hdk : d < k)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    IsDisjunctMatrix d (maculaMatrix d colLabel) := by
  classical
  intro L hL j hjL hsub
  let K := (colLabel j).1
  have hKcard : K.card = k := mem_subsetsOfCard.mp (colLabel j).2
  have hdiff_ne : ∀ j' ∈ L, (K \ (colLabel j').1).Nonempty := by
    intro j' hj'
    rw [Finset.sdiff_nonempty]
    intro hsub'
    have hK'card : ((colLabel j').1).card = k := mem_subsetsOfCard.mp (colLabel j').2
    have heq : K = (colLabel j').1 := Finset.eq_of_subset_of_card_le hsub' (by omega)
    exact hjL (colLabel.injective (Subtype.ext heq) ▸ hj')
  let A₀ : Finset (Fin m) := L.attach.image fun j' ↦ Classical.choose (hdiff_ne j'.1 j'.2)
  have hA₀_sub : A₀ ⊆ K := by
    intro x hx
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sdiff.mp (Classical.choose_spec (hdiff_ne j'.1 j'.2))).1
  have hA₀_card : A₀.card ≤ d := Finset.card_image_le.trans (by simp [hL])
  obtain ⟨A, hA₀A, hAK, hAcard⟩ := exists_superset_subset_card_eq hA₀_sub hA₀_card (by omega)
  let i : Fin (m.choose d) := (maculaRowEquiv m d).symm ⟨A, mem_subsetsOfCard.mpr hAcard⟩
  have hiA : (maculaRowEquiv m d i).1 = A :=
    congrArg Subtype.val ((maculaRowEquiv m d).apply_symm_apply _)
  have hi_col : i ∈ colSupport (maculaMatrix d colLabel) j := by
    simp only [mem_colSupport, maculaMatrix_apply, decide_eq_true_eq, hiA]
    exact hAK
  obtain ⟨j', hj'L, hij'⟩ := mem_setSupport.mp (hsub hi_col)
  rw [maculaMatrix_apply, decide_eq_true_eq, hiA] at hij'
  have hx_mem : Classical.choose (hdiff_ne j' hj'L) ∈ A :=
    hA₀A (Finset.mem_image_of_mem _ (Finset.mem_attach L ⟨j', hj'L⟩))
  exact (Finset.mem_sdiff.mp (Classical.choose_spec (hdiff_ne j' hj'L))).2 (hij' hx_mem)

/-- Every column of `maculaMatrix d colLabel` has constant weight `k.choose d`. -/
theorem isConstantColumnWeight_maculaMatrix {d k m n : ℕ}
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    IsConstantColumnWeight (k.choose d) (maculaMatrix d colLabel) := by
  rw [isConstantColumnWeight_def]
  intro j
  rw [colWeight_def]
  let K := (colLabel j).1
  have hKcard : K.card = k := mem_subsetsOfCard.mp (colLabel j).2
  rw [show k.choose d = (K.powersetCard d).card by rw [Finset.card_powersetCard, hKcard]]
  refine Finset.card_bij' (fun i _ ↦ (maculaRowEquiv m d i).1)
    (fun A hA ↦ (maculaRowEquiv m d).symm
      ⟨A, mem_subsetsOfCard.mpr (Finset.mem_powersetCard.mp hA).2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [maculaMatrix_apply, decide_eq_true_eq] at hi
    exact Finset.mem_powersetCard.mpr ⟨hi.2, card_maculaRowEquiv m d i⟩
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, maculaMatrix_apply,
      decide_eq_true_eq]
    let e := maculaRowEquiv m d
    have heq : (e (e.symm ⟨A, mem_subsetsOfCard.mpr hA.2⟩)).1 = A :=
      congrArg Subtype.val (e.apply_symm_apply _)
    rw [heq]
    exact hA.1
  · intro i _
    exact (maculaRowEquiv m d).symm_apply_apply i
  · intro A hA
    exact congrArg Subtype.val ((maculaRowEquiv m d).apply_symm_apply _)

/-- When `d ≤ k` and `n = m.choose k`, every row of `maculaMatrix d colLabel` has constant weight
`(m - d).choose (k - d)`. -/
theorem isConstantRowWeight_maculaMatrix {d k m n : ℕ} (hdk : d ≤ k) (hn : n = m.choose k)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    IsConstantRowWeight ((m - d).choose (k - d)) (maculaMatrix d colLabel) := by
  have hbij : Function.Bijective colLabel := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨colLabel.injective, by rw [Fintype.card_fin, Fintype.card_coe, card_subsetsOfCard, hn]⟩
  let eCol := Equiv.ofBijective colLabel hbij
  rw [isConstantRowWeight_def]
  intro i
  rw [rowWeight_def]
  let A := (maculaRowEquiv m d i).1
  have hAmem : A ∈ subsetsOfCard m d := (maculaRowEquiv m d i).2
  have hbij_card : (Finset.univ.filter fun j ↦ maculaMatrix d colLabel i j = true).card =
      ((subsetsOfCard m k).filter fun K ↦ (A ∩ K).card = d).card := by
    refine Finset.card_bij' (fun j _ ↦ (eCol j).1)
      (fun K hK ↦ eCol.symm ⟨K, (Finset.mem_filter.mp hK).1⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [maculaMatrix_apply, decide_eq_true_eq] at hj
      refine Finset.mem_filter.mpr ⟨(eCol j).2, ?_⟩
      have hjsub : A ⊆ (eCol j).1 := hj.2
      rw [Finset.inter_eq_left.mpr hjsub, mem_subsetsOfCard.mp hAmem]
    · intro K hK
      obtain ⟨hKmem, hinter⟩ := Finset.mem_filter.mp hK
      have hsub : A ⊆ K := by
        have heq : A ∩ K = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hinter, mem_subsetsOfCard.mp hAmem])
        exact heq ▸ Finset.inter_subset_right
      have heval : (colLabel (eCol.symm ⟨K, hKmem⟩)).1 = K :=
        congrArg Subtype.val (eCol.apply_symm_apply ⟨K, hKmem⟩)
      simp [A, heval, hsub]
    · intro j _
      exact eCol.symm_apply_apply j
    · intro K hK
      exact congrArg Subtype.val (eCol.apply_symm_apply _)
  rw [hbij_card, card_filter_subsetsOfCard_inter_eq hAmem hdk,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.choose_self, one_mul]

/-- Full-column-set Macula matrices (`n = m.choose k`, `d < k`) are doubly regular and
$d$-disjunct. -/
theorem isDoublyRegularDesign_maculaMatrix {d k m n : ℕ} (hdk : d ≤ k) (hn : n = m.choose k)
    (colLabel : Fin n ↪ {K : Finset (Fin m) // K ∈ subsetsOfCard m k}) :
    IsDoublyRegularDesign ((m - d).choose (k - d)) (k.choose d) (maculaMatrix d colLabel) := by
  rw [isDoublyRegularDesign_def]
  exact ⟨isConstantRowWeight_maculaMatrix hdk hn colLabel,
    isConstantColumnWeight_maculaMatrix colLabel⟩

/-- Existence form of Macula's theorem: whenever `d < k` and `n ≤ m.choose k`, there exists an
`(m.choose d) × n` $d$-disjunct binary matrix with constant column weight `k.choose d`. -/
theorem exists_macula_disjunctMatrix {d k m n : ℕ} (hdk : d < k) (hn : n ≤ m.choose k) :
    ∃ M : Matrix (Fin (m.choose d)) (Fin n) Bool,
      IsDisjunctMatrix d M ∧ IsConstantColumnWeight (k.choose d) M := by
  obtain ⟨colLabel⟩ := nonempty_embedding_subsetsOfCard_iff.mpr hn
  exact ⟨maculaMatrix d colLabel, isDisjunctMatrix_maculaMatrix hdk colLabel,
    isConstantColumnWeight_maculaMatrix colLabel⟩

/-- Concrete instantiation on the benchmark dimensions `(n, N) = (50, 28)`, `(100, 36)`,
`(200, 45)`, `(300, 55)` using `(m, k) = (8, 3)`, `(9, 4)`, `(10, 4)`, `(11, 4)` at `d = 2`. -/
theorem exists_benchmark_twoDisjunct_matrices :
    (∃ M : Matrix (Fin 28) (Fin 50) Bool, IsDisjunctMatrix 2 M ∧ IsConstantColumnWeight 3 M) ∧
    (∃ M : Matrix (Fin 36) (Fin 100) Bool, IsDisjunctMatrix 2 M ∧ IsConstantColumnWeight 6 M) ∧
    (∃ M : Matrix (Fin 45) (Fin 200) Bool, IsDisjunctMatrix 2 M ∧ IsConstantColumnWeight 6 M) ∧
    (∃ M : Matrix (Fin 55) (Fin 300) Bool, IsDisjunctMatrix 2 M ∧ IsConstantColumnWeight 6 M) := by
  exact ⟨exists_macula_disjunctMatrix (d := 2) (k := 3) (m := 8) (n := 50)
      (by decide) (by decide),
    exists_macula_disjunctMatrix (d := 2) (k := 4) (m := 9) (n := 100)
      (by decide) (by decide),
    exists_macula_disjunctMatrix (d := 2) (k := 4) (m := 10) (n := 200)
      (by decide) (by decide),
    exists_macula_disjunctMatrix (d := 2) (k := 4) (m := 11) (n := 300)
      (by decide) (by decide)⟩

/-! ### Section 4.6: Efficiency of the COMP decoding procedure on random designs -/

/-- On the constant-cardinality target family `subsetsOfCard n d`, exact COMP recovery of a target
`T ∈ subsetsOfCard n d` implies that `D` separates `T` from all other targets of size `d`. -/
theorem compDecodeTarget_eq_imp_designSeparates_subsetsOfCard {N n d : ℕ}
    {D : Fin N → Finset (Fin n)} {T : Finset (Fin n)}
    (hT : T ∈ subsetsOfCard n d) (hcomp : compDecodeTarget D T = T) :
    DesignSeparates binaryTestFun (subsetsOfCard n d) D T := by
  rw [designSeparates_def]
  intro T' hT' hne
  by_contra hall
  push Not at hall
  have hsub : T' ⊆ compDecodeTarget D T :=
    subset_compDecodeTarget_of_binaryTestFun_eq fun i ↦ (hall i).symm
  rw [hcomp] at hsub
  have heq : T' = T := Finset.eq_of_subset_of_card_le hsub
    (by rw [mem_subsetsOfCard.mp hT, mem_subsetsOfCard.mp hT'])
  exact hne heq

/-- Efficiency ratio of COMP decoding relative to full exact-separation decoding under a target
distribution `Q` and an i.i.d. test distribution `R^N`. -/
noncomputable def compEfficiencyRatio {n : ℕ} (Tset : Finset (Finset (Fin n)))
    (Q R : Measure (Finset (Fin n))) (N : ℕ) : ℝ :=
  ((Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
    {P : Finset (Fin n) × (Fin N → Finset (Fin n)) | compDecodeTarget P.2 P.1 = P.1}) /
  ((Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
    {P : Finset (Fin n) × (Fin N → Finset (Fin n)) |
      DesignSeparates binaryTestFun Tset P.2 P.1})

lemma compEfficiencyRatio_def {n : ℕ} (Tset : Finset (Finset (Fin n)))
    (Q R : Measure (Finset (Fin n))) (N : ℕ) :
    compEfficiencyRatio Tset Q R N =
      ((Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : Finset (Fin n) × (Fin N → Finset (Fin n)) | compDecodeTarget P.2 P.1 = P.1}) /
      ((Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : Finset (Fin n) × (Fin N → Finset (Fin n)) |
          DesignSeparates binaryTestFun Tset P.2 P.1}) := by rfl

@[simp, grind =]
lemma compEfficiencyRatio_zero_measure {n : ℕ} (Tset : Finset (Finset (Fin n)))
    (R : Measure (Finset (Fin n))) (N : ℕ) :
    compEfficiencyRatio Tset (0 : Measure (Finset (Fin n))) R N = 0 := by
  simp [compEfficiencyRatio, measureReal_def]

theorem compEfficiencyRatio_nonneg {n : ℕ} (Tset : Finset (Finset (Fin n)))
    (Q R : Measure (Finset (Fin n))) (N : ℕ) :
    0 ≤ compEfficiencyRatio Tset Q R N := by
  rw [compEfficiencyRatio_def]
  exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- When `Q` is supported on `subsetsOfCard n d`, the COMP exact-recovery probability never
exceeds the separation probability. -/
theorem compSuccessProb_le_sepProb_subsetsOfCard {n d N : ℕ}
    (Q : Measure (Finset (Fin n))) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ subsetsOfCard n d)
    (R : Measure (Finset (Fin n))) [IsProbabilityMeasure R] :
    (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : Finset (Fin n) × (Fin N → Finset (Fin n)) | compDecodeTarget P.2 P.1 = P.1} ≤
      (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : Finset (Fin n) × (Fin N → Finset (Fin n)) |
          DesignSeparates binaryTestFun (subsetsOfCard n d) P.2 P.1} := by
  let μ := Q.prod (Measure.pi (fun _ : Fin N ↦ R))
  let Null : Set (Finset (Fin n) × (Fin N → Finset (Fin n))) :=
    (subsetsOfCard n d : Set (Finset (Fin n)))ᶜ ×ˢ Set.univ
  have hnull : μ.real Null = 0 := by
    rw [measureReal_def, Measure.prod_prod, show Q (subsetsOfCard n d : Set _)ᶜ = 0 from
      ae_iff.mp hQ, zero_mul, ENNReal.toReal_zero]
  have hsub : {P : Finset (Fin n) × (Fin N → Finset (Fin n)) | compDecodeTarget P.2 P.1 = P.1} ⊆
      {P | DesignSeparates binaryTestFun (subsetsOfCard n d) P.2 P.1} ∪ Null := by
    intro P hP
    by_cases hmem : P.1 ∈ subsetsOfCard n d
    · exact Or.inl (compDecodeTarget_eq_imp_designSeparates_subsetsOfCard hmem hP)
    · exact Or.inr ⟨hmem, trivial⟩
  calc
    μ.real {P | compDecodeTarget P.2 P.1 = P.1}
        ≤ μ.real ({P | DesignSeparates binaryTestFun (subsetsOfCard n d) P.2 P.1} ∪ Null) :=
          measureReal_mono hsub
    _ ≤ μ.real {P | DesignSeparates binaryTestFun (subsetsOfCard n d) P.2 P.1} + μ.real Null :=
          measureReal_union_le _ _
    _ = μ.real {P | DesignSeparates binaryTestFun (subsetsOfCard n d) P.2 P.1} := by
          rw [hnull, add_zero]

/-- On `subsetsOfCard n d` with `Q` supported on `subsetsOfCard n d`, `compEfficiencyRatio ≤ 1`. -/
theorem compEfficiencyRatio_subsetsOfCard_le_one {n d N : ℕ}
    (Q : Measure (Finset (Fin n))) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ subsetsOfCard n d)
    (R : Measure (Finset (Fin n))) [IsProbabilityMeasure R] :
    compEfficiencyRatio (subsetsOfCard n d) Q R N ≤ 1 := by
  rw [compEfficiencyRatio_def]
  exact div_le_one_of_le₀ (compSuccessProb_le_sepProb_subsetsOfCard Q hQ R) measureReal_nonneg

/-- Concrete 5-test constant-weight (`s = 2`) design on `Fin 4` separating all $\binom{4}{2} = 6$
targets of size `2`, yet failing COMP decoding on `{0, 1}`. -/
def fourItemFiveTestDesign : Fin 5 → Finset (Fin 4) :=
  ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}]

lemma fourItemFiveTestDesign_def :
    fourItemFiveTestDesign = ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}] := by rfl

@[simp, grind =]
lemma fourItemFiveTestDesign_zero :
    fourItemFiveTestDesign 0 = ({0, 1} : Finset (Fin 4)) := by rfl

theorem fourItemFiveTestDesign_separatesAll_not_comp :
    (∀ i : Fin 5, fourItemFiveTestDesign i ∈ subsetsOfCard 4 2) ∧
      DesignSeparatesAll binaryTestFun (subsetsOfCard 4 2) fourItemFiveTestDesign ∧
      compDecodeTarget fourItemFiveTestDesign ({0, 1} : Finset (Fin 4)) = Finset.univ ∧
      compDecodeTarget fourItemFiveTestDesign ({0, 1} : Finset (Fin 4)) ≠
        ({0, 1} : Finset (Fin 4)) ∧
      compDecodeTarget fourItemFiveTestDesign ({2, 3} : Finset (Fin 4)) =
        ({2, 3} : Finset (Fin 4)) := by
  simp only [designSeparatesAll_def, compDecodeTarget_def, compDecode_def,
    binaryTestFun_def, subsetsOfCard_def, fourItemFiveTestDesign_def]
  decide

/-- Under uniform target and test distributions on `subsetsOfCard 4 2` with `N = 5` tests, the
COMP efficiency ratio lies strictly in `(0, 1)`, witnessing strict suboptimality of COMP alone on
random designs. -/
theorem compEfficiencyRatio_four_two_five_lt_one :
    let S := subsetsOfCard 4 2
    let U := Measure.uniformOfFinset S
    0 < compEfficiencyRatio S U U 5 ∧ compEfficiencyRatio S U U 5 < 1 := by
  intro S U
  have hSne : S.Nonempty := subsetsOfCard_nonempty (by decide)
  have hprob : IsProbabilityMeasure U := isProbabilityMeasure_uniformOfFinset hSne
  obtain ⟨hDmem, hSepAll, _, hCompNe, hCompEq⟩ := fourItemFiveTestDesign_separatesAll_not_comp
  let μ := U.prod (Measure.pi (fun _ : Fin 5 ↦ U))
  have hpt_pos : ∀ T ∈ S, 0 < μ.real {(T, fourItemFiveTestDesign)} := by
    intro T hT
    have hprod_set : ({(T, fourItemFiveTestDesign)} :
        Set (Finset (Fin 4) × (Fin 5 → Finset (Fin 4)))) =
        ({T} : Set (Finset (Fin 4))) ×ˢ ({fourItemFiveTestDesign} : Set _) := by
      ext P
      simp [Prod.ext_iff]
    have hpi_set : ({fourItemFiveTestDesign} : Set (Fin 5 → Finset (Fin 4))) =
        Set.pi Set.univ (fun i : Fin 5 ↦ ({fourItemFiveTestDesign i} : Set (Finset (Fin 4)))) := by
      ext D
      simp [funext_iff]
    rw [measureReal_def, hprod_set, Measure.prod_prod, hpi_set, Measure.pi_pi,
      ENNReal.toReal_mul, ENNReal.toReal_prod]
    have hTpos : 0 < (U {T}).toReal := by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem hT, card_subsetsOfCard,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr (by decide))
    have hDpos : 0 < ∏ i : Fin 5, (U {fourItemFiveTestDesign i}).toReal := by
      refine Finset.prod_pos fun i _ ↦ ?_
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (hDmem i), card_subsetsOfCard,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
      exact inv_pos.mpr (Nat.cast_pos.mpr (by decide))
    exact mul_pos hTpos hDpos
  let CompSet : Set (Finset (Fin 4) × (Fin 5 → Finset (Fin 4))) :=
    {P | compDecodeTarget P.2 P.1 = P.1}
  let SepSet : Set (Finset (Fin 4) × (Fin 5 → Finset (Fin 4))) :=
    {P | DesignSeparates binaryTestFun S P.2 P.1}
  have hT₁ : ({0, 1} : Finset (Fin 4)) ∈ S := by rw [mem_subsetsOfCard]; decide
  have hT₂ : ({2, 3} : Finset (Fin 4)) ∈ S := by rw [mem_subsetsOfCard]; decide
  have hnum_pos : 0 < μ.real CompSet := by
    refine lt_of_lt_of_le (hpt_pos _ hT₂) (measureReal_mono ?_)
    intro P hP
    rw [Set.mem_singleton_iff] at hP
    subst hP
    exact hCompEq
  let P₁ : Finset (Fin 4) × (Fin 5 → Finset (Fin 4)) := ({0, 1}, fourItemFiveTestDesign)
  have hP₁_sep : P₁ ∈ SepSet := designSeparatesAll_iff.mp hSepAll _ hT₁
  have hP₁_not_comp : P₁ ∉ CompSet := hCompNe
  let Null : Set (Finset (Fin 4) × (Fin 5 → Finset (Fin 4))) :=
    (S : Set (Finset (Fin 4)))ᶜ ×ˢ Set.univ
  have hnull : μ.real Null = 0 := by
    rw [measureReal_def, Measure.prod_prod,
      show U (S : Set _)ᶜ = 0 from ae_iff.mp (ae_mem_uniformOfFinset hSne),
      zero_mul, ENNReal.toReal_zero]
  have hsub_sdiff : CompSet ⊆ (SepSet \ {P₁}) ∪ Null := by
    intro P hP
    by_cases hmem : P.1 ∈ S
    · refine Or.inl ⟨compDecodeTarget_eq_imp_designSeparates_subsetsOfCard hmem hP, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff] at heq
      exact hP₁_not_comp (heq ▸ hP)
    · exact Or.inr ⟨hmem, trivial⟩
  have hsdiff_eq : μ.real (SepSet \ {P₁}) = μ.real SepSet - μ.real {P₁} :=
    measureReal_sdiff (Set.singleton_subset_iff.mpr hP₁_sep) MeasurableSet.of_discrete
  have hnum_lt : μ.real CompSet < μ.real SepSet := by
    have hle1 : μ.real CompSet ≤ μ.real (SepSet \ {P₁}) + μ.real Null :=
      (measureReal_mono hsub_sdiff).trans (measureReal_union_le _ _)
    rw [hnull, add_zero, hsdiff_eq] at hle1
    have hP₁_pos : 0 < μ.real {P₁} := hpt_pos _ hT₁
    linarith
  have hden_pos : 0 < μ.real SepSet := lt_trans hnum_pos hnum_lt
  rw [compEfficiencyRatio_def]
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hnum_lt⟩

end Papers.arxiv_2101_06130
