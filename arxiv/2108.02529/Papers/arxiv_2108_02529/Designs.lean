module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DesignCode
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries on `2`-Designs, Symmetric Designs, Duality, and `p`-Rank

This module formalizes the design-theoretic preliminaries of `arXiv:2108.02529v2` (Section 1) on
indexed finite block families `blocks : B → Finset P`, together with Hamada's prime-field `p`-rank
divisibility lower bound.

## Main declarations

- `Papers.arxiv_2108_02529.IsTwoDesign`, `Papers.arxiv_2108_02529.isTwoDesign_iff`,
  `Papers.arxiv_2108_02529.isTwoDesign_iff_filter`,
  `Papers.arxiv_2108_02529.isTwoDesign_iff_configurationIsBlockDesign`,
  `Papers.arxiv_2108_02529.isTwoDesign_subtype_iff_isBIBD`: `2-(v, k, l)` designs with
  `1 < k < v - 1`, replication identities, Fisher's inequality
  (`IsTwoDesign.card_points_le_card_blocks`), and isomorphism invariance (`iso_isTwoDesign_iff`).
- `Papers.arxiv_2108_02529.IsSymmetricTwoDesign`,
  `Papers.arxiv_2108_02529.isSymmetricTwoDesign_iff`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.blockInter_card_eq`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.injective_blocks`,
  `Papers.arxiv_2108_02529.isSymmetricTwoDesign_subtype_iff_isSymmetricBIBD`: symmetric
  `2-(v, k, l)` designs (`|B| = v`), Ryser's intersection theorem, simplicity, and
  `Finset.IsSymmetricBIBD` bridge.
- `Papers.arxiv_2108_02529.dualBlocks`, `Papers.arxiv_2108_02529.dualBlocks_dualBlocks`,
  `Papers.arxiv_2108_02529.dualBlocks_iso_configurationDual`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.dual`,
  `Papers.arxiv_2108_02529.IsTwoDesign.dual_isTwoDesign_iff_isSymmetric`: dual block family,
  configuration duality bridge, and the characterization that the dual of a `2`-design is a
  `2`-design iff the design is symmetric.
- `Papers.arxiv_2108_02529.IsSelfDual`, `Papers.arxiv_2108_02529.iso_isSelfDual_iff`,
  `Papers.arxiv_2108_02529.iso_autMulEquiv`,
  `Papers.arxiv_2108_02529.IsSelfDual.card_points_eq_card_blocks`: self-duality and automorphism
  group transport.
- `Papers.arxiv_2108_02529.pRank`, `Papers.arxiv_2108_02529.pRank_eq_rank_of_charP`,
  `Papers.arxiv_2108_02529.iso_pRank_eq`,
  `Papers.arxiv_2108_02529.IsTwoDesign.sub_one_le_pRank_of_not_dvd`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.sub_one_le_pRank_of_not_dvd`: `p`-rank of the
  incidence matrix, invariance under field extensions and design isomorphisms, and Hamada's
  divisibility bound.
- `Papers.arxiv_2108_02529.fanoBlocks`, `Papers.arxiv_2108_02529.isSymmetricTwoDesign_fano`,
  `Papers.arxiv_2108_02529.isSelfDual_fano`, `Papers.arxiv_2108_02529.pRank_two_fano`,
  `Papers.arxiv_2108_02529.fanoComplBlocks`,
  `Papers.arxiv_2108_02529.isSymmetricTwoDesign_fanoCompl`,
  `Papers.arxiv_2108_02529.not_isTwoDesign_empty`: concrete Fano plane `(7, 3, 1)` and complement
  `(7, 4, 2)` symmetric `2`-design witnesses and empty negative witness.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Section 1 (lines 72–88): `IsTwoDesign`, `IsTwoDesign.card_pointPencil_eq`,
    `IsTwoDesign.isOneDesign`, `IsTwoDesign.card_points_le_card_blocks`, `IsSymmetricTwoDesign`,
    `dualBlocks`, `IsSymmetricTwoDesign.dual`, `IsTwoDesign.dual_isTwoDesign_iff_isSymmetric`,
    `IsSelfDual`, `iso_autMulEquiv`, `pRank`.
  - Section `` (line 318): `IsTwoDesign.sub_one_le_pRank_of_not_dvd`,
    `IsSymmetricTwoDesign.sub_one_le_pRank_of_not_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open BlockIncidence

namespace Papers.arxiv_2108_02529

section TwoDesign

variable {P B : Type*}

/-- An indexed finite block family `blocks : B → Finset P` is a `2-(v, k, l)` design if
`Fintype.card P = v`, `1 < k`, `k < v - 1`, every block has cardinality `k`, and every pair of
distinct points lies in exactly `l` blocks. -/
def IsTwoDesign [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) : Prop :=
  Fintype.card P = v ∧ 1 < k ∧ k < v - 1 ∧ (∀ b : B, (blocks b).card = k) ∧
    ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
      (by classical exact (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card) = l

/-- Definitional unfolding of `IsTwoDesign`. -/
lemma isTwoDesign_def [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) :
    IsTwoDesign blocks v k l =
      (Fintype.card P = v ∧ 1 < k ∧ k < v - 1 ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (by classical
            exact (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card) = l) :=
  rfl

/-- Characterization of `IsTwoDesign` by point count, strict parameter bounds `1 < k < v - 1`,
uniform block size `k`, and uniform pair incidence count `l`. -/
@[simp, grind =]
lemma isTwoDesign_iff [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ} :
    IsTwoDesign blocks v k l ↔
      Fintype.card P = v ∧ 1 < k ∧ k < v - 1 ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (by classical
            exact (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card) = l :=
  Iff.rfl

/-- Filter-cardinality characterization of `IsTwoDesign` under `[DecidableEq P]`. -/
lemma isTwoDesign_iff_filter [Fintype P] [Fintype B] [DecidableEq P] {blocks : B → Finset P}
    {v k l : ℕ} :
    IsTwoDesign blocks v k l ↔
      Fintype.card P = v ∧ 1 < k ∧ k < v - 1 ∧ (∀ b : B, (blocks b).card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card = l := by
  rw [isTwoDesign_def]; congr!

namespace IsTwoDesign

variable [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

/-- The point set of a `2-(v, k, l)` design has cardinality `v`. -/
lemma card_ground (hD : IsTwoDesign blocks v k l) : Fintype.card P = v := hD.1

/-- The block size `k` of a `2-(v, k, l)` design satisfies `1 < k`. -/
lemma one_lt_blockSize (hD : IsTwoDesign blocks v k l) : 1 < k := hD.2.1

/-- The block size `k` of a `2-(v, k, l)` design satisfies `k < v - 1`. -/
lemma blockSize_lt_pred (hD : IsTwoDesign blocks v k l) : k < v - 1 := hD.2.2.1

/-- Every block of a `2-(v, k, l)` design has cardinality `k`. -/
lemma card_block (hD : IsTwoDesign blocks v k l) (b : B) : (blocks b).card = k := hD.2.2.2.1 b

/-- Every pair of distinct points in a `2-(v, k, l)` design lies in `l` blocks (`Finset.filter`). -/
lemma card_pair_filter_eq [DecidableEq P] (hD : IsTwoDesign blocks v k l) {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) :
    (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card = l :=
  (isTwoDesign_iff_filter.mp hD).2.2.2.2 hne

/-- If the block type of a `2-(v, k, l)` design is nonempty, then `0 < l`. -/
lemma pos_lambda_of_nonempty (hD : IsTwoDesign blocks v k l) (hB : Nonempty B) : 0 < l := by
  classical
  obtain ⟨b⟩ := hB
  have h1 : 1 < (blocks b).card := by rw [hD.card_block b]; exact hD.one_lt_blockSize
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1
  rw [← hD.card_pair_filter_eq hne]
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp₁, hp₂⟩⟩

/-- If `0 < l` in a `2-(v, k, l)` design, then the block type `B` is nonempty. -/
lemma nonempty_blocks_of_pos_lambda (hD : IsTwoDesign blocks v k l) (hl : 0 < l) : Nonempty B := by
  classical
  have hv : 1 < Fintype.card P := by
    have := hD.card_ground; have := hD.one_lt_blockSize; have := hD.blockSize_lt_pred; omega
  obtain ⟨p₁, p₂, hne⟩ := Fintype.one_lt_card_iff.mp hv
  have hpos : 0 < (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card := by
    rw [hD.card_pair_filter_eq hne]; exact hl
  obtain ⟨b, _⟩ := Finset.card_pos.mp hpos
  exact ⟨b⟩

end IsTwoDesign

private lemma pairLineCount_line_eq [Fintype B] (blocks : B → Finset P) (p₁ p₂ : P) :
    Configuration.pairLineCount (Line blocks) p₁ p₂ =
      by classical exact (Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card := by
  classical
  have h1 : Configuration.pairLineCount (Line blocks) p₁ p₂ =
      Nat.card {b : B // p₁ ∈ blocks b ∧ p₂ ∈ blocks b} := by
    rw [Configuration.pairLineCount_def]
    exact Nat.card_congr
      ⟨fun l ↦ ⟨l.1.index, l.2⟩, fun b ↦ ⟨⟨b.1⟩, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Bridge between `IsTwoDesign` and `Configuration.IsBlockDesign`: `IsTwoDesign blocks v k l`
holds iff `|P| = v`, `1 < k < v - 1`, and `(P, Line blocks)` is a `(k, l)`-block design. -/
theorem isTwoDesign_iff_configurationIsBlockDesign [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} :
    IsTwoDesign blocks v k l ↔
      Fintype.card P = v ∧ 1 < k ∧ k < v - 1 ∧ Configuration.IsBlockDesign P (Line blocks) k l := by
  rw [isTwoDesign_iff, Configuration.isBlockDesign_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hk, hpair⟩
    refine ⟨⟨fun _ ↦ inferInstance, fun s ↦ (Line.pointCount_eq s).trans (hk s.index)⟩,
      fun _ ↦ inferInstance,
      fun {_ _} hne ↦ (pairLineCount_line_eq blocks _ _).trans (hpair hne)⟩
  · rintro ⟨⟨_, hk⟩, _, hpair⟩
    refine ⟨fun b ↦ (Line.pointCount_eq (⟨b⟩ : Line blocks)).symm.trans (hk ⟨b⟩),
      fun {_ _} hne ↦ (pairLineCount_line_eq blocks _ _).symm.trans (hpair hne)⟩

/-- Every `2-(v, k, l)` design induces `Configuration.IsBlockDesign P (Line blocks) k l`. -/
lemma IsTwoDesign.configurationIsBlockDesign [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k l : ℕ} (hD : IsTwoDesign blocks v k l) :
    Configuration.IsBlockDesign P (Line blocks) k l :=
  (isTwoDesign_iff_configurationIsBlockDesign.mp hD).2.2.2

/-- Bridge between `IsTwoDesign` on a subtype of `S : Finset (Finset P)` and `Finset.IsBIBD`:
`IsTwoDesign (Subtype.val : S → Finset P) v k l` with `0 < l` holds iff `1 < k < v - 1` and
`S.IsBIBD v k l`. -/
theorem isTwoDesign_subtype_iff_isBIBD [Fintype P] {S : Finset (Finset P)} {v k l : ℕ} :
    (IsTwoDesign (Subtype.val : S → Finset P) v k l ∧ 0 < l) ↔
      1 < k ∧ k < v - 1 ∧ S.IsBIBD v k l := by
  classical
  rw [isTwoDesign_iff_filter, Finset.isBIBD_iff]
  constructor
  · rintro ⟨⟨hv, hk1, hkv, hk, hpair⟩, hl⟩
    refine ⟨hk1, hkv, hv, hl, fun β hβ ↦ hk ⟨β, hβ⟩, fun T hT ↦ ?_⟩
    obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    rw [← hpair hne]
    refine Finset.card_bij (fun β hβ ↦ ⟨β, (Finset.mem_filter.mp hβ).1⟩) ?_ ?_ ?_
    · intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβS, hsub⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨_, hp₁, hp₂⟩
      refine ⟨β.1, Finset.mem_filter.mpr ⟨β.2, ?_⟩, rfl⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hp₁, hp₂⟩
  · rintro ⟨hk1, hkv, hv, hl, hk, hpair⟩
    refine ⟨⟨hv, hk1, hkv, fun β ↦ hk β.1 β.2, fun p₁ p₂ hne ↦ ?_⟩, hl⟩
    rw [← hpair {p₁, p₂} (Finset.card_pair hne)]
    refine Finset.card_bij (fun β _ ↦ β.1) ?_ ?_ ?_
    · intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨_, hp₁, hp₂⟩
      refine Finset.mem_filter.mpr ⟨β.2, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hp₁, hp₂⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβS, hsub⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      exact ⟨⟨β, hβS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩

namespace IsTwoDesign

variable [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

/-- Pointed-flag counting identity: every point `p` in a `2-(v, k, l)` design satisfies
`#(pointPencil blocks p) * (k - 1) = l * (v - 1)`. -/
theorem card_pointPencil_mul_eq (hD : IsTwoDesign blocks v k l) (p : P) :
    (pointPencil blocks p).card * (k - 1) = l * (v - 1) := by
  have := hD.configurationIsBlockDesign
  have h := Configuration.IsBlockDesign.lineCount_mul_pred_eq_fintypeCard
    (P := P) (L := Line blocks) (k := k) (m := l) p
  rw [Line.lineCount_eq, hD.card_ground, mul_comm (v - 1) l] at h
  exact h

/-- Exact replication divisibility: in any `2-(v, k, l)` design, `k - 1` divides `l * (v - 1)`. -/
theorem pred_blockSize_dvd (hD : IsTwoDesign blocks v k l) : k - 1 ∣ l * (v - 1) := by
  have hv : 0 < Fintype.card P := by
    have := hD.card_ground; have := hD.one_lt_blockSize; have := hD.blockSize_lt_pred; omega
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hv
  exact ⟨(pointPencil blocks p).card, by rw [← hD.card_pointPencil_mul_eq p, mul_comm]⟩

/-- Replication number formula: every point `p` in a `2-(v, k, l)` design is incident with
`r = l * (v - 1) / (k - 1)` blocks. -/
theorem card_pointPencil_eq (hD : IsTwoDesign blocks v k l) (p : P) :
    (pointPencil blocks p).card = l * (v - 1) / (k - 1) := by
  have hk : 0 < k - 1 := by have := hD.one_lt_blockSize; omega
  rw [← hD.card_pointPencil_mul_eq p, Nat.mul_div_cancel _ hk]

/-- Every `2-(v, k, l)` design is a `1-(v, k, l * (v - 1) / (k - 1))` design. -/
theorem isOneDesign (hD : IsTwoDesign blocks v k l) :
    IsOneDesign blocks v k (l * (v - 1) / (k - 1)) where
  card_points := hD.card_ground
  card_blocks := hD.card_block
  card_pointPencil := hD.card_pointPencil_eq

/-- Total-flag counting identity `|B| * k = v * (l * (v - 1) / (k - 1))` for a `2-(v, k, l)`
design. -/
theorem card_blocks_mul_eq (hD : IsTwoDesign blocks v k l) :
    Fintype.card B * k = v * (l * (v - 1) / (k - 1)) := by
  have := hD.isOneDesign
  exact IsOneDesign.card_blocks_mul_eq (blocks := blocks) (v := v) (k := k)
    (r := l * (v - 1) / (k - 1))

/-- **Fisher's inequality** for `2-(v, k, l)` designs with `0 < l`:
`Fintype.card P ≤ Fintype.card B` (i.e. `v ≤ b`). -/
theorem card_points_le_card_blocks (hD : IsTwoDesign blocks v k l) (hl : 0 < l) :
    Fintype.card P ≤ Fintype.card B := by
  have := hD.configurationIsBlockDesign
  have hP : 2 ≤ Fintype.card P := by
    have := hD.card_ground; have := hD.one_lt_blockSize; have := hD.blockSize_lt_pred; omega
  have hk : k < Fintype.card P := by
    have := hD.card_ground; have := hD.blockSize_lt_pred; omega
  have hle := Configuration.IsBlockDesign.fintypeCard_points_le_fintypeCard_lines
    (P := P) (L := Line blocks) (k := k) (m := l) hP hk hl
  rwa [Line.fintypeCard_eq] at hle

end IsTwoDesign

/-- Design isomorphism preserves and reflects `IsTwoDesign`. -/
theorem iso_isTwoDesign_iff {P₁ B₁ P₂ B₂ : Type*} [Fintype P₁] [Fintype B₁]
    [Fintype P₂] [Fintype B₂] {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) {v k l : ℕ} :
    IsTwoDesign blocks₁ v k l ↔ IsTwoDesign blocks₂ v k l := by
  rw [isTwoDesign_iff_configurationIsBlockDesign, isTwoDesign_iff_configurationIsBlockDesign,
    Fintype.card_congr e.pointEquiv, e.isBlockDesign_iff]

end TwoDesign

section SymmetricTwoDesign

variable {P B : Type*}

/-- An indexed finite block family `blocks : B → Finset P` is a symmetric `2-(v, k, l)` design if
it is a `2-(v, k, l)` design with `Fintype.card B = v`. -/
def IsSymmetricTwoDesign [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) : Prop :=
  IsTwoDesign blocks v k l ∧ Fintype.card B = v

/-- Definitional unfolding of `IsSymmetricTwoDesign`. -/
lemma isSymmetricTwoDesign_def [Fintype P] [Fintype B] (blocks : B → Finset P) (v k l : ℕ) :
    IsSymmetricTwoDesign blocks v k l = (IsTwoDesign blocks v k l ∧ Fintype.card B = v) := rfl

/-- Characterization of `IsSymmetricTwoDesign` as a `2-(v, k, l)` design with `|B| = v`. -/
@[simp, grind =]
lemma isSymmetricTwoDesign_iff [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ} :
    IsSymmetricTwoDesign blocks v k l ↔ IsTwoDesign blocks v k l ∧ Fintype.card B = v := Iff.rfl

namespace IsSymmetricTwoDesign

variable [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}

/-- Every symmetric `2-(v, k, l)` design is a `2-(v, k, l)` design. -/
lemma isTwoDesign (hD : IsSymmetricTwoDesign blocks v k l) : IsTwoDesign blocks v k l := hD.1

/-- The block type of a symmetric `2-(v, k, l)` design has cardinality `v`. -/
lemma card_blocks (hD : IsSymmetricTwoDesign blocks v k l) : Fintype.card B = v := hD.2

/-- Every symmetric `2-(v, k, l)` design has `0 < l`. -/
lemma pos_lambda (hD : IsSymmetricTwoDesign blocks v k l) : 0 < l := by
  have hBpos : 0 < Fintype.card B := by
    have := hD.card_blocks; have := hD.isTwoDesign.one_lt_blockSize
    have := hD.isTwoDesign.blockSize_lt_pred; omega
  exact hD.isTwoDesign.pos_lambda_of_nonempty (Fintype.card_pos_iff.mp hBpos)

/-- In a symmetric `2-(v, k, l)` design, the replication number `l * (v - 1) / (k - 1)` equals
`k`. -/
theorem replication_eq_k (hD : IsSymmetricTwoDesign blocks v k l) :
    l * (v - 1) / (k - 1) = k := by
  have hmul := hD.isTwoDesign.card_blocks_mul_eq
  rw [hD.card_blocks] at hmul
  have hv : 0 < v := by
    have := hD.isTwoDesign.one_lt_blockSize; have := hD.isTwoDesign.blockSize_lt_pred; omega
  exact (Nat.eq_of_mul_eq_mul_left hv hmul).symm

/-- Every symmetric `2-(v, k, l)` design satisfies `k * (k - 1) = l * (v - 1)`. -/
theorem mul_pred_eq (hD : IsSymmetricTwoDesign blocks v k l) : k * (k - 1) = l * (v - 1) := by
  have hv : 0 < Fintype.card P := by
    have := hD.isTwoDesign.card_ground; have := hD.isTwoDesign.one_lt_blockSize
    have := hD.isTwoDesign.blockSize_lt_pred; omega
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hv
  have hp := hD.isTwoDesign.card_pointPencil_mul_eq p
  rw [hD.isTwoDesign.card_pointPencil_eq p, hD.replication_eq_k] at hp
  exact hp

/-- Every symmetric `2-(v, k, l)` design satisfies `l < k`. -/
lemma lambda_lt_k (hD : IsSymmetricTwoDesign blocks v k l) : l < k := by
  have h1 := hD.mul_pred_eq
  have hk1 := hD.isTwoDesign.one_lt_blockSize
  have hkv := hD.isTwoDesign.blockSize_lt_pred
  have hlt : l * (v - 1) < k * (v - 1) := by
    rw [← h1]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Ryser's theorem** for symmetric `2-(v, k, l)` designs: any two distinct blocks intersect in
exactly `l` points. -/
theorem blockInter_card_eq [DecidableEq P] (hD : IsSymmetricTwoDesign blocks v k l) {b₁ b₂ : B}
    (hne : b₁ ≠ b₂) : (blocks b₁ ∩ blocks b₂).card = l := by
  have := hD.isTwoDesign.configurationIsBlockDesign
  have hcard : Nat.card P = Nat.card (Line blocks) := by
    rw [Nat.card_eq_fintype_card, Line.card_eq, Nat.card_eq_fintype_card,
      hD.isTwoDesign.card_ground, hD.card_blocks]
  have hP : 2 ≤ Nat.card P := by
    rw [Nat.card_eq_fintype_card, hD.isTwoDesign.card_ground]
    have := hD.isTwoDesign.one_lt_blockSize; have := hD.isTwoDesign.blockSize_lt_pred; omega
  have hk : k < Nat.card P := by
    rw [Nat.card_eq_fintype_card, hD.isTwoDesign.card_ground]
    have := hD.isTwoDesign.blockSize_lt_pred; omega
  have hlne : (⟨b₁⟩ : Line blocks) ≠ ⟨b₂⟩ := fun h ↦ hne (Line.ext_iff.mp h)
  have hbic := Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq
    (P := P) (L := Line blocks) (k := k) (m := l) hcard hP hk hD.pos_lambda hlne
  rw [← hbic, Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
  have e : {p : P // p ∈ (⟨b₁⟩ : Line blocks) ∧ p ∈ (⟨b₂⟩ : Line blocks)} ≃
      {p : P // p ∈ blocks b₁ ∩ blocks b₂} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_inter.symm
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Every symmetric `2-(v, k, l)` design is simple: distinct block indices have distinct point
sets. -/
theorem injective_blocks (hD : IsSymmetricTwoDesign blocks v k l) : Function.Injective blocks := by
  classical
  intro b₁ b₂ heq
  by_contra hne
  have hinter := hD.blockInter_card_eq hne
  rw [heq, Finset.inter_self, hD.isTwoDesign.card_block b₂] at hinter
  exact hD.lambda_lt_k.ne' hinter

end IsSymmetricTwoDesign

/-- Design isomorphism preserves and reflects `IsSymmetricTwoDesign`. -/
theorem iso_isSymmetricTwoDesign_iff {P₁ B₁ P₂ B₂ : Type*} [Fintype P₁] [Fintype B₁]
    [Fintype P₂] [Fintype B₂] {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) {v k l : ℕ} :
    IsSymmetricTwoDesign blocks₁ v k l ↔ IsSymmetricTwoDesign blocks₂ v k l := by
  have hcard : Fintype.card B₁ = Fintype.card B₂ := Fintype.card_congr (Iso.blockEquiv e)
  exact and_congr (iso_isTwoDesign_iff e) (by rw [hcard])

/-- Bridge between `IsSymmetricTwoDesign` on a subtype of `S : Finset (Finset P)` and
`Finset.IsSymmetricBIBD`. -/
theorem isSymmetricTwoDesign_subtype_iff_isSymmetricBIBD [Fintype P] {S : Finset (Finset P)}
    {v k l : ℕ} :
    IsSymmetricTwoDesign (Subtype.val : S → Finset P) v k l ↔
      1 < k ∧ k < v - 1 ∧ S.IsSymmetricBIBD v k l := by
  rw [isSymmetricTwoDesign_iff, Finset.isSymmetricBIBD_iff]
  constructor
  · intro h
    have hbibd := (isTwoDesign_subtype_iff_isBIBD.mp ⟨h.1,
      IsSymmetricTwoDesign.pos_lambda h⟩)
    exact ⟨hbibd.1, hbibd.2.1, hbibd.2.2, by simpa using h.2⟩
  · rintro ⟨hk1, hkv, hbibd, hcard⟩
    exact ⟨(isTwoDesign_subtype_iff_isBIBD.mpr ⟨hk1, hkv, hbibd⟩).1, by simpa using hcard⟩

end SymmetricTwoDesign

section DualAndSelfDual

variable {P B : Type*}

/-- The dual block family `P → Finset B` of an indexed block family `blocks : B → Finset P`,
sending each point `p : P` to its point-pencil `{b : B | p ∈ blocks b}`. -/
noncomputable def dualBlocks [Fintype B] (blocks : B → Finset P) : P → Finset B :=
  fun p ↦ pointPencil blocks p

/-- Definitional unfolding of `dualBlocks`. -/
lemma dualBlocks_def [Fintype B] (blocks : B → Finset P) :
    dualBlocks blocks = fun p ↦ pointPencil blocks p := rfl

/-- A block index `b` lies in `dualBlocks blocks p` iff `p ∈ blocks b`. -/
@[simp, grind =]
lemma mem_dualBlocks_iff [Fintype B] {blocks : B → Finset P} {p : P} {b : B} :
    b ∈ dualBlocks blocks p ↔ p ∈ blocks b :=
  mem_pointPencil blocks

/-- Taking `dualBlocks` twice recovers the original block family. -/
@[simp, grind =]
lemma dualBlocks_dualBlocks [Fintype P] [Fintype B] (blocks : B → Finset P) :
    dualBlocks (dualBlocks blocks) = blocks := by
  funext b; ext p; simp

/-- Canonical configuration isomorphism between `(B, Line (dualBlocks blocks))` and the
`Configuration.Dual` of `(P, Line blocks)`. -/
theorem dualBlocks_iso_configurationDual [Fintype B] (blocks : B → Finset P) :
    Nonempty (@Configuration.Iso B (Line (dualBlocks blocks))
      (Configuration.Dual (Line blocks)) (Configuration.Dual P)
      Line.instMembership (Configuration.instMembershipDual P (Line blocks))) :=
  ⟨@Configuration.Iso.mk B (Line (dualBlocks blocks))
      (Configuration.Dual (Line blocks)) (Configuration.Dual P)
      Line.instMembership (Configuration.instMembershipDual P (Line blocks))
      ((Line.equiv blocks).symm.trans Configuration.Dual.toDual)
      ((Line.equiv (dualBlocks blocks)).trans Configuration.Dual.toDual)
      (fun {_ _} ↦ (mem_dualBlocks_iff (blocks := blocks)).symm)⟩

/-- The dual of a symmetric `2-(v, k, l)` design is again a symmetric `2-(v, k, l)` design. -/
theorem IsSymmetricTwoDesign.dual [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}
    (hD : IsSymmetricTwoDesign blocks v k l) :
    IsSymmetricTwoDesign (dualBlocks blocks) v k l := by
  classical
  refine ⟨?_, hD.isTwoDesign.card_ground⟩
  rw [isTwoDesign_iff_filter]
  refine ⟨hD.card_blocks, hD.isTwoDesign.one_lt_blockSize, hD.isTwoDesign.blockSize_lt_pred,
    fun p ↦ by rw [dualBlocks_def, hD.isTwoDesign.card_pointPencil_eq p, hD.replication_eq_k],
    fun b₁ b₂ hne ↦ ?_⟩
  rw [← hD.blockInter_card_eq hne]
  congr 1; ext p; simp [Finset.mem_inter]

/-- Duality characterization for `2`-designs: for any `2-(v, k, l)` design `blocks`, its dual
`dualBlocks blocks` is a `2`-design (for some parameters `(v', k', l')`) if and only if `blocks` is
symmetric. -/
theorem IsTwoDesign.dual_isTwoDesign_iff_isSymmetric [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hD : IsTwoDesign blocks v k l) :
    (∃ v' k' l', IsTwoDesign (dualBlocks blocks) v' k' l') ↔
      IsSymmetricTwoDesign blocks v k l := by
  constructor
  · rintro ⟨v', k', l', hdual⟩
    have hBpos : 0 < Fintype.card B := by
      have := hdual.card_ground; have := hdual.one_lt_blockSize
      have := hdual.blockSize_lt_pred; omega
    have hl : 0 < l := hD.pos_lambda_of_nonempty (Fintype.card_pos_iff.mp hBpos)
    have hl'_pos : 0 < l' := by
      have hv : 0 < Fintype.card P := by
        have := hD.card_ground; have := hD.one_lt_blockSize; have := hD.blockSize_lt_pred; omega
      exact hdual.pos_lambda_of_nonempty (Fintype.card_pos_iff.mp hv)
    have hle₁ : Fintype.card P ≤ Fintype.card B := hD.card_points_le_card_blocks hl
    have hle₂ : Fintype.card B ≤ Fintype.card P := hdual.card_points_le_card_blocks hl'_pos
    exact ⟨hD, (le_antisymm hle₂ hle₁).trans hD.card_ground⟩
  · intro hsym
    exact ⟨v, k, l, hsym.dual.isTwoDesign⟩

/-- A block family `blocks : B → Finset P` is self-dual if it is isomorphic to its dual
`dualBlocks blocks`. -/
def IsSelfDual [Fintype B] (blocks : B → Finset P) : Prop :=
  Nonempty (Iso blocks (dualBlocks blocks))

/-- Definitional unfolding of `IsSelfDual`. -/
lemma isSelfDual_def [Fintype B] (blocks : B → Finset P) :
    IsSelfDual blocks = Nonempty (Iso blocks (dualBlocks blocks)) := rfl

/-- Characterization of `IsSelfDual` as existence of an isomorphism between `blocks` and
`dualBlocks blocks`. -/
@[simp, grind =]
lemma isSelfDual_iff [Fintype B] {blocks : B → Finset P} :
    IsSelfDual blocks ↔ Nonempty (Iso blocks (dualBlocks blocks)) := Iff.rfl

/-- An isomorphism `Iso blocks₁ blocks₂` induces an isomorphism between their duals. -/
noncomputable def dualBlocksIso {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    Iso (dualBlocks blocks₁) (dualBlocks blocks₂) :=
  Iso.mkOfEquivs (Iso.blockEquiv e) e.pointEquiv fun b p ↦ by
    simp only [mem_dualBlocks_iff]; exact Iso.mem_blocks_iff e p b

/-- Definitional unfolding of `dualBlocksIso`. -/
lemma dualBlocksIso_def {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    dualBlocksIso e =
      Iso.mkOfEquivs (Iso.blockEquiv e) e.pointEquiv
        (fun b p ↦ by simp only [mem_dualBlocks_iff]; exact Iso.mem_blocks_iff e p b) := rfl

/-- The point bijection of `dualBlocksIso e` is `Iso.blockEquiv e`. -/
@[simp, grind =]
lemma pointEquiv_dualBlocksIso {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    (dualBlocksIso e).pointEquiv = Iso.blockEquiv e := rfl

/-- The block bijection of `dualBlocksIso e` is `e.pointEquiv`. -/
@[simp, grind =]
lemma blockEquiv_dualBlocksIso {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    Iso.blockEquiv (dualBlocksIso e) = e.pointEquiv :=
  Iso.blockEquiv_mkOfEquivs _ _ _

/-- Design isomorphism preserves and reflects `IsSelfDual`. -/
theorem iso_isSelfDual_iff {P₁ B₁ P₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    IsSelfDual blocks₁ ↔ IsSelfDual blocks₂ :=
  ⟨fun ⟨d⟩ ↦ ⟨e.symm.trans (d.trans (dualBlocksIso e))⟩,
    fun ⟨d⟩ ↦ ⟨e.trans (d.trans (dualBlocksIso e.symm))⟩⟩

/-- Every design isomorphism `e : Iso blocks₁ blocks₂` induces a group isomorphism between their
full automorphism groups `Aut blocks₁ ≃* Aut blocks₂` via conjugation. -/
def iso_autMulEquiv {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) : Aut blocks₁ ≃* Aut blocks₂ where
  toFun g := ⟨e.symm.trans (g.toIso.trans e)⟩
  invFun h := ⟨e.trans (h.toIso.trans e.symm)⟩
  left_inv g := by ext <;> simp [Configuration.Iso.trans_assoc]
  right_inv h := by ext <;> simp [Configuration.Iso.trans_assoc]
  map_mul' g₁ g₂ := by ext <;> simp [Configuration.Iso.trans_assoc]

/-- Forward evaluation of `iso_autMulEquiv` on an automorphism `g`. -/
@[simp, grind =]
lemma iso_autMulEquiv_apply {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (g : Aut blocks₁) :
    (iso_autMulEquiv e g).toIso = e.symm.trans (g.toIso.trans e) := rfl

/-- Inverse evaluation of `iso_autMulEquiv` on an automorphism `h`. -/
@[simp, grind =]
lemma iso_autMulEquiv_symm_apply {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (h : Aut blocks₂) :
    ((iso_autMulEquiv e).symm h).toIso = e.trans (h.toIso.trans e.symm) := rfl

/-- Any self-dual finite block family has equally many points and blocks. -/
theorem IsSelfDual.card_points_eq_card_blocks [Fintype P] [Fintype B] {blocks : B → Finset P}
    (h : IsSelfDual blocks) : Fintype.card P = Fintype.card B := by
  obtain ⟨e⟩ := h
  exact Fintype.card_congr e.pointEquiv

end DualAndSelfDual

section PRankAndHamada

variable {P B : Type*}

/-- The `p`-rank of an indexed block family `blocks : B → Finset P`: the rank of its `B × P`
incidence matrix over `ZMod p`. -/
noncomputable def pRank [Fintype P] (p : ℕ) (blocks : B → Finset P) : ℕ :=
  (incidenceMatrix (ZMod p) blocks).rank

/-- Definitional unfolding of `pRank`. -/
lemma pRank_def [Fintype P] (p : ℕ) (blocks : B → Finset P) :
    pRank p blocks = (incidenceMatrix (ZMod p) blocks).rank := rfl

/-- Over any field `F` of prime characteristic `p`, the rank of `incidenceMatrix F blocks` equals
`pRank p blocks`. -/
theorem pRank_eq_rank_of_charP [Fintype P] [Finite B] {p : ℕ} [Fact p.Prime] (F : Type*)
    [Field F] [CharP F p] (blocks : B → Finset P) :
    pRank p blocks = (incidenceMatrix F blocks).rank := by
  have hmap : incidenceMatrix F blocks =
      (incidenceMatrix (ZMod p) blocks).map (ZMod.castHom dvd_rfl F) := by
    ext b x
    by_cases hx : x ∈ blocks b <;> simp [hx]
  rw [pRank_def, hmap, Matrix.rank_map]

/-- Design isomorphisms preserve `pRank`. -/
theorem iso_pRank_eq {P₁ B₁ P₂ B₂ : Type*} [Fintype P₁] [Fintype P₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (p : ℕ) :
    pRank p blocks₁ = pRank p blocks₂ := by
  have hsub : (incidenceMatrix (ZMod p) blocks₂).submatrix (Iso.blockEquiv e) e.pointEquiv =
      incidenceMatrix (ZMod p) blocks₁ := by
    ext b x
    by_cases h : x ∈ blocks₁ b
    · have h' : e.pointEquiv x ∈ blocks₂ (Iso.blockEquiv e b) := (Iso.mem_blocks_iff e x b).mpr h
      simp [h, h']
    · have h' : e.pointEquiv x ∉ blocks₂ (Iso.blockEquiv e b) :=
        mt (Iso.mem_blocks_iff e x b).mp h
      simp [h, h']
  rw [pRank_def, pRank_def, ← hsub,
    Matrix.rank_submatrix (incidenceMatrix (ZMod p) blocks₂) (Iso.blockEquiv e) e.pointEquiv]

private lemma sub_one_le_rank_smul_one_add_smul_ones {K P : Type*} [Field K] [Fintype P]
    [DecidableEq P] {a b : K} (ha : a ≠ 0) :
    Fintype.card P - 1 ≤ (a • (1 : Matrix P P K) + b • Matrix.of fun _ _ ↦ (1 : K)).rank := by
  let J : Matrix P P K := Matrix.of fun _ _ ↦ 1
  have hbJ : (b • J).rank ≤ 1 := by
    have hmul : b • J = Matrix.of (fun (_ : P) (_ : Fin 1) ↦ b) *
        Matrix.of (fun (_ : Fin 1) (_ : P) ↦ (1 : K)) := by
      ext i j; simp [J, Matrix.mul_apply]
    exact (Matrix.rank_le_iff_exists_eq_mul (b • J) 1).mpr ⟨_, _, hmul⟩
  have haI : (a • (1 : Matrix P P K)).rank = Fintype.card P := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (IsUnit.mk0 a ha).mem_nonZeroDivisors,
      Matrix.rank_one]
  have hsplit : a • (1 : Matrix P P K) = (a • (1 : Matrix P P K) + b • J) + (-(b • J)) := by
    abel
  have hle : Fintype.card P ≤ (a • (1 : Matrix P P K) + b • J).rank + (b • J).rank := by
    calc Fintype.card P = (a • (1 : Matrix P P K)).rank := haI.symm
      _ = ((a • (1 : Matrix P P K) + b • J) + (-(b • J))).rank := by rw [← hsplit]
      _ ≤ (a • (1 : Matrix P P K) + b • J).rank + (-(b • J)).rank := Matrix.rank_add_le _ _
      _ = (a • (1 : Matrix P P K) + b • J).rank + (b • J).rank := by rw [Matrix.rank_neg]
  change Fintype.card P - 1 ≤ (a • (1 : Matrix P P K) + b • J).rank
  omega

/-- **Hamada's `p`-rank lower bound** for `2-(v, k, l)` designs: for a prime `p` not dividing the
order `r - l` (where `r = l * (v - 1) / (k - 1)` is the replication number), the `p`-rank of the
incidence matrix is at least `v - 1`. -/
theorem IsTwoDesign.sub_one_le_pRank_of_not_dvd [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k l p : ℕ} [Fact p.Prime] (hD : IsTwoDesign blocks v k l)
    (hp : ¬ p ∣ l * (v - 1) / (k - 1) - l) :
    v - 1 ≤ pRank p blocks := by
  classical
  let r : ℕ := l * (v - 1) / (k - 1)
  have hcfg := hD.configurationIsBlockDesign
  have h1 := hD.isOneDesign
  have hpr : Configuration.IsPointRegular P (Line blocks) r := h1.isTactical.toIsPointRegular
  have hgram := Configuration.incidenceMatrix_mul_transpose_eq (ZMod p) P (Line blocks)
    (r := r) (m := l)
  have hA : (incidenceMatrix (ZMod p) blocks)ᵀ * incidenceMatrix (ZMod p) blocks =
      Configuration.incidenceMatrix (ZMod p) P (Line blocks) *
        (Configuration.incidenceMatrix (ZMod p) P (Line blocks))ᵀ := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply, ← (Line.equiv blocks).sum_comp]
    rfl
  have hl_le_r : l ≤ r := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · exact Nat.zero_le r
    · have hP2 : 2 ≤ Fintype.card P := by
        have := hD.card_ground; have := hD.one_lt_blockSize; have := hD.blockSize_lt_pred; omega
      have hklt : k < Fintype.card P := by
        have := hD.card_ground; have := hD.blockSize_lt_pred; omega
      have hlt := Configuration.IsBlockDesign.lt_replicationNumber_of_fintypeCard
        (P := P) (L := Line blocks) (k := k) (m := l) hP2 hklt hl_pos
      rw [Configuration.replicationNumber_eq_fintypeCard, hD.card_ground, mul_comm] at hlt
      exact hlt.le
  have ha_ne : ((r : ZMod p) - (l : ZMod p)) ≠ 0 := by
    rw [← Nat.cast_sub hl_le_r, Ne, ZMod.natCast_eq_zero_iff]
    exact hp
  have hlb := sub_one_le_rank_smul_one_add_smul_ones (P := P) (b := (l : ZMod p)) ha_ne
  rw [hD.card_ground, ← hgram, ← hA] at hlb
  exact hlb.trans (Matrix.rank_mul_le_right _ _)

/-- **Hamada's `p`-rank lower bound** for symmetric `2-(v, k, l)` designs: for a prime `p` not
dividing `k - l`, the `p`-rank of the incidence matrix is at least `v - 1`. -/
theorem IsSymmetricTwoDesign.sub_one_le_pRank_of_not_dvd [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l p : ℕ} [Fact p.Prime] (hD : IsSymmetricTwoDesign blocks v k l)
    (hp : ¬ p ∣ k - l) :
    v - 1 ≤ pRank p blocks := by
  have hp' : ¬ p ∣ l * (v - 1) / (k - 1) - l := by rwa [hD.replication_eq_k]
  exact hD.isTwoDesign.sub_one_le_pRank_of_not_dvd hp'

end PRankAndHamada

section ConcreteWitnesses

/-- The `7` blocks of the Fano plane on `ZMod 7`, indexed by the development of the Paley
difference set `{1, 2, 4}`. -/
def fanoBlocks : Finset.paleySevenDiffSet.differenceSetDevelopment → Finset (ZMod 7) :=
  Subtype.val

/-- Definitional unfolding of `fanoBlocks`. -/
lemma fanoBlocks_def :
    fanoBlocks = (Subtype.val :
      Finset.paleySevenDiffSet.differenceSetDevelopment → Finset (ZMod 7)) := rfl

/-- Evaluation of `fanoBlocks` on a development block. -/
@[simp, grind =]
lemma fanoBlocks_apply (b : Finset.paleySevenDiffSet.differenceSetDevelopment) :
    fanoBlocks b = b.1 := rfl

/-- The Fano plane `fanoBlocks` is a symmetric `2-(7, 3, 1)` design. -/
theorem isSymmetricTwoDesign_fano : IsSymmetricTwoDesign fanoBlocks 7 3 1 :=
  isSymmetricTwoDesign_subtype_iff_isSymmetricBIBD.mpr
    ⟨by decide, by decide, Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet⟩

/-- The Fano plane `fanoBlocks` is a `2-(7, 3, 1)` design. -/
theorem isTwoDesign_fano : IsTwoDesign fanoBlocks 7 3 1 :=
  isSymmetricTwoDesign_fano.isTwoDesign

/-- The Fano plane `fanoBlocks` is self-dual, witnessed by the negation polarity
`p ↦ D - p` on `ZMod 7`. -/
theorem isSelfDual_fano : IsSelfDual fanoBlocks := by
  let f : ZMod 7 → Finset.paleySevenDiffSet.differenceSetDevelopment :=
    fun g ↦ ⟨Finset.paleySevenDiffSet.image (· + g),
      Finset.mem_differenceSetDevelopment_iff.mpr ⟨g, rfl⟩⟩
  have hfinj : Function.Injective f := fun g₁ g₂ h ↦
    Finset.isDifferenceSet_paleySevenDiffSet.injective_image_add_right (by decide) (by decide)
      (congrArg Subtype.val h)
  have hfsurj : Function.Surjective f := fun ⟨β, hβ⟩ ↦ by
    obtain ⟨g, rfl⟩ := Finset.mem_differenceSetDevelopment_iff.mp hβ
    exact ⟨g, rfl⟩
  let eG : ZMod 7 ≃ Finset.paleySevenDiffSet.differenceSetDevelopment :=
    Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let negEquiv : ZMod 7 ≃ ZMod 7 := Equiv.neg (ZMod 7)
  let ptEquiv : ZMod 7 ≃ Finset.paleySevenDiffSet.differenceSetDevelopment :=
    negEquiv.trans eG
  let blkEquiv : Finset.paleySevenDiffSet.differenceSetDevelopment ≃ ZMod 7 :=
    eG.symm.trans negEquiv
  refine ⟨Iso.mkOfEquivs ptEquiv blkEquiv fun x b ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hfsurj b
  have h1 : blkEquiv (f g) = -g := by
    change negEquiv (eG.symm (eG g)) = -g
    rw [eG.symm_apply_apply]; rfl
  have h2 : ptEquiv x = f (-x) := rfl
  rw [mem_dualBlocks_iff, h1, h2]
  change -g ∈ Finset.paleySevenDiffSet.image (· + -x) ↔
    x ∈ Finset.paleySevenDiffSet.image (· + g)
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, hdg⟩
    refine ⟨d, hd, ?_⟩
    have := congrArg (· + x + g) hdg
    abel_nf at this ⊢
    exact this
  · rintro ⟨d, hd, hdg⟩
    refine ⟨d, hd, ?_⟩
    have := congrArg (· - x - g) hdg
    abel_nf at this ⊢
    exact this

private def fanoTranslate (g : ZMod 7) : Finset.paleySevenDiffSet.differenceSetDevelopment :=
  ⟨Finset.paleySevenDiffSet.image (· + g), Finset.mem_differenceSetDevelopment_iff.mpr ⟨g, rfl⟩⟩

private lemma fanoTranslate_injective : Function.Injective fanoTranslate := fun _ _ h ↦
  Finset.isDifferenceSet_paleySevenDiffSet.injective_image_add_right (by decide) (by decide)
    (congrArg Subtype.val h)

private lemma fanoTranslate_surjective : Function.Surjective fanoTranslate := fun ⟨_, hβ⟩ ↦ by
  obtain ⟨g, rfl⟩ := Finset.mem_differenceSetDevelopment_iff.mp hβ
  exact ⟨g, rfl⟩

private def fanoCyclicMatrix : Matrix (ZMod 7) (ZMod 7) (ZMod 2) :=
  Matrix.of fun g x ↦ if x ∈ Finset.paleySevenDiffSet.image (· + g) then 1 else 0

private lemma fanoCyclicMatrix_eq_submatrix :
    fanoCyclicMatrix = (incidenceMatrix (ZMod 2) fanoBlocks).submatrix
      (Equiv.ofBijective fanoTranslate ⟨fanoTranslate_injective, fanoTranslate_surjective⟩)
      (Equiv.refl (ZMod 7)) := by
  ext g x
  change (if x ∈ Finset.paleySevenDiffSet.image (· + g) then (1 : ZMod 2) else 0) =
    incidenceMatrix (ZMod 2) fanoBlocks (fanoTranslate g) x
  rw [incidenceMatrix_apply]; rfl

private lemma pRank_fano_eq_rank_cyclic : pRank 2 fanoBlocks = fanoCyclicMatrix.rank := by
  rw [pRank_def, fanoCyclicMatrix_eq_submatrix, Matrix.rank_submatrix]

private def fanoFactorL : Matrix (ZMod 7) (Fin 4) (ZMod 2) :=
  Matrix.of fun g i ↦ fanoCyclicMatrix g (i.1 : ZMod 7)

private def fanoFactorR : Matrix (Fin 4) (ZMod 7) (ZMod 2) :=
  Matrix.of fun i x ↦
    if (x : ZMod 7) = (i.1 : ZMod 7) then 1
    else if x = 4 ∧ (i = 0 ∨ i = 2 ∨ i = 3) then 1
    else if x = 5 ∧ (i = 0 ∨ i = 1 ∨ i = 2) then 1
    else if x = 6 ∧ (i = 1 ∨ i = 2 ∨ i = 3) then 1
    else 0

private lemma fanoCyclicMatrix_eq_mul : fanoCyclicMatrix = fanoFactorL * fanoFactorR := by
  ext g x
  fin_cases g <;> fin_cases x <;> decide

private def fanoMinorRows : Fin 4 ↪ ZMod 7 :=
  ⟨fun i ↦ (i.1 : ZMod 7), by intro i j h; revert i j h; decide⟩

private def fanoMinorCols : Fin 4 ↪ ZMod 7 :=
  ⟨fun i ↦ (i.1 : ZMod 7), by intro i j h; revert i j h; decide⟩

private lemma det_fanoMinor_ne_zero :
    (fanoCyclicMatrix.submatrix fanoMinorRows fanoMinorCols).det ≠ 0 := by
  decide

/-- The `2`-rank of the Fano plane `fanoBlocks` equals `4`. -/
theorem pRank_two_fano : pRank 2 fanoBlocks = 4 := by
  rw [pRank_fano_eq_rank_cyclic]
  refine le_antisymm ?_ ?_
  · exact (Matrix.rank_le_iff_exists_eq_mul fanoCyclicMatrix 4).mpr
      ⟨fanoFactorL, fanoFactorR, fanoCyclicMatrix_eq_mul⟩
  · exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨fanoMinorRows, fanoMinorCols, det_fanoMinor_ne_zero⟩

/-- The `7` blocks of the complement of the Fano plane on `ZMod 7`: translates of
`{0, 3, 5, 6} = univ \ {1, 2, 4}`. -/
def fanoComplBlocks : ZMod 7 → Finset (ZMod 7) :=
  fun g ↦ (Finset.paleySevenDiffSet.image (· + g))ᶜ

/-- Definitional unfolding of `fanoComplBlocks`. -/
lemma fanoComplBlocks_def :
    fanoComplBlocks = fun g : ZMod 7 ↦ (Finset.paleySevenDiffSet.image (· + g))ᶜ := rfl

/-- Membership in `fanoComplBlocks g`. -/
@[simp, grind =]
lemma mem_fanoComplBlocks_iff {g x : ZMod 7} :
    x ∈ fanoComplBlocks g ↔ x ∉ Finset.paleySevenDiffSet.image (· + g) := by
  simp [fanoComplBlocks_def]

/-- The Fano complement `fanoComplBlocks` is a symmetric `2-(7, 4, 2)` design. -/
theorem isSymmetricTwoDesign_fanoCompl : IsSymmetricTwoDesign fanoComplBlocks 7 4 2 := by
  rw [isSymmetricTwoDesign_iff, isTwoDesign_iff_filter]
  refine ⟨⟨ZMod.card 7, by decide, by decide, ?_, ?_⟩, ZMod.card 7⟩
  · intro g; revert g; decide
  · intro p₁ p₂ hne; revert p₁ p₂ hne; decide

/-- Negative non-tautology witness: the empty block family `Empty → Finset P` is never a
`2-(v, k, l)` design when `0 < l`. -/
theorem not_isTwoDesign_empty {P : Type*} [Fintype P] {v k l : ℕ} (hl : 0 < l) :
    ¬ IsTwoDesign (Empty.elim : Empty → Finset P) v k l :=
  fun h ↦ isEmptyElim (h.nonempty_blocks_of_pos_lambda hl).some

end ConcreteWitnesses

end Papers.arxiv_2108_02529

end
