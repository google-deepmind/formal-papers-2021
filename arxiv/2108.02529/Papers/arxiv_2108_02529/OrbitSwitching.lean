module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.OrbitMatrix
public import Papers.arxiv_2108_02529.Switching

/-!
# Orbit-Matrix Switching, Derived Designs, and Symmetric `(64, 28, 12)` Designs

This module formalizes direct orbit-matrix switching for `2`-designs, its application to
Frobenius-group-of-order-`21` and cyclic-subgroup-of-order-`7` orbit matrices of symmetric
`(64, 28, 12)` Menon designs, and the derived-design and automorphism-order non-isomorphism
criteria from `arXiv:2108.02529v2` (Section 3.1, Examples 5–6 and Remark 7).

## Main declarations

- `IsOrbitSwitchingSet`, `switchOrbitMatrix`, `IsOrbitMatrix.card_biUnion_blockOrbit`,
  `IsOrbitMatrix.isSwitchingSet_biUnion_iff`, `IsOrbitMatrix.isSwitchingSet_biUnion`,
  `IsOrbitMatrix.switchBlocks_biUnion`, `IsOrbitMatrix.isSymmetricTwoDesign_switchBlocks_biUnion`,
  `IsOrbitMatrix.sum_orbitEntry_mul_eq_of_isSymmetricTwoDesign`: orbit-switching sets,
  orbit-matrix switching, lifting to `S₁.biUnion B_orb`, and second-moment tactical identities.
- `AreOrbitMatricesIsomorphic`, `AreOrbitMatricesIsomorphic.switchOrbitMatrix`: orbit-matrix
  isomorphism (equivalence relation and compatibility with orbit switching).
- `frob21OrbitLengths`, `frob21Order7OrbitLengths`, `orbitMatrixM1`, `orbitMatrixM2`,
  `orbitMatrixM3`, `orbitMatrixM3Prime`, `menon64OrbitMatrices_second_moment`,
  `frob21CollapseIndex`: symmetric `(64, 28, 12)` orbit matrices `M₁, M₂, M₃, M₃'`, first- and
  second-moment identities, switching equivalences, non-isomorphisms, and `Fin 10 → Fin 8`
  collapse and symmetry breaking under standard Lean axioms.
- `derivedBlocks`, `IsSymmetricTwoDesign.isTwoDesign_derivedBlocks`, `IsQuasiSymmetric`,
  `iso_isQuasiSymmetric_iff`, `iso_derivedBlocks`, `isEmpty_iso_of_dvd_card_aut`,
  `isEmpty_iso_of_not_isQuasiSymmetric_derivedBlocks`: Remark 7 derived `2-(k, l, l - 1)` designs,
  quasi-symmetry, and automorphism-order / non-quasi-symmetric derived obstructions.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Abstract (line 46) and Section 1 (line 94): `IsOrbitSwitchingSet`, `switchOrbitMatrix`,
    `IsOrbitMatrix.isSwitchingSet_biUnion`, `IsOrbitMatrix.switchBlocks_biUnion`.
  - Section ``, Example 5 (lines 183–227) and Example 6 (lines 229–272):
    `orbitMatrixM1`, `orbitMatrixM2`, `orbitMatrixM3`, `orbitMatrixM3Prime`,
    `menon64OrbitMatrices_row_and_col_sums`, `menon64OrbitMatrices_second_moment`, switching sets,
    isomorphisms, non-isomorphisms, and subgroup-orbit collapse.
  - Remark 7 (lines 274–280): `derivedBlocks`, `IsSymmetricTwoDesign.isTwoDesign_derivedBlocks`,
    `IsQuasiSymmetric`, `isEmpty_iso_of_dvd_card_aut`,
    `isEmpty_iso_of_not_isQuasiSymmetric_derivedBlocks`.

## Formalization Notes

None.
-/

@[expose] public section

open BlockIncidence

namespace Papers.arxiv_2108_02529

section OrbitSwitchingDefs

variable {S J : Type*}

/-- A subset of block-orbit indices `S₁ : Finset S` is an orbit-switching set of `O : Matrix S J ℕ`
with point-orbit lengths `pLen` and block-orbit lengths `bLen` when every point orbit `j` is
missed by `S₁`, covered by `S₁`, or incident with half of `∑ s ∈ S₁, bLen s`. -/
def IsOrbitSwitchingSet (O : Matrix S J ℕ) (pLen : J → ℕ) (bLen : S → ℕ) (S₁ : Finset S) : Prop :=
  ∀ j : J, (∀ s ∈ S₁, O s j = 0) ∨ (∀ s ∈ S₁, O s j = pLen j) ∨
    2 * (∑ s ∈ S₁, O s j * bLen s) = pLen j * (∑ s ∈ S₁, bLen s)

/-- Definitional unfolding of `IsOrbitSwitchingSet`. -/
lemma isOrbitSwitchingSet_def (O : Matrix S J ℕ) (pLen : J → ℕ) (bLen : S → ℕ) (S₁ : Finset S) :
    IsOrbitSwitchingSet O pLen bLen S₁ =
      ∀ j : J, (∀ s ∈ S₁, O s j = 0) ∨ (∀ s ∈ S₁, O s j = pLen j) ∨
        2 * (∑ s ∈ S₁, O s j * bLen s) = pLen j * (∑ s ∈ S₁, bLen s) := rfl

/-- Characterization of `IsOrbitSwitchingSet`. -/
@[simp, grind =]
lemma isOrbitSwitchingSet_iff {O : Matrix S J ℕ} {pLen : J → ℕ} {bLen : S → ℕ} {S₁ : Finset S} :
    IsOrbitSwitchingSet O pLen bLen S₁ ↔
      ∀ j : J, (∀ s ∈ S₁, O s j = 0) ∨ (∀ s ∈ S₁, O s j = pLen j) ∨
        2 * (∑ s ∈ S₁, O s j * bLen s) = pLen j * (∑ s ∈ S₁, bLen s) := Iff.rfl

/-- Decidability of `IsOrbitSwitchingSet` on finite point-orbit index types. -/
instance instDecidableIsOrbitSwitchingSet [Fintype J] (O : Matrix S J ℕ) (pLen : J → ℕ)
    (bLen : S → ℕ) (S₁ : Finset S) : Decidable (IsOrbitSwitchingSet O pLen bLen S₁) :=
  inferInstanceAs <| Decidable <| ∀ j : J, (∀ s ∈ S₁, O s j = 0) ∨ (∀ s ∈ S₁, O s j = pLen j) ∨
    2 * (∑ s ∈ S₁, O s j * bLen s) = pLen j * (∑ s ∈ S₁, bLen s)

/-- Orbit-matrix switching transformation wrt `S₁ : Finset S`: complements `O s j` to
`pLen j - O s j` when `s ∈ S₁` and column `j` is neither all-zero nor all-`pLen j` on `S₁`. -/
def switchOrbitMatrix [DecidableEq S] (O : Matrix S J ℕ) (pLen : J → ℕ) (S₁ : Finset S) :
    Matrix S J ℕ :=
  Matrix.of fun s j ↦
    if s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = pLen j) then pLen j - O s j
    else O s j

/-- Definitional unfolding of `switchOrbitMatrix`. -/
lemma switchOrbitMatrix_def [DecidableEq S] (O : Matrix S J ℕ) (pLen : J → ℕ) (S₁ : Finset S) :
    switchOrbitMatrix O pLen S₁ = Matrix.of fun s j ↦
      if s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = pLen j) then pLen j - O s j
      else O s j := rfl

/-- Entrywise evaluation of `switchOrbitMatrix`. -/
@[simp, grind =]
lemma switchOrbitMatrix_apply [DecidableEq S] (O : Matrix S J ℕ) (pLen : J → ℕ) (S₁ : Finset S)
    (s : S) (j : J) :
    switchOrbitMatrix O pLen S₁ s j =
      if s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = pLen j) then pLen j - O s j
      else O s j := rfl

private lemma switchOrbitMatrix_apply_of_active [DecidableEq S] {O : Matrix S J ℕ}
    {pLen : J → ℕ} {S₁ : Finset S} {s : S} {j : J}
    (h : s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = pLen j)) :
    switchOrbitMatrix O pLen S₁ s j = pLen j - O s j :=
  (switchOrbitMatrix_apply O pLen S₁ s j).trans (ite_eq_left_iff.mpr fun hc ↦ (hc h).elim)

private lemma switchOrbitMatrix_apply_of_not_active [DecidableEq S] {O : Matrix S J ℕ}
    {pLen : J → ℕ} {S₁ : Finset S} {s : S} {j : J}
    (h : ¬ (s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = pLen j))) :
    switchOrbitMatrix O pLen S₁ s j = O s j :=
  (switchOrbitMatrix_apply O pLen S₁ s j).trans (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)

end OrbitSwitchingDefs

section OrbitMatrixLifting

variable {P B S J : Type*} [Fintype P] [Fintype B] [Fintype S] [Fintype J]
  [DecidableEq P] [DecidableEq B] {blocks : B → Finset P} {P_orb : J → Finset P}
  {B_orb : S → Finset B} {O : Matrix S J ℕ}

private lemma orbitEntry_le_card_pointOrbit
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (s : S) (j : J) :
    O s j ≤ (P_orb j).card := by
  obtain ⟨b, hb⟩ := hO.2.2.2.1 s
  rw [← hO.2.2.2.2.2.2.1 s j b hb]
  exact Finset.card_le_card Finset.inter_subset_right

/-- Cardinality of a disjoint union of block orbits `S₁.biUnion B_orb`. -/
theorem IsOrbitMatrix.card_biUnion_blockOrbit
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) :
    (S₁.biUnion B_orb).card = ∑ s ∈ S₁, (B_orb s).card :=
  Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ hO.2.2.2.2.1 (Set.mem_univ s₁) (Set.mem_univ s₂) hne

private lemma mem_biUnion_blockOrbit_iff
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) {S₁ : Finset S} {s : S} {b : B}
    (hb : b ∈ B_orb s) : b ∈ S₁.biUnion B_orb ↔ s ∈ S₁ := by
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨s', hs', hb'⟩ ↦ ?_, fun hs ↦ ⟨s, hs, hb⟩⟩
  by_contra hne
  exact Finset.disjoint_left.mp
    (hO.2.2.2.2.1 (Set.mem_univ s) (Set.mem_univ s') fun h ↦ hne (h ▸ hs')) hb hb'

private lemma card_filter_biUnion_mul_card_pointOrbit
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) {j : J} {x : P}
    (hx : x ∈ P_orb j) :
    ((S₁.biUnion B_orb).filter (x ∈ blocks ·)).card * (P_orb j).card =
      ∑ s ∈ S₁, O s j * (B_orb s).card := by
  rw [Finset.filter_biUnion, Finset.card_biUnion (fun s₁ _ s₂ _ hne ↦
    (hO.2.2.2.2.1 (Set.mem_univ s₁) (Set.mem_univ s₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ hO.2.2.2.2.2.2.2 s j x hx

private lemma forall_notMem_biUnion_iff
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) {j : J} {x : P}
    (hx : x ∈ P_orb j) :
    (∀ b ∈ S₁.biUnion B_orb, x ∉ blocks b) ↔ ∀ s ∈ S₁, O s j = 0 := by
  refine ⟨fun h0 s hs ↦ ?_, fun h0 b hb hmem ↦ ?_⟩
  · have hempty : (B_orb s).filter (x ∈ blocks ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun b hb ↦ h0 b (Finset.mem_biUnion.mpr ⟨s, hs, hb⟩)
    have hmul := hO.2.2.2.2.2.2.2 s j x hx
    rw [hempty, Finset.card_empty, zero_mul] at hmul
    exact (Nat.mul_eq_zero.mp hmul.symm).resolve_right (hO.card_blockOrbit_pos s).ne'
  · rcases Finset.mem_biUnion.mp hb with ⟨s, hs, hbs⟩
    have hpos : 0 < (blocks b ∩ P_orb j).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hmem, hx⟩⟩
    rw [hO.2.2.2.2.2.2.1 s j b hbs, h0 s hs] at hpos
    exact Nat.lt_irrefl 0 hpos

private lemma forall_mem_biUnion_iff
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) {j : J} {x : P}
    (hx : x ∈ P_orb j) :
    (∀ b ∈ S₁.biUnion B_orb, x ∈ blocks b) ↔ ∀ s ∈ S₁, O s j = (P_orb j).card := by
  refine ⟨fun h1 s hs ↦ ?_, fun h1 b hb ↦ ?_⟩
  · have hfull : (B_orb s).filter (x ∈ blocks ·) = B_orb s :=
      Finset.filter_eq_self.mpr fun b hb ↦ h1 b (Finset.mem_biUnion.mpr ⟨s, hs, hb⟩)
    have hmul := hO.2.2.2.2.2.2.2 s j x hx
    rw [hfull, mul_comm ((B_orb s).card)] at hmul
    exact (Nat.eq_of_mul_eq_mul_right (hO.card_blockOrbit_pos s) hmul).symm
  · rcases Finset.mem_biUnion.mp hb with ⟨s, hs, hbs⟩
    have hcard : (blocks b ∩ P_orb j).card = (P_orb j).card := by
      rw [hO.2.2.2.2.2.2.1 s j b hbs, h1 s hs]
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge
    exact (Finset.mem_inter.mp (heq ▸ hx)).1

private lemma mem_switchingActivePoints_biUnion_iff
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) {j : J} {x : P}
    (hx : x ∈ P_orb j) :
    x ∈ switchingActivePoints blocks (S₁.biUnion B_orb) ↔
      ¬ (∀ s ∈ S₁, O s j = 0) ∧ ¬ (∀ s ∈ S₁, O s j = (P_orb j).card) := by
  rw [← not_iff_not, notMem_switchingActivePoints_iff, forall_notMem_biUnion_iff hO S₁ hx,
    forall_mem_biUnion_iff hO S₁ hx, not_and_or, not_not, not_not]

/-- Exact characterization of orbit-union switching sets: `S₁.biUnion B_orb` is a switching set of
`blocks` if and only if `S₁` satisfies `IsOrbitSwitchingSet`. -/
theorem IsOrbitMatrix.isSwitchingSet_biUnion_iff
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) :
    IsSwitchingSet blocks (S₁.biUnion B_orb) ↔
      IsOrbitSwitchingSet O (fun j ↦ (P_orb j).card) (fun s ↦ (B_orb s).card) S₁ := by
  rw [isSwitchingSet_iff_two_mul, isOrbitSwitchingSet_iff]
  refine ⟨fun hsw j ↦ ?_, fun hsw x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hO.1 j
    rcases hsw x with h0 | h1 | hbal
    · exact Or.inl ((forall_notMem_biUnion_iff hO S₁ hx).mp h0)
    · exact Or.inr (Or.inl ((forall_mem_biUnion_iff hO S₁ hx).mp h1))
    · refine Or.inr (Or.inr ?_)
      rw [← card_filter_biUnion_mul_card_pointOrbit hO S₁ hx,
        ← IsOrbitMatrix.card_biUnion_blockOrbit hO S₁, ← mul_assoc, hbal, mul_comm]
  · rcases Finset.mem_biUnion.mp (hO.2.2.1.symm ▸ Finset.mem_univ x) with ⟨j, _, hx⟩
    rcases hsw j with h0 | h1 | hbal
    · exact Or.inl ((forall_notMem_biUnion_iff hO S₁ hx).mpr h0)
    · exact Or.inr (Or.inl ((forall_mem_biUnion_iff hO S₁ hx).mpr h1))
    · refine Or.inr (Or.inr ?_)
      have hmul : (2 * ((S₁.biUnion B_orb).filter (x ∈ blocks ·)).card) * (P_orb j).card =
          (S₁.biUnion B_orb).card * (P_orb j).card := by
        rw [mul_assoc, card_filter_biUnion_mul_card_pointOrbit hO S₁ hx, hbal,
          IsOrbitMatrix.card_biUnion_blockOrbit hO S₁, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right (hO.card_pointOrbit_pos j) hmul

/-- Every orbit-switching set `S₁` of `O` induces a block-design switching set `S₁.biUnion B_orb`
of `blocks`. -/
theorem IsOrbitMatrix.isSwitchingSet_biUnion
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) {S₁ : Finset S}
    (hsw : IsOrbitSwitchingSet O (fun j ↦ (P_orb j).card) (fun s ↦ (B_orb s).card) S₁) :
    IsSwitchingSet blocks (S₁.biUnion B_orb) :=
  (IsOrbitMatrix.isSwitchingSet_biUnion_iff hO S₁).mpr hsw

/-- Switching `blocks` with respect to `S₁.biUnion B_orb` preserves `(P_orb, B_orb)` and
transforms the orbit matrix `O` into `switchOrbitMatrix`. -/
theorem IsOrbitMatrix.switchBlocks_biUnion [DecidableEq S]
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) (S₁ : Finset S) :
    BlockIncidence.IsOrbitMatrix (switchBlocks blocks (S₁.biUnion B_orb)) P_orb B_orb
      (switchOrbitMatrix O (fun j ↦ (P_orb j).card) S₁) := by
  let B₁ := S₁.biUnion B_orb
  refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
    fun s j b hb ↦ ?_, fun s j x hx ↦ ?_⟩
  · have hb_iff : b ∈ B₁ ↔ s ∈ S₁ := mem_biUnion_blockOrbit_iff hO hb
    by_cases hcond :
        s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = (P_orb j).card)
    · have hb_mem : b ∈ B₁ := hb_iff.mpr hcond.1
      have hsdiff : switchBlocks blocks B₁ b ∩ P_orb j = P_orb j \ blocks b := by
        ext y; rw [Finset.mem_inter, Finset.mem_sdiff, mem_switchBlocks_iff]
        by_cases hyP : y ∈ P_orb j
        · have hy_act : y ∈ switchingActivePoints blocks B₁ :=
            (mem_switchingActivePoints_biUnion_iff hO S₁ hyP).mpr hcond.2
          simp only [Xor, hb_mem, hy_act, hyP, and_self, not_true_eq_false, and_false,
            true_and, false_or, and_true]
        · simp only [hyP, and_false, false_and]
      have hcard := Finset.card_sdiff_add_card_inter (P_orb j) (blocks b)
      rw [Finset.inter_comm, hO.2.2.2.2.2.2.1 s j b hb] at hcard
      rw [hsdiff, switchOrbitMatrix_apply_of_active hcond]; omega
    · have heq : switchBlocks blocks B₁ b ∩ P_orb j = blocks b ∩ P_orb j := by
        ext y; rw [Finset.mem_inter, Finset.mem_inter, mem_switchBlocks_iff]
        by_cases hyP : y ∈ P_orb j
        · have hnot : ¬ (b ∈ B₁ ∧ y ∈ switchingActivePoints blocks B₁) := by
            rw [hb_iff, mem_switchingActivePoints_biUnion_iff hO S₁ hyP]; exact hcond
          simp only [Xor, hnot, not_false_eq_true, and_true, false_and, or_false]
        · simp only [hyP, and_false]
      rw [heq, hO.2.2.2.2.2.2.1 s j b hb, switchOrbitMatrix_apply_of_not_active hcond]
  · have hx_act_iff := mem_switchingActivePoints_biUnion_iff hO S₁ hx
    by_cases hcond :
        s ∈ S₁ ∧ ¬ (∀ s' ∈ S₁, O s' j = 0) ∧ ¬ (∀ s' ∈ S₁, O s' j = (P_orb j).card)
    · have hx_act : x ∈ switchingActivePoints blocks B₁ := hx_act_iff.mpr hcond.2
      have hfilt : (B_orb s).filter (x ∈ switchBlocks blocks B₁ ·) =
          (B_orb s).filter (x ∉ blocks ·) := Finset.filter_congr fun b hb ↦ by
        have hb_mem : b ∈ B₁ := (mem_biUnion_blockOrbit_iff hO hb).mpr hcond.1
        rw [mem_switchBlocks_iff]
        simp only [Xor, hb_mem, hx_act, and_self, not_true_eq_false, and_false, true_and, false_or]
      have hpart := Finset.card_filter_add_card_filter_not (s := B_orb s) (p := (x ∈ blocks ·))
      have hcol := hO.2.2.2.2.2.2.2 s j x hx
      have hle := orbitEntry_le_card_pointOrbit hO s j
      have hadd : ((B_orb s).filter (x ∈ blocks ·)).card * (P_orb j).card +
          ((B_orb s).filter (x ∉ blocks ·)).card * (P_orb j).card =
          (P_orb j).card * (B_orb s).card := by rw [← Nat.add_mul, hpart, mul_comm]
      rw [hfilt, switchOrbitMatrix_apply_of_active hcond, Nat.sub_mul]; omega
    · have hfilt : (B_orb s).filter (x ∈ switchBlocks blocks B₁ ·) =
          (B_orb s).filter (x ∈ blocks ·) := Finset.filter_congr fun b hb ↦ by
        have hnot : ¬ (b ∈ B₁ ∧ x ∈ switchingActivePoints blocks B₁) := by
          rw [mem_biUnion_blockOrbit_iff hO hb, hx_act_iff]; exact hcond
        rw [mem_switchBlocks_iff]
        simp only [Xor, hnot, not_false_eq_true, and_true, false_and, or_false]
      rw [hfilt, hO.2.2.2.2.2.2.2 s j x hx, switchOrbitMatrix_apply_of_not_active hcond]

/-- Orbit-switching theorem for symmetric `2-(v, k, l)` designs. -/
theorem IsOrbitMatrix.isSymmetricTwoDesign_switchBlocks_biUnion [DecidableEq S] {v k l : ℕ}
    (hD : IsSymmetricTwoDesign blocks v k l)
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O) {S₁ : Finset S}
    (hsw : IsOrbitSwitchingSet O (fun j ↦ (P_orb j).card) (fun s ↦ (B_orb s).card) S₁) :
    IsSymmetricTwoDesign (switchBlocks blocks (S₁.biUnion B_orb)) v k l ∧
      BlockIncidence.IsOrbitMatrix (switchBlocks blocks (S₁.biUnion B_orb)) P_orb B_orb
        (switchOrbitMatrix O (fun j ↦ (P_orb j).card) S₁) :=
  ⟨hD.isSymmetricTwoDesign_switchBlocks (IsOrbitMatrix.isSwitchingSet_biUnion hO hsw),
    IsOrbitMatrix.switchBlocks_biUnion hO S₁⟩

/-- Tactical second-moment orbit-matrix equation for symmetric `2-(v, k, l)` designs: for any
multiplier `w` divisible by every point-orbit size `(P_orb j).card`, rows `s` and `t` satisfy
`∑ j, O s j * O t j * (w / (P_orb j).card) * (B_orb t).card =
w * (if s = t then k + ((B_orb s).card - 1) * l else (B_orb t).card * l)`. -/
theorem IsOrbitMatrix.sum_orbitEntry_mul_eq_of_isSymmetricTwoDesign [DecidableEq S]
    {v k l w : ℕ} (hD : IsSymmetricTwoDesign blocks v k l)
    (hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O)
    (hdvd : ∀ j : J, (P_orb j).card ∣ w) (s t : S) :
    (∑ j : J, O s j * O t j * (w / (P_orb j).card) * (B_orb t).card) =
      w * (if s = t then k + ((B_orb s).card - 1) * l else (B_orb t).card * l) := by
  obtain ⟨i, hi⟩ := hO.2.2.2.1 s
  have hrow_j : ∀ j : J,
      O s j * O t j * (w / (P_orb j).card) * (B_orb t).card =
        w * ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card := fun j ↦ by
    have hj := hO.sum_card_inter_blockOrbit_inter_pointOrbit s t j hi
    have hjw : (P_orb j).card * (w / (P_orb j).card) = w := Nat.mul_div_cancel' (hdvd j)
    calc O s j * O t j * (w / (P_orb j).card) * (B_orb t).card
        = (O s j * O t j * (B_orb t).card) * (w / (P_orb j).card) := by ring
      _ = ((∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card) * (P_orb j).card) *
            (w / (P_orb j).card) := by rw [← hj]
      _ = (∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card) *
            ((P_orb j).card * (w / (P_orb j).card)) := by ring
      _ = w * ∑ i' ∈ B_orb t, ((blocks i ∩ P_orb j) ∩ blocks i').card := by rw [hjw, mul_comm]
  simp_rw [hrow_j, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpart : ∀ i' : B,
      ∑ j : J, ((blocks i ∩ P_orb j) ∩ blocks i').card = (blocks i ∩ blocks i').card := fun i' ↦ by
    have hcomm : ∀ j : J, (blocks i ∩ P_orb j) ∩ blocks i' = (blocks i ∩ blocks i') ∩ P_orb j :=
      fun j ↦ Finset.inter_right_comm (blocks i) (P_orb j) (blocks i')
    simp_rw [hcomm]
    have hdisj : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint
        (fun j ↦ (blocks i ∩ blocks i') ∩ P_orb j) :=
      fun j₁ _ j₂ _ hne ↦ (hO.2.1 (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisj, ← Finset.inter_biUnion, hO.2.2.1, Finset.inter_univ]
  simp_rw [hpart]
  congr 1
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hi, Finset.inter_self, hD.isTwoDesign.card_block i]
    have herase : ∑ x ∈ (B_orb s).erase i, (blocks i ∩ blocks x).card =
        ((B_orb s).card - 1) * l := by
      rw [Finset.sum_congr rfl fun x hx ↦
          hD.blockInter_card_eq (Finset.ne_of_mem_erase hx).symm,
        Finset.sum_const, Finset.card_erase_of_mem hi, smul_eq_mul]
    rw [herase]
  · simp only [hst, ↓reduceIte]
    have hdisjB := hO.2.2.2.2.1 (Set.mem_univ s) (Set.mem_univ t) hst
    rw [Finset.sum_congr rfl fun x hx ↦
        hD.blockInter_card_eq (fun (h : i = x) ↦ Finset.disjoint_left.mp hdisjB hi (h.symm ▸ hx)),
      Finset.sum_const, smul_eq_mul]

end OrbitMatrixLifting

section OrbitIsomorphism

variable {S J : Type*}

/-- Two orbit matrices `O₁, O₂ : Matrix S J ℕ` with block-orbit lengths `bLen` and point-orbit
lengths `pLen` are isomorphic when row and column permutations preserving `bLen` and `pLen` carry
`O₁` to `O₂`. -/
def AreOrbitMatricesIsomorphic (bLen : S → ℕ) (pLen : J → ℕ) (O₁ O₂ : Matrix S J ℕ) : Prop :=
  ∃ (σ : S ≃ S) (τ : J ≃ J), (∀ s, bLen (σ s) = bLen s) ∧ (∀ j, pLen (τ j) = pLen j) ∧
    ∀ s j, O₂ s j = O₁ (σ s) (τ j)

/-- Definitional unfolding of `AreOrbitMatricesIsomorphic`. -/
lemma areOrbitMatricesIsomorphic_def (bLen : S → ℕ) (pLen : J → ℕ) (O₁ O₂ : Matrix S J ℕ) :
    AreOrbitMatricesIsomorphic bLen pLen O₁ O₂ =
      ∃ (σ : S ≃ S) (τ : J ≃ J), (∀ s, bLen (σ s) = bLen s) ∧ (∀ j, pLen (τ j) = pLen j) ∧
        ∀ s j, O₂ s j = O₁ (σ s) (τ j) := rfl

/-- Characterization of `AreOrbitMatricesIsomorphic`. -/
@[simp, grind =]
lemma areOrbitMatricesIsomorphic_iff {bLen : S → ℕ} {pLen : J → ℕ} {O₁ O₂ : Matrix S J ℕ} :
    AreOrbitMatricesIsomorphic bLen pLen O₁ O₂ ↔
      ∃ (σ : S ≃ S) (τ : J ≃ J), (∀ s, bLen (σ s) = bLen s) ∧ (∀ j, pLen (τ j) = pLen j) ∧
        ∀ s j, O₂ s j = O₁ (σ s) (τ j) := Iff.rfl

/-- Reflexivity of `AreOrbitMatricesIsomorphic`. -/
lemma AreOrbitMatricesIsomorphic.refl (bLen : S → ℕ) (pLen : J → ℕ) (O : Matrix S J ℕ) :
    AreOrbitMatricesIsomorphic bLen pLen O O :=
  ⟨Equiv.refl S, Equiv.refl J, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreOrbitMatricesIsomorphic`. -/
lemma AreOrbitMatricesIsomorphic.symm {bLen : S → ℕ} {pLen : J → ℕ} {O₁ O₂ : Matrix S J ℕ}
    (h : AreOrbitMatricesIsomorphic bLen pLen O₁ O₂) :
    AreOrbitMatricesIsomorphic bLen pLen O₂ O₁ := by
  rcases h with ⟨σ, τ, hb, hp, hO⟩
  exact ⟨σ.symm, τ.symm, fun s ↦ by simpa using (hb (σ.symm s)).symm,
    fun j ↦ by simpa using (hp (τ.symm j)).symm,
    fun s j ↦ by simpa using (hO (σ.symm s) (τ.symm j)).symm⟩

/-- Transitivity of `AreOrbitMatricesIsomorphic`. -/
lemma AreOrbitMatricesIsomorphic.trans {bLen : S → ℕ} {pLen : J → ℕ} {O₁ O₂ O₃ : Matrix S J ℕ}
    (h₁ : AreOrbitMatricesIsomorphic bLen pLen O₁ O₂)
    (h₂ : AreOrbitMatricesIsomorphic bLen pLen O₂ O₃) :
    AreOrbitMatricesIsomorphic bLen pLen O₁ O₃ := by
  rcases h₁ with ⟨σ₁, τ₁, hb₁, hp₁, hO₁⟩
  rcases h₂ with ⟨σ₂, τ₂, hb₂, hp₂, hO₂⟩
  exact ⟨σ₂.trans σ₁, τ₂.trans τ₁, fun s ↦ by simp [hb₁, hb₂], fun j ↦ by simp [hp₁, hp₂],
    fun s j ↦ by simp [hO₁, hO₂]⟩

/-- Orbit-matrix switching commutes with explicit orbit-matrix isomorphisms `(σ, τ)`. -/
theorem AreOrbitMatricesIsomorphic.switchOrbitMatrix [DecidableEq S] {bLen : S → ℕ}
    {pLen : J → ℕ} {O₁ O₂ : Matrix S J ℕ} {σ : S ≃ S} {τ : J ≃ J}
    (hb : ∀ s, bLen (σ s) = bLen s) (hp : ∀ j, pLen (τ j) = pLen j)
    (hO : ∀ s j, O₂ s j = O₁ (σ s) (τ j)) (S₂ : Finset S) :
    AreOrbitMatricesIsomorphic bLen pLen (switchOrbitMatrix O₁ pLen (S₂.map σ.toEmbedding))
      (switchOrbitMatrix O₂ pLen S₂) := by
  refine ⟨σ, τ, hb, hp, fun s j ↦ ?_⟩
  have hmem : σ s ∈ S₂.map σ.toEmbedding ↔ s ∈ S₂ :=
    ⟨fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨a, ha, heq⟩
        exact σ.injective heq ▸ ha,
      fun h ↦ Finset.mem_map.mpr ⟨s, h, rfl⟩⟩
  have hzero : (∀ s' ∈ S₂.map σ.toEmbedding, O₁ s' (τ j) = 0) ↔ ∀ s' ∈ S₂, O₂ s' j = 0 :=
    ⟨fun h s' hs' ↦ (hO s' j).trans (h (σ s') (Finset.mem_map.mpr ⟨s', hs', rfl⟩)),
      fun h s' hs' ↦ by
        rcases Finset.mem_map.mp hs' with ⟨a, ha, rfl⟩
        exact (hO a j).symm ▸ h a ha⟩
  have hone : (∀ s' ∈ S₂.map σ.toEmbedding, O₁ s' (τ j) = pLen (τ j)) ↔
      ∀ s' ∈ S₂, O₂ s' j = pLen j :=
    ⟨fun h s' hs' ↦
        (hO s' j).trans ((h (σ s') (Finset.mem_map.mpr ⟨s', hs', rfl⟩)).trans (hp j)),
      fun h s' hs' ↦ by
        rcases Finset.mem_map.mp hs' with ⟨a, ha, rfl⟩
        exact (hO a j).symm.trans ((h a ha).trans (hp j).symm)⟩
  by_cases hc : s ∈ S₂ ∧ ¬ (∀ s' ∈ S₂, O₂ s' j = 0) ∧ ¬ (∀ s' ∈ S₂, O₂ s' j = pLen j)
  · rw [switchOrbitMatrix_apply_of_active hc,
      switchOrbitMatrix_apply_of_active ⟨hmem.mpr hc.1, mt hzero.mp hc.2.1, mt hone.mp hc.2.2⟩,
      hp j, hO s j]
  · rw [switchOrbitMatrix_apply_of_not_active hc,
      switchOrbitMatrix_apply_of_not_active
        fun h ↦ hc ⟨hmem.mp h.1, mt hzero.mpr h.2.1, mt hone.mpr h.2.2⟩,
      hO s j]

end OrbitIsomorphism

section Menon64OrbitMatrices

/-- Point and block orbit length profile `(1, 7, ..., 7)` on `Fin 10` (total `64`). -/
def frob21OrbitLengths (i : Fin 10) : ℕ := if i = 0 then 1 else 7

/-- Definitional unfolding of `frob21OrbitLengths`. -/
lemma frob21OrbitLengths_def : frob21OrbitLengths = fun i : Fin 10 ↦ if i = 0 then 1 else 7 := rfl

/-- Evaluation of `frob21OrbitLengths`. -/
@[simp, grind =]
lemma frob21OrbitLengths_apply (i : Fin 10) : frob21OrbitLengths i = if i = 0 then 1 else 7 := rfl

/-- Total size `1 + 9 * 7 = 64` of `frob21OrbitLengths`. -/
theorem sum_frob21OrbitLengths : ∑ i : Fin 10, frob21OrbitLengths i = 64 := by decide

/-- Point and block orbit length profile `(1, 7, 7, 7, 7, 7, 7, 21)` on `Fin 8` (total `64`). -/
def frob21Order7OrbitLengths (i : Fin 8) : ℕ := if i = 0 then 1 else if i = 7 then 21 else 7

/-- Definitional unfolding of `frob21Order7OrbitLengths`. -/
lemma frob21Order7OrbitLengths_def :
    frob21Order7OrbitLengths = fun i : Fin 8 ↦ if i = 0 then 1 else if i = 7 then 21 else 7 := rfl

/-- Evaluation of `frob21Order7OrbitLengths`. -/
@[simp, grind =]
lemma frob21Order7OrbitLengths_apply (i : Fin 8) :
    frob21Order7OrbitLengths i = if i = 0 then 1 else if i = 7 then 21 else 7 := rfl

/-- Total size `1 + 6 * 7 + 21 = 64` of `frob21Order7OrbitLengths`. -/
theorem sum_frob21Order7OrbitLengths : ∑ i : Fin 8, frob21Order7OrbitLengths i = 64 := by decide

/-- First `10 × 10` orbit matrix `M₁` for the Frobenius group of order `21` acting on symmetric
`(64, 28, 12)` designs with `10` points fixed by the order-`3` subgroup. -/
def orbitMatrixM1 : Matrix (Fin 10) (Fin 10) ℕ :=
  Matrix.of fun i : Fin 10 ↦ match i with
    | 0 => ![0, 7, 7, 7, 7, 0, 0, 0, 0, 0] | 1 => ![1, 4, 4, 4, 0, 3, 3, 3, 3, 3]
    | 2 => ![1, 4, 4, 0, 4, 3, 3, 3, 3, 3] | 3 => ![1, 4, 0, 4, 4, 3, 3, 3, 3, 3]
    | 4 => ![1, 0, 4, 4, 4, 3, 3, 3, 3, 3] | 5 => ![0, 3, 3, 3, 3, 4, 4, 4, 4, 0]
    | 6 => ![0, 3, 3, 3, 3, 4, 4, 4, 0, 4] | 7 => ![0, 3, 3, 3, 3, 4, 4, 0, 4, 4]
    | 8 => ![0, 3, 3, 3, 3, 4, 0, 4, 4, 4] | 9 => ![0, 3, 3, 3, 3, 0, 4, 4, 4, 4]

/-- Second `10 × 10` orbit matrix `M₂` for the Frobenius group of order `21` acting on symmetric
`(64, 28, 12)` designs with `10` points fixed by the order-`3` subgroup. -/
def orbitMatrixM2 : Matrix (Fin 10) (Fin 10) ℕ :=
  Matrix.of fun i : Fin 10 ↦ match i with
    | 0 => ![0, 7, 7, 7, 7, 0, 0, 0, 0, 0] | 1 => ![1, 3, 3, 3, 3, 4, 4, 4, 3, 0]
    | 2 => ![1, 3, 3, 3, 3, 4, 4, 0, 3, 4] | 3 => ![1, 3, 3, 3, 3, 4, 0, 4, 3, 4]
    | 4 => ![1, 3, 3, 3, 3, 0, 4, 4, 3, 4] | 5 => ![0, 4, 4, 4, 0, 3, 3, 3, 4, 3]
    | 6 => ![0, 4, 4, 0, 4, 3, 3, 3, 4, 3] | 7 => ![0, 4, 0, 4, 4, 3, 3, 3, 4, 3]
    | 8 => ![0, 0, 4, 4, 4, 3, 3, 3, 4, 3] | 9 => ![0, 3, 3, 3, 3, 4, 4, 4, 0, 4]

/-- `8 × 8` orbit matrix `M₃` for the Frobenius group of order `21` acting on symmetric
`(64, 28, 12)` designs with `7` points fixed by the order-`3` subgroup. -/
def orbitMatrixM3 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of fun i : Fin 8 ↦ match i with
    | 0 => ![0, 7, 7, 7, 7, 0, 0, 0] | 1 => ![1, 4, 4, 4, 0, 3, 3, 9]
    | 2 => ![1, 4, 4, 0, 4, 3, 3, 9] | 3 => ![1, 4, 0, 4, 4, 3, 3, 9]
    | 4 => ![1, 0, 4, 4, 4, 3, 3, 9] | 5 => ![0, 3, 3, 3, 3, 4, 0, 12]
    | 6 => ![0, 3, 3, 3, 3, 0, 4, 12] | 7 => ![0, 3, 3, 3, 3, 4, 4, 8]

/-- Refined `10 × 10` orbit matrix `M₃'` induced on a symmetric `(64, 28, 12)` design with
order-`21` orbit matrix `M₃` by restricting to the normal subgroup of order `7`. -/
def orbitMatrixM3Prime : Matrix (Fin 10) (Fin 10) ℕ :=
  Matrix.of fun i : Fin 10 ↦ match i with
    | 0 => ![0, 7, 7, 7, 7, 0, 0, 0, 0, 0] | 1 => ![1, 4, 4, 4, 0, 3, 3, 3, 3, 3]
    | 2 => ![1, 4, 4, 0, 4, 3, 3, 3, 3, 3] | 3 => ![1, 4, 0, 4, 4, 3, 3, 3, 3, 3]
    | 4 => ![1, 0, 4, 4, 4, 3, 3, 3, 3, 3] | 5 => ![0, 3, 3, 3, 3, 4, 0, 4, 4, 4]
    | 6 => ![0, 3, 3, 3, 3, 0, 4, 4, 4, 4] | 7 => ![0, 3, 3, 3, 3, 4, 4, 4, 4, 0]
    | 8 => ![0, 3, 3, 3, 3, 4, 4, 0, 4, 4] | 9 => ![0, 3, 3, 3, 3, 4, 4, 4, 0, 4]

/-- Row-sum (`28`) and weighted column-sum (`28 * pLen j`) identities for `M₁, M₂, M₃, M₃'`. -/
theorem menon64OrbitMatrices_row_and_col_sums :
    (∀ s, ∑ j, orbitMatrixM1 s j = 28) ∧
      (∀ j, ∑ s, orbitMatrixM1 s j * frob21OrbitLengths s = 28 * frob21OrbitLengths j) ∧
      (∀ s, ∑ j, orbitMatrixM2 s j = 28) ∧
      (∀ j, ∑ s, orbitMatrixM2 s j * frob21OrbitLengths s = 28 * frob21OrbitLengths j) ∧
      (∀ s, ∑ j, orbitMatrixM3 s j = 28) ∧
      (∀ j, ∑ s, orbitMatrixM3 s j * frob21Order7OrbitLengths s = 28 * frob21Order7OrbitLengths j) ∧
      (∀ s, ∑ j, orbitMatrixM3Prime s j = 28) ∧
      ∀ j, ∑ s, orbitMatrixM3Prime s j * frob21OrbitLengths s = 28 * frob21OrbitLengths j := by
  decide

/-- For every `s ∈ {5, 6, 7, 8, 9}`, `{0, s}` is an orbit-switching set of `orbitMatrixM1`. -/
theorem isOrbitSwitchingSet_orbitMatrixM1 {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    IsOrbitSwitchingSet orbitMatrixM1 frob21OrbitLengths frob21OrbitLengths {0, s} := by
  revert s hs; decide

/-- Each orbit-switching set `{0, s}` (`s ∈ {5, 6, 7, 8, 9}`) has total block size `8`. -/
theorem sum_frob21OrbitLengths_switchingPair {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    ∑ r ∈ ({0, s} : Finset (Fin 10)), frob21OrbitLengths r = 8 := by revert s hs; decide

private def m1ToM2RowPerm : Equiv.Perm (Fin 10) :=
  ⟨![0, 1, 2, 3, 4, 5, 7, 8, 9, 6], ![0, 1, 2, 3, 4, 5, 9, 6, 7, 8],
    fun i ↦ by revert i; decide, fun i ↦ by revert i; decide⟩

private def m1ToM2ColPerm : Equiv.Perm (Fin 10) :=
  ⟨![0, 5, 6, 7, 9, 1, 2, 3, 8, 4], ![0, 5, 6, 7, 9, 1, 2, 3, 8, 4],
    fun i ↦ by revert i; decide, fun i ↦ by revert i; decide⟩

private lemma orbitMatrixM2_eq_switch_m1_six (r c : Fin 10) :
    orbitMatrixM2 r c = switchOrbitMatrix orbitMatrixM1 frob21OrbitLengths {0, 6}
      (m1ToM2RowPerm r) (m1ToM2ColPerm c) := by fin_cases r <;> (revert c; decide)

private def m1PartnerCol (s : Fin 10) : Fin 10 := ⟨(14 - s.1) % 10, by omega⟩

private lemma areOrbitMatricesIsomorphic_switch_m1_pair_six {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      (switchOrbitMatrix orbitMatrixM1 frob21OrbitLengths {0, s})
      (switchOrbitMatrix orbitMatrixM1 frob21OrbitLengths {0, 6}) := by
  have hO : ∀ r c : Fin 10, orbitMatrixM1 r c =
      orbitMatrixM1 (Equiv.swap s 6 r) (Equiv.swap (m1PartnerCol s) 8 c) := by
    intro r c
    fin_cases s <;> first
      | (exfalso; clear r c; revert hs; decide)
      | (clear hs; fin_cases r <;> (revert c; decide))
  have hp : ∀ c : Fin 10,
      frob21OrbitLengths (Equiv.swap (m1PartnerCol s) 8 c) = frob21OrbitLengths c := by
    clear hO; fin_cases s <;> first | (exfalso; revert hs; decide) | (clear hs; decide)
  have hb : ∀ r : Fin 10, frob21OrbitLengths (Equiv.swap s 6 r) = frob21OrbitLengths r := by
    clear hO hp; revert s hs; decide
  have hmap : ({0, 6} : Finset (Fin 10)).map (Equiv.swap s 6).toEmbedding = {0, s} := by
    clear hO hp hb; revert s hs; decide
  rw [← hmap]
  exact AreOrbitMatricesIsomorphic.switchOrbitMatrix hb hp hO {0, 6}

/-- Switching `orbitMatrixM1` with respect to `{0, s}` for any `s ∈ {5, 6, 7, 8, 9}` produces an
orbit matrix isomorphic to `orbitMatrixM2`. -/
theorem areOrbitMatricesIsomorphic_switch_m1_m2 {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      (switchOrbitMatrix orbitMatrixM1 frob21OrbitLengths {0, s}) orbitMatrixM2 :=
  (areOrbitMatricesIsomorphic_switch_m1_pair_six hs).trans
    ⟨m1ToM2RowPerm, m1ToM2ColPerm, by decide, by decide, orbitMatrixM2_eq_switch_m1_six⟩

/-- `{0, 9}` is an orbit-switching set of `orbitMatrixM2`. -/
theorem isOrbitSwitchingSet_orbitMatrixM2 :
    IsOrbitSwitchingSet orbitMatrixM2 frob21OrbitLengths frob21OrbitLengths {0, 9} := by decide

/-- Switching `orbitMatrixM2` with respect to `{0, 9}` produces an orbit matrix isomorphic to
`orbitMatrixM1`. -/
theorem areOrbitMatricesIsomorphic_switch_m2_m1 :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      (switchOrbitMatrix orbitMatrixM2 frob21OrbitLengths {0, 9}) orbitMatrixM1 := by
  have hmap : ({0, 9} : Finset (Fin 10)).map m1ToM2RowPerm.toEmbedding = {0, 6} := by decide
  have hinv : switchOrbitMatrix (switchOrbitMatrix orbitMatrixM1 frob21OrbitLengths {0, 6})
      frob21OrbitLengths {0, 6} = orbitMatrixM1 := by
    ext r c; fin_cases r <;> (revert c; decide)
  have hiso := AreOrbitMatricesIsomorphic.switchOrbitMatrix
    (by decide : ∀ r, frob21OrbitLengths (m1ToM2RowPerm r) = frob21OrbitLengths r)
    (by decide : ∀ c, frob21OrbitLengths (m1ToM2ColPerm c) = frob21OrbitLengths c)
    orbitMatrixM2_eq_switch_m1_six {0, 9}
  rw [hmap, hinv] at hiso
  exact hiso.symm

/-- `orbitMatrixM1` and `orbitMatrixM2` are not isomorphic: any orbit-length-preserving
isomorphism fixes `0` and carries `{1, 2, 3, 4} × {1, 2, 3, 4}` (entries in `{0, 4}` in `M₁`)
onto `{1, 2, 3, 4} × {1, 2, 3, 4}`, contradicting `orbitMatrixM2 1 1 = 3`. -/
theorem not_areOrbitMatricesIsomorphic_m1_m2 :
    ¬ AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
        orbitMatrixM1 orbitMatrixM2 := by
  rintro ⟨σ, τ, hb, hp, hO⟩
  have hlen_zero : ∀ i : Fin 10, frob21OrbitLengths i = 1 → i = 0 := by decide
  have hσ0 : σ 0 = 0 := hlen_zero (σ 0) (hb 0)
  have hτ0 : τ 0 = 0 := hlen_zero (τ 0) (hp 0)
  have hrow1 : ∀ r : Fin 10, orbitMatrixM1 r 0 = 1 → r ∈ ({1, 2, 3, 4} : Finset (Fin 10)) := by
    decide
  have hcol7 : ∀ c : Fin 10, orbitMatrixM1 0 c = 7 → c ∈ ({1, 2, 3, 4} : Finset (Fin 10)) := by
    decide
  have hσ1 : σ 1 ∈ ({1, 2, 3, 4} : Finset (Fin 10)) :=
    hrow1 (σ 1) (by rw [← hτ0, ← hO 1 0]; rfl)
  have hτ1 : τ 1 ∈ ({1, 2, 3, 4} : Finset (Fin 10)) :=
    hcol7 (τ 1) (by rw [← hσ0, ← hO 0 1]; rfl)
  have hno3 : ∀ (r : Fin 10), r ∈ ({1, 2, 3, 4} : Finset (Fin 10)) →
      ∀ (c : Fin 10), c ∈ ({1, 2, 3, 4} : Finset (Fin 10)) → orbitMatrixM1 r c ≠ 3 := by
    intro r hr c hc; fin_cases r <;> (revert hr c hc; decide)
  exact hno3 (σ 1) hσ1 (τ 1) hτ1 (by rw [← hO 1 1]; rfl)

/-- Coarsening map `Fin 10 → Fin 8` (`0 ↦ 0`, `1..6 ↦ 1..6`, `{7, 8, 9} ↦ 7`) merging the three
order-`7` orbits cycled by the order-`3` element into the single orbit of size `21`. -/
def frob21CollapseIndex (i : Fin 10) : Fin 8 := ⟨min i.1 7, by omega⟩

/-- Definitional unfolding of `frob21CollapseIndex`. -/
lemma frob21CollapseIndex_def : frob21CollapseIndex = fun i : Fin 10 ↦ ⟨min i.1 7, by omega⟩ := rfl

/-- Evaluation of `frob21CollapseIndex`. -/
@[simp, grind =]
lemma frob21CollapseIndex_apply (i : Fin 10) : frob21CollapseIndex i = ⟨min i.1 7, by omega⟩ := rfl

/-- Orbit-length collapse: summing `frob21OrbitLengths` over each fiber of `frob21CollapseIndex`
recovers `frob21Order7OrbitLengths`. -/
theorem sum_frob21OrbitLengths_collapse (u : Fin 8) :
    (∑ i ∈ Finset.univ.filter (frob21CollapseIndex · = u), frob21OrbitLengths i) =
      frob21Order7OrbitLengths u := by revert u; decide

/-- Point-orbit collapse relation between `orbitMatrixM3Prime` and `orbitMatrixM3`. -/
theorem sum_orbitMatrixM3Prime_collapse_col (s : Fin 10) (v : Fin 8) :
    (∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = v), orbitMatrixM3Prime s j) =
      orbitMatrixM3 (frob21CollapseIndex s) v := by revert s v; decide

/-- Weighted block-orbit collapse relation between `orbitMatrixM3Prime` and `orbitMatrixM3`. -/
theorem sum_orbitMatrixM3Prime_collapse_row (u : Fin 8) (j : Fin 10) :
    (∑ s ∈ Finset.univ.filter (frob21CollapseIndex · = u),
        orbitMatrixM3Prime s j * frob21OrbitLengths s) *
      frob21Order7OrbitLengths (frob21CollapseIndex j) =
      orbitMatrixM3 u (frob21CollapseIndex j) * frob21Order7OrbitLengths u *
        frob21OrbitLengths j := by revert u j; decide

/-- For every `s ∈ {5, 6, 7, 8, 9}`, `{0, s}` is an orbit-switching set of `orbitMatrixM3Prime`. -/
theorem isOrbitSwitchingSet_orbitMatrixM3Prime {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    IsOrbitSwitchingSet orbitMatrixM3Prime frob21OrbitLengths frob21OrbitLengths {0, s} := by
  revert s hs; decide

/-- On the coarse `8 × 8` matrix `orbitMatrixM3`, `{0, 5}` and `{0, 6}` are already
orbit-switching sets (preserving the full order-`21` Frobenius orbit partition). -/
theorem isOrbitSwitchingSet_orbitMatrixM3 {s : Fin 8}
    (hs : s ∈ ({5, 6} : Finset (Fin 8))) :
    IsOrbitSwitchingSet orbitMatrixM3 frob21Order7OrbitLengths frob21Order7OrbitLengths {0, s} := by
  revert s hs; decide

/-- Switching `orbitMatrixM3Prime` on `{0, s}` for any `s ∈ {7, 8, 9}` (belonging to the size-`21`
orbit) breaks the `frob21CollapseIndex` coarsening into any `8 × 8` orbit matrix. -/
theorem not_exists_collapse_switch_m3Prime {s : Fin 10}
    (hs : s ∈ ({7, 8, 9} : Finset (Fin 10))) :
    ¬ ∃ M : Matrix (Fin 8) (Fin 8) ℕ, ∀ (r : Fin 10) (v : Fin 8),
        (∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = v),
          switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s} r j) =
          M (frob21CollapseIndex r) v := by
  have hneq : ¬ ((∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = 1),
      switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s} 7 j) =
    (∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = 1),
      switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s} 8 j) ∧
    (∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = 1),
      switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s} 8 j) =
    (∑ j ∈ Finset.univ.filter (frob21CollapseIndex · = 1),
      switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s} 9 j)) := by
    revert s hs; decide
  rintro ⟨M, hM⟩
  exact hneq ⟨(hM 7 1).trans (hM 8 1).symm, (hM 8 1).trans (hM 9 1).symm⟩

private def m3PrimeToM1RowPerm : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 2, 3, 4, 8, 9, 5, 7, 6]
  invFun := ![0, 1, 2, 3, 4, 7, 9, 8, 5, 6]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

private lemma orbitMatrixM3Prime_eq_m1_perm (r c : Fin 10) :
    orbitMatrixM3Prime r c = orbitMatrixM1 (m3PrimeToM1RowPerm r) ((Equiv.refl (Fin 10)) c) := by
  fin_cases r <;> (revert c; decide)

/-- As `10 × 10` order-`7` orbit matrices, `orbitMatrixM3Prime` and `orbitMatrixM1` are
row-permutation isomorphic (fixing orbit `0` and all columns). -/
theorem areOrbitMatricesIsomorphic_m3Prime_m1 :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      orbitMatrixM1 orbitMatrixM3Prime :=
  ⟨m3PrimeToM1RowPerm, Equiv.refl (Fin 10), by decide, fun _ ↦ rfl, orbitMatrixM3Prime_eq_m1_perm⟩

/-- Switching `orbitMatrixM3Prime` with respect to `{0, s}` (`s ∈ {5, 6, 7, 8, 9}`) yields an
order-`7` orbit matrix isomorphic to `orbitMatrixM2`. -/
theorem areOrbitMatricesIsomorphic_switch_m3Prime_m2 {s : Fin 10}
    (hs : s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10))) :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      (switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s}) orbitMatrixM2 := by
  have hmap : ({0, s} : Finset (Fin 10)).map m3PrimeToM1RowPerm.toEmbedding =
      {0, m3PrimeToM1RowPerm s} := by revert s hs; decide
  have hs' : m3PrimeToM1RowPerm s ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10)) := by revert s hs; decide
  have hb : ∀ r : Fin 10, frob21OrbitLengths (m3PrimeToM1RowPerm r) = frob21OrbitLengths r := by
    decide
  have hp : ∀ c : Fin 10, frob21OrbitLengths ((Equiv.refl (Fin 10)) c) = frob21OrbitLengths c :=
    fun _ ↦ rfl
  have hiso := AreOrbitMatricesIsomorphic.switchOrbitMatrix hb hp orbitMatrixM3Prime_eq_m1_perm
    {0, s}
  rw [hmap] at hiso
  exact hiso.symm.trans (areOrbitMatricesIsomorphic_switch_m1_m2 hs')

/-- Switching `orbitMatrixM3Prime` with respect to any of `{7, 8, 9}` inside the size-`21` orbit
produces mutually isomorphic `10 × 10` orbit matrices. -/
theorem areOrbitMatricesIsomorphic_switch_m3Prime_orbit21 {s : Fin 10}
    (hs : s ∈ ({7, 8, 9} : Finset (Fin 10))) :
    AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
      (switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, s})
      (switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, 7}) :=
  (areOrbitMatricesIsomorphic_switch_m3Prime_m2
    (Finset.subset_iff.mp (by decide) hs)).trans
    (areOrbitMatricesIsomorphic_switch_m3Prime_m2 (by decide)).symm

/-- Switching `orbitMatrixM3Prime` at `{0, 7}` yields an orbit matrix not isomorphic to
`orbitMatrixM1`. -/
theorem not_areOrbitMatricesIsomorphic_switch_m3Prime_m1 :
    ¬ AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
        (switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, 7}) orbitMatrixM1 := by
  intro h
  exact not_areOrbitMatricesIsomorphic_m1_m2
    (h.symm.trans (areOrbitMatricesIsomorphic_switch_m3Prime_m2 (by decide)))

/-- Switching `orbitMatrixM3Prime` at `{0, 7}` yields an orbit matrix not isomorphic to
`orbitMatrixM3Prime` itself. -/
theorem not_areOrbitMatricesIsomorphic_switch_m3Prime_self :
    ¬ AreOrbitMatricesIsomorphic frob21OrbitLengths frob21OrbitLengths
        (switchOrbitMatrix orbitMatrixM3Prime frob21OrbitLengths {0, 7}) orbitMatrixM3Prime := by
  intro h
  exact not_areOrbitMatricesIsomorphic_switch_m3Prime_m1
    (h.trans areOrbitMatricesIsomorphic_m3Prime_m1.symm)

/-- Tactical second-moment verification (`w = 21`, `k = 28`, `l = 12`) for all four `(64, 28, 12)`
orbit matrices `M₁, M₂, M₃, M₃'`. -/
theorem menon64OrbitMatrices_second_moment :
    (∀ s t : Fin 10,
      (∑ j, orbitMatrixM1 s j * orbitMatrixM1 t j * (21 / frob21OrbitLengths j) *
          frob21OrbitLengths t) =
        21 * (if s = t then 28 + (frob21OrbitLengths s - 1) * 12
          else frob21OrbitLengths t * 12)) ∧
    (∀ s t : Fin 10,
      (∑ j, orbitMatrixM2 s j * orbitMatrixM2 t j * (21 / frob21OrbitLengths j) *
          frob21OrbitLengths t) =
        21 * (if s = t then 28 + (frob21OrbitLengths s - 1) * 12
          else frob21OrbitLengths t * 12)) ∧
    (∀ s t : Fin 8,
      (∑ j, orbitMatrixM3 s j * orbitMatrixM3 t j * (21 / frob21Order7OrbitLengths j) *
          frob21Order7OrbitLengths t) =
        21 * (if s = t then 28 + (frob21Order7OrbitLengths s - 1) * 12
          else frob21Order7OrbitLengths t * 12)) ∧
    ∀ s t : Fin 10,
      (∑ j, orbitMatrixM3Prime s j * orbitMatrixM3Prime t j * (21 / frob21OrbitLengths j) *
          frob21OrbitLengths t) =
        21 * (if s = t then 28 + (frob21OrbitLengths s - 1) * 12
          else frob21OrbitLengths t * 12) := by
  decide

end Menon64OrbitMatrices

section DerivedAndQuasiSymmetric

variable {P B : Type*}

/-- The derived block family of `blocks : B → Finset P` with respect to a base block `b₀ : B`,
formed by intersecting every remaining block `b ≠ b₀` with the point set
`{p : P // p ∈ blocks b₀}`. -/
noncomputable def derivedBlocks (blocks : B → Finset P) (b₀ : B) :
    {b : B // b ≠ b₀} → Finset {p : P // p ∈ blocks b₀} := by
  classical
  exact fun b ↦ Finset.univ.filter fun p : {p : P // p ∈ blocks b₀} ↦ p.1 ∈ blocks b.1

/-- Definitional unfolding of `derivedBlocks`. -/
lemma derivedBlocks_def (blocks : B → Finset P) (b₀ : B) :
    derivedBlocks blocks b₀ =
      (by
        classical
        exact fun b : {b : B // b ≠ b₀} ↦
          Finset.univ.filter fun p : {p : P // p ∈ blocks b₀} ↦ p.1 ∈ blocks b.1) := rfl

/-- Membership in `derivedBlocks blocks b₀ b`. -/
@[simp, grind =]
lemma mem_derivedBlocks_iff {blocks : B → Finset P} {b₀ : B}
    {b : {b : B // b ≠ b₀}} {p : {p : P // p ∈ blocks b₀}} :
    p ∈ derivedBlocks blocks b₀ b ↔ p.1 ∈ blocks b.1 := by
  classical simp [derivedBlocks_def]

/-- Derived design theorem: for any symmetric `2-(v, k, l)` design satisfying `1 < l` and
`l < k - 1` (for instance `(64, 28, 12) → (28, 12, 11)` or `(15, 7, 3) → (7, 3, 2)`), the
derived incidence structure `derivedBlocks blocks b₀` at any base block `b₀` is a
`2-(k, l, l - 1)` design. -/
theorem IsSymmetricTwoDesign.isTwoDesign_derivedBlocks [Fintype P] [Fintype B]
    [DecidableEq B] {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l)
    (hl : 1 < l) (hlk : l < k - 1) (b₀ : B) :
    IsTwoDesign (derivedBlocks blocks b₀) k l (l - 1) := by
  classical
  rw [isTwoDesign_iff_filter]
  refine ⟨by rw [Fintype.card_coe, hD.isTwoDesign.card_block b₀], hl, hlk, fun b ↦ ?_,
    fun p₁ p₂ hne ↦ ?_⟩
  · rw [← hD.blockInter_card_eq b.2]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro p hp
      exact Finset.mem_inter.mpr ⟨mem_derivedBlocks_iff.mp hp, p.2⟩
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxb, hxb₀⟩
      exact ⟨⟨x, hxb₀⟩, mem_derivedBlocks_iff.mpr hxb, rfl⟩
  · have hpne : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
    let S := Finset.univ.filter fun b : B ↦ p₁.1 ∈ blocks b ∧ p₂.1 ∈ blocks b
    have hScard : S.card = l := hD.isTwoDesign.card_pair_filter_eq hpne
    have hb₀S : b₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, p₁.2, p₂.2⟩
    have herase : (S.erase b₀).card = l - 1 := by
      rw [Finset.card_erase_of_mem hb₀S, hScard]
    rw [← herase]
    refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, h1, h2⟩
      exact Finset.mem_erase.mpr
        ⟨b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ b.1,
          mem_derivedBlocks_iff.mp h1, mem_derivedBlocks_iff.mp h2⟩⟩
    · intro b hb
      rcases Finset.mem_erase.mp hb with ⟨hbne, hbS⟩
      rcases Finset.mem_filter.mp hbS with ⟨_, h1, h2⟩
      refine ⟨⟨b, hbne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact mem_derivedBlocks_iff.mpr h1
      · exact mem_derivedBlocks_iff.mpr h2

/-- A block family `blocks : B → Finset P` is quasi-symmetric when distinct blocks intersect in at
most two cardinalities `{x, y}`. -/
def IsQuasiSymmetric (blocks : B → Finset P) : Prop :=
  ∃ x y : ℕ, ∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ →
    (by classical exact (blocks b₁ ∩ blocks b₂).card = x ∨ (blocks b₁ ∩ blocks b₂).card = y)

/-- Definitional unfolding of `IsQuasiSymmetric`. -/
lemma isQuasiSymmetric_def (blocks : B → Finset P) :
    IsQuasiSymmetric blocks =
      ∃ x y : ℕ, ∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ →
        (by classical
          exact (blocks b₁ ∩ blocks b₂).card = x ∨ (blocks b₁ ∩ blocks b₂).card = y) := rfl

/-- Characterization of `IsQuasiSymmetric`. -/
@[simp, grind =]
lemma isQuasiSymmetric_iff {blocks : B → Finset P} :
    IsQuasiSymmetric blocks ↔
      ∃ x y : ℕ, ∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ →
        (by classical
          exact (blocks b₁ ∩ blocks b₂).card = x ∨ (blocks b₁ ∩ blocks b₂).card = y) := Iff.rfl

/-- Filter/intersection characterization of `IsQuasiSymmetric` under `[DecidableEq P]`. -/
lemma isQuasiSymmetric_iff_inter [DecidableEq P] {blocks : B → Finset P} :
    IsQuasiSymmetric blocks ↔
      ∃ x y : ℕ, ∀ ⦃b₁ b₂ : B⦄, b₁ ≠ b₂ →
        (blocks b₁ ∩ blocks b₂).card = x ∨ (blocks b₁ ∩ blocks b₂).card = y := by
  rw [isQuasiSymmetric_def]; congr!

end DerivedAndQuasiSymmetric

section DerivedIsoObstructions

/-- Design isomorphisms preserve and reflect `IsQuasiSymmetric`. -/
theorem iso_isQuasiSymmetric_iff {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) :
    IsQuasiSymmetric blocks₁ ↔ IsQuasiSymmetric blocks₂ := by
  classical
  have hinter : ∀ b₁ b₂ : B₁,
      (blocks₂ (Iso.blockEquiv e b₁) ∩ blocks₂ (Iso.blockEquiv e b₂)).card =
        (blocks₁ b₁ ∩ blocks₁ b₂).card := fun b₁ b₂ ↦ by
    refine Finset.card_bij (fun y _ ↦ e.pointEquiv.symm y) ?_
      (fun _ _ _ _ h ↦ e.pointEquiv.symm.injective h) ?_
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨h1, h2⟩
      exact Finset.mem_inter.mpr
        ⟨(Iso.mem_blocks_symm_iff e y b₁).mpr h1, (Iso.mem_blocks_symm_iff e y b₂).mpr h2⟩
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      exact ⟨e.pointEquiv x, Finset.mem_inter.mpr
        ⟨(Iso.mem_blocks_iff e x b₁).mpr h1, (Iso.mem_blocks_iff e x b₂).mpr h2⟩,
        e.pointEquiv.symm_apply_apply x⟩
  rw [isQuasiSymmetric_iff_inter, isQuasiSymmetric_iff_inter]
  refine exists_congr fun x ↦ exists_congr fun y ↦ ⟨fun h c₁ c₂ hc ↦ ?_, fun h b₁ b₂ hb ↦ ?_⟩
  · obtain ⟨b₁, rfl⟩ := (Iso.blockEquiv e).surjective c₁
    obtain ⟨b₂, rfl⟩ := (Iso.blockEquiv e).surjective c₂
    rw [hinter b₁ b₂]
    exact h fun heq ↦ hc (congrArg (Iso.blockEquiv e) heq)
  · rw [← hinter b₁ b₂]
    exact h ((Iso.blockEquiv e).injective.ne hb)

/-- Any design isomorphism `e : Iso blocks₁ blocks₂` induces an isomorphism between the derived
designs at `b₀` and `Iso.blockEquiv e b₀`. -/
noncomputable def iso_derivedBlocks {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (b₀ : B₁) :
    Iso (derivedBlocks blocks₁ b₀) (derivedBlocks blocks₂ (Iso.blockEquiv e b₀)) :=
  Iso.mkOfEquivs
    { toFun := fun p ↦ ⟨e.pointEquiv p.1, (Iso.mem_blocks_iff e p.1 b₀).mpr p.2⟩
      invFun := fun q ↦ ⟨e.pointEquiv.symm q.1, (Iso.mem_blocks_symm_iff e q.1 b₀).mpr q.2⟩
      left_inv := fun p ↦ Subtype.ext (e.pointEquiv.symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext (e.pointEquiv.apply_symm_apply q.1) }
    { toFun := fun b ↦ ⟨Iso.blockEquiv e b.1, (Iso.blockEquiv e).injective.ne b.2⟩
      invFun := fun c ↦
        ⟨(Iso.blockEquiv e).symm c.1, fun h ↦ c.2 <|
          ((Iso.blockEquiv e).apply_symm_apply c.1).symm.trans (congrArg (Iso.blockEquiv e) h)⟩
      left_inv := fun b ↦ Subtype.ext ((Iso.blockEquiv e).symm_apply_apply b.1)
      right_inv := fun c ↦ Subtype.ext ((Iso.blockEquiv e).apply_symm_apply c.1) }
    fun p b ↦ by
      simp only [Equiv.coe_fn_mk, mem_derivedBlocks_iff]
      exact Iso.mem_blocks_iff e p.1 b.1

/-- Automorphism-order non-isomorphism criterion: if `d` divides `Nat.card (Aut blocks₂)` and `d`
does not divide `Nat.card (Aut blocks₁)` (which in particular ensures
`Nat.card (Aut blocks₁) ≠ 0`), then `blocks₁` and `blocks₂` admit no design
isomorphism. -/
theorem isEmpty_iso_of_dvd_card_aut {P₁ B₁ P₂ B₂ : Type*}
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} {d : ℕ}
    (hnot : ¬ d ∣ Nat.card (Aut blocks₁)) (hdvd : d ∣ Nat.card (Aut blocks₂)) :
    IsEmpty (Iso blocks₁ blocks₂) :=
  ⟨fun e ↦ hnot (Nat.card_congr (iso_autMulEquiv e).toEquiv ▸ hdvd)⟩

/-- Derived-design non-isomorphism criterion: if none of the derived designs of `blocks₁` is
quasi-symmetric while `blocks₂` possesses at least one quasi-symmetric derived design, then
`blocks₁` and `blocks₂` are not isomorphic. -/
theorem isEmpty_iso_of_not_isQuasiSymmetric_derivedBlocks {P₁ B₁ P₂ B₂ : Type*}
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (hnone : ∀ b₀ : B₁, ¬ IsQuasiSymmetric (derivedBlocks blocks₁ b₀))
    (hexists : ∃ c₀ : B₂, IsQuasiSymmetric (derivedBlocks blocks₂ c₀)) :
    IsEmpty (Iso blocks₁ blocks₂) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨c₀, hqs⟩ := hexists
  obtain ⟨b₀, rfl⟩ := (Iso.blockEquiv e).surjective c₀
  exact hnone b₀ ((iso_isQuasiSymmetric_iff (iso_derivedBlocks e b₀)).mpr hqs)

end DerivedIsoObstructions

end Papers.arxiv_2108_02529

end
