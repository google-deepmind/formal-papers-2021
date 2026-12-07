module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey B. Remmel and
   Sittipong Thamrongpairoj, "Positional Marked Patterns in Permutations",
   arXiv:2102.03867 (v4), https://arxiv.org/abs/2102.03867 (DOI: 10.46298/dmtcs.7171).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03867.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral Symmetries and Orbit Reductions for Positional Marked Patterns

Dihedral symmetries (`MarkedPattern.reverse`, `complement`, `revComplement`, `inv`, `rotate90`),
`Perm (Fin n)` transport lemmas (`permRotate90` and `pmpCount` invariance), compatible
`MulAction (DihedralGroup 4)` actions on `MarkedPattern` and `Equiv.Perm (Fin n)` (scoped inside
`Papers.«arxiv-2102.03867»`), Lemma 7 (`MarkedPattern.isPmpWilfEquivalent_of_mem_orbit`), and the
length-3 and length-4 orbit reductions for positional marked patterns (`arXiv:2102.03867v4`).

## Main declarations

- `MarkedPattern.reverse`, `MarkedPattern.complement`, `MarkedPattern.revComplement`,
  `MarkedPattern.inv`, `MarkedPattern.rotate90`: dihedral symmetries on `MarkedPattern`.
- `hasPmpMatch_mul_revPerm_reverse`, `hasPmpMatch_revPerm_mul_complement`,
  `hasPmpMatch_inv_inv`, `pmpCount_mul_revPerm_reverse`,
  `pmpCount_revPerm_mul_complement`, `pmpCount_revComplement`,
  `pmpCount_inv`, `permRotate90`, `pmpCount_permRotate90`.
- `MarkedPattern.instMulActionDihedralGroup4`,
  `MarkedPattern.instMulActionDihedralGroup4Perm` (scoped),
  `MarkedPattern.pmpCount_smul`, `MarkedPattern.isPmpWilfEquivalent_of_mem_orbit` (Lemma 7).
- `MarkedPattern.inv_pmp132At2`, `MarkedPattern.isPmpWilfEquivalent_pmp132At2_pmp132At3`,
  `MarkedPattern.mem_orbit_pmp2134At1_pmp1243At3`,
  `MarkedPattern.isPmpWilfEquivalent_pmp2134At1_pmp1243At3`,
  `MarkedPattern.mem_orbit_len3_rep` (`\label{4replen3}`).

## Source correspondence

Corresponds to Section 2 (diagram symmetry and Lemma 7 `\label{sym}`), Section 3.2
(`1\underline{3}2` and `13\underline{2}`), Section 4.2 (`\underline{2}134` and
`12\underline{4}3`), and Section 3 (`\label{4replen3}`) of `arXiv:2102.03867v4`
(`pmp.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 5. Dihedral Symmetries and Orbit Equivalence -/

namespace MarkedPattern

section DihedralSymmetries

/-- Reversal `τʳ` of a positional marked pattern. -/
def reverse (τ : MarkedPattern) : MarkedPattern := ⟨τ.pattern.reverse, τ.mark.rev⟩
/-- Complement `τᶜ` of a positional marked pattern. -/
def complement (τ : MarkedPattern) : MarkedPattern := ⟨τ.pattern.complement, τ.mark⟩
/-- Reverse-complement `τʳᶜ` of a positional marked pattern (`τ.reverse.complement`). -/
def revComplement (τ : MarkedPattern) : MarkedPattern := τ.reverse.complement
/-- Inverse `τ⁻¹` of a positional marked pattern, reflecting across the main diagonal. -/
def inv (τ : MarkedPattern) : MarkedPattern := ⟨τ.pattern.inv, τ.pattern.perm τ.mark⟩
/-- Counterclockwise 90-degree rotation of the diagram of `τ`: `τ.reverse.inv`. -/
def rotate90 (τ : MarkedPattern) : MarkedPattern := τ.reverse.inv

theorem revComplement_def (τ : MarkedPattern) : τ.revComplement = τ.reverse.complement := rfl
theorem rotate90_def (τ : MarkedPattern) : τ.rotate90 = τ.reverse.inv := rfl
@[simp, grind =] theorem size_reverse (τ : MarkedPattern) : τ.reverse.size = τ.size := rfl
@[simp, grind =] theorem size_complement (τ : MarkedPattern) : τ.complement.size = τ.size := rfl
@[simp, grind =] theorem size_revComplement (τ : MarkedPattern) : τ.revComplement.size = τ.size :=
  rfl
@[simp, grind =] theorem size_inv (τ : MarkedPattern) : τ.inv.size = τ.size := rfl
@[simp, grind =] theorem size_rotate90 (τ : MarkedPattern) : τ.rotate90.size = τ.size := rfl
@[simp, grind =] theorem pattern_reverse (τ : MarkedPattern) :
    τ.reverse.pattern = τ.pattern.reverse := rfl
@[simp, grind =] theorem pattern_complement (τ : MarkedPattern) :
    τ.complement.pattern = τ.pattern.complement := rfl
@[simp, grind =] theorem pattern_revComplement (τ : MarkedPattern) :
    τ.revComplement.pattern = τ.pattern.revComplement := rfl
@[simp, grind =] theorem pattern_inv (τ : MarkedPattern) : τ.inv.pattern = τ.pattern.inv := rfl
@[simp, grind =] theorem mark_reverse (τ : MarkedPattern) :
    (τ.reverse.mark : Fin τ.pattern.size) = τ.mark.rev := rfl
@[simp, grind =] theorem mark_complement (τ : MarkedPattern) :
    (τ.complement.mark : Fin τ.pattern.size) = τ.mark := rfl
@[simp, grind =] theorem mark_revComplement (τ : MarkedPattern) :
    (τ.revComplement.mark : Fin τ.pattern.size) = τ.mark.rev := rfl
@[simp, grind =] theorem mark_inv (τ : MarkedPattern) :
    (τ.inv.mark : Fin τ.pattern.size) = τ.pattern.perm τ.mark := rfl

private theorem eq_of_pattern_eq_val_mark {τ₁ τ₂ : MarkedPattern}
    (hp : τ₁.pattern = τ₂.pattern) (hm : τ₁.mark.val = τ₂.mark.val) : τ₁ = τ₂ := by
  cases τ₁ with | mk p₁ m₁ => cases τ₂ with | mk p₂ m₂ =>
    dsimp at hp hm; subst hp; congr 1; exact Fin.ext hm

@[simp, grind =] theorem reverse_reverse (τ : MarkedPattern) : τ.reverse.reverse = τ :=
  eq_of_pattern_eq_val_mark (PatternPerm.reverse_reverse _) (by simp)
@[simp, grind =] theorem complement_complement (τ : MarkedPattern) :
    τ.complement.complement = τ :=
  eq_of_pattern_eq_val_mark (PatternPerm.complement_complement _) rfl
@[simp, grind =] theorem revComplement_revComplement (τ : MarkedPattern) :
    τ.revComplement.revComplement = τ :=
  eq_of_pattern_eq_val_mark (PatternPerm.revComplement_revComplement _) (by simp)
@[simp, grind =] theorem inv_inv (τ : MarkedPattern) : τ.inv.inv = τ :=
  eq_of_pattern_eq_val_mark (PatternPerm.inv_inv _) (by
    change (τ.pattern.inv.perm (τ.pattern.perm τ.mark)).val = τ.mark.val
    rw [PatternPerm.perm_inv_apply_perm])

/-- Reversal and complement commute on positional marked patterns. -/
theorem reverse_complement (τ : MarkedPattern) : τ.reverse.complement = τ.complement.reverse :=
  eq_of_pattern_eq_val_mark (PatternPerm.reverse_complement _) rfl

/-- Inversion intertwines reversal and complement on positional marked patterns. -/
theorem inv_reverse (τ : MarkedPattern) : τ.reverse.inv = τ.inv.complement :=
  eq_of_pattern_eq_val_mark (PatternPerm.inv_reverse _) (by
    change (τ.pattern.reverse.perm τ.mark.rev).val = (τ.pattern.perm τ.mark).val
    rw [PatternPerm.perm_reverse_apply, Fin.rev_rev])

/-- Inversion intertwines complement and reversal on positional marked patterns. -/
theorem inv_complement (τ : MarkedPattern) : τ.complement.inv = τ.inv.reverse :=
  eq_of_pattern_eq_val_mark (PatternPerm.inv_complement _) rfl

/-- `rotate90` equals `τ.inv.complement`. -/
theorem rotate90_eq_inv_complement (τ : MarkedPattern) : τ.rotate90 = τ.inv.complement :=
  τ.inv_reverse

/-- Applying `rotate90` twice equals `revComplement`. -/
theorem rotate90_rotate90 (τ : MarkedPattern) : τ.rotate90.rotate90 = τ.revComplement := by
  change τ.reverse.inv.reverse.inv = τ.reverse.complement
  rw [inv_reverse, inv_inv]

/-- `rotate90` has order dividing `4`. -/
@[simp, grind =] theorem rotate90_four (τ : MarkedPattern) :
    τ.rotate90.rotate90.rotate90.rotate90 = τ := by
  rw [rotate90_rotate90, rotate90_rotate90, revComplement_revComplement]

/-- Conjugating `inv` by `rotate90` gives `inv (rotate90 τ) = rotate90^3 (inv τ)`. -/
theorem inv_rotate90_inv (τ : MarkedPattern) :
    τ.rotate90.inv = τ.inv.rotate90.rotate90.rotate90 := by
  have h1 : τ.rotate90.inv = τ.reverse := by rw [rotate90_def, inv_inv]
  have h2 : τ.inv.rotate90.rotate90.rotate90 = τ.reverse := by
    rw [rotate90_rotate90, revComplement_def, rotate90_def]
    have hcomp :
        τ.inv.reverse.inv.reverse.complement = τ.inv.inv.complement.reverse.complement := by
      rw [inv_reverse]
    rw [hcomp, inv_inv, reverse_complement, complement_complement]
  exact h1.trans h2.symm

end DihedralSymmetries

end MarkedPattern

section DihedralTransport

/-- Reversing `σ` via `σ * Fin.revPerm` reflects `HasPmpMatch τ ℓ` to `HasPmpMatch τ.reverse ℓ.rev`.
-/
@[simp, grind =] theorem hasPmpMatch_mul_revPerm_reverse {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) (ℓ : Fin n) :
    HasPmpMatch (σ * Fin.revPerm) τ.reverse ℓ.rev ↔ HasPmpMatch σ τ ℓ := by
  by_cases hn : 0 < n
  · rw [hasPmpMatch_iff_exists_patternEmbedding hn, hasPmpMatch_iff_exists_patternEmbedding hn]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(PatternPerm.reverseEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ)).symm f, ?_⟩
      change (f τ.mark.rev).rev = ℓ
      exact Fin.rev_inj.mp (by rw [Fin.rev_rev]; exact hf)
    · rintro ⟨f, hf⟩
      refine ⟨PatternPerm.reverseEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ) f, ?_⟩
      exact Fin.ext (by
        change (Fin.rev (f τ.mark.rev.rev)).val = ℓ.rev.val
        rw [Fin.rev_rev, hf]; rfl)
  · exact ⟨fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.reverse.mark).isLt) hn,
      fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.mark).isLt) hn⟩

/-- Complementing `σ` via `Fin.revPerm * σ` reflects `HasPmpMatch τ ℓ` to
`HasPmpMatch τ.complement ℓ`. -/
@[simp, grind =] theorem hasPmpMatch_revPerm_mul_complement {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) (ℓ : Fin n) :
    HasPmpMatch (Fin.revPerm * σ) τ.complement ℓ ↔ HasPmpMatch σ τ ℓ := by
  by_cases hn : 0 < n
  · rw [hasPmpMatch_iff_exists_patternEmbedding hn, hasPmpMatch_iff_exists_patternEmbedding hn]
    exact ⟨fun ⟨f, hf⟩ ↦
        ⟨(PatternPerm.complementEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ)).symm f, hf⟩,
      fun ⟨f, hf⟩ ↦
        ⟨PatternPerm.complementEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ) f, hf⟩⟩
  · exact ⟨fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.complement.mark).isLt) hn,
      fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.mark).isLt) hn⟩

/-- Inverting `σ` reflects `HasPmpMatch τ ℓ` to `HasPmpMatch τ.inv (σ ℓ)`. -/
@[simp, grind =] theorem hasPmpMatch_inv_inv {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern)
    (ℓ : Fin n) :
    HasPmpMatch σ⁻¹ τ.inv (σ ℓ) ↔ HasPmpMatch σ τ ℓ := by
  by_cases hn : 0 < n
  · rw [hasPmpMatch_iff_exists_patternEmbedding hn, hasPmpMatch_iff_exists_patternEmbedding hn]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(PatternPerm.invEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ)).symm f, ?_⟩
      change σ.symm (f (τ.pattern.perm τ.mark)) = ℓ
      have hf' : f (τ.pattern.perm τ.mark) = σ ℓ := hf
      rw [hf', Equiv.symm_apply_apply]
    · rintro ⟨f, hf⟩
      refine ⟨PatternPerm.invEmbeddingEquiv τ.pattern (PatternPerm.ofPerm hn σ) f, ?_⟩
      change σ (f (τ.pattern.perm.symm (τ.pattern.perm τ.mark))) = σ ℓ
      rw [Equiv.symm_apply_apply, hf]
  · exact ⟨fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.inv.mark).isLt) hn,
      fun ⟨e, _⟩ ↦ absurd (Nat.zero_le _ |>.trans_lt (e τ.mark).isLt) hn⟩

/-- Reversal preserves `pmpCount`: `pmp_{τʳ}(σʳ) = pmp_τ(σ)`. -/
@[simp, grind =] theorem pmpCount_mul_revPerm_reverse {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) :
    pmpCount (σ * Fin.revPerm) τ.reverse = pmpCount σ τ := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun ℓ _ ↦ ℓ.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_).symm
  · intro ℓ hℓ; rw [mem_pmpMatchSet_iff] at hℓ ⊢
    exact (hasPmpMatch_mul_revPerm_reverse σ τ ℓ).mpr hℓ
  · intro ℓ' hℓ'; rw [mem_pmpMatchSet_iff] at hℓ'
    refine ⟨ℓ'.rev, ?_, Fin.rev_rev ℓ'⟩
    rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_mul_revPerm_reverse σ τ ℓ'.rev).mp (by rwa [Fin.rev_rev])

/-- Complement preserves `pmpCount`: `pmp_{τᶜ}(σᶜ) = pmp_τ(σ)`. -/
@[simp, grind =] theorem pmpCount_revPerm_mul_complement {n : ℕ} (σ : Perm (Fin n))
    (τ : MarkedPattern) :
    pmpCount (Fin.revPerm * σ) τ.complement = pmpCount σ τ := by
  rw [pmpCount_def, pmpCount_def]; congr 1; ext ℓ
  simp only [mem_pmpMatchSet_iff, hasPmpMatch_revPerm_mul_complement]

/-- Reverse-complement preserves `pmpCount`: `pmp_{τʳᶜ}(σʳᶜ) = pmp_τ(σ)`. -/
@[simp, grind =] theorem pmpCount_revComplement {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpCount (Fin.revPerm * σ * Fin.revPerm) τ.revComplement = pmpCount σ τ := by
  change pmpCount (Fin.revPerm * σ * Fin.revPerm) τ.reverse.complement = pmpCount σ τ
  rw [mul_assoc, pmpCount_revPerm_mul_complement, pmpCount_mul_revPerm_reverse]

/-- Inversion preserves `pmpCount`: `pmp_{τ⁻¹}(σ⁻¹) = pmp_τ(σ)`. -/
@[simp, grind =] theorem pmpCount_inv {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpCount σ⁻¹ τ.inv = pmpCount σ τ := by
  rw [pmpCount_def, pmpCount_def]
  refine (Finset.card_bij (fun ℓ _ ↦ σ ℓ) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_).symm
  · intro ℓ hℓ; rw [mem_pmpMatchSet_iff] at hℓ ⊢; exact (hasPmpMatch_inv_inv σ τ ℓ).mpr hℓ
  · intro ℓ' hℓ'; rw [mem_pmpMatchSet_iff] at hℓ'
    refine ⟨σ⁻¹ ℓ', ?_, by simp⟩; rw [mem_pmpMatchSet_iff]
    exact (hasPmpMatch_inv_inv σ τ (σ⁻¹ ℓ')).mp (by simpa using hℓ')

/-- 90-degree counterclockwise rotation on `Equiv.Perm (Fin n)`: `(σ * Fin.revPerm)⁻¹`. -/
def permRotate90 {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin n) := (σ * Fin.revPerm)⁻¹
theorem permRotate90_def {n : ℕ} (σ : Perm (Fin n)) :
    permRotate90 σ = (σ * Fin.revPerm)⁻¹ := rfl
@[simp, grind =] theorem permRotate90_permRotate90 {n : ℕ} (σ : Perm (Fin n)) :
    permRotate90 (permRotate90 σ) = Fin.revPerm * σ * Fin.revPerm := by
  rw [permRotate90_def, permRotate90_def]; ext i; simp [Fin.revPerm_apply, mul_assoc]
@[grind =] theorem permRotate90_four {n : ℕ} (σ : Perm (Fin n)) :
    permRotate90 (permRotate90 (permRotate90 (permRotate90 σ))) = σ := by
  rw [permRotate90_permRotate90, permRotate90_permRotate90]; ext i
  simp [Fin.revPerm_apply, Fin.rev_rev]
@[simp, grind =] theorem pmpCount_permRotate90 {n : ℕ} (σ : Perm (Fin n)) (τ : MarkedPattern) :
    pmpCount (permRotate90 σ) τ.rotate90 = pmpCount σ τ := by
  rw [permRotate90_def, MarkedPattern.rotate90_def, pmpCount_inv, pmpCount_mul_revPerm_reverse]

end DihedralTransport

namespace MarkedPattern

section DihedralAction

/-- Apply `f` `i.val` times for `i : ZMod 4`. -/
def applyRot {α : Type*} (f : α → α) (i : ZMod 4) (x : α) : α :=
  Nat.iterate f i.val x

private lemma applyRot_add {α : Type*} (f : α → α) (hf : ∀ x, f (f (f (f x))) = x)
    (i j : ZMod 4) (x : α) :
    applyRot f (i + j) x = applyRot f i (applyRot f j x) := by
  have h4 : ∀ (k : ℕ) (y : α), f^[k % 4] y = f^[k] y := fun k y ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk : k < 4
      · rw [Nat.mod_eq_of_lt hk]
      · have hge : 4 ≤ k := Nat.le_of_not_lt hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
        have hm : m < m + 4 := by omega
        have hstep : f^[m + 4] y = f^[m] (f (f (f (f y)))) := by
          rw [Function.iterate_add_apply]; rfl
        rw [Nat.add_mod_right, hstep, hf y, ih m hm]
  dsimp only [applyRot]
  rw [ZMod.val_add, h4, Function.iterate_add_apply]

/-- Dihedral `D_4` action defined from a 90-degree rotation `rot` and diagonal reflection `refl`. -/
def d4Act {α : Type*} (rot refl : α → α) : DihedralGroup 4 → α → α
  | DihedralGroup.r i, x => applyRot rot (-i) x
  | DihedralGroup.sr i, x => applyRot rot i (refl x)

theorem mul_d4Act {α : Type*} (rot refl : α → α)
    (hrot4 : ∀ x, rot (rot (rot (rot x))) = x)
    (hrefl2 : ∀ x, refl (refl x) = x)
    (hconj : ∀ x, refl (rot x) = rot (rot (rot (refl x))))
    (g₁ g₂ : DihedralGroup 4) (x : α) :
    d4Act rot refl (g₁ * g₂) x = d4Act rot refl g₁ (d4Act rot refl g₂ x) := by
  have hrot_refl : ∀ (j : ZMod 4) (y : α),
      refl (applyRot rot j y) = applyRot rot (-j) (refl y) := by
    intro j y
    fin_cases j
    · rfl
    · exact hconj y
    · change refl (rot (rot y)) = rot (rot (refl y))
      rw [hconj, hconj]; simp only [hrot4]
    · change refl (rot (rot (rot y))) = rot (refl y)
      rw [hconj, hconj, hconj, hrot4, hrot4]
  rcases g₁ with i | i <;> rcases g₂ with j | j
  · simp only [DihedralGroup.r_mul_r, d4Act, neg_add]
    exact applyRot_add rot hrot4 (-i) (-j) x
  · simp only [DihedralGroup.r_mul_sr, d4Act]
    rw [sub_eq_add_neg, add_comm, applyRot_add rot hrot4 (-i) j (refl x)]
  · simp only [DihedralGroup.sr_mul_r, d4Act]
    rw [hrot_refl (-j) x, neg_neg, applyRot_add rot hrot4 i j (refl x)]
  · simp only [DihedralGroup.sr_mul_sr, d4Act]
    rw [hrot_refl j (refl x), hrefl2 x, neg_sub, sub_eq_add_neg,
      applyRot_add rot hrot4 i (-j) x]

/-- Left action of `DihedralGroup 4` on `MarkedPattern`: `r 3` acts by `rotate90` and `sr 0` acts
by `inv`. -/
instance instMulActionDihedralGroup4 : MulAction (DihedralGroup 4) MarkedPattern where
  smul := d4Act rotate90 inv
  one_smul _ := rfl
  mul_smul g₁ g₂ x := mul_d4Act rotate90 inv rotate90_four inv_inv inv_rotate90_inv g₁ g₂ x

private theorem smul_r_def (i : ZMod 4) (τ : MarkedPattern) :
    (DihedralGroup.r i : DihedralGroup 4) • τ = applyRot rotate90 (-i) τ := rfl
private theorem smul_sr_def (i : ZMod 4) (τ : MarkedPattern) :
    (DihedralGroup.sr i : DihedralGroup 4) • τ = applyRot rotate90 i τ.inv := rfl

@[grind =] theorem r_zero_smul (τ : MarkedPattern) :
    (DihedralGroup.r 0 : DihedralGroup 4) • τ = τ := rfl
@[simp, grind =] theorem r_three_smul (τ : MarkedPattern) :
    (DihedralGroup.r 3 : DihedralGroup 4) • τ = τ.rotate90 := rfl
@[simp, grind =] theorem r_two_smul (τ : MarkedPattern) :
    (DihedralGroup.r 2 : DihedralGroup 4) • τ = τ.revComplement := by
  rw [smul_r_def]; change τ.rotate90.rotate90 = τ.revComplement; exact τ.rotate90_rotate90
@[simp, grind =] theorem r_one_smul (τ : MarkedPattern) :
    (DihedralGroup.r 1 : DihedralGroup 4) • τ = τ.rotate90.rotate90.rotate90 := rfl
@[simp, grind =] theorem sr_zero_smul (τ : MarkedPattern) :
    (DihedralGroup.sr 0 : DihedralGroup 4) • τ = τ.inv := rfl
@[simp, grind =] theorem sr_one_smul (τ : MarkedPattern) :
    (DihedralGroup.sr 1 : DihedralGroup 4) • τ = τ.complement := by
  rw [smul_sr_def]; change τ.inv.rotate90 = τ.complement
  rw [rotate90_eq_inv_complement, inv_inv]
@[simp, grind =] theorem sr_two_smul (τ : MarkedPattern) :
    (DihedralGroup.sr 2 : DihedralGroup 4) • τ = τ.inv.rotate90.rotate90 := rfl
@[simp, grind =] theorem sr_three_smul (τ : MarkedPattern) :
    (DihedralGroup.sr 3 : DihedralGroup 4) • τ = τ.reverse := by
  rw [smul_sr_def]; change τ.inv.rotate90.rotate90.rotate90 = τ.reverse
  rw [rotate90_rotate90, revComplement_def, rotate90_def]
  have hcomp :
      τ.inv.reverse.inv.reverse.complement = τ.inv.inv.complement.reverse.complement := by
    rw [inv_reverse]
  rw [hcomp, inv_inv, reverse_complement, complement_complement]

/-- Left action of `DihedralGroup 4` on `Equiv.Perm (Fin n)` (scoped to
`Papers.«arxiv-2102.03867»`). -/
scoped instance instMulActionDihedralGroup4Perm (n : ℕ) :
    MulAction (DihedralGroup 4) (Equiv.Perm (Fin n)) where
  smul := d4Act permRotate90 Inv.inv
  one_smul σ := rfl
  mul_smul g₁ g₂ σ := by
    refine mul_d4Act permRotate90 Inv.inv permRotate90_four _root_.inv_inv
      (fun x ↦ ?_) g₁ g₂ σ
    have h1 : (permRotate90 x)⁻¹ = x * Fin.revPerm := by
      rw [permRotate90_def, _root_.inv_inv]
    have h2 : permRotate90 (permRotate90 (permRotate90 x⁻¹)) = x * Fin.revPerm := by
      rw [permRotate90_permRotate90, permRotate90_def]
      ext i; simp [Fin.revPerm_apply]
    exact h1.trans h2.symm

private theorem perm_smul_r_def {n : ℕ} (i : ZMod 4) (σ : Equiv.Perm (Fin n)) :
    (DihedralGroup.r i : DihedralGroup 4) • σ = applyRot permRotate90 (-i) σ := rfl
private theorem perm_smul_sr_def {n : ℕ} (i : ZMod 4) (σ : Equiv.Perm (Fin n)) :
    (DihedralGroup.sr i : DihedralGroup 4) • σ = applyRot permRotate90 i σ⁻¹ := rfl

/-- Every `g : DihedralGroup 4` preserves `pmpCount` when acting simultaneously on `σ` and `τ`. -/
theorem pmpCount_smul {n : ℕ} (g : DihedralGroup 4) (σ : Equiv.Perm (Fin n))
    (τ : MarkedPattern) :
    pmpCount (g • σ) (g • τ) = pmpCount σ τ := by
  have hrot_pres : ∀ (k : ZMod 4) (σ' : Equiv.Perm (Fin n)) (τ' : MarkedPattern),
      pmpCount (applyRot permRotate90 k σ') (applyRot rotate90 k τ') = pmpCount σ' τ' := by
    intro k σ' τ'
    fin_cases k
    · rfl
    · exact pmpCount_permRotate90 σ' τ'
    · change pmpCount (permRotate90 (permRotate90 σ')) τ'.rotate90.rotate90 = pmpCount σ' τ'
      rw [pmpCount_permRotate90, pmpCount_permRotate90]
    · change pmpCount (permRotate90 (permRotate90 (permRotate90 σ')))
        τ'.rotate90.rotate90.rotate90 = pmpCount σ' τ'
      rw [pmpCount_permRotate90, pmpCount_permRotate90, pmpCount_permRotate90]
  rcases g with i | i
  · rw [perm_smul_r_def, smul_r_def]; exact hrot_pres (-i) σ τ
  · rw [perm_smul_sr_def, smul_sr_def]
    exact (hrot_pres i σ⁻¹ τ.inv).trans (pmpCount_inv σ τ)

/-- Patterns in the same `DihedralGroup 4` orbit are `pmp`-Wilf equivalent. -/
theorem isPmpWilfEquivalent_of_mem_orbit {τ₁ τ₂ : MarkedPattern}
    (h : τ₂ ∈ MulAction.orbit (DihedralGroup 4) τ₁) :
    τ₁.IsPmpWilfEquivalent τ₂ := by
  rcases MulAction.mem_orbit_iff.mp h with ⟨g, rfl⟩
  exact isPmpWilfEquivalent_of_equiv
    (fun n ↦
      { toFun := fun σ ↦ g • σ
        invFun := fun σ ↦ g⁻¹ • σ
        left_inv := fun σ ↦ inv_smul_smul g σ
        right_inv := fun σ ↦ smul_inv_smul g σ })
    (fun _ σ ↦ pmpCount_smul g σ τ₁)

/-- Applying any dihedral symmetry `g : DihedralGroup 4` gives a `pmp`-Wilf equivalent pattern. -/
theorem isPmpWilfEquivalent_smul (g : DihedralGroup 4) (τ : MarkedPattern) :
    τ.IsPmpWilfEquivalent (g • τ) :=
  isPmpWilfEquivalent_of_mem_orbit (MulAction.mem_orbit τ g)
/-- Reversal preserves `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_reverse (τ : MarkedPattern) : τ.IsPmpWilfEquivalent τ.reverse := by
  rw [← sr_three_smul]; exact isPmpWilfEquivalent_smul (DihedralGroup.sr 3) τ
/-- Complement preserves `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_complement (τ : MarkedPattern) :
    τ.IsPmpWilfEquivalent τ.complement := by
  rw [← sr_one_smul]; exact isPmpWilfEquivalent_smul (DihedralGroup.sr 1) τ
/-- Reverse-complement preserves `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_revComplement (τ : MarkedPattern) :
    τ.IsPmpWilfEquivalent τ.revComplement := by
  rw [← r_two_smul]; exact isPmpWilfEquivalent_smul (DihedralGroup.r 2) τ
/-- Inversion preserves `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_inv (τ : MarkedPattern) : τ.IsPmpWilfEquivalent τ.inv := by
  rw [← sr_zero_smul]; exact isPmpWilfEquivalent_smul (DihedralGroup.sr 0) τ
/-- 90-degree rotation preserves `pmp`-Wilf equivalence. -/
theorem isPmpWilfEquivalent_rotate90 (τ : MarkedPattern) : τ.IsPmpWilfEquivalent τ.rotate90 := by
  rw [← r_three_smul]; exact isPmpWilfEquivalent_smul (DihedralGroup.r 3) τ

end DihedralAction

section OrbitReductions

/-- `1\underline{3}2` and `13\underline{2}` are inverses of each other. -/
@[simp, grind =] theorem inv_pmp132At2 : pmp132At2.inv = pmp132At3 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)

/-- `1\underline{3}2` and `13\underline{2}` are `pmp`-Wilf equivalent by diagram symmetry. -/
theorem isPmpWilfEquivalent_pmp132At2_pmp132At3 : pmp132At2.IsPmpWilfEquivalent pmp132At3 := by
  rw [← inv_pmp132At2]; exact isPmpWilfEquivalent_inv pmp132At2

/-- `(pmp2134At1.revComplement).inv = pmp1243At3`. -/
theorem revComplement_inv_pmp2134At1 : pmp2134At1.revComplement.inv = pmp1243At3 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)

/-- `\underline{2}134` and `12\underline{4}3` lie in the same `DihedralGroup 4` orbit. -/
theorem mem_orbit_pmp2134At1_pmp1243At3 :
    pmp1243At3 ∈ MulAction.orbit (DihedralGroup 4) pmp2134At1 := by
  rw [← revComplement_inv_pmp2134At1]
  refine MulAction.mem_orbit_iff.mpr ⟨DihedralGroup.sr 0 * DihedralGroup.r 2, ?_⟩
  rw [mul_smul, r_two_smul, sr_zero_smul]

/-- `\underline{2}134` and `12\underline{4}3` are `pmp`-Wilf equivalent by diagram symmetry. -/
theorem isPmpWilfEquivalent_pmp2134At1_pmp1243At3 : pmp2134At1.IsPmpWilfEquivalent pmp1243At3 :=
  isPmpWilfEquivalent_of_mem_orbit mem_orbit_pmp2134At1_pmp1243At3

private lemma len3_orb (g : DihedralGroup 4) {r t : MarkedPattern} (h : g • r = t) :
    t ∈ MulAction.orbit (DihedralGroup 4) r := MulAction.mem_orbit_iff.mpr ⟨g, h⟩

/-- Every positional marked pattern of length `3` (`S_3^*`, of cardinality `18`) lies in the
`DihedralGroup 4` orbit of `\underline{1}23`, `1\underline{2}3`, `\underline{1}32`, or
`1\underline{3}2`. -/
theorem mem_orbit_len3_rep {τ : MarkedPattern} (hτ : τ ∈ ofSize 3) :
    τ ∈ MulAction.orbit (DihedralGroup 4) pmp123At1 ∨
      τ ∈ MulAction.orbit (DihedralGroup 4) pmp123At2 ∨
      τ ∈ MulAction.orbit (DihedralGroup 4) pmp132At1 ∨
      τ ∈ MulAction.orbit (DihedralGroup 4) pmp132At2 := by
  have hsz : τ.size = 3 := mem_ofSize.mp hτ
  rcases τ with ⟨π, m⟩; dsimp only [size_mk] at hsz
  have hπ := PatternPerm.eq_of_size_eq_three hsz
  have hm : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 := by omega
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm with hmv | hmv | hmv
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this; exact Or.inl (MulAction.mem_orbit_self _)
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inl (MulAction.mem_orbit_self _))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inl (len3_orb (DihedralGroup.r 2) (by
      rw [r_two_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inl (MulAction.mem_orbit_self _)))
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (MulAction.mem_orbit_self _)))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.sr 0) (by
      rw [sr_zero_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.sr 2) (by
      rw [sr_two_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.r 2) (by
      rw [r_two_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inl (len3_orb (DihedralGroup.r 2) (by
      rw [r_two_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.r 1) (by
      rw [r_one_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.sr 3) (by
      rw [sr_three_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide)
        (by decide)))))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inl (len3_orb (DihedralGroup.r 1) (by
      rw [r_one_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inl (len3_orb (DihedralGroup.r 3) (by
      rw [r_three_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.sr 1) (by
      rw [sr_one_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inr (Or.inr (len3_orb (DihedralGroup.r 3) (by
      rw [r_three_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))))
  · have : m = ⟨0, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inl (len3_orb (DihedralGroup.r 3) (by
      rw [r_three_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))
  · have : m = ⟨1, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inr (Or.inl (len3_orb (DihedralGroup.r 1) (by
      rw [r_one_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide))))
  · have : m = ⟨2, by decide⟩ := Fin.ext hmv; subst this
    exact Or.inl (len3_orb (DihedralGroup.r 1) (by
      rw [r_one_smul]; exact eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) (by decide)))

end OrbitReductions

end MarkedPattern

end Papers.arxiv_2102_03867

