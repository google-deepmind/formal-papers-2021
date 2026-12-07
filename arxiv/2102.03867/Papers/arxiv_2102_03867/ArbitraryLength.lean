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

public import Papers.arxiv_2102_03867.FerrersBoard
public import PaperLib.Combinatorics.PermutationPattern.Basic
public import Mathlib.Data.List.Intervals

/-!
# Patterns of Arbitrary Length and Quadrant Marked Mesh Pattern Refinement

Direct-sum prepending patterns (`1\underline{2} ⊕ τ`, `\underline{2}1 ⊕ τ`, `2\underline{1} ⊕ τ`),
statistic intertwining on Babson–West fibers `S_n^Q ≃ S_{λ(Q)}`, arbitrary-length single-pattern
and multi-pattern `pmp`-Wilf equivalences (alongside length-3, length-4, and `{3, ..., k}`
rearrangement formulations), and the realization of quadrant marked mesh patterns `MMP(a, b, c, d)`
via collections of positional marked patterns (`arXiv:2102.03867v4`).

## Main declarations

- **Direct-sum prepending (`MarkedPattern`)**: `MarkedPattern.prepend12At2`,
  `MarkedPattern.prepend21At1`, `MarkedPattern.prepend21At2`, `MarkedPattern.inv_prepend12At2`,
  `MarkedPattern.inv_prepend21At2`, `MarkedPattern.inv_prepend21At1`.
- **Dominant-cell match characterizations and fiber intertwining (permutation transport)**:
  `hasPmpMatch_prepend12At2_iff`, `hasPmpMatch_prepend21At1_iff`,
  `hasMultiPmpMatch_image_prepend12At2_iff`,
  `hasMultiPmpMatch_image_prepend21At1_iff`,
  `multiPmpCount_prepend12At2_eq_boardPmpCount12At2`,
  `multiPmpCount_prepend21At1_eq_boardPmpCount21At1`,
  `sum_fiber_pmpCount_prepend12At2`, `sum_fiber_pmpCount_prepend21At1`.
- **Arbitrary-length and multi-pattern `pmp`-Wilf equivalences (`MarkedPattern`)**:
  `MarkedPattern.isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1`,
  `MarkedPattern.isPmpWilfEquivalent_prepend12At2_prepend21At1`,
  `MarkedPattern.isPmpWilfEquivalent_prepend12At2_prepend21At2`,
  `MarkedPattern.isPmpWilfEquivalent_prepend21At1_prepend21At2`,
  length-3 and length-4 specializations (`pmp123At2`, `pmp213At1`, `pmp213At2`, `pmp1234At2`,
  `pmp2134At1`, `pmp2134At2`, `pmp1243At2`, `pmp2143At1`, `pmp2143At2`),
  `MarkedPattern.rearrangementPmp12At2`, `MarkedPattern.rearrangementPmp21At1`,
  `MarkedPattern.rearrangementPmp21At2`, `MarkedPattern.isPmpWilfEquivalent_rearrangement`,
  `MarkedPattern.isMultiPmpWilfEquivalent_rearrangement_family`.
- **Quadrant marked mesh pattern refinement**: `MarkedPattern.mmpPatternSet`,
  `matchesMMP_iff_hasMultiPmpMatch`, `mmpCount_eq_multiPmpCount`,
  `MarkedPattern.mmpPatternSet_2000`, `matchesMMP_2000_iff`,
  `matchesMMP_3011_example`.

## Source correspondence

Corresponds to `arXiv:2102.03867v4` (`pmp.tex`):
- Section 1 & Section 5 (`\label{lengthn}`):
  `MarkedPattern.isPmpWilfEquivalent_prepend12At2_prepend21At1`,
  `MarkedPattern.isPmpWilfEquivalent_prepend12At2_prepend21At2`,
  `MarkedPattern.isPmpWilfEquivalent_prepend21At1_prepend21At2`,
  `MarkedPattern.isPmpWilfEquivalent_rearrangement`.
- Section 3.2 Remark (`1\underline{2}3` and `\underline{2}13`) and Section 4.2 specializations:
  `MarkedPattern.isPmpWilfEquivalent_pmp123At2_pmp213At1`,
  `MarkedPattern.isPmpWilfEquivalent_pmp1234At2_pmp2134At1`,
  `MarkedPattern.isPmpWilfEquivalent_pmp1243At2_pmp2143At1`.
- Section 5 (`\label{lenn}`, Lemma 28 `\label{bite}`):
  `sum_fiber_pmpCount_prepend12At2`, `sum_fiber_pmpCount_prepend21At1`.
- Section 6 (`\label{future}`, Theorem 30 and quadrant marked mesh pattern refinement):
  `MarkedPattern.isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1`,
  `MarkedPattern.isMultiPmpWilfEquivalent_rearrangement_family`,
  `MarkedPattern.mmpPatternSet`, `matchesMMP_iff_hasMultiPmpMatch`,
  `mmpCount_eq_multiPmpCount`, `matchesMMP_2000_iff`,
  `matchesMMP_3011_example`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03867

open Equiv (Perm)

/-! ### 1. Direct-Sum Prepending Patterns (`1\underline{2} ⊕ τ`, `\underline{2}1 ⊕ τ`) -/

namespace MarkedPattern

section Prepending

/-- The positional marked pattern `1\underline{2} ⊕ τ`, placing `12` marked at index `1` below and
to the left of `τ` shifted up by `2`. -/
def prepend12At2 (τ : PatternPerm) : MarkedPattern :=
  ⟨PatternPerm.perm12.directSum τ, ⟨1, by simp [PatternPerm.size_directSum]; omega⟩⟩

/-- The positional marked pattern `\underline{2}1 ⊕ τ`, placing `21` marked at index `0` below and
to the left of `τ` shifted up by `2`. -/
def prepend21At1 (τ : PatternPerm) : MarkedPattern :=
  ⟨PatternPerm.perm21.directSum τ, ⟨0, by simp [PatternPerm.size_directSum]⟩⟩

/-- The positional marked pattern `2\underline{1} ⊕ τ`, placing `21` marked at index `1` below and
to the left of `τ` shifted up by `2`. -/
def prepend21At2 (τ : PatternPerm) : MarkedPattern :=
  ⟨PatternPerm.perm21.directSum τ, ⟨1, by simp [PatternPerm.size_directSum]; omega⟩⟩

theorem prepend12At2_def (τ : PatternPerm) :
    prepend12At2 τ =
      ⟨PatternPerm.perm12.directSum τ, ⟨1, by simp [PatternPerm.size_directSum]; omega⟩⟩ := rfl

theorem prepend21At1_def (τ : PatternPerm) :
    prepend21At1 τ = ⟨PatternPerm.perm21.directSum τ, ⟨0, by simp [PatternPerm.size_directSum]⟩⟩ :=
  rfl

theorem prepend21At2_def (τ : PatternPerm) :
    prepend21At2 τ =
      ⟨PatternPerm.perm21.directSum τ, ⟨1, by simp [PatternPerm.size_directSum]; omega⟩⟩ := rfl

@[simp, grind =] theorem pattern_prepend12At2 (τ : PatternPerm) :
    (prepend12At2 τ).pattern = PatternPerm.perm12.directSum τ := rfl

@[simp, grind =] theorem pattern_prepend21At1 (τ : PatternPerm) :
    (prepend21At1 τ).pattern = PatternPerm.perm21.directSum τ := rfl

@[simp, grind =] theorem pattern_prepend21At2 (τ : PatternPerm) :
    (prepend21At2 τ).pattern = PatternPerm.perm21.directSum τ := rfl

@[simp, grind =] theorem size_prepend12At2 (τ : PatternPerm) :
    (prepend12At2 τ).size = 2 + τ.size := by
  rw [size_def, pattern_prepend12At2, PatternPerm.size_directSum, PatternPerm.size_perm12]

@[simp, grind =] theorem size_prepend21At1 (τ : PatternPerm) :
    (prepend21At1 τ).size = 2 + τ.size := by
  rw [size_def, pattern_prepend21At1, PatternPerm.size_directSum, PatternPerm.size_perm21]

@[simp, grind =] theorem size_prepend21At2 (τ : PatternPerm) :
    (prepend21At2 τ).size = 2 + τ.size := by
  rw [size_def, pattern_prepend21At2, PatternPerm.size_directSum, PatternPerm.size_perm21]

@[simp, grind =] theorem val_mark_prepend12At2 (τ : PatternPerm) :
    (prepend12At2 τ).mark.val = 1 := rfl

@[simp, grind =] theorem val_mark_prepend21At1 (τ : PatternPerm) :
    (prepend21At1 τ).mark.val = 0 := rfl

@[simp, grind =] theorem val_mark_prepend21At2 (τ : PatternPerm) :
    (prepend21At2 τ).mark.val = 1 := rfl

/-- Reflecting `1\underline{2} ⊕ τ` across the main diagonal yields `1\underline{2} ⊕ τ⁻¹`. -/
@[simp, grind =] theorem inv_prepend12At2 (τ : PatternPerm) :
    (prepend12At2 τ).inv = prepend12At2 τ.inv := by
  have hp : (prepend12At2 τ).inv.pattern = (prepend12At2 τ.inv).pattern := by
    rw [pattern_inv, pattern_prepend12At2, pattern_prepend12At2,
      PatternPerm.inv_directSum, PatternPerm.inv_perm12]
  refine eq_of_size_eq (by rw [size_def, size_def, hp]) (PatternPerm.ext_iff.mp hp).2 ?_
  have hm : (prepend12At2 τ).mark =
      Fin.castAdd τ.size (⟨1, by decide⟩ : Fin PatternPerm.perm12.size) := Fin.ext rfl
  change ((PatternPerm.perm12.directSum τ).perm (prepend12At2 τ).mark).val = 1
  rw [hm]
  exact (congrArg Fin.val (PatternPerm.perm_directSum_castAdd PatternPerm.perm12 τ
    ⟨1, by decide⟩)).trans rfl

/-- Reflecting `2\underline{1} ⊕ τ` across the main diagonal yields `\underline{2}1 ⊕ τ⁻¹`. -/
@[simp, grind =] theorem inv_prepend21At2 (τ : PatternPerm) :
    (prepend21At2 τ).inv = prepend21At1 τ.inv := by
  have hp : (prepend21At2 τ).inv.pattern = (prepend21At1 τ.inv).pattern := by
    rw [pattern_inv, pattern_prepend21At2, pattern_prepend21At1,
      PatternPerm.inv_directSum, PatternPerm.inv_perm21]
  refine eq_of_size_eq (by rw [size_def, size_def, hp]) (PatternPerm.ext_iff.mp hp).2 ?_
  have hm : (prepend21At2 τ).mark =
      Fin.castAdd τ.size (⟨1, by decide⟩ : Fin PatternPerm.perm21.size) := Fin.ext rfl
  change ((PatternPerm.perm21.directSum τ).perm (prepend21At2 τ).mark).val = 0
  rw [hm]
  exact (congrArg Fin.val (PatternPerm.perm_directSum_castAdd PatternPerm.perm21 τ
    ⟨1, by decide⟩)).trans rfl

/-- Reflecting `\underline{2}1 ⊕ τ` across the main diagonal yields `2\underline{1} ⊕ τ⁻¹`. -/
@[simp, grind =] theorem inv_prepend21At1 (τ : PatternPerm) :
    (prepend21At1 τ).inv = prepend21At2 τ.inv := by
  rw [← inv_inv (prepend21At2 τ.inv), inv_prepend21At2, PatternPerm.inv_inv]

end Prepending

end MarkedPattern

/-! ### 2. Match Characterizations and Fiber Generating Polynomial Intertwining -/

section FiberIntertwining

private def consTwoEmb {k n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ < i₁) (e' : Fin k ↪o Fin n)
    (he : ∀ a : Fin k, i₁ < e' a) : Fin (2 + k) ↪o Fin n :=
  let fn : Fin (2 + k) → Fin n := fun x ↦
    if hx0 : x.val = 0 then i₀
    else if hx1 : x.val = 1 then i₁
    else e' ⟨x.val - 2, by omega⟩
  OrderEmbedding.ofStrictMono fn fun x y hxy ↦ by
    have hlt : x.val < y.val := Fin.lt_def.mp hxy
    dsimp only [fn]
    by_cases hx0 : x.val = 0
    · rw [dite_eq_left hx0]
      by_cases hy0 : y.val = 0
      · omega
      · rw [dite_eq_right hy0]
        by_cases hy1 : y.val = 1
        · rw [dite_eq_left hy1]; exact hi
        · rw [dite_eq_right hy1]; exact hi.trans (he ⟨y.val - 2, by omega⟩)
    · rw [dite_eq_right hx0]
      have hy0 : y.val ≠ 0 := by omega
      have hy1 : y.val ≠ 1 := by omega
      rw [dite_eq_right hy0, dite_eq_right hy1]
      by_cases hx1 : x.val = 1
      · rw [dite_eq_left hx1]; exact he ⟨y.val - 2, by omega⟩
      · rw [dite_eq_right hx1]
        exact e'.strictMono (Fin.lt_def.mpr (by dsimp; omega))

private lemma hasPmpMatch_directSum_two_iff {n : ℕ} (π : Perm (Fin n)) (ρ τ : PatternPerm)
    (hρ : ρ.size = 2) (m : Fin (ρ.directSum τ).size) (hm : m.val < 2) (t : Fin n) :
    HasPmpMatch π ⟨ρ.directSum τ, m⟩ t ↔
      ∃ i₀ i₁ : Fin n, i₀ < i₁ ∧ (if m.val = 0 then i₀ else i₁) = t ∧
        (π i₀ < π i₁ ↔ ρ.perm ⟨0, by omega⟩ < ρ.perm ⟨1, by omega⟩) ∧
        isDominantCell τ π i₁ (max (π i₀) (π i₁)) := by
  rw [hasPmpMatch_iff]
  have hmsz : (⟨ρ.directSum τ, m⟩ : MarkedPattern).size = ρ.size + τ.size :=
    (MarkedPattern.size_mk _ _).trans (PatternPerm.size_directSum ρ τ)
  constructor
  · rintro ⟨e, hmark, hiso⟩
    let e₀ : Fin (ρ.size + τ.size) ↪o Fin n :=
      (Fin.castOrderIso hmsz.symm).toOrderEmbedding.trans e
    let c0 : Fin (ρ.size + τ.size) := Fin.castAdd τ.size ⟨0, by omega⟩
    let c1 : Fin (ρ.size + τ.size) := Fin.castAdd τ.size ⟨1, by omega⟩
    have hc01 : c0 < c1 := Fin.lt_def.mpr (by simp [c0, c1])
    let i₀ := e₀ c0
    let i₁ := e₀ c1
    have hm_eq : (if m.val = 0 then i₀ else i₁) = t := by
      by_cases hm0 : m.val = 0
      · have hmc : m.cast (PatternPerm.size_directSum ρ τ) = c0 := Fin.ext hm0
        rw [ite_eq_left hm0]
        exact (congrArg e (Fin.ext (congrArg Fin.val hmc.symm))).trans hmark
      · have hm1 : m.val = 1 := by omega
        have hmc : m.cast (PatternPerm.size_directSum ρ τ) = c1 := Fin.ext hm1
        rw [ite_eq_right hm0]
        exact (congrArg e (Fin.ext (congrArg Fin.val hmc.symm))).trans hmark
    have hval_cast : ∀ u : Fin ρ.size,
        ((ρ.directSum τ).perm (Fin.castAdd τ.size u)).val = (ρ.perm u).val := fun u ↦
      congrArg Fin.val (PatternPerm.perm_directSum_castAdd ρ τ u)
    have hval_nat : ∀ a : Fin τ.size,
        ((ρ.directSum τ).perm (Fin.natAdd ρ.size a)).val = ρ.size + (τ.perm a).val := fun a ↦
      congrArg Fin.val (PatternPerm.perm_directSum_natAdd ρ τ a)
    have hiso₀ : ∀ x y : Fin (ρ.size + τ.size),
        π (e₀ x) < π (e₀ y) ↔
          ((ρ.directSum τ).perm (x.cast (PatternPerm.size_directSum ρ τ).symm)).val <
            ((ρ.directSum τ).perm (y.cast (PatternPerm.size_directSum ρ τ).symm)).val :=
      fun x y ↦ (isOrderIsomorphic_def _ _).mp hiso (x.cast hmsz.symm) (y.cast hmsz.symm)
    have hrel01 : π i₀ < π i₁ ↔ ρ.perm ⟨0, by omega⟩ < ρ.perm ⟨1, by omega⟩ := by
      refine (hiso₀ c0 c1).trans ?_
      change ((ρ.directSum τ).perm (Fin.castAdd τ.size ⟨0, by omega⟩)).val <
          ((ρ.directSum τ).perm (Fin.castAdd τ.size ⟨1, by omega⟩)).val ↔ _
      rw [hval_cast, hval_cast, ← Fin.lt_def]
    refine ⟨i₀, i₁, e₀.strictMono hc01, hm_eq, hrel01, ?_⟩
    rw [isDominantCell_iff]
    refine ⟨(Fin.natAddOrderEmb ρ.size).trans e₀, fun a ↦ ⟨?_, ?_⟩, ?_⟩
    · exact e₀.strictMono (Fin.lt_def.mpr (by simp [c1, hρ]; omega))
    · refine max_lt ?_ ?_
      · refine (hiso₀ c0 (Fin.natAdd ρ.size a)).mpr ?_
        change ((ρ.directSum τ).perm (Fin.castAdd τ.size ⟨0, by omega⟩)).val <
          ((ρ.directSum τ).perm (Fin.natAdd ρ.size a)).val
        rw [hval_cast, hval_nat]
        have := (ρ.perm ⟨0, by omega⟩).isLt; omega
      · refine (hiso₀ c1 (Fin.natAdd ρ.size a)).mpr ?_
        change ((ρ.directSum τ).perm (Fin.castAdd τ.size ⟨1, by omega⟩)).val <
          ((ρ.directSum τ).perm (Fin.natAdd ρ.size a)).val
        rw [hval_cast, hval_nat]
        have := (ρ.perm ⟨1, by omega⟩).isLt; omega
    · rw [isOrderIsomorphic_def]
      intro a b
      refine (hiso₀ (Fin.natAdd ρ.size a) (Fin.natAdd ρ.size b)).trans ?_
      change ((ρ.directSum τ).perm (Fin.natAdd ρ.size a)).val <
        ((ρ.directSum τ).perm (Fin.natAdd ρ.size b)).val ↔ _
      rw [hval_nat, hval_nat, Nat.add_lt_add_iff_left, ← Fin.lt_def]
  · rintro ⟨i₀, i₁, hi01, hm_eq, hrel01, hdom⟩
    rw [isDominantCell_iff] at hdom
    rcases hdom with ⟨e', hcr, hiso'⟩
    have hsz : (⟨ρ.directSum τ, m⟩ : MarkedPattern).size = 2 + τ.size := by
      rw [MarkedPattern.size_mk, PatternPerm.size_directSum, hρ]
    let e : Fin (⟨ρ.directSum τ, m⟩ : MarkedPattern).size ↪o Fin n :=
      (Fin.castOrderIso hsz).toOrderEmbedding.trans
        (consTwoEmb hi01 e' (fun a ↦ (hcr a).1))
    refine ⟨e, ?_, (isOrderIsomorphic_def _ _).mpr fun x y ↦ ?_⟩
    · have hmv : ((Fin.castOrderIso hsz) m).val = m.val := rfl
      change consTwoEmb hi01 e' (fun a ↦ (hcr a).1) ((Fin.castOrderIso hsz) m) = t
      dsimp only [consTwoEmb]
      by_cases hm0 : m.val = 0
      · rw [ite_eq_left hm0] at hm_eq
        change (if h0 : ((Fin.castOrderIso hsz) m).val = 0 then i₀ else _) = t
        rw [dite_eq_left (hmv.trans hm0)]
        exact hm_eq
      · have hm1 : m.val = 1 := by omega
        rw [ite_eq_right hm0] at hm_eq
        change (if h0 : ((Fin.castOrderIso hsz) m).val = 0 then i₀
          else if h1 : ((Fin.castOrderIso hsz) m).val = 1 then i₁ else _) = t
        rw [dite_eq_right (hmv ▸ hm0), dite_eq_left (hmv.trans hm1)]
        exact hm_eq
    · have hp : ∀ z : Fin (ρ.directSum τ).size,
          ((ρ.directSum τ).perm z).val =
            if hz : z.val < 2 then (ρ.perm ⟨z.val, by omega⟩).val
            else 2 + (τ.perm ⟨z.val - 2,
              by have := z.isLt; simp [PatternPerm.size_directSum, hρ] at this; omega⟩).val := by
        intro z
        have hv := PatternPerm.val_perm_directSum ρ τ z
        by_cases hz : z.val < 2
        · have hz' : z.val < ρ.size := by omega
          rw [hv, dite_eq_left hz', dite_eq_left hz]
        · have hz' : ¬ z.val < ρ.size := by omega
          rw [hv, dite_eq_right hz', dite_eq_right hz]
          have hsub :
              (⟨z.val - ρ.size,
                by have := z.isLt; simp [PatternPerm.size_directSum] at this; omega⟩ :
                Fin τ.size) =
              ⟨z.val - 2,
                by have := z.isLt; simp [PatternPerm.size_directSum, hρ] at this; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsub]; omega
      change π (e x) < π (e y) ↔
        ((ρ.directSum τ).perm x).val < ((ρ.directSum τ).perm y).val
      rw [hp x, hp y]
      have he_val : ∀ z : Fin (ρ.directSum τ).size,
          e z = if hz0 : z.val = 0 then i₀ else if hz1 : z.val = 1 then i₁
            else e' ⟨z.val - 2,
              by have := z.isLt; simp [PatternPerm.size_directSum, hρ] at this; omega⟩ :=
        fun z ↦ rfl
      rw [he_val x, he_val y]
      have h0_lt : ∀ a : Fin τ.size, π i₀ < π (e' a) := fun a ↦
        (le_max_left _ _).trans_lt (hcr a).2
      have h1_lt : ∀ a : Fin τ.size, π i₁ < π (e' a) := fun a ↦
        (le_max_right _ _).trans_lt (hcr a).2
      have hρ0_lt : (ρ.perm ⟨0, by omega⟩).val < 2 := by have := (ρ.perm ⟨0, by omega⟩).isLt; omega
      have hρ1_lt : (ρ.perm ⟨1, by omega⟩).val < 2 := by have := (ρ.perm ⟨1, by omega⟩).isLt; omega
      by_cases hx0 : x.val = 0
      · rw [dite_eq_left hx0, dite_eq_left (by omega : x.val < 2)]
        by_cases hy0 : y.val = 0
        · rw [dite_eq_left hy0, dite_eq_left (by omega : y.val < 2)]; simp [hx0, hy0]
        · by_cases hy1 : y.val = 1
          · rw [dite_eq_right hy0, dite_eq_left hy1, dite_eq_left (by omega : y.val < 2)]
            simpa [hx0, hy1] using hrel01
          · rw [dite_eq_right hy0, dite_eq_right hy1, dite_eq_right (by omega : ¬ y.val < 2)]
            exact ⟨fun _ ↦ by omega, fun _ ↦ h0_lt _⟩
      · by_cases hx1 : x.val = 1
        · rw [dite_eq_right hx0, dite_eq_left hx1, dite_eq_left (by omega : x.val < 2)]
          by_cases hy0 : y.val = 0
          · rw [dite_eq_left hy0, dite_eq_left (by omega : y.val < 2)]
            have hne_π : π i₁ ≠ π i₀ := fun h ↦ hi01.ne' (π.injective h)
            have hne_ρ : (ρ.perm ⟨1, by omega⟩).val ≠ (ρ.perm ⟨0, by omega⟩).val := fun h ↦ by
              have hinj := congrArg Fin.val (ρ.perm.injective (Fin.ext h))
              dsimp only at hinj; omega
            simp only [hx1, hy0]
            constructor
            · intro hlt10
              have hn01 : ¬ π i₀ < π i₁ := not_lt_of_gt hlt10
              have hnρ : ¬ (ρ.perm ⟨0, by omega⟩ < ρ.perm ⟨1, by omega⟩) := mt hrel01.mpr hn01
              rw [Fin.lt_def] at hnρ; omega
            · intro hρ10
              have hnρ : ¬ (ρ.perm ⟨0, by omega⟩ < ρ.perm ⟨1, by omega⟩) :=
                Fin.lt_def.not.mpr (by omega)
              have hn01 : ¬ π i₀ < π i₁ := mt hrel01.mp hnρ
              exact lt_of_le_of_ne (not_lt.mp hn01) hne_π
          · by_cases hy1 : y.val = 1
            · rw [dite_eq_right hy0, dite_eq_left hy1, dite_eq_left (by omega : y.val < 2)]
              simp [hx1, hy1]
            · rw [dite_eq_right hy0, dite_eq_right hy1, dite_eq_right (by omega : ¬ y.val < 2)]
              exact ⟨fun _ ↦ by omega, fun _ ↦ h1_lt _⟩
        · rw [dite_eq_right hx0, dite_eq_right hx1, dite_eq_right (by omega : ¬ x.val < 2)]
          by_cases hy0 : y.val = 0
          · rw [dite_eq_left hy0, dite_eq_left (by omega : y.val < 2)]
            exact ⟨fun h ↦ absurd h (not_lt_of_gt (h0_lt _)), fun h ↦ by omega⟩
          · by_cases hy1 : y.val = 1
            · rw [dite_eq_right hy0, dite_eq_left hy1, dite_eq_left (by omega : y.val < 2)]
              exact ⟨fun h ↦ absurd h (not_lt_of_gt (h1_lt _)), fun h ↦ by omega⟩
            · rw [dite_eq_right hy0, dite_eq_right hy1, dite_eq_right (by omega : ¬ y.val < 2),
                Nat.add_lt_add_iff_left]
              exact (isOrderIsomorphic_def _ _).mp hiso' _ _

/-- `π` has a `(1\underline{2} ⊕ τ)`-match at column `t` iff `(t, π t)` is `τ`-dominant and
`π i < π t` for some `i < t`. -/
theorem hasPmpMatch_prepend12At2_iff {n : ℕ} (π : Perm (Fin n)) (τ : PatternPerm) (t : Fin n) :
    HasPmpMatch π (MarkedPattern.prepend12At2 τ) t ↔
      ∃ i < t, π i < π t ∧ isDominantCell τ π t (π t) := by
  rw [MarkedPattern.prepend12At2_def,
    hasPmpMatch_directSum_two_iff π PatternPerm.perm12 τ PatternPerm.size_perm12 _
      (Nat.lt_succ_self 1) t]
  have h12 : PatternPerm.perm12.perm ⟨0, by decide⟩ < PatternPerm.perm12.perm ⟨1, by decide⟩ := by
    decide
  constructor
  · rintro ⟨i₀, i₁, hi01, hm, hrel, hdom⟩
    simp only [Nat.one_ne_zero, ↓reduceIte] at hm
    subst hm
    have hlt : π i₀ < π i₁ := hrel.mpr h12
    rw [max_eq_right hlt.le] at hdom
    exact ⟨i₀, hi01, hlt, hdom⟩
  · rintro ⟨i, hit, hlt, hdom⟩
    refine ⟨i, t, hit, by simp, ⟨fun _ ↦ h12, fun _ ↦ hlt⟩, ?_⟩
    rwa [max_eq_right hlt.le]

/-- `π` has a `(\underline{2}1 ⊕ τ)`-match at column `t` iff there exists `j > t` with `π j < π t`
such that the top-right cell `(j, π t)` is `τ`-dominant. -/
theorem hasPmpMatch_prepend21At1_iff {n : ℕ} (π : Perm (Fin n)) (τ : PatternPerm) (t : Fin n) :
    HasPmpMatch π (MarkedPattern.prepend21At1 τ) t ↔
      ∃ j > t, π j < π t ∧ isDominantCell τ π j (π t) := by
  rw [MarkedPattern.prepend21At1_def,
    hasPmpMatch_directSum_two_iff π PatternPerm.perm21 τ PatternPerm.size_perm21 _
      (Nat.zero_lt_succ 1) t]
  have h21 : ¬ (PatternPerm.perm21.perm ⟨0, by decide⟩ <
      PatternPerm.perm21.perm ⟨1, by decide⟩) := by decide
  constructor
  · rintro ⟨i₀, i₁, hi01, hm, hrel, hdom⟩
    simp only [↓reduceIte] at hm
    subst hm
    have hnlt : ¬ π i₀ < π i₁ := mt hrel.mp h21
    have hgt : π i₁ < π i₀ := lt_of_le_of_ne (not_lt.mp hnlt) fun h ↦ hi01.ne' (π.injective h)
    rw [max_eq_left hgt.le] at hdom
    exact ⟨i₁, hi01, hgt, hdom⟩
  · rintro ⟨j, htj, hgt, hdom⟩
    refine ⟨t, j, htj, by simp, ⟨fun h ↦ absurd h (not_lt_of_gt hgt), fun h ↦ absurd h h21⟩, ?_⟩
    rwa [max_eq_left hgt.le]

/-- Multi-pattern match characterization for `T.image MarkedPattern.prepend12At2`. -/
theorem hasMultiPmpMatch_image_prepend12At2_iff {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n))
    (t : Fin n) :
    HasMultiPmpMatch π (T.image MarkedPattern.prepend12At2) t ↔
      ∃ i < t, π i < π t ∧ isMultiDominantCell T π t (π t) := by
  rw [hasMultiPmpMatch_iff, isMultiDominantCell_iff_exists_isDominantCell]
  simp only [Finset.mem_image, exists_exists_and_eq_and, hasPmpMatch_prepend12At2_iff]
  exact ⟨fun ⟨τ, hτ, i, hit, hlt, hdom⟩ ↦ ⟨i, hit, hlt, τ, hτ, hdom⟩,
    fun ⟨i, hit, hlt, τ, hτ, hdom⟩ ↦ ⟨τ, hτ, i, hit, hlt, hdom⟩⟩

/-- Multi-pattern match characterization for `T.image MarkedPattern.prepend21At1`. -/
theorem hasMultiPmpMatch_image_prepend21At1_iff {n : ℕ} (T : Finset PatternPerm) (π : Perm (Fin n))
    (t : Fin n) :
    HasMultiPmpMatch π (T.image MarkedPattern.prepend21At1) t ↔
      ∃ j > t, π j < π t ∧ isMultiDominantCell T π j (π t) := by
  rw [hasMultiPmpMatch_iff]
  simp_rw [isMultiDominantCell_iff_exists_isDominantCell]
  simp only [Finset.mem_image, exists_exists_and_eq_and, hasPmpMatch_prepend21At1_iff]
  exact ⟨fun ⟨τ, hτ, j, htj, hgt, hdom⟩ ↦ ⟨j, htj, hgt, τ, hτ, hdom⟩,
    fun ⟨j, htj, hgt, τ, hτ, hdom⟩ ↦ ⟨τ, hτ, j, htj, hgt, hdom⟩⟩

/-- `fiberEquivFerrersFilling` intertwines `multiPmpCount` of `T.image MarkedPattern.prepend12At2`
with `FerrersFilling.boardPmpCount12At2`. -/
theorem multiPmpCount_prepend12At2_eq_boardPmpCount12At2 {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (π : {π : Perm (Fin n) // nonDominantCrosses T π = Q}) :
    multiPmpCount π.1 (T.image MarkedPattern.prepend12At2) =
      (fiberEquivFerrersFilling T Q hQ π).boardPmpCount12At2 := by
  let f := fiberEquivFerrersFilling T Q hQ π
  rw [multiPmpCount_def, FerrersFilling.boardPmpCount12At2_def]
  symm
  refine Finset.card_bij (fun c _ ↦ (activeColIso Q c).1) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ (activeColIso Q).injective (Subtype.ext h)) (fun t ht ↦ ?_)
  · rw [Finset.mem_filter] at hc
    rw [mem_multiPmpMatchSet_iff, hasMultiPmpMatch_image_prepend12At2_iff]
    rcases (FerrersFilling.hasBoardMatch12At2_iff f c).mp hc.2 with ⟨c', hc'c, hval⟩
    refine ⟨(activeColIso Q c').1, (activeColIso Q).strictMono hc'c, ?_,
      (mem_activeCols_iff_of_eq π.2 _).mp (activeColIso Q c).2⟩
    rw [← activeRowIso_fiberEquivFerrersFilling_apply hQ π c',
        ← activeRowIso_fiberEquivFerrersFilling_apply hQ π c]
    exact (activeRowIso hQ).strictMono hval
  · rw [mem_multiPmpMatchSet_iff, hasMultiPmpMatch_image_prepend12At2_iff] at ht
    rcases ht with ⟨i, hit, hlt, hdom_t⟩
    have ht_act : t ∈ activeCols Q := (mem_activeCols_iff_of_eq π.2 t).mpr hdom_t
    have hi_dom : isMultiDominantCell T π.1 i (π.1 i) :=
      isFerrersBoard_isMultiDominantCell T π.1 hit.le hlt.le hdom_t
    have hi_act : i ∈ activeCols Q := (mem_activeCols_iff_of_eq π.2 i).mpr hi_dom
    let c := (activeColIso Q).symm ⟨t, ht_act⟩
    let c' := (activeColIso Q).symm ⟨i, hi_act⟩
    have htc : (activeColIso Q c).1 = t := by simp [c]
    have hic' : (activeColIso Q c').1 = i := by simp [c']
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htc⟩
    rw [FerrersFilling.hasBoardMatch12At2_iff]
    refine ⟨c', (activeColIso Q).lt_iff_lt.mp (by rw [Subtype.mk_lt_mk, hic', htc]; exact hit), ?_⟩
    refine (activeRowIso hQ).lt_iff_lt.mp ?_
    rw [Subtype.mk_lt_mk, activeRowIso_fiberEquivFerrersFilling_apply hQ π c',
      activeRowIso_fiberEquivFerrersFilling_apply hQ π c, hic', htc]
    exact hlt

/-- `fiberEquivFerrersFilling` intertwines `multiPmpCount` of `T.image MarkedPattern.prepend21At1`
with `FerrersFilling.boardPmpCount21At1`. -/
theorem multiPmpCount_prepend21At1_eq_boardPmpCount21At1 {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q)
    (π : {π : Perm (Fin n) // nonDominantCrosses T π = Q}) :
    multiPmpCount π.1 (T.image MarkedPattern.prepend21At1) =
      (fiberEquivFerrersFilling T Q hQ π).boardPmpCount21At1 := by
  let f := fiberEquivFerrersFilling T Q hQ π
  rw [multiPmpCount_def, FerrersFilling.boardPmpCount21At1_def]
  symm
  refine Finset.card_bij (fun c _ ↦ (activeColIso Q c).1) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ (activeColIso Q).injective (Subtype.ext h)) (fun t ht ↦ ?_)
  · rw [Finset.mem_filter] at hc
    rw [mem_multiPmpMatchSet_iff, hasMultiPmpMatch_image_prepend21At1_iff]
    rcases (FerrersFilling.hasBoardMatch21At1_iff f c).mp hc.2 with ⟨c', hcc', hval, hlen⟩
    refine ⟨(activeColIso Q c').1, (activeColIso Q).strictMono hcc', ?_, ?_⟩
    · rw [← activeRowIso_fiberEquivFerrersFilling_apply hQ π c',
          ← activeRowIso_fiberEquivFerrersFilling_apply hQ π c]
      exact (activeRowIso hQ).strictMono hval
    · rw [← activeRowIso_fiberEquivFerrersFilling_apply hQ π c,
        isMultiDominantCell_iff_isDominantOfSet, π.2]
      exact (val_lt_rowLen_boardShapeOfFiber_iff hQ c' (f.perm c)).mp hlen
  · rw [mem_multiPmpMatchSet_iff, hasMultiPmpMatch_image_prepend21At1_iff] at ht
    rcases ht with ⟨j, htj, hgt, hdom_jt⟩
    have ht_dom : isMultiDominantCell T π.1 t (π.1 t) :=
      isFerrersBoard_isMultiDominantCell T π.1 htj.le le_rfl hdom_jt
    have hj_dom : isMultiDominantCell T π.1 j (π.1 j) :=
      isFerrersBoard_isMultiDominantCell T π.1 le_rfl hgt.le hdom_jt
    have ht_act : t ∈ activeCols Q := (mem_activeCols_iff_of_eq π.2 t).mpr ht_dom
    have hj_act : j ∈ activeCols Q := (mem_activeCols_iff_of_eq π.2 j).mpr hj_dom
    let c := (activeColIso Q).symm ⟨t, ht_act⟩
    let c' := (activeColIso Q).symm ⟨j, hj_act⟩
    have htc : (activeColIso Q c).1 = t := by simp [c]
    have hjc' : (activeColIso Q c').1 = j := by simp [c']
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htc⟩
    rw [FerrersFilling.hasBoardMatch21At1_iff]
    refine ⟨c', (activeColIso Q).lt_iff_lt.mp (by rw [Subtype.mk_lt_mk, htc, hjc']; exact htj),
      ?_, ?_⟩
    · refine (activeRowIso hQ).lt_iff_lt.mp ?_
      rw [Subtype.mk_lt_mk, activeRowIso_fiberEquivFerrersFilling_apply hQ π c',
        activeRowIso_fiberEquivFerrersFilling_apply hQ π c, hjc', htc]
      exact hgt
    · rw [val_lt_rowLen_boardShapeOfFiber_iff hQ,
        activeRowIso_fiberEquivFerrersFilling_apply hQ π c, hjc', htc,
        isDominantOfSet_iff_of_eq π.2]
      exact hdom_jt

/-- Singleton specialization intertwining `pmpCount (prepend12At2 τ)` with
`FerrersFilling.boardPmpCount12At2`. -/
theorem pmpCount_prepend12At2_eq_boardPmpCount12At2 {n : ℕ} (τ : PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses {τ} π = Q)
    (π : {π : Perm (Fin n) // nonDominantCrosses {τ} π = Q}) :
    pmpCount π.1 (MarkedPattern.prepend12At2 τ) =
      (fiberEquivFerrersFilling {τ} Q hQ π).boardPmpCount12At2 := by
  simpa using multiPmpCount_prepend12At2_eq_boardPmpCount12At2 {τ} Q hQ π

/-- Singleton specialization intertwining `pmpCount (prepend21At1 τ)` with
`FerrersFilling.boardPmpCount21At1`. -/
theorem pmpCount_prepend21At1_eq_boardPmpCount21At1 {n : ℕ} (τ : PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses {τ} π = Q)
    (π : {π : Perm (Fin n) // nonDominantCrosses {τ} π = Q}) :
    pmpCount π.1 (MarkedPattern.prepend21At1 τ) =
      (fiberEquivFerrersFilling {τ} Q hQ π).boardPmpCount21At1 := by
  simpa using multiPmpCount_prepend21At1_eq_boardPmpCount21At1 {τ} Q hQ π

/-- Multi-pattern fiber generating polynomial identity for `T.image MarkedPattern.prepend12At2`. -/
theorem sum_fiber_multiPmpCount_prepend12At2 {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q),
        (Polynomial.X : Polynomial ℕ) ^ multiPmpCount π (T.image MarkedPattern.prepend12At2) =
      ∑ f : FerrersFilling (boardShapeOfFiber T Q hQ),
        (Polynomial.X : Polynomial ℕ) ^ f.boardPmpCount12At2 := by
  rw [← Finset.sum_coe_sort
    (Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q))]
  let eSub :
      {π // π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q)} ≃
        {π : Perm (Fin n) // nonDominantCrosses T π = Q} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  exact Fintype.sum_equiv (eSub.trans (fiberEquivFerrersFilling T Q hQ)) _ _ fun π ↦ by
    change (Polynomial.X : Polynomial ℕ) ^ multiPmpCount (eSub π).1 _ = _
    rw [multiPmpCount_prepend12At2_eq_boardPmpCount12At2]; rfl

/-- Multi-pattern fiber generating polynomial identity for `T.image MarkedPattern.prepend21At1`. -/
theorem sum_fiber_multiPmpCount_prepend21At1 {n : ℕ} (T : Finset PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses T π = Q) :
    ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q),
        (Polynomial.X : Polynomial ℕ) ^ multiPmpCount π (T.image MarkedPattern.prepend21At1) =
      ∑ f : FerrersFilling (boardShapeOfFiber T Q hQ),
        (Polynomial.X : Polynomial ℕ) ^ f.boardPmpCount21At1 := by
  rw [← Finset.sum_coe_sort
    (Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q))]
  let eSub :
      {π // π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses T π = Q)} ≃
        {π : Perm (Fin n) // nonDominantCrosses T π = Q} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  exact Fintype.sum_equiv (eSub.trans (fiberEquivFerrersFilling T Q hQ)) _ _ fun π ↦ by
    change (Polynomial.X : Polynomial ℕ) ^ multiPmpCount (eSub π).1 _ = _
    rw [multiPmpCount_prepend21At1_eq_boardPmpCount21At1]; rfl

/-- Fiber generating polynomial identity on any nonempty fiber `S_n^Q` equating
`pmp_{1\underline{2} ⊕ τ}` with `pmp_{1\underline{2}}` over `S_{λ(Q)}`. -/
theorem sum_fiber_pmpCount_prepend12At2 {n : ℕ} (τ : PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses {τ} π = Q) :
    ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses {τ} π = Q),
        (Polynomial.X : Polynomial ℕ) ^ pmpCount π (MarkedPattern.prepend12At2 τ) =
      ∑ f : FerrersFilling (boardShapeOfFiber {τ} Q hQ),
        (Polynomial.X : Polynomial ℕ) ^ f.boardPmpCount12At2 := by
  simpa using sum_fiber_multiPmpCount_prepend12At2 {τ} Q hQ

/-- Fiber generating polynomial identity on any nonempty fiber `S_n^Q` equating
`pmp_{\underline{2}1 ⊕ τ}` with `pmp_{\underline{2}1}` over `S_{λ(Q)}`. -/
theorem sum_fiber_pmpCount_prepend21At1 {n : ℕ} (τ : PatternPerm)
    (Q : Finset (Fin n × Fin n)) (hQ : ∃ π : Perm (Fin n), nonDominantCrosses {τ} π = Q) :
    ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin n) ↦ nonDominantCrosses {τ} π = Q),
        (Polynomial.X : Polynomial ℕ) ^ pmpCount π (MarkedPattern.prepend21At1 τ) =
      ∑ f : FerrersFilling (boardShapeOfFiber {τ} Q hQ),
        (Polynomial.X : Polynomial ℕ) ^ f.boardPmpCount21At1 := by
  simpa using sum_fiber_multiPmpCount_prepend21At1 {τ} Q hQ

end FiberIntertwining


/-! ### 3. Arbitrary-Length and Multi-Pattern `pmp`-Wilf Equivalences -/

namespace MarkedPattern

section ArbitraryLengthEquivalences

/-- For every finite set `T` of patterns, `{1\underline{2} ⊕ τ | τ ∈ T}` and
`{\underline{2}1 ⊕ τ | τ ∈ T}` are multi-pattern `pmp`-Wilf equivalent. -/
theorem isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1 (T : Finset PatternPerm) :
    IsMultiPmpWilfEquivalent (T.image prepend12At2) (T.image prepend21At1) := by
  rw [isMultiPmpWilfEquivalent_def]
  intro n
  rw [multiPmpGenPoly_def, multiPmpGenPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := nonDominantCrosses T)
    (t := Finset.univ.image (nonDominantCrosses T))
    (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := nonDominantCrosses T)
    (t := Finset.univ.image (nonDominantCrosses T))
    (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  refine Finset.sum_congr rfl fun Q hQ_mem ↦ ?_
  have hQ : ∃ π : Equiv.Perm (Fin n), nonDominantCrosses T π = Q := by
    rcases Finset.mem_image.mp hQ_mem with ⟨π, _, hπ⟩
    exact ⟨π, hπ⟩
  rw [sum_fiber_multiPmpCount_prepend12At2 T Q hQ,
      sum_fiber_multiPmpCount_prepend21At1 T Q hQ,
      FerrersFilling.sum_boardPmpCount12At2_eq_sum_boardPmpCount21At1]

/-- For every pattern `τ`, `1\underline{2} ⊕ τ` and `\underline{2}1 ⊕ τ` are `pmp`-Wilf equivalent.
-/
theorem isPmpWilfEquivalent_prepend12At2_prepend21At1 (τ : PatternPerm) :
    (prepend12At2 τ).IsPmpWilfEquivalent (prepend21At1 τ) := by
  rw [← isMultiPmpWilfEquivalent_singleton_iff]
  simpa using isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1 {τ}

/-- For every pattern `τ`, `1\underline{2} ⊕ τ` and `2\underline{1} ⊕ τ` are `pmp`-Wilf equivalent.
-/
theorem isPmpWilfEquivalent_prepend12At2_prepend21At2 (τ : PatternPerm) :
    (prepend12At2 τ).IsPmpWilfEquivalent (prepend21At2 τ) := by
  have h1 : (prepend12At2 τ).IsPmpWilfEquivalent (prepend12At2 τ.inv) := by
    rw [← inv_prepend12At2]; exact isPmpWilfEquivalent_inv (prepend12At2 τ)
  have h2 : (prepend12At2 τ.inv).IsPmpWilfEquivalent (prepend21At1 τ.inv) :=
    isPmpWilfEquivalent_prepend12At2_prepend21At1 τ.inv
  have h3 : (prepend21At1 τ.inv).IsPmpWilfEquivalent (prepend21At2 τ) := by
    rw [← inv_prepend21At2]; exact (isPmpWilfEquivalent_inv (prepend21At2 τ)).symm
  exact h1.trans (h2.trans h3)

/-- For every pattern `τ`, `\underline{2}1 ⊕ τ` and `2\underline{1} ⊕ τ` are `pmp`-Wilf equivalent.
-/
theorem isPmpWilfEquivalent_prepend21At1_prepend21At2 (τ : PatternPerm) :
    (prepend21At1 τ).IsPmpWilfEquivalent (prepend21At2 τ) :=
  (isPmpWilfEquivalent_prepend12At2_prepend21At1 τ).symm.trans
    (isPmpWilfEquivalent_prepend12At2_prepend21At2 τ)

private lemma prepend12At2_perm1 : prepend12At2 PatternPerm.perm1 = pmp123At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At1_perm1 : prepend21At1 PatternPerm.perm1 = pmp213At1 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At2_perm1 : prepend21At2 PatternPerm.perm1 = pmp213At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend12At2_perm12 : prepend12At2 PatternPerm.perm12 = pmp1234At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At1_perm12 : prepend21At1 PatternPerm.perm12 = pmp2134At1 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At2_perm12 : prepend21At2 PatternPerm.perm12 = pmp2134At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend12At2_perm21 : prepend12At2 PatternPerm.perm21 = pmp1243At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At1_perm21 : prepend21At1 PatternPerm.perm21 = pmp2143At1 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

private lemma prepend21At2_perm21 : prepend21At2 PatternPerm.perm21 = pmp2143At2 :=
  eq_of_size_eq rfl (fun i ↦ by fin_cases i <;> decide) rfl

/-- `1\underline{2}3` and `\underline{2}13` are `pmp`-Wilf equivalent (`τ = 1` specialization). -/
theorem isPmpWilfEquivalent_pmp123At2_pmp213At1 : pmp123At2.IsPmpWilfEquivalent pmp213At1 := by
  rw [← prepend12At2_perm1, ← prepend21At1_perm1]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At1 PatternPerm.perm1

/-- `1\underline{2}3` and `2\underline{1}3` are `pmp`-Wilf equivalent (`τ = 1` specialization). -/
theorem isPmpWilfEquivalent_pmp123At2_pmp213At2 : pmp123At2.IsPmpWilfEquivalent pmp213At2 := by
  rw [← prepend12At2_perm1, ← prepend21At2_perm1]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At2 PatternPerm.perm1

/-- `\underline{2}13` and `2\underline{1}3` are `pmp`-Wilf equivalent (`τ = 1` specialization). -/
theorem isPmpWilfEquivalent_pmp213At1_pmp213At2 : pmp213At1.IsPmpWilfEquivalent pmp213At2 := by
  rw [← prepend21At1_perm1, ← prepend21At2_perm1]
  exact isPmpWilfEquivalent_prepend21At1_prepend21At2 PatternPerm.perm1

/-- `1\underline{2}34` and `\underline{2}134` are `pmp`-Wilf equivalent (`τ = 12` specialization).
-/
theorem isPmpWilfEquivalent_pmp1234At2_pmp2134At1 : pmp1234At2.IsPmpWilfEquivalent pmp2134At1 := by
  rw [← prepend12At2_perm12, ← prepend21At1_perm12]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At1 PatternPerm.perm12

/-- `1\underline{2}34` and `2\underline{1}34` are `pmp`-Wilf equivalent (`τ = 12` specialization).
-/
theorem isPmpWilfEquivalent_pmp1234At2_pmp2134At2 : pmp1234At2.IsPmpWilfEquivalent pmp2134At2 := by
  rw [← prepend12At2_perm12, ← prepend21At2_perm12]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At2 PatternPerm.perm12

/-- `\underline{2}134` and `2\underline{1}34` are `pmp`-Wilf equivalent (`τ = 12` specialization).
-/
theorem isPmpWilfEquivalent_pmp2134At1_pmp2134At2 : pmp2134At1.IsPmpWilfEquivalent pmp2134At2 := by
  rw [← prepend21At1_perm12, ← prepend21At2_perm12]
  exact isPmpWilfEquivalent_prepend21At1_prepend21At2 PatternPerm.perm12

/-- `1\underline{2}43` and `\underline{2}143` are `pmp`-Wilf equivalent (`τ = 21` specialization).
-/
theorem isPmpWilfEquivalent_pmp1243At2_pmp2143At1 : pmp1243At2.IsPmpWilfEquivalent pmp2143At1 := by
  rw [← prepend12At2_perm21, ← prepend21At1_perm21]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At1 PatternPerm.perm21

/-- `1\underline{2}43` and `2\underline{1}43` are `pmp`-Wilf equivalent (`τ = 21` specialization).
-/
theorem isPmpWilfEquivalent_pmp1243At2_pmp2143At2 : pmp1243At2.IsPmpWilfEquivalent pmp2143At2 := by
  rw [← prepend12At2_perm21, ← prepend21At2_perm21]
  exact isPmpWilfEquivalent_prepend12At2_prepend21At2 PatternPerm.perm21

/-- `\underline{2}143` and `2\underline{1}43` are `pmp`-Wilf equivalent (`τ = 21` specialization).
-/
theorem isPmpWilfEquivalent_pmp2143At1_pmp2143At2 : pmp2143At1.IsPmpWilfEquivalent pmp2143At2 := by
  rw [← prepend21At1_perm21, ← prepend21At2_perm21]
  exact isPmpWilfEquivalent_prepend21At1_prepend21At2 PatternPerm.perm21

end ArbitraryLengthEquivalences

section RearrangementFormulations

private lemma mem_bounds_of_perm_Ico {k : ℕ} {p : Fin (k - 2) → ℕ}
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) {x : ℕ} (hx : x ∈ List.ofFn p) :
    3 ≤ x ∧ x ≤ k := by
  have hx' := List.Ico.mem.mp (hp.mem_iff.mp hx)
  omega

/-- Prepending two distinct entries `{a, b} = {1, 2}` to a rearrangement of `{3, ..., k}` preserves
`List.Nodup`. -/
theorem nodup_cons_12_of_perm_Ico {k : ℕ} {a b : ℕ} (hab : a ≠ b) (ha : a ≤ 2) (hb : b ≤ 2)
    {p : Fin (k - 2) → ℕ} (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    (a :: b :: List.ofFn p).Nodup := by
  have hnd : (List.ofFn p).Nodup := hp.nodup_iff.mpr (List.Ico.nodup 3 (k + 1))
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
  · rw [List.mem_cons, not_or]
    exact ⟨hab, fun hm ↦ by have := (mem_bounds_of_perm_Ico hp hm).1; omega⟩
  · exact fun hm ↦ by have := (mem_bounds_of_perm_Ico hp hm).1; omega

/-- Prepending `{a, b} = {1, 2}` to a rearrangement of `{3, ..., k}` (`3 ≤ k`) produces entries in
`{1, ..., k}`. -/
theorem bounds_cons_12_of_perm_Ico {k : ℕ} (hk : 3 ≤ k) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    {p : Fin (k - 2) → ℕ} (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    ∀ x ∈ (a :: b :: List.ofFn p), 1 ≤ x ∧ x ≤ (a :: b :: List.ofFn p).length := by
  intro x hx
  have hlen : (a :: b :: List.ofFn p).length = k := by simp; omega
  rw [hlen]
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | hm
  · exact ⟨ha1, by omega⟩
  · exact ⟨hb1, by omega⟩
  · have hbnd := mem_bounds_of_perm_Ico hp hm
    exact ⟨by omega, hbnd.2⟩

/-- Given `3 ≤ k` and a rearrangement `p : Fin (k - 2) → ℕ` of `{3, ..., k}`, the positional marked
pattern `1 \underline{2} p_1 ... p_{k-2} ∈ S_k^*`. -/
def rearrangementPmp12At2 {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) : MarkedPattern :=
  ofList (1 :: 2 :: List.ofFn p) 1 (List.cons_ne_nil _ _)
    (nodup_cons_12_of_perm_Ico (by decide) (by decide) (by decide) hp)
    (bounds_cons_12_of_perm_Ico hk (by decide) (by decide) (by decide) (by decide) hp)
    (by simp)

/-- Given `3 ≤ k` and a rearrangement `p : Fin (k - 2) → ℕ` of `{3, ..., k}`, the positional marked
pattern `\underline{2} 1 p_1 ... p_{k-2} ∈ S_k^*`. -/
def rearrangementPmp21At1 {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) : MarkedPattern :=
  ofList (2 :: 1 :: List.ofFn p) 0 (List.cons_ne_nil _ _)
    (nodup_cons_12_of_perm_Ico (by decide) (by decide) (by decide) hp)
    (bounds_cons_12_of_perm_Ico hk (by decide) (by decide) (by decide) (by decide) hp)
    (by simp)

/-- Given `3 ≤ k` and a rearrangement `p : Fin (k - 2) → ℕ` of `{3, ..., k}`, the positional marked
pattern `2 \underline{1} p_1 ... p_{k-2} ∈ S_k^*`. -/
def rearrangementPmp21At2 {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) : MarkedPattern :=
  ofList (2 :: 1 :: List.ofFn p) 1 (List.cons_ne_nil _ _)
    (nodup_cons_12_of_perm_Ico (by decide) (by decide) (by decide) hp)
    (bounds_cons_12_of_perm_Ico hk (by decide) (by decide) (by decide) (by decide) hp)
    (by simp)

/-- Standardized tail permutation `red(p_1 ... p_{k-2}) ∈ S_{k-2}` of a rearrangement `p` of
`{3, ..., k}` (`3 ≤ k`). -/
def rearrangementTailPerm {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) : PatternPerm :=
  PatternPerm.ofList ((List.ofFn p).map (· - 2))
    (by intro h; have hlen := congrArg List.length h; simp at hlen; omega)
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hbnd := mem_bounds_of_perm_Ico hp hy
      simp; omega)
    ((hp.nodup_iff.mpr (List.Ico.nodup 3 (k + 1))).map_on fun x hx y hy hxy ↦ by
      have hx' := mem_bounds_of_perm_Ico hp hx
      have hy' := mem_bounds_of_perm_Ico hp hy
      omega)

private lemma pattern_ofList_cons_two_eq {k : ℕ} (hk : 3 ≤ k) (a b : ℕ)
    (hab : a ≠ b) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (ρ : PatternPerm) (hρ : ρ.size = 2)
    (hρ0 : (ρ.perm ⟨0, by omega⟩).val = a - 1) (hρ1 : (ρ.perm ⟨1, by omega⟩).val = b - 1)
    (p : Fin (k - 2) → ℕ) (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    PatternPerm.ofList (a :: b :: List.ofFn p) (List.cons_ne_nil _ _)
        (bounds_cons_12_of_perm_Ico hk ha1 ha2 hb1 hb2 hp)
        (nodup_cons_12_of_perm_Ico hab ha2 hb2 hp) =
      ρ.directSum (rearrangementTailPerm hk p hp) := by
  have hsz : (PatternPerm.ofList (a :: b :: List.ofFn p) (List.cons_ne_nil _ _)
      (bounds_cons_12_of_perm_Ico hk ha1 ha2 hb1 hb2 hp)
      (nodup_cons_12_of_perm_Ico hab ha2 hb2 hp)).size =
      (ρ.directSum (rearrangementTailPerm hk p hp)).size := by
    simp [rearrangementTailPerm, hρ]; omega
  refine PatternPerm.eq_of_size_eq hsz fun i ↦ ?_
  let i' : Fin (a :: b :: List.ofFn p).length := i
  change ((PatternPerm.ofList (a :: b :: List.ofFn p) _ _ _).perm i').val =
    ((ρ.directSum (rearrangementTailPerm hk p hp)).perm (i.cast hsz)).val
  rw [PatternPerm.val_perm_ofList, PatternPerm.val_perm_directSum]
  rcases i with ⟨_ | _ | j, hj⟩
  · have hlt : ((⟨0, hj⟩ : Fin _).cast hsz).val < ρ.size := by change 0 < ρ.size; omega
    rw [dite_eq_left hlt]; exact hρ0.symm
  · have hlt : ((⟨1, hj⟩ : Fin _).cast hsz).val < ρ.size := by change 1 < ρ.size; omega
    rw [dite_eq_left hlt]; exact hρ1.symm
  · have hn2 : ¬ ((⟨j + 2, hj⟩ : Fin _).cast hsz).val < ρ.size := by
      change ¬ (j + 2 < ρ.size); omega
    rw [dite_eq_right hn2]
    have hj' : j + 2 < (a :: b :: List.ofFn p).length := hj
    simp only [List.length_cons, List.length_ofFn] at hj'
    have hj_lt : j < k - 2 := by omega
    have hidx : ∀ hlt',
        (⟨((⟨j + 2, hj⟩ : Fin _).cast hsz).val - ρ.size, hlt'⟩ :
          Fin (rearrangementTailPerm hk p hp).size) =
        ⟨j, by simp [rearrangementTailPerm, hj_lt]⟩ :=
      fun _ ↦ Fin.ext (by change (j + 2) - ρ.size = j; omega)
    rw [hidx]
    have htail : ((rearrangementTailPerm hk p hp).perm
          ⟨j, by simp [rearrangementTailPerm, hj_lt]⟩).val =
        ((List.ofFn p).map (· - 2))[j]'(by simp [hj_lt]) - 1 :=
      PatternPerm.val_perm_ofList _ _ _ _ ⟨j, by simp [hj_lt]⟩
    rw [htail]
    have hpj := mem_bounds_of_perm_Ico hp (List.mem_ofFn.mpr ⟨⟨j, hj_lt⟩, rfl⟩)
    dsimp only [i']
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
    omega

private lemma rearrangementPmp12At2_eq {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    rearrangementPmp12At2 hk p hp = prepend12At2 (rearrangementTailPerm hk p hp) := by
  have hpat := pattern_ofList_cons_two_eq hk 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) PatternPerm.perm12 PatternPerm.size_perm12 rfl rfl p hp
  exact eq_of_size_eq (by rw [size_def, size_def]; exact congrArg PatternPerm.size hpat)
    (PatternPerm.ext_iff.mp hpat).2 rfl

private lemma rearrangementPmp21At1_eq {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    rearrangementPmp21At1 hk p hp = prepend21At1 (rearrangementTailPerm hk p hp) := by
  have hpat := pattern_ofList_cons_two_eq hk 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) PatternPerm.perm21 PatternPerm.size_perm21 rfl rfl p hp
  exact eq_of_size_eq (by rw [size_def, size_def]; exact congrArg PatternPerm.size hpat)
    (PatternPerm.ext_iff.mp hpat).2 rfl

private lemma rearrangementPmp21At2_eq {k : ℕ} (hk : 3 ≤ k) (p : Fin (k - 2) → ℕ)
    (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    rearrangementPmp21At2 hk p hp = prepend21At2 (rearrangementTailPerm hk p hp) := by
  have hpat := pattern_ofList_cons_two_eq hk 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) PatternPerm.perm21 PatternPerm.size_perm21 rfl rfl p hp
  exact eq_of_size_eq (by rw [size_def, size_def]; exact congrArg PatternPerm.size hpat)
    (PatternPerm.ext_iff.mp hpat).2 rfl

/-- For any `k ≥ 3` and any rearrangement `p_1, ..., p_{k-2}` of `{3, ..., k}`, the three
positional marked patterns `1 \underline{2} p_1 ... p_{k-2}`, `\underline{2} 1 p_1 ... p_{k-2}`,
and `2 \underline{1} p_1 ... p_{k-2}` are pairwise `pmp`-Wilf equivalent. -/
theorem isPmpWilfEquivalent_rearrangement_of_three_le {k : ℕ} (hk : 3 ≤ k)
    (p : Fin (k - 2) → ℕ) (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    (rearrangementPmp12At2 hk p hp).IsPmpWilfEquivalent (rearrangementPmp21At1 hk p hp) ∧
      (rearrangementPmp12At2 hk p hp).IsPmpWilfEquivalent (rearrangementPmp21At2 hk p hp) ∧
      (rearrangementPmp21At1 hk p hp).IsPmpWilfEquivalent (rearrangementPmp21At2 hk p hp) := by
  rw [rearrangementPmp12At2_eq, rearrangementPmp21At1_eq, rearrangementPmp21At2_eq]
  exact ⟨isPmpWilfEquivalent_prepend12At2_prepend21At1 _,
    isPmpWilfEquivalent_prepend12At2_prepend21At2 _,
    isPmpWilfEquivalent_prepend21At1_prepend21At2 _⟩

/-- For any `k ≥ 4` and any rearrangement `p_1, ..., p_{k-2}` of `{3, ..., k}`, the three
positional marked patterns `1 \underline{2} p_1 ... p_{k-2}`, `\underline{2} 1 p_1 ... p_{k-2}`,
and `2 \underline{1} p_1 ... p_{k-2}` are pairwise `pmp`-Wilf equivalent. -/
theorem isPmpWilfEquivalent_rearrangement {k : ℕ} (hk : 4 ≤ k)
    (p : Fin (k - 2) → ℕ) (hp : (List.ofFn p).Perm (List.Ico 3 (k + 1))) :
    (rearrangementPmp12At2 (by omega) p hp).IsPmpWilfEquivalent
        (rearrangementPmp21At1 (by omega) p hp) ∧
      (rearrangementPmp12At2 (by omega) p hp).IsPmpWilfEquivalent
        (rearrangementPmp21At2 (by omega) p hp) ∧
      (rearrangementPmp21At1 (by omega) p hp).IsPmpWilfEquivalent
        (rearrangementPmp21At2 (by omega) p hp) :=
  isPmpWilfEquivalent_rearrangement_of_three_le (by omega) p hp

/-- Given `k ≥ 3` and any finite family `p_1, ..., p_l` of rearrangements of `{3, ..., k}`, the
pattern collections `Γ₁ = {1 \underline{2} p_i | 1 ≤ i ≤ l}` and
`Γ₂ = {\underline{2} 1 p_i | 1 ≤ i ≤ l}` in `S_k^*` are multi-pattern `pmp`-Wilf equivalent. -/
theorem isMultiPmpWilfEquivalent_rearrangement_family {k l : ℕ} (hk : 3 ≤ k)
    (p : Fin l → Fin (k - 2) → ℕ)
    (hp : ∀ i : Fin l, (List.ofFn (p i)).Perm (List.Ico 3 (k + 1))) :
    IsMultiPmpWilfEquivalent
      (Finset.univ.image (fun i : Fin l ↦ rearrangementPmp12At2 hk (p i) (hp i)))
      (Finset.univ.image (fun i : Fin l ↦ rearrangementPmp21At1 hk (p i) (hp i))) := by
  let T : Finset PatternPerm :=
    Finset.univ.image (fun i : Fin l ↦ rearrangementTailPerm hk (p i) (hp i))
  have h1 : Finset.univ.image (fun i : Fin l ↦ rearrangementPmp12At2 hk (p i) (hp i)) =
      T.image prepend12At2 := by
    simp only [T, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ rearrangementPmp12At2_eq hk (p i) (hp i)
  have h2 : Finset.univ.image (fun i : Fin l ↦ rearrangementPmp21At1 hk (p i) (hp i)) =
      T.image prepend21At1 := by
    simp only [T, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ rearrangementPmp21At1_eq hk (p i) (hp i)
  rw [h1, h2]
  exact isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1 T

end RearrangementFormulations

/-! ### 4. Quadrant Marked Mesh Pattern Refinement via Multi-Pattern Matching -/

section MarkedMeshRefinement

/-- The finite set `Γ(a, b, c, d) ⊆ S_{a+b+c+d+1}^*` of positional marked patterns having exactly
`a`, `b`, `c`, `d` entries in quadrants I, II, III, IV relative to the marked entry. -/
def mmpPatternSet (a b c d : ℕ) : Finset MarkedPattern :=
  (ofSize (a + b + c + d + 1)).filter fun τ ↦
    τ.mark.val = b + c ∧
    (τ.pattern.perm τ.mark).val = c + d ∧
    (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
      j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = b ∧
    (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
      j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = c ∧
    (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
      τ.mark < j ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = a ∧
    (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
      τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = d

theorem mmpPatternSet_def (a b c d : ℕ) :
    mmpPatternSet a b c d =
      (ofSize (a + b + c + d + 1)).filter fun τ ↦
        τ.mark.val = b + c ∧
        (τ.pattern.perm τ.mark).val = c + d ∧
        (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
          j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = b ∧
        (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
          j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = c ∧
        (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
          τ.mark < j ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = a ∧
        (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
          τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = d := rfl

@[simp, grind =] theorem mem_mmpPatternSet_iff (a b c d : ℕ) (τ : MarkedPattern) :
    τ ∈ mmpPatternSet a b c d ↔
      τ.size = a + b + c + d + 1 ∧
      τ.mark.val = b + c ∧
      (τ.pattern.perm τ.mark).val = c + d ∧
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = b ∧
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = c ∧
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        τ.mark < j ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card = a ∧
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card = d := by
  rw [mmpPatternSet_def, Finset.mem_filter, mem_ofSize]

/-- Explicit evaluation: `mmpPatternSet 2 0 0 0 = {\underline{1}23, \underline{1}32}`. -/
theorem mmpPatternSet_2000 :
    mmpPatternSet 2 0 0 0 = {pmp123At1, pmp132At1} := by
  ext τ
  rw [mem_mmpPatternSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsz, hm, hpm, _, _, _, _⟩
    rcases τ with ⟨π, m⟩
    dsimp only [size_mk] at hsz
    dsimp only at hm hpm
    rcases PatternPerm.eq_of_size_eq_three hsz with rfl | rfl | rfl | rfl | rfl | rfl
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact Or.inl rfl
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact Or.inr rfl
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact absurd hpm (by decide)
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact absurd hpm (by decide)
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact absurd hpm (by decide)
    · have hm0 : m = ⟨0, by decide⟩ := Fin.ext hm
      subst hm0; exact absurd hpm (by decide)
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

end MarkedMeshRefinement

end MarkedPattern

section MarkedMeshRefinement

private lemma val_mark_eq_quadrant_sum (τ : MarkedPattern) :
    τ.mark.val =
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j)).card +
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card := by
  have hpart : Finset.Iio τ.mark =
      Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j) ∪
      Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      rcases lt_or_gt_of_ne (fun h ↦ hj.ne (τ.pattern.perm.injective h)) with hlt | hgt
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : _root_.Disjoint
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm τ.mark < τ.pattern.perm j))
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_filter.mp hj1).2.2.asymm (Finset.mem_filter.mp hj2).2.2
  rw [← Fin.card_Iio τ.mark, hpart, Finset.card_union_of_disjoint hdisj]

private lemma val_perm_mark_eq_quadrant_sum (τ : MarkedPattern) :
    (τ.pattern.perm τ.mark).val =
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card +
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)).card := by
  let S : Finset (Fin τ.pattern.size) :=
    Finset.univ.filter (fun j : Fin τ.pattern.size ↦ τ.pattern.perm j < τ.pattern.perm τ.mark)
  have hS_card : S.card = (τ.pattern.perm τ.mark).val := by
    rw [← Fin.card_Iio (τ.pattern.perm τ.mark)]
    refine Finset.card_bij (fun j _ ↦ τ.pattern.perm j)
      (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ τ.pattern.perm.injective h)
      (fun v hv ↦ ⟨τ.pattern.perm.symm v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hv⟩,
        τ.pattern.perm.apply_symm_apply v⟩)
  have hpart : S =
      Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark) ∪
      Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark) := by
    ext j
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      rcases lt_or_gt_of_ne (fun h ↦ hlt.ne (congrArg τ.pattern.perm h)) with hj | hj
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr ⟨hj, hlt⟩
    · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact hlt
  have hdisj : _root_.Disjoint
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        j < τ.mark ∧ τ.pattern.perm j < τ.pattern.perm τ.mark))
      (Finset.univ.filter (fun j : Fin τ.pattern.size ↦
        τ.mark < j ∧ τ.pattern.perm j < τ.pattern.perm τ.mark)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_filter.mp hj1).2.1.asymm (Finset.mem_filter.mp hj2).2.1
  rw [← hS_card, hpart, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_enumFinset_eq {n : ℕ} {U S : Finset (Fin n)} (hSU : S ⊆ U)
    (Q : Fin U.card → Prop) [DecidablePred Q]
    (hQ : ∀ j : Fin U.card, Q j ↔ PatternPerm.enumFinset U j ∈ S) :
    (Finset.univ.filter Q).card = S.card := by
  refine Finset.card_bij (fun j _ ↦ PatternPerm.enumFinset U j)
    (fun j hj ↦ (hQ j).mp (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ (PatternPerm.enumFinset U).injective h) (fun u hu ↦ ?_)
  have hu_map : u ∈ Finset.univ.map (PatternPerm.enumFinset U).toEmbedding := by
    rw [PatternPerm.map_univ_enumFinset]; exact hSU hu
  rcases Finset.mem_map.mp hu_map with ⟨j, _, rfl⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ j).mpr hu⟩, rfl⟩

private lemma quadrant_card_le_of_emb {k n : ℕ} (e : Fin k ↪o Fin n)
    (P : Fin k → Prop) [DecidablePred P] (Q : Fin n → Prop) [DecidablePred Q]
    (hPQ : ∀ j : Fin k, P j → Q (e j)) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card_of_injOn e
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQ j (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)

/-- Every simple quadrant marked mesh pattern `MMP(a, b, c, d)` coincides at every position `i`
with `Γ`-matching for `Γ = MarkedPattern.mmpPatternSet a b c d`. -/
theorem matchesMMP_iff_hasMultiPmpMatch {n : ℕ} (a b c d : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    MatchesMMP σ a b c d i ↔ HasMultiPmpMatch σ (MarkedPattern.mmpPatternSet a b c d) i := by
  rw [matchesMMP_iff, hasMultiPmpMatch_iff]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq ha
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hb
    obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hd
    have hA_prop : ∀ x ∈ A, i < x ∧ σ i < σ x := fun x hx ↦ (Finset.mem_filter.mp (hA_sub hx)).2
    have hB_prop : ∀ x ∈ B, x < i ∧ σ i < σ x := fun x hx ↦ (Finset.mem_filter.mp (hB_sub hx)).2
    have hC_prop : ∀ x ∈ C, x < i ∧ σ x < σ i := fun x hx ↦ (Finset.mem_filter.mp (hC_sub hx)).2
    have hD_prop : ∀ x ∈ D, i < x ∧ σ x < σ i := fun x hx ↦ (Finset.mem_filter.mp (hD_sub hx)).2
    let U : Finset (Fin n) := insert i ((A ∪ D) ∪ (B ∪ C))
    have hdisj_AD : _root_.Disjoint A D := Finset.disjoint_left.mpr fun x hxA hxD ↦
      (hA_prop x hxA).2.asymm (hD_prop x hxD).2
    have hdisj_BC : _root_.Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC ↦
      (hB_prop x hxB).2.asymm (hC_prop x hxC).2
    have hdisj_AD_BC : _root_.Disjoint (A ∪ D) (B ∪ C) :=
      Finset.disjoint_left.mpr fun x hxR hxL ↦ by
        have hi_lt : i < x := (Finset.mem_union.mp hxR).elim (fun h ↦ (hA_prop x h).1)
          (fun h ↦ (hD_prop x h).1)
        have hx_lt : x < i := (Finset.mem_union.mp hxL).elim (fun h ↦ (hB_prop x h).1)
          (fun h ↦ (hC_prop x h).1)
        exact hi_lt.asymm hx_lt
    have hi_notMem : i ∉ (A ∪ D) ∪ (B ∪ C) := by
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨fun h ↦ (hA_prop i h).1.ne rfl, fun h ↦ (hD_prop i h).1.ne rfl⟩,
        ⟨fun h ↦ (hB_prop i h).1.ne rfl, fun h ↦ (hC_prop i h).1.ne rfl⟩⟩
    have hU_card : U.card = a + b + c + d + 1 := by
      dsimp only [U]
      rw [Finset.card_insert_of_notMem hi_notMem, Finset.card_union_of_disjoint hdisj_AD_BC,
        Finset.card_union_of_disjoint hdisj_AD, Finset.card_union_of_disjoint hdisj_BC,
        hA_card, hB_card, hC_card, hD_card]
      omega
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hU_ne : U.Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
    let pat : PatternPerm := (PatternPerm.ofPerm hn σ).subperm U hU_ne
    let emb : Fin U.card ↪o Fin n := PatternPerm.enumFinset U
    have hi_map : i ∈ Finset.univ.map emb.toEmbedding := by
      rw [PatternPerm.map_univ_enumFinset]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_map.mp hi_map with ⟨m, _, hmi⟩
    have hpat_sz : pat.size = U.card :=
      PatternPerm.size_subperm (PatternPerm.ofPerm hn σ) U hU_ne
    let m' : Fin pat.size := m.cast hpat_sz.symm
    let τ : MarkedPattern := ⟨pat, m'⟩
    have hiso_pat : IsOrderIsomorphic (fun j : Fin U.card ↦ pat.perm (j.cast hpat_sz.symm))
        (fun j ↦ σ (emb j)) :=
      PatternPerm.isOrderIsomorphic_subperm (PatternPerm.ofPerm hn σ) U hU_ne
    have hU_mem : ∀ j : Fin U.card,
        emb j = i ∨ (emb j ∈ A ∨ emb j ∈ D) ∨ (emb j ∈ B ∨ emb j ∈ C) := fun j ↦ by
      simpa only [U, Finset.mem_insert, Finset.mem_union] using PatternPerm.enumFinset_mem U j
    have hcast_card : ∀ P : Fin pat.size → Prop, [DecidablePred P] →
        (Finset.univ.filter P).card =
          (Finset.univ.filter (fun j : Fin U.card ↦ P (j.cast hpat_sz.symm))).card :=
      fun P _ ↦ Finset.card_bij (fun j _ ↦ j.cast hpat_sz)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun j hj ↦ ⟨j.cast hpat_sz.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    have hB_eq : (Finset.univ.filter (fun j : Fin pat.size ↦
        j < m' ∧ pat.perm m' < pat.perm j)).card = b := by
      rw [hcast_card, ← hB_card]
      refine card_filter_enumFinset_eq
        (fun x hx ↦ Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
        _ fun j ↦ ?_
      refine ⟨fun ⟨hjm, hpm⟩ ↦ ?_, fun hjB ↦ ⟨emb.lt_iff_lt.mp (hmi.symm ▸ (hB_prop _ hjB).1),
        ((isOrderIsomorphic_def _ _).mp hiso_pat m j).mpr (hmi.symm ▸ (hB_prop _ hjB).2)⟩⟩
      have hpos : emb j < i := hmi ▸ emb.strictMono hjm
      have hval : σ i < σ (emb j) := hmi ▸ ((isOrderIsomorphic_def _ _).mp hiso_pat m j).mp hpm
      rcases hU_mem j with heq | ((hA | hD) | (hB | hC))
      · exact absurd heq hpos.ne
      · exact absurd (hA_prop _ hA).1 hpos.asymm
      · exact absurd (hD_prop _ hD).1 hpos.asymm
      · exact hB
      · exact absurd (hC_prop _ hC).2 hval.asymm
    have hC_eq : (Finset.univ.filter (fun j : Fin pat.size ↦
        j < m' ∧ pat.perm j < pat.perm m')).card = c := by
      rw [hcast_card, ← hC_card]
      refine card_filter_enumFinset_eq
        (fun x hx ↦ Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
        _ fun j ↦ ?_
      refine ⟨fun ⟨hjm, hpm⟩ ↦ ?_, fun hjC ↦ ⟨emb.lt_iff_lt.mp (hmi.symm ▸ (hC_prop _ hjC).1),
        ((isOrderIsomorphic_def _ _).mp hiso_pat j m).mpr (hmi.symm ▸ (hC_prop _ hjC).2)⟩⟩
      have hpos : emb j < i := hmi ▸ emb.strictMono hjm
      have hval : σ (emb j) < σ i := hmi ▸ ((isOrderIsomorphic_def _ _).mp hiso_pat j m).mp hpm
      rcases hU_mem j with heq | ((hA | hD) | (hB | hC))
      · exact absurd heq hpos.ne
      · exact absurd (hA_prop _ hA).1 hpos.asymm
      · exact absurd (hD_prop _ hD).1 hpos.asymm
      · exact absurd (hB_prop _ hB).2 hval.asymm
      · exact hC
    have hA_eq : (Finset.univ.filter (fun j : Fin pat.size ↦
        m' < j ∧ pat.perm m' < pat.perm j)).card = a := by
      rw [hcast_card, ← hA_card]
      refine card_filter_enumFinset_eq
        (fun x hx ↦ Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
        _ fun j ↦ ?_
      refine ⟨fun ⟨hmj, hpm⟩ ↦ ?_, fun hjA ↦ ⟨emb.lt_iff_lt.mp (hmi.symm ▸ (hA_prop _ hjA).1),
        ((isOrderIsomorphic_def _ _).mp hiso_pat m j).mpr (hmi.symm ▸ (hA_prop _ hjA).2)⟩⟩
      have hpos : i < emb j := hmi ▸ emb.strictMono hmj
      have hval : σ i < σ (emb j) := hmi ▸ ((isOrderIsomorphic_def _ _).mp hiso_pat m j).mp hpm
      rcases hU_mem j with heq | ((hA | hD) | (hB | hC))
      · exact absurd heq hpos.ne'
      · exact hA
      · exact absurd (hD_prop _ hD).2 hval.asymm
      · exact absurd (hB_prop _ hB).1 hpos.asymm
      · exact absurd (hC_prop _ hC).1 hpos.asymm
    have hD_eq : (Finset.univ.filter (fun j : Fin pat.size ↦
        m' < j ∧ pat.perm j < pat.perm m')).card = d := by
      rw [hcast_card, ← hD_card]
      refine card_filter_enumFinset_eq
        (fun x hx ↦ Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
        _ fun j ↦ ?_
      refine ⟨fun ⟨hmj, hpm⟩ ↦ ?_, fun hjD ↦ ⟨emb.lt_iff_lt.mp (hmi.symm ▸ (hD_prop _ hjD).1),
        ((isOrderIsomorphic_def _ _).mp hiso_pat j m).mpr (hmi.symm ▸ (hD_prop _ hjD).2)⟩⟩
      have hpos : i < emb j := hmi ▸ emb.strictMono hmj
      have hval : σ (emb j) < σ i := hmi ▸ ((isOrderIsomorphic_def _ _).mp hiso_pat j m).mp hpm
      rcases hU_mem j with heq | ((hA | hD) | (hB | hC))
      · exact absurd heq hpos.ne'
      · exact absurd (hA_prop _ hA).2 hval.asymm
      · exact hD
      · exact absurd (hB_prop _ hB).1 hpos.asymm
      · exact absurd (hC_prop _ hC).1 hpos.asymm
    refine ⟨τ, ?_, ?_⟩
    · rw [MarkedPattern.mem_mmpPatternSet_iff]
      refine ⟨?_, ?_, ?_, hB_eq, hC_eq, hA_eq, hD_eq⟩
      · dsimp only [τ]; rw [MarkedPattern.size_mk, hpat_sz, hU_card]
      · rw [val_mark_eq_quadrant_sum]; dsimp only [τ]; rw [hB_eq, hC_eq]
      · rw [val_perm_mark_eq_quadrant_sum]; dsimp only [τ]; rw [hC_eq, hD_eq]
    · rw [hasPmpMatch_iff]
      have hsz_τ : τ.size = U.card := (MarkedPattern.size_mk pat m').trans hpat_sz
      refine ⟨(Fin.castOrderIso hsz_τ).toOrderEmbedding.trans emb, hmi,
        (isOrderIsomorphic_def _ _).mpr fun x y ↦ ?_⟩
      exact ((isOrderIsomorphic_def _ _).mp hiso_pat (x.cast hsz_τ) (y.cast hsz_τ)).symm
  · rintro ⟨τ, hτ, hmatch⟩
    obtain ⟨_, _, _, hb, hc, ha, hd⟩ := (MarkedPattern.mem_mmpPatternSet_iff a b c d τ).mp hτ
    rcases (hasPmpMatch_iff σ τ i).mp hmatch with ⟨e, hmark, hiso⟩
    let e' : Fin τ.pattern.size ↪o Fin n :=
      (Fin.castOrderIso (MarkedPattern.size_def τ).symm).toOrderEmbedding.trans e
    have hmark' : e' τ.mark = i := hmark
    refine ⟨ha ▸ quadrant_card_le_of_emb e' _ (fun u ↦ i < u ∧ σ i < σ u) fun j h ↦
        ⟨hmark' ▸ e'.strictMono h.1,
         hmark' ▸ ((isOrderIsomorphic_def _ _).mp hiso τ.mark j).mpr h.2⟩,
      hb ▸ quadrant_card_le_of_emb e' _ (fun u ↦ u < i ∧ σ i < σ u) fun j h ↦
        ⟨hmark' ▸ e'.strictMono h.1,
         hmark' ▸ ((isOrderIsomorphic_def _ _).mp hiso τ.mark j).mpr h.2⟩,
      hc ▸ quadrant_card_le_of_emb e' _ (fun u ↦ u < i ∧ σ u < σ i) fun j h ↦
        ⟨hmark' ▸ e'.strictMono h.1,
         hmark' ▸ ((isOrderIsomorphic_def _ _).mp hiso j τ.mark).mpr h.2⟩,
      hd ▸ quadrant_card_le_of_emb e' _ (fun u ↦ i < u ∧ σ u < σ i) fun j h ↦
        ⟨hmark' ▸ e'.strictMono h.1,
         hmark' ▸ ((isOrderIsomorphic_def _ _).mp hiso j τ.mark).mpr h.2⟩⟩

/-- For all `a b c d : ℕ` and `σ : Perm (Fin n)`, `mmp^{(a, b, c, d)}(σ)` equals
`pmp_{Γ(a, b, c, d)}(σ)` for `Γ(a, b, c, d) = MarkedPattern.mmpPatternSet a b c d`. -/
theorem mmpCount_eq_multiPmpCount {n : ℕ} (a b c d : ℕ) (σ : Perm (Fin n)) :
    mmpCount σ a b c d = multiPmpCount σ (MarkedPattern.mmpPatternSet a b c d) := by
  rw [mmpCount_def, multiPmpCount_def, multiPmpMatchSet_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact matchesMMP_iff_hasMultiPmpMatch a b c d σ i

/-- Matching `MMP(2, 0, 0, 0)` at position `i` is equivalent to matching
`{\underline{1}23, \underline{1}32}` at position `i`. -/
theorem matchesMMP_2000_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    MatchesMMP σ 2 0 0 0 i ↔
      HasMultiPmpMatch σ {MarkedPattern.pmp123At1, MarkedPattern.pmp132At1} i := by
  rw [matchesMMP_iff_hasMultiPmpMatch, MarkedPattern.mmpPatternSet_2000]

/-- Concrete example: `σ = 25417683 ∈ S_8` matches `MMP(3, 0, 1, 1)` at 0-indexed position `2`
(1-indexed position `3`, value `4`). -/
theorem matchesMMP_3011_example :
    let σ : Perm (Fin 8) :=
      (PatternPerm.ofList [2, 5, 4, 1, 7, 6, 8, 3] (by decide) (by decide) (by decide)).perm
    MatchesMMP σ 3 0 1 1 ⟨2, by decide⟩ := by
  intro σ
  rw [matchesMMP_iff]
  decide

end MarkedMeshRefinement

end Papers.arxiv_2102_03867
