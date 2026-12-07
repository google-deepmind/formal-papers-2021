module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hellus, Anton Rechenauer, Rolf
   Waldi, "A lower bound for the Wilf density, deduced from a result of Zhai", arXiv:2107.06752
   (v1), https://arxiv.org/abs/2107.06752. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.EliahouBound
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.TypeBound
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.ZhaiBound
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Lower Bound for the Wilf Density, Deduced from a Result of Zhai

This module formalizes M. Hellus, A. Rechenauer, and R. Waldi, *"A lower bound for the Wilf
density, deduced from a result of Zhai"* (`arXiv:2107.06752v2`) under standard Lean axioms.

For a numerical semigroup `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`) different from `⊤ = ℕ`,
with Frobenius number `f = S.numericalFrobenius`, genus `g = S.numericalGenus`, multiplicity
`m = S.numericalMultiplicity`, atom set `E = S.minimalGenerators`, and embedding dimension
`e = S.numericalEmbeddingDim`, the *Wilf density* is defined by
`wilfDensity S = (f + 1 - g) / (f + 1) : ℚ`.

Combining Zhai's inequality `d ≥ 1 / e - ((m - 1) / (f + 1)) * ((e - 2) / (2 * e))` with
Eliahou's small-conductor theorem (`f + 1 ≤ 3 * m → d ≥ 1 / e`) and an atom-shift counting lemma on
`X = {f + 1, ..., f + m}` yielding `(e - 1) * (f + 1 - g) ≥ m - 1`, this module establishes:
1. Strict lower bounds `d > 1 / 6` when `e = 4` and `d > 1 / 10` when `e = 5` (more generally,
   `d > (8 - e) / (6 * e)` whenever `e ≥ 3`).
2. The quadratic lower bound `d ≥ 2 / (e ^ 2 - e + 2)` for every numerical semigroup with `e ≥ 2`
   (equivalently `S ≠ ⊤`), and in particular for `e ≥ 4`.

## Main declarations

- `Papers.arxiv_2107_06752.isGreatest_numericalGaps_toNat_numericalFrobenius`,
  `Papers.arxiv_2107_06752.minimalGenerators_eq_sdiff_pointwise_add`,
  `Papers.arxiv_2107_06752.minimalGeneratingSet_sdiff_pointwise_add`,
  `Papers.arxiv_2107_06752.isLeast_minimalGenerators_numericalMultiplicity`,
  `Papers.arxiv_2107_06752.sInf_minimalGenerators_eq_numericalMultiplicity`,
  `Papers.arxiv_2107_06752.ncard_numericalLeftElements_eq_frobenius_add_one_sub_genus`:
  characterizations of Frobenius number, atoms `E = S^* \ (S^* + S^*)`, multiplicity, and `#L`.
- `Papers.arxiv_2107_06752.wilfDensity`,
  `Papers.arxiv_2107_06752.wilfConjectureFor_iff_one_div_le_wilfDensity`,
  `Papers.arxiv_2107_06752.wilfConjecture_iff_forall_one_div_le_wilfDensity`,
  `Papers.arxiv_2107_06752.one_div_le_wilfDensity_of_embeddingDim_eq_two`,
  `Papers.arxiv_2107_06752.one_div_le_wilfDensity_of_embeddingDim_eq_three`:
  Wilf density, equivalence with Wilf's conjecture, and the known cases `e = 2` and `e = 3`.
- `Papers.arxiv_2107_06752.zhai_wilfDensity_bound`,
  `Papers.arxiv_2107_06752.two_mul_frobenius_add_one_le_zhai`: Zhai's density inequality and its
  cleared-denominator form.
- `Papers.arxiv_2107_06752.conductorWindow_nonMultiples_subset_atom_shifts`,
  `Papers.arxiv_2107_06752.multiplicity_sub_one_le_mul_numericalLeftCard`,
  `Papers.arxiv_2107_06752.multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic`:
  atom-shift covering on `{f + 1, ..., f + m}` and `(e - 1)(f + 1 - g) ≥ m - 1`.
- `Papers.arxiv_2107_06752.one_div_le_wilfDensity_of_frobenius_add_one_le_three_mul`,
  `Papers.arxiv_2107_06752.eight_sub_div_six_mul_lt_wilfDensity_of_three_mul_lt`,
  `Papers.arxiv_2107_06752.eight_sub_div_six_mul_lt_wilfDensity`,
  `Papers.arxiv_2107_06752.one_sixth_lt_wilfDensity_of_embeddingDim_eq_four`,
  `Papers.arxiv_2107_06752.one_tenth_lt_wilfDensity_of_embeddingDim_eq_five`,
  `Papers.arxiv_2107_06752.wilfDensity_gt_of_embeddingDim_four_and_five`:
  strict lower bounds `d > 1 / 6` (`e = 4`) and `d > 1 / 10` (`e = 5`).
- `Papers.arxiv_2107_06752.two_div_sq_sub_add_two_le_wilfDensity`,
  `Papers.arxiv_2107_06752.two_div_sq_sub_add_two_le_wilfDensity_of_ne_top`,
  `Papers.arxiv_2107_06752.abstract_wilfDensity_lower_bound_of_four_le`:
  universal lower bound `d ≥ 2 / (e ^ 2 - e + 2)` for `e ≥ 2` and its specialization to `e ≥ 4`.

## Source correspondence

Source file: `main.tex` (`arXiv:2107.06752v2`).

- Abstract (`main.tex` lines 47–50): `one_div_le_wilfDensity_of_embeddingDim_eq_two`,
  `one_div_le_wilfDensity_of_embeddingDim_eq_three`, `abstract_wilfDensity_lower_bound_of_four_le`,
  `abstract_wilfDensity_lower_bound_real_of_four_le`.
- Introductory definitions and Wilf's question Eq. (1) (`main.tex` lines 53–59):
  `isGreatest_numericalGaps_toNat_numericalFrobenius`, `minimalGenerators_eq_sdiff_pointwise_add`,
  `minimalGeneratingSet_sdiff_pointwise_add`, `isLeast_minimalGenerators_numericalMultiplicity`,
  `sInf_minimalGenerators_eq_numericalMultiplicity`,
  `mem_numericalLeftElements_iff_lt_frobenius_add_one`,
  `ncard_numericalLeftElements_eq_frobenius_add_one_sub_genus`, `wilfDensity`, `wilfDensity_def`,
  `wilfDensity_eq_numericalLeftCard_div_numericalConductor`, `coe_wilfDensity_real`,
  `wilfDensity_pos`, `wilfDensity_lt_one`, `wilfConjectureFor_iff_one_div_le_wilfDensity`,
  `wilfConjecture_iff_forall_one_div_le_wilfDensity`,
  `one_half_le_wilfDensity_of_embeddingDim_eq_two`,
  `one_third_le_wilfDensity_of_embeddingDim_eq_three`.
- Proposition Part (a) and proof (`main.tex` line 65, lines 85–87):
  `one_div_le_wilfDensity_of_frobenius_add_one_le_three_mul`,
  `eight_sub_div_six_mul_lt_wilfDensity_of_three_mul_lt`, `eight_sub_div_six_mul_lt_wilfDensity`,
  `one_sixth_lt_wilfDensity_of_embeddingDim_eq_four`,
  `one_tenth_lt_wilfDensity_of_embeddingDim_eq_five`,
  `wilfDensity_gt_of_embeddingDim_four_and_five`,
  `one_sixth_lt_wilfDensity_real_of_embeddingDim_eq_four`,
  `one_tenth_lt_wilfDensity_real_of_embeddingDim_eq_five`,
  `wilfDensity_real_gt_of_embeddingDim_four_and_five`.
- Proposition Part (b) and proof via Eq. (2*) and Eq. (3*) (`main.tex` line 66, lines 88–92):
  `two_mul_frobenius_add_one_le_zhai`, `two_mul_frobenius_add_one_le_zhai_of_ne_top`,
  `two_mul_frobenius_add_one_le_sq_sub_add_two_mul`, `two_div_sq_sub_add_two_le_wilfDensity`,
  `two_div_sq_sub_add_two_le_wilfDensity_of_ne_top`, `two_div_sq_sub_add_two_le_wilfDensity_real`.
- Recalled Theorem 1 of Zhai, Eq. (2) (`main.tex` lines 69–70): `zhai_wilfDensity_bound`,
  `zhai_wilfDensity_bound_of_ne_top`.
- Internal Lemma, Eq. (3) and proof (`main.tex` lines 73–81, line 90):
  `conductorWindow_nonMultiples_subset_atom_shifts`,
  `multiplicity_sub_one_le_mul_numericalLeftCard`,
  `multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic`,
  `multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic_of_ne_top`.
- Concrete sharpness and regime witnesses: `sharpness_closure_two_three`,
  `small_conductor_closure_four_step_three`, `large_conductor_closure_four_step_four`,
  `small_conductor_closure_five_step_three`, `large_conductor_closure_five_step_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06752

open scoped Pointwise

section IntroductoryInvariantsAndWilfDensity

private lemma ne_top_of_two_le_embeddingDim {S : AddSubmonoid ℕ}
    (he : 2 ≤ S.numericalEmbeddingDim) : S ≠ ⊤ := by
  rintro rfl; simp at he

/-- For every proper numerical semigroup `S ≠ ⊤`, `S.numericalFrobenius.toNat` is the greatest
element of the gap set `S.numericalGaps`. -/
theorem isGreatest_numericalGaps_toNat_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    IsGreatest S.numericalGaps S.numericalFrobenius.toNat := by
  have hf_nonneg : 0 ≤ S.numericalFrobenius := AddSubmonoid.numericalFrobenius_nonneg hS hne
  refine ⟨(AddSubmonoid.mem_numericalGaps S).mpr
    (AddSubmonoid.numericalFrobenius_toNat_notMem hS hne), fun g hg ↦ ?_⟩
  rw [AddSubmonoid.mem_numericalGaps] at hg
  by_contra! hgt
  exact hg (AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega))

/-- Pointwise set-difference characterization of the minimal generating set (atoms) of an additive
submonoid `S ≤ ℕ`: writing `S^* = S \ {0}`, one has `S.minimalGenerators = S^* \ (S^* + S^*)`. -/
theorem minimalGenerators_eq_sdiff_pointwise_add (S : AddSubmonoid ℕ) :
    S.minimalGenerators =
      ((S : Set ℕ) \ {0}) \ (((S : Set ℕ) \ {0}) + ((S : Set ℕ) \ {0})) := by
  ext x
  rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_add, not_exists,
    not_and]
  refine ⟨fun ⟨hxS, hxpos, hnd⟩ ↦ ⟨⟨hxS, hxpos.ne'⟩, fun a ⟨haS, ha0⟩ b ⟨hbS, hb0⟩ hab ↦
    hnd a haS b hbS (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm⟩, ?_⟩
  rintro ⟨⟨hxS, hx0⟩, hnd⟩
  exact ⟨hxS, Nat.pos_of_ne_zero hx0, fun a haS b hbS hapos hbpos hab ↦
    hnd a ⟨haS, hapos.ne'⟩ b ⟨hbS, hbpos.ne'⟩ hab.symm⟩

/-- For every additive submonoid `S ≤ ℕ`, the set `S^* \ (S^* + S^*)` (with `S^* = S \ {0}`)
generates `S`, has no proper subset generating `S`, and is the unique minimal generating set of
`S`. -/
theorem minimalGeneratingSet_sdiff_pointwise_add (S : AddSubmonoid ℕ) :
    let Sstar : Set ℕ := (S : Set ℕ) \ {0}
    AddSubmonoid.closure (Sstar \ (Sstar + Sstar)) = S ∧
      (∀ B, B ⊂ Sstar \ (Sstar + Sstar) → AddSubmonoid.closure B ≠ S) ∧
      ∀ A : Set ℕ,
        (AddSubmonoid.closure A = S ∧ ∀ B, B ⊂ A → AddSubmonoid.closure B ≠ S) ↔
          A = Sstar \ (Sstar + Sstar) := by
  dsimp only
  rw [← minimalGenerators_eq_sdiff_pointwise_add S]
  obtain ⟨hclos, hmin⟩ := (AddSubmonoid.minimalGeneratingSet_iff_eq_minimalGenerators
    (M := S) (A := S.minimalGenerators)).mpr rfl
  exact ⟨hclos, hmin, fun _ ↦ AddSubmonoid.minimalGeneratingSet_iff_eq_minimalGenerators⟩

/-- For every numerical semigroup `S`, the multiplicity `S.numericalMultiplicity` is the least
element of the atom set `S.minimalGenerators`. -/
theorem isLeast_minimalGenerators_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsLeast S.minimalGenerators S.numericalMultiplicity := by
  refine ⟨hS.multiplicity_mem_minimalGenerators, fun a ha ↦ ?_⟩
  obtain ⟨haS, hapos, _⟩ := (S.isMinimalGenerator_iff a).mp (S.mem_minimalGenerators_iff.mp ha)
  exact AddSubmonoid.numericalMultiplicity_le haS hapos

/-- For every numerical semigroup `S`, the infimum `sInf S.minimalGenerators` of its atom set is
the multiplicity `S.numericalMultiplicity`. -/
theorem sInf_minimalGenerators_eq_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    sInf S.minimalGenerators = S.numericalMultiplicity :=
  (isLeast_minimalGenerators_numericalMultiplicity hS).csInf_eq

/-- For every `S : AddSubmonoid ℕ`, the sporadic set `S.numericalLeftElements` consists precisely
of the elements `s ∈ S` satisfying `(s : ℤ) < S.numericalFrobenius + 1`. -/
theorem mem_numericalLeftElements_iff_lt_frobenius_add_one {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ S.numericalLeftElements ↔ s ∈ S ∧ (s : ℤ) < S.numericalFrobenius + 1 := by
  have hF := AddSubmonoid.numericalFrobenius_add_one S
  rw [S.numericalLeftElements_eq_inter_Iio]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iio]
  exact and_congr_right fun _ ↦ by omega

/-- For every numerical semigroup `S`, the cardinality of the sporadic set `S.numericalLeftElements`
equals `S.numericalFrobenius + 1 - S.numericalGenus` in `ℤ`. -/
theorem ncard_numericalLeftElements_eq_frobenius_add_one_sub_genus {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    (S.numericalLeftElements.ncard : ℤ) = S.numericalFrobenius + 1 - S.numericalGenus := by
  have hpart := hS.numericalFrobenius_add_one_eq_numericalGenus_add_numericalLeftCard
  rw [← S.numericalLeftCard_def]
  omega

/-- The *Wilf density* `(f + 1 - g) / (f + 1)` of an additive submonoid `S ≤ ℕ`, where
`f = S.numericalFrobenius` and `g = S.numericalGenus`. -/
noncomputable def wilfDensity (S : AddSubmonoid ℕ) : ℚ :=
  ((S.numericalFrobenius : ℚ) + 1 - (S.numericalGenus : ℚ)) / ((S.numericalFrobenius : ℚ) + 1)

/-- Definitional unfolding of `wilfDensity`. -/
theorem wilfDensity_def (S : AddSubmonoid ℕ) :
    wilfDensity S =
      ((S.numericalFrobenius : ℚ) + 1 - (S.numericalGenus : ℚ)) /
        ((S.numericalFrobenius : ℚ) + 1) := by
  rfl

/-- The full numerical semigroup `⊤ = ℕ` has totalized Wilf density `0` (`0 / 0 = 0`). -/
@[simp, grind =]
theorem wilfDensity_top : wilfDensity ⊤ = 0 := by
  simp [wilfDensity_def]

/-- For every numerical semigroup `S`, `wilfDensity S` equals the ratio
`(S.numericalLeftCard : ℚ) / S.numericalConductor` of sporadic elements below the conductor. -/
theorem wilfDensity_eq_numericalLeftCard_div_numericalConductor {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    wilfDensity S = (S.numericalLeftCard : ℚ) / S.numericalConductor := by
  have hc : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
    exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
  have hpart : (S.numericalConductor : ℚ) = (S.numericalGenus : ℚ) + S.numericalLeftCard := by
    exact_mod_cast hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
  rw [wilfDensity_def, hc, show (S.numericalConductor : ℚ) - S.numericalGenus = S.numericalLeftCard
    by linarith]

/-- Real-cast evaluation of `wilfDensity S` as `((f : ℝ) + 1 - g) / ((f : ℝ) + 1)`. -/
@[simp, norm_cast]
theorem coe_wilfDensity_real (S : AddSubmonoid ℕ) :
    ((wilfDensity S : ℚ) : ℝ) =
      ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) / ((S.numericalFrobenius : ℝ) + 1) := by
  rw [wilfDensity_def]; push_cast; rfl

/-- Every proper numerical semigroup `S ≠ ⊤` has strictly positive Wilf density. -/
theorem wilfDensity_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    0 < wilfDensity S := by
  have hc_pos : 0 < S.numericalConductor := AddSubmonoid.numericalConductor_pos hS hne
  have h0_mem : 0 ∈ S.numericalLeftElements := by
    rw [S.numericalLeftElements_eq_inter_Iio]; exact ⟨S.zero_mem, hc_pos⟩
  have hn_pos : 0 < S.numericalLeftCard :=
    S.numericalLeftCard_def ▸ (Set.ncard_pos hS.finite_numericalLeftElements).mpr ⟨0, h0_mem⟩
  rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS]
  exact div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hc_pos)

/-- Every proper numerical semigroup `S ≠ ⊤` has Wilf density strictly less than `1`. -/
theorem wilfDensity_lt_one {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    wilfDensity S < 1 := by
  have hc_pos : 0 < S.numericalConductor := AddSubmonoid.numericalConductor_pos hS hne
  have hg_pos : 0 < S.numericalGenus :=
    Nat.pos_of_ne_zero ((AddSubmonoid.numericalGenus_eq_zero_iff hS).not.mpr hne)
  have hpart := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
  rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS]
  exact (div_lt_one (Nat.cast_pos.mpr hc_pos)).mpr (by exact_mod_cast (by omega))

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.WilfConjectureFor` is equivalent to the Wilf
density bound `(1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S`. -/
theorem wilfConjectureFor_iff_one_div_le_wilfDensity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.WilfConjectureFor ↔ (1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S := by
  have he_pos : (0 : ℚ) < S.numericalEmbeddingDim := Nat.cast_pos.mpr hS.numericalEmbeddingDim_pos
  have hc_pos : (0 : ℚ) < S.numericalConductor :=
    Nat.cast_pos.mpr (AddSubmonoid.numericalConductor_pos hS hne)
  rw [hS.wilfConjectureFor_iff_numericalConductor_le,
    wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, div_le_div_iff₀ he_pos hc_pos,
    one_mul, mul_comm (S.numericalLeftCard : ℚ)]
  exact_mod_cast Iff.rfl

/-- `AddSubmonoid.WilfConjecture` holds if and only if every proper numerical semigroup `S ≠ ⊤`
satisfies `(1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S`. -/
theorem wilfConjecture_iff_forall_one_div_le_wilfDensity :
    AddSubmonoid.WilfConjecture ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → S ≠ ⊤ →
        (1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S := by
  rw [AddSubmonoid.wilfConjecture_iff]
  refine ⟨fun hW S hS hne ↦ (wilfConjectureFor_iff_one_div_le_wilfDensity hS hne).mp (hW S hS),
    fun hd S hS ↦ ?_⟩
  by_cases htop : S = ⊤
  · exact htop ▸ AddSubmonoid.wilfConjectureFor_top
  · exact (wilfConjectureFor_iff_one_div_le_wilfDensity hS htop).mpr (hd S hS htop)

/-- Every `2`-generated numerical semigroup (`e = 2`) satisfies `(1 : ℚ) / e ≤ wilfDensity S`. -/
theorem one_div_le_wilfDensity_of_embeddingDim_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 2) :
    (1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S :=
  (wilfConjectureFor_iff_one_div_le_wilfDensity hS (ne_top_of_two_le_embeddingDim (by omega))).mp
    (hS.wilfConjectureFor_of_numericalEmbeddingDim_le_three (by omega))

/-- Every `2`-generated numerical semigroup (`e = 2`) has Wilf density at least `1 / 2`. -/
theorem one_half_le_wilfDensity_of_embeddingDim_eq_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 2) :
    (1 : ℚ) / 2 ≤ wilfDensity S := by
  simpa [he] using one_div_le_wilfDensity_of_embeddingDim_eq_two hS he

/-- Every `3`-generated numerical semigroup (`e = 3`) satisfies `(1 : ℚ) / e ≤ wilfDensity S`. -/
theorem one_div_le_wilfDensity_of_embeddingDim_eq_three {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 3) :
    (1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S :=
  (wilfConjectureFor_iff_one_div_le_wilfDensity hS (ne_top_of_two_le_embeddingDim (by omega))).mp
    (hS.wilfConjectureFor_of_numericalEmbeddingDim_le_three (by omega))

/-- Every `3`-generated numerical semigroup (`e = 3`) has Wilf density at least `1 / 3`. -/
theorem one_third_le_wilfDensity_of_embeddingDim_eq_three {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 3) :
    (1 : ℚ) / 3 ≤ wilfDensity S := by
  simpa [he] using one_div_le_wilfDensity_of_embeddingDim_eq_three hS he

end IntroductoryInvariantsAndWilfDensity

section ZhaiBoundRecall

/-- **Zhai's Wilf density inequality**: for every numerical semigroup `S` of embedding dimension
`e ≥ 2`, `1 / e - ((m - 1) / (f + 1)) * ((e - 2) / (2 * e)) ≤ wilfDensity S`. -/
theorem zhai_wilfDensity_bound {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    (1 : ℚ) / S.numericalEmbeddingDim -
        ((S.numericalMultiplicity : ℚ) - 1) / ((S.numericalFrobenius : ℚ) + 1) *
          (((S.numericalEmbeddingDim : ℚ) - 2) / (2 * S.numericalEmbeddingDim)) ≤
      wilfDensity S := by
  have hc : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
    exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
  rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hc]
  exact hS.zhai_wilf_density_bound_rat_of_two_le he

/-- Proper-semigroup form (`S ≠ ⊤`) of Zhai's Wilf density inequality. -/
theorem zhai_wilfDensity_bound_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (1 : ℚ) / S.numericalEmbeddingDim -
        ((S.numericalMultiplicity : ℚ) - 1) / ((S.numericalFrobenius : ℚ) + 1) *
          (((S.numericalEmbeddingDim : ℚ) - 2) / (2 * S.numericalEmbeddingDim)) ≤
      wilfDensity S :=
  zhai_wilfDensity_bound hS (hS.two_le_numericalEmbeddingDim_of_ne_top hne)

/-- Cleared-denominator integer form of Zhai's Wilf density inequality for `e ≥ 2`:
`2 * (f + 1) ≤ 2 * e * (f + 1 - g) + (e - 2) * (m - 1)`. -/
theorem two_mul_frobenius_add_one_le_zhai {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    2 * (S.numericalFrobenius + 1) ≤
      2 * (S.numericalEmbeddingDim : ℤ) * (S.numericalFrobenius + 1 - S.numericalGenus) +
        ((S.numericalEmbeddingDim : ℤ) - 2) * ((S.numericalMultiplicity : ℤ) - 1) := by
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim he
  have he_pos : (0 : ℚ) < S.numericalEmbeddingDim := Nat.cast_pos.mpr hS.numericalEmbeddingDim_pos
  have hf1_pos : (0 : ℚ) < (S.numericalFrobenius : ℚ) + 1 := by
    have hc : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
      exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
    exact hc ▸ Nat.cast_pos.mpr (AddSubmonoid.numericalConductor_pos hS hne)
  have hzhai := zhai_wilfDensity_bound hS he
  rw [wilfDensity_def] at hzhai
  have hmul_pos : (0 : ℚ) < 2 * (S.numericalEmbeddingDim : ℚ) * ((S.numericalFrobenius : ℚ) + 1) :=
    by positivity
  have hrat :
      2 * ((S.numericalFrobenius : ℚ) + 1) ≤
        2 * (S.numericalEmbeddingDim : ℚ) *
            ((S.numericalFrobenius : ℚ) + 1 - (S.numericalGenus : ℚ)) +
          ((S.numericalEmbeddingDim : ℚ) - 2) * ((S.numericalMultiplicity : ℚ) - 1) := by
    have hscaled := (mul_le_mul_iff_right₀ hmul_pos).mpr hzhai
    have he_ne : (S.numericalEmbeddingDim : ℚ) ≠ 0 := he_pos.ne'
    have hf1_ne : (S.numericalFrobenius : ℚ) + 1 ≠ 0 := hf1_pos.ne'
    field_simp at hscaled
    linarith
  exact_mod_cast hrat

/-- Proper-semigroup form (`S ≠ ⊤`) of `2 * (f + 1) ≤ 2 * e * (f + 1 - g) + (e - 2) * (m - 1)`. -/
theorem two_mul_frobenius_add_one_le_zhai_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    2 * (S.numericalFrobenius + 1) ≤
      2 * (S.numericalEmbeddingDim : ℤ) * (S.numericalFrobenius + 1 - S.numericalGenus) +
        ((S.numericalEmbeddingDim : ℤ) - 2) * ((S.numericalMultiplicity : ℤ) - 1) :=
  two_mul_frobenius_add_one_le_zhai hS (hS.two_le_numericalEmbeddingDim_of_ne_top hne)

end ZhaiBoundRecall

section AtomShiftMultiplicityLemma

private lemma exists_atom_ne_multiplicity_add_of_not_dvd {S : AddSubmonoid ℕ}
    {x : ℕ} (hxS : x ∈ S) (hndvd : ¬ S.numericalMultiplicity ∣ x) :
    ∃ a ∈ S.minimalGenerators \ {S.numericalMultiplicity}, ∃ l ∈ S, x = a + l := by
  let m := S.numericalMultiplicity
  have hrec : ∀ y ∈ AddSubmonoid.closure S.minimalGenerators, ¬ m ∣ y →
      ∃ a ∈ S.minimalGenerators \ {m}, ∃ l ∈ S, y = a + l := fun y hy ↦ by
    induction hy using AddSubmonoid.closure_induction with
    | mem a ha =>
      exact fun hnd ↦ ⟨a, ⟨ha, Set.mem_singleton_iff.not.mpr fun h ↦ hnd (h ▸ dvd_refl m)⟩,
        0, S.zero_mem, (add_zero a).symm⟩
    | zero => exact fun hnd ↦ (hnd (dvd_zero m)).elim
    | add u v hu hv ihu ihv =>
      intro hnd
      by_cases hdu : m ∣ u
      · obtain ⟨a, ha, l, hlS, rfl⟩ := ihv fun hdv ↦ hnd (dvd_add hdu hdv)
        exact ⟨a, ha, u + l, S.add_mem (S.closure_minimalGenerators ▸ hu) hlS, by ring⟩
      · obtain ⟨a, ha, l, hlS, rfl⟩ := ihu hdu
        exact ⟨a, ha, l + v, S.add_mem hlS (S.closure_minimalGenerators ▸ hv), by ring⟩
  exact hrec x (S.closure_minimalGenerators.symm ▸ hxS) hndvd

private lemma ncard_Icc_not_dvd_eq_sub_one (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    {x ∈ Set.Icc c (c + m - 1) | ¬ m ∣ x}.ncard = m - 1 := by
  let q := (c + m - 1) / m
  have hdiv : m * q + (c + m - 1) % m = c + m - 1 := Nat.div_add_mod (c + m - 1) m
  have hr_lt : (c + m - 1) % m < m := Nat.mod_lt (c + m - 1) hm
  have hmq_mem : m * q ∈ Set.Icc c (c + m - 1) := ⟨by omega, by omega⟩
  have hset_eq : {x ∈ Set.Icc c (c + m - 1) | ¬ m ∣ x} = Set.Icc c (c + m - 1) \ {m * q} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hnd⟩ ↦ ⟨hx, fun heq ↦ hnd (heq ▸ ⟨q, rfl⟩)⟩,
      fun ⟨⟨hc_le, hx_le⟩, hne⟩ ↦ ⟨⟨hc_le, hx_le⟩, ?_⟩⟩
    rintro ⟨k, rfl⟩
    apply hne
    rcases lt_trichotomy k q with hlt | rfl | hgt
    · have hmul : m * (k + 1) ≤ m * q := Nat.mul_le_mul_left m (by omega)
      rw [mul_add, mul_one] at hmul; omega
    · rfl
    · have hmul : m * (q + 1) ≤ m * k := Nat.mul_le_mul_left m (by omega)
      rw [mul_add, mul_one] at hmul; omega
  have hcard_Icc : (Set.Icc c (c + m - 1)).ncard = m := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [hset_eq, Set.ncard_sdiff_singleton_of_mem hmq_mem, hcard_Icc]

/-- For any numerical semigroup `S` of embedding dimension `e ≥ 2`, the `m - 1` non-multiples of
`m = S.numericalMultiplicity` in the conductor window
`X = Set.Icc S.numericalConductor (S.numericalConductor + m - 1)` (`{f + 1, ..., f + m}`) are
covered by the union `⋃ a ∈ S.minimalGenerators \ {m}, (a + S.numericalLeftElements)`. -/
theorem conductorWindow_nonMultiples_subset_atom_shifts {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    {x ∈ Set.Icc S.numericalConductor
        (S.numericalConductor + S.numericalMultiplicity - 1) |
      ¬ S.numericalMultiplicity ∣ x} ⊆
      (⋃ a ∈ S.minimalGenerators \ {S.numericalMultiplicity},
        (fun l ↦ a + l) '' S.numericalLeftElements) ∧
    {x ∈ Set.Icc S.numericalConductor
        (S.numericalConductor + S.numericalMultiplicity - 1) |
      ¬ S.numericalMultiplicity ∣ x}.ncard = S.numericalMultiplicity - 1 := by
  let c := S.numericalConductor
  let m := S.numericalMultiplicity
  have hm_pos : 1 ≤ m := le_trans (by omega)
    (AddSubmonoid.numericalEmbeddingDim_le_numericalMultiplicity hS)
  refine ⟨fun x ⟨⟨hcx, hx_hi⟩, hndvd⟩ ↦ ?_, ncard_Icc_not_dvd_eq_sub_one c hm_pos⟩
  obtain ⟨a, ⟨ha_min, ha_ne⟩, l, hlS, rfl⟩ :=
    exists_atom_ne_multiplicity_add_of_not_dvd (AddSubmonoid.mem_of_numericalConductor_le hS hcx)
      hndvd
  obtain ⟨haS, hapos, _⟩ := (S.isMinimalGenerator_iff a).mp (S.mem_minimalGenerators_iff.mp ha_min)
  have hm_lt_a : m < a := lt_of_le_of_ne (AddSubmonoid.numericalMultiplicity_le haS hapos)
    (Ne.symm (Set.mem_singleton_iff.not.mp ha_ne))
  have hl_left : l ∈ S.numericalLeftElements := by
    rw [S.numericalLeftElements_eq_inter_Iio]; exact ⟨hlS, Set.mem_Iio.mpr (by omega)⟩
  exact Set.mem_biUnion ⟨ha_min, ha_ne⟩ ⟨l, hl_left, rfl⟩

/-- Natural-number form of the atom-shift multiplicity bound: for any numerical semigroup `S` with
`2 ≤ S.numericalEmbeddingDim`, `m - 1 ≤ (e - 1) * S.numericalLeftCard`. -/
theorem multiplicity_sub_one_le_mul_numericalLeftCard {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    S.numericalMultiplicity - 1 ≤ (S.numericalEmbeddingDim - 1) * S.numericalLeftCard := by
  let m := S.numericalMultiplicity
  let A : Set ℕ := S.minimalGenerators \ {m}
  let L : Set ℕ := S.numericalLeftElements
  obtain ⟨hsub, hcardW⟩ := conductorWindow_nonMultiples_subset_atom_shifts hS he
  have hprod_fin : (A ×ˢ L).Finite :=
    S.finite_minimalGenerators.sdiff.prod hS.finite_numericalLeftElements
  have hunion_eq :
      (⋃ a ∈ A, (fun l ↦ a + l) '' L) = (fun p : ℕ × ℕ ↦ p.1 + p.2) '' (A ×ˢ L) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, Set.mem_prod]
    exact ⟨fun ⟨a, ha, l, hl, h⟩ ↦ ⟨a, l, ⟨ha, hl⟩, h⟩,
      fun ⟨a, l, ⟨ha, hl⟩, h⟩ ↦ ⟨a, ha, l, hl, h⟩⟩
  have hcardA : A.ncard = S.numericalEmbeddingDim - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hS.multiplicity_mem_minimalGenerators,
      ← S.numericalEmbeddingDim_def]
  calc
    m - 1 = {x ∈ Set.Icc S.numericalConductor (S.numericalConductor + m - 1) | ¬ m ∣ x}.ncard :=
      hcardW.symm
    _ ≤ (⋃ a ∈ A, (fun l ↦ a + l) '' L).ncard :=
      Set.ncard_le_ncard hsub (hunion_eq ▸ hprod_fin.image _)
    _ ≤ (A ×ˢ L).ncard := hunion_eq ▸ Set.ncard_image_le hprod_fin
    _ = (S.numericalEmbeddingDim - 1) * S.numericalLeftCard := by
      rw [Set.ncard_prod, hcardA, S.numericalLeftCard_def]

/-- For every numerical semigroup `S` of embedding dimension `e ≥ 2`,
`m - 1 ≤ (e - 1) * (f + 1 - g)` in `ℤ`. -/
theorem multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    (S.numericalMultiplicity : ℤ) - 1 ≤
      ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalFrobenius + 1 - S.numericalGenus) := by
  have hm1 : 1 ≤ S.numericalMultiplicity := AddSubmonoid.numericalMultiplicity_pos hS
  have hn_eq : (S.numericalLeftCard : ℤ) = S.numericalFrobenius + 1 - S.numericalGenus := by
    rw [S.numericalLeftCard_def]
    exact ncard_numericalLeftElements_eq_frobenius_add_one_sub_genus hS
  have hnat : ((S.numericalMultiplicity - 1 : ℕ) : ℤ) ≤
      (((S.numericalEmbeddingDim - 1) * S.numericalLeftCard : ℕ) : ℤ) := by
    exact_mod_cast multiplicity_sub_one_le_mul_numericalLeftCard hS he
  push_cast [hm1, show 1 ≤ S.numericalEmbeddingDim by omega] at hnat
  rwa [hn_eq] at hnat

/-- Proper-semigroup form (`S ≠ ⊤`) of `m - 1 ≤ (e - 1) * (f + 1 - g)` in `ℤ`. -/
theorem multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic_of_ne_top
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.numericalMultiplicity : ℤ) - 1 ≤
      ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalFrobenius + 1 - S.numericalGenus) :=
  multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic hS
    (hS.two_le_numericalEmbeddingDim_of_ne_top hne)

end AtomShiftMultiplicityLemma

section EmbeddingDimensionFourAndFiveBounds

/-- Small-conductor step from Eliahou's theorem: if `S ≠ ⊤` is a numerical semigroup satisfying
`f + 1 ≤ 3 * m`, then `(1 : ℚ) / e ≤ wilfDensity S`. -/
theorem one_div_le_wilfDensity_of_frobenius_add_one_le_three_mul {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    (hf : S.numericalFrobenius + 1 ≤ 3 * (S.numericalMultiplicity : ℤ)) :
    (1 : ℚ) / S.numericalEmbeddingDim ≤ wilfDensity S :=
  (wilfConjectureFor_iff_one_div_le_wilfDensity hS hne).mp
    (hS.wilfConjectureFor_of_numericalFrobenius_add_one_le_three_mul hf)

/-- Large-conductor Zhai substitution step: if `S` is a numerical semigroup with `e ≥ 3` and
`((f : ℚ) + 1) / 3 > m`, replacing `m - 1 < (f + 1) / 3` in Zhai's bound yields the strict lower
bound `((8 : ℚ) - e) / (6 * e) < wilfDensity S`. -/
theorem eight_sub_div_six_mul_lt_wilfDensity_of_three_mul_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 3 ≤ S.numericalEmbeddingDim)
    (hf : ((S.numericalFrobenius : ℚ) + 1) / 3 > S.numericalMultiplicity) :
    ((8 : ℚ) - S.numericalEmbeddingDim) / (6 * S.numericalEmbeddingDim) < wilfDensity S := by
  have he_q : (3 : ℚ) ≤ S.numericalEmbeddingDim := by exact_mod_cast he
  have he_pos : (0 : ℚ) < S.numericalEmbeddingDim := by linarith
  have hm_pos : (0 : ℚ) < S.numericalMultiplicity :=
    Nat.cast_pos.mpr (AddSubmonoid.numericalMultiplicity_pos hS)
  have hf1_pos : (0 : ℚ) < (S.numericalFrobenius : ℚ) + 1 := by linarith
  have hdiv_lt :
      ((S.numericalMultiplicity : ℚ) - 1) / ((S.numericalFrobenius : ℚ) + 1) < (1 : ℚ) / 3 := by
    rw [div_lt_div_iff₀ hf1_pos (by norm_num)]; linarith
  have hfac_pos :
      (0 : ℚ) < ((S.numericalEmbeddingDim : ℚ) - 2) / (2 * S.numericalEmbeddingDim) :=
    div_pos (by linarith) (by linarith)
  have hprod_lt := mul_lt_mul_of_pos_right hdiv_lt hfac_pos
  have halg :
      (1 : ℚ) / S.numericalEmbeddingDim -
          ((1 : ℚ) / 3) * (((S.numericalEmbeddingDim : ℚ) - 2) / (2 * S.numericalEmbeddingDim)) =
        ((8 : ℚ) - S.numericalEmbeddingDim) / (6 * S.numericalEmbeddingDim) := by
    have he_ne : (S.numericalEmbeddingDim : ℚ) ≠ 0 := he_pos.ne'
    field_simp; ring
  linarith [zhai_wilfDensity_bound hS (by omega)]

/-- Unconditional strict linear bound for `e ≥ 3`: combining Eliahou's bound in the regime
`f + 1 ≤ 3 * m` with Zhai's bound in the regime `(f + 1) / 3 > m`, every numerical semigroup with
`3 ≤ S.numericalEmbeddingDim` satisfies `((8 : ℚ) - e) / (6 * e) < wilfDensity S`. -/
theorem eight_sub_div_six_mul_lt_wilfDensity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 3 ≤ S.numericalEmbeddingDim) :
    ((8 : ℚ) - S.numericalEmbeddingDim) / (6 * S.numericalEmbeddingDim) < wilfDensity S := by
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  rcases le_or_gt (S.numericalFrobenius + 1) (3 * (S.numericalMultiplicity : ℤ)) with hle | hgt
  · have hwilf := one_div_le_wilfDensity_of_frobenius_add_one_le_three_mul hS hne hle
    have he_q : (3 : ℚ) ≤ S.numericalEmbeddingDim := by exact_mod_cast he
    have he_pos : (0 : ℚ) < S.numericalEmbeddingDim := by linarith
    have hlt : ((8 : ℚ) - S.numericalEmbeddingDim) / (6 * S.numericalEmbeddingDim) <
        (1 : ℚ) / S.numericalEmbeddingDim := by
      rw [div_lt_div_iff₀ (by positivity) he_pos]; nlinarith
    exact lt_of_lt_of_le hlt hwilf
  · refine eight_sub_div_six_mul_lt_wilfDensity_of_three_mul_lt hS he ?_
    have hgt_q : 3 * (S.numericalMultiplicity : ℚ) < (S.numericalFrobenius : ℚ) + 1 := by
      exact_mod_cast hgt
    linarith

/-- Every numerical semigroup of embedding dimension `4` has Wilf density strictly greater than
`1 / 6`. -/
theorem one_sixth_lt_wilfDensity_of_embeddingDim_eq_four {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 4) :
    (1 : ℚ) / 6 < wilfDensity S := by
  have h := eight_sub_div_six_mul_lt_wilfDensity hS (by omega)
  rw [he] at h; norm_num at h; exact h

/-- Every numerical semigroup of embedding dimension `5` has Wilf density strictly greater than
`1 / 10`. -/
theorem one_tenth_lt_wilfDensity_of_embeddingDim_eq_five {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 5) :
    (1 : ℚ) / 10 < wilfDensity S := by
  have h := eight_sub_div_six_mul_lt_wilfDensity hS (by omega)
  rw [he] at h; norm_num at h; exact h

/-- Combined strict Wilf density lower bounds for embedding dimensions `4` and `5`: `d > 1 / 6`
when `e = 4` and `d > 1 / 10` when `e = 5`. -/
theorem wilfDensity_gt_of_embeddingDim_four_and_five {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    (S.numericalEmbeddingDim = 4 → (1 : ℚ) / 6 < wilfDensity S) ∧
      (S.numericalEmbeddingDim = 5 → (1 : ℚ) / 10 < wilfDensity S) :=
  ⟨one_sixth_lt_wilfDensity_of_embeddingDim_eq_four hS,
    one_tenth_lt_wilfDensity_of_embeddingDim_eq_five hS⟩

/-- Real-valued strict Wilf density bound `(1 : ℝ) / 6 < ((f : ℝ) + 1 - g) / ((f : ℝ) + 1)` when
`e = 4`. -/
theorem one_sixth_lt_wilfDensity_real_of_embeddingDim_eq_four {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 4) :
    (1 : ℝ) / 6 <
      ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) / ((S.numericalFrobenius : ℝ) + 1) := by
  have hq : ((1 / 6 : ℚ) : ℝ) < (wilfDensity S : ℝ) :=
    Rat.cast_lt.mpr (one_sixth_lt_wilfDensity_of_embeddingDim_eq_four hS he)
  simpa [coe_wilfDensity_real] using hq

/-- Real-valued strict Wilf density bound `(1 : ℝ) / 10 < ((f : ℝ) + 1 - g) / ((f : ℝ) + 1)` when
`e = 5`. -/
theorem one_tenth_lt_wilfDensity_real_of_embeddingDim_eq_five {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 5) :
    (1 : ℝ) / 10 <
      ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) / ((S.numericalFrobenius : ℝ) + 1) := by
  have hq : ((1 / 10 : ℚ) : ℝ) < (wilfDensity S : ℝ) :=
    Rat.cast_lt.mpr (one_tenth_lt_wilfDensity_of_embeddingDim_eq_five hS he)
  simpa [coe_wilfDensity_real] using hq

/-- Combined real-valued strict Wilf density lower bounds for embedding dimensions `4` and `5`. -/
theorem wilfDensity_real_gt_of_embeddingDim_four_and_five {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    (S.numericalEmbeddingDim = 4 →
      (1 : ℝ) / 6 <
        ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) /
          ((S.numericalFrobenius : ℝ) + 1)) ∧
    (S.numericalEmbeddingDim = 5 →
      (1 : ℝ) / 10 <
        ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) /
          ((S.numericalFrobenius : ℝ) + 1)) :=
  ⟨one_sixth_lt_wilfDensity_real_of_embeddingDim_eq_four hS,
    one_tenth_lt_wilfDensity_real_of_embeddingDim_eq_five hS⟩

end EmbeddingDimensionFourAndFiveBounds

section QuadraticLowerBound

/-- Cleared-denominator integer form of the quadratic Wilf density bound: substituting
`m - 1 ≤ (e - 1) * (f + 1 - g)` into `2 * (f + 1) ≤ 2 * e * (f + 1 - g) + (e - 2) * (m - 1)` for
`e ≥ 2` yields `2 * (f + 1) ≤ (e ^ 2 - e + 2) * (f + 1 - g)`. -/
theorem two_mul_frobenius_add_one_le_sq_sub_add_two_mul {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    2 * (S.numericalFrobenius + 1) ≤
      ((S.numericalEmbeddingDim : ℤ) ^ 2 - S.numericalEmbeddingDim + 2) *
        (S.numericalFrobenius + 1 - S.numericalGenus) := by
  have h2star := two_mul_frobenius_add_one_le_zhai hS he
  have h3star := multiplicity_sub_one_le_embeddingDim_sub_one_mul_sporadic hS he
  have hsub_mul := mul_le_mul_of_nonneg_left h3star
    (by omega : (0 : ℤ) ≤ (S.numericalEmbeddingDim : ℤ) - 2)
  calc
    2 * (S.numericalFrobenius + 1)
      ≤ 2 * (S.numericalEmbeddingDim : ℤ) * (S.numericalFrobenius + 1 - S.numericalGenus) +
          ((S.numericalEmbeddingDim : ℤ) - 2) * ((S.numericalMultiplicity : ℤ) - 1) := h2star
    _ ≤ 2 * (S.numericalEmbeddingDim : ℤ) * (S.numericalFrobenius + 1 - S.numericalGenus) +
          ((S.numericalEmbeddingDim : ℤ) - 2) *
            (((S.numericalEmbeddingDim : ℤ) - 1) *
              (S.numericalFrobenius + 1 - S.numericalGenus)) := by linarith
    _ = ((S.numericalEmbeddingDim : ℤ) ^ 2 - S.numericalEmbeddingDim + 2) *
          (S.numericalFrobenius + 1 - S.numericalGenus) := by ring

/-- **Hellus–Rechenauer–Waldi quadratic Wilf density bound**: for every numerical semigroup `S` of
embedding dimension `e ≥ 2`, `(2 : ℚ) / (e ^ 2 - e + 2) ≤ wilfDensity S`. -/
theorem two_div_sq_sub_add_two_le_wilfDensity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) ≤
      wilfDensity S := by
  have hc_pos : 0 < S.numericalConductor :=
    AddSubmonoid.numericalConductor_pos hS (ne_top_of_two_le_embeddingDim he)
  have hf1_pos : (0 : ℚ) < (S.numericalFrobenius : ℚ) + 1 := by
    have hc : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
      exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
    exact hc ▸ Nat.cast_pos.mpr hc_pos
  have he_q : (2 : ℚ) ≤ S.numericalEmbeddingDim := by exact_mod_cast he
  have hden_pos : (0 : ℚ) < (S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2 := by
    nlinarith
  have hrat :
      2 * ((S.numericalFrobenius : ℚ) + 1) ≤
        ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) *
          ((S.numericalFrobenius : ℚ) + 1 - (S.numericalGenus : ℚ)) := by
    exact_mod_cast two_mul_frobenius_add_one_le_sq_sub_add_two_mul hS he
  rw [wilfDensity_def, div_le_div_iff₀ hden_pos hf1_pos]
  linarith

/-- Proper-semigroup form (`S ≠ ⊤`) of `(2 : ℚ) / (e ^ 2 - e + 2) ≤ wilfDensity S`. -/
theorem two_div_sq_sub_add_two_le_wilfDensity_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) ≤
      wilfDensity S :=
  two_div_sq_sub_add_two_le_wilfDensity hS (hS.two_le_numericalEmbeddingDim_of_ne_top hne)

/-- Real-valued quadratic Wilf density bound for every numerical semigroup `S` with `e ≥ 2`:
`(2 : ℝ) / (e ^ 2 - e + 2) ≤ ((f : ℝ) + 1 - g) / ((f : ℝ) + 1)`. -/
theorem two_div_sq_sub_add_two_le_wilfDensity_real {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 2 ≤ S.numericalEmbeddingDim) :
    (2 : ℝ) / ((S.numericalEmbeddingDim : ℝ) ^ 2 - S.numericalEmbeddingDim + 2) ≤
      ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) /
        ((S.numericalFrobenius : ℝ) + 1) := by
  have hq := Rat.cast_le (K := ℝ).mpr (two_div_sq_sub_add_two_le_wilfDensity hS he)
  push_cast at hq
  exact hq

/-- Specialization of the quadratic Wilf density bound to `e ≥ 4` in `ℚ`:
`(2 : ℚ) / (e ^ 2 - e + 2) ≤ (f + 1 - g) / (f + 1)`. -/
theorem abstract_wilfDensity_lower_bound_of_four_le {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 4 ≤ S.numericalEmbeddingDim) :
    (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) ≤
      ((S.numericalFrobenius : ℚ) + 1 - S.numericalGenus) /
        ((S.numericalFrobenius : ℚ) + 1) :=
  two_div_sq_sub_add_two_le_wilfDensity hS (by omega)

/-- Specialization of the quadratic Wilf density bound to `e ≥ 4` in `ℝ`:
`(2 : ℝ) / (e ^ 2 - e + 2) ≤ ((f : ℝ) + 1 - g) / ((f : ℝ) + 1)`. -/
theorem abstract_wilfDensity_lower_bound_real_of_four_le {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (he : 4 ≤ S.numericalEmbeddingDim) :
    (2 : ℝ) / ((S.numericalEmbeddingDim : ℝ) ^ 2 - S.numericalEmbeddingDim + 2) ≤
      ((S.numericalFrobenius : ℝ) + 1 - S.numericalGenus) /
        ((S.numericalFrobenius : ℝ) + 1) :=
  two_div_sq_sub_add_two_le_wilfDensity_real hS (by omega)

end QuadraticLowerBound

section ConcreteRegimeWitnesses

private lemma mem_closure_five_step_iff (k n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4} : Set ℕ) ↔
      5 ∣ n ∨ 5 * k ≤ n := by
  let G : Set ℕ := {5, 5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4}
  change n ∈ AddSubmonoid.closure G ↔ 5 ∣ n ∨ 5 * k ≤ n
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (dvd_refl 5)
      all_goals exact Or.inr (by omega)
    | zero => exact Or.inl (dvd_zero 5)
    | add _ _ _ _ ihx ihy =>
      rcases ihx with ⟨a, rfl⟩ | _ <;> rcases ihy with ⟨b, rfl⟩ | _
      · exact Or.inl ⟨a + b, by ring⟩
      all_goals exact Or.inr (by omega)
  · intro h
    have hm : ∀ q (t : ℕ), t ∈ G → q * t ∈ AddSubmonoid.closure G := fun q t ht ↦ by
      rw [← smul_eq_mul]
      exact (AddSubmonoid.closure G).nsmul_mem (AddSubmonoid.subset_closure ht) q
    have h5G : (5 : ℕ) ∈ G := Set.mem_insert 5 _
    rcases h with ⟨q, rfl⟩ | hge
    · exact mul_comm 5 q ▸ hm q 5 h5G
    · rcases eq_or_ne (n % 5) 0 with h0 | hne0
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        exact mul_comm 5 q ▸ hm q 5 h5G
      · have hrG : 5 * k + n % 5 ∈ G := by
          have : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          dsimp [G]; rcases this with h | h | h | h <;> simp [h]
        rw [show n = (n / 5 - k) * 5 + (5 * k + n % 5) by omega]
        exact (AddSubmonoid.closure G).add_mem (hm _ 5 h5G) (AddSubmonoid.subset_closure hrG)

private lemma invariants_closure_five_step {k : ℕ} (hk : 1 ≤ k) :
    let S := AddSubmonoid.closure ({5, 5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 5 ∧ S.numericalConductor = 5 * k ∧
      S.numericalEmbeddingDim = 5 ∧ S.numericalLeftCard = k ∧ S.numericalGenus = 4 * k := by
  let G : Set ℕ := {5, 5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4}
  set S := AddSubmonoid.closure G
  have hS : S.IsNumericalSemigroup := (AddSubmonoid.isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨5 * k, fun n hn ↦ (mem_closure_five_step_iff k n).mpr (Or.inr hn)⟩
  have hm : S.numericalMultiplicity = 5 := by
    apply le_antisymm (AddSubmonoid.numericalMultiplicity_le
      ((mem_closure_five_step_iff k 5).mpr (Or.inl (dvd_refl 5))) (by omega))
    have hm_pos := AddSubmonoid.numericalMultiplicity_pos hS
    rcases (mem_closure_five_step_iff k S.numericalMultiplicity).mp
        (AddSubmonoid.numericalMultiplicity_mem hS) with ⟨q, hq⟩ | hge
    · rw [hq] at hm_pos ⊢
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hm_pos
      · exact Nat.le_mul_of_pos_right 5 (Nat.pos_of_ne_zero hq0)
    · exact le_trans (Nat.le_mul_of_pos_right 5 hk) hge
  have hF : S.numericalFrobenius = ((5 * k - 1 : ℕ) : ℤ) := by
    rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
    refine ⟨fun hmem ↦ ?_, fun n hn ↦ (mem_closure_five_step_iff k n).mpr (Or.inr (by omega))⟩
    rcases (mem_closure_five_step_iff k (5 * k - 1)).mp hmem with ⟨_, _⟩ | _ <;> omega
  have hc : S.numericalConductor = 5 * k := by
    have := AddSubmonoid.numericalFrobenius_add_one S; omega
  have hminG : S.minimalGenerators = G := by
    apply Set.Subset.antisymm (AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl)
    intro x hx
    rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨AddSubmonoid.subset_closure (by dsimp [G]; simp), by omega, fun a ha b hb _ _ _ ↦ by
        rw [mem_closure_five_step_iff] at ha hb
        rcases ha with ⟨_, rfl⟩ | _ <;> rcases hb with ⟨_, rfl⟩ | _ <;> omega⟩
  have he : S.numericalEmbeddingDim = 5 := by
    rw [S.numericalEmbeddingDim_def, hminG]; dsimp [G]
    rw [Set.ncard_insert_of_notMem
        (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by omega)]
  have hleft_eq : S.numericalLeftElements = (fun i ↦ 5 * i) '' Set.Iio k := by
    rw [S.numericalLeftElements_eq_inter_Iio, hc]; ext n
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iio, Set.mem_image]
    refine ⟨fun ⟨hS_n, hlt⟩ ↦ ?_, fun ⟨i, hi, hi_eq⟩ ↦ ?_⟩
    · rcases (mem_closure_five_step_iff k n).mp hS_n with ⟨i, rfl⟩ | _
      · exact ⟨i, by omega, rfl⟩
      · omega
    · exact hi_eq ▸ ⟨(mem_closure_five_step_iff k (5 * i)).mpr (Or.inl ⟨i, rfl⟩), by omega⟩
  have hn : S.numericalLeftCard = k := by
    rw [S.numericalLeftCard_def, hleft_eq,
      Set.ncard_image_of_injective _ (fun a b (h : 5 * a = 5 * b) ↦ by omega),
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hg : S.numericalGenus = 4 * k := by
    have := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard; omega
  exact ⟨hS, hm, hc, he, hn, hg⟩

/-- **Sharpness witness at `e = 2`**: on `S = ⟨2, 3⟩`, `e = 2`, `m = 2`, `f = 1`, `g = 1`, and
`wilfDensity S = 1 / 2`, attaining exact equality in both the atom-shift multiplicity bound
`m - 1 = (e - 1) * (f + 1 - g)` and the quadratic lower bound `2 / (e ^ 2 - e + 2) = wilfDensity S`
(while also showing that `3 ≤ e` cannot be dropped from `(8 - e) / (6 * e) < wilfDensity S`). -/
theorem sharpness_closure_two_three :
    let S := AddSubmonoid.closure ({2, 3} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalEmbeddingDim = 2 ∧
      S.numericalMultiplicity = 2 ∧ S.numericalFrobenius = 1 ∧ S.numericalGenus = 1 ∧
      wilfDensity S = 1 / 2 ∧
      (S.numericalMultiplicity : ℤ) - 1 =
        ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalFrobenius + 1 - S.numericalGenus) ∧
      (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) =
        wilfDensity S ∧
      ((8 : ℚ) - S.numericalEmbeddingDim) / (6 * S.numericalEmbeddingDim) = wilfDensity S := by
  dsimp only
  set S := AddSubmonoid.closure ({2, 3} : Set ℕ) with hS_eq
  have hS : S.IsNumericalSemigroup := AddSubmonoid.isNumericalSemigroup_closure_two_three
  have hzhai := AddSubmonoid.zhai_equality_closure_two_three
  dsimp only at hzhai
  obtain ⟨hm, he, hc, hn, _, _, _⟩ := hzhai
  rw [← hS_eq] at hm he hc hn
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  have hf : S.numericalFrobenius = 1 := by
    have := AddSubmonoid.numericalFrobenius_add_one S; omega
  have hg : S.numericalGenus = 1 := by
    have := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard; omega
  have hd : wilfDensity S = 1 / 2 := by
    rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hn, hc]; norm_num
  exact ⟨hS, hne, he, hm, hf, hg, hd, by rw [hm, he, hf, hg]; norm_num,
    by rw [he, hd]; norm_num, by rw [he, hd]; norm_num⟩

/-- **Intended-domain witness at `e = 4` in the small-conductor regime (`f + 1 ≤ 3 * m`)**:
`S = ⟨4, 13, 14, 15⟩` has `e = 4`, `m = 4`, `f + 1 = 12 = 3 * m`, and
`wilfDensity S = 1 / 4 > 1 / 6 > 1 / 7 = 2 / (e ^ 2 - e + 2)`. -/
theorem small_conductor_closure_four_step_three :
    let S := AddSubmonoid.closure ({4, 13, 14, 15} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalMultiplicity = 4 ∧ S.numericalFrobenius + 1 ≤ 3 * (S.numericalMultiplicity : ℤ) ∧
      wilfDensity S = 1 / 4 ∧ (1 : ℚ) / 6 < wilfDensity S ∧
      (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) = 1 / 7 := by
  dsimp only
  set S := AddSubmonoid.closure ({4, 13, 14, 15} : Set ℕ) with hS_eq
  have hel := AddSubmonoid.eliahou_tightness_closure_four_thirteen_fourteen_fifteen
  dsimp only at hel
  rw [← hS_eq] at hel
  obtain ⟨hS, hm, he, hc, _, hn, _, _, _, _⟩ := hel
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  have hf1 : S.numericalFrobenius + 1 = 12 := by
    have := AddSubmonoid.numericalFrobenius_add_one S; omega
  have hd : wilfDensity S = 1 / 4 := by
    rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hn, hc]; norm_num
  exact ⟨hS, hne, he, hm, by rw [hf1, hm]; norm_num, hd,
    one_sixth_lt_wilfDensity_of_embeddingDim_eq_four hS he, by rw [he]; norm_num⟩

/-- **Intended-domain witness at `e = 4` in the large-conductor regime (`(f + 1) / 3 > m`)**:
`S = ⟨4, 17, 18, 19⟩` has `e = 4`, `m = 4`, `f + 1 = 16 > 3 * m`, and
`wilfDensity S = 1 / 4 > 1 / 6 > 1 / 7 = 2 / (e ^ 2 - e + 2)`. -/
theorem large_conductor_closure_four_step_four :
    let S := AddSubmonoid.closure ({4, 17, 18, 19} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalMultiplicity = 4 ∧
      ((S.numericalFrobenius : ℚ) + 1) / 3 > S.numericalMultiplicity ∧
      wilfDensity S = 1 / 4 ∧ (1 : ℚ) / 6 < wilfDensity S ∧
      (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) = 1 / 7 := by
  dsimp only
  set S := AddSubmonoid.closure ({4, 17, 18, 19} : Set ℕ) with hS_eq
  have hel := AddSubmonoid.eliahou_scope_boundary_closure_four_seventeen_eighteen_nineteen
  dsimp only at hel
  rw [← hS_eq] at hel
  obtain ⟨hS, hm, he, hc, _, hn, _, _, _⟩ := hel
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  have hf1 : (S.numericalFrobenius : ℚ) + 1 = 16 := by
    have h1 : (S.numericalFrobenius : ℚ) + 1 = S.numericalConductor := by
      exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
    rw [h1, hc]; norm_num
  have hd : wilfDensity S = 1 / 4 := by
    rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hn, hc]; norm_num
  exact ⟨hS, hne, he, hm, by rw [hf1, hm]; norm_num, hd,
    one_sixth_lt_wilfDensity_of_embeddingDim_eq_four hS he, by rw [he]; norm_num⟩

/-- **Intended-domain witness at `e = 5` in the small-conductor regime (`f + 1 ≤ 3 * m`)**:
`S = ⟨5, 16, 17, 18, 19⟩` has `e = 5`, `m = 5`, `f + 1 = 15 = 3 * m`, and
`wilfDensity S = 1 / 5 > 1 / 10 > 1 / 11 = 2 / (e ^ 2 - e + 2)`. -/
theorem small_conductor_closure_five_step_three :
    let S := AddSubmonoid.closure ({5, 16, 17, 18, 19} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalEmbeddingDim = 5 ∧
      S.numericalMultiplicity = 5 ∧ S.numericalFrobenius + 1 ≤ 3 * (S.numericalMultiplicity : ℤ) ∧
      wilfDensity S = 1 / 5 ∧ (1 : ℚ) / 10 < wilfDensity S ∧
      (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) = 1 / 11 := by
  let S := AddSubmonoid.closure ({5, 16, 17, 18, 19} : Set ℕ)
  obtain ⟨hS, hm, hc, he, hn, _⟩ :
      S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 5 ∧ S.numericalConductor = 15 ∧
        S.numericalEmbeddingDim = 5 ∧ S.numericalLeftCard = 3 ∧ S.numericalGenus = 12 :=
    invariants_closure_five_step (k := 3) (by decide)
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  have hf1 : S.numericalFrobenius + 1 = 15 := by
    have := AddSubmonoid.numericalFrobenius_add_one S; omega
  have hd : wilfDensity S = 1 / 5 := by
    rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hn, hc]; norm_num
  exact ⟨hS, hne, he, hm, by rw [hf1, hm]; norm_num, hd,
    one_tenth_lt_wilfDensity_of_embeddingDim_eq_five hS he, by rw [he]; norm_num⟩

/-- **Intended-domain witness at `e = 5` in the large-conductor regime (`(f + 1) / 3 > m`)**:
`S = ⟨5, 21, 22, 23, 24⟩` has `e = 5`, `m = 5`, `f + 1 = 20 > 3 * m`, and
`wilfDensity S = 1 / 5 > 1 / 10 > 1 / 11 = 2 / (e ^ 2 - e + 2)`. -/
theorem large_conductor_closure_five_step_four :
    let S := AddSubmonoid.closure ({5, 21, 22, 23, 24} : Set ℕ)
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalEmbeddingDim = 5 ∧
      S.numericalMultiplicity = 5 ∧
      ((S.numericalFrobenius : ℚ) + 1) / 3 > S.numericalMultiplicity ∧
      wilfDensity S = 1 / 5 ∧ (1 : ℚ) / 10 < wilfDensity S ∧
      (2 : ℚ) / ((S.numericalEmbeddingDim : ℚ) ^ 2 - S.numericalEmbeddingDim + 2) = 1 / 11 := by
  let S := AddSubmonoid.closure ({5, 21, 22, 23, 24} : Set ℕ)
  obtain ⟨hS, hm, hc, he, hn, _⟩ :
      S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 5 ∧ S.numericalConductor = 20 ∧
        S.numericalEmbeddingDim = 5 ∧ S.numericalLeftCard = 4 ∧ S.numericalGenus = 16 :=
    invariants_closure_five_step (k := 4) (by decide)
  have hne : S ≠ ⊤ := ne_top_of_two_le_embeddingDim (by omega)
  have hf1 : (S.numericalFrobenius : ℚ) + 1 = 20 := by
    have h1 : (S.numericalFrobenius : ℚ) + 1 = S.numericalConductor := by
      exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
    rw [h1, hc]; norm_num
  have hd : wilfDensity S = 1 / 5 := by
    rw [wilfDensity_eq_numericalLeftCard_div_numericalConductor hS, hn, hc]; norm_num
  exact ⟨hS, hne, he, hm, by rw [hf1, hm]; norm_num, hd,
    one_tenth_lt_wilfDensity_of_embeddingDim_eq_five hS he, by rw [he]; norm_num⟩

end ConcreteRegimeWitnesses

end Papers.arxiv_2107_06752
