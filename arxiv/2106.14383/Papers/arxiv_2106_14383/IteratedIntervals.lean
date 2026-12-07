module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Mohsenipour, "On the infinitary van
   der Waerden Theorem", arXiv:2106.14383 (v1), https://arxiv.org/abs/2106.14383. Original paper
   copyright (c) 2021 Shahram Mohsenipour, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.PNat.Interval
public import Mathlib.Order.Bounds.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Iterated Van der Waerden Intervals and Monochromatic Progression Cubes

This module formalizes the interval notation, additive shift operators, iterated van der Waerden
parameter sequences, iterated interval hierarchy, and monochromatic progression-cube existence
result from Section 1 and the first part of Section 2 of Shahram Mohsenipour, *On the infinitary
van der Waerden Theorem* (`arXiv:2106.14383v3`), under standard Lean axioms:

1. **Positive integer intervals, `1`-based indexing, additive shifts, and `[c]`-colorings**:
   We formalize finite intervals `[a, b]` of positive integers (`posInterval`, `IsPosInterval`),
   `1`-based element indexing `I[i]` (`intervalElem`, `IsPosInterval.intervalElemEquiv`),
   non-negative integer translations `𝕋^b A` on `Set ℤ` (`shiftIntSet`) and `Finset ℕ`
   (`shiftFinset`), the palette `[c] = {1, ..., c}` (`colorPalette`, `colorPaletteEquivFin`), and
   the characterization of the van der Waerden number `W(k, c) = Nat.vanDerWaerden c k` on
   `posInterval 1 N → colorPalette c` (`vanDerWaerden_le_iff_posInterval`,
   `isLeast_vanDerWaerden_posInterval`).
2. **Recursive van der Waerden sequences `W_n, c_n` and iterated intervals `𝓘(I, n, k, c)`**:
   We define `vdwProd`, `vdwSeq`, `colorCountSeq`, and `iterInterval` without conditional branches,
   establishing `W_1 = W(k, c)`, `c_n = c^{W_n ⋯ W_1}`, `W_{n+1} = W(k, c_n)`, the closed-interval
   identity `iterInterval I n k c = posInterval a₀ (a₀ + W_n ⋯ W_1 - 1)` of cardinality
   `W_n ⋯ W_1`, translation equivariance `shiftFinset b (iterInterval I n k c) =
   iterInterval (shiftFinset b I) n k c`, the scaled shift identity and unscaled counterexample for
   the disjoint sub-blocks `J_i` (`iterSubBlock`, `shiftFinset_iterSubBlock`,
   `not_shiftFinset_iterSubBlock_raw_step`), and the containment of unit-shifted sliding windows
   inside `iterInterval I (n + 1) k c` (`shiftFinset_iterInterval_subset_succ`).
3. **Affine progression cubes and monochromatic cubes in iterated intervals**:
   We formalize general and uniform progression cubes over `ℕ` and `ℕ+` (`progCube`,
   `uniformProgCube`, `pnatProgCube`, `pnatUniformProgCube`) and prove
   `exists_mono_cube_in_iterInterval` together with sharpness
   (`not_forall_exists_mono_cube_lt_vdwSeq_one`) and a surjective `2`-coloring instantiation at
   `(k, c, n) = (3, 2, 2)` (`exists_surjective_mono_cube_iterInterval_two_three_two`).

## Main declarations

- `Papers.arxiv_2106_14383.posInterval`, `Papers.arxiv_2106_14383.IsPosInterval`,
  `Papers.arxiv_2106_14383.intervalElem`,
  `Papers.arxiv_2106_14383.IsPosInterval.intervalElemEquiv`,
  `Papers.arxiv_2106_14383.shiftIntSet`, `Papers.arxiv_2106_14383.shiftFinset`,
  `Papers.arxiv_2106_14383.colorPalette`, `Papers.arxiv_2106_14383.colorPaletteEquivFin`,
  `Papers.arxiv_2106_14383.vanDerWaerden_le_iff_posInterval`,
  `Papers.arxiv_2106_14383.isLeast_vanDerWaerden_posInterval`.
- `Papers.arxiv_2106_14383.vdwProd`, `Papers.arxiv_2106_14383.vdwSeq`,
  `Papers.arxiv_2106_14383.colorCountSeq`, `Papers.arxiv_2106_14383.iterInterval`,
  `Papers.arxiv_2106_14383.iterInterval_eq_posInterval`,
  `Papers.arxiv_2106_14383.isPosInterval_iterInterval`,
  `Papers.arxiv_2106_14383.card_iterInterval`,
  `Papers.arxiv_2106_14383.shiftFinset_iterInterval`,
  `Papers.arxiv_2106_14383.exists_isPosInterval_shiftFinset_iterInterval`,
  `Papers.arxiv_2106_14383.iterSubBlock`, `Papers.arxiv_2106_14383.shiftFinset_iterSubBlock`,
  `Papers.arxiv_2106_14383.not_shiftFinset_iterSubBlock_raw_step`,
  `Papers.arxiv_2106_14383.shiftFinset_iterInterval_subset_succ`.
- `Papers.arxiv_2106_14383.progCube`, `Papers.arxiv_2106_14383.uniformProgCube`,
  `Papers.arxiv_2106_14383.pnatProgCube`, `Papers.arxiv_2106_14383.pnatUniformProgCube`,
  `Papers.arxiv_2106_14383.exists_mono_cube_in_iterInterval`,
  `Papers.arxiv_2106_14383.not_forall_exists_mono_cube_lt_vdwSeq_one`,
  `Papers.arxiv_2106_14383.exists_surjective_mono_cube_iterInterval_two_three_two`.

## Source correspondence

Corresponds to `Infinitary_van_der_Waerden.tex`
(`arXiv:2106.14383v3`):
- Section 1 notations and conventions: `posInterval`, `IsPosInterval`, `intervalElem`,
  `IsPosInterval.intervalElemEquiv`, `shiftIntSet`, `shiftFinset`, `colorPalette`,
  `colorPaletteEquivFin`, `vanDerWaerden_le_iff_posInterval`, `isLeast_vanDerWaerden_posInterval`.
- Section 2 recursive parameters and iterated intervals: `vdwProd`, `vdwSeq`, `colorCountSeq`,
  `vdwSeq_one`, `vdwProd_eq_prod`, `colorCountSeq_eq_pow_prod`, `vdwSeq_succ`, `iterInterval`,
  `iterInterval_one`, `iterInterval_succ`, `iterInterval_two`, `iterInterval_eq_posInterval`,
  `isPosInterval_iterInterval`, `card_iterInterval`, `shiftFinset_iterInterval`,
  `exists_isPosInterval_shiftFinset_iterInterval`.
- `\label{first}` (Proposition 2.1): `progCube`, `uniformProgCube`, `pnatProgCube`,
  `pnatUniformProgCube`, `iterSubBlock`, `shiftFinset_iterSubBlock`,
  `not_shiftFinset_iterSubBlock_raw_step`, `shiftFinset_iterInterval_subset_succ`,
  `exists_mono_cube_in_iterInterval`, `not_forall_exists_mono_cube_lt_vdwSeq_one`,
  `exists_surjective_mono_cube_iterInterval_two_three_two`.

## Formalization Notes

In the proof of Proposition 2.1 in `arXiv:2106.14383v3`, the disjoint sub-blocks
are defined by `J_i = 𝕋^{i W_n ⋯ W_1} 𝓘(I, n)` and a later step writes `𝕋^{j d^*} J_{b_1} =
J_{b_{1+j}}` with `b_{1+j} = b_1 + j d^*`, omitting the block-length factor `W_n ⋯ W_1` in the
translation exponent (`not_shiftFinset_iterSubBlock_raw_step`; the scaled identity for `J_i` is
`shiftFinset_iterSubBlock`). Proposition 2.1 itself holds unchanged with the stated step bound
`d_r ≤ W_r` by applying van der Waerden's theorem to the unit-shifted sliding windows
`𝕋^i 𝓘(I, n) ⊆ 𝓘(I, n + 1)` for `0 ≤ i < W_{n+1}` (`shiftFinset_iterInterval_subset_succ`,
`exists_mono_cube_in_iterInterval`).
-/

public section

namespace Papers.arxiv_2106_14383

/-! ### 1. Positive integer intervals, `1`-based indexing, additive shifts, and `[c]`-colorings -/

/-- Closed finite interval `[a, b] = {x ∈ ℕ | a ≤ x ≤ b}` represented as `Finset.Icc a b`. -/
def posInterval (a b : ℕ) : Finset ℕ := Finset.Icc a b

/-- Definitional equality for `posInterval`. -/
theorem posInterval_def (a b : ℕ) : posInterval a b = Finset.Icc a b := by rfl

@[simp, grind =]
theorem mem_posInterval {a b x : ℕ} : x ∈ posInterval a b ↔ a ≤ x ∧ x ≤ b := by
  exact Finset.mem_Icc

/-- Cardinality of `posInterval a b` when `a ≤ b`. -/
theorem card_posInterval {a b : ℕ} (hab : a ≤ b) : (posInterval a b).card = b - a + 1 := by
  rw [posInterval_def, Nat.card_Icc]
  omega

private lemma min'_posInterval {a b : ℕ} (hab : a ≤ b) (hne : (posInterval a b).Nonempty) :
    (posInterval a b).min' hne = a := by
  apply le_antisymm
  · exact Finset.min'_le _ a (mem_posInterval.mpr ⟨le_rfl, hab⟩)
  · exact Finset.le_min' _ _ _ fun _ hx ↦ (mem_posInterval.mp hx).1

private lemma max'_posInterval {a b : ℕ} (hab : a ≤ b) (hne : (posInterval a b).Nonempty) :
    (posInterval a b).max' hne = b := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun _ hx ↦ (mem_posInterval.mp hx).2
  · exact Finset.le_max' _ b (mem_posInterval.mpr ⟨hab, le_rfl⟩)

/-- Predicate stating that `I : Finset ℕ` is a nonempty closed interval `[a, b]` of positive
integers (`1 ≤ a ≤ b`). -/
def IsPosInterval (I : Finset ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = posInterval a b

/-- Definitional equality for `IsPosInterval`. -/
theorem isPosInterval_def (I : Finset ℕ) :
    IsPosInterval I = (∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = posInterval a b) := by rfl

@[simp, grind =]
theorem isPosInterval_iff {I : Finset ℕ} :
    IsPosInterval I ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = posInterval a b := by rfl

/-- `posInterval a b` satisfies `IsPosInterval` whenever `1 ≤ a` and `a ≤ b`. -/
theorem isPosInterval_posInterval {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IsPosInterval (posInterval a b) := by
  exact ⟨a, b, ha, hab, rfl⟩

/-- Every positive integer interval is nonempty. -/
theorem IsPosInterval.nonempty {I : Finset ℕ} (hI : IsPosInterval I) : I.Nonempty := by
  rcases hI with ⟨a, b, _, hab, rfl⟩
  exact ⟨a, mem_posInterval.mpr ⟨le_rfl, hab⟩⟩

/-- Every element of a positive integer interval is at least `1`. -/
theorem IsPosInterval.one_le_of_mem {I : Finset ℕ} (hI : IsPosInterval I) {x : ℕ} (hx : x ∈ I) :
    1 ≤ x := by
  rcases hI with ⟨a, _, ha, _, rfl⟩
  exact le_trans ha (mem_posInterval.mp hx).1

/-- The minimum element of a positive integer interval is at least `1`. -/
theorem IsPosInterval.one_le_min' {I : Finset ℕ} (hI : IsPosInterval I) :
    1 ≤ I.min' hI.nonempty := by
  exact hI.one_le_of_mem (Finset.min'_mem I hI.nonempty)

/-- In a positive integer interval, `min' ≤ max'`. -/
theorem IsPosInterval.min'_le_max' {I : Finset ℕ} (hI : IsPosInterval I) :
    I.min' hI.nonempty ≤ I.max' hI.nonempty := by
  exact Finset.min'_le I (I.max' hI.nonempty) (Finset.max'_mem I hI.nonempty)

/-- Canonical reconstruction of a positive integer interval from its `min'` and `max'`. -/
theorem IsPosInterval.eq_posInterval_min'_max' {I : Finset ℕ} (hI : IsPosInterval I) :
    I = posInterval (I.min' hI.nonempty) (I.max' hI.nonempty) := by
  have hne := hI.nonempty
  rcases hI with ⟨a, b, _, hab, rfl⟩
  rw [min'_posInterval hab hne, max'_posInterval hab hne]

/-- Every positive integer interval has positive cardinality. -/
theorem IsPosInterval.card_pos {I : Finset ℕ} (hI : IsPosInterval I) : 0 < I.card := by
  exact Finset.card_pos.mpr hI.nonempty

/-- Expresses `I.max'` in terms of `I.min'` and `I.card` for a positive integer interval. -/
theorem IsPosInterval.max'_eq {I : Finset ℕ} (hI : IsPosInterval I) :
    I.max' hI.nonempty = I.min' hI.nonempty + I.card - 1 := by
  have hle := hI.min'_le_max'
  have hcard : I.card = I.max' hI.nonempty - I.min' hI.nonempty + 1 := by
    conv_lhs => rw [hI.eq_posInterval_min'_max']
    exact card_posInterval hle
  omega

/-- `1`-based indexing `I[i] = min(I) + i - 1` into a finite set `I : Finset ℕ`, defaulting the
minimum to `0` when `I` is empty. -/
def intervalElem (I : Finset ℕ) (i : ℕ) : ℕ := I.min.untopD 0 + i - 1

/-- Definitional equality for `intervalElem`. -/
theorem intervalElem_def (I : Finset ℕ) (i : ℕ) :
    intervalElem I i = I.min.untopD 0 + i - 1 := by rfl

/-- Evaluation of `intervalElem` on a nonempty interval `posInterval a b` (`a ≤ b`). -/
@[simp, grind =]
theorem intervalElem_posInterval {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    intervalElem (posInterval a b) i = a + i - 1 := by
  have hne : (posInterval a b).Nonempty := ⟨a, mem_posInterval.mpr ⟨le_rfl, hab⟩⟩
  rw [intervalElem_def, ← Finset.coe_min' hne, WithTop.untopD_coe, min'_posInterval hab hne]

/-- For a positive integer interval `I`, `intervalElem I i = I.min' hI.nonempty + i - 1`. -/
theorem IsPosInterval.intervalElem_eq_min'_add_sub_one {I : Finset ℕ} (hI : IsPosInterval I)
    (i : ℕ) : intervalElem I i = I.min' hI.nonempty + i - 1 := by
  rw [intervalElem_def, ← Finset.coe_min' hI.nonempty, WithTop.untopD_coe]

private lemma IsPosInterval.mem_iff_min'_max' {I : Finset ℕ} (hI : IsPosInterval I) {y : ℕ} :
    y ∈ I ↔ I.min' hI.nonempty ≤ y ∧ y ≤ I.max' hI.nonempty := by
  refine ⟨fun hy ↦ ⟨Finset.min'_le I y hy, Finset.le_max' I y hy⟩, fun hy ↦ ?_⟩
  have heq := hI.eq_posInterval_min'_max'
  exact heq.symm ▸ mem_posInterval.mpr hy

/-- For `1 ≤ i ≤ I.card`, `intervalElem I i` belongs to `I`. -/
theorem IsPosInterval.intervalElem_mem {I : Finset ℕ} (hI : IsPosInterval I) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ I.card) : intervalElem I i ∈ I := by
  rw [hI.mem_iff_min'_max', hI.intervalElem_eq_min'_add_sub_one]
  have hmax := hI.max'_eq
  omega

/-- Membership in a positive integer interval `I` is equivalent to being `intervalElem I i` for
some `1 ≤ i ≤ I.card`. -/
theorem IsPosInterval.mem_iff_exists_intervalElem {I : Finset ℕ} (hI : IsPosInterval I) {x : ℕ} :
    x ∈ I ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ I.card ∧ intervalElem I i = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hI.mem_iff_min'_max'.mp hx
    have hmax := hI.max'_eq
    have hpos := hI.card_pos
    refine ⟨x - I.min' hI.nonempty + 1, by omega, by omega, ?_⟩
    rw [hI.intervalElem_eq_min'_add_sub_one]
    omega
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact hI.intervalElem_mem hi1 hi2

/-- Order-preserving bijection between `1`-based indices `{i : ℕ // 1 ≤ i ∧ i ≤ I.card}` and `↥I`
given by `i ↦ I[i]`. -/
def IsPosInterval.intervalElemEquiv {I : Finset ℕ} (hI : IsPosInterval I) :
    {i : ℕ // 1 ≤ i ∧ i ≤ I.card} ≃ ↥I where
  toFun idx := ⟨intervalElem I idx.1, hI.intervalElem_mem idx.2.1 idx.2.2⟩
  invFun x :=
    ⟨(x : ℕ) - I.min' hI.nonempty + 1, by
      have hlo : I.min' hI.nonempty ≤ (x : ℕ) := Finset.min'_le I x.1 x.2
      have hhi : (x : ℕ) ≤ I.max' hI.nonempty := Finset.le_max' I x.1 x.2
      have hmax := hI.max'_eq
      have hpos := hI.card_pos
      exact ⟨by omega, by omega⟩⟩
  left_inv idx := by
    ext
    have hi1 := idx.2.1
    simp only [hI.intervalElem_eq_min'_add_sub_one]
    omega
  right_inv x := by
    ext
    have hx : I.min' hI.nonempty ≤ (x : ℕ) := Finset.min'_le I x.1 x.2
    simp only [hI.intervalElem_eq_min'_add_sub_one]
    omega

@[simp, grind =]
theorem IsPosInterval.coe_intervalElemEquiv_apply {I : Finset ℕ} (hI : IsPosInterval I)
    (idx : {i : ℕ // 1 ≤ i ∧ i ≤ I.card}) :
    (hI.intervalElemEquiv idx : ℕ) = intervalElem I idx.1 := by rfl

@[simp, grind =]
theorem IsPosInterval.coe_intervalElemEquiv_symm_apply {I : Finset ℕ} (hI : IsPosInterval I)
    (x : ↥I) : (hI.intervalElemEquiv.symm x : ℕ) = (x : ℕ) - I.min' hI.nonempty + 1 := by rfl

/-- Additive translation `𝕋^b A = {a + b | a ∈ A}` of an integer set `A : Set ℤ` by `b : ℕ`. -/
def shiftIntSet (b : ℕ) (A : Set ℤ) : Set ℤ := (fun a : ℤ ↦ a + (b : ℤ)) '' A

/-- Definitional equality for `shiftIntSet`. -/
theorem shiftIntSet_def (b : ℕ) (A : Set ℤ) :
    shiftIntSet b A = (fun a : ℤ ↦ a + (b : ℤ)) '' A := by rfl

@[simp, grind =]
theorem mem_shiftIntSet {b : ℕ} {A : Set ℤ} {x : ℤ} :
    x ∈ shiftIntSet b A ↔ ∃ a ∈ A, a + (b : ℤ) = x := by
  exact Set.mem_image _ _ _

@[simp]
theorem shiftIntSet_zero (A : Set ℤ) : shiftIntSet 0 A = A := by
  ext x
  simp

/-- Composition law `𝕋^{b₁} (𝕋^{b₂} A) = 𝕋^{b₂ + b₁} A` for integer-set shifts. -/
theorem shiftIntSet_add (b₁ b₂ : ℕ) (A : Set ℤ) :
    shiftIntSet b₁ (shiftIntSet b₂ A) = shiftIntSet (b₂ + b₁) A := by
  ext x
  simp only [mem_shiftIntSet]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + (b₂ : ℤ), ⟨a, ha, rfl⟩, by omega⟩

/-- Additive translation `𝕋^b I = {a + b | a ∈ I}` of a finite natural-number set `I : Finset ℕ`
by `b : ℕ`. -/
def shiftFinset (b : ℕ) (I : Finset ℕ) : Finset ℕ := I.image (· + b)

/-- Definitional equality for `shiftFinset`. -/
theorem shiftFinset_def (b : ℕ) (I : Finset ℕ) : shiftFinset b I = I.image (· + b) := by rfl

@[simp, grind =]
theorem mem_shiftFinset {b : ℕ} {I : Finset ℕ} {x : ℕ} :
    x ∈ shiftFinset b I ↔ ∃ a ∈ I, a + b = x := by
  exact Finset.mem_image

@[simp]
theorem shiftFinset_zero (I : Finset ℕ) : shiftFinset 0 I = I := by
  ext x
  simp

/-- Composition law `𝕋^{b₁} (𝕋^{b₂} I) = 𝕋^{b₂ + b₁} I` for `Finset ℕ` shifts. -/
theorem shiftFinset_add (b₁ b₂ : ℕ) (I : Finset ℕ) :
    shiftFinset b₁ (shiftFinset b₂ I) = shiftFinset (b₂ + b₁) I := by
  ext x
  simp only [mem_shiftFinset]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + b₂, ⟨a, ha, rfl⟩, by omega⟩

@[simp]
theorem card_shiftFinset (b : ℕ) (I : Finset ℕ) : (shiftFinset b I).card = I.card := by
  exact Finset.card_image_of_injective I (add_left_injective b)

@[simp]
theorem shiftFinset_empty (b : ℕ) : shiftFinset b ∅ = ∅ := by rfl

private lemma shiftFinset_biUnion {α : Type*} (b : ℕ) (s : Finset α) (f : α → Finset ℕ) :
    shiftFinset b (s.biUnion f) = s.biUnion fun x ↦ shiftFinset b (f x) := by
  ext y
  simp only [mem_shiftFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ⟨x, hx, ha⟩, rfl⟩
    exact ⟨x, hx, a, ha, rfl⟩
  · rintro ⟨x, hx, a, ha, rfl⟩
    exact ⟨a, ⟨x, hx, ha⟩, rfl⟩

@[simp]
theorem shiftFinset_posInterval (b x y : ℕ) :
    shiftFinset b (posInterval x y) = posInterval (x + b) (y + b) := by
  ext z
  simp only [mem_shiftFinset, mem_posInterval]
  refine ⟨?_, fun ⟨hxz, hzy⟩ ↦ ⟨z - b, ⟨by omega, by omega⟩, by omega⟩⟩
  rintro ⟨a, ⟨hxa, hay⟩, rfl⟩
  exact ⟨by omega, by omega⟩

/-- Translating a positive integer interval by any `b : ℕ` yields a positive integer interval. -/
theorem IsPosInterval.shiftFinset {I : Finset ℕ} (hI : IsPosInterval I) (b : ℕ) :
    IsPosInterval (Papers.arxiv_2106_14383.shiftFinset b I) := by
  rcases hI with ⟨x, y, hx, hxy, rfl⟩
  rw [shiftFinset_posInterval]
  exact isPosInterval_posInterval (by omega) (by omega)

/-- Compatibility between `shiftFinset` on `Finset ℕ` and `shiftIntSet` on `Set ℤ` under
`Nat.cast : ℕ → ℤ`. -/
theorem coe_int_shiftFinset_eq_shiftIntSet (b : ℕ) (I : Finset ℕ) :
    ((shiftFinset b I : Set ℕ).image (Nat.cast : ℕ → ℤ)) =
      shiftIntSet b ((I : Set ℕ).image (Nat.cast : ℕ → ℤ)) := by
  ext z
  simp only [Set.mem_image, Finset.mem_coe, mem_shiftFinset, mem_shiftIntSet]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, by omega⟩
  · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, rfl⟩, by omega⟩

/-- Shifting a positive integer interval shifts its `min'` by `b`. -/
theorem IsPosInterval.min'_shiftFinset {I : Finset ℕ} (hI : IsPosInterval I) (b : ℕ) :
    (Papers.arxiv_2106_14383.shiftFinset b I).min' (hI.shiftFinset b).nonempty =
      I.min' hI.nonempty + b := by
  have hne := hI.nonempty
  have hne' := (hI.shiftFinset b).nonempty
  rcases hI with ⟨x, y, _, hxy, rfl⟩
  simp only [shiftFinset_posInterval] at hne' ⊢
  rw [min'_posInterval (by omega) hne', min'_posInterval hxy hne]

/-- Shifting a positive integer interval shifts every `1`-based element `I[i]` by `b`. -/
theorem IsPosInterval.intervalElem_shiftFinset {I : Finset ℕ} (hI : IsPosInterval I) (b i : ℕ) :
    intervalElem (Papers.arxiv_2106_14383.shiftFinset b I) i = intervalElem I i + b := by
  have ha := hI.one_le_min'
  rw [(hI.shiftFinset b).intervalElem_eq_min'_add_sub_one, hI.intervalElem_eq_min'_add_sub_one,
    hI.min'_shiftFinset]
  omega

/-- Standard `c`-color palette `[c] = {1, ..., c}` represented as `posInterval 1 c`. -/
def colorPalette (c : ℕ) : Finset ℕ := posInterval 1 c

/-- Definitional equality for `colorPalette`. -/
theorem colorPalette_def (c : ℕ) : colorPalette c = posInterval 1 c := by rfl

@[simp, grind =]
theorem mem_colorPalette {c x : ℕ} : x ∈ colorPalette c ↔ 1 ≤ x ∧ x ≤ c := by
  exact mem_posInterval

@[simp]
theorem card_colorPalette (c : ℕ) : (colorPalette c).card = c := by
  rw [colorPalette_def, posInterval_def, Nat.card_Icc]
  omega

/-- Canonical equivalence `↥(colorPalette c) ≃ Fin c` sending `γ ∈ {1, ..., c}` to `γ - 1`, bridged
through `Nat.finEquivIccOne c`. -/
def colorPaletteEquivFin (c : ℕ) : ↥(colorPalette c) ≃ Fin c :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_colorPalette).trans (Nat.finEquivIccOne c).symm

@[simp, grind =]
theorem val_colorPaletteEquivFin_apply {c : ℕ} (γ : ↥(colorPalette c)) :
    (colorPaletteEquivFin c γ).1 = (γ : ℕ) - 1 := by rfl

@[simp, grind =]
theorem coe_colorPaletteEquivFin_symm_apply {c : ℕ} (j : Fin c) :
    ((colorPaletteEquivFin c).symm j : ℕ) = j.1 + 1 := by rfl

/-- Step-preserving equivalence `Fin N ≃ ↥(posInterval 1 N)` sending `x` to `x + 1`. -/
def posIntervalOneEquiv (N : ℕ) : Fin N ≃ ↥(posInterval 1 N) :=
  (Nat.finEquivIccOne N).trans (Equiv.subtypeEquivRight fun _ ↦ mem_posInterval.symm)

@[simp, grind =]
theorem coe_posIntervalOneEquiv_apply {N : ℕ} (x : Fin N) :
    (posIntervalOneEquiv N x : ℕ) = x.1 + 1 := by rfl

@[simp, grind =]
theorem val_posIntervalOneEquiv_symm_apply {N : ℕ} (y : ↥(posInterval 1 N)) :
    ((posIntervalOneEquiv N).symm y).1 = (y : ℕ) - 1 := by rfl

/-- Characterization of `W(k, c) = Nat.vanDerWaerden c k ≤ N` for `1 ≤ k` in terms of `[c]`-valued
colorings of `[1, N] = posInterval 1 N`. -/
theorem vanDerWaerden_le_iff_posInterval {c k N : ℕ} (hk : 1 ≤ k) :
    Nat.vanDerWaerden c k ≤ N ↔
      ∀ χ : ↥(posInterval 1 N) → ↥(colorPalette c),
        ∃ (a d : ℕ) (γ : ↥(colorPalette c)),
          1 ≤ a ∧ 1 ≤ d ∧
          ∀ j : ℕ, j ≤ k - 1 →
            ∃ hmem : a + j * d ∈ posInterval 1 N, χ ⟨a + j * d, hmem⟩ = γ := by
  rw [Nat.vanDerWaerden_le_iff, Nat.isArithProgRamsey_iff_iccOne]
  refine ⟨fun h χ ↦ ?_, fun h c' ↦ ?_⟩
  · obtain ⟨i, a, d, ha, hd, hprog⟩ :=
      h (fun x ↦ colorPaletteEquivFin c (χ ⟨x.1, mem_posInterval.mpr x.2⟩))
    refine ⟨a, d, (colorPaletteEquivFin c).symm i, ha, hd, fun j hj ↦ ?_⟩
    obtain ⟨hmem, hcol⟩ := hprog j (by omega)
    refine ⟨mem_posInterval.mpr hmem, ?_⟩
    apply (colorPaletteEquivFin c).injective
    rw [Equiv.apply_symm_apply]
    exact hcol
  · obtain ⟨a, d, γ, ha, hd, hprog⟩ :=
      h (fun x ↦ (colorPaletteEquivFin c).symm (c' ⟨x.1, mem_posInterval.mp x.2⟩))
    refine ⟨colorPaletteEquivFin c γ, a, d, ha, hd, fun u hu ↦ ?_⟩
    obtain ⟨hmem, hcol⟩ := hprog u (by omega)
    refine ⟨mem_posInterval.mp hmem, ?_⟩
    apply (colorPaletteEquivFin c).symm.injective
    rw [Equiv.symm_apply_apply]
    exact hcol

/-- `W(k, c) = Nat.vanDerWaerden c k` is the least natural number `N` such that every `[c]`-coloring
of `posInterval 1 N` admits a monochromatic `k`-term arithmetic progression (`1 ≤ k`). -/
theorem isLeast_vanDerWaerden_posInterval {c k : ℕ} (hk : 1 ≤ k) :
    IsLeast
      {N : ℕ | ∀ χ : ↥(posInterval 1 N) → ↥(colorPalette c),
        ∃ (a d : ℕ) (γ : ↥(colorPalette c)),
          1 ≤ a ∧ 1 ≤ d ∧
          ∀ j : ℕ, j ≤ k - 1 →
            ∃ hmem : a + j * d ∈ posInterval 1 N, χ ⟨a + j * d, hmem⟩ = γ}
      (Nat.vanDerWaerden c k) := by
  exact ⟨(vanDerWaerden_le_iff_posInterval hk).mp le_rfl,
    fun _ hN ↦ (vanDerWaerden_le_iff_posInterval hk).mpr hN⟩

/-! ### 2. Recursive parameters `W_n, c_n` and iterated intervals `𝓘(I, n, k, c)` -/

/-- Cumulative van der Waerden product `W_n ⋯ W_1` (`1` at `n = 0`). -/
noncomputable def vdwProd (k c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.vanDerWaerden (c ^ vdwProd k c m) k * vdwProd k c m

/-- Iterated van der Waerden sequence `W_n` (`W_1 = W(k, c)`, `W_{n+1} = W(k, c_n)`, and `1` at
`n = 0`). -/
noncomputable def vdwSeq (k c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.vanDerWaerden (c ^ vdwProd k c m) k

/-- Iterated palette-size sequence `c_n = c^{W_n ⋯ W_1}`. -/
noncomputable def colorCountSeq (k c n : ℕ) : ℕ := c ^ vdwProd k c n

@[simp]
theorem vdwProd_zero (k c : ℕ) : vdwProd k c 0 = 1 := by rfl

@[simp]
theorem vdwSeq_zero (k c : ℕ) : vdwSeq k c 0 = 1 := by rfl

/-- Step recurrence `vdwProd k c (n + 1) = vdwSeq k c (n + 1) * vdwProd k c n`. -/
theorem vdwProd_succ (k c n : ℕ) :
    vdwProd k c (n + 1) = vdwSeq k c (n + 1) * vdwProd k c n := by rfl

/-- Definitional equality for `colorCountSeq`. -/
theorem colorCountSeq_def (k c n : ℕ) : colorCountSeq k c n = c ^ vdwProd k c n := by rfl

/-- Initial value `W_1 = W(k, c) = Nat.vanDerWaerden c k`. -/
@[simp]
theorem vdwSeq_one (k c : ℕ) : vdwSeq k c 1 = Nat.vanDerWaerden c k := by
  change Nat.vanDerWaerden (c ^ 1) k = Nat.vanDerWaerden c k
  rw [pow_one]

@[simp]
theorem vdwProd_one (k c : ℕ) : vdwProd k c 1 = vdwSeq k c 1 := by
  rw [vdwProd_succ, vdwProd_zero, mul_one]

/-- Step recurrence `W_{n+1} = W(k, c_n) = Nat.vanDerWaerden (colorCountSeq k c n) k`. -/
theorem vdwSeq_succ (k c n : ℕ) :
    vdwSeq k c (n + 1) = Nat.vanDerWaerden (colorCountSeq k c n) k := by rfl

/-- Product formula `vdwProd k c n = ∏ i ∈ Finset.Icc 1 n, vdwSeq k c i`. -/
theorem vdwProd_eq_prod (k c n : ℕ) :
    vdwProd k c n = ∏ i ∈ Finset.Icc 1 n, vdwSeq k c i := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotMem, vdwProd_succ, ihm]

/-- Explicit power-of-product formula `c_n = c^{∏_{i=1}^n W_i}`. -/
theorem colorCountSeq_eq_pow_prod (k c n : ℕ) :
    colorCountSeq k c n = c ^ (∏ i ∈ Finset.Icc 1 n, vdwSeq k c i) := by
  rw [colorCountSeq_def, vdwProd_eq_prod]

/-- Lower bound `1 ≤ c_n` whenever `1 ≤ c`. -/
theorem one_le_colorCountSeq {c : ℕ} (hc : 1 ≤ c) (k n : ℕ) : 1 ≤ colorCountSeq k c n := by
  exact Nat.one_le_pow _ _ hc

/-- Lower bound `k ≤ W_n` whenever `1 ≤ c` and `1 ≤ n`. -/
theorem le_vdwSeq {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) (k : ℕ) : k ≤ vdwSeq k c n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [vdwSeq_succ]
    exact Nat.le_vanDerWaerden (one_le_colorCountSeq hc k m) k

/-- Lower bound `2 ≤ W_n` for `2 ≤ k`, `1 ≤ c`, and `1 ≤ n`. -/
theorem two_le_vdwSeq {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    2 ≤ vdwSeq k c n := by
  exact le_trans hk (le_vdwSeq hc hn k)

/-- Lower bound `1 ≤ W_n ⋯ W_1` for `2 ≤ k` and `1 ≤ c` across all `n : ℕ`. -/
theorem one_le_vdwProd {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (n : ℕ) : 1 ≤ vdwProd k c n := by
  induction n with
  | zero => exact le_rfl
  | succ m ihm =>
    rw [vdwProd_succ]
    have hseq : 2 ≤ vdwSeq k c (m + 1) := two_le_vdwSeq hk hc (by omega)
    exact Nat.mul_pos (by omega) ihm

/-- Lower bound `2 ≤ W_n ⋯ W_1` for `2 ≤ k`, `1 ≤ c`, and `1 ≤ n`. -/
theorem two_le_vdwProd {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n) :
    2 ≤ vdwProd k c n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [vdwProd_succ]
    have hseq : 2 ≤ vdwSeq k c (m + 1) := two_le_vdwSeq hk hc (by omega)
    have hprod : 1 ≤ vdwProd k c m := one_le_vdwProd hk hc m
    calc
      2 = 2 * 1 := rfl
      _ ≤ vdwSeq k c (m + 1) * vdwProd k c m := Nat.mul_le_mul hseq hprod

/-- Iterated interval `𝓘(I, n, k, c)` built recursively from a base interval `I` (`∅` at `n = 0`,
`I` at `n = 1`, and the union of `W_{n+1}` translates of `𝓘(I, n, k, c)` by multiples of
`W_n ⋯ W_1` for `n ≥ 1`). -/
noncomputable def iterInterval (I : Finset ℕ) (n k c : ℕ) : Finset ℕ :=
  match n with
  | 0 => ∅
  | 1 => I
  | m + 2 =>
    (Finset.range (vdwSeq k c (m + 2))).biUnion fun i ↦
      shiftFinset (i * vdwProd k c (m + 1)) (iterInterval I (m + 1) k c)

@[simp]
theorem iterInterval_zero (I : Finset ℕ) (k c : ℕ) : iterInterval I 0 k c = ∅ := by rfl

@[simp]
theorem iterInterval_one (I : Finset ℕ) (k c : ℕ) : iterInterval I 1 k c = I := by rfl

/-- Recursive union formula for `iterInterval I (n + 1) k c` when `1 ≤ n`. -/
theorem iterInterval_succ {n : ℕ} (hn : 1 ≤ n) (I : Finset ℕ) (k c : ℕ) :
    iterInterval I (n + 1) k c =
      (Finset.range (vdwSeq k c (n + 1))).biUnion fun i ↦
        shiftFinset (i * vdwProd k c n) (iterInterval I n k c) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Explicit expansion of `iterInterval I 2 k c` as `⋃_{i=0}^{W_2 - 1} 𝕋^{i W_1} I`. -/
theorem iterInterval_two (I : Finset ℕ) (k c : ℕ) :
    iterInterval I 2 k c =
      (Finset.range (vdwSeq k c 2)).biUnion fun i ↦ shiftFinset (i * vdwSeq k c 1) I := by
  rw [iterInterval_succ le_rfl, iterInterval_one, vdwProd_one]

private lemma biUnion_range_posInterval_mul {W L : ℕ} (hW : 1 ≤ W) (hL : 1 ≤ L) (a₀ : ℕ) :
    ((Finset.range W).biUnion fun i ↦ posInterval (a₀ + i * L) (a₀ + L - 1 + i * L)) =
      posInterval a₀ (a₀ + W * L - 1) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_posInterval]
  constructor
  · rintro ⟨i, hi, hlo, hhi⟩
    have hmul : (i + 1) * L ≤ W * L := Nat.mul_le_mul_right L (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    exact ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    let q := (x - a₀) / L
    let r := (x - a₀) % L
    have hdiv : L * q + r = x - a₀ := Nat.div_add_mod (x - a₀) L
    have hr : r < L := Nat.mod_lt (x - a₀) hL
    have hqL : q * L + r = x - a₀ := by rwa [Nat.mul_comm] at hdiv
    have hWL : 1 ≤ W * L := Nat.mul_pos hW hL
    have hq_lt : q < W := by
      by_contra! hWq
      have hle : W * L ≤ q * L := Nat.mul_le_mul_right L hWq
      omega
    exact ⟨q, hq_lt, by omega, by omega⟩

/-- Closed-interval formula for `iterInterval I n k c`: when `2 ≤ k`, `1 ≤ c`, `1 ≤ n`, `I` is a
positive integer interval, and `I.card = W_1`, `iterInterval I n k c` equals
`posInterval (I.min' _) (I.min' _ + W_n ⋯ W_1 - 1)`. -/
theorem iterInterval_eq_posInterval {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1) :
    iterInterval I n k c =
      posInterval (I.min' hI.nonempty) (I.min' hI.nonempty + vdwProd k c n - 1) := by
  refine Nat.le_induction ?_ ?_ n hn
  · rw [iterInterval_one, vdwProd_one, ← hcard, ← hI.max'_eq]
    exact hI.eq_posInterval_min'_max'
  · intro m hm ihm
    rw [iterInterval_succ hm, ihm]
    have hW : 1 ≤ vdwSeq k c (m + 1) := by
      have := two_le_vdwSeq hk hc (show 1 ≤ m + 1 by omega)
      omega
    have hL : 1 ≤ vdwProd k c m := one_le_vdwProd hk hc m
    calc
      ((Finset.range (vdwSeq k c (m + 1))).biUnion fun i ↦
          shiftFinset (i * vdwProd k c m)
            (posInterval (I.min' hI.nonempty) (I.min' hI.nonempty + vdwProd k c m - 1))) =
        (Finset.range (vdwSeq k c (m + 1))).biUnion fun i ↦
          posInterval (I.min' hI.nonempty + i * vdwProd k c m)
            (I.min' hI.nonempty + vdwProd k c m - 1 + i * vdwProd k c m) := by
        simp only [shiftFinset_posInterval]
      _ = posInterval (I.min' hI.nonempty)
            (I.min' hI.nonempty + vdwProd k c (m + 1) - 1) := by
        rw [vdwProd_succ]
        exact biUnion_range_posInterval_mul hW hL (I.min' hI.nonempty)

/-- When `2 ≤ k`, `1 ≤ c`, `1 ≤ n`, `IsPosInterval I`, and `I.card = W_1`, `iterInterval I n k c`
is itself a positive integer interval. -/
theorem isPosInterval_iterInterval {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1) :
    IsPosInterval (iterInterval I n k c) := by
  rw [iterInterval_eq_posInterval hk hc hn hI hcard]
  have ha := hI.one_le_min'
  have hL := two_le_vdwProd hk hc hn
  exact isPosInterval_posInterval ha (by omega)

/-- Exact cardinality `(iterInterval I n k c).card = W_n ⋯ W_1` under the standing interval
hypotheses. -/
theorem card_iterInterval {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1) :
    (iterInterval I n k c).card = vdwProd k c n := by
  rw [iterInterval_eq_posInterval hk hc hn hI hcard]
  have hL := two_le_vdwProd hk hc hn
  rw [card_posInterval (by omega)]
  omega

/-- Translation equivariance `𝕋^b 𝓘(I, n, k, c) = 𝓘(𝕋^b I, n, k, c)` for all `b, I, n, k, c`. -/
theorem shiftFinset_iterInterval (b : ℕ) (I : Finset ℕ) (n k c : ℕ) :
    shiftFinset b (iterInterval I n k c) = iterInterval (shiftFinset b I) n k c := by
  induction n with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ r =>
      simp only [iterInterval_succ (Nat.succ_pos r), shiftFinset_biUnion]
      refine Finset.biUnion_congr rfl fun i _ ↦ ?_
      rw [← ihm, shiftFinset_add, shiftFinset_add, Nat.add_comm]

/-- Every translate `𝕋^b 𝓘(I, n, k, c)` of an iterated interval with `IsPosInterval I` and
`I.card = W_1` has the form `𝓘(J, n, k, c)` for a positive integer interval `J` (`J = 𝕋^b I`) with
`J.card = W_1`. -/
theorem exists_isPosInterval_shiftFinset_iterInterval {I : Finset ℕ} {k c : ℕ} (b : ℕ)
    (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1) (n : ℕ) :
    ∃ J : Finset ℕ, IsPosInterval J ∧ J.card = vdwSeq k c 1 ∧
      shiftFinset b (iterInterval I n k c) = iterInterval J n k c := by
  exact ⟨shiftFinset b I, hI.shiftFinset b, by rw [card_shiftFinset, hcard],
    shiftFinset_iterInterval b I n k c⟩

/-- The `i`-th disjoint sub-block `J_i = 𝕋^{i W_n ⋯ W_1} 𝓘(I, n, k, c)` in the decomposition of
`𝓘(I, n + 1, k, c)`. -/
noncomputable def iterSubBlock (I : Finset ℕ) (n k c i : ℕ) : Finset ℕ :=
  shiftFinset (i * vdwProd k c n) (iterInterval I n k c)

/-- Definitional equality for `iterSubBlock`. -/
theorem iterSubBlock_def (I : Finset ℕ) (n k c i : ℕ) :
    iterSubBlock I n k c i = shiftFinset (i * vdwProd k c n) (iterInterval I n k c) := by rfl

/-- Scaled translation identity `𝕋^{j d^* W_n ⋯ W_1} J_{b₁} = J_{b₁ + j d^*}` for disjoint
sub-blocks `J_i = iterSubBlock I n k c i`. -/
theorem shiftFinset_iterSubBlock (I : Finset ℕ) (n k c b₁ j dStar : ℕ) :
    shiftFinset (j * dStar * vdwProd k c n) (iterSubBlock I n k c b₁) =
      iterSubBlock I n k c (b₁ + j * dStar) := by
  rw [iterSubBlock_def, iterSubBlock_def, shiftFinset_add, ← Nat.add_mul]

/-- Concrete standing-assumption witness (`k = 2, c = 2, n = 1, I = [1, 3]`, where `|I| = 3 = W_1`
and `b₁ = 0, j = 1, d^* = 1` with `b₁ + j d^* = 1 < W_2`) showing that the unscaled translation
`𝕋^{j d^*} J_{b₁}` does not equal `J_{b₁ + j d^*}` because `W_1 = 3 > 1`. -/
theorem not_shiftFinset_iterSubBlock_raw_step :
    IsPosInterval (posInterval 1 3) ∧
    (posInterval 1 3).card = vdwSeq 2 2 1 ∧
    shiftFinset (1 * 1) (iterSubBlock (posInterval 1 3) 1 2 2 0) ≠
      iterSubBlock (posInterval 1 3) 1 2 2 (0 + 1 * 1) := by
  refine ⟨isPosInterval_posInterval le_rfl (by omega), ?_, ?_⟩
  · rw [card_posInterval (by omega), vdwSeq_one, Nat.vanDerWaerden_two_two]
  · intro heq
    have hmem : 2 ∈ shiftFinset (1 * 1) (iterSubBlock (posInterval 1 3) 1 2 2 0) := by
      simp [iterSubBlock_def]
    rw [heq] at hmem
    simp [iterSubBlock_def, Nat.vanDerWaerden_two_two] at hmem

/-- Every unit-shifted sliding window `𝕋^i 𝓘(I, n, k, c)` with `i < W_{n+1}` is contained in
`𝓘(I, n + 1, k, c)` because `i + W_n ⋯ W_1 - 1 ≤ W_{n+1} W_n ⋯ W_1 - 1` whenever `1 ≤ W_n ⋯ W_1`. -/
theorem shiftFinset_iterInterval_subset_succ {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1)
    {i : ℕ} (hi : i < vdwSeq k c (n + 1)) :
    shiftFinset i (iterInterval I n k c) ⊆ iterInterval I (n + 1) k c := by
  rw [iterInterval_eq_posInterval hk hc hn hI hcard,
    iterInterval_eq_posInterval hk hc (by omega) hI hcard, shiftFinset_posInterval, vdwProd_succ]
  intro x hx
  rw [mem_posInterval] at hx ⊢
  have hL : 1 ≤ vdwProd k c n := one_le_vdwProd hk hc n
  have himul : i ≤ (vdwSeq k c (n + 1) - 1) * vdwProd k c n := by
    calc
      i = i * 1 := (mul_one i).symm
      _ ≤ (vdwSeq k c (n + 1) - 1) * vdwProd k c n := Nat.mul_le_mul (by omega) hL
  have hsum : (vdwSeq k c (n + 1) - 1) * vdwProd k c n + vdwProd k c n =
      vdwSeq k c (n + 1) * vdwProd k c n := by
    have h1 : (vdwSeq k c (n + 1) - 1 + 1) * vdwProd k c n =
        (vdwSeq k c (n + 1) - 1) * vdwProd k c n + vdwProd k c n := by
      rw [Nat.add_mul, one_mul]
    rw [← h1, Nat.sub_add_cancel (by omega)]
  omega

/-- Unscaled translation composition `𝕋^{j d^*} (𝕋^{b₁} 𝓘(I, n, k, c)) =
𝕋^{b₁ + j d^*} 𝓘(I, n, k, c)` on unit-shifted sliding windows. -/
theorem shiftFinset_shiftFinset_iterInterval (I : Finset ℕ) (n k c b₁ j dStar : ℕ) :
    shiftFinset (j * dStar) (shiftFinset b₁ (iterInterval I n k c)) =
      shiftFinset (b₁ + j * dStar) (iterInterval I n k c) := by
  exact shiftFinset_add (j * dStar) b₁ (iterInterval I n k c)

/-! ### 3. Affine progression cubes and Proposition 2.1 -/

/-- General `n`-dimensional affine progression cube
`{a + ∑_{r=1}^n j_r d_r | ∀ r ∈ [1, n], j_r < k_r}` in `ℕ`. -/
def progCube (n a : ℕ) (d k : ℕ → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun r : ↥(Finset.Icc 1 n) ↦ Finset.range (k r.1)).image
    fun j ↦ a + ∑ r : ↥(Finset.Icc 1 n), j r * d r.1

/-- Definitional equality for `progCube`. -/
theorem progCube_def (n a : ℕ) (d k : ℕ → ℕ) :
    progCube n a d k =
      (Fintype.piFinset fun r : ↥(Finset.Icc 1 n) ↦ Finset.range (k r.1)).image
        fun j ↦ a + ∑ r : ↥(Finset.Icc 1 n), j r * d r.1 := by rfl

@[simp, grind =]
theorem mem_progCube_iff {n a : ℕ} {d k : ℕ → ℕ} {x : ℕ} :
    x ∈ progCube n a d k ↔
      ∃ j : ℕ → ℕ, (∀ r, 1 ≤ r → r ≤ n → j r < k r) ∧
        a + ∑ r ∈ Finset.Icc 1 n, j r * d r = x := by
  simp only [progCube_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨j₀, hj₀, rfl⟩
    let j : ℕ → ℕ := fun r ↦ if hr : 1 ≤ r ∧ r ≤ n then j₀ ⟨r, Finset.mem_Icc.mpr hr⟩ else 0
    refine ⟨j, fun r hr1 hrn ↦ ?_, ?_⟩
    · simpa [j, hr1, hrn] using hj₀ ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrn⟩⟩
    · congr 1
      rw [← Finset.sum_attach (Finset.Icc 1 n) (fun r ↦ j r * d r), ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp r.2
      simp [j, hr1, hrn]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨fun r ↦ j r.1, fun r ↦ ?_, ?_⟩
    · obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp r.2
      exact hj r.1 hr1 hrn
    · congr 1
      rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 1 n) (fun r ↦ j r * d r)]

/-- Equivalent `≤ k_r - 1` coordinate characterization of `progCube` when `1 ≤ k_r` on `[1, n]`. -/
theorem mem_progCube_iff_le_sub_one {n a : ℕ} {d k : ℕ → ℕ}
    (hk : ∀ r, 1 ≤ r → r ≤ n → 1 ≤ k r) {x : ℕ} :
    x ∈ progCube n a d k ↔
      ∃ j : ℕ → ℕ, (∀ r, 1 ≤ r → r ≤ n → j r ≤ k r - 1) ∧
        a + ∑ r ∈ Finset.Icc 1 n, j r * d r = x := by
  rw [mem_progCube_iff]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hr1 hrn ↦ ?_, hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hr1 hrn ↦ ?_, hx⟩⟩
  · have := hj r hr1 hrn
    omega
  · have := hj r hr1 hrn
    have := hk r hr1 hrn
    omega

/-- The base point `a` belongs to `progCube n a d k` whenever `1 ≤ k r` for `1 ≤ r ≤ n`. -/
theorem self_mem_progCube {n a : ℕ} {d k : ℕ → ℕ} (hk : ∀ r, 1 ≤ r → r ≤ n → 1 ≤ k r) :
    a ∈ progCube n a d k := by
  rw [mem_progCube_iff]
  exact ⟨fun _ ↦ 0, fun r hr1 hrn ↦ hk r hr1 hrn, by simp⟩

/-- Every element of `progCube n a d k` is at least `a`. -/
theorem le_of_mem_progCube {n a : ℕ} {d k : ℕ → ℕ} {x : ℕ} (hx : x ∈ progCube n a d k) :
    a ≤ x := by
  obtain ⟨_, _, rfl⟩ := mem_progCube_iff.mp hx
  exact Nat.le_add_right a _

/-- Dimension monotonicity `progCube m a d k ⊆ progCube n a d k` for `m ≤ n` when `1 ≤ k r` on
`(m, n]`. -/
theorem progCube_subset_of_le {m n a : ℕ} {d k : ℕ → ℕ} (hmn : m ≤ n)
    (hk : ∀ r, m < r → r ≤ n → 1 ≤ k r) :
    progCube m a d k ⊆ progCube n a d k := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_progCube_iff.mp hx
  rw [mem_progCube_iff]
  let j' : ℕ → ℕ := fun r ↦ if r ≤ m then j r else 0
  refine ⟨j', fun r hr1 hrn ↦ ?_, ?_⟩
  · by_cases hrm : r ≤ m
    · simpa [j', hrm] using hj r hr1 hrm
    · have hkpos := hk r (by omega) hrn
      simp only [j', hrm, ↓reduceIte]
      omega
  · congr 1
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
    have hsum1 : ∑ r ∈ Finset.Icc 1 m, j' r * d r = ∑ r ∈ Finset.Icc 1 m, j r * d r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      simp [j', hrm]
    rw [← hsum1]
    refine (Finset.sum_subset hsub fun r hrn hrm ↦ ?_).symm
    have hnot : ¬ r ≤ m := by
      intro hle
      exact hrm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrn).1, hle⟩)
    simp [j', hnot]

/-- Congruence of `progCube n a d k` when `d` and `k` agree on `1 ≤ r ≤ n`. -/
theorem progCube_congr {n a : ℕ} {d₁ d₂ k₁ k₂ : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ n → d₁ r = d₂ r)
    (hk : ∀ r, 1 ≤ r → r ≤ n → k₁ r = k₂ r) :
    progCube n a d₁ k₁ = progCube n a d₂ k₂ := by
  ext x
  simp only [mem_progCube_iff]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hr1 hrn ↦ hk r hr1 hrn ▸ hj r hr1 hrn, ?_⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hr1 hrn ↦ (hk r hr1 hrn).symm ▸ hj r hr1 hrn, ?_⟩⟩
  · rw [← hx]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    rw [hd r hr1 hrn]
  · rw [← hx]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    rw [hd r hr1 hrn]

/-- Recursive decomposition of `progCube (n + 1) a d k` into `k (n + 1)` translates of
`progCube n a d k` by `jLast * d (n + 1)`. -/
theorem progCube_succ_eq_biUnion (n a : ℕ) (d k : ℕ → ℕ) :
    progCube (n + 1) a d k =
      (Finset.range (k (n + 1))).biUnion fun jLast ↦
        shiftFinset (jLast * d (n + 1)) (progCube n a d k) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shiftFinset, mem_progCube_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j (n + 1), hj (n + 1) (by omega) le_rfl,
      a + ∑ r ∈ Finset.Icc 1 n, j r * d r,
      ⟨j, fun r hr1 hrn ↦ hj r hr1 (by omega), rfl⟩, ?_⟩
    rw [hIcc, Finset.sum_insert hnotMem]
    omega
  · rintro ⟨jLast, hjLast, y, ⟨j₀, hj₀, rfl⟩, rfl⟩
    let j : ℕ → ℕ := Function.update j₀ (n + 1) jLast
    refine ⟨j, fun r hr1 hrn ↦ ?_, ?_⟩
    · by_cases hr : r = n + 1
      · subst hr
        simpa [j] using hjLast
      · simpa [j, hr] using hj₀ r hr1 (by omega)
    · rw [hIcc, Finset.sum_insert hnotMem]
      have hsum : ∑ r ∈ Finset.Icc 1 n, j r * d r = ∑ r ∈ Finset.Icc 1 n, j₀ r * d r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_ne : r ≠ n + 1 := by
          have := (Finset.mem_Icc.mp hr).2
          omega
        simp [j, hr_ne]
      have htop : j (n + 1) = jLast := by simp [j]
      rw [hsum, htop]
      omega

/-- Uniform-length `n`-dimensional affine progression cube
`{a + ∑_{r=1}^n j_r d_r | ∀ r ∈ [1, n], j_r < k}` in `ℕ`. -/
def uniformProgCube (n a k : ℕ) (d : ℕ → ℕ) : Finset ℕ := progCube n a d (fun _ ↦ k)

/-- Definitional equality for `uniformProgCube`. -/
theorem uniformProgCube_def (n a k : ℕ) (d : ℕ → ℕ) :
    uniformProgCube n a k d = progCube n a d (fun _ ↦ k) := by rfl

@[simp, grind =]
theorem mem_uniformProgCube_iff {n a k : ℕ} {d : ℕ → ℕ} {x : ℕ} :
    x ∈ uniformProgCube n a k d ↔
      ∃ j : ℕ → ℕ, (∀ r, 1 ≤ r → r ≤ n → j r < k) ∧
        a + ∑ r ∈ Finset.Icc 1 n, j r * d r = x := by
  exact mem_progCube_iff

/-- Equivalent `≤ k - 1` coordinate characterization of `uniformProgCube` when `1 ≤ k`. -/
theorem mem_uniformProgCube_iff_le_sub_one {n a k : ℕ} (hk : 1 ≤ k) {d : ℕ → ℕ} {x : ℕ} :
    x ∈ uniformProgCube n a k d ↔
      ∃ j : ℕ → ℕ, (∀ r, 1 ≤ r → r ≤ n → j r ≤ k - 1) ∧
        a + ∑ r ∈ Finset.Icc 1 n, j r * d r = x := by
  exact mem_progCube_iff_le_sub_one fun _ _ _ ↦ hk

/-- For `1 ≤ k`, the base point `a` belongs to `uniformProgCube n a k d`. -/
theorem self_mem_uniformProgCube {n a k : ℕ} (hk : 1 ≤ k) (d : ℕ → ℕ) :
    a ∈ uniformProgCube n a k d := by
  exact self_mem_progCube fun _ _ _ ↦ hk

/-- Dimension monotonicity `uniformProgCube m a k d ⊆ uniformProgCube n a k d` for `1 ≤ k` and
`m ≤ n`. -/
theorem uniformProgCube_subset_of_le {m n a k : ℕ} (hk : 1 ≤ k) (hmn : m ≤ n) (d : ℕ → ℕ) :
    uniformProgCube m a k d ⊆ uniformProgCube n a k d := by
  exact progCube_subset_of_le hmn fun _ _ _ ↦ hk

/-- Congruence of `uniformProgCube n a k d` when the step functions agree on `1 ≤ r ≤ n`. -/
theorem uniformProgCube_congr {n a k : ℕ} {d₁ d₂ : ℕ → ℕ}
    (hd : ∀ r, 1 ≤ r → r ≤ n → d₁ r = d₂ r) :
    uniformProgCube n a k d₁ = uniformProgCube n a k d₂ := by
  exact progCube_congr hd fun _ _ _ ↦ rfl

/-- Recursive decomposition of `uniformProgCube (n + 1) a k d` into `k` translates of
`uniformProgCube n a k d` by `jLast * d (n + 1)`. -/
theorem uniformProgCube_succ_eq_biUnion (n a k : ℕ) (d : ℕ → ℕ) :
    uniformProgCube (n + 1) a k d =
      (Finset.range k).biUnion fun jLast ↦
        shiftFinset (jLast * d (n + 1)) (uniformProgCube n a k d) := by
  exact progCube_succ_eq_biUnion n a d (fun _ ↦ k)

/-- General `n`-dimensional affine progression cube in `ℕ+` parameterized by `n, a : ℕ+`,
positive steps `d : ℕ+ → ℕ+`, and target lengths `k : ℕ+ → ℕ`. -/
def pnatProgCube (n a : ℕ+) (d : ℕ+ → ℕ+) (k : ℕ+ → ℕ) : Finset ℕ+ :=
  (Fintype.piFinset fun r : ↥(Finset.Icc (1 : ℕ+) n) ↦ Finset.range (k r.1)).image
    fun j ↦ ((a : ℕ) + ∑ r : ↥(Finset.Icc (1 : ℕ+) n), j r * (d r.1 : ℕ)).toPNat'

/-- Definitional equality for `pnatProgCube`. -/
theorem pnatProgCube_def (n a : ℕ+) (d : ℕ+ → ℕ+) (k : ℕ+ → ℕ) :
    pnatProgCube n a d k =
      (Fintype.piFinset fun r : ↥(Finset.Icc (1 : ℕ+) n) ↦ Finset.range (k r.1)).image
        fun j ↦ ((a : ℕ) + ∑ r : ↥(Finset.Icc (1 : ℕ+) n), j r * (d r.1 : ℕ)).toPNat' := by rfl

private lemma coe_toPNat'_add_pos {m : ℕ} (a : ℕ+) :
    (((a : ℕ) + m).toPNat' : ℕ) = (a : ℕ) + m := by
  have hpos : 0 < (a : ℕ) + m := Nat.add_pos_left a.pos m
  simp [Nat.toPNat'_coe, hpos]

private lemma pnat_one_le (q : ℕ+) : (1 : ℕ+) ≤ q := (PNat.coe_le_coe 1 q).mp q.pos

@[simp, grind =]
theorem mem_pnatProgCube_iff {n a : ℕ+} {d : ℕ+ → ℕ+} {k : ℕ+ → ℕ} {x : ℕ+} :
    x ∈ pnatProgCube n a d k ↔
      ∃ j : ℕ+ → ℕ, (∀ r : ℕ+, r ≤ n → j r < k r) ∧
        (x : ℕ) = (a : ℕ) + ∑ r ∈ Finset.Icc (1 : ℕ+) n, j r * (d r : ℕ) := by
  rw [pnatProgCube_def, Finset.mem_image]
  constructor
  · rintro ⟨j₀, hj₀, hval⟩
    have hj₀' : ∀ r : ↥(Finset.Icc (1 : ℕ+) n), j₀ r < k r.1 := by
      intro r
      exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hj₀ r)
    let j : ℕ+ → ℕ := fun r ↦
      if hr : r ≤ n then j₀ ⟨r, Finset.mem_Icc.mpr ⟨pnat_one_le r, hr⟩⟩ else 0
    refine ⟨j, fun r hrn ↦ ?_, ?_⟩
    · simpa [j, hrn] using hj₀' ⟨r, Finset.mem_Icc.mpr ⟨pnat_one_le r, hrn⟩⟩
    · have hval' : (a : ℕ) + ∑ r : ↥(Finset.Icc (1 : ℕ+) n), j₀ r * (d r.1 : ℕ) = (x : ℕ) := by
        have hc := congrArg PNat.val hval
        rwa [coe_toPNat'_add_pos a] at hc
      rw [← hval']
      congr 1
      rw [← Finset.sum_attach (Finset.Icc (1 : ℕ+) n) (fun r ↦ j r * (d r : ℕ)),
        ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrn : r.1 ≤ n := (Finset.mem_Icc.mp r.2).2
      simp [j, hrn]
  · rintro ⟨j, hj, hval⟩
    refine ⟨fun r ↦ j r.1, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun r ↦
        Finset.mem_range.mpr (hj r.1 (Finset.mem_Icc.mp r.2).2)
    · apply PNat.eq
      rw [coe_toPNat'_add_pos a, hval]
      congr 1
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.Icc (1 : ℕ+) n) (fun r ↦ j r * (d r : ℕ))]

/-- Equivalent `≤ k r - 1` coordinate characterization of `pnatProgCube` when `1 ≤ k r` for
`r ≤ n`. -/
theorem mem_pnatProgCube_iff_le_sub_one {n a : ℕ+} {d : ℕ+ → ℕ+} {k : ℕ+ → ℕ}
    (hk : ∀ r : ℕ+, r ≤ n → 1 ≤ k r) {x : ℕ+} :
    x ∈ pnatProgCube n a d k ↔
      ∃ j : ℕ+ → ℕ, (∀ r : ℕ+, r ≤ n → j r ≤ k r - 1) ∧
        (x : ℕ) = (a : ℕ) + ∑ r ∈ Finset.Icc (1 : ℕ+) n, j r * (d r : ℕ) := by
  rw [mem_pnatProgCube_iff]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hrn ↦ ?_, hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, fun r hrn ↦ ?_, hx⟩⟩
  · have := hj r hrn
    omega
  · have := hj r hrn
    have := hk r hrn
    omega

private lemma toPNat'_eq_mk {r : ℕ} (hr : 1 ≤ r) : r.toPNat' = (⟨r, hr⟩ : ℕ+) := by
  apply PNat.eq
  simp [Nat.toPNat'_coe, show 0 < r by omega]

/-- Bridge between `pnatProgCube` and `progCube` for arbitrary `ℕ`-indexed extensions `dNat` and
`kNat` agreeing with `d` and `k` on `{r : ℕ+ | r ≤ n}`. -/
theorem mem_pnatProgCube_iff_coe_mem_progCube_of_eq {n a : ℕ+} {d : ℕ+ → ℕ+} {k : ℕ+ → ℕ}
    {dNat kNat : ℕ → ℕ} (hd : ∀ r : ℕ+, r ≤ n → dNat r = d r)
    (hk : ∀ r : ℕ+, r ≤ n → kNat r = k r) {x : ℕ+} :
    x ∈ pnatProgCube n a d k ↔ (x : ℕ) ∈ progCube n a dNat kNat := by
  rw [mem_pnatProgCube_iff, mem_progCube_iff]
  constructor
  · rintro ⟨j, hj, hx⟩
    refine ⟨fun r ↦ j r.toPNat', fun r hr1 hrn ↦ ?_, ?_⟩
    · let rp : ℕ+ := ⟨r, hr1⟩
      have hrp : rp ≤ n := hrn
      have hk_eq : kNat r = k rp := hk rp hrp
      dsimp only
      rw [toPNat'_eq_mk hr1, hk_eq]
      exact hj rp hrp
    · rw [hx]
      congr 1
      refine Finset.sum_bij (fun (r : ℕ) _ ↦ r.toPNat') ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
        rw [Finset.mem_Icc, toPNat'_eq_mk hr1]
        exact ⟨pnat_one_le _, hrn⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : 1 ≤ r₁ := (Finset.mem_Icc.mp hr₁).1
        have h2 : 1 ≤ r₂ := (Finset.mem_Icc.mp hr₂).1
        rw [toPNat'_eq_mk h1, toPNat'_eq_mk h2] at heq
        exact congrArg PNat.val heq
      · intro rp hrp
        refine ⟨(rp : ℕ), Finset.mem_Icc.mpr ⟨rp.pos, (Finset.mem_Icc.mp hrp).2⟩, ?_⟩
        exact PNat.succPNat_natPred rp
      · intro r hr
        obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
        let rp : ℕ+ := ⟨r, hr1⟩
        have hrp : rp ≤ n := hrn
        have hd_eq : dNat r = (d rp : ℕ) := hd rp hrp
        dsimp only
        rw [toPNat'_eq_mk hr1, hd_eq]
  · rintro ⟨j, hj, hx⟩
    refine ⟨fun r ↦ j r, fun r hrn ↦ ?_, ?_⟩
    · rw [← hk r hrn]
      exact hj r r.pos hrn
    · rw [← hx]
      congr 1
      symm
      refine Finset.sum_bij (fun (rp : ℕ+) _ ↦ (rp : ℕ)) ?_ ?_ ?_ ?_
      · intro rp hrp
        exact Finset.mem_Icc.mpr ⟨rp.pos, (Finset.mem_Icc.mp hrp).2⟩
      · intro rp₁ _ rp₂ _ heq
        exact PNat.eq heq
      · intro r hr
        obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
        exact ⟨(⟨r, hr1⟩ : ℕ+), Finset.mem_Icc.mpr ⟨pnat_one_le _, hrn⟩, rfl⟩
      · intro rp hrp
        have hrn : rp ≤ n := (Finset.mem_Icc.mp hrp).2
        dsimp only
        rw [hd rp hrn]

/-- Canonical bridge equivalence between membership in `pnatProgCube` and membership of `(x : ℕ)`
in `progCube` via `Nat.toPNat'`. -/
theorem mem_pnatProgCube_iff_coe_mem_progCube {n a : ℕ+} {d : ℕ+ → ℕ+} {k : ℕ+ → ℕ} {x : ℕ+} :
    x ∈ pnatProgCube n a d k ↔
      (x : ℕ) ∈ progCube n a (fun r ↦ d r.toPNat') (fun r ↦ k r.toPNat') := by
  refine mem_pnatProgCube_iff_coe_mem_progCube_of_eq (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · have htop : (r : ℕ).toPNat' = r := PNat.succPNat_natPred r
    rw [htop]
  · have htop : (r : ℕ).toPNat' = r := PNat.succPNat_natPred r
    rw [htop]

/-- Coercion of any member of `pnatProgCube` belongs to the corresponding `progCube`. -/
theorem coe_mem_progCube_of_mem_pnatProgCube {n a : ℕ+} {d : ℕ+ → ℕ+} {k : ℕ+ → ℕ} {x : ℕ+}
    (hx : x ∈ pnatProgCube n a d k) :
    (x : ℕ) ∈ progCube n a (fun r ↦ d r.toPNat') (fun r ↦ k r.toPNat') := by
  exact mem_pnatProgCube_iff_coe_mem_progCube.mp hx

/-- Uniform-length `n`-dimensional affine progression cube in `ℕ+`. -/
def pnatUniformProgCube (n a : ℕ+) (k : ℕ) (d : ℕ+ → ℕ+) : Finset ℕ+ :=
  pnatProgCube n a d (fun _ ↦ k)

/-- Definitional equality for `pnatUniformProgCube`. -/
theorem pnatUniformProgCube_def (n a : ℕ+) (k : ℕ) (d : ℕ+ → ℕ+) :
    pnatUniformProgCube n a k d = pnatProgCube n a d (fun _ ↦ k) := by rfl

@[simp, grind =]
theorem mem_pnatUniformProgCube_iff {n a : ℕ+} {k : ℕ} {d : ℕ+ → ℕ+} {x : ℕ+} :
    x ∈ pnatUniformProgCube n a k d ↔
      ∃ j : ℕ+ → ℕ, (∀ r : ℕ+, r ≤ n → j r < k) ∧
        (x : ℕ) = (a : ℕ) + ∑ r ∈ Finset.Icc (1 : ℕ+) n, j r * (d r : ℕ) := by
  exact mem_pnatProgCube_iff

/-- Equivalent `≤ k - 1` coordinate characterization of `pnatUniformProgCube` when `1 ≤ k`. -/
theorem mem_pnatUniformProgCube_iff_le_sub_one {n a : ℕ+} {k : ℕ} (hk : 1 ≤ k) {d : ℕ+ → ℕ+}
    {x : ℕ+} :
    x ∈ pnatUniformProgCube n a k d ↔
      ∃ j : ℕ+ → ℕ, (∀ r : ℕ+, r ≤ n → j r ≤ k - 1) ∧
        (x : ℕ) = (a : ℕ) + ∑ r ∈ Finset.Icc (1 : ℕ+) n, j r * (d r : ℕ) := by
  exact mem_pnatProgCube_iff_le_sub_one fun _ _ ↦ hk

/-- Bridge between `pnatUniformProgCube` and `uniformProgCube` via `Nat.toPNat'`. -/
theorem mem_pnatUniformProgCube_iff_coe_mem_uniformProgCube {n a : ℕ+} {k : ℕ} {d : ℕ+ → ℕ+}
    {x : ℕ+} :
    x ∈ pnatUniformProgCube n a k d ↔
      (x : ℕ) ∈ uniformProgCube n a k (fun r ↦ d r.toPNat') := by
  exact mem_pnatProgCube_iff_coe_mem_progCube

private lemma exists_mono_cube_in_iterInterval_one {k c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1)
    (χ : ↥(iterInterval I 1 k c) → ↥(colorPalette c)) :
    ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ a ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 1 → 1 ≤ d r ∧ d r ≤ vdwSeq k c r) ∧
      ∃ hsub : uniformProgCube 1 a k d ⊆ iterInterval I 1 k c,
        ∀ (x : ℕ) (hx : x ∈ uniformProgCube 1 a k d), χ ⟨x, hsub hx⟩ = γ := by
  let a₀ := I.min' hI.nonempty
  let W₁ := Nat.vanDerWaerden c k
  have ha₀ : 1 ≤ a₀ := hI.one_le_min'
  have hI_eq : iterInterval I 1 k c = posInterval a₀ (a₀ + W₁ - 1) := by
    simpa [a₀, W₁] using iterInterval_eq_posInterval hk hc le_rfl hI hcard
  have hmem₁ : ∀ t : Fin W₁, a₀ + t.1 ∈ iterInterval I 1 k c := fun t ↦ by
    rw [hI_eq, mem_posInterval]
    have ht := t.2
    omega
  let cFin : Fin W₁ → Fin c := fun t ↦ colorPaletteEquivFin c (χ ⟨a₀ + t.1, hmem₁ t⟩)
  obtain ⟨i₀, r₀, d₁, hd₁, hprog⟩ := Nat.isArithProgRamsey_vanDerWaerden c k cFin
  obtain ⟨h1_lt, _⟩ := hprog 1 (show 1 < k by omega)
  have hd₁_le : d₁ ≤ vdwSeq k c 1 := by
    rw [vdwSeq_one]
    change d₁ ≤ W₁
    omega
  let d : ℕ → ℕ := fun _ ↦ d₁
  have hsub : uniformProgCube 1 (a₀ + r₀) k d ⊆ iterInterval I 1 k c := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_uniformProgCube_iff.mp hx
    have hsum : ∑ r ∈ Finset.Icc 1 1, j r * d r = j 1 * d₁ := by simp [d]
    rw [hsum]
    obtain ⟨hlt, _⟩ := hprog (j 1) (hj 1 le_rfl le_rfl)
    have heq : a₀ + r₀ + j 1 * d₁ = a₀ + (r₀ + j 1 * d₁) := by omega
    rw [heq]
    exact hmem₁ ⟨r₀ + j 1 * d₁, hlt⟩
  refine ⟨a₀ + r₀, d, (colorPaletteEquivFin c).symm i₀, by omega,
    fun r hr1 hrn ↦ ?_, hsub, fun x hx ↦ ?_⟩
  · obtain rfl : r = 1 := by omega
    exact ⟨hd₁, hd₁_le⟩
  · obtain ⟨j, hj, rfl⟩ := mem_uniformProgCube_iff.mp hx
    have hsum : ∑ r ∈ Finset.Icc 1 1, j r * d r = j 1 * d₁ := by simp [d]
    obtain ⟨hlt, hcol⟩ := hprog (j 1) (hj 1 le_rfl le_rfl)
    have hpt : (⟨a₀ + r₀ + ∑ r ∈ Finset.Icc 1 1, j r * d r, hsub hx⟩ :
        ↥(iterInterval I 1 k c)) =
        ⟨a₀ + (r₀ + j 1 * d₁), hmem₁ ⟨r₀ + j 1 * d₁, hlt⟩⟩ := by
      ext
      rw [Subtype.coe_mk, Subtype.coe_mk, hsum]
      omega
    apply (colorPaletteEquivFin c).injective
    rw [Equiv.apply_symm_apply, hpt]
    exact hcol

/-- For integers `k ≥ 2`, `c ≥ 1`, `n ≥ 1`, any positive integer interval `I` of cardinality
`W_1 = vdwSeq k c 1`, and any `[c]`-coloring `χ` of `iterInterval I n k c`, there exist `a ≥ 1`,
steps `d_1, ..., d_n` satisfying `1 ≤ d_r ≤ W_r`, and a color `γ ∈ [c]` such that
`uniformProgCube n a k d ⊆ iterInterval I n k c` and `χ` is monochromatic with color `γ` on
`uniformProgCube n a k d`. -/
theorem exists_mono_cube_in_iterInterval {k c n : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    {I : Finset ℕ} (hI : IsPosInterval I) (hcard : I.card = vdwSeq k c 1)
    (χ : ↥(iterInterval I n k c) → ↥(colorPalette c)) :
    ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
      1 ≤ a ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ n → 1 ≤ d r ∧ d r ≤ vdwSeq k c r) ∧
      ∃ hsub : uniformProgCube n a k d ⊆ iterInterval I n k c,
        ∀ (x : ℕ) (hx : x ∈ uniformProgCube n a k d), χ ⟨x, hsub hx⟩ = γ := by
  suffices hgen : ∀ (n₀ : ℕ), 1 ≤ n₀ → ∀ (I : Finset ℕ) (hI : IsPosInterval I),
      I.card = vdwSeq k c 1 → ∀ (χ : ↥(iterInterval I n₀ k c) → ↥(colorPalette c)),
        ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette c)),
          1 ≤ a ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ n₀ → 1 ≤ d r ∧ d r ≤ vdwSeq k c r) ∧
          ∃ hsub : uniformProgCube n₀ a k d ⊆ iterInterval I n₀ k c,
            ∀ (x : ℕ) (hx : x ∈ uniformProgCube n₀ a k d), χ ⟨x, hsub hx⟩ = γ from
    hgen n hn I hI hcard χ
  intro n₀ hn₀
  refine Nat.le_induction ?_ ?_ n₀ hn₀
  · intro I hI hcard χ
    exact exists_mono_cube_in_iterInterval_one hk hc hI hcard χ
  · intro m hm ihm I hI hcard χ
    let a₀ := I.min' hI.nonempty
    let L := vdwProd k c m
    let W' := vdwSeq k c (m + 1)
    have hL : 1 ≤ L := one_le_vdwProd hk hc m
    have hIm_eq : iterInterval I m k c = posInterval a₀ (a₀ + L - 1) :=
      iterInterval_eq_posInterval hk hc hm hI hcard
    have hmem_win : ∀ {i t : ℕ}, t < L → a₀ + i + t ∈ shiftFinset i (iterInterval I m k c) := by
      intro i t ht
      rw [hIm_eq, shiftFinset_posInterval, mem_posInterval]
      omega
    have hmem_succ : ∀ {i t : ℕ}, i < W' → t < L → a₀ + i + t ∈ iterInterval I (m + 1) k c :=
      fun hi ht ↦ shiftFinset_iterInterval_subset_succ hk hc hm hI hcard hi (hmem_win ht)
    let wordOf : Fin W' → (Fin L → Fin c) :=
      fun i t ↦ colorPaletteEquivFin c (χ ⟨a₀ + i.1 + t.1, hmem_succ i.2 t.2⟩)
    have hcard_word : Fintype.card (Fin L → Fin c) = colorCountSeq k c m := by
      simp [colorCountSeq_def, L]
    let ePal : (Fin L → Fin c) ≃ Fin (colorCountSeq k c m) :=
      Fintype.equivFinOfCardEq hcard_word
    have hram : Nat.IsArithProgRamsey W' (fun _ : Fin (colorCountSeq k c m) ↦ k) := by
      change Nat.IsArithProgRamsey (vdwSeq k c (m + 1)) _
      rw [vdwSeq_succ]
      exact Nat.isArithProgRamsey_vanDerWaerden (colorCountSeq k c m) k
    obtain ⟨iStar, b₀, dStar, hdStar_pos, hprog⟩ := hram (ePal ∘ wordOf)
    obtain ⟨hb₀_lt, hb₀_col⟩ := hprog 0 (show 0 < k by omega)
    obtain ⟨hb₁_lt, _⟩ := hprog 1 (show 1 < k by omega)
    have hb₀ : b₀ < W' := by simpa using hb₀_lt
    have hdStar_le : dStar ≤ W' := by omega
    let I' := shiftFinset b₀ I
    have hI' : IsPosInterval I' := hI.shiftFinset b₀
    have hcard' : I'.card = vdwSeq k c 1 := by rw [card_shiftFinset, hcard]
    have hI'_iter : iterInterval I' m k c = shiftFinset b₀ (iterInterval I m k c) :=
      (shiftFinset_iterInterval b₀ I m k c).symm
    have hsub_b₀ : iterInterval I' m k c ⊆ iterInterval I (m + 1) k c := by
      rw [hI'_iter]
      exact shiftFinset_iterInterval_subset_succ hk hc hm hI hcard hb₀
    let χ₀ : ↥(iterInterval I' m k c) → ↥(colorPalette c) :=
      fun y ↦ χ ⟨y.1, hsub_b₀ y.2⟩
    obtain ⟨a, d, γ, ha, hd, hsub₀, hmono₀⟩ := ihm I' hI' hcard' χ₀
    classical
    let d' : ℕ → ℕ := Function.update d (m + 1) dStar
    have hcube_congr : uniformProgCube m a k d' = uniformProgCube m a k d :=
      uniformProgCube_congr fun r _ hr ↦ by
        have hne : r ≠ m + 1 := by omega
        simp [d', hne]
    have hdecomp : uniformProgCube (m + 1) a k d' =
        (Finset.range k).biUnion fun j ↦ shiftFinset (j * dStar) (uniformProgCube m a k d) := by
      rw [uniformProgCube_succ_eq_biUnion, hcube_congr]
      simp [d']
    have hstep_cell : ∀ {j y : ℕ}, j < k → y ∈ uniformProgCube m a k d →
        ∃ hmem : y + j * dStar ∈ iterInterval I (m + 1) k c,
          χ ⟨y + j * dStar, hmem⟩ = γ := by
      intro j y hj hy
      have hy_win : y ∈ posInterval (a₀ + b₀) (a₀ + L - 1 + b₀) := by
        have hy' := hsub₀ hy
        rwa [hI'_iter, hIm_eq, shiftFinset_posInterval] at hy'
      obtain ⟨hylo, hyhi⟩ := mem_posInterval.mp hy_win
      let t := y - (a₀ + b₀)
      have ht : t < L := by omega
      have hy_eq : y = a₀ + b₀ + t := by omega
      obtain ⟨hbj, hcol_j⟩ := hprog j hj
      have hmem_x : y + j * dStar ∈ iterInterval I (m + 1) k c := by
        have hx_eq : y + j * dStar = a₀ + (b₀ + j * dStar) + t := by omega
        rw [hx_eq]
        exact hmem_succ hbj ht
      refine ⟨hmem_x, ?_⟩
      have hword_eq : wordOf ⟨b₀ + j * dStar, hbj⟩ = wordOf ⟨b₀, hb₀⟩ := by
        apply ePal.injective
        have h0 : ePal (wordOf ⟨b₀, hb₀⟩) = iStar := by simpa using hb₀_col
        exact hcol_j.trans h0.symm
      have heval := congrFun hword_eq ⟨t, ht⟩
      have hχ_eq : χ ⟨a₀ + (b₀ + j * dStar) + t, hmem_succ hbj ht⟩ =
          χ ⟨a₀ + b₀ + t, hmem_succ hb₀ ht⟩ :=
        (colorPaletteEquivFin c).injective heval
      have hpt₁ : (⟨y + j * dStar, hmem_x⟩ : ↥(iterInterval I (m + 1) k c)) =
          ⟨a₀ + (b₀ + j * dStar) + t, hmem_succ hbj ht⟩ := by
        ext
        change y + j * dStar = a₀ + (b₀ + j * dStar) + t
        omega
      have hpt₂ : (⟨a₀ + b₀ + t, hmem_succ hb₀ ht⟩ : ↥(iterInterval I (m + 1) k c)) =
          ⟨y, hsub_b₀ (hsub₀ hy)⟩ := by
        ext
        exact hy_eq.symm
      rw [hpt₁, hχ_eq, hpt₂]
      exact hmono₀ y hy
    have hsub : uniformProgCube (m + 1) a k d' ⊆ iterInterval I (m + 1) k c := by
      intro x hx
      rw [hdecomp, Finset.mem_biUnion] at hx
      obtain ⟨j, hj, hshift⟩ := hx
      obtain ⟨y, hy, rfl⟩ := mem_shiftFinset.mp hshift
      exact (hstep_cell (Finset.mem_range.mp hj) hy).1
    refine ⟨a, d', γ, ha, fun r hr1 hrn ↦ ?_, hsub, fun x hx ↦ ?_⟩
    · by_cases hr : r = m + 1
      · subst hr
        have hdStar_one : 1 ≤ dStar := hdStar_pos
        have hdStar_seq : dStar ≤ vdwSeq k c (m + 1) := hdStar_le
        simpa [d'] using And.intro hdStar_one hdStar_seq
      · have hrm : r ≤ m := by omega
        simpa [d', hr] using hd r hr1 hrm
    · have hx' := hx
      rw [hdecomp, Finset.mem_biUnion] at hx'
      obtain ⟨j, hj, hshift⟩ := hx'
      obtain ⟨y, hy, rfl⟩ := mem_shiftFinset.mp hshift
      obtain ⟨hmem_y, hcol_y⟩ := hstep_cell (Finset.mem_range.mp hj) hy
      exact hcol_y

/-- Sharpness of the base length `|I| = W_1`: for `k = 3, c = 2`, we have `W_1 = 9`, and on
`I = [1, 8]` (`|I| = 8 < W_1`) there exists a surjective `[2]`-coloring admitting no monochromatic
`1`-dimensional progression cube of length `3` with positive step `1 ≤ d 1`. -/
theorem not_forall_exists_mono_cube_lt_vdwSeq_one :
    vdwSeq 3 2 1 = 9 ∧
    IsPosInterval (posInterval 1 8) ∧
    (posInterval 1 8).card < vdwSeq 3 2 1 ∧
    ∃ χ : ↥(posInterval 1 8) → ↥(colorPalette 2),
      Function.Surjective χ ∧
      ¬ ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette 2)),
        1 ≤ a ∧ 1 ≤ d 1 ∧
        ∃ hsub : uniformProgCube 1 a 3 d ⊆ posInterval 1 8,
          ∀ (x : ℕ) (hx : x ∈ uniformProgCube 1 a 3 d), χ ⟨x, hsub hx⟩ = γ := by
  have hW₁ : vdwSeq 3 2 1 = 9 := by rw [vdwSeq_one, Nat.vanDerWaerden_two_three]
  refine ⟨hW₁, isPosInterval_posInterval le_rfl (by omega), ?_, ?_⟩
  · rw [card_posInterval (by omega), hW₁]
    omega
  · obtain ⟨c₀, hc₀_surj, hc₀_avoid⟩ := Nat.exists_surjective_not_hasMonoArithProg_eight_two_three
    let χ : ↥(posInterval 1 8) → ↥(colorPalette 2) :=
      (colorPaletteEquivFin 2).symm ∘ c₀ ∘ (posIntervalOneEquiv 8).symm
    have hsurj : Function.Surjective χ :=
      (colorPaletteEquivFin 2).symm.surjective.comp
        (hc₀_surj.comp (posIntervalOneEquiv 8).symm.surjective)
    refine ⟨χ, hsurj, ?_⟩
    rintro ⟨a, d, γ, ha, hd1, hsub, hmono⟩
    apply hc₀_avoid
    refine ⟨colorPaletteEquivFin 2 γ, a - 1, d 1, hd1, fun u hu ↦ ?_⟩
    have hx_cube : a + u * d 1 ∈ uniformProgCube 1 a 3 d := by
      rw [mem_uniformProgCube_iff]
      exact ⟨fun _ ↦ u, fun _ _ _ ↦ hu, by simp⟩
    have hx_mem : a + u * d 1 ∈ posInterval 1 8 := hsub hx_cube
    obtain ⟨_, hle8⟩ := mem_posInterval.mp hx_mem
    have hlt8 : a - 1 + u * d 1 < 8 := by omega
    refine ⟨hlt8, ?_⟩
    have hcol := hmono (a + u * d 1) hx_cube
    have hpt : (posIntervalOneEquiv 8).symm ⟨a + u * d 1, hx_mem⟩ = ⟨a - 1 + u * d 1, hlt8⟩ := by
      ext
      simp only [val_posIntervalOneEquiv_symm_apply]
      omega
    apply (colorPaletteEquivFin 2).symm.injective
    rw [Equiv.symm_apply_apply, ← hcol]
    simp [χ, hpt]

/-- Non-vacuous concrete instantiation at `k = 3, c = 2, n = 2` on `I = [1, 9]` (`|I| = 9 = W_1`)
with an explicit surjective `[2]`-coloring of `iterInterval (posInterval 1 9) 2 3 2`. -/
theorem exists_surjective_mono_cube_iterInterval_two_three_two :
    ∃ χ : ↥(iterInterval (posInterval 1 9) 2 3 2) → ↥(colorPalette 2),
      Function.Surjective χ ∧
      ∃ (a : ℕ) (d : ℕ → ℕ) (γ : ↥(colorPalette 2)),
        1 ≤ a ∧
        (1 ≤ d 1 ∧ d 1 ≤ 9) ∧
        (1 ≤ d 2 ∧ d 2 ≤ vdwSeq 3 2 2) ∧
        ∃ hsub : uniformProgCube 2 a 3 d ⊆ iterInterval (posInterval 1 9) 2 3 2,
          ∀ (x : ℕ) (hx : x ∈ uniformProgCube 2 a 3 d), χ ⟨x, hsub hx⟩ = γ := by
  have hk : 2 ≤ 3 := by omega
  have hc : 1 ≤ 2 := by omega
  have hn : 1 ≤ 2 := by omega
  have hI : IsPosInterval (posInterval 1 9) := isPosInterval_posInterval le_rfl (by omega)
  have hW₁ : vdwSeq 3 2 1 = 9 := by rw [vdwSeq_one, Nat.vanDerWaerden_two_three]
  have hcard : (posInterval 1 9).card = vdwSeq 3 2 1 := by
    rw [card_posInterval (by omega), hW₁]
  let χ : ↥(iterInterval (posInterval 1 9) 2 3 2) → ↥(colorPalette 2) :=
    fun x ↦ ⟨(x : ℕ) % 2 + 1, mem_colorPalette.mpr ⟨by omega, by omega⟩⟩
  have hsurj : Function.Surjective χ := by
    have hiter : iterInterval (posInterval 1 9) 2 3 2 =
        posInterval 1 (1 + vdwProd 3 2 2 - 1) := by
      rw [iterInterval_eq_posInterval hk hc hn hI hcard, min'_posInterval (by omega) hI.nonempty]
    have hprod : 2 ≤ vdwProd 3 2 2 := two_le_vdwProd hk hc hn
    have hmem1 : 1 ∈ iterInterval (posInterval 1 9) 2 3 2 := by
      rw [hiter, mem_posInterval]
      omega
    have hmem2 : 2 ∈ iterInterval (posInterval 1 9) 2 3 2 := by
      rw [hiter, mem_posInterval]
      omega
    rintro ⟨y, hy⟩
    obtain ⟨hy1, hy2⟩ := mem_colorPalette.mp hy
    rcases (by omega : y = 1 ∨ y = 2) with rfl | rfl
    · exact ⟨⟨2, hmem2⟩, by ext; simp [χ]⟩
    · exact ⟨⟨1, hmem1⟩, by ext; simp [χ]⟩
  obtain ⟨a, d, γ, ha, hd, hsub, hmono⟩ :=
    exists_mono_cube_in_iterInterval hk hc hn hI hcard χ
  have hd1 := hd 1 le_rfl (by omega)
  rw [hW₁] at hd1
  exact ⟨χ, hsurj, a, d, γ, ha, hd1, hd 2 (by omega) le_rfl, hsub, hmono⟩

end Papers.arxiv_2106_14383
