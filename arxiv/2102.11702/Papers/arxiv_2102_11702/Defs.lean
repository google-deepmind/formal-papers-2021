module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, "Lower bounds for corner-free
   sets", arXiv:2102.11702, https://arxiv.org/abs/2102.11702. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Lower Bounds on Corner-Free Sets

This module defines the combinatorial and geometric objects used in Ben Green's lower bound for
corner-free subsets of `[N]^2` (`arXiv:2102.11702v2`):

- **Corners in `ℤ²`**: `IsZCorner` and `IsZCornerFree` formalize corners `(x, y), (x + d, y),
  (x, y + d)` with `d ≠ 0` in `ℤ × ℤ`, together with `isZCorner_def`, `isZCorner_iff`,
  `isZCornerFree_def`, `isZCornerFree_iff`, `isZCornerFree_iff_isCornerFree` (bridging to
  Mathlib's `IsCornerFree`), and `isCornerFree_nat_iff_isZCornerFree` (bridging subsets of
  `ℕ × ℕ` to `ℤ × ℤ`).
- **Base-`q` digit representation**: `digitsVec q d x : Fin d → ℕ` extracts the `d` base-`q`
  digits `(x_0, ..., x_{d-1})` of `x`, with `digitsVec_def`, `digitsVec_apply`, `digitsVec_lt`,
  `eval_digitsVec_eq`, `eval_digitsVec_split`, `digitsVec_injOn`, and `lt_pow_of_mem_Icc`.
- **Euclidean embedding and slice-sphere sets**: `piVec q d x : EuclideanSpace ℝ (Fin d)` embeds
  the digit vector into `ℝ^d` (`piVec_def`, `piVec_apply`, `norm_sq_piVec_sub`, `piVec_injOn`,
  `piDistSq`, `piDistSq_def`, `cast_piDistSq_eq_norm_sq`), `sliceBox q d` collects pairs
  `(x, y) ∈ [q^d - 1]^2` satisfying `q / 2 ≤ x_i + y_i < 3 * q / 2` for all `i` (`sliceBox_def`,
  `mem_sliceBox`, `sliceBox_subset_Icc`), and `cornerFreeSet q d r` is the sphere slice `A_r`
  where `‖piVec q d x - piVec q d y‖^2 = r` (`cornerFreeSet_def`, `mem_cornerFreeSet`,
  `mem_cornerFreeSet_iff_piDistSq`, `cornerFreeSet_subset_sliceBox`, `cornerFreeSet_subset_Icc`).

## Main declarations

* `Papers.arxiv_2102_11702.IsZCorner`, `Papers.arxiv_2102_11702.isZCorner_def`,
  `Papers.arxiv_2102_11702.isZCorner_iff`
* `Papers.arxiv_2102_11702.IsZCornerFree`, `Papers.arxiv_2102_11702.isZCornerFree_def`,
  `Papers.arxiv_2102_11702.isZCornerFree_iff`,
  `Papers.arxiv_2102_11702.isZCornerFree_iff_isCornerFree`,
  `Papers.arxiv_2102_11702.isCornerFree_nat_iff_isZCornerFree`
* `Papers.arxiv_2102_11702.digitsVec`, `Papers.arxiv_2102_11702.digitsVec_def`,
  `Papers.arxiv_2102_11702.digitsVec_apply`, `Papers.arxiv_2102_11702.digitsVec_lt`,
  `Papers.arxiv_2102_11702.eval_digitsVec_eq`, `Papers.arxiv_2102_11702.eval_digitsVec_split`,
  `Papers.arxiv_2102_11702.digitsVec_injOn`, `Papers.arxiv_2102_11702.lt_pow_of_mem_Icc`
* `Papers.arxiv_2102_11702.piVec`, `Papers.arxiv_2102_11702.piVec_def`,
  `Papers.arxiv_2102_11702.piVec_apply`, `Papers.arxiv_2102_11702.norm_sq_piVec_sub`,
  `Papers.arxiv_2102_11702.piVec_injOn`, `Papers.arxiv_2102_11702.piDistSq`,
  `Papers.arxiv_2102_11702.piDistSq_def`, `Papers.arxiv_2102_11702.cast_piDistSq_eq_norm_sq`
* `Papers.arxiv_2102_11702.sliceBox`, `Papers.arxiv_2102_11702.sliceBox_def`,
  `Papers.arxiv_2102_11702.mem_sliceBox`, `Papers.arxiv_2102_11702.sliceBox_subset_Icc`
* `Papers.arxiv_2102_11702.cornerFreeSet`, `Papers.arxiv_2102_11702.cornerFreeSet_def`,
  `Papers.arxiv_2102_11702.mem_cornerFreeSet`,
  `Papers.arxiv_2102_11702.mem_cornerFreeSet_iff_piDistSq`,
  `Papers.arxiv_2102_11702.cornerFreeSet_subset_sliceBox`,
  `Papers.arxiv_2102_11702.cornerFreeSet_subset_Icc`

## Source correspondence

Corresponds to `main.tex`, Abstract and construction of `π` and
`A_r` (`arXiv:2102.11702v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11702

open Finset
open scoped BigOperators

/-! ### 1. Corners in `ℤ²` and `ℕ²` -/

/-- A nontrivial corner in `ℤ²`: three points `(x, y)`, `(x + d, y)`, `(x, y + d)` in `A`
with `d ≠ 0`. -/
def IsZCorner (A : Set (ℤ × ℤ)) (x y d : ℤ) : Prop :=
  (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A ∧ d ≠ 0

/-- Definitional unfolding of `IsZCorner`. -/
lemma isZCorner_def (A : Set (ℤ × ℤ)) (x y d : ℤ) :
    IsZCorner A x y d = ((x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A ∧ d ≠ 0) :=
  rfl

/-- Characterization of `IsZCorner`. -/
@[simp, grind =]
lemma isZCorner_iff {A : Set (ℤ × ℤ)} {x y d : ℤ} :
    IsZCorner A x y d ↔ (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A ∧ d ≠ 0 :=
  Iff.rfl

/-- A subset `A ⊆ ℤ × ℤ` is corner-free if it contains no nontrivial corner
`(x, y), (x + d, y), (x, y + d)` with `d ≠ 0`. -/
def IsZCornerFree (A : Set (ℤ × ℤ)) : Prop :=
  ∀ ⦃x y d : ℤ⦄, (x, y) ∈ A → (x + d, y) ∈ A → (x, y + d) ∈ A → d = 0

/-- Definitional unfolding of `IsZCornerFree`. -/
lemma isZCornerFree_def (A : Set (ℤ × ℤ)) :
    IsZCornerFree A =
      (∀ ⦃x y d : ℤ⦄, (x, y) ∈ A → (x + d, y) ∈ A → (x, y + d) ∈ A → d = 0) :=
  rfl

/-- Characterization of `IsZCornerFree`. -/
@[simp, grind =]
lemma isZCornerFree_iff {A : Set (ℤ × ℤ)} :
    IsZCornerFree A ↔ ∀ ⦃x y d : ℤ⦄, (x, y) ∈ A → (x + d, y) ∈ A → (x, y + d) ∈ A → d = 0 :=
  Iff.rfl

/-- `IsZCornerFree A` coincides with Mathlib's `IsCornerFree A` on `ℤ × ℤ`. -/
theorem isZCornerFree_iff_isCornerFree (A : Set (ℤ × ℤ)) :
    IsZCornerFree A ↔ IsCornerFree A := by
  constructor
  · intro hA x₁ y₁ x₂ y₂ hC
    have hd : x₂ - x₁ = 0 := by
      refine hA hC.fst_fst_mem ?_ ?_
      · convert hC.snd_fst_mem using 2
        ring
      · convert hC.fst_snd_mem using 2
        linarith [hC.add_eq_add]
    linarith
  · intro hA x y d hxy hxdy hxyd
    have hx : x = x + d := hA ⟨hxy, hxyd, hxdy, by ring⟩
    linarith

/-- A subset `A : Finset (ℕ × ℕ)` is corner-free in `ℕ²` if and only if its canonical image in
`ℤ × ℤ` satisfies `IsZCornerFree`. -/
theorem isCornerFree_nat_iff_isZCornerFree (A : Finset (ℕ × ℕ)) :
    IsCornerFree (A : Set (ℕ × ℕ)) ↔
      IsZCornerFree (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) '' (A : Set (ℕ × ℕ))) := by
  rw [isZCornerFree_iff_isCornerFree]
  constructor
  · intro hA x₁ y₁ x₂ y₂ hC
    rcases hC.fst_fst_mem with ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩
    rcases hC.fst_snd_mem with ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
    rcases hC.snd_fst_mem with ⟨⟨a₃, b₃⟩, h₃, hEq₃⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq₁ hEq₂ hEq₃
    rcases hEq₁ with ⟨ha₁, hb₁⟩
    rcases hEq₂ with ⟨ha₂, hb₂⟩
    rcases hEq₃ with ⟨ha₃, hb₃⟩
    have ha₁₂ : a₁ = a₂ := Nat.cast_injective (ha₁.trans ha₂.symm)
    have hb₁₃ : b₁ = b₃ := Nat.cast_injective (hb₁.trans hb₃.symm)
    subst ha₁₂ hb₁₃
    have hadd : a₁ + b₂ = a₃ + b₁ := by
      have hz : (a₁ : ℤ) + (b₂ : ℤ) = (a₃ : ℤ) + (b₁ : ℤ) := by
        rw [ha₁, hb₂, ha₃, hb₁]
        exact hC.add_eq_add
      exact_mod_cast hz
    exact ha₁.symm.trans ((congrArg Nat.cast (hA ⟨h₁, h₂, h₃, hadd⟩)).trans ha₃)
  · intro hA x₁ y₁ x₂ y₂ hC
    have hadd : (x₁ : ℤ) + (y₂ : ℤ) = (x₂ : ℤ) + (y₁ : ℤ) := by exact_mod_cast hC.add_eq_add
    have hx : (x₁ : ℤ) = (x₂ : ℤ) := hA ⟨
      ⟨(x₁, y₁), hC.fst_fst_mem, rfl⟩,
      ⟨(x₁, y₂), hC.fst_snd_mem, rfl⟩,
      ⟨(x₂, y₁), hC.snd_fst_mem, rfl⟩,
      hadd⟩
    exact Nat.cast_injective hx

/-! ### 2. Base-`q` digit vectors -/

/-- The vector `(x_0, ..., x_{d-1}) ∈ ℕ^d` of digits of `x` in base `q`. -/
def digitsVec (q d x : ℕ) : Fin d → ℕ :=
  fun i ↦ (x / q ^ (i : ℕ)) % q

/-- Definitional unfolding of `digitsVec`. -/
lemma digitsVec_def (q d x : ℕ) :
    digitsVec q d x = fun i : Fin d ↦ (x / q ^ (i : ℕ)) % q :=
  rfl

/-- Evaluation of `digitsVec q d x` at coordinate `i`. -/
@[simp]
lemma digitsVec_apply (q d x : ℕ) (i : Fin d) :
    digitsVec q d x i = (x / q ^ (i : ℕ)) % q :=
  rfl

/-- Every base-`q` digit is strictly less than `q` when `0 < q`. -/
lemma digitsVec_lt {q : ℕ} (hq : 0 < q) (d x : ℕ) (i : Fin d) :
    digitsVec q d x i < q :=
  Nat.mod_lt _ hq

private lemma eval_digits_aux (q d x : ℕ) (hq : 0 < q) (hx : x < q ^ d) :
    ∑ i : Fin d, ((x / q ^ (i : ℕ)) % q) * q ^ (i : ℕ) = x := by
  induction d generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hxq : x / q < q ^ d := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact hx
    have hterm : ∀ i : Fin d,
        ((x / q ^ ((i : ℕ) + 1)) % q) * q ^ ((i : ℕ) + 1) =
          (((x / q) / q ^ (i : ℕ)) % q) * q ^ (i : ℕ) * q := by
      intro i
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [hterm, ← sum_mul, ih (x / q) hxq]
    exact Nat.mod_add_div' x q

/-- Base-`q` expansion identity: for `0 < q` and `x < q ^ d`,
`∑ i : Fin d, digitsVec q d x i * q ^ (i : ℕ) = x`. -/
theorem eval_digitsVec_eq {q : ℕ} (hq : 0 < q) {d x : ℕ} (hx : x < q ^ d) :
    ∑ i : Fin d, digitsVec q d x i * q ^ (i : ℕ) = x :=
  eval_digits_aux q d x hq hx

private lemma digitsVec_injOn_aux (q d : ℕ) (hq : 0 < q) :
    Set.InjOn (digitsVec q d) {x : ℕ | x < q ^ d} := by
  induction d with
  | zero =>
    intro x hx y hy _
    simp only [Set.mem_ofPred_eq, pow_zero, Nat.lt_one_iff] at hx hy
    omega
  | succ d ih =>
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    have hxq : x / q < q ^ d := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact hx
    have hyq : y / q < q ^ d := by
      rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]
      exact hy
    have hmod : x % q = y % q := by
      have h0 := congr_fun hxy 0
      simpa [digitsVec_apply] using h0
    have hdiv : x / q = y / q := by
      refine ih hxq hyq ?_
      ext i
      have hi := congr_fun hxy i.succ
      simpa [digitsVec_apply, pow_succ', Nat.div_div_eq_div_mul] using hi
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hdiv, hmod]

/-- Injectivity of the base-`q` digit vector `digitsVec q d` on `{x : ℕ | x < q ^ d}` when
`0 < q`. -/
theorem digitsVec_injOn {q : ℕ} (hq : 0 < q) (d : ℕ) :
    Set.InjOn (digitsVec q d) {x : ℕ | x < q ^ d} :=
  digitsVec_injOn_aux q d hq

/-- Splitting the base-`q` expansion at index `j : ℕ`:
`∑ i with i < j, digitsVec q d x i * q ^ i + ∑ i with j ≤ i, digitsVec q d x i * q ^ i = x`. -/
theorem eval_digitsVec_split {q : ℕ} (hq : 0 < q) {d x : ℕ} (hx : x < q ^ d) (j : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin d ↦ (i : ℕ) < j), digitsVec q d x i * q ^ (i : ℕ)) +
      (∑ i ∈ univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)), digitsVec q d x i * q ^ (i : ℕ)) = x := by
  have hdisj : Disjoint
      (univ.filter (fun i : Fin d ↦ (i : ℕ) < j))
      (univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ))) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion :
      univ.filter (fun i : Fin d ↦ (i : ℕ) < j) ∪
        univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)) = univ := by
    ext i
    simp [Nat.lt_or_ge (i : ℕ) j]
  rw [← sum_union hdisj, hunion]
  exact eval_digitsVec_eq hq hx

/-- Every `x ∈ Finset.Icc 1 (q ^ d - 1)` satisfies `x < q ^ d` when `0 < q`. -/
lemma lt_pow_of_mem_Icc {q d x : ℕ} (hq : 0 < q) (hx : x ∈ Finset.Icc 1 (q ^ d - 1)) :
    x < q ^ d := by
  rw [Finset.mem_Icc] at hx
  have hpow : 1 ≤ q ^ d := Nat.one_le_pow d q hq
  omega

/-! ### 3. Euclidean digit embedding `π`, slice box, and sets `A_r` -/

/-- The Euclidean digit map `π(x) = (x_0, ..., x_{d-1}) ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def piVec (q d x : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (digitsVec q d x i : ℝ))

/-- Definitional unfolding of `piVec`. -/
lemma piVec_def (q d x : ℕ) :
    piVec q d x = WithLp.toLp 2 (fun i : Fin d ↦ (digitsVec q d x i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `piVec q d x`. -/
@[simp]
lemma piVec_apply (q d x : ℕ) (i : Fin d) :
    piVec q d x i = (digitsVec q d x i : ℝ) :=
  rfl

/-- Squared Euclidean distance `‖π(x) - π(y)‖_2^2` expressed as a sum over coordinates. -/
theorem norm_sq_piVec_sub (q d x y : ℕ) :
    ‖piVec q d x - piVec q d y‖ ^ 2 =
      ∑ i : Fin d, ((digitsVec q d x i : ℝ) - (digitsVec q d y i : ℝ)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Injectivity of `piVec q d` on `{x : ℕ | x < q ^ d}` when `0 < q`. -/
theorem piVec_injOn {q : ℕ} (hq : 0 < q) (d : ℕ) :
    Set.InjOn (piVec q d) {x : ℕ | x < q ^ d} := by
  intro x hx y hy hxy
  refine digitsVec_injOn hq d hx hy ?_
  ext i
  have hi : (digitsVec q d x i : ℝ) = (digitsVec q d y i : ℝ) := by
    simpa [piVec_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
  exact Nat.cast_injective hi

/-- Integer-valued squared Euclidean distance between the base-`q` digit vectors of `x` and `y`. -/
def piDistSq (q d x y : ℕ) : ℕ :=
  ∑ i : Fin d, Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) ^ 2

/-- Definitional unfolding of `piDistSq`. -/
lemma piDistSq_def (q d x y : ℕ) :
    piDistSq q d x y =
      ∑ i : Fin d, Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) ^ 2 :=
  rfl

/-- Casting `piDistSq q d x y` to `ℝ` equals `‖piVec q d x - piVec q d y‖ ^ 2`. -/
theorem cast_piDistSq_eq_norm_sq (q d x y : ℕ) :
    (piDistSq q d x y : ℝ) = ‖piVec q d x - piVec q d y‖ ^ 2 := by
  rw [piDistSq_def, norm_sq_piVec_sub]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (digitsVec q d x i) (digitsVec q d y i) with h | h
  · have habs : Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) =
        digitsVec q d y i - digitsVec q d x i := by omega
    rw [habs, Nat.cast_sub h]
    ring
  · have habs : Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) =
        digitsVec q d x i - digitsVec q d y i := by omega
    rw [habs, Nat.cast_sub h]

/-- The digit-sum slice box of all pairs `(x, y) ∈ [q^d - 1]^2` satisfying
`q / 2 ≤ x_i + y_i < 3 * q / 2` for every coordinate `i : Fin d`. -/
def sliceBox (q d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1)).filter
    (fun p ↦ ∀ i : Fin d,
      q ≤ 2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) ∧
      2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) < 3 * q)

/-- Definitional unfolding of `sliceBox`. -/
lemma sliceBox_def (q d : ℕ) :
    sliceBox q d =
      (Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1)).filter
        (fun p ↦ ∀ i : Fin d,
          q ≤ 2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) ∧
          2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) < 3 * q) :=
  rfl

private lemma slice_ineq_iff_real (q a b : ℕ) :
    (q ≤ 2 * (a + b) ∧ 2 * (a + b) < 3 * q) ↔
      ((q : ℝ) / 2 ≤ (a : ℝ) + (b : ℝ) ∧ (a : ℝ) + (b : ℝ) < 3 * (q : ℝ) / 2) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : (q : ℝ) ≤ 2 * ((a : ℝ) + (b : ℝ)) := by exact_mod_cast h1
    have h2r : 2 * ((a : ℝ) + (b : ℝ)) < 3 * (q : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1r : (q : ℝ) ≤ ((2 * (a + b) : ℕ) : ℝ) := by push_cast; linarith
    have h2r : ((2 * (a + b) : ℕ) : ℝ) < ((3 * q : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨Nat.cast_le.mp h1r, Nat.cast_lt.mp h2r⟩

/-- Membership characterization for `sliceBox q d`. -/
@[simp]
lemma mem_sliceBox {q d x y : ℕ} :
    (x, y) ∈ sliceBox q d ↔
      x ∈ Finset.Icc 1 (q ^ d - 1) ∧ y ∈ Finset.Icc 1 (q ^ d - 1) ∧
      ∀ i : Fin d,
        (q : ℝ) / 2 ≤ (digitsVec q d x i : ℝ) + (digitsVec q d y i : ℝ) ∧
        (digitsVec q d x i : ℝ) + (digitsVec q d y i : ℝ) < 3 * (q : ℝ) / 2 := by
  simp only [sliceBox_def, mem_filter, mem_product, slice_ineq_iff_real, and_assoc]

/-- `sliceBox q d` is a subset of `Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1)`. -/
theorem sliceBox_subset_Icc (q d : ℕ) :
    sliceBox q d ⊆ Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1) :=
  filter_subset _ _

/-- The slice-sphere set `A_r` of pairs `(x, y) ∈ [q^d - 1]^2` satisfying
`‖π(x) - π(y)‖_2^2 = r` and `q / 2 ≤ x_i + y_i < 3 * q / 2` for all `i : Fin d`. -/
def cornerFreeSet (q d r : ℕ) : Finset (ℕ × ℕ) :=
  (sliceBox q d).filter (fun p ↦ piDistSq q d p.1 p.2 = r)

/-- Definitional unfolding of `cornerFreeSet`. -/
lemma cornerFreeSet_def (q d r : ℕ) :
    cornerFreeSet q d r = (sliceBox q d).filter (fun p ↦ piDistSq q d p.1 p.2 = r) :=
  rfl

/-- Membership characterization for `cornerFreeSet q d r`. -/
@[simp]
lemma mem_cornerFreeSet {q d r x y : ℕ} :
    (x, y) ∈ cornerFreeSet q d r ↔
      (x, y) ∈ sliceBox q d ∧ ‖piVec q d x - piVec q d y‖ ^ 2 = (r : ℝ) := by
  rw [cornerFreeSet_def, mem_filter, ← cast_piDistSq_eq_norm_sq, Nat.cast_inj]

/-- Integer squared-distance characterization for `cornerFreeSet q d r`. -/
lemma mem_cornerFreeSet_iff_piDistSq {q d r x y : ℕ} :
    (x, y) ∈ cornerFreeSet q d r ↔
      (x, y) ∈ sliceBox q d ∧ piDistSq q d x y = r := by
  simp [cornerFreeSet_def]

/-- `cornerFreeSet q d r` is a subset of `sliceBox q d`. -/
theorem cornerFreeSet_subset_sliceBox (q d r : ℕ) :
    cornerFreeSet q d r ⊆ sliceBox q d :=
  filter_subset _ _

/-- `cornerFreeSet q d r` is a subset of `Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1)`. -/
theorem cornerFreeSet_subset_Icc (q d r : ℕ) :
    cornerFreeSet q d r ⊆ Finset.Icc 1 (q ^ d - 1) ×ˢ Finset.Icc 1 (q ^ d - 1) :=
  (cornerFreeSet_subset_sliceBox q d r).trans (sliceBox_subset_Icc q d)

end Papers.arxiv_2102_11702
