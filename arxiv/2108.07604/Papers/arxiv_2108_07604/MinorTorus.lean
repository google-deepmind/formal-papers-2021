module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "A Textbook Case of
   Pentagram Rigidity", arXiv:2108.07604 (v3), https://arxiv.org/abs/2108.07604. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Minor Subsets of Flat Tori

Formalizes minor subsets of the unit additive circle `UnitAddCircle = ℝ ⧸ ℤ` and the
`n`-dimensional flat torus `UnitAddTorus (Fin n) = Fin n → UnitAddCircle`, together with the
orbit-exit lemma for nontrivial translations (`Lemma 2.1`, ``) and the open-semicircle
criterion for subsets disjoint from their reflection.

## Main declarations

* `Papers.arxiv_2108_07604.openUpperSemicircle`: the open semicircle `(0, 1/2) mod 1`.
* `Papers.arxiv_2108_07604.openLowerSemicircle`: the open semicircle `(1/2, 1) mod 1`.
* `Papers.arxiv_2108_07604.IsMinorUnitCircle`: predicate asserting that a subset of
  `UnitAddCircle` translates into `(0, 1/2) mod 1`.
* `Papers.arxiv_2108_07604.IsMinorTorus`: predicate asserting that a subset of
  `UnitAddTorus (Fin n)` translates into `((0, 1/2) mod 1)^n`.
* `Papers.arxiv_2108_07604.minor_orbit_exits_unitAddCircle`: a nontrivial translation orbit on
  `UnitAddCircle` cannot stay inside a minor subset.
* `Papers.arxiv_2108_07604.minor_orbit_exits_torus`: a nontrivial translation orbit on
  `UnitAddTorus (Fin n)` cannot stay inside a minor subset (``).

## Source correspondence

* `2back.tex` lines 212–258 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07604

open Set

/-- The open semicircle `(0, 1/2) mod 1` inside `UnitAddCircle = ℝ ⧸ ℤ`. -/
@[expose] noncomputable def openUpperSemicircle : Set UnitAddCircle :=
  (fun x : ℝ ↦ (x : UnitAddCircle)) '' Ioo (0 : ℝ) (1 / 2)

/-- The open semicircle `(1/2, 1) mod 1` inside `UnitAddCircle = ℝ ⧸ ℤ`. -/
@[expose] noncomputable def openLowerSemicircle : Set UnitAddCircle :=
  (fun x : ℝ ↦ (x : UnitAddCircle)) '' Ioo (1 / 2 : ℝ) 1

@[simp]
theorem mem_openUpperSemicircle_iff {θ : UnitAddCircle} :
    θ ∈ openUpperSemicircle ↔ ∃ x : ℝ, x ∈ Ioo (0 : ℝ) (1 / 2) ∧ (x : UnitAddCircle) = θ :=
  Iff.rfl

@[simp]
theorem mem_openLowerSemicircle_iff {θ : UnitAddCircle} :
    θ ∈ openLowerSemicircle ↔ ∃ x : ℝ, x ∈ Ioo (1 / 2 : ℝ) 1 ∧ (x : UnitAddCircle) = θ :=
  Iff.rfl

/-- A subset `S ⊆ UnitAddCircle` is *minor* if some translation carries `S` into the open
semicircle `(0, 1/2) mod 1`. -/
@[expose] def IsMinorUnitCircle (S : Set UnitAddCircle) : Prop :=
  ∃ c : UnitAddCircle, ∀ x ∈ S, x + c ∈ openUpperSemicircle

theorem isMinorUnitCircle_def (S : Set UnitAddCircle) :
    IsMinorUnitCircle S = ∃ c : UnitAddCircle, ∀ x ∈ S, x + c ∈ openUpperSemicircle :=
  rfl

/-- A subset `S ⊆ UnitAddTorus (Fin n)` is *minor* if some torus translation carries `S` into
`((0, 1/2) mod 1)^n`. -/
@[expose] def IsMinorTorus {n : ℕ} (S : Set (UnitAddTorus (Fin n))) : Prop :=
  ∃ c : UnitAddTorus (Fin n), ∀ x ∈ S, ∀ i : Fin n, (x + c) i ∈ openUpperSemicircle

theorem isMinorTorus_def {n : ℕ} (S : Set (UnitAddTorus (Fin n))) :
    IsMinorTorus S =
      ∃ c : UnitAddTorus (Fin n), ∀ x ∈ S, ∀ i : Fin n, (x + c) i ∈ openUpperSemicircle :=
  rfl

/-- Translation preserves minor subsets of `UnitAddCircle`. -/
theorem IsMinorUnitCircle.vadd {S : Set UnitAddCircle} (hS : IsMinorUnitCircle S)
    (c : UnitAddCircle) : IsMinorUnitCircle ((· + c) '' S) := by
  obtain ⟨c₀, hc₀⟩ := hS
  refine ⟨c₀ - c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [add_assoc, sub_eq_add_neg] using hc₀ x hx

/-- Any subset of `openUpperSemicircle` is minor (with zero shift). -/
theorem isMinorUnitCircle_of_subset_upper {S : Set UnitAddCircle}
    (hS : S ⊆ openUpperSemicircle) : IsMinorUnitCircle S :=
  ⟨0, fun x hx ↦ by simpa using hS hx⟩

/-- Any subset of `openLowerSemicircle` is minor (by shifting by `1 / 2`). -/
theorem isMinorUnitCircle_of_subset_lower {S : Set UnitAddCircle}
    (hS : S ⊆ openLowerSemicircle) : IsMinorUnitCircle S := by
  refine ⟨((1 / 2 : ℝ) : UnitAddCircle), fun x hx ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_openLowerSemicircle_iff.mp (hS hx)
  refine mem_openUpperSemicircle_iff.mpr
    ⟨t - 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have h1 : (((t - 1 / 2) + 1 : ℝ) : UnitAddCircle) = ((t - 1 / 2 : ℝ) : UnitAddCircle) :=
    AddCircle.coe_add_period (1 : ℝ) (t - 1 / 2)
  rw [← h1]
  congr 1
  ring

/-- `openUpperSemicircle` and `openLowerSemicircle` are disjoint. -/
theorem disjoint_openUpperSemicircle_openLowerSemicircle :
    Disjoint openUpperSemicircle openLowerSemicircle := by
  rw [Set.disjoint_left]
  rintro _ hxu hxl
  obtain ⟨x, hx, rfl⟩ := mem_openUpperSemicircle_iff.mp hxu
  obtain ⟨y, hy, hxy⟩ := mem_openLowerSemicircle_iff.mp hxl
  have hx0 : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨hx.1.le, by linarith [hx.2]⟩
  have hy0 : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx0 hy0).mp hxy.symm
  linarith [hx.2, hy.1]

/-- Reflection `θ ↦ -θ` swaps `openUpperSemicircle` and `openLowerSemicircle`. -/
theorem neg_mem_openLowerSemicircle_iff {θ : UnitAddCircle} :
    -θ ∈ openLowerSemicircle ↔ θ ∈ openUpperSemicircle := by
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := mem_openLowerSemicircle_iff.mp h
    refine mem_openUpperSemicircle_iff.mpr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have hper : ((1 - t : ℝ) : UnitAddCircle) = ((-t : ℝ) : UnitAddCircle) := by
      have := AddCircle.coe_add_period (1 : ℝ) (-t)
      convert this using 2
      ring
    rw [hper, AddCircle.coe_neg, h, neg_neg]
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_openUpperSemicircle_iff.mp h
    refine mem_openLowerSemicircle_iff.mpr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have hper : ((1 - t : ℝ) : UnitAddCircle) = ((-t : ℝ) : UnitAddCircle) := by
      have := AddCircle.coe_add_period (1 : ℝ) (-t)
      convert this using 2
      ring
    rw [hper, AddCircle.coe_neg]

private lemma not_mem_openUpperSemicircle_of_mem_Ico {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) :
    (x : UnitAddCircle) ∉ openUpperSemicircle := by
  intro h
  obtain ⟨y, hy, hyx⟩ := mem_openUpperSemicircle_iff.mp h
  have hx0 : x ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
  have hy0 : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨hy.1.le, by linarith [hy.2]⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy0 hx0).mp hyx
  linarith [hy.2]

private lemma not_mem_openUpperSemicircle_of_mem_neg_Ico {x : ℝ} (hx1 : -1 / 2 < x) (hx2 : x ≤ 0) :
    (x : UnitAddCircle) ∉ openUpperSemicircle := by
  intro h
  obtain ⟨y, hy, hyx⟩ := mem_openUpperSemicircle_iff.mp h
  have hy0 : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨hy.1.le, by linarith [hy.2]⟩
  rcases eq_or_lt_of_le hx2 with rfl | hx2_lt
  · have hx0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy0 hx0).mp hyx
    linarith [hy.1]
  · have hx1' : x + 1 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
    have hper : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
      AddCircle.coe_add_period (1 : ℝ) x
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy0 hx1').mp (hyx.trans hper.symm)
    linarith [hx1, hy.2]

/-- **Lemma 2.1 (Circle case)**: If `p ∈ S ⊆ UnitAddCircle` where `S` is minor, and `α ≠ 0` is a
nontrivial translation step, then `p + k • α ∉ S` for some positive integer `k > 0`. -/
theorem minor_orbit_exits_unitAddCircle {S : Set UnitAddCircle} (hS : IsMinorUnitCircle S)
    {p α : UnitAddCircle} (hp : p ∈ S) (hα : α ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ p + k • α ∉ S := by
  obtain ⟨c, hc⟩ := hS
  by_cases h1 : p + α ∉ S
  · exact ⟨1, Nat.one_pos, by simpa using h1⟩
  push Not at h1
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_openUpperSemicircle_iff.mp (hc p hp)
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := mem_openUpperSemicircle_iff.mp (hc (p + α) h1)
  have hα_coe : ((x₁ - x₀ : ℝ) : UnitAddCircle) = α := by
    rw [AddCircle.coe_sub, hx₁_eq, hx₀_eq]
    abel
  set a : ℝ := x₁ - x₀
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hα
    rw [← hα_coe, ha0, AddCircle.coe_zero]
  have ha_abs : |a| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2]
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · -- Case `a < 0`: step downward from `x₀ ∈ (0, 1/2)` into `(-1/2, 0]`.
    set b : ℝ := -a
    have hb_pos : 0 < b := neg_pos.mpr ha_neg
    have hb_lt : b < 1 / 2 := by linarith [abs_lt.mp ha_abs]
    set m : ℤ := ⌊x₀ / b⌋ + 1
    have hm_pos : 0 < m := by
      have h0 : 0 ≤ ⌊x₀ / b⌋ := Int.floor_nonneg.mpr (div_nonneg hx₀.1.le hb_pos.le)
      linarith
    set k : ℕ := m.toNat
    have hk_pos : 0 < k := Int.lt_toNat.mpr hm_pos
    have hk_cast : (k : ℝ) = m := by
      have : (k : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
      exact_mod_cast this
    have hfloor_lt : x₀ / b < m := by exact_mod_cast Int.lt_floor_add_one (x₀ / b)
    have hfloor_le : (m : ℝ) ≤ x₀ / b + 1 := by
      have : (⌊x₀ / b⌋ : ℝ) ≤ x₀ / b := Int.floor_le (x₀ / b)
      dsimp [m]
      push_cast
      linarith
    have hstep1 : x₀ + (k : ℝ) * a ≤ 0 := by
      have h1' : x₀ < (m : ℝ) * b := (div_lt_iff₀ hb_pos).mp hfloor_lt
      have : (k : ℝ) * a = -((m : ℝ) * b) := by rw [hk_cast]; dsimp [b]; ring
      linarith
    have hstep2 : -1 / 2 < x₀ + (k : ℝ) * a := by
      have h2' : (m : ℝ) * b ≤ x₀ + b := by
        have := mul_le_mul_of_nonneg_right hfloor_le hb_pos.le
        have hdiv : (x₀ / b + 1) * b = x₀ + b := by field_simp [hb_pos.ne']
        linarith
      have : (k : ℝ) * a = -((m : ℝ) * b) := by rw [hk_cast]; dsimp [b]; ring
      linarith
    refine ⟨k, hk_pos, fun hmem ↦ ?_⟩
    have hmem' := hc (p + k • α) hmem
    have heq : (p + k • α) + c = ((x₀ + (k : ℝ) * a : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, ← hα_coe, hx₀_eq, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      abel
    rw [heq] at hmem'
    exact not_mem_openUpperSemicircle_of_mem_neg_Ico hstep2 hstep1 hmem'
  · -- Case `a > 0`: step upward from `x₀ ∈ (0, 1/2)` into `[1/2, 1)`.
    have ha_lt : a < 1 / 2 := (abs_lt.mp ha_abs).2
    set m : ℤ := ⌊(1 / 2 - x₀) / a⌋ + 1
    have hm_pos : 0 < m := by
      have h0 : 0 ≤ ⌊(1 / 2 - x₀) / a⌋ :=
        Int.floor_nonneg.mpr (div_nonneg (by linarith [hx₀.2]) ha_pos.le)
      linarith
    set k : ℕ := m.toNat
    have hk_pos : 0 < k := Int.lt_toNat.mpr hm_pos
    have hk_cast : (k : ℝ) = m := by
      have : (k : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
      exact_mod_cast this
    have hfloor_lt : (1 / 2 - x₀) / a < m := by
      exact_mod_cast Int.lt_floor_add_one ((1 / 2 - x₀) / a)
    have hfloor_le : (m : ℝ) ≤ (1 / 2 - x₀) / a + 1 := by
      have : (⌊(1 / 2 - x₀) / a⌋ : ℝ) ≤ (1 / 2 - x₀) / a := Int.floor_le _
      dsimp [m]
      push_cast
      linarith
    have hstep1 : 1 / 2 ≤ x₀ + (k : ℝ) * a := by
      have h1' : 1 / 2 - x₀ < (m : ℝ) * a := (div_lt_iff₀ ha_pos).mp hfloor_lt
      rw [hk_cast]
      linarith
    have hstep2 : x₀ + (k : ℝ) * a < 1 := by
      have h2' : (m : ℝ) * a ≤ 1 / 2 - x₀ + a := by
        have := mul_le_mul_of_nonneg_right hfloor_le ha_pos.le
        have hdiv : ((1 / 2 - x₀) / a + 1) * a = 1 / 2 - x₀ + a := by field_simp [ha_pos.ne']
        linarith
      rw [hk_cast]
      linarith
    refine ⟨k, hk_pos, fun hmem ↦ ?_⟩
    have hmem' := hc (p + k • α) hmem
    have heq : (p + k • α) + c = ((x₀ + (k : ℝ) * a : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, ← hα_coe, hx₀_eq, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      abel
    rw [heq] at hmem'
    exact not_mem_openUpperSemicircle_of_mem_Ico hstep1 hstep2 hmem'

/-- **Lemma 2.1 (``)**: If `p ∈ S ⊆ UnitAddTorus (Fin n)` where `S` is minor, and
`v ≠ 0` is a nontrivial torus translation, then `p + k • v ∉ S` for some `k > 0`. -/
theorem minor_orbit_exits_torus {n : ℕ} {S : Set (UnitAddTorus (Fin n))} (hS : IsMinorTorus S)
    {p v : UnitAddTorus (Fin n)} (hp : p ∈ S) (hv : v ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ p + k • v ∉ S := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨c, hc⟩ := hS
  let Si : Set UnitAddCircle := (fun x : UnitAddTorus (Fin n) ↦ x i) '' S
  have hSi : IsMinorUnitCircle Si := by
    refine ⟨c i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hc x hx i
  obtain ⟨k, hk_pos, hk_not⟩ := minor_orbit_exits_unitAddCircle hSi ⟨p, hp, rfl⟩ hi
  refine ⟨k, hk_pos, fun hmem ↦ hk_not ?_⟩
  exact ⟨p + k • v, hmem, by simp⟩

end Papers.arxiv_2108_07604
