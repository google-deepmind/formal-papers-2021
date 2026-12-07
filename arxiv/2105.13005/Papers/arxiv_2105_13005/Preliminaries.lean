/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DouglasRachford

/-!
# Preliminaries for Approximate Douglas–Rachford (`arXiv:2105.13005`, Section 2)

Formalization of Section 2 (lines 94–120) of
`main.tex` (R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"*,
`arXiv:2105.13005v2`, dedicated under CC0 1.0) on finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin n)`, reusing `Optimization.convexProj`, `Optimization.convexReflect`, and
`Optimization.douglasRachfordOp`:

1. **Metric projection and reflection (Eq. (2))**: exact characterization of
   `Optimization.convexProj C v` as the unique Euclidean distance minimizer
   `p ∈ C ∧ IsMinOn (fun z ↦ ‖v - z‖) C p` on any nonempty closed convex set `C`, together with
   the reflection formula
   `Optimization.convexReflect C v = (2 : ℝ) • Optimization.convexProj C v - v`.
2. **Projection properties (Lemma 1)**: variational inequality,
   Pythagorean squared-norm descent inequality, and continuity of `Optimization.convexProj C`.
3. **Exact Douglas–Rachford operator (Eq. (3))**: averaged reflection-composition
   formula and equivalent projection-difference update formula for `Optimization.douglasRachfordOp`.
4. **Fixed points and two-sets feasibility (Proposition 2)**: equivalence between
   nonemptiness of `A ∩ B` and nonemptiness of the fixed-point set of
   `Optimization.douglasRachfordOp A B`, together with feasibility
   `Optimization.convexProj A u ∈ A ∩ B` for every fixed point `u`.
5. **Non-vacuity witness**: concrete verification on the closed unit disk and an intersecting
   closed half-space in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2105_13005.eq_convexProj_iff_isMinOn`
- `Papers.arxiv_2105_13005.convexReflect_eq`
- `Papers.arxiv_2105_13005.lemma1_variational`
- `Papers.arxiv_2105_13005.lemma1_norm_sq_le`
- `Papers.arxiv_2105_13005.lemma1_continuous`
- `Papers.arxiv_2105_13005.lemma1`
- `Papers.arxiv_2105_13005.douglasRachford_eq_half_reflect_comp`
- `Papers.arxiv_2105_13005.douglasRachford_eq_add_sub`
- `Papers.arxiv_2105_13005.prop2_inter_nonempty_iff_fixedPoints_nonempty`
- `Papers.arxiv_2105_13005.prop2_proj_mem_inter`
- `Papers.arxiv_2105_13005.prop2`
- `Papers.arxiv_2105_13005.preliminaries_fin2_witness`

## Source correspondence

Read against Section 2 (lines 94–120) of
`main.tex` (`arXiv:2105.13005v2`):

- Eq. (2) (lines 96–99): `Papers.arxiv_2105_13005.eq_convexProj_iff_isMinOn`,
  `Papers.arxiv_2105_13005.convexReflect_eq`.
- Lemma 1 (lines 101–111):
  `Papers.arxiv_2105_13005.lemma1_variational` (item `(i)`),
  `Papers.arxiv_2105_13005.lemma1_norm_sq_le` (item `(ii)`),
  `Papers.arxiv_2105_13005.lemma1_continuous` (item `(iii)`),
  `Papers.arxiv_2105_13005.lemma1`.
- Eq. (3) (lines 113–116):
  `Papers.arxiv_2105_13005.douglasRachford_eq_half_reflect_comp`,
  `Papers.arxiv_2105_13005.douglasRachford_eq_add_sub`.
- Proposition 2 (lines 118–120):
  `Papers.arxiv_2105_13005.prop2_inter_nonempty_iff_fixedPoints_nonempty`,
  `Papers.arxiv_2105_13005.prop2_proj_mem_inter`,
  `Papers.arxiv_2105_13005.prop2`.
- Two-dimensional Euclidean non-vacuity witness:
  `Papers.arxiv_2105_13005.preliminaries_fin2_witness`.
-/

public section

namespace Papers.arxiv_2105_13005

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Euclidean metric projection and reflection -/

section ProjectionAndReflection

/-- On a nonempty closed convex subset `C` of `EuclideanSpace ℝ (Fin n)`, a point `p` equals the
Euclidean metric projection `Optimization.convexProj C v` if and only if `p ∈ C` and `p` minimizes
`z ↦ ‖v - z‖` over `C`. -/
theorem eq_convexProj_iff_isMinOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    {v p : EuclideanSpace ℝ (Fin n)} :
    p = Optimization.convexProj C v ↔ p ∈ C ∧ IsMinOn (fun z ↦ ‖v - z‖) C p := by
  constructor
  · rintro rfl
    refine ⟨Optimization.convexProj_mem hCne hCcl hC v, fun z hz ↦ ?_⟩
    change ‖v - Optimization.convexProj C v‖ ≤ ‖v - z‖
    have hsq := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC v hz
    rw [norm_sub_rev (Optimization.convexProj C v) v] at hsq
    nlinarith [sq_nonneg ‖Optimization.convexProj C v - z‖,
      norm_nonneg (v - Optimization.convexProj C v), norm_nonneg (v - z)]
  · rintro ⟨hp, hmin⟩
    set q := Optimization.convexProj C v
    have hq : q ∈ C := Optimization.convexProj_mem hCne hCcl hC v
    have hle : ‖v - p‖ ≤ ‖v - q‖ := hmin hq
    have hsq := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC v hp
    rw [norm_sub_rev q v] at hsq
    have hzero : ‖q - p‖ = 0 := by
      nlinarith [norm_nonneg (q - p), norm_nonneg (v - p), norm_nonneg (v - q)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- The Euclidean reflection across `C` satisfies
`Optimization.convexReflect C v = (2 : ℝ) • Optimization.convexProj C v - v`. -/
theorem convexReflect_eq {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    Optimization.convexReflect C v = (2 : ℝ) • Optimization.convexProj C v - v :=
  Optimization.convexReflect_apply C v

end ProjectionAndReflection

/-! ### 2. Fundamental properties of the Euclidean metric projection -/

section Lemma1

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}

/-- Variational inequality for the metric projection onto a nonempty closed convex subset `C` of
`EuclideanSpace ℝ (Fin n)`:
`⟪v - Optimization.convexProj C v, z - Optimization.convexProj C v⟫_ℝ ≤ 0` for all `v` and all
`z ∈ C`. -/
theorem lemma1_variational (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    ∀ v : EuclideanSpace ℝ (Fin n), ∀ z ∈ C,
      ⟪v - Optimization.convexProj C v, z - Optimization.convexProj C v⟫_ℝ ≤ 0 :=
  fun v _ hz ↦ Optimization.inner_sub_convexProj_le_zero hCne hCcl hC v hz

/-- Squared-norm descent inequality for the metric projection onto a nonempty closed convex subset
`C` of `EuclideanSpace ℝ (Fin n)`:
`‖Optimization.convexProj C v - z‖ ^ 2 ≤ ‖v - z‖ ^ 2 - ‖Optimization.convexProj C v - v‖ ^ 2`
for all `v` and all `z ∈ C`. -/
theorem lemma1_norm_sq_le (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    ∀ v : EuclideanSpace ℝ (Fin n), ∀ z ∈ C,
      ‖Optimization.convexProj C v - z‖ ^ 2 ≤
        ‖v - z‖ ^ 2 - ‖Optimization.convexProj C v - v‖ ^ 2 :=
  fun v _ hz ↦ Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC v hz

/-- Continuity of the metric projection `Optimization.convexProj C` onto a nonempty closed convex
subset `C` of `EuclideanSpace ℝ (Fin n)`. -/
theorem lemma1_continuous (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    Continuous (Optimization.convexProj C) :=
  Optimization.continuous_convexProj hCne hCcl hC

/-- Combined variational inequality, squared-norm descent inequality, and continuity for the metric
projection `Optimization.convexProj C` onto a nonempty closed convex subset `C` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem lemma1 (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    (∀ v : EuclideanSpace ℝ (Fin n), ∀ z ∈ C,
      ⟪v - Optimization.convexProj C v, z - Optimization.convexProj C v⟫_ℝ ≤ 0) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), ∀ z ∈ C,
      ‖Optimization.convexProj C v - z‖ ^ 2 ≤
        ‖v - z‖ ^ 2 - ‖Optimization.convexProj C v - v‖ ^ 2) ∧
    Continuous (Optimization.convexProj C) :=
  ⟨lemma1_variational hCne hCcl hC, lemma1_norm_sq_le hCne hCcl hC,
    lemma1_continuous hCne hCcl hC⟩

end Lemma1

/-! ### 3. Exact Douglas–Rachford operator representations -/

section DouglasRachfordOperator

variable {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))

/-- Averaged reflection-composition representation of the exact Douglas–Rachford operator on
`EuclideanSpace ℝ (Fin n)`. -/
theorem douglasRachford_eq_half_reflect_comp :
    Optimization.douglasRachfordOp A B u =
      (1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A u) + u) :=
  Optimization.douglasRachfordOp_def A B u

/-- Projection-difference update representation of the exact Douglas–Rachford operator on
`EuclideanSpace ℝ (Fin n)`. -/
theorem douglasRachford_eq_add_sub :
    Optimization.douglasRachfordOp A B u =
      u + Optimization.convexProj B (Optimization.convexReflect A u) -
        Optimization.convexProj A u :=
  Optimization.douglasRachfordOp_eq_add_sub A B u

end DouglasRachfordOperator

/-! ### 4. Fixed points of the Douglas–Rachford operator and convex feasibility -/

section Proposition2

variable {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}

/-- For nonempty closed convex subsets `A, B` of `EuclideanSpace ℝ (Fin n)`, the intersection
`A ∩ B` is nonempty if and only if the fixed-point set of `Optimization.douglasRachfordOp A B` is
nonempty. -/
theorem prop2_inter_nonempty_iff_fixedPoints_nonempty
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    (A ∩ B).Nonempty ↔
      (Function.fixedPoints (Optimization.douglasRachfordOp A B)).Nonempty :=
  Optimization.nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp
    hAne hAcl hAc hBne hBcl hBc

/-- For nonempty closed convex subsets `A, B` of `EuclideanSpace ℝ (Fin n)`, the shadow projection
`Optimization.convexProj A u` of any fixed point `u` of `Optimization.douglasRachfordOp A B` belongs
to `A ∩ B`. -/
theorem prop2_proj_mem_inter
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    ∀ u ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Optimization.convexProj A u ∈ A ∩ B :=
  fun _ hu ↦ Optimization.convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp
    hAne hAcl hAc hBne hBcl hBc hu

/-- Combined feasibility characterization for the Douglas–Rachford operator associated with
nonempty closed convex subsets `A, B` of `EuclideanSpace ℝ (Fin n)`: `(A ∩ B).Nonempty` is
equivalent to `(Function.fixedPoints (Optimization.douglasRachfordOp A B)).Nonempty`, and every
fixed point `u` projects via `Optimization.convexProj A u` into `A ∩ B`. -/
theorem prop2
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    ((A ∩ B).Nonempty ↔
      (Function.fixedPoints (Optimization.douglasRachfordOp A B)).Nonempty) ∧
    ∀ u ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Optimization.convexProj A u ∈ A ∩ B :=
  ⟨prop2_inter_nonempty_iff_fixedPoints_nonempty hAne hAcl hAc hBne hBcl hBc,
    prop2_proj_mem_inter hAne hAcl hAc hBne hBcl hBc⟩

end Proposition2

/-! ### 5. Two-dimensional Euclidean non-vacuity witness -/

section Witness

/-- Concrete two-dimensional Euclidean witness on the closed unit disk `Metric.closedBall 0 1` and
the intersecting closed half-space `Optimization.closedHalfSpace (1, 0) (1 / 2)` in
`EuclideanSpace ℝ (Fin 2)`, simultaneously inhabiting the standing hypotheses and conclusions of
the metric projection characterization, projection properties, and Douglas–Rachford fixed-point
feasibility equivalence. -/
theorem preliminaries_fin2_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.closedHalfSpace e₀ (1 / 2)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
      B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧
      v ∉ A ∧ Optimization.convexProj A v = e₀ ∧ IsMinOn (fun z ↦ ‖v - z‖) A e₀ ∧
      ((∀ x : EuclideanSpace ℝ (Fin 2), ∀ z ∈ A,
          ⟪x - Optimization.convexProj A x, z - Optimization.convexProj A x⟫_ℝ ≤ 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), ∀ z ∈ A,
          ‖Optimization.convexProj A x - z‖ ^ 2 ≤
            ‖x - z‖ ^ 2 - ‖Optimization.convexProj A x - x‖ ^ 2) ∧
        Continuous (Optimization.convexProj A)) ∧
      p ∈ A ∩ B ∧
      p ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B) ∧
      Optimization.douglasRachfordOp A B 0 = p ∧
      (((A ∩ B).Nonempty ↔
          (Function.fixedPoints (Optimization.douglasRachfordOp A B)).Nonempty) ∧
        ∀ u ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
          Optimization.convexProj A u ∈ A ∩ B) := by
  intro A e₀ B v p
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hAcl : IsClosed A := Metric.isClosed_closedBall
  have hAc : Convex ℝ A := convex_closedBall 0 1
  obtain ⟨hBne, hBcl, hBc, -, -⟩ := Optimization.closedHalfSpace_fin2_witness
  have hv_not_A : v ∉ A :=
    Optimization.douglasRachfordOp_tangent_fixedPoint_and_inexact_fin2_witness.1.1
  have hv_proj : Optimization.convexProj A v = e₀ := Optimization.convexProj_closedBall_fin2_witness
  have he₀_min : IsMinOn (fun z ↦ ‖v - z‖) A e₀ :=
    ((eq_convexProj_iff_isMinOn hAne hAcl hAc).mp hv_proj.symm).2
  obtain ⟨hp_inter, hp_fix, -, -, hDR0⟩ :=
    Optimization.douglasRachfordOp_closedBall_closedHalfSpace_fin2_witness
  exact ⟨hAne, hAcl, hAc, hBne, hBcl, hBc, hv_not_A, hv_proj, he₀_min,
    lemma1 hAne hAcl hAc, hp_inter, hp_fix, hDR0, prop2 hAne hAcl hAc hBne hBcl hBc⟩

end Witness

end Papers.arxiv_2105_13005
